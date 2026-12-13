import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Entropy comparison for a normalized finite likelihood.
The centered exponential estimates are inputs. No product assumption is made.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace GridInformation

theorem tangent (v t : ℝ) :
    Real.exp v*v ≤ Real.exp (-t)*Real.exp (2*v) + (t-1)*Real.exp v := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-t)) (Real.exp_pos v).le
  rw [← Real.exp_add, show v-t+v= -t+2*v by ring,Real.exp_add] at h
  linarith

theorem bothEntropies {I : Type} (s : Finset I) (p f : I → ℝ)
    (h : ∀ i, 0 ≤ p i) (hn : ∑ i ∈ s, p i = 1)
    (hz : ∑ i ∈ s, p i * Real.exp (f i) = 1)
    (a m : ℝ) (hm : m = ∑ i ∈ s, p i * f i)
    (h1 : ∑ i ∈ s, p i * Real.exp (f i-m) ≤ Real.exp a)
    (h2 : ∑ i ∈ s, p i * Real.exp (2*(f i-m)) ≤ Real.exp (4*a)) :
    -m ≤ a ∧ (∑ i ∈ s, p i*Real.exp (f i)*f i) ≤ 4*a := by
  have m0 : m ≤ 0 := by
    have b : ∑ i ∈ s, p i*(f i+1) ≤ ∑ i ∈ s, p i*Real.exp (f i) := by
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (h i)
    simp_rw [mul_add,mul_one,sum_add_distrib,hn,hz,← hm] at b
    linarith
  constructor
  · have u (i : I) : p i*Real.exp (f i-m) = p i*Real.exp (f i)*Real.exp (-m) := by
      rw [sub_eq_add_neg, Real.exp_add,mul_assoc]
    simp_rw [u,← sum_mul,hz,one_mul] at h1
    exact Real.exp_le_exp.mp h1
  · have base : ∑ i ∈ s, p i*Real.exp (2*f i) ≤ Real.exp (4*a) := by
      apply le_trans _ h2
      apply sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (h i)
    calc
      _ ≤ ∑ i ∈ s, (Real.exp (-(4*a)) * (p i * Real.exp (2*f i)) +
                       (4*a-1)*(p i*Real.exp (f i))) := by
         apply sum_le_sum
         intro i _
         have b := mul_le_mul_of_nonneg_left (tangent (f i) (4*a)) (h i)
         linarith
      _ = Real.exp (-(4*a))*(∑ i ∈ s, p i * Real.exp (2*f i)) + (4*a-1) := by
         rw [sum_add_distrib,← mul_sum,← mul_sum,hz,mul_one]
      _ ≤ Real.exp (-(4*a)) * Real.exp (4*a) + (4*a-1) :=
         add_le_add_left (mul_le_mul_of_nonneg_left base (Real.exp_pos _).le) _
      _ = 4*a := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring

theorem alignment (x y d : ℝ) :
    (x-d)^2 + y^2 = (x^2+y^2)-d^2+2*d*(d-x) := by ring

theorem averagedAlignment {I : Type} (s : Finset I) (p x y : I → ℝ) (d b c : ℝ)
    (hp : ∑ i ∈ s, p i = 1) (hd : 0 ≤ d)
    (hm : d-b ≤ ∑ i ∈ s, p i*x i)
    (he : (∑ i ∈ s, p i*(x i^2+y i^2)) ≤ d^2+c) :
    (∑ i ∈ s, p i*((x i-d)^2+y i^2)) ≤ c+2*d*b := by
  have u (i : I) : p i*((x i-d)^2+y i^2) =
       p i*(x i^2+y i^2)+p i*d^2-2*d*(p i*x i) := by ring
  simp_rw [u,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,hp]
  linarith [mul_le_mul_of_nonneg_left hm hd]

theorem deletion {e v a t : ℝ} (he : |e| ≤ a) (hv : |v-1| ≤ t) :
    |e*v-e| ≤ a*t := by
  rw [← mul_sub_one,abs_mul]
  exact mul_le_mul he hv (abs_nonneg _) ((abs_nonneg _).trans he)

theorem boxCounts (m : ℝ) (h : 1 ≤ m) :
    3*(4*m*(m+1)^3) ≤ 4*(6*m^2*(m+1)^2) := by
  have p : 0 ≤ 12*m*(m+1)^2*(m-1) := by
    have : 0 ≤ m-1 := by linarith
    have : 0 ≤ 12*m := by linarith
    exact mul_nonneg (mul_nonneg ‹0 ≤ 12*m› (sq_nonneg _)) ‹0 ≤ m-1›
  linarith

theorem cubeWeight {d : ℝ} (hd : d ≠ 0) :
    d^6*d^8/d^12 = d^2 := by field_simp

theorem normalizedShift {n b w : ℝ} :
    w*(n*b*w) - n*b*w^2/2 = n*b*w^2/2 := by ring

theorem symmetricProfile (p : ℝ) : p-(1-p) = 2*p-1 := by ring

theorem influence {I : Type} (s : Finset I) (k : I → I → ℝ) (a : I → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hr : ∀ i, ∑ j ∈ s, k i j ≤ 2)
    (hc : ∀ j, ∑ i ∈ s, k i j ≤ 2) :
    (∑ i ∈ s, (∑ j ∈ s, k i j*a j)^2) ≤ 4 * ∑ j ∈ s, (a j)^2 := by
  have h (i : I) : (∑ j ∈ s, k i j*a j)^2 ≤ 2*∑ j ∈ s, k i j*(a j)^2 := by
    have u := sum_mul_sq_le_sq_mul_sq s (fun j => Real.sqrt (k i j))
      (fun j => Real.sqrt (k i j) * a j)
    have m (j : I) : Real.sqrt (k i j)*(Real.sqrt (k i j)*a j)=k i j*a j := by
      rw [← mul_assoc, ← sq, Real.sq_sqrt (hk i j)]
    simp only [m,mul_pow,Real.sq_sqrt (hk _ _)] at u
    exact u.trans (mul_le_mul_of_nonneg_right (hr i)
      (sum_nonneg (fun j _ => mul_nonneg (hk _ _) (sq_nonneg _))))
  apply (sum_le_sum (fun i (_ : i ∈ s) => h i)).trans
  rw [← mul_sum,sum_comm,show (4:ℝ)=2*2 by norm_num,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)

end GridInformation

#print axioms GridInformation.tangent
#print axioms GridInformation.bothEntropies
#print axioms GridInformation.alignment
#print axioms GridInformation.averagedAlignment
#print axioms GridInformation.deletion
#print axioms GridInformation.boxCounts
#print axioms GridInformation.cubeWeight
#print axioms GridInformation.normalizedShift
#print axioms GridInformation.symmetricProfile
#print axioms GridInformation.influence
