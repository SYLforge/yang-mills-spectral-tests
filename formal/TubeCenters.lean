import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Projection, saturation and scale estimates for the rectangle argument.
The input orthogonality and the Wilson integrals are not formalized here.
-/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace TubeCenters

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem trimPair (x y u v a b : H)
    (h₁ : ⟪x - a, y - v⟫ = 0)
    (h₂ : ⟪a - u, y - b⟫ = 0) :
    ⟪x - u, y - v⟫ = ⟪a - u, b - v⟫ := by
  simp only [inner_sub_left,inner_sub_right] at *
  linarith

theorem nestedLoss (x y : H) (h : ⟪x - y,y⟫ = 0) :
    ‖x - y‖^2 = ‖x‖^2 - ‖y‖^2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

theorem pairBound (x y : H) :
    2*⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  linarith

theorem rootDeficit (x y : H) (k d : ℝ) (hd : ‖y‖^2 + d ≤ k) :
    2*⟪x,y⟫ + d ≤ ‖x‖^2 + k := by
  linarith [pairBound x y]

variable {I : Type} [Fintype I]

theorem lowerFrame (q s : I → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∀ i, 1/4 ≤ s i) :
    ∑ i,q i ≤ 4*∑ i,q i*s i := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by linarith [mul_le_mul_of_nonneg_left (hs i) (hq i)]

theorem traceToAbsolute (u : I → ℝ) (t : ℝ) :
    (∑ i,|u i - t|) = (∑ i,u i) - Fintype.card I*t +
                           2*∑ i,max (t-u i) 0 := by
  have point (a : ℝ) : |a-t| = a-t+2*max (t-a) 0 := by
    rcases le_total t a with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
  simp_rw [point]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]

theorem pairedMean (p q u v a b : I → H)
    (h₁ : ∀ i j, ⟪p i - a i, q j - v j⟫ = 0)
    (h₂ : ∀ i j, ⟪a i - u i, q j - b j⟫ = 0) :
    ⟪∑ i, (p i - u i), ∑ i, (q i - v i)⟫ =
      ⟪∑ i, (a i - u i), ∑ i, (b i - v i)⟫ := by
  simp only [sum_inner]
  simp only [inner_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    trimPair _ _ _ _ _ _ (h₁ i j) (h₂ i j)

theorem contactSum (p q u v : I → H) (a b : I → I → H)
    (h₁ : ∀ i j, ⟪p i - a i j, q j - v j⟫ = 0)
    (h₂ : ∀ i j, ⟪a i j - u i, q j - b i j⟫ = 0) :
    2*⟪∑ i, (p i - u i), ∑ i, (q i - v i)⟫ ≤
      ∑ i, ∑ j, (‖a i j - u i‖^2 + ‖b i j - v j‖^2) := by
  rw [sum_inner]
  simp only [inner_sum,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [trimPair _ _ _ _ _ _ (h₁ i j) (h₂ i j)]
  exact pairBound _ _

theorem tangent (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (n : ℕ) :
    a^(n+1) + ((n:ℝ)+1)*a^n*(b-a) ≤ b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := mul_le_mul_of_nonneg_left ih hb
    have v := mul_nonneg (mul_nonneg
        (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg ha n)) (sq_nonneg (b-a))
    push_cast
    simp only [pow_succ] at u ⊢
    linarith

theorem propagation (q u z e : ℝ) (n : ℕ)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (h : u*z-e ≤ u*q) :
    u*z^(n+1)-((n:ℝ)+1)*z^n*e ≤ u*q^(n+1) := by
  have a := mul_le_mul_of_nonneg_left (tangent z q hz hq n) hu
  have b := mul_le_mul_of_nonneg_left h
       (mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (pow_nonneg hz n))
  linarith

theorem absorption (v a k f : ℝ)
    (hk : 0 ≤ k) (hf : f ≤ 1/2) (ha : 2*a+1 ≤ k)
    (h : v ≤ a+(1+k)*f) : v ≤ k := by
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ 1+k by linarith)]

theorem secant (f g h p q t e : ℝ) (he : 0 ≤ e) (ht : 1 ≤ t)
    (hg : g ≤ p+q+e) (hf : p-e ≤ f) (hc : h ≤ g + (t-1)*(g-f)) :
    h ≤ p+t*q+2*t*e := by
  linarith [mul_le_mul_of_nonneg_left (show g-f ≤ q+2*e by linarith)
               (show 0 ≤ t-1 by linarith)]

end TubeCenters

#print axioms TubeCenters.trimPair
#print axioms TubeCenters.nestedLoss
#print axioms TubeCenters.pairBound
#print axioms TubeCenters.rootDeficit
#print axioms TubeCenters.lowerFrame
#print axioms TubeCenters.traceToAbsolute
#print axioms TubeCenters.pairedMean
#print axioms TubeCenters.contactSum
#print axioms TubeCenters.tangent
#print axioms TubeCenters.propagation
#print axioms TubeCenters.absorption
#print axioms TubeCenters.secant
