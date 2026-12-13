import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite algebra for path removal, visit factors and forgotten history.
The integrals, transfers and programs are external to these lemmas. -/
set_option autoImplicit false
open Finset
namespace Wire

variable {I : Type}

noncomputable def pairing (n : ℕ) : ℝ := 1 / ((2:ℝ)^n * (Nat.factorial (n+1) : ℝ))

noncomputable def betaMoment (p k : ℕ) : ℝ :=
  ((Nat.factorial (k+1):ℝ) * Nat.factorial (p+1)) / Nat.factorial (p+k+1)

theorem removal (p k : ℕ) :
    pairing (p+k) = pairing p * pairing k * betaMoment p k := by
  unfold pairing betaMoment
  rw [pow_add]
  have p1 : (0:ℝ) < Nat.factorial (p+1) := by positivity
  have k1 : (0:ℝ) < Nat.factorial (k+1) := by positivity
  have h1 : (0:ℝ) < Nat.factorial (p+k+1) := by positivity
  field_simp

theorem pairRatio (n : ℕ) :
    pairing (n+1) * (2*((n:ℝ)+2)) = pairing n := by
  unfold pairing
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  have a : (0:ℝ) < Nat.factorial (n+1) := by positivity
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  field_simp

-- Covariance of a decreasing and an increasing sequence is nonpositive.
theorem reverseAverage (s : Finset I) (w a b : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, (a i-a j)*(b i-b j) ≤ 0) :
    (∑ i ∈ s, w i)*(∑ i ∈ s, w i*a i*b i) ≤
      (∑ i ∈ s, w i*a i)*(∑ i ∈ s, w i*b i) := by
  have h : (∑ i ∈ s, ∑ j ∈ s, w i*w j*((a i-a j)*(b i-b j))) ≤ 0 :=
    sum_nonpos fun i hi => sum_nonpos fun j hj =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw i hi) (hw j hj)) (ho i hi j hj)
  have piece (i j : I) : w i*w j*((a i-a j)*(b i-b j)) =
      (w i*a i*b i)*w j+w i*(w j*a j*b j)-
      (w i*a i)*(w j*b j)-(w i*b i)*(w j*a j) := by ring
  simp only [piece,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at h
  linarith

theorem clipGram (x a b y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hxy : x*a ≤ y*b) (h : b^2 ≤ a) :
    x^2*a ≤ y^2 := by
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left ((mul_nonneg hx ha.le).trans hxy) hb
  have hs := pow_le_pow_left₀ (mul_nonneg hx ha.le) hxy 2
  apply le_of_mul_le_mul_right _ ha
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg y)]

-- Every extra hidden neighbor visit costs a fraction d of the original row.
theorem oldVisits (q : ℕ) (d T U : ℝ) (_hd : 0 ≤ d) (hu : d < 1)
    (ht : 0 ≤ T) (he : U ≤ T-(q:ℝ)*d*T) :
    U ≤ T*(1-d)^q := by
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -d by linarith) q
  rw [← sub_eq_add_neg] at h
  linarith [mul_le_mul_of_nonneg_left h ht]

theorem liftedRow (q : ℕ) (d T U A B C : ℝ) (hd : 0 ≤ d) (hu : d < 1)
    (ht : 0 ≤ T) (hb : 0 ≤ B) (he : U ≤ T-(q:ℝ)*d*T)
    (rise : B*(1-d)^q ≤ A) (margin : A*T < C) :
    B*U < C := by
  have h := mul_le_mul_of_nonneg_left (oldVisits q d T U hd hu ht he) hb
  linarith [mul_le_mul_of_nonneg_right rise ht]

-- A positive comparison vector converts a one-step estimate for all
-- histories into an exponential estimate for the total path weight.
theorem continuation (s : Finset I) (a b t : I → ℝ) (r C h : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hc : 0 ≤ C)
    (hh : ∀ i ∈ s, b i ≤ C*t i)
    (hr : ∑ i ∈ s, a i*t i ≤ r*h) :
    ∑ i ∈ s, a i*b i ≤ C*r*h := by
  calc
    _ ≤ ∑ i ∈ s, C*(a i*t i) := by
      apply sum_le_sum
      intro i hi
      linarith [mul_le_mul_of_nonneg_left (hh i hi) (ha i hi)]
    _ ≤ _ := by
      rw [← mul_sum,mul_assoc]
      exact mul_le_mul_of_nonneg_left hr hc

theorem coupling (b B n : ℝ) (hb : 0 < b) (hle : b ≤ B) (hn : 0 ≤ n)
    (hs : 5*B^2 ≤ 4) :
    n*(b/B-1) + (5*n+6)*(B^2-b^2)/8 ≤ 6*B^2/8 := by
  have p : 0 < B := hb.trans_le hle
  have h : 5*(B^2-b^2) ≤ 8*(1-b/B) := by
    apply le_of_mul_le_mul_right _ p
    rw [mul_assoc (8:ℝ),sub_mul,div_mul_cancel₀ _ p.ne']
    nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hle),
      mul_nonneg p.le (sq_nonneg (B-b))]
  nlinarith [mul_le_mul_of_nonneg_left h hn,sq_nonneg b]

#print axioms removal
#print axioms pairRatio
#print axioms reverseAverage
#print axioms clipGram
#print axioms oldVisits
#print axioms liftedRow
#print axioms continuation
#print axioms coupling
end Wire
