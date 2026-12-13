import Mathlib.Algebra.Ring.GeomSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Order comparisons used for the corner mode of a cubic sampling grid.
This file treats finite products, one integration step and the rational
tail constants. The theta identities and continuum limits are external. -/

set_option autoImplicit false
noncomputable section

namespace Checkerboard
open Finset MeasureTheory
variable {I : Type}

/-- A normalized product has its smallest value at the corner. -/
theorem factor {u v x : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) (hl : -2 ≤ x) :
    (1+v*(x+2)) ≥ (1+u*(x+2)) ∧ 1 ≤ 1+u*(x+2) := by
  have t : 0 ≤ x+2 := by linarith
  exact ⟨add_le_add_right (mul_le_mul_of_nonneg_right hv t) _,
         le_add_of_nonneg_right (mul_nonneg hu t)⟩

theorem geometricStrict {x y : ℝ} (xp : 0 < x) (lt : x < y)
    {i j : ℕ} (ord : j < i) :
    x^i * y^j < y^i * x^j := by
  have py := xp.trans lt
  have e := pow_lt_pow_left₀ lt xp.le (Nat.sub_pos_of_lt ord).ne'
  have h := mul_lt_mul_of_pos_right e (show 0 < x^j*y^j by positivity)
  conv_lhs => lhs; rw [← Nat.sub_add_cancel ord.le, pow_add]
  conv_rhs => lhs; rw [← Nat.sub_add_cancel ord.le, pow_add]
  linarith

/-- The numerator of the difference ratio is a later block of powers. -/
theorem blockStrict {x y : ℝ} (xp : 0 < x) (lt : x < y)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∑ i ∈ range b, x^(a+i)) * (∑ j ∈ range a, y^j) <
      (∑ i ∈ range b, y^(a+i)) * (∑ j ∈ range a, x^j) := by
  simp only [sum_mul,mul_sum]
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr ha.ne')
  intro j hj
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hb.ne')
  intro i _
  exact geometricStrict xp lt ((mem_range.mp hj).trans_le (Nat.le_add_right a i))

theorem window (a b : ℕ) (x : ℝ) :
    (∑ i ∈ range b, x^(a+i))*(1-x) = x^a-x^(a+b) := by
  simp_rw [pow_add]
  rw [← mul_sum,mul_assoc,geom_sum_mul_neg]
  ring

theorem orderRatio {x y : ℝ} (xp : 0 < x) (lt : x < y) (hy : y < 1)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (x^a-x^(a+b))/(1-x^a) < (y^a-y^(a+b))/(1-y^a) := by
  have hx := lt.trans hy
  rw [div_lt_div_iff₀
    (sub_pos.mpr (pow_lt_one₀ xp.le hx ha.ne'))
    (sub_pos.mpr (pow_lt_one₀ (xp.trans lt).le hy ha.ne'))]
  have h := mul_lt_mul_of_pos_right (blockStrict xp lt ha hb)
    (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy))
  rw [← window a b x,← window a b y,← geom_sum_mul_neg y a,← geom_sum_mul_neg x a]
  linarith

/-- Compare a product of factors 1+x to its linear term. -/
def pair (p s q t : ℝ) : Prop :=
  1 ≤ p ∧ p ≤ q ∧ 0 ≤ s ∧ s ≤ t ∧
  p ≤ 1+s*p ∧ p*(1+t) ≤ q*(1+s) ∧ (p-1)*t ≤ (q-1)*s

theorem pairStep {p s q t x y : ℝ} (h : pair p s q t) (hx : 0 ≤ x) (hy : x ≤ y) :
    pair (p*(1+x)) (s+x) (q*(1+y)) (t+y) := by
  obtain ⟨hp,hq,hs,ht,hp',h1,h2⟩ := h
  have pp : 0 ≤ p := by linarith
  have qp := pp.trans hq
  have px := mul_nonneg pp hx
  have qx := mul_nonneg qp hx
  have sx := mul_nonneg hs hx
  have dx := mul_nonneg (sub_nonneg.mpr hq) hx
  refine ⟨by nlinarith,
    mul_le_mul hq (by linarith) (by linarith) qp, add_nonneg hs hx, add_le_add ht hy,
    ?_,?_,?_⟩
  · nlinarith [mul_nonneg px (add_nonneg hs hx)]
  · have c1 : p*(1+x)*(1+(t+x)) ≤ q*(1+x)*(1+(s+x)) := by
      linarith [mul_le_mul_of_nonneg_right (show p*(1+(t+x)) ≤ q*(1+(s+x)) by
        linarith) (show 0 ≤ 1+x by linarith)]
    have c2 : p*(1+x) ≤ q*(1+(s+x)) := by
      nlinarith [mul_nonneg qp hs]
    linarith [mul_le_mul_of_nonneg_right c2 (sub_nonneg.mpr hy)]
  · have c1 : (p*(1+x)-1)*(t+x) ≤ (q*(1+x)-1)*(s+x) := by
      linarith [mul_le_mul_of_nonneg_right h1 hx, mul_nonneg dx hx]
    have c2 : p*(1+x)-1 ≤ q*(s+x) := by
      nlinarith [mul_le_mul_of_nonneg_right hq hs]
    linarith [mul_le_mul_of_nonneg_right c2 (sub_nonneg.mpr hy)]

theorem products (F : Finset I) (x y : I → ℝ)
    (h : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ y i) :
    pair (∏ i ∈ F, (1+x i)) (∑ i ∈ F, x i)
         (∏ i ∈ F, (1+y i)) (∑ i ∈ F, y i) := by
  classical
  induction F using Finset.induction_on with
  | empty => norm_num [pair]
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha,sum_insert ha,
      mul_comm (1+x a),mul_comm (1+y a),add_comm (x a),add_comm (y a)]
    exact pairStep ih (h a) (le a)

theorem chord (F : Finset I) (x y : I → ℝ)
    (h : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ y i) (pos : 0 < ∑ i ∈ F, x i) :
    ((∏ i ∈ F, (1+x i))-1)/(∑ i ∈ F, x i) ≤
      ((∏ i ∈ F, (1+y i))-1)/(∑ i ∈ F, y i) := by
  obtain ⟨_,_,_,ht,_,_,hr⟩ := products F x y h le
  exact (div_le_div_iff₀ pos (pos.trans_le ht)).mpr hr

theorem crossing (μ : Measure ℝ) (F R : ℝ → ℝ) (b : ℝ)
    (hi : Integrable F μ) (hj : Integrable (fun u => R u*F u) μ)
    (dec : AntitoneOn R (Set.Ioi 0)) (hb : 0 < b)
    (sgn : ∀ u, 0 < u → (u ≤ b → 0 ≤ F u) ∧ (b ≤ u → F u ≤ 0))
    (pos : ∀ᵐ u ∂μ, 0 < u) :
    R b * (∫ u, F u ∂μ) ≤ ∫ u, R u*F u ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) hj
  filter_upwards [pos] with u hu
  rcases le_total u b with h|h
  · exact mul_le_mul_of_nonneg_right (dec hu hb h) ((sgn u hu).1 h)
  · exact mul_le_mul_of_nonpos_right (dec hb hu h) ((sgn u hu).2 h)

theorem tails :
    27*(3:ℚ)^3 < 2*8^3 ∧ 64^2 < ((8:ℚ)/3)^9 ∧
    (5:ℚ)/2*12^2*(12^2+3*12+3) ≤ 66000 ∧
    7*(64:ℚ)^(-2:ℤ) < 1/2 := by norm_num

#print axioms factor
#print axioms geometricStrict
#print axioms blockStrict
#print axioms window
#print axioms orderRatio
#print axioms pairStep
#print axioms products
#print axioms chord
#print axioms crossing
#print axioms tails

end Checkerboard
end
