import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lemmas used in the two-link estimate. The group integrals,
the interval computation and the topological existence argument are external. -/
set_option autoImplicit false
open Finset
namespace ThreeColor

variable {I : Type}

-- Pair copies of a scalar variable with unnormalised positive weights.
theorem pairMoment (s : Finset I) (p x : I → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, p i * p j * (x i-x j)^2) =
    2*((∑ i ∈ s, p i)*(∑ j ∈ s, p j*(x j)^2)-(∑ i ∈ s, p i*x i)^2) := by
  have terms (i j : I) :
      p i*p j*(x i-x j)^2 =
      (p i*x i^2)*p j+p i*(p j*x j^2)-2*((p i*x i)*(p j*x j)) := by ring
  simp only [terms, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

-- Variance of an interpolation in one coordinate.
theorem vertexCost (x l u : ℝ) (e : x = u*l) :
    (1-u)*x^2+u*(l-x)^2 ≤ l^2/4 := by
  rw [e]
  nlinarith [sq_nonneg ((u-1/2)*l)]

-- A continuous selection may be made from locally constant candidates.
theorem combo (s : Finset I) (w a : I → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, a i ≤ b) :
    ∑ i ∈ s, w i * a i ≤ b := by
  calc
    _ ≤ ∑ i ∈ s, w i * b := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (ha i hi) (hw i hi)
    _ = b := by rw [← sum_mul,hn,one_mul]

-- Bound on an initially projected shift, then slack in both constraints.
theorem inactive (e r op f : ℝ) (he : e ≤ 1/25+27/200*(6/5)*e)
    (hr : r ≤ 6/5*e) (ho : op ≤ 6/5*(5+13/25)+7/4*r)
    (hf : -(3*(6/5))-r ≤ f) :
    e ≤ 20/419 ∧ op < 27/4 ∧ -(11/3) < f := by
  constructor
  · linarith
  constructor <;> linarith

-- Domination of a shifted marginal by an exponential tilt.
theorem shiftCost (a u v : ℝ)
    (ht : v ≤ u+a) (ha : a ≤ 1/25 * (6/5) * (20/419)) :
    v-u ≤ 1/25*(6/5)*(20/419) := by linarith

-- For any y write x = D_c^(-1) q and z = y-x. Here X=H[x],
-- R=norm(z)^2 and B is the cross term H[x,z]. This estimate keeps
-- the high-mode correction evaluated at x rather than the full y.
theorem residual (c h X R B : ℝ) (hc : h < c) (hn : 0 ≤ h) (hX : 0 ≤ X)
    (hR : 0 ≤ R) (hb : B^2 ≤ h*X*R) :
    X+2*B+h*R-c*R ≤ c/(c-h)*X := by
  have gap : 0 < c-h := sub_pos.mpr hc
  have cross : 2*B*(c-h) ≤ h*X+(c-h)^2*R := by
    by_cases better : 2*B*(c-h) ≤ h*X+(c-h)^2*R
    · exact better
    by_cases hpos : R = 0
    · subst R
      have z : B=0 := by nlinarith [sq_nonneg B]
      nlinarith [mul_nonneg hn hX]
    have strict := mul_lt_mul_of_pos_right (lt_of_not_ge better)
      (lt_of_le_of_ne hR (Ne.symm hpos))
    nlinarith [sq_nonneg ((c-h)*R-B)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ gap).mpr
  nlinarith

theorem operatorStep (c h X R B d q y u : ℝ)
    (hc : h < c) (hn : 0 ≤ h) (hX : 0 ≤ X)
    (hR : 0 ≤ R) (hb : B^2 ≤ h*X*R)
    (base : 2*q-y ≤ d + (X+2*B+h*R-c*R))
    (certificate : d+c/(c-h)*X ≤ u) :
    2*q-y ≤ u := by
  linarith [residual c h X R B hc hn hX hR hb]

theorem expBound (x : ℝ) (hx : x < 1) : Real.exp x ≤ 1/(1-x) := by
  have pos : 0 < 1-x := by linarith
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have hv : (1-x) ≤ (Real.exp x)⁻¹ := by linarith
  rw [le_div_iff₀ pos]
  simpa [ne_of_gt (Real.exp_pos x)] using
    mul_le_mul_of_nonneg_left hv (Real.exp_pos x).le

theorem covariance :
    123/1000 * Real.exp (1/12) < 27/200 := by
  linarith [expBound (1/12) (by norm_num)]

theorem angle (x : ℝ)
    (hx : x ≤ (27/200)/24+(6/5)*(1/25)*(20/419)) :
    31/250 * Real.exp x < 1/8 := by
  have h1 : x < 1/125 := by linarith
  have h2 := (Real.exp_lt_exp.mpr h1).trans_le (expBound (1/125) (by norm_num))
  linarith

theorem weighted :
    let z : ℝ := 33/25
    let g : ℝ := 1+653/400-18/7
    3/50 < g ∧ 1/500 < g - (z^2+1/z^2-2+2*(z+1/z-2))/8 := by
  norm_num

theorem areaStep (a b e x : ℝ) (hu : a ≤ 5) (hv : b ≤ 1/1000)
    (he : 7+61*x ≤ e) :
    7+61*(4*x) ≤ 4*(e-a)-6*b ∧ 61*x ≤ e-a-2*b := by
  constructor <;> linarith

#print axioms pairMoment
#print axioms vertexCost
#print axioms combo
#print axioms inactive
#print axioms shiftCost
#print axioms residual
#print axioms operatorStep
#print axioms expBound
#print axioms covariance
#print axioms angle
#print axioms weighted
#print axioms areaStep
end ThreeColor
