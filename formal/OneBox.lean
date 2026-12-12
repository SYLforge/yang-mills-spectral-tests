import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Some finite algebra and comparison inequalities for "An information
test on one Wilson torus". Analytic entropy and field theory are external. -/
set_option autoImplicit false
open Finset
namespace OneBox

variable {I : Type}

-- Symmetrization of the purity derivative. Use z i = log (p i)
-- at strictly positive entries and omit zero weights.
theorem pairs (S : Finset I) (p z : I → ℝ) (hn : ∑ i ∈ S, p i = 1) :
    (∑ i ∈ S, ∑ j ∈ S, p i*p j*(p i-p j)*(z i-z j)) =
      2*((∑ i ∈ S, p i^2*z i) - (∑ i ∈ S, p i^2)*(∑ i ∈ S, p i*z i)) := by
  have sep (a b : I → ℝ) :
      (∑ i ∈ S, ∑ j ∈ S, a i*b j) = (∑ i ∈ S, a i)*(∑ j ∈ S, b j) := by
    simp only [← mul_sum, ← sum_mul]
  have point (i j : I) :
      p i*p j*(p i-p j)*(z i-z j) =
      (p i^2*z i)*p j - p i^2*(p j*z j) - (p i*z i)*p j^2 + p i*(p j^2*z j) := by ring
  simp only [point, sum_add_distrib, sum_sub_distrib]
  rw [sep (fun i => p i^2*z i) p, sep (fun i => p i^2) (fun i => p i*z i),
      sep (fun i => p i*z i) (fun i => p i^2), sep p (fun i => p i^2*z i), hn]
  ring

-- x is the true largest weight and y its binary lower bound at purity P.
theorem ratio (P x y : ℝ) (hP : 0 ≤ P) (hP' : P ≤ 1)
    (hy : P ≤ y) (h : y ≤ x) :
    y*(1-y)*(P-x^2) ≤ x*(1-x)*(P-y^2) := by
  have a : 0 ≤ (x-P)*(y-P) + P*(1-P) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (hy.trans h)) (sub_nonneg.mpr hy))
      (mul_nonneg hP (by linarith))
  linarith [mul_nonneg (sub_nonneg.mpr h) a]

theorem weighted (p P : ℝ) (h : p < 1) :
    p*(1-p)*(p-(P-p^2)/(1-p)) = p*(p-P) := by
  have d : 1-p ≠ 0 := by linarith
  have e := div_mul_cancel₀ (P-p^2) d
  linarith [congrArg (fun x : ℝ => p*x) e]

-- An increasing derivative denominator on 0 ≤ r ≤ 1/4.
theorem denominator (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/4) :
    x*(1-x)*((1+y)*(1+y^2)) ≤ y*(1-y)*((1+x)*(1+x^2)) := by
  have hy0 : 0 ≤ y := hx.trans h
  have hu : 0 ≤ 1 - x - y - 2*x*y - x*y*(x+y) + x^2*y^2 := by
    have hxy : 0 ≤ x*y := mul_nonneg hx hy0
    have small : x*y ≤ 1/16 := by nlinarith
    have last : x*y*(x+y) ≤ 1/32 := by
      nlinarith [mul_nonneg hxy (show 0 ≤ 1/2-(x+y) by linarith)]
    linarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  linarith [mul_nonneg (sub_nonneg.mpr h) hu]

-- One step of the log-odds barrier. No infinite series is used.
theorem carry (x y s c m : ℝ) (hs : 1 ≤ s) (hc : 0 ≤ c)
    (h : m*s+c*(1+1/s) ≤ x)
    (step : (1+1/s)*(x-c/s) ≤ y) :
    m*(s+1)+c*(1+1/(s+1)) ≤ y := by
  have hp : 0 < s := by linarith
  have hplus : 0 < s+1 := by linarith
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+1/s by positivity)
  have h2 : 1/(s+1) ≤ 1/s := one_div_le_one_div_of_le hp (by linarith)
  have hx := mul_le_mul_of_nonneg_left h2 hc
  have he : (1:ℝ)/s*s = 1 := div_mul_cancel₀ _ hp.ne'
  have hm := congrArg (fun x : ℝ => m*x) he
  simp only [div_eq_mul_inv] at *
  linarith only [h1,hm,hx,step]

#print axioms pairs
#print axioms ratio
#print axioms weighted
#print axioms denominator
#print axioms carry
end OneBox
