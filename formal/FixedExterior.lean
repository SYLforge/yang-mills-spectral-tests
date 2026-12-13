import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two unequal row prices in the projection argument and
a finite normalized-kernel consequence of the rectangle comparison. -/
set_option autoImplicit false
open Finset
namespace FixedExterior

variable {I : Type}

theorem lines (a b x y u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    (a^2+b^2)*x*y ≤ (a/b+b/a)/2*(a^2*(v/u)*x^2+b^2*(u/v)*y^2) := by
  have eq : 0 ≤ (a^2+b^2)*(a*v*x-b*u*y)^2 := by positivity
  field_simp
  nlinarith

-- On this summand v_i=v_j. Redistributing the charges is still legal.
theorem remaining (a b u v : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v) :
    (8/7)*(a^2+b^2) -
        (1/56*(a^2+b^2)+1/8*((a/b+b/a)/2)*(a^2*(v/u)+b^2*(u/v))) ≤
        (a^2+b^2) := by
  have h := lines a b 1 1 u v ha hb hu hv
  norm_num at h
  linarith

theorem dualRow (x y u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2*x*y ≤ v/u*x^2+u/v*y^2 := by
  field_simp
  nlinarith [sq_nonneg (x*v-y*u)]

-- The checked comparison (8 I - A) x >= 8 b implies the desired margin.
theorem certificate (x b d : ℝ) (hx : 0 < x) (h : 8*(x-b) ≥ d) :
    d/(8*x) + b/x ≤ 1 := by
  field_simp
  linarith

theorem traceCost :
    let a : ℝ := 3574769/10^6
    let b : ℝ := 4527092/10^6
    4*(3*a^2/(17/100)+b^2/(7/100)) < 2200 := by norm_num

-- A Markov kernel with specified row and column normalizations.
theorem upper (s : Finset I) (w : I → ℝ) (p : I → I → ℝ) (x y : I)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (row : ∀ i, ∑ j ∈ s, w j*p i j = 1)
    (col : ∀ j, ∑ i ∈ s, w i*p i j = 1)
    (r : ℝ) (h : ∀ i ∈ s, ∀ j ∈ s, p x y*p i j ≤ r*p x j*p i y) :
    p x y ≤ r := by
  have a (i : I) (hi : i ∈ s) : p x y ≤ r*p i y := by
    calc
      _ = ∑ j ∈ s, w j*(p x y*p i j) := by
        simp_rw [show ∀ j, w j*(p x y*p i j) = p x y*(w j*p i j) by intro j; ring]
        rw [← mul_sum,row,mul_one]
      _ ≤ ∑ j ∈ s, w j*(r*p x j*p i y) := by
        exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (hw j hj)
      _ = _ := by
        simp_rw [show ∀ j, w j*(r*p x j*p i y) = (r*p i y)*(w j*p x j) by intro j; ring]
        rw [← mul_sum,row,mul_one]
  calc
    _ = ∑ i ∈ s, w i*p x y := by rw [← sum_mul,hn,one_mul]
    _ ≤ ∑ i ∈ s, w i*(r*p i y) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (a i hi) (hw i hi)
    _ = _ := by
      simp_rw [show ∀ i, w i*(r*p i y) = r*(w i*p i y) by intro i; ring]
      rw [← mul_sum,col,mul_one]

theorem coldTrace (s : Finset I) (w p : I → ℝ) (d : ℝ)
    (h : ∀ i ∈ s, p i ≤ Real.exp d) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hn : ∑ i ∈ s, w i=1) :
    ∑ i ∈ s, w i*p i ≤ Real.exp d := by
  calc
    _ ≤ ∑ i ∈ s, w i*Real.exp d :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = _ := by rw [← sum_mul,hn,one_mul]

theorem areaRecursion (u a b e : ℝ) (ha : a ≤ 9) (hb : b ≤ 1) (he : e ≤ 1) :
    14+420*(4*u) ≤ 4*((14+420*u)-a-b)-2*e ∧
    420*u ≤ (14+420*u)-a-b-e := by
  constructor <;> linarith

theorem coefficient : (420:ℝ)/(400*30)=7/200 := by norm_num

#print axioms lines
#print axioms remaining
#print axioms dualRow
#print axioms certificate
#print axioms traceCost
#print axioms upper
#print axioms coldTrace
#print axioms areaRecursion
#print axioms coefficient
end FixedExterior
