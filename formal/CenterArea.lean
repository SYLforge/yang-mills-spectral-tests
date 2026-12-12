import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite inequalities used with cyclic center charges. Nonnegativity
of the partial Fourier sums comes from the rotated transfer argument. -/
set_option autoImplicit false
open Finset
namespace CenterArea

variable {I J : Type}

theorem singleton (s : Finset I) (w : I → ℝ) (z : I → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖∑ i ∈ s, (w i : ℂ) * z i‖ ≤ ∑ i ∈ s, w i := by
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw i hi)]
  exact mul_le_of_le_one_right (hw i hi) (hz i hi)

theorem six (a b p : ℝ) (h : a ≤ b) (hp : 0 ≤ p)
    (hu : 3*b*(1-(-1)) ≤ 1-p) : 6*a ≤ 1 := by
  linarith

theorem nine (a b c p : ℝ) (h : a ≤ b) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hc : c ≤ -1/2) (hu : 6*b*(1-c) ≤ 1-p) : 9*a ≤ 1 := by
  nlinarith [mul_nonneg hb (sub_nonneg.mpr hc)]

-- The occupation in a nontrivial sector at the longer period, using
-- the relative weights x at the shorter period and r extra powers.
theorem cooler (s : Finset I) (x : I → ℝ) (c K : ℝ) (r : ℕ)
    (hc : 0 ≤ c) (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ c)
    (ht : ∑ i ∈ s, x i ≤ K) :
    ∑ i ∈ s, x i ^ (r+1) ≤ c^r*K := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg hc _))
  rw [mul_sum]
  refine sum_le_sum ?_
  intro i hi
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i hi).1 (hx i hi).2 r) (hx i hi).1

-- A signed extrapolation with a positive part split into a finite
-- head and a small tail. The negative measure has no rank assumption.
theorem oneSided (s : Finset I) (v : Finset J) (a P : I → ℝ) (b Q : J → ℝ)
    (u : Finset I) (sub : u ⊆ s) (e : I → ℝ)
    (head : ∀ i ∈ s, i ∉ u → a i = P i)
    (tail : ∀ i ∈ u, a i - P i ≤ e i)
    (lower : ∀ j ∈ v, Q j ≤ b j) :
    ∑ i ∈ s, a i - ∑ j ∈ v, b j ≤
      (∑ i ∈ s, P i - ∑ j ∈ v, Q j) + ∑ i ∈ u, e i := by
  classical
  have t : (∑ i ∈ s, a i)-(∑ i ∈ s, P i) ≤ ∑ i ∈ u, e i := by
    rw [← sum_sub_distrib]
    have eq := sum_subset sub (f := fun i => a i-P i)
      (fun i hi h => sub_eq_zero.mpr (head i hi h))
    rw [← eq]
    exact sum_le_sum tail
  linarith [sum_le_sum lower]

theorem deficit (a b u v : ℝ) (hu : a ≤ 1) (hv : b ≤ 1) (h : 1-a ≤ u) (g : 1-b ≤ v) :
    1-a*b ≤ u+v := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem narrow :
    (1+2*(1/4096:ℝ))^2*(1/4096)+2*(1/4096)*3*(2+2*(1/4096))
        < 16*(1/4096) := by norm_num

theorem amplification (C : ℝ) (hc : C ≤ 2^300) :
    9*C + (1+C) ≤ 2^304 := by
  have h : (1:ℝ) ≤ 2^300 := one_le_pow₀ (by norm_num)
  rw [show 304 = 300 + 4 by decide, pow_add, show (2:ℝ)^4 = 16 by norm_num]
  have e : ∀ a : ℝ, 1 ≤ a → C ≤ a → 9*C+(1+C) ≤ a*16 := by
    intro a ha he
    linarith
  exact e _ h hc

theorem squareBudget (x : ℝ) :
    1024+2048*(4*x) ≤ 4*((1024+2048*x)-2*304)-6*4 := by
  linarith

theorem squareOne (x : ℝ) :
    7+7*(4*x) ≤ 4*((7+7*x)-5)-6*(3/100000) := by linarith

theorem singleArea (L : ℝ) :
    280000*L^2*7 = (1400*L)^2 := by ring

theorem areaMultiple (s n : ℝ) :
    2048*s^2*n^2 = 2*(32*s*n)^2 := by ring

#print axioms singleton
#print axioms six
#print axioms nine
#print axioms cooler
#print axioms oneSided
#print axioms deficit
#print axioms narrow
#print axioms amplification
#print axioms squareBudget
#print axioms squareOne
#print axioms singleArea
#print axioms areaMultiple
end CenterArea
