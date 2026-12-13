import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite algebra for electric flux on a periodic Wilson lattice.

The winding lower bound holds for all integer lists with the required sum,
including lists with negative entries. The lifted paths, weighted resolvent
estimate, limiting action and kernel comparisons are analytic arguments. -/

open Finset
set_option autoImplicit false
noncomputable section
namespace ElectricPath

theorem integerSupport (N p m : ℤ) (low : 0 ≤ p) (high : p ≤ N) :
    p+(N-2*p)*m ≤ |N*m-p| := by
  by_cases h : m ≤ 0
  · have s : 0 ≤ (N-p)*(-m) :=
      mul_nonneg (by omega) (by omega)
    nlinarith [neg_le_abs (N*m-p)]
  · have s : 0 ≤ p*(m-1) := mul_nonneg low (by omega)
    nlinarith [le_abs_self (N*m-p)]

theorem orderedWindings {ι : Type} (s : Finset ι) (m : ι → ℤ)
    {p : ℤ} (tot : ∑ i ∈ s, m i = p) (low : 0 ≤ p) (high : p ≤ (s.card : ℤ)) :
    2*p*(s.card-p) ≤ ∑ i ∈ s, ∑ j ∈ s, |m i - m j| := by
  have row (i : ι) :
      p+((s.card : ℤ)-2*p)*m i ≤ ∑ j ∈ s, |m i - m j| := by
    have eq : ∑ j ∈ s, (m i-m j) = (s.card : ℤ)*m i-p := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, tot]
    apply (integerSupport _ _ _ low high).trans
    rw [← eq]
    exact abs_sum_le_sum_abs _ _
  calc
    _ = ∑ i ∈ s, (p+((s.card : ℤ)-2*p)*m i) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, tot]
      ring
    _ ≤ _ := sum_le_sum (fun i _ => row i)

theorem attained {ι : Type} (s : Finset ι) (m : ι → ℤ)
    {p : ℤ} (tot : ∑ i ∈ s, m i = p) (bits : ∀ i ∈ s, m i = 0 ∨ m i = 1) :
    ∑ i ∈ s, ∑ j ∈ s, |m i - m j| = 2*p*(s.card-p) := by
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (m i + m j - 2*m i*m j) := by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro j hj
      rcases bits i hi with h|h <;> rcases bits j hj with k|k <;> rw [h,k] <;> decide
    _ = _ := by
      simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
        ← sum_mul, tot]
      ring

theorem nearestCost (N p : ℤ) (l : 2 ≤ p) (r : p ≤ N-2) :
    2*(N-2) ≤ p*(N-p) := by
  nlinarith [mul_nonneg (show 0 ≤ p-2 by omega) (show 0 ≤ N-2-p by omega)]

theorem pairSpeeds {ι : Type} (s : Finset ι) (v : ι → ℝ)
    (tot : ∑ i ∈ s, v i = 0) :
    ∑ i ∈ s, ∑ j ∈ s, (v i-v j)^2 = 2*s.card*∑ i ∈ s, (v i)^2 := by
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    tot, mul_zero, sub_zero]
  ring

theorem actionSquare (v r : ℝ) :
    v^2/2 + r^2/2 - v*r = (v-r)^2/2 := by ring

theorem actionLower (v r : ℝ) : v*r ≤ v^2/2 + r^2/2 := by
  linarith [actionSquare v r, sq_nonneg (v-r)]

theorem rowShift (v x y : ℝ) :
    (v+y-x)^2/2 = (y-x)^2/2 + v^2/2 + v*(y-x) := by ring

theorem tiltTelescopes (v : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, v*(x (i+1)-x i) = v*(x n-x 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

theorem ratioPhase (x : ℝ) :
    2-2*Real.cos (2*x) = 4*Real.sin x ^ 2 := by
  rw [Real.cos_two_mul]
  linarith [Real.sin_sq_add_cos_sq x]

theorem perturbation (b g t : ℝ) (hg : 0 < g) (hb : 4*b ≤ g) :
    g*(2*b*t-(g-2*b)*t^2) ≤ 2*b^2 := by
  have k : 0 ≤ g*(g-4*b)*t^2 :=
    mul_nonneg (mul_nonneg hg.le (by linarith)) (sq_nonneg _)
  nlinarith [sq_nonneg (g*t-2*b)]

theorem resolve {A : Type} [Ring A] (x y X Y : A)
    (hx : X*x = 1) (hy : y*Y = 1) : X-Y = X*(y-x)*Y := by
  rw [mul_sub, sub_mul, mul_assoc X y, hx, hy, one_mul, mul_one]

#print axioms integerSupport
#print axioms orderedWindings
#print axioms attained
#print axioms nearestCost
#print axioms pairSpeeds
#print axioms actionSquare
#print axioms actionLower
#print axioms rowShift
#print axioms tiltTelescopes
#print axioms ratioPhase
#print axioms perturbation
#print axioms resolve
end ElectricPath
end
