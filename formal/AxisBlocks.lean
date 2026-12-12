import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The transfer blocks and the scalar estimates of the rectangular test.
The classification of the spin configurations is an analytic input. -/
set_option autoImplicit false
open Finset
namespace AxisBlocks

variable {I J : Type} [Fintype I]

-- The allowed-layer space carries the all-ones block and an identity block.
noncomputable def evolve (x : I → ℝ) (y : J → ℝ) : (I → ℝ) × (J → ℝ) :=
  (fun _ => ∑ i, x i, y)

theorem positive [Fintype J] (x : I → ℝ) (y : J → ℝ) :
    0 ≤ (∑ i, x i * (evolve x y).1 i) + ∑ j, y j * (evolve x y).2 j := by
  simp only [evolve, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (sum_nonneg fun _ _ => mul_self_nonneg _)

theorem top (a : ℝ) :
    evolve (I:=I) (J:=J) (fun _ => a) (fun _ => 0) =
      (fun _ => (Fintype.card I:ℝ) * a, fun _ => 0) := by
  simp [evolve]

theorem complement (x : I → ℝ) (y : J → ℝ) (hx : ∑ i, x i = 0) :
    evolve x y = (fun _ => 0, y) := by
  simp [evolve,hx]

theorem upper (x : I → ℝ) (y : J → ℝ) (r : ℝ) (hr : 1 < r)
    (hx : ∀ i, (evolve x y).1 i = r*x i)
    (hy : ∀ j, (evolve x y).2 j = r*y j) :
    (∀ i j, x i = x j) ∧ (∀ j, y j = 0) := by
  constructor
  · intro i j
    apply mul_left_cancel₀ (show r ≠ 0 by linarith)
    rw [← hx,← hx]
    rfl
  · intro j
    have e : (1-r)*y j = 0 := by
      have h : y j = r*y j := hy j
      linarith
    exact (mul_eq_zero.mp e).resolve_left (by linarith)

-- A pressure along a single extended direction. b is its value at the
-- base point, v,w the two values after stretching the second coordinate.
theorem move (a b u v w x : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 4)
    (hb : 0 ≤ b) (old : 2*u-v ≤ b) (up : w ≤ a*u)
    (loss : a*v-x ≤ a*b) : 2*w-x ≤ 8*b := by
  nlinarith [mul_le_mul_of_nonneg_left old (by linarith : 0 ≤ a),
             mul_le_mul_of_nonneg_right ha' hb]

theorem square (t r c : ℝ) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hr' : r ≤ 2*t) (hc : c ≤ 2*r^2) : c ≤ 8*t^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 2*t-r by linarith) (show 0 ≤ 2*t+r by linarith)]

theorem iterate_bound (x : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hx : ∀ j, 0 ≤ x j) (step : ∀ j, x (j+1) ≤ B*(x j)^2) (n : ℕ) :
    B*x n ≤ (B*x 0)^(2^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul]
    calc
      _ ≤ B*(B*x n^2) := mul_le_mul_of_nonneg_left (step n) hB
      _ = (B*x n)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg hB (hx n)) ih _

#print axioms positive
#print axioms top
#print axioms complement
#print axioms upper
#print axioms move
#print axioms square
#print axioms iterate_bound
end AxisBlocks
