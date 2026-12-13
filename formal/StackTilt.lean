import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Kernel iteration, diagonal tilts and constants for stacks of parallel loops.
The kernel lemmas concern arbitrary finite state spaces with weights.
They do not formalize the infinite dimensional Schatten inequality.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace StackTilt

section Cycles
variable {I : Type} [Fintype I]

def chain (w : I → ℝ) (a : I → I → ℝ) : ℕ → I → I → ℝ
  | 0 => a
  | n+1 => fun i j => ∑ k, w k * a i k * chain w a n k j

theorem tilt (w b : I → ℝ) (a : I → I → ℝ) (hb : ∀ i, b i ≠ 0)
    (n : ℕ) (i j : I) :
    chain w (fun x y => b x / b y * a x y) n i j = b i / b j * chain w a n i j := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [chain, chain, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [ih]
    field_simp [hb]

theorem majorant (w : I → ℝ) (a g : I → I → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (hg : ∀ i j, 0 ≤ g i j)
    (h : ∀ i j, |a i j| ≤ c * g i j) (n : ℕ) (i j : I) :
    |chain w a n i j| ≤ c^(n+1) * chain w g n i j := by
  induction n generalizing i with
  | zero => simpa [chain] using h i j
  | succ n ih =>
    rw [chain, chain, mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [abs_mul, abs_mul, abs_of_nonneg (hw k)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (h i k) (hw k)) (ih k)
      (abs_nonneg _) (mul_nonneg (hw k) (mul_nonneg hc (hg i k)))).trans
    exact le_of_eq (by ring)

theorem traceMajorant (w : I → ℝ) (a g : I → I → ℝ) (c : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (hg : ∀ i j, 0 ≤ g i j)
    (h : ∀ i j, |a i j| ≤ c * g i j) (n : ℕ) :
    |∑ i, w i * chain w a n i i| ≤ c^(n+1) * ∑ i, w i * chain w g n i i := by
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (hw i), mul_left_comm (c^(n+1))]
  exact mul_le_mul_of_nonneg_left (majorant w a g c hw hc hg h n i i) (hw i)
end Cycles

theorem addConstant (y : ℝ) (hy : 0 ≤ y) : 1 + y * Real.exp y ≤ Real.exp (2*y) := by
  rw [two_mul, Real.exp_add]
  have h := Real.add_one_le_exp y
  nlinarith [Real.one_le_exp hy, mul_le_mul_of_nonneg_right h (Real.exp_pos y).le]

theorem binLower {a k n c η : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (hu : k ≤ 2*a) (hn : η*a*k-1 ≤ n) :
    c*η*k^2-2*c ≤ n*c*k/a := by
  apply (le_div_iff₀ ha).mpr
  nlinarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hc hk),
             mul_le_mul_of_nonneg_left hu hc]

theorem binUpper {a k n η : ℝ} (ha : 0 < a) (hn : n ≤ η*a*k) (hp : 0 ≤ n) :
    n^2/a^2 ≤ η^2*k^2 := by
  apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
  apply (pow_le_pow_left₀ hp hn 2).trans
  exact le_of_eq (by ring)

theorem sumSquares (m : ℕ) :
    6 * (∑ i ∈ range m, (i : ℝ)^2) = (m:ℝ)*(m-1)*(2*m-1) := by
  induction m with
  | zero => simp
  | succ m h =>
    rw [sum_range_succ, mul_add, h, Nat.cast_succ]
    ring

theorem triangleCount (m : ℕ) :
    (∑ i ∈ range m, (i : ℝ)^2) + (∑ i ∈ range (m+1), (i : ℝ)^2) =
        (2*(m:ℝ))^3/12+(2*m)/6 := by
  have h := sumSquares (m+1)
  rw [Nat.cast_succ] at h
  linarith [sumSquares m]

theorem vertical {v : ℝ} (hv : 0 < v) :
    (v^3/12 + v/6)/v^2 = v/12+1/(6*v) ∧
    (v^3/12 + v/6)/v^3 = 1/12+1/(6*v^2) := by
  constructor <;> field_simp

theorem horizontal {v : ℝ} (hv : 0 < v) :
    ((v/2+1)*(v+1)/(6*(v/2))+(v-1)*(2*v-1)/(6*v))/(v/2) = 1+1/v^2 := by
  field_simp
  ring

end StackTilt

#print axioms StackTilt.tilt
#print axioms StackTilt.majorant
#print axioms StackTilt.traceMajorant
#print axioms StackTilt.addConstant
#print axioms StackTilt.binLower
#print axioms StackTilt.binUpper
#print axioms StackTilt.sumSquares
#print axioms StackTilt.triangleCount
#print axioms StackTilt.vertical
#print axioms StackTilt.horizontal
