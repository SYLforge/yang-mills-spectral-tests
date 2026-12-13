import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
Finite identities for time reversal, conditional drift and the diffusion recursion.
The sign of the lag terms, when used, is an explicit input to the Hilbert space lemma.
-/

set_option autoImplicit false
open Finset
open scoped InnerProductSpace
noncomputable section
namespace ColumnProcess

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem reverseEdge (Z R : H →ₗ[ℝ] H) (u v : H) (h : ∀ x, Z (R x) = x) :
    u - Z v = -Z (v - R u) := by
  rw [map_sub,h]
  abel

theorem reverseMean (M N : H →ₗ[ℝ] H) (x y : H) :
    (M y - x) - M (N x - y) =
           (2:ℝ) • (M y - x) + (x - M (N x)) := by
  rw [map_sub]
  module

theorem driftSum (W M N : ℕ → H →ₗ[ℝ] H) (p : ℕ → H)
    (hw : ∀ i x, W (i+1) x = W i (M i x)) (n : ℕ) :
    (∑ i ∈ range n, W i ((M i (p (i+1))-p i)-M i (N i (p i)-p (i+1)))) =
        (2:ℝ) • (W n (p n)-W 0 (p 0)) +
           ∑ i ∈ range n, W i (p i - M i (N i (p i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ, reverseMean, map_add, map_smul,
        map_sub, hw]
    module

theorem negativeLags (f : ℕ → H) (h : ∀ i j, i < j → ⟪f i, f j⟫_ℝ ≤ 0) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖^2 ≤ ∑ i ∈ range n, ‖f i‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have v : (∑ i ∈ range n, ⟪f i,f n⟫_ℝ) ≤ 0 :=
      sum_nonpos (fun i hi => h i n (mem_range.mp hi))
    rw [sum_range_succ,sum_range_succ,norm_add_sq_real,sum_inner]
    linarith

theorem variance (v m p : H) :
    ‖v-p‖^2 = ‖m-p‖^2 + ‖v-m‖^2 + 2*⟪v-m, m-p⟫_ℝ := by
  rw [show v-p=v-m+(m-p) by abel,norm_add_sq_real]
  ring

theorem errorIntegral (e : ℕ → H) {h ε : ℝ}
    (ha : 0 ≤ h) (hb : h ≤ 1) (hp : 0 ≤ ε)
    (n : ℕ) (hres : ∀ k ≤ n, ‖e k + h • (∑ i ∈ range k, e i)‖ ≤ ε) :
    ‖h • (∑ i ∈ range n, e i)‖ ≤ ε := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    specialize ih (fun i hi => hres i (Nat.le_succ_of_le hi))
    rw [sum_range_succ]
    let p := ∑ i ∈ range n, e i
    change ‖h • (p+e n)‖ ≤ ε
    have id : h • (p+e n) = (1-h) • (h • p) + h • (e n+h • p) := by module
    rw [id]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul h (e n + _),Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg ha]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hb))
      (mul_le_mul_of_nonneg_left (hres n (Nat.le_succ n)) ha)).trans
    exact le_of_eq (by ring)

theorem stable (e : ℕ → H) {h ε : ℝ} (ha : 0 ≤ h) (hb : h ≤ 1) (hp : 0 ≤ ε)
    (n : ℕ) (hres : ∀ k ≤ n, ‖e k + h • (∑ i ∈ range k, e i)‖ ≤ ε) :
    ‖e n‖ ≤ 2*ε := by
  have v := errorIntegral e ha hb hp n hres
  have d := norm_sub_le (e n+h • (∑ i ∈ range n, e i)) (h • (∑ i ∈ range n, e i))
  rw [add_sub_cancel_right] at d
  linarith [hres n (le_refl n)]

theorem twistedStep (a b c : ℝ) (ha : a^2 ≤ b*c) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    2*a ≤ b+c := by nlinarith [sq_nonneg (b-c)]

theorem escape {p k : ℝ} (hk : 0 ≤ k) (h : k*(1-p) ≤ p) :
    k/(1+k) ≤ p := by
  apply (div_le_iff₀ (by linarith : 0 < 1+k)).mpr
  linarith

theorem twoRates (a b c d e : ℝ) (h : a = 3*(b-c)) (k : d = a+4*(b+c-2*e)) :
    (a+3*d)/4 = 6*(b-e) := by linarith

end ColumnProcess

#print axioms ColumnProcess.reverseEdge
#print axioms ColumnProcess.reverseMean
#print axioms ColumnProcess.driftSum
#print axioms ColumnProcess.negativeLags
#print axioms ColumnProcess.variance
#print axioms ColumnProcess.errorIntegral
#print axioms ColumnProcess.stable
#print axioms ColumnProcess.twistedStep
#print axioms ColumnProcess.escape
#print axioms ColumnProcess.twoRates
