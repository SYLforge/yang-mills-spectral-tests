import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Algebra in the reduction of the Wilson transfer at fixed spatial size.
The geometry, analytic remainders, localization and existence of the eigenbasis
are separate mathematical arguments. In particular this file assumes no new
axioms asserting the spectral reduction. -/

open Finset
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
namespace SlowModes

section Reduction
variable {A : Type} [Ring A] {T P R : A}

def change (P R Y : A) : A := -(R*Y*P) + P*Y*R

theorem removeOff (Y : A) (htp : T*P = 0) (hpt : P*T = 0)
    (htr : T*R = 1-P) (hrt : R*T = 1-P) :
    Y + (T * change P R Y - change P R Y * T) =
      P*Y*P + (1-P)*Y*(1-P) := by
  unfold change
  rw [mul_add, mul_neg, ← mul_assoc T, ← mul_assoc T, htr,
      ← mul_assoc T, ← mul_assoc T, htp, add_mul, neg_mul,
      mul_assoc (R*Y) P, hpt, mul_assoc (P*Y) R, hrt]
  noncomm_ring

theorem genLeft (Y : A) (hpp : P*P = P) (hpr : P*R = 0) :
    P * change P R Y = P*Y*R := by
  unfold change
  simp only [mul_add, mul_neg, ← mul_assoc, hpr, hpp, zero_mul, neg_zero, zero_add]

theorem genRight (Y : A) (hpp : P*P = P) (hrp : R*P = 0) :
    change P R Y * P = -(R*Y*P) := by
  unfold change
  rw [add_mul, neg_mul, mul_assoc (R*Y), hpp, mul_assoc (P*Y), hrp, mul_zero, add_zero]

def comm (A₁ A₂ : A) : A := A₁*A₂-A₂*A₁

theorem secondBlock (Y : A) (hpp : P*P = P) (hrp : R*P = 0) (hpr : P*R = 0)
    (htp : T*P = 0) (hpt : P*T = 0) (hrt : R*T = 1-P) :
    let S := change P R Y
    P * (comm Y S + comm Y S + comm (comm T S) S) * P =
      -(P*Y*R*Y*P) - P*Y*R*Y*P := by
  let S := change P R Y
  have left : P*S = P*Y*R := genLeft Y hpp hpr
  have right : S*P = -(R*Y*P) := genRight Y hpp hrp
  have lin : P*comm Y S*P = -(P*Y*R*Y*P) - P*Y*R*Y*P := by
    unfold comm
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc P S, left,
        mul_assoc (P*Y) S, right]
    noncomm_ring
  have pivot : P*S*T*S*P = -(P*Y*R*Y*P) := by
    rw [left, mul_assoc (P*Y), hrt, mul_assoc _ S, right]
    have k : (1-P)*R = R := by rw [sub_mul, one_mul, hpr, sub_zero]
    rw [mul_neg, ← mul_assoc _ (R*Y), ← mul_assoc _ R, mul_assoc (P*Y) (1-P), k]
  have quad : P*comm (comm T S) S*P = P*Y*R*Y*P + P*Y*R*Y*P := by
    calc
      _ = P*T*S*S*P - P*S*T*S*P - P*S*T*S*P + P*S*S*(T*P) := by
        unfold comm
        noncomm_ring
      _ = _ := by rw [hpt, htp, pivot]; noncomm_ring
  change P * (comm Y S + comm Y S + comm (comm T S) S) * P = _
  rw [mul_add, mul_add, add_mul, add_mul, lin, quad]
  noncomm_ring
end Reduction

-- A weighted localization identity before applying a Schur bound.
theorem kernelPair (x y p q : ℝ) :
    (p^2*x*y + x*q^2*y) - 2*(p*x)*(q*y) = (p-q)^2*x*y := by ring

theorem localizedKernel {ι : Type} (s : Finset ι) (K : ι → ι → ℝ)
    (hs : ∀ i j, K i j = K j i) (p u : ι → ℝ) :
    2*((∑ i ∈ s, ∑ j ∈ s, (p i)^2*u i*K i j*u j) -
       (∑ i ∈ s, ∑ j ∈ s, (p i*u i)*K i j*(p j*u j))) =
       ∑ i ∈ s, ∑ j ∈ s, (p i-p j)^2*u i*K i j*u j := by
  have sw : (∑ i ∈ s, ∑ j ∈ s, (p i)^2*u i*K i j*u j) =
            ∑ i ∈ s, ∑ j ∈ s, u i*K i j*((p j)^2*u j) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [hs i j]
    ring
  rw [mul_sub, two_mul]
  conv_lhs => lhs; rhs; rw [sw]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  ring

theorem variance {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) (w : ι → ℝ) (f : ι → H) (x : H) (hw : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * ‖f i‖^2 - ‖∑ i ∈ s, w i • f i‖^2 =
      (∑ i ∈ s, w i * ‖f i-x‖^2) - ‖(∑ i ∈ s, w i • f i)-x‖^2 := by
  simp only [norm_sub_sq_real, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    ← sum_mul, hw, one_mul, sum_inner, real_inner_smul_left]
  have eq : (∑ i ∈ s, w i * (2 * ⟪f i,x⟫_ℝ)) =
           2 * ∑ i ∈ s, w i * ⟪f i,x⟫_ℝ := by
    rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [eq]
  ring

theorem weightedLoss {a b K : ℝ} (ha : 0 ≤ a) (hk : 1 ≤ K)
    (bd : b^2 ≤ K*(a*(b+a)+a^2)) : b ≤ 3*K*a := by
  by_contra! t
  have hn : 0 ≤ K*a := mul_nonneg (by linarith) ha
  have t1 : K*a < b := by linarith
  have t2 : a ≤ b := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left t2 hn, mul_lt_mul_of_pos_right t
      (show 0 < b by linarith)]

theorem heatLoss (v : ℝ) : v * Real.exp (-v) ≤ 1 - Real.exp (-v) := by
  have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) (Real.exp_pos (-v)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hv
  linarith

theorem smoothing {v w r : ℝ} (hr : 0 ≤ r)
    (comp : w ≤ (1+r)*v) :
    w * Real.exp (-v) ≤ 1 - Real.exp (-v) + r := by
  calc
    _ ≤ (1+r)*v * Real.exp (-v) := mul_le_mul_of_nonneg_right comp (Real.exp_pos _).le
    _ = (1+r)*(v*Real.exp (-v)) := by ring
    _ ≤ (1+r)*(1-Real.exp (-v)) :=
        mul_le_mul_of_nonneg_left (heatLoss v) (by linarith)
    _ ≤ _ := by nlinarith [mul_nonneg hr (Real.exp_pos (-v)).le]

theorem variational {d m a C μ : ℝ} (ha : 0 ≤ a)
    (lo : a*(1-m-d) ≤ d+C*a^2) (loss : m+d ≤ C*a) (obs : d ≤ μ+C*a^2) :
    a-3*C*a^2 ≤ μ := by
  nlinarith [mul_le_mul_of_nonneg_left loss ha]

theorem spectralTail {n : ℕ} {l t : ℝ}
    (hl : 0 ≤ l) (hu : l ≤ t) :
    l^(n+2) ≤ t^n*l^2 := by
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hu n) (sq_nonneg l)

#print axioms removeOff
#print axioms genLeft
#print axioms genRight
#print axioms secondBlock
#print axioms kernelPair
#print axioms localizedKernel
#print axioms variance
#print axioms weightedLoss
#print axioms heatLoss
#print axioms smoothing
#print axioms variational
#print axioms spectralTail
end SlowModes
end
