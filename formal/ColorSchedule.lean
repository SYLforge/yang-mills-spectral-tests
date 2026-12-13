import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Projection and reflection identities for a two-color Gaussian transition.
The conditional estimates for the Wilson measure are separate arguments.
-/

set_option autoImplicit false
open Finset Real
open scoped RealInnerProductSpace
noncomputable section
namespace ColorSchedule

def gain (x : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ range m, cos ((2:ℝ)^j*x)

theorem dyadic (x : ℝ) (m : ℕ) :
    (2:ℝ)^m*sin x*gain x m = sin ((2:ℝ)^m*x) := by
  induction m with
  | zero => simp [gain]
  | succ m ih =>
    have r : gain x (m+1) = gain x m*cos ((2:ℝ)^m*x) := by
      unfold gain
      rw [prod_range_succ]
    calc
      _ = 2*((2:ℝ)^m*sin x*gain x m)*cos ((2:ℝ)^m*x) := by
        rw [r,pow_succ]; ring
      _ = sin ((2:ℝ)^(m+1)*x) := by
        rw [ih,← sin_two_mul]
        congr 1
        ring

theorem normalized (x : ℝ) (m : ℕ) (h : 0 < sin x) :
    |gain x m| ≤ 1/((2:ℝ)^m*sin x) := by
  rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^m*sin x),mul_comm]
  have u := abs_sin_le_one ((2:ℝ)^m*x)
  rw [← dyadic,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^m*sin x)] at u
  exact u

def gaps : ℕ → ℕ
  | 0 => 0
  | m+1 => gaps m + 2^m

theorem cost (m : ℕ) : 1+gaps m=2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gaps, ← add_assoc, ih, pow_succ, Nat.mul_two]

theorem proj (a b : ℝ) :
    cos a*cos b + sin a*sin b = cos (a-b) := by rw [cos_sub]

theorem flipX (a b : ℝ) :
    2*cos (b-a)*cos a-cos b = cos (2*a-b) := by
  rw [show 2*a-b = a-(b-a) by ring, cos_sub a, cos_sub, sin_sub]
  nlinarith [congrArg (· * cos b) (sin_sq_add_cos_sq a)]

theorem flipY (a b : ℝ) :
    2*cos (b-a)*sin a-sin b = sin (2*a-b) := by
  rw [show 2*a-b = a-(b-a) by ring, sin_sub a, cos_sub, sin_sub]
  nlinarith [congrArg (· * sin b) (sin_sq_add_cos_sq a)]

def separation (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | n+1 => -(separation θ n) + (-1:ℝ)^(n+1)*θ

theorem accumulated (θ : ℝ) (j : ℕ) :
    separation θ j = (-1:ℝ)^j*((j:ℝ)+1)*θ := by
  induction j with
  | zero => simp [separation]
  | succ n ih =>
    rw [separation,ih,pow_succ]
    push_cast
    ring

theorem energy (x p : ℝ) :
    x^2-((1-p)*x)^2=(2*p-p^2)*x^2 := by ring

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem residual (x y : H) (h : ⟪x-y,y⟫=0) :
    ‖x-y‖^2+‖y‖^2=‖x‖^2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real]
  linarith

theorem mirror (x y : H) (h : ⟪x-y,y⟫=0) :
    ‖(2:ℝ) • y - x‖^2 = ‖x‖^2 := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real,real_inner_smul_left, real_inner_comm x, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem spent (n : ℕ) (e u : ℕ → ℝ) (h : ∀ i<n, e (i+1) + u i^2 = e i) :
    e n + ∑ i ∈ range n,u i^2 = e 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [sum_range_succ]
    linarith [h n (Nat.lt_succ_self n)]

theorem loss (q : ℝ) (m : ℕ) (h : 0≤q) (u : q≤1) :
    0 ≤ 1-q^(2*m) := by
  exact sub_nonneg.mpr (pow_le_one₀ h u)

theorem sign (a b : ℝ) :
    (a-b)^2+4*a*b = (a+b)^2 := by ring

theorem costOrder (r s : ℝ)
    (x : ℝ) (hx : x ≤ s^2) (y : ℝ) (hy : y ≤ r^2) (h : 0≤x) :
    x*y ≤ (s*r)^2 := by
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hy h).trans
    (mul_le_mul_of_nonneg_right hx (sq_nonneg r))

theorem pairedCost (n : ℕ) (v : ℕ → ℝ) :
    (∑ i ∈ range n,v i)^2 ≤ n*∑ i ∈ range n,v i^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1:ℝ)) v
  simpa using h

theorem squaredKernel {I : Type} [Fintype I] (a : I → ℝ) (G : I → I → ℝ)
    (M : ℝ) (hs : ∀ i j,G i j = G j i)
    (hb : ∀ i, ∑ j,G i j^2 ≤ M) :
    ∑ i,∑ j,G i j^2*(a i*a j) ≤ M*∑ i,a i^2 := by
  have one : ∑ i,∑ j,G i j^2*a i^2 ≤ M*∑ i,a i^2 := by
    rw [mul_sum]
    simp_rw [← sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)
  have two : ∑ i,∑ j,G i j^2*a j^2 ≤ M*∑ i,a i^2 := by
    rw [sum_comm]
    convert one using 1
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]
  have k : ∑ i,∑ j, 2*(G i j^2*(a i*a j)) ≤
      ∑ i,∑ j,(G i j^2*a i^2+G i j^2*a j^2) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith [mul_nonneg (sq_nonneg (G i j)) (sq_nonneg (a i-a j))]
  simp_rw [← mul_sum, sum_add_distrib] at k
  linarith

end ColorSchedule

#print axioms ColorSchedule.dyadic
#print axioms ColorSchedule.normalized
#print axioms ColorSchedule.cost
#print axioms ColorSchedule.proj
#print axioms ColorSchedule.flipX
#print axioms ColorSchedule.flipY
#print axioms ColorSchedule.accumulated
#print axioms ColorSchedule.energy
#print axioms ColorSchedule.residual
#print axioms ColorSchedule.mirror
#print axioms ColorSchedule.spent
#print axioms ColorSchedule.loss
#print axioms ColorSchedule.sign
#print axioms ColorSchedule.costOrder
#print axioms ColorSchedule.pairedCost
#print axioms ColorSchedule.squaredKernel
