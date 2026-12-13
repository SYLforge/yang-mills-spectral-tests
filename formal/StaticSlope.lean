import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Identities for the two endpoint estimates and the final concavity argument.
The harmonic weak equation, the score bound and concavity are inputs here.
-/

set_option autoImplicit false
open Finset
open scoped InnerProductSpace
noncomputable section
namespace StaticSlope

theorem edgeIdentity {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) (p q : ℝ) :
    ‖p • u - q • v‖^2 =
     (p-q)*(p*‖u‖^2 - q*‖v‖^2) + p*q*‖u-v‖^2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right]
  ring

theorem directionEnergy {H E V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (edges : Finset E) (a b : E → V) (p : V → ℝ) (o : V) (cap : ℝ)
    (harmonic : ∀ h : V → ℝ,
        (∑ e ∈ edges, (p (a e)-p (b e))*(p (a e)*h (a e)-p (b e)*h (b e))) =
          cap*h o)
    (u v : E → H) (d : V → ℝ) (hu : ∀ e, ‖u e‖^2 = d (a e))
    (hv : ∀ e, ‖v e‖^2 = d (b e)) (ho : d o = 1) :
    (∑ e ∈ edges, ‖p (a e) • u e - p (b e) • v e‖^2) =
            cap + ∑ e ∈ edges, p (a e)*p (b e)*‖u e-v e‖^2 := by
  simp_rw [edgeIdentity, hu, hv, sum_add_distrib, harmonic d, ho, mul_one]

theorem scoreBound {S y c : ℝ} (hs : 0 < S) (hc : 0 ≤ c)
    (h : c*y ≤ S*(1-y)) : y ≤ S/(S+c) := by
  apply (le_div_iff₀ (by linarith : 0 < S+c)).mpr
  linarith

theorem reciprocal {x p : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    1 / p - x / p^2 ≤ 1 / (p+x) := by
  have h : 0 < p+x := by linarith
  field_simp
  nlinarith [sq_nonneg x]

theorem fluxSquares {E : Type} (s : Finset E) (f g : E → ℝ) :
    (∑ e ∈ s, f e^2) =
       (∑ e ∈ s, (f e-g e)^2)+2*(∑ e ∈ s, f e*g e)-(∑ e ∈ s, g e^2) := by
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem telescope (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (p i-p (i+1))) = p 0-p n := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [sum_range_succ, h]
    ring

theorem conditionalVariance {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset I) (w : I → ℝ) (B : I → H) (P : H)
    (hw : ∑ i ∈ s, w i = 1) (hp : ∑ i ∈ s, w i • B i = P) :
    (∑ i ∈ s, w i * (‖B i‖^2 - ‖P‖^2)) =
        ∑ i ∈ s, w i * ‖B i-P‖^2 := by
  have h : ∑ i ∈ s, w i * ⟪B i, P⟫_ℝ = ‖P‖^2 := by
    simp_rw [← real_inner_smul_left, ← sum_inner, hp, real_inner_self_eq_norm_sq]
  have b := congrArg (fun x : ℝ => x*‖P‖^2) hw
  rw [sum_mul, one_mul] at b
  have r (i : I) : w i * ‖B i-P‖^2 =
      w i*‖B i‖^2 + w i*‖P‖^2 - 2*(w i * ⟪B i,P⟫_ℝ) := by
    rw [norm_sub_sq_real]
    ring
  simp_rw [r, mul_sub, sum_sub_distrib, sum_add_distrib, ← mul_sum, h, b]
  ring

theorem currentIdentity {I E : Type} (s : Finset I) (t : Finset E)
    (w d : I → ℝ) (f g : E → ℝ) (n : I → E → ℝ) (a : ℝ) (h : I → ℝ)
    (hflow : ∀ i, (∑ e ∈ t, g e*n i e) = a-h i) :
    (∑ e ∈ t, f e*(∑ i ∈ s, w i*n i e*d i)) =
     a*(∑ i ∈ s, w i*d i)-(∑ i ∈ s, w i*h i*d i)
       + ∑ e ∈ t, (f e-g e)*(∑ i ∈ s, w i*n i e*d i) := by
  have aux : (∑ e ∈ t, g e*(∑ i ∈ s, w i*n i e*d i)) =
       a*(∑ i ∈ s, w i*d i)-(∑ i ∈ s, w i*h i*d i) := by
    simp_rw [mul_sum]
    rw [sum_comm, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    calc
      _ = (∑ e ∈ t, g e*n i e)*(w i*d i) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro e _
        ring
      _ = _ := by rw [hflow i]; ring
  rw [← aux, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  ring

theorem secant {F G H x y z a b : ℝ} (h : (H-G)*(y-x) ≤ (G-F)*(z-y))
    (hxy : x < y) (hyz : y ≤ z) (hf : a-b ≤ F) (hg : G ≤ a+b) :
    H ≤ a+b + (2*b)*(z-y)/(y-x) := by
  have h1 := mul_le_mul_of_nonneg_right (show G-F ≤ 2*b by linarith) (sub_nonneg.mpr hyz)
  have h2 := (le_div_iff₀ (sub_pos.mpr hxy)).mpr (h.trans h1)
  linarith

theorem scale {b C κ : ℝ} (hb : 0 < b) (hk : 0 < κ) :
    (2*(C/b^3))/(κ*b^2) = (2*C/κ)/b^5 := by
  field_simp

end StaticSlope

#print axioms StaticSlope.edgeIdentity
#print axioms StaticSlope.directionEnergy
#print axioms StaticSlope.scoreBound
#print axioms StaticSlope.reciprocal
#print axioms StaticSlope.fluxSquares
#print axioms StaticSlope.telescope
#print axioms StaticSlope.conditionalVariance
#print axioms StaticSlope.currentIdentity
#print axioms StaticSlope.secant
#print axioms StaticSlope.scale
