import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite calculations for the loop-frame argument. Integration, transfer
representations, enumeration of paths and limits are external. -/
set_option autoImplicit false
open Finset
namespace LoopFrame

variable {I : Type}

-- Test the form on one vector. The signed amplitudes may have either sign.
theorem routed (s : Finset I) (w f : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hn : ∑ i ∈ s, w i = 1) :
    (∑ i ∈ s, w i * f i)^2 ≤ ∑ i ∈ s, w i * (f i)^2 := by
  let m := ∑ i ∈ s, w i * f i
  have aux : 0 ≤ ∑ i ∈ s, w i * (f i-m)^2 := by
    exact sum_nonneg fun i h => mul_nonneg (hw i h) (sq_nonneg _)
  have expand (i : I) : w i*(f i-m)^2 =
      w i*(f i)^2 - (w i*f i)*(2*m) + w i*m^2 := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, hn] at aux
  unfold m at aux
  linarith

-- Multiplicity beyond one at vertices pays for nontrivial link bundles.
theorem visitCharge (n vertices edges : ℕ) (B : ℝ)
    (hv : vertices ≤ edges) (hB : 1 ≤ B) :
    B^(2*(n-edges)) ≤ B^(2*(n-vertices)) := by
  have h : 2*(n-edges) ≤ 2*(n-vertices) := by omega
  exact pow_le_pow_right₀ hB h

-- One mark, with masses not normalized. lost is the number of marked
-- links hit by a second list. The slope here is per hit.
theorem mark (s : Finset I) (w lost cost : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (u t budget : ℝ) (ht : 0 ≤ t)
    (point : ∀ i ∈ s, cost i ≤ u+t*lost i)
    (exposure : ∑ i ∈ s, w i*lost i ≤ budget) :
    ∑ i ∈ s, w i*cost i ≤ (∑ i ∈ s, w i)*u + t*budget := by
  calc
    _ ≤ ∑ i ∈ s, (w i*u + t*(w i*lost i)) := by
      apply sum_le_sum
      intro i hi
      linarith [mul_le_mul_of_nonneg_left (point i hi) (hw i hi)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left exposure ht) _

theorem cubeBound (s : Finset I) (v : I → ℝ) (b h : ℝ)
    (hh : 0 ≤ h) (hb : b ≤ h^2)
    (mass : ∑ i ∈ s, (v i)^2 ≤ b) :
    ∑ i ∈ s, (v i)^3 ≤ b*h := by
  calc
    _ ≤ ∑ i ∈ s, (v i)^2*h := by
      apply sum_le_sum
      intro i hi
      have h2 : (v i)^2 ≤ h^2 :=
        (single_le_sum (f := fun j => (v j)^2) (fun j _ => sq_nonneg _) hi).trans
          (mass.trans hb)
      have h1 : v i ≤ h := by nlinarith
      linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (v i))]
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right mass hh

theorem sectors :
    (0.01956:ℝ) ≤ 0.139858^2 ∧ (0.00320:ℝ) ≤ 0.056569^2 ∧
    (0.000561:ℝ) ≤ 0.023686^2 ∧ (0.000217:ℝ) ≤ 0.014732^2 ∧
    (0.01956:ℝ)*0.139858+3*0.00320*0.056569+
      3*0.000561*0.023686+0.000217*0.014732 < 0.003322 := by
  norm_num

-- The log-trace crossing on the other axis needs only the upper line.
theorem shape (f34 f36 f46 : ℝ) (h : 2*f36 ≤ 3*f34) :
    (4/3:ℝ)*f36-f46 ≤ 2*f34-f46 := by linarith

def gate (h x : ℚ) : Prop :=
  (1+h)^6 < 2 ∧ (1+h)^6*(1+x^4)^3 < (1+x^3)^4

theorem threeSteps :
    gate 0.003322 0.17934 ∧ gate (0.17934^3) 0.21815 ∧
    gate (0.21815^3) 0.26989 ∧
    (let y : ℚ := 0.26989^3
     2*(y-y^2/2+y^3/3) < 0.039) := by
  unfold gate
  norm_num

-- q and q' denote twice the odd probability. rho is the ordinary
-- log-trace error after replacing exp(-rho) by its linear lower bound.
theorem transverse (q q' rho : ℝ) (hr : 0 ≤ rho)
    (hq : 0 ≤ q) (hp : 0 ≤ 1-7*q)
    (h : (1-q)^7*(1-rho) ≤ 1-q') (hs : rho ≤ 1) :
    q' ≤ 7*q+rho := by
  have aux : 1-7*q ≤ (1-q)^7 := by
    have h1 : -2 ≤ -q := by linarith
    have h2 := one_add_mul_le_pow h1 7
    norm_num at h2
    linarith
  linarith [mul_le_mul_of_nonneg_right aux (show 0 ≤ 1-rho by linarith),
            mul_nonneg hq hr]

theorem twoAxes (u v w e : ℝ) (he : 0 ≤ e)
    (h : v ≤ 7*u+3/2*(2.1*e)) (g : w ≤ 7*v+3/2*(2.1*4*e)) :
    w ≤ 49*u+35*e := by linarith

#print axioms routed
#print axioms visitCharge
#print axioms mark
#print axioms cubeBound
#print axioms sectors
#print axioms shape
#print axioms threeSteps
#print axioms transverse
#print axioms twoAxes
end LoopFrame
