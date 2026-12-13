import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Algebraic checks for the mixed profile, signed occurrence sum and the force.
The four numerical bounds are rational upper bounds on incomplete-gamma errors.
-/

set_option autoImplicit false
open Finset
open scoped InnerProductSpace
noncomputable section
namespace CoulombForce

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem mixedEdge (p q r s : ℝ) (u v w z : H) :
    2*⟪p • u - q • v, r • w - s • z⟫_ℝ =
    (p-q)*(r*⟪u,w⟫_ℝ-s*⟪v,z⟫_ℝ) + (r-s)*(p*⟪u,w⟫_ℝ-q*⟪v,z⟫_ℝ)
       + (p*s+q*r)*⟪u-v,w-z⟫_ℝ + (p*s-q*r)*(⟪v,w⟫_ℝ-⟪u,z⟫_ℝ) := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

theorem determinant (p q r s : ℝ) :
    p*s-q*r = p*((s-q)-(r-p))+(p-q)*(r-p) := by ring

theorem score (u z : H) (a : ℝ) :
    2*a*⟪u,z⟫_ℝ-a^2*‖z‖^2 ≤ ‖u‖^2 := by
  have h := sq_nonneg ‖u-a • z‖
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at h
  nlinarith

theorem twoCharges {A B C q g h : ℝ} (he : A = 2*g*C*q + h*(B))
    (hh : 0 ≤ h) (hb : -(2*C*q) ≤ B) :
    2*C*(g-h)*q ≤ A := by
  linarith [mul_le_mul_of_nonneg_left hb hh]

theorem currentProjection (f g : H) (h : ⟪f,g⟫_ℝ = ‖g‖^2) :
    ‖f‖^2 = ‖g‖^2 + ‖f-g‖^2 := by
  rw [norm_sub_sq_real,h]
  ring

theorem signedPolarization {I : Type} (s : Finset I) (a : I → ℝ)
    (v : I → H) (c : ℝ) (h : ∀ i, ‖v i‖^2 = c) :
    ‖∑ i ∈ s, a i • v i‖^2 =
      c*(∑ i ∈ s, a i)^2 -
          (∑ i ∈ s, ∑ j ∈ s, a i*a j*‖v i-v j‖^2)/2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, sq (∑ i ∈ s, a i),
      sum_mul, mul_sum, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [inner_sum, mul_sum, mul_sum, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real, h, h]
  ring

theorem chordError {a b x y ε h : ℝ} (hp : 0 < h)
    (ha : x-ε ≤ a) (hb : b ≤ y+ε) :
    (b-a)/h ≤ (y-x)/h + 2*ε/h := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem derivativeSign {x m v : ℝ} (h : 0 ≤ (x-m)*(v-1)) :
    (m-x)*v ≤ m-x := by linarith

theorem expFloor : (2:ℝ)^32 < (27/10:ℝ)^23 ∧ (27/10:ℝ) < 1+1+1/2+1/6+1/24 := by
  norm_num

def upper (n : ℕ) (p : ℝ) : ℝ := 2*(31/2:ℝ)^n*p/(2:ℝ)^32

def p0 : ℝ := (3/2:ℝ)^2 + (3/2:ℝ)^4/6
def p1 : ℝ := p0 + (137/32:ℝ)*(3/2:ℝ)^6/120
def p2 : ℝ := p1 + (2689/64:ℝ)*(3/2:ℝ)^8/5040
def p3 : ℝ := p2 + (1529483/2048:ℝ)*(3/2:ℝ)^10/362880

theorem tailBounds :
    upper 4 p0 < 2 ∧ upper 6 p1 < 2*(137/32) ∧
    upper 8 p2 < 2*(2689/64) ∧ upper 10 p3 < 2*(1529483/2048) := by
  norm_num [upper,p3,p2,p1,p0]

end CoulombForce

#print axioms CoulombForce.mixedEdge
#print axioms CoulombForce.determinant
#print axioms CoulombForce.score
#print axioms CoulombForce.twoCharges
#print axioms CoulombForce.currentProjection
#print axioms CoulombForce.signedPolarization
#print axioms CoulombForce.chordError
#print axioms CoulombForce.derivativeSign
#print axioms CoulombForce.expFloor
#print axioms CoulombForce.tailBounds
