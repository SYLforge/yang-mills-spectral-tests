import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Algebra in the quadratic test, rotation comparison and layer calculations.
No probabilistic or Yang--Mills limit is an axiom of these declarations.
-/

set_option autoImplicit false
noncomputable section
namespace FaceAlignment

theorem closeMoment (x e f : ℝ) (he : 0 ≤ e) (hf : 0 ≤ f)
    (h : x^2 ≤ e*x+f^2) : x ≤ e+f := by
  by_contra! k
  nlinarith [sub_pos.mpr k,
             mul_nonneg (sub_nonneg.mpr k.le) hf, mul_pos (sub_pos.mpr k) (sub_pos.mpr k)]

theorem scaledScore (m a b c d : ℝ) :
    (a*b-m*c)/m = (a-d)*b/m+(d*b-m*c)/m := by
  ring

theorem twoDerivatives (x y dx dy z : ℝ) :
    (x+z*dx)*(y+z*dy)-x*y =
      z*(dx*y+x*dy)+z^2*(dx*dy) := by ring

theorem h1 (l h r : ℝ) (h₁ : (l+2-2*r)*h=1)
    (h₂ : (l+2)*r = 1+r^2) :
    h^2-(r*h)^2 = r*h := by
  have q : (1-r^2)*h = r := by
    calc
      _ = (l+2-2*r)*r*h := by rw [sub_mul (l+2) (2*r) r, h₂]; ring
      _ = r := by rw [mul_right_comm,h₁,one_mul]
  linear_combination h*q

theorem projectorVariance (a b c : ℝ) (hc : 0 < c)
    (h : b < a) : 0 < (a-b)/(2*c^2) :=
  div_pos (sub_pos.mpr h) (by positivity)

theorem skewVariance (a b c : ℝ) (hc : c ≠ 0) :
    (a+a-2*b)/(2*c)^2 = (a-b)/(2*c^2) := by
  field_simp
  ring

theorem rotationAngle (a b c d : ℝ) (h : a^2+b^2+c^2+d^2 = 1) :
    (1-2*(c^2+d^2))+(1-2*(b^2+d^2))+(1-2*(b^2+c^2)) = 4*a^2-1 := by
  linarith

theorem signIndependent (x y z w : ℝ) :
    (2*((-x)*(-y)-(-z)*(-w)), 1-2*((-y)^2+(-z)^2)) =
    (2*(x*y-z*w),1-2*(y^2+z^2)) := by
  congr 1 <;> ring

variable {H : Type} [NormedAddCommGroup H]

theorem minimizer (x y z : H) (h : ‖x - y‖ ≤ ‖x - z‖) :
    ‖y - z‖ ≤ 2*‖x - z‖ := by
  have u := dist_triangle y x z
  simp only [dist_eq_norm] at u
  rw [norm_sub_rev y x] at u
  linarith

theorem twoPredictions (x y p : H) (e : ℝ)
    (a : ‖x-p‖ ≤ e) (b : ‖y-p‖ ≤ e) : ‖x-y‖ ≤ 2*e := by
  have u := dist_triangle x p y
  simp only [dist_eq_norm] at u
  rw [norm_sub_rev p y] at u
  linarith

theorem normalPrediction (x y z : H)
    (h : ‖x-y‖ ≤ ‖x-z‖) (r : ℝ)
    (h₁ : ‖x-z‖^2 ≤ r) : ‖y-z‖^2 ≤ 4*r := by
  have a := minimizer x y z h
  nlinarith [norm_nonneg (y-z)]

theorem tensorRecovery [NormedSpace ℝ H] (v w : H) (c e : ℝ) (hc : 0 < c)
    (a : ‖c • v - c • w‖ ≤ e) : ‖v-w‖ ≤ e/c := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at a
  rw [le_div_iff₀ hc,mul_comm]
  exact a

theorem phaseAgreement {K : Type} [MetricSpace K] (x y a b : K) (r : ℝ)
    (xa : dist x a ≤ r) (yb : dist y b ≤ r) (xy : dist x y ≤ r)
    (h : a ≠ b → 3*r < dist a b) : a=b := by
  by_contra k
  have u := dist_triangle a x b
  have v := dist_triangle x y b
  rw [dist_comm a x] at u
  linarith [h k]

theorem scaledProjection (x y u v a b : ℝ)
    (h₁ : x = u + a) (h₂ : y = v + b) :
    (x-y)^2 + (x+y)^2 = 2*(u^2+v^2)+4*(u*a+v*b)+2*(a^2+b^2) := by
  rw [h₁,h₂]
  ring

end FaceAlignment

#print axioms FaceAlignment.closeMoment
#print axioms FaceAlignment.scaledScore
#print axioms FaceAlignment.twoDerivatives
#print axioms FaceAlignment.h1
#print axioms FaceAlignment.projectorVariance
#print axioms FaceAlignment.skewVariance
#print axioms FaceAlignment.rotationAngle
#print axioms FaceAlignment.signIndependent
#print axioms FaceAlignment.minimizer
#print axioms FaceAlignment.twoPredictions
#print axioms FaceAlignment.normalPrediction
#print axioms FaceAlignment.tensorRecovery
#print axioms FaceAlignment.phaseAgreement
#print axioms FaceAlignment.scaledProjection
