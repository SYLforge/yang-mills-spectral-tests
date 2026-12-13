import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Tests for the one-layer Hessian, localization and variance comparisons.
The Wilson measure, the convex restriction, and the continuum asymptotics
are not formalized.
-/

set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace LayerScreening

theorem massTerm (d a b : ℝ) :
    (d/2+b)^2 - (d+b-a)*(d/3+b) =
    (a+b)^2/4 + ((b-a)^2 - (d+2*(b-a))^2)/12 := by ring

theorem massTermAlt (p d j : ℝ) :
    j^2/4 + ((p-d)^2-(2*p-d)^2)/12 =
    j^2/4-p^2/4+p*d/6 := by ring

theorem mixed (a b : ℝ) : b-(b-a)/2 = (a+b)/2 := by ring

theorem coefficient (g : ℝ) :
    2*(4*g-1/4)/4 + (3/2-4)/12 + 1/12 = 2*g-1/4 := by ring

theorem positive (g : ℝ) (hg : 1/8 < g) : 0 < 2*g-1/4 := by linarith

theorem linked (v w c : ℝ) : (v-c*w)^2 = v^2-2*c*v*w+c^2*w^2 := by ring

theorem screenDrop (l z : ℝ) (hl : 0 < l) (hz : 0 ≤ z) :
    1/l-1/(l+z)=z/(l*(l+z)) := by
  have h : 0 < l+z := by linarith
  field_simp
  ring

theorem controlDrop (l z : ℝ) (hl : 0 < l) (hz : 0 ≤ z) :
    0 ≤ z/l^2-z/(l*(l+z)) ∧ z/l^2-z/(l*(l+z)) ≤ z^2/l^3 := by
  have h : 0 < l+z := by linarith
  constructor
  · field_simp
    nlinarith [sq_nonneg z]
  · field_simp
    nlinarith [pow_nonneg hz 3]

theorem modeNorm (r m : ℝ) (hr : 0 < r) (hm : 0 < m) :
    0 < r/(r+m) ∧ r/(r+m) < 1 := by
  have h : 0 < r+m := by linarith
  exact ⟨div_pos hr h,(div_lt_one h).mpr (by linarith)⟩

variable {I : Type} [Fintype I]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cutSquare (a b : ℝ) (u v : H) :
    ‖a • u - b • v‖^2 =
    a^2*‖u‖^2+b^2*‖v‖^2-2*(a*b)*⟪u,v⟫ := by
  rw [norm_sub_sq_real, norm_smul,norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem localized (a b : I → ℝ) (u v : H)
    (ha : ∑ i,a i^2=1) (hb : ∑ i,b i^2=1) :
    (∑ i, ‖a i • u - b i • v‖^2) =
    ‖u-v‖^2 + (∑ i,(a i-b i)^2)*⟪u,v⟫ := by
  have g : ∑ i,(a i-b i)^2 = 2-2*∑ i,a i*b i := by
    simp_rw [sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ha, hb, ← mul_sum]
    ring
  rw [g,norm_sub_sq_real]
  simp_rw [cutSquare, sum_sub_distrib, sum_add_distrib, ← sum_mul, ha, hb, ← mul_sum]
  ring

theorem gradientCost (u v : H) : 2*⟪u,v⟫ ≤ ‖u‖^2+‖v‖^2 := by
  have h := sq_nonneg ‖u-v‖
  rw [norm_sub_sq_real] at h
  linarith

theorem scoreBound (u v : H) : 2*⟪u,v⟫-‖v‖^2 ≤ ‖u‖^2 := by
  linarith [gradientCost u v]

theorem scoreDefect (u v : H) (e t : ℝ) (hu : ‖u‖^2 ≤ t+e)
    (hv : ‖v‖^2 ≤ t+e) (h : t-e ≤ ⟪u,v⟫) : ‖u-v‖^2 ≤ 4*e := by
  rw [norm_sub_sq_real]
  linarith

theorem resolvent (q p b u v : H)
    (h : q-p = b) (h₁ : ⟪v,q⟫ = ⟪u,p⟫) :
    ⟪u,q⟫ = ⟪u,p⟫-⟪v-u,p⟫-⟪v-u,b⟫ := by
  rw [← h]
  simp only [inner_sub_left,inner_sub_right]
  linarith

theorem scalarResolvent (g e h x a : ℝ)
    (base : x=g-e+h) (hu : h≤a) (he : -a≤e) : x≤g+2*a := by
  linarith

theorem inverseEnergy (A : H →ₗ[ℝ] H) (u x y : H) (h : A x = u)
    (hs : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫)
    (hp : ∀ v, 0≤⟪A v,v⟫) :
    2*⟪u,y⟫-⟪A y,y⟫ ≤ ⟪u,x⟫ := by
  have q := hp (x-y)
  have e : ⟪A y,x⟫ = ⟪u,y⟫ := by rw [hs,h,real_inner_comm]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,e,h] at q
  linarith

theorem resolventEnergy (A D : H →ₗ[ℝ] H) (u x y : H)
    (hx : A x = u) (hy : D y = u)
    (hs : ∀ v w, ⟪A v,w⟫ = ⟪v,A w⟫) :
    ⟪u,x⟫ = ⟪u,y⟫ - ⟪(A-D) y,y⟫ + ⟪A (x-y),x-y⟫ := by
  have e : ⟪A y,x⟫ = ⟪u,y⟫ := by rw [hs,hx,real_inner_comm]
  simp only [LinearMap.sub_apply,map_sub,inner_sub_left,inner_sub_right,e,hx,hy]
  ring

end LayerScreening

#print axioms LayerScreening.massTerm
#print axioms LayerScreening.massTermAlt
#print axioms LayerScreening.mixed
#print axioms LayerScreening.coefficient
#print axioms LayerScreening.positive
#print axioms LayerScreening.linked
#print axioms LayerScreening.screenDrop
#print axioms LayerScreening.controlDrop
#print axioms LayerScreening.modeNorm
#print axioms LayerScreening.cutSquare
#print axioms LayerScreening.localized
#print axioms LayerScreening.gradientCost
#print axioms LayerScreening.scoreBound
#print axioms LayerScreening.scoreDefect
#print axioms LayerScreening.resolvent
#print axioms LayerScreening.scalarResolvent
#print axioms LayerScreening.inverseEnergy
#print axioms LayerScreening.resolventEnergy
