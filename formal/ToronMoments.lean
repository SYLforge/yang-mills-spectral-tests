import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identities in the angular and radial reductions on the SU(2) four-torus.
These lemmas do not assume a weak coupling limit. They check the algebra of
the constants and the cancellation of an arbitrary matching radius. -/

set_option autoImplicit false
noncomputable section
namespace ToronMoments

theorem catalanFactor (k : ℕ) :
    (k+1)*k.factorial^2*(2*k+2).choose (k+1) = 2*(2*k+1).factorial := by
  have e := Nat.add_choose_mul_factorial_mul_factorial (k+1) (k+1)
  rw [show k+1+(k+1)=2*k+2 by omega, Nat.factorial_succ k,
      show (2*k+2).factorial = (2*k+2)*(2*k+1).factorial from Nat.factorial_succ _] at e
  apply mul_left_cancel₀ (Nat.succ_ne_zero k)
  change (k+1)*_ = (k+1)*_
  calc
    _ = (2*k+2).choose (k+1) * ((k+1)*k.factorial) * ((k+1)*k.factorial) := by ring
    _ = _ := by rw [e]; ring

theorem powerCoefficient {x : ℝ} (hx : 0 ≤ x) :
    ((x+2)*(x+1)/2)*(2/((x+1)^2*(x+2))) = 1/(x+1) := by
  have a : x+1 ≠ 0 := by linarith
  have b : x+2 ≠ 0 := by linarith
  field_simp

theorem gram (u v : ℝ) :
    let x := 1-u
    let y := u*(1+v)/2
    let z := u*(1-v)/2
    x*y+x*z+y*z = u*(1-(3+v^2)*u/4) ∧
    (x-y)*(x-z)*(y-z)*u/2 =
      u^2*v/2*(1-(3+v)*u/2)*(1-(3-v)*u/2) := by
  dsimp
  constructor <;> ring

theorem partialFractions {a b c t : ℝ} (hs : a+b = 3) (hc : c ≠ 0)
    (he : 1-c*t ≠ 0) (ht : t ≠ 0) :
    ((1-a*t)*(1-b*t)/(1-c*t)^3-1)/t =
      c/(1-c*t)+(c-a*b/c)/(1-c*t)^2+(c-3+a*b/c)/(1-c*t)^3 := by
  rw [show b = 3-a by linarith]
  generalize eq : 1-c*t = y at he ⊢
  field_simp
  rw [← eq]
  ring

theorem weightedEndpoint (v : ℝ) (hv : 0 ≤ v) (h : v ≤ 1) :
    let a := (3+v)/2
    let b := (3-v)/2
    let c := (3+v^2)/4
    let u := 1/a
    let t := 1-c*u
    u/t = 4/((3-v)*(1+v)) ∧
    2*v*((c-a*b/c)/c*(1/t-1)+(c-3+a*b/c)/(2*c)*(1/t^2-1)) =
        -3*v-4+1/(v+1)-9/(v-3) := by
  have p : 3+v ≠ 0 := by linarith
  have r : 3-v ≠ 0 := by linarith
  have s : 1+v ≠ 0 := by linarith
  have w : v+1 ≠ 0 := by linarith
  have f : v-3 ≠ 0 := by linarith
  have k : 3+v^2 ≠ 0 := by nlinarith
  have a : (3+v)/2 ≠ 0 := by linarith
  have c : (3+v^2)/4 ≠ 0 := by nlinarith
  have t : 1-(3+v^2)/4*(1/((3+v)/2)) = (3-v)*(1+v)/(2*(3+v)) := by
    field_simp
    ring
  dsimp
  rw [t]
  constructor <;> field_simp <;> ring

theorem constantParts (a b : ℝ) :
    (-8*a-11/2+9*b)+(-9*b+3+10*a) = 2*a-5/2 := by ring

theorem matching {x r L : ℝ} (hx : 0 < x) (hr : 0 < r) (hl : 0 < L) :
    Real.log (2*x*r^4/L^4) - 4*Real.log (2*r/L) = Real.log x - 3*Real.log 2 := by
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) hl.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hx.ne',
      Real.log_mul (by positivity) hr.ne', Real.log_pow, Real.log_pow]
  norm_num
  ring

theorem shift (e l : ℝ) :
    -3*l+e-3/2 + (2*l-5/2) = e-4-l := by ring

theorem endpointResponse (z w : ℝ) :
    -(3/2)*z*w+(-w/2+1/6) - (-(3/2)*z-1/2)*w = 1/6 := by ring

theorem plaquette {v : ℝ} (hv : 0 < v) :
    3/2*((v-1)/(2*v))+1/(2*v) = (9*v-3)/(2*6*v) := by
  field_simp
  ring

#print axioms catalanFactor
#print axioms powerCoefficient
#print axioms gram
#print axioms partialFractions
#print axioms weightedEndpoint
#print axioms constantParts
#print axioms matching
#print axioms shift
#print axioms endpointResponse
#print axioms plaquette
end ToronMoments
end
