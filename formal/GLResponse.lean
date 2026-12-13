import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Scalar algebra of the planar Ginzburg--Landau comparison.
The differential estimates and the magnetic coordinate map need
separate arguments.
-/

set_option autoImplicit false
namespace GLResponse

theorem gibbsSquare (r z g l : ℝ) (hl : 0<l) :
    z*r-r+g/2*r^2+l/2*z^2 =
      -r+(g-1/l)/2*r^2+l/2*(z+r/l)^2 := by
  field_simp
  ring

theorem fixedInduction (r z g l m : ℝ) (hl : 0<l) :
    z*r-r+g/2*r^2+l/2*z^2 =
      -r+(g-1/l)/2*r^2+l/2*(z+(r-m)/l)^2+
        m^2/(2*l)+m*z+(m/l)*(r-m) := by
  field_simp
  ring

theorem baseline (r r2 a b : ℝ) (h : 0<a+b) :
    -r+a/2*r2+b/2*r^2+1/(2*(a+b)) =
      a/2*(r2-2*r/(a+b)+(1/(a+b))^2)+b/2*(r-1/(a+b))^2 := by
  field_simp
  ring

theorem amplitudeSplit (r r2 a b t : ℝ) (h : 0<a*t+b) :
    -r+a/2*r2+b/2*r^2+1/(2*(a*t+b)) =
      (a*t+b)/2*(r-1/(a*t+b))^2 + a/2*(r2-t*r^2) := by
  field_simp
  ring

theorem chooseCenter (r r2 t : ℝ) (ht : 0<t) :
    r2-2*(t*r)*r+(t*r)^2-(t*r)^2*(1-1/t) = r2-t*r^2 := by
  field_simp
  ring

theorem ratioCost (a b t : ℝ) (h : 0<a+b) (k : 0<a*t+b) :
    1/(2*(a+b))-1/(2*(a*t+b)) = a*(t-1)/(2*(a+b)*(a*t+b)) := by
  field_simp
  ring

theorem monotone (a b u v : ℝ) (h : 0<a) (hu : 0<a*u+b)
    (he : u ≤ v) : 1/(2*(a*v+b)) ≤ 1/(2*(a*u+b)) := by
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

theorem jacobian (a b c d : ℝ) :
    (1+a)*(1+d)-b*c-1-(a+d)=a*d-b*c := by ring

theorem quadraticBound (a b c d : ℝ) :
    2*|a*d-b*c| ≤ a^2+b^2+c^2+d^2 := by
  rw [← abs_of_pos (show (0:ℝ)<2 by norm_num),←abs_mul]
  apply abs_le.mpr
  constructor
  · nlinarith [sq_nonneg (a+d),sq_nonneg (b-c)]
  · nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]

theorem magneticResidual (s a b c d y1 y2 : ℝ) :
    (s+s*(y1+y2+a*d-b*c))-s*((1+a)*(1+d)-b*c) =
      s*((y1-a)+(y2-d)) := by ring

theorem trialMinimum (A B C l a z : ℝ) (hc : 0<C) :
    C*z^2-2*a*(A/l+z*B) =
      C*(z-a*B/C)^2 - (2*a*(A/l)+a^2*B^2/C) := by
  field_simp
  ring

theorem nearMinimizer (d d0 p m r a err : ℝ) (hp : 0 ≤ p)
    (hid : d=d0+m+p+a*r)
    (hl : -(p/2)-err ≤ a*r)
    (hu : d ≤ d0+err) :
    m+p/2 ≤ 2*err ∧ m ≤ 2*err := by
  constructor <;> linarith

theorem correlation (x y r h : ℝ) (hx : 0<x) (hy : 0<y)
    (hxy : x^2+y^2+2*x*y*r ≤ h*(2*x*y)) : r+1 ≤ h := by
  have : (r+1)*(2*x*y) ≤ h*(2*x*y) := by
    nlinarith [sq_nonneg (x-y)]
  exact (mul_le_mul_iff_left₀ (by positivity : 0<2*x*y)).mp this

end GLResponse

#print axioms GLResponse.gibbsSquare
#print axioms GLResponse.fixedInduction
#print axioms GLResponse.baseline
#print axioms GLResponse.amplitudeSplit
#print axioms GLResponse.chooseCenter
#print axioms GLResponse.ratioCost
#print axioms GLResponse.monotone
#print axioms GLResponse.jacobian
#print axioms GLResponse.quadraticBound
#print axioms GLResponse.magneticResidual
#print axioms GLResponse.trialMinimum
#print axioms GLResponse.nearMinimizer
#print axioms GLResponse.correlation
