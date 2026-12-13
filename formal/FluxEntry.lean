import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra of the magnetic onset comparison, including the last numerical
implication for a two-coordinate projective field.
-/

set_option autoImplicit false
namespace FluxEntry

theorem canonicalSquare (l g m p b : ℝ) (hg : 0<g) :
    p*b+g/2*(p-m)^2+l/2*b^2 =
      m*b+g/2*(p-m+b/g)^2+(l-1/g)/2*b^2 := by
  field_simp
  ring

theorem normalLower (l g m b : ℝ) (hg : 0<g) :
    m*b+g/2*(b/g-m)^2+(l-1/g)/2*b^2=g*m^2/2+l/2*b^2 := by
  field_simp
  ring

theorem gibbsTilt (k l z m h : ℝ) :
    k+l/2*(h^2-2*h*z)-l*h^2/2 = k-m*z-(l*h-m)*z := by ring

theorem gapAtEntry (d e z : ℝ) (hd : 0<d) :
    e*z-d/2*z^2=e^2/(2*d)-d/2*(z-e/d)^2 := by
  field_simp
  ring

theorem meanControl (d e z r : ℝ) (hd : 0<d)
    (h : e^2/(2*d)-r ≤ e*z-d/2*z^2) :
    d*(z-e/d)^2 ≤ 2*r := by
  rw [gapAtEntry d e z hd] at h
  linarith

theorem fluxScaling (z m g p b : ℝ) (hz : 0<z) (hg : 0<g) :
    g/2*(m*p-m+z*b/g)^2/z^2 =
      g/2*(m/z*(p-1)+b/g)^2 := by
  field_simp

theorem exactScalar (g R b r : ℝ) (hg : 0<g) (h : b=R*(1-r)) :
    R/g*(r-1)+b/g=0 := by
  rw [h]
  field_simp
  ring

theorem gain (d a g x y : ℝ) :
    d/2*x^2-(d/2*y^2+(a-1)^2/(2*g*a)*(x-y)*y) =
    d/2*(x-y)^2+(d-(a-1)^2/(2*g*a))*(x-y)*y := by ring

theorem optimizedGain (l g a : ℝ) (hg : 0<g) :
    (l-1/g)*a/2-(a-1)^2/(4*g) =
      (l-1/g)*(1+g*l)/4-(a-g*l)^2/(4*g) := by
  field_simp
  ring

theorem triangleTest (V s : ℝ) (hs : s^2=V)
    (h : (6:ℝ)/25 ≤ (51/80+278/1000)*s+(141/100)*V) :
    (401:ℝ)/10000 < V := by
  by_contra! e
  have hh : s ≤ (801:ℝ)/4000 := by
    nlinarith
  linarith

theorem multiplierTangent (s t : ℝ) (hs : 0≤s) (ht : 0≤t) :
    (1+807/1000*s)*(1-8/5*s^4) ≤
      (1+807/1000*t)*(1-8/5*t^4)+
        (807/1000-32/5*t^3-6456/1000*t^4)*(s-t) := by
  have h1 : 0 ≤ (s-t)^2*(s^2+2*s*t+3*t^2) := by positivity
  have h2 : 0 ≤ (s-t)^2*(s^3+2*s^2*t+3*s*t^2+4*t^3) := by positivity
  linarith

theorem multiplierCap (s : ℝ) (hs : 0≤s) (hk : s≤71/100) :
    (1+807/1000*s)*(1-8/5*s^4) ≤ 51/40 := by
  have h := multiplierTangent s (443/1000) hs (by norm_num)
  linarith

end FluxEntry

#print axioms FluxEntry.canonicalSquare
#print axioms FluxEntry.normalLower
#print axioms FluxEntry.gibbsTilt
#print axioms FluxEntry.gapAtEntry
#print axioms FluxEntry.meanControl
#print axioms FluxEntry.fluxScaling
#print axioms FluxEntry.exactScalar
#print axioms FluxEntry.gain
#print axioms FluxEntry.optimizedGain
#print axioms FluxEntry.triangleTest
#print axioms FluxEntry.multiplierTangent
#print axioms FluxEntry.multiplierCap
