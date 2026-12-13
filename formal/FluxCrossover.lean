import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Abel
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra in the variable-induction crossover. The spectral band,
coordinate and large-component estimates are analytic hypotheses.
-/

set_option autoImplicit false
namespace FluxCrossover
noncomputable section

variable {V : Type} [AddCommGroup V]

def alternating (a : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => alternating a n + (-1:ℤ)^n • a n

theorem telescope (a : ℕ → V) (n : ℕ) :
    alternating (fun j => a j+a (j+1)) n = a 0 - (-1:ℤ)^n • a n := by
  induction n with
  | zero => simp [alternating]
  | succ n ih =>
    rw [alternating,ih,smul_add,pow_succ,mul_neg_one,neg_smul]
    abel

def weight (s q : ℝ) (n : ℕ) : ℝ := (n.factorial:ℝ)*(2*s/q)^n

theorem weightStep (s q : ℝ) (n : ℕ) :
    weight s q (n+1)=((n+1:ℕ):ℝ)*(2*s/q)*weight s q n := by
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  ring

def partialResponse (s q : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, weight s q j)/q

theorem coefficientReadout (s q : ℝ) (n : ℕ) (u : ℕ → ℝ)
    (h : ∀ j<n, u j + 2*((j:ℝ)+1)*s/q*u (j+1)=(-1:ℝ)^j/q) :
    partialResponse s q n =
      u 0-(-1:ℝ)^n*weight s q n*u n := by
  induction n with
  | zero => simp [partialResponse,weight]
  | succ n ih =>
    have hk := h n (Nat.lt_succ_self _)
    specialize ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    rw [partialResponse,Finset.sum_range_succ,add_div,←partialResponse,ih,
        weightStep,Nat.cast_succ,pow_succ]
    have hp : (-1:ℝ)^n*(-1:ℝ)^n=1 := by
      rw [←mul_pow]
      simp
    have hc : weight s q n/q =
        (-1:ℝ)^n*weight s q n*(u n+2*((n:ℝ)+1)*s/q*u (n+1)) := by
      rw [hk]
      calc
        _ = ((-1:ℝ)^n*(-1:ℝ)^n) * (weight s q n/q) := by rw [hp,one_mul]
        _ = _ := by ring
    rw [hc]
    ring

theorem meissner (p r b g a h m : ℝ) (hh : 0<h) (ham : h=a*m) :
    p-g*m*r+g*r^2/2+h/2*(b-1)^2 =
      (1-a)*p+a*(p-b*r)+h/2*(b-1+a*r/h)^2+
        (g-a^2/h)/2*(r-m)^2+h/2-g*m^2/2 := by
  field_simp
  rw [ham]
  ring

theorem errorTransfer (s d H x t : ℝ)
    (ht : 0<t) (hs : (1-x)*s ≤ t) (h3 : 0≤s) (hx : 0≤x) (hx' : x≤1)
    (h : ((1-x)*t)^2 ≤ (d*H)*(1+x)*t) :
    (1-4*x)*s ≤ d*H := by
  have h1 : (1-x)^2*t ≤ (d*H)*(1+x) := by
    rw [mul_pow,pow_two t,← mul_assoc] at h
    exact (mul_le_mul_iff_left₀ ht).mp h
  have h2 := (mul_le_mul_of_nonneg_left hs (sq_nonneg (1-x))).trans h1
  apply (mul_le_mul_iff_left₀ (by linarith : 0<1+x)).mp
  apply le_trans _ h2
  have h4 : (1-4*x)*(1+x) ≤ (1-x)^2*(1-x) := by
      nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx')]
  nlinarith [mul_le_mul_of_nonneg_right h4 h3]

theorem fieldTerms (r w b h t f : ℝ)
    (hw : w=b/t+h*r) (ht : 0<t) :
    (1+2*h*t*f)*r-2*t*f*w=r-2*f*b := by
  rw [hw]
  field_simp
  ring

theorem completion (r b h t c : ℝ) (ht : 0<t) (hh : 0<h) :
    -(1+b)*(1+r)/t+c/2*r^2+(b/t+h*r)^2/(2*h) =
      (c+h)/2*r^2+b^2/(2*h*t^2)-(1+r+b)/t := by
  field_simp
  ring

theorem constraint (c e x y H a b r w : ℝ)
    (h : H=2/c*(1+2*e*x)^2+4*y+8*e*x^2)
    (hr : r*H=2/c*(1+2*e*x)) (hw : w*H= -4*e*x)
    (ha : a*H=4*y) (hb : b=2*x*(e*r-w)) (hH : 0<H) :
    r+a+b=1 := by
  apply mul_right_cancel₀ hH.ne'
  rw [add_mul,add_mul,hr,ha,hb,mul_assoc (2*x),sub_mul,
      mul_assoc e r,hr,hw,one_mul,h]
  ring

theorem energySplit (c e x y H a r w : ℝ)
    (hr : r*H=2/c*(1+2*e*x)) (hw : w*H= -4*e*x)
    (ha : a*H=4*y) (hs : (1+2*e*x)*r+a-2*x*w=1)
    (hc : 0<c) (he : 0<e) (hy : 0<y) :
    (c*r^2/2+a^2/(4*y)+w^2/(2*e))*H=1 := by
  calc
    _ = c*r*(r*H)/2+a*(a*H)/(4*y)+w*(w*H)/(2*e) := by ring
    _ = (1+2*e*x)*r+a-2*x*w := by
      rw [hr,hw,ha]
      field_simp
      ring
    _ = _ := hs

theorem splitLog (a b d g : ℝ) (h : 0<a+b) :
    (-(b*g)/2 + b/(a+b)*(d+b*g/2)) + a/(a+b)*(d+b*g/2)=d := by
  field_simp
  ring

theorem plateau (c t r : ℝ) (hc : 0<c) :
    c/2*r^2+(r+t)^2/2 =
      (1+c)/2*(r+t/(1+c))^2+c/(2*(1+c))*t^2 := by
  field_simp
  ring

end
end FluxCrossover

#print axioms FluxCrossover.telescope
#print axioms FluxCrossover.weightStep
#print axioms FluxCrossover.coefficientReadout
#print axioms FluxCrossover.meissner
#print axioms FluxCrossover.errorTransfer
#print axioms FluxCrossover.fieldTerms
#print axioms FluxCrossover.completion
#print axioms FluxCrossover.constraint
#print axioms FluxCrossover.energySplit
#print axioms FluxCrossover.splitLog
#print axioms FluxCrossover.plateau
