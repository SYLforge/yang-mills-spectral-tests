import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite algebra for the two rotation tests and the stiffness estimate.
These identities do not encode reflection positivity, spectral convergence,
the harmonic expansion or the numerical implementation. -/
set_option autoImplicit false
namespace SpinResponse
open Finset
variable {I : Type}

-- i = degree, j = degree + N - 2, x = inverse coupling.
-- The denominators cleared below are (i+j)rt. Handle i=j=0 separately.
section
variable (i j r x : ℝ)
local notation "N" => j-i+2
local notation "L" => i*j
local notation "g" => r+i*x
local notation "t" => r+(i+j)*x
local notation "h" => 1+L*x^2-(N-1)*g*x
local notation "u" => (1+L*x^2)*g-2*L*x^3-(N-1)*h*x+(N-1)*g*x^2
local notation "B" => x*(i+(j+1)*r)
local notation "A" => x*((i-1)*t+j)
local notation "C" => (i+j)*r*t

theorem firstColumn :
    C*(2*(1-g))+j*t*(1-r)^2+i*r*(t-1)^2 =
    C*(N-2)*x+(i+j)*(g+(N-2)*x)*(1-r*t) := by ring

theorem crossColumn :
    C*(2*(1-h))+j*t*(1-r)*B+i*r*(t-1)*A =
    C*(N-1)*(1+g)*x+(i+j)*L*x^2*(1-r*t) := by ring

set_option maxHeartbeats 900000 in
theorem secondColumn :
    C*(2*(1+g-h-u))+j*t*B^2+i*r*A^2 =
    C*(2*(N-1)*(1+g)*x-(N^2-1)*g*x^2+(N+2)*L*x^3)
      +(i+j)*L*g*x^2*(1-r*t) := by ring
end

theorem circleZero (r x : ℝ) :
    let h := 1-r*x
    let k := r-h*x+r*x^2
    (r*(2*(1-r))+(1-r)^2 = 1-r^2) ∧
    (r*(2*(1-h))+(1-r)*x*r = r*(1+r)*x) ∧
    (r*(2*(1+r-h-k))+(x*r)^2 = r*(2*(1+r)*x-3*r*x^2)) := by
  dsimp
  exact ⟨by ring, by ring, by ring⟩

theorem zonalWeight (i j : ℝ) :
    j*(i+j+1)-i*(i+j-1) = (i+j)*(j-i+1) := by ring

theorem weightedComparison (a b r s w : ℝ) (ha : 0 ≤ a-b) (hb : 0 ≤ b)
    (hrs : r ≤ s) (hw : r ≤ w) :
    a*r-b*s ≤ (a-b)*w := by
  linarith [mul_le_mul_of_nonneg_left hrs hb,mul_le_mul_of_nonneg_left hw ha]

-- Covariance of two nondecreasing functions of the same real argument.
theorem covariance (s : Finset I) (w a b : I → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ (a i-a j)*(b i-b j)) :
    (∑ i ∈ s, w i*a i)*(∑ i ∈ s, w i*b i) ≤
      (∑ i ∈ s, w i)*(∑ i ∈ s, w i*a i*b i) := by
  have h : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i*w j*((a i-a j)*(b i-b j)) :=
    sum_nonneg fun i hi => sum_nonneg fun j hj =>
      mul_nonneg (mul_nonneg (hw i hi) (hw j hj)) (ho i hi j hj)
  have piece (i j : I) : w i*w j*((a i-a j)*(b i-b j)) =
    (w i*a i*b i)*w j+w i*(w j*a j*b j)-(w i*a i)*(w j*b j)-(w i*b i)*(w j*a j) := by ring
  simp only [piece,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul] at h
  linarith

theorem tracelessSquare (s t u z : ℝ) :
    s*t*u-z*(s^2+t^2)+z^2 = (s^2-z)*(t^2-z)+s*t*(u-s*t) := by ring

-- The local Hessian cost after using the one-site identities.
theorem localCost (D N h g b x : ℝ)
    (hb : (1+2*(D-1)/N)*D*h-D*(D-1)/N^2 ≤ b) :
    D^2-D*(D-1)/N^2+(1-2*D+2*(D-1)/N)*D*h
      +(N-1)*D*g*x+2*D*(N*h-1)*x ≤
    D^2-2*D*(D*h)+b+(N-1)*(D*g)*x+2*(N*(D*h)-D)*x := by
  linarith

theorem combination (a b z t x D N W d e f g h : ℝ) :
    let p := d-D*(1-g)
    let q := e-D*(1-h)
    let cost := D^2-D*(D-1)/N^2+(1-2*D+2*(D-1)/N)*D*h+
            (N-1)*D*g*x+2*D*(N*h-1)*x
    d*W/2-1-2*z*q+z^2*(D*f-cost)
      +t*(p-2*(a*p+b*q)+a^2*d+2*a*b*e+b^2*f) =
      -1-D*t*(1-2*a)+2*D*(z+t*b)-z^2*(D^2-D*(D-1)/N^2-2*D*x)
      +D*(t*(1-2*a)-z^2*(N-1)*x)*g
      +(-2*D*(z+t*b)-D*z^2*(1-2*D+2*(D-1)/N+2*N*x))*h
      +(W/2+t*(1-a)^2)*d-2*(z+t*b*(1-a))*e+(D*z^2+t*b^2)*f := by
  dsimp
  ring

theorem averageTest (s : Finset I) (w v : I → ℝ) (m : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ht : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, v i ≤ -m) :
    ∑ i ∈ s, w i*v i ≤ -m := by
  calc
    _ ≤ ∑ i ∈ s, w i*(-m) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hv i hi) (hw i hi))
    _ = _ := by rw [← sum_mul,ht,one_mul]

theorem magnetization (x y m g t : ℝ)
    (hx : 0 ≤ m+x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hc : x+t*y ≤ -g) :
    g ≤ m := by linarith [mul_nonneg ht hy]

-- A multiplication operator of unit charge shifts q by one. Expand the
-- incoming and outgoing charge factors separately before normality.
theorem shifts (q : ℝ) :
    ((q+(q+1))/2-(q-1+q)/2=1) ∧
    (2*((q+(q+1))/2)^2+2*((q-1+q)/2)^2=4*q^2+1) := by
  constructor <;> ring

theorem shiftCauchy (s : Finset I) (u v : I → ℝ) (C d H : ℝ)
    (hc : C = ∑ i ∈ s, u i*v i)
    (hu : ∑ i ∈ s, (u i)^2 = 2*d)
    (hv : ∑ i ∈ s, (v i)^2 ≤ 4*H+C) :
    C^2 ≤ 2*d*(4*H+C) := by
  rw [hc,← hu]
  rw [hc] at hv
  exact (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
    (mul_le_mul_of_nonneg_left hv (sum_nonneg fun i _ => sq_nonneg (u i)))

theorem modulus (K C d H r : ℝ)
    (hk : 0 < K) (hc : 0 ≤ C) (hh : 0 ≤ H)
    (h : C^2 ≤ 2*d*(4*H+C)) (hd : 4*K*d ≤ r) :
    K*C^2/2-r*C/4 ≤ r*H := by
  linarith [mul_le_mul_of_nonneg_left h hk.le,
    mul_le_mul_of_nonneg_right hd (show 0 ≤ 4*H+C by linarith)]

#print axioms firstColumn
#print axioms crossColumn
#print axioms secondColumn
#print axioms circleZero
#print axioms zonalWeight
#print axioms weightedComparison
#print axioms covariance
#print axioms tracelessSquare
#print axioms localCost
#print axioms combination
#print axioms averageTest
#print axioms magnetization
#print axioms shifts
#print axioms shiftCauchy
#print axioms modulus
end SpinResponse
