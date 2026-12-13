import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite identities used in random reflection schedules.
These do not formalize Fourier inversion or the limiting spectral problem.
-/

set_option autoImplicit false
open Finset Real
noncomputable section
namespace RandomGap

theorem rotate (θ α : ℝ) :
    cos θ*cos α + sin θ*sin α = cos (θ-α) ∧
    sin θ*cos α - cos θ*sin α = sin (θ-α) := by
  rw [cos_sub,sin_sub]
  exact ⟨rfl,rfl⟩

theorem symmetric (x y : ℝ) :
    (cos x + cos y)/2 = cos ((x+y)/2)*cos ((x-y)/2) := by
  have k := Real.cos_add_cos x y
  rw [k]
  ring

theorem second (x : ℝ) : cos x^2=(1+cos (2*x))/2 := by
  rw [cos_two_mul]
  ring

theorem det (r w a b : ℝ) (h : r^2-w^2=1) (h' : a*b=1) :
    (a*r)*(b*r)-(a*w)*(b*w)=1 := by
  calc
    _ = a*b*(r^2-w^2) := by ring
    _ = 1 := by rw [h,h',one_mul]

theorem traceStep (x y : ℝ) (h : x*y=1) (n : ℕ) :
    x^(n+2)+y^(n+2) = (x+y)*(x^(n+1)+y^(n+1))-(x^n+y^n) := by
  simp only [pow_succ]
  calc
    _ = (x+y)*(x^n*x+y^n*y)-x*y*(x^n+y^n) := by ring
    _ = _ := by rw [h,one_mul]

theorem parityLaw (a b : ℝ) :
    (a+b)^2+(a-b)^2=2*(a^2+b^2) := by ring

theorem evenAccept (x : ℝ) (hx : 0≤x) (n : ℕ) :
    1/2 ≤ (1+x^n)/2 := by
  linarith [pow_nonneg hx n]

theorem edge (m x : ℝ) (hm : 0≤m) (h : x ≤ -(m+1) ∨ m-1 ≤ x) :
    m^2-1 ≤ x^2+2*x := by
  rcases h with h | h
  · have a : x+(m+1) ≤ 0 := by linarith
    have b : x-(m-1) ≤ 0 := by linarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a b]
  · have a : 0 ≤ x+(m+1) := by linarith
    have b : 0 ≤ x-(m-1) := by linarith
    nlinarith [mul_nonneg a b]

theorem edgeAverage {ι : Type} [Fintype ι] (p x : ι → ℝ) (m : ℝ)
    (hm : 0≤m) (hp : ∀ i,0≤p i) (h1 : ∑ i,p i = 1)
    (h2 : ∑ i,p i*x i=0)
    (hc : ∀ i,x i ≤ -(m+1) ∨ m-1 ≤ x i) :
    m^2-1 ≤ ∑ i,p i*x i^2 := by
  have k : ∑ i,p i*(m^2-1) ≤ ∑ i,(p i*x i^2+2*(p i*x i)) := by
    refine sum_le_sum fun i _ => ?_
    calc
      _ ≤ p i*(x i^2+2*x i) := mul_le_mul_of_nonneg_left (edge m (x i) hm (hc i)) (hp i)
      _ = _ := by ring
  rw [← sum_mul,h1,one_mul,sum_add_distrib,← mul_sum,h2,mul_zero,add_zero] at k
  exact k

theorem factor (m k : ℝ) :
    ((m-1)^2-k^2)*((m+1)^2-k^2)
      = ((k+m)^2-1)*((k-m)^2-1) := by ring

theorem hzero (m s : ℝ) (a : 1<m) :
    s/(m-1)+s/(m+1)=2*m*s/(m^2-1) := by
  have h1 : m-1≠0 := by linarith
  have h2 : m+1≠0 := by linarith
  have h3 : m^2-1≠0 := by nlinarith
  field_simp
  ring

theorem hcost (m s : ℝ) (a : 1<m) :
    (m^2-1)*(s/(m-1)+s/(m+1))=2*m*s := by
  rw [hzero m s a]
  have h : m^2-1≠0 := by nlinarith
  field_simp

theorem pulse (m t : ℝ) :
    -cos ((m-1)*t)+cos ((m+1)*t)= -2*sin (m*t)*sin t := by
  rw [sub_mul,add_mul,one_mul,cos_sub,cos_add]
  ring

theorem gap (a b x : ℝ) (ha : a^2-x^2≠0) (hb : b^2-x^2≠0) :
    1/(a^2-x^2)-1/(b^2-x^2) =
      (b^2-a^2)/((a^2-x^2)*(b^2-x^2)) := by
  field_simp
  ring

theorem signedAverage (x y : ℝ) :
    ((x+y)^2+(x-y)^2)/4=(x^2+y^2)/2 := by ring

theorem secondCost (x y : ℝ) (hy : 0 ≤ y) :
    (1+x^2)/4 ≤ (1+x^2)/2*((1+y)/2) := by
  nlinarith [mul_nonneg (sq_nonneg x) hy]

theorem hermiteBound (x c b : ℝ) (hc : 0≤c) (ht : c≤x^2)
    (hb : |b|≤1/2) :
    |b| * ((1+c)/2) ≤ (1+x^2)/4 := by
  calc
    _ ≤ (1/2)*((1+c)/2) := mul_le_mul_of_nonneg_right hb (by linarith)
    _ ≤ _ := by linarith

theorem gram (i j : ℝ) (ha : 1-(i-j)^2≠0) (hb : 1-(i+j)^2≠0) :
    1/(1-(i-j)^2)-1/(1-(i+j)^2) =
       -4*i*j/((1-(i-j)^2)*(1-(i+j)^2)) := by
  field_simp
  ring

theorem temple (b s l v : ℝ) (h : b<s) (q : (l-s)*(s-b)≤v) :
    l ≤ s+v/(s-b) := by
  have r := (le_div_iff₀ (sub_pos.mpr h)).mpr q
  linarith

end RandomGap

#print axioms RandomGap.rotate
#print axioms RandomGap.symmetric
#print axioms RandomGap.second
#print axioms RandomGap.det
#print axioms RandomGap.traceStep
#print axioms RandomGap.parityLaw
#print axioms RandomGap.evenAccept
#print axioms RandomGap.edge
#print axioms RandomGap.edgeAverage
#print axioms RandomGap.factor
#print axioms RandomGap.hzero
#print axioms RandomGap.hcost
#print axioms RandomGap.pulse
#print axioms RandomGap.gap
#print axioms RandomGap.signedAverage
#print axioms RandomGap.secondCost
#print axioms RandomGap.hermiteBound
#print axioms RandomGap.gram
#print axioms RandomGap.temple
