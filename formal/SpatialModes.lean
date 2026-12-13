import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Algebraic steps in estimates of spatial Wilson lines, projection costs
and trial states. No functional integral or transfer is axiomatized here. -/
set_option autoImplicit false
namespace SpatialModes
open Finset
variable {I : Type}

theorem spectralFilter (x r : ℝ) (hx : 0 ≤ x) (hr : 0 < r) :
    x*(r/(x+r))^2 ≤ r/4 := by
  have h : 0 < x+r := by linarith
  field_simp
  nlinarith [mul_nonneg hr.le (sq_nonneg (x-r))]

theorem normVariance (s : Finset I) (r : I → ℝ)
    (hs : ∑ i ∈ s, (r i)^2 = (s.card:ℝ)) (a : ℝ)
    (ha : (s.card:ℝ)*a = ∑ i ∈ s, r i) (hn : 0 ≤ a) (hu : a ≤ 1) :
    ∑ i ∈ s, (1-r i)^2 ≤ 2*∑ i ∈ s, (r i-a)^2 := by
  have h1 (i : I) : (1-r i)^2 = 1-2*r i+(r i)^2 := by ring
  have h2 (i : I) : (r i-a)^2 = (r i)^2-2*a*r i+a^2 := by ring
  have h3 : 0 ≤ ((s.card:ℝ)*a)*(1-a) :=
    mul_nonneg (by positivity) (by linarith)
  simp only [h1,h2,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,hs,←ha]
  linarith

theorem lineCost (D r t : ℝ) (hd : 0 ≤ D) (hr : 0 ≤ r) (hu : D ≤ 2)
    (h : r*D ≤ t) :
    D^2 ≤ 2*t^2+8*(1-r)^2 := by
  have ht := pow_le_pow_left₀ (mul_nonneg hr hd) h 2
  have u : ((1-r)*D)^2 ≤ 4*(1-r)^2 := by
    rw [mul_pow,mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  nlinarith [sq_nonneg (r*D-(1-r)*D)]

theorem pairComparison (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1) :
    1-u*v ≤ (1-u)+(1-v) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]

theorem eigenTest (x y z a b : ℝ) (ha : 0 < a)
    (h : a*y ≤ z) (hu : z ≤ a*x*b)
    (hn : 0 < x) :
    1-b ≤ (x-y)/x := by
  apply (le_div_iff₀ hn).mpr
  have p : y ≤ x*b := by
    apply le_of_mul_le_mul_left _ ha
    linarith
  linarith

theorem sectorTriangle (A B C : I → ℝ) (s : Finset I)
    (hc : ∀ i ∈ s, C i = A i-B i) :
    (∑ i ∈ s, A i^2) ≤ 2*(∑ i ∈ s, B i^2)+2*(∑ i ∈ s, C i^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [hc i hi]
  nlinarith [sq_nonneg (A i-2*B i)]

theorem chordRecursion (s t u v d : ℝ) :
    (s-u)^2+t^2+v^2-2*t*v*d =
    (s-u)^2+(t-v)^2+t*v*(2-2*d) := by ring

theorem pinExponent (d X : ℝ) (hp : 0 < d) (h : X ≤ d^11) :
    X/d^9 + d^2 ≤ 2*d^2 := by
  have p : X/d^9 ≤ d^2 := by
    rw [div_le_iff₀ (by positivity),← pow_add]
    exact h
  linarith

theorem shortSide (a b L f g h : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 2*b ≤ L)
    (hl : 0 < L) (hf : f ≤ 0) (hh : h ≤ 0)
    (hc : (L-a)*f ≤ (L-b)*g + (b-a)*h) :
    2*f ≤ g := by
  apply le_of_mul_le_mul_left _ (show 0 < L-b by linarith)
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab) hh,
     mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ L-2*b+a by linarith) hf]

theorem heatBound (a c K B : ℝ) (ha : 0 ≤ a)
    (h1 : a < 1) (h : 4*B ≤ K*(1-a)*(1-2*c)) :
    2*a*B/(1-a)-a*K/2 ≤ -a*c*K := by
  have p : 0 < 1-a := by linarith
  have t : 2*a*B/(1-a) ≤ a*K/2-a*c*K := by
    apply (div_le_iff₀ p).mpr
    linarith [mul_le_mul_of_nonneg_left h ha]
  linarith

theorem rowCost (x m : ℝ) (hu : x ≤ 1) (n : ℕ)
    (h : (1-x)^n ≤ m) : 1-m ≤ n*x := by
  have w := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith) n
  rw [← sub_eq_add_neg] at w
  linarith

#print axioms spectralFilter
#print axioms normVariance
#print axioms lineCost
#print axioms pairComparison
#print axioms eigenTest
#print axioms sectorTriangle
#print axioms chordRecursion
#print axioms pinExponent
#print axioms shortSide
#print axioms heatBound
#print axioms rowCost
end SpatialModes
