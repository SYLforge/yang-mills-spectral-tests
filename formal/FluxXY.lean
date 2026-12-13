import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebraic steps for the winding comparison and detour test.
The hypotheses concerning Fourier integrals and the finite walk test
are inputs here. All sums below are finite. -/
set_option autoImplicit false
open Finset

namespace FluxXY
variable {I : Type}

theorem conditional (p n z rest a d t : ℝ)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (_hz : 0 ≤ z) (hr : 0 ≤ rest)
    (ha : 0 ≤ a) (hl : d+a ≤ 1) (h : p+n+z+rest=1)
    (hpair : (z*t)^2 ≤ p*n)
    (hdet : d^2 ≤ 4*(1-d)*(1-a-d)*t^2) :
    z+a*(p+rest) ≤ 1-d := by
  have h1 : 0 ≤ 1-d := by linarith
  have h2 : 0 ≤ 1-a-d := by linarith
  let x := (1-a-d)*p
  let y := (1-d)*n
  have hx : 0 ≤ x := mul_nonneg h2 hp
  have hy : 0 ≤ y := mul_nonneg h1 hn
  have hz2 : (d*z)^2 ≤ 4*x*y := by
    have h3 := mul_le_mul_of_nonneg_right hdet (sq_nonneg z)
    have h4 := mul_le_mul_of_nonneg_left hpair
      (show 0 ≤ 4*(1-d)*(1-a-d) by positivity)
    unfold x y
    linarith
  have hz3 : d*z ≤ x+y := by
    by_contra! hbad
    have k : 0 < (d*z-(x+y))*(d*z+(x+y)) :=
      mul_pos (sub_pos.mpr hbad) (by linarith)
    nlinarith [sq_nonneg (x-y)]
  have hw := mul_nonneg h2 hr
  unfold x y at hz3
  linarith [congrArg (fun v : ℝ => d*v) h]

theorem divided (p n z a b c r g : ℝ) (hp : p = r*a)
    (hn : n = r*b) (hz : z = c) (h : c^2*g^2 ≤ a*b) :
    (z*(r*g))^2 ≤ p*n := by
  rw [hp,hn,hz]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

theorem cycleDenominator (num den path c : ℝ)
    (hn : path ≤ num) (hd : 0 < den)
    (he : den*(1-c) ≤ 1) (hp : 0 ≤ path) :
    path*(1-c) ≤ num/den := by
  apply (le_div_iff₀ hd).mpr
  linarith [mul_le_mul_of_nonneg_left he hp]

theorem compensate (w z u b c X Y : ℝ)
    (hw : 0 ≤ w) (hz : 0 ≤ z) (hb : 0 < b) (hc : 0 < c)
    (hx : 0 ≤ X) (hy : Y ≤ X/c) (ht : z*w*b ≤ u*c) :
    z*w*Y ≤ u*X/b := by
  have h := mul_le_mul_of_nonneg_left hy (mul_nonneg hz hw)
  apply h.trans
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ hc hb).mpr
  linarith [mul_le_mul_of_nonneg_right ht hx]

theorem fluxSum (s : Finset I) (p : I → ℝ) (f : I → ℝ) (m r : ℝ)
    (n : ℕ) (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hm : ∀ i ∈ s, p i ≤ m)
    (ha : ∑ i ∈ s, f i*p i ≤ r) (hn : 0 ≤ m) :
    ∑ i ∈ s, f i*p i^(n+1) ≤ r*m^n := by
  calc
    _ ≤ ∑ i ∈ s, f i*p i*m^n := by
      apply sum_le_sum
      intro i hi
      rw [pow_succ',← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hp i hi) (hm i hi) n)
        (mul_nonneg (hf i hi) (hp i hi))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right ha (pow_nonneg hn _)

theorem fluxLower (P Z : ℝ) (n : ℕ)
    (hp : 0 ≤ P) (hz : 0 < Z) (ht : Z ≤ 1) :
    P^n ≤ P^n/Z := by
  exact (le_div_iff₀ hz).mpr (mul_le_of_le_one_right (pow_nonneg hp n) ht)

theorem twistCovariance (a b c d R : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : a ≤ R/4) (hv : b ≤ R/4) (hw : c ≤ R/4) (hx : d ≤ R/4) :
    |a-b-c+d| ≤ R/2 := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem projectedStep (s : Finset I) (a f : I → ℝ) (C : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hf : ∀ i ∈ s, f i ≤ C)
    (hc : 0 ≤ C) (h : ∑ i ∈ s, a i < 1) :
    (∑ i ∈ s, a i*f i) ≤ C := by
  calc
    _ ≤ ∑ i ∈ s, a i*C :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (ha i hi))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hc h.le

#print axioms conditional
#print axioms divided
#print axioms cycleDenominator
#print axioms compensate
#print axioms fluxSum
#print axioms fluxLower
#print axioms twistCovariance
#print axioms projectedStep

end FluxXY
