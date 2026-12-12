import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
set_option autoImplicit false

/-! The finite geometry in the support lemma. The outer two variables are
frequency and one momentum component. y2 denotes the sum of squares of the
two auxiliary coordinates in the wave extension. No PDE claim is made here.
-/
namespace EnergyDensity

def band (B L t x : ℝ) := B < t + |x| ∧ t < L

def future (t x y2 : ℝ) := 0 < t ∧ x^2+y2 < t^2

theorem segment {B L a c S : ℝ} (h1 : B < a) (h2 : a < c) (h3 : c < L) (h4 : 0 < S)
    (σ : ℝ) (hσ : |σ| = 1) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    future (c-(a-S)) (σ*S) 0 ∧
      band B L (r*(a-S)+(1-r)*c) (r*σ*S) := by
  have hx : (σ*S)^2 = S^2 := by rw [← sq_abs, abs_mul, hσ, one_mul, abs_of_pos h4]
  constructor
  · unfold future
    rw [hx]
    constructor
    · linarith
    · nlinarith
  · unfold band
    rw [abs_mul,abs_mul,hσ,abs_of_nonneg hr,abs_of_pos h4]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr h2.le)]

theorem cover {a τ c S : ℝ} (ht : 0 < τ) (ha : a < τ)
    (hc : 2*τ < c) (hS : 0 < S) (hbig : τ^2 < 2*S*(τ-a))
    (x y2 : ℝ) (hball : x^2+y2 ≤ τ^2) :
    future (c-τ) (-x) y2 ∧
    ∃ σ : ℝ, |σ| = 1 ∧ future (τ-(a-S)) (x-σ*S) y2 := by
  constructor
  · unfold future
    constructor
    · linarith
    · rw [neg_sq]; nlinarith
  · have aux (σ : ℝ) (h : σ^2 = 1) (hpos : 0 ≤ x*σ) :
        future (τ-(a-S)) (x-σ*S) y2 := by
      unfold future
      constructor
      · linarith
      · have hm : (σ*S)^2 = S^2 := by rw [mul_pow,h,one_mul]
        nlinarith [mul_nonneg hpos hS.le, sq_nonneg (τ-a)]
    rcases le_total 0 x with hx | hx
    · exact ⟨1, abs_one, aux 1 (by norm_num) (by simpa)⟩
    · exact ⟨-1, by norm_num, aux (-1) (by norm_num) (by simpa)⟩

theorem geometry (B L : ℝ) (hB : 0 ≤ B) (hgap : 2*B < L) :
    ∃ a τ c S : ℝ, B < a ∧ a < τ ∧ 2*τ < c ∧ c < L ∧ 0 < S ∧
      (∀ σ : ℝ, |σ| = 1 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        future (c-(a-S)) (σ*S) 0 ∧ band B L (r*(a-S)+(1-r)*c) (r*σ*S)) ∧
      (∀ x y2 : ℝ, x^2+y2 ≤ τ^2 → future (c-τ) (-x) y2 ∧
        ∃ σ : ℝ, |σ| = 1 ∧ future (τ-(a-S)) (x-σ*S) y2) := by
  let τ := (2*B+L)/4
  let a := (B+τ)/2
  let c := (2*τ+L)/2
  let S := τ^2/(τ-a)
  have ht : 0 < τ := by dsimp [τ]; linarith
  have h1 : B < a := by dsimp [a,τ]; linarith
  have h2 : a < τ := by dsimp [a,τ]; linarith
  have h3 : 2*τ < c := by dsimp [c,τ]; linarith
  have h4 : c < L := by dsimp [c,τ]; linarith
  have ha : 0 < τ-a := by linarith
  have h5 : 0 < S := by dsimp [S]; positivity
  have hb : τ^2 < 2*S*(τ-a) := by
    dsimp [S]
    rw [mul_assoc, div_mul_cancel₀ _ ha.ne']
    nlinarith [sq_pos_of_pos ht]
  exact ⟨a,τ,c,S,h1,h2,h3,h4,h5,segment h1 (by linarith) h4 h5,
    cover ht h2 h3 h5 hb⟩

#print axioms geometry
end EnergyDensity
