import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite algebra for the perimeter comparison, transport of center frames,
and the Fourier and covariance estimates for a Wilson grid.
-/

set_option autoImplicit false
open Finset
noncomputable section
namespace GridHeat

theorem mixed {a b c : ℝ} (h : ∀ x y : ℝ, 0 ≤ a*x^2 + 2*b*x*y + c*y^2) :
    b^2 ≤ a*c := by
  have hc : 0 ≤ c := by simpa using h 0 1
  rcases hc.eq_or_lt with he | hp
  · subst c
    by_cases hb : b = 0
    · simp [hb]
    have p := h 1 (-(a+1)/(2*b))
    have aux : 2*b*1*(-(a+1)/(2*b)) = -(a+1) := by field_simp
    rw [aux] at p
    linarith
  · apply le_of_mul_le_mul_right _ hp
    nlinarith [h c (-b)]

theorem scaledMixed {p e m u v : ℝ} (hu : 0 ≤ u)
    (hp : p ≤ u) (he : e ≤ v)
    (h : ∀ x y : ℝ, 0 ≤ (p+u)*x^2+2*m*x*y+(e+u)*y^2) :
    m^2 ≤ 2*u*(v+u) := by
  have h0 : 0 ≤ e+u := by simpa using h 0 1
  exact (mixed h).trans (mul_le_mul (by linarith) (by linarith) h0 (by linarith))

theorem coefficientGain {p q c j u s : ℝ} (hj : s-u ≤ j)
    (hp : p ≤ s+u) (hq : p-u ≤ q)
    (hc : j-p-u ≤ c) : s-6*u ≤ q+2*c := by linarith

theorem extrapolate {s t b d a e f0 f1 f2 : ℝ}
    (hb : 0 < b) (hs : b ≤ s) (hd : d = b/2)
    (h : (f2-f1)*(b-d) ≤ (f1-f0)*(s-b))
    (h0 : a*(d+t)-e ≤ f0) (h1 : f1 ≤ a*(b+t)+e) :
    f2 ≤ a*(s+t)+e+4*e*(s-b)/b := by
  have v := mul_le_mul_of_nonneg_right
    (show f1-f0 ≤ a*(b-d)+2*e by linarith) (sub_nonneg.mpr hs)
  have w := mul_le_mul_of_nonneg_right h1 hb.le
  rw [add_comm (a*(s+t)+e)]
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ hb).mpr
  rw [hd] at h v
  linarith

section Algebra
variable {R : Type} [Ring R]
def path (z : ℕ → R) : ℕ → R
  | 0 => 1
  | k+1 => path z k * z k

theorem frame (z x : ℕ → R) (p q : ℕ → R)
    (h : ∀ i, q i*p i = 1) (hx : ∀ i, x i=p i*z i*q (i+1)) (n : ℕ) :
    path x n*p n = p 0*path z n := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,path,hx]
    simp only [mul_assoc, h, mul_one]
    rw [← mul_assoc, ih, mul_assoc]

theorem duhamel (u v : ℕ → R) (w : ℕ → ℕ → R)
    (hw : ∀ i n, i < n → w i n = v i*w (i+1) n)
    (he : ∀ i, w i i = 1) (n : ℕ) :
    path u n - w 0 n =
       ∑ i ∈ range n, path u i * (u i-v i) * w (i+1) n := by
  have a (i : ℕ) (hi : i ∈ range n) :
      path u i * (u i-v i) * w (i+1) n =
        path u (i+1) * w (i+1) n - path u i * w i n := by
    rw [path,hw i n (mem_range.mp hi),mul_sub,sub_mul,mul_assoc _ (v i)]
  rw [sum_congr rfl a, sum_range_sub (fun i => path u i * w i n)]
  simp [he,path]
end Algebra

theorem sharedCovariance (u v y : ℝ) :
    u*v*((1+3*y^4)/4-y^3) = u*v*(1-y)^2*(1+2*y+3*y^2)/4 := by ring

theorem sharedPositive (y : ℝ) (hy : y < 1) :
    0 < (1+3*y^4)/4-y^3 := by
  have h := sharedCovariance 1 1 y
  simp only [one_mul] at h
  rw [h]
  have a : 0 < 1-y := by linarith
  have b : 0 < 1+2*y+3*y^2 := by nlinarith [sq_nonneg (3*y+1)]
  positivity

def tail (n : ℕ) : ℝ :=
  4*(2/3:ℝ)^n+9*(3/7:ℝ)^n+(6:ℝ)^n*((1/4:ℝ)^(2*n-2)+(1/4:ℝ)^(2*n-3)/(2*n-3:ℕ))

theorem smallDensity : tail 32 < 1/100000 ∧ tail 64 < 1/40000000000 := by
  norm_num [tail]

theorem interaction (x y a b : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    a*(x+x*y)/y - b*(x*y)/(x*y) - a*(x+x*y)/y = -b := by
  field_simp
  ring

end GridHeat

#print axioms GridHeat.mixed
#print axioms GridHeat.scaledMixed
#print axioms GridHeat.coefficientGain
#print axioms GridHeat.extrapolate
#print axioms GridHeat.frame
#print axioms GridHeat.duhamel
#print axioms GridHeat.sharedCovariance
#print axioms GridHeat.sharedPositive
#print axioms GridHeat.smallDensity
#print axioms GridHeat.interaction
