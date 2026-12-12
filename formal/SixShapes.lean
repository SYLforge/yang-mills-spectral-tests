import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite steps of the rectangular test and the phase count.
For the last result, the vectors v are already projected onto the span
of the u's. The spanning hypothesis uses finite coefficient sums. -/
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace SixShapes

theorem cubic (x : ℝ) (h : 0 ≤ x) :
    |(if 1 ≤ 2*x then (1:ℝ) else 0) - (3*x^2-2*x^3)| ≤ 4*x*(1-x)^2 := by
  split_ifs with k
  · rw [show 1-(3*x^2-2*x^3) = (1+2*x)*(1-x)^2 by ring, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have a : 0 ≤ 3*x^2-2*x^3 := by
      rw [show 3*x^2-2*x^3=x^2*(3-2*x) by ring]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    rw [zero_sub,abs_neg,abs_of_nonneg a]
    have b : 0 ≤ x*(1-2*x)*(4-3*x) :=
      mul_nonneg (mul_nonneg h (by linarith)) (by linarith)
    linarith

variable {I : Type}

theorem rounding (s : Finset I) (x : I → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    |(∑ i ∈ s, if 1 ≤ 2*x i then (1:ℝ) else 0)
          - (3*(∑ i ∈ s, x i ^ 2)-2*(∑ i ∈ s, x i ^ 3))| ≤
      4*((∑ i ∈ s, x i) - 2*(∑ i ∈ s, x i^2) + ∑ i ∈ s, x i ^ 3) := by
  calc
    _ = |∑ i ∈ s, ((if 1 ≤ 2*x i then (1:ℝ) else 0) - (3*x i^2-2*x i^3))| := by
        simp only [sum_sub_distrib, ← mul_sum]
    _ ≤ ∑ i ∈ s, 4*x i*(1-x i)^2 :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => cubic _ (hx i hi))
    _ = _ := by
      simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl (fun i _ => by ring)

theorem cornerCount (m S B E : ℝ) (h : 0 ≤ B-S) (g : 2*(B-S) ≤ E*B)
    (mom : |m-(3*S-2*B)| ≤ 4*(B-2*S+B)) :
    |m-B| ≤ (11/2)*(E*B) := by
  rw [abs_le] at mom ⊢
  constructor <;> linarith

theorem allCount (m x y z k E : ℝ)
    (a : |x-k| ≤ E*k) (b : |y-k| ≤ E*k) (c : |z-k| ≤ E*k)
    (mom : |m-(3*y-2*z)| ≤ 4*(x-2*y+z)) :
    |m-k| ≤ 21*(E*k) := by
  rw [abs_le] at a b c mom ⊢
  constructor <;> linarith

theorem transverseCost (j L : ℝ) (hj : 3 ≤ j) (hl : j ≤ L) :
    2*j-1+4*(j-1)*(j-2) ≤ 4*L^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L+j by linarith)]

theorem shortTail (u : ℝ) (a : 0 ≤ u) (b : 2*u ≤ 1) :
    u ≤ 4*(u*(1-u)^2) := by
  have t := mul_nonneg (mul_nonneg a (show 0 ≤ 1-2*u by linarith))
    (show 0 ≤ 3-2*u by linarith)
  linarith

theorem cornerArithmetic (a b c d e z : ℝ) :
    ((a+4*b+6*c+4*d+e)-16*z =
     16*((a+4*b+6*c+4*d+e)/16-z)) ∧
    (2*((3*a-b)/2 + 3*((3*b-c)/2) + 3*((3*c-d)/2) + (3*d-e)/2)
     = 3*a+8*b+6*c-e) := by
  constructor <;> ring

theorem firstRoot (p : ℕ) (hp : 1 ≤ p) :
    2^p ≥ 2*p := by
  induction p with
  | zero => omega
  | succ n ih =>
    by_cases k : n=0
    · simp [k]
    have b := ih (by omega)
    rw [pow_succ]
    omega

theorem threshold (k r m D : ℕ) (hr : 1 ≤ r)
    (h : 2*D^2 ≤ 2^((r-1)*k*m)) :
    2*D^2*2^(k*m) ≤ 2^(r*k*m) := by
  have e : r*k*m = (r-1)*k*m + k*m := by
    calc
      _ = (r-1+1)*k*m := by rw [Nat.sub_add_cancel hr]
      _ = _ := by ring
  rw [e, pow_add]
  exact Nat.mul_le_mul_right _ h

section Shift

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [Fintype I]

-- For columns indexed by (degree, initial vector), the condition on the
-- inner products is the one-step Hankel identity.
theorem symmetricRealization (u v : I → H)
    (gen : ∀ x : H, ∃ c : I → ℂ, (∑ i, c i • u i) = x)
    (symm : ∀ i j, ⟪v i, u j⟫_ℂ = ⟪u i, v j⟫_ℂ) :
    ∃ T : H →ₗ[ℂ] H, (∀ i, T (u i) = v i) ∧
      (∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) := by
  classical
  let coeff := fun x => (gen x).choose
  let f := fun x => ∑ i, coeff x i • v i
  have decomp (x : H) : (∑ i, coeff x i • u i) = x := (gen x).choose_spec
  have eq (x : H) (j : I) : ⟪f x, u j⟫_ℂ = ⟪x, v j⟫_ℂ := by
    calc
      _ = ⟪∑ i, coeff x i • u i, v j⟫_ℂ := by
          simp only [f, sum_inner, inner_smul_left, symm]
      _ = _ := by rw [decomp]
  have sep (x y : H) (h : ∀ i, ⟪x, u i⟫_ℂ = ⟪y, u i⟫_ℂ) : x = y := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    calc
      _ = ⟪x-y, ∑ i, coeff (x-y) i • u i⟫_ℂ := by rw [decomp]
      _ = 0 := by simp [inner_sum, inner_smul_right, inner_sub_left, h]
  let T : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => sep _ _ (fun j => by simp only [eq, inner_add_left])
      map_smul' := fun r x => sep _ _ (fun j => by simp only [eq, inner_smul_left, RingHom.id_apply]) }
  refine ⟨T,?_,?_⟩
  · intro i
    exact sep _ _ (fun j => (eq (u i) j).trans (symm i j).symm)
  · intro x y
    change ⟪f x,y⟫_ℂ = ⟪x,f y⟫_ℂ
    calc
      _ = ⟪f x,∑ i, coeff y i • u i⟫_ℂ := by rw [decomp]
      _ = _ := by simp only [f, inner_sum, inner_smul_right] at eq ⊢
                  simp_rw [eq]

end Shift

#print axioms cubic
#print axioms rounding
#print axioms cornerCount
#print axioms allCount
#print axioms transverseCost
#print axioms shortTail
#print axioms cornerArithmetic
#print axioms firstRoot
#print axioms threshold
#print axioms symmetricRealization
end SixShapes
