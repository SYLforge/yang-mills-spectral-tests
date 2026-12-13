import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Checks for the curvature test and the four enlargements in perimeter.tex.
We use abstract additive differences, so the two-form identity is independent
of lattice size. Only the commuting-difference hypothesis is imposed. -/

set_option autoImplicit false
noncomputable section
open Finset
namespace RectangleForce

section Cochains
variable {ι V : Type} [AddCommGroup V]
variable (D B : ι → V →+ V)

def edge (s : Finset ι) (j : ι → ι → V) (i : ι) : V :=
  ∑ k ∈ s, B k (j k i)

def cube (j : ι → ι → V) (k i l : ι) : V :=
  D k (j i l) - D i (j k l) + D l (j k i)

theorem curlGradient (u : V) (commute : ∀ i k v, D i (D k v) = D k (D i v)) (i k : ι) :
    D i (D k u)-D k (D i u) = 0 := by rw [commute, sub_self]

theorem cubeCurl (a : ι → V) (commute : ∀ i k v, D i (D k v) = D k (D i v)) (i k l : ι) :
    cube D (fun j m => D j (a m) - D m (a j)) k i l = 0 := by
  simp only [cube, map_sub]
  rw [commute k i, commute k l, commute i l]
  abel

theorem hodge (s : Finset ι) (j : ι → ι → V)
    (commute : ∀ i k v, D i (B k v) = B k (D i v)) (i l : ι) :
    D i (edge B s j l) - D l (edge B s j i) +
       ∑ k ∈ s, B k (cube D j k i l) =
       ∑ k ∈ s, B k (D k (j i l)) := by
  simp only [edge, map_sum, cube, map_add, map_sub, commute]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  abel

theorem signedCurrent (s : Finset ι) (j : ι → ι → V)
    (commute : ∀ i k v, B i (B k v) = B k (B i v))
    (anti : ∀ i k, j i k = -j k i) :
    (∑ i ∈ s, B i (edge B s j i)) = -(∑ i ∈ s, B i (edge B s j i)) := by
  simp only [edge, map_sum]
  conv_lhs => rw [sum_comm]
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [commute k i, anti i k, map_neg, map_neg]
end Cochains

section Occupation
variable {I J : Type}

theorem meanInteraction (p : Finset I) (s : Finset J) (w : I → ℝ) (n : I → J → ℝ) :
    (∑ i ∈ p, ∑ j ∈ p, w i*w j*(∑ e ∈ s, n i e*n j e)) =
        ∑ e ∈ s, (∑ i ∈ p, w i*n i e)^2 := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem higherInteraction (p : Finset I) (s : Finset J)
    (w : I → ℝ) (n : I → J → ℝ) (B : ℝ) (l : ℕ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∀ i e, 0 ≤ n i e)
    (cap : ∀ i j, ∑ e ∈ s, n i e*n j e ≤ B) :
    (∑ i ∈ p, ∑ j ∈ p, w i*w j*(∑ e ∈ s, n i e*n j e)^(l+1)) ≤
        B^l*∑ e ∈ s, (∑ i ∈ p, w i*n i e)^2 := by
  rw [← meanInteraction p s w n, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have low : 0 ≤ ∑ e ∈ s, n i e*n j e :=
      sum_nonneg (fun e _ => mul_nonneg (hn i e) (hn j e))
  rw [pow_succ, mul_left_comm (B^l) (w i*w j)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ low (cap i j) l) low)
    (mul_nonneg (hw i) (hw j))

theorem oneStage (s : Finset J) (f : J → ℝ) (u v : ℝ)
    (hu : 0 ≤ u) (hf : ∀ e, 0 ≤ f e) (hm : ∀ e, f e ≤ u)
    (ht : ∑ e ∈ s, f e ≤ v) : ∑ e ∈ s, f e^2 ≤ u*v := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hu)
  rw [mul_sum]
  exact sum_le_sum (fun e _ => by rw [sq]; exact mul_le_mul_of_nonneg_right (hm e) (hf e))
end Occupation

theorem dyadicWidth (w s : ℝ) (hs : s < (2*w)^2) : s ≤ 4*w^2 := by linarith

theorem fourStages (P : ℝ → Prop) (r : ℝ) (start : P r)
    (step : ∀ u, P u → P (u^2)) : P (r^16) := by
  have k := step _ (step _ (step _ (step r start)))
  convert k using 1
  ring

theorem response (z h p d : ℝ) : z*h-p*d = (z-p)*h+p*(h-d) := by ring

#print axioms curlGradient
#print axioms cubeCurl
#print axioms hodge
#print axioms signedCurrent
#print axioms meanInteraction
#print axioms higherInteraction
#print axioms oneStage
#print axioms dyadicWidth
#print axioms fourStages
#print axioms response
end RectangleForce
end
