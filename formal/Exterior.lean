import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite algebra in the exterior-power certificate. List entries denote
thermal weights, counted with multiplicities. No asymptotic assumptions. -/
set_option autoImplicit false
namespace ExteriorCheck

noncomputable def s : List ℝ → ℝ
  | [] => 0
  | a :: l => a+s l

noncomputable def s2 : List ℝ → ℝ
  | [] => 0
  | a :: l => a^2+s2 l

noncomputable def s3 : List ℝ → ℝ
  | [] => 0
  | a :: l => a^3+s3 l

noncomputable def e2 : List ℝ → ℝ
  | [] => 0
  | a :: l => a*s l+e2 l

noncomputable def e3 : List ℝ → ℝ
  | [] => 0
  | a :: l => a*e2 l+e3 l

theorem second (l : List ℝ) : 2*e2 l = s l^2 - s2 l := by
  induction l with
  | nil => simp [s,s2,e2]
  | cons a l ih =>
    simp only [s,s2,e2]
    linarith

theorem third (l : List ℝ) :
    6*e3 l = s l^3 - 3*s l*s2 l + 2*s3 l := by
  induction l with
  | nil => simp [s,s2,s3,e3]
  | cons a l ih =>
    simp only [s,s2,s3,e3]
    linarith [congrArg (fun x : ℝ => 3*a*x) (second l)]

theorem positive (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a) :
    0 ≤ s l ∧ 0 ≤ e2 l ∧ 0 ≤ e3 l := by
  induction l with
  | nil => simp [s,e2,e3]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨ha,ht⟩ := h
    obtain ⟨h1,h2,h3⟩ := ih ht
    simp only [s,e2,e3]
    exact ⟨add_nonneg ha h1,add_nonneg (mul_nonneg ha h1) h2,
      add_nonneg (mul_nonneg ha h2) h3⟩

theorem tail (b : ℝ) (l : List ℝ) (hb : 0 ≤ b)
    (h : ∀ a ∈ l, 0 ≤ a ∧ a ≤ b) :
    s l^2 ≤ 2*e3 (1 :: b :: l) := by
  have hsq : s2 l ≤ b*s l := by
    clear hb
    induction l with
    | nil => simp [s,s2]
    | cons a l ih =>
      simp only [List.forall_mem_cons] at h
      simp only [s,s2]
      linarith [ih h.2,mul_le_mul_of_nonneg_right h.1.2 h.1.1]
  obtain ⟨h1,h2,h3⟩ := positive l (fun a ha => (h a ha).1)
  simp only [e3,e2]
  linarith [second l,mul_nonneg hb h1,mul_nonneg hb h2]

theorem smallAtoms (l : List ℝ) (h : ∀ a ∈ l, 0 ≤ a ∧ 3*a ≤ 1) :
    27*s2 l-18*s3 l ≤ 7*s l := by
  induction l with
  | nil => simp [s,s2,s3]
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [s,s2,s3]
    have q : 0 ≤ a*(1-3*a)*(7-6*a) :=
      mul_nonneg (mul_nonneg h.1.1 (by linarith [h.1.2])) (by linarith [h.1.2])
    linarith [ih h.2]

theorem headTest (l : List ℝ) (hn : s l = 1) (hh : 27*e3 l < 1)
    (hp : ∀ a ∈ l, 0 ≤ a) : ∃ a ∈ l, 1 < 3*a := by
  by_contra! h
  have t := smallAtoms l (fun a ha => ⟨hp a ha,h a ha⟩)
  have v := third l
  rw [hn] at t v
  linarith

-- B(2s) ≤ B(s)^2 applied to the nonnegative products in an exterior trace.
theorem square {I : Type} (u : Finset I) (w : I → ℝ) (h : ∀ i ∈ u, 0 ≤ w i) :
    ∑ i ∈ u, (w i)^2 ≤ (∑ i ∈ u, w i)^2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h hi) (h i hi)

theorem rankTwoCost :
    (27:ℕ)^2 * ((1+2)*249748959008025+2) = 546200973350552133 := by
  decide +kernel

#print axioms second
#print axioms third
#print axioms positive
#print axioms tail
#print axioms smallAtoms
#print axioms headTest
#print axioms square
#print axioms rankTwoCost
end ExteriorCheck
