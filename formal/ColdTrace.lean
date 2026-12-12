import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Algebra for the logarithmic-time criterion. On a real lattice transfer
space the columns below can be real, before resolving spatial momentum.
The infinite operator estimates and reconstruction are external. -/
set_option autoImplicit false
open Finset

namespace ColdTrace

variable {I J : Type}

theorem gramIdentity (s : Finset I) (t : Finset J) (v : I → J → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, (∑ a ∈ t, v i a*v j a)^2) =
    (∑ a ∈ t, ∑ b ∈ t, (∑ i ∈ s, v i a*v i b)^2) := by
  have expand {K : Type} (d : Finset K) (p : K → ℝ) :
      (∑ z ∈ d, p z)^2 = ∑ z ∈ d, ∑ w ∈ d, p z*p w := by
    rw [sq, sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  rw [← sum_product' (s := s) (t := s), ← sum_product' (s := t) (t := t)]
  simp_rw [← sum_product']
  rw [sum_product, sum_product (s := t ×ˢ t), sum_comm]
  refine sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => ?_))
  ring

theorem retained (s : Finset I) (t u : Finset J) (hu : u ⊆ t) (v : I → J → ℝ) :
    (∑ i ∈ s, ∑ a ∈ u, (v i a)^2)^2 ≤
      u.card * ∑ i ∈ s, ∑ j ∈ s, (∑ a ∈ t, v i a*v j a)^2 := by
  let f := fun a : J => ∑ i ∈ s, (v i a)^2
  have cs := sum_mul_sq_le_sq_mul_sq u (fun _ => (1:ℝ)) f
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at cs
  rw [sum_comm,gramIdentity]
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans (sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => sq_nonneg (f i))) ?_
  refine sum_le_sum (fun a ha => ?_)
  have h := single_le_sum (s := t) (f := fun b => (∑ i ∈ s, v i a*v i b)^2)
    (fun b _ => sq_nonneg _) ha
  simpa only [f, sq] using h

-- Square roots of the Gibbs probabilities are denoted by p.
theorem discard (u : Finset J) (p y : J → ℝ) (δ G : ℝ)
    (h : ∑ i ∈ u, (p i)^2 ≤ δ) (hh : ∑ i ∈ u, (y i)^2 ≤ G) :
    (∑ i ∈ u, p i*y i)^2 ≤ δ*G := by
  refine (sum_mul_sq_le_sq_mul_sq u p y).trans ?_
  exact mul_le_mul h hh (sum_nonneg fun i _ => sq_nonneg _)
    ((sum_nonneg fun i _ => sq_nonneg _).trans h)

theorem columnTail (u : Finset J) (p : J → ℝ) (n a : ℝ)
    (hp : ∀ i ∈ u, 0 ≤ p i) (hi : ∀ i ∈ u, n*p i ≤ a)
    (ha : ∑ i ∈ u, p i ≤ a) :
    n*(∑ i ∈ u, (p i)^2) ≤ a^2 := by
  have pos : 0 ≤ a := (sum_nonneg hp).trans ha
  calc
    _ ≤ ∑ i ∈ u, a*p i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i h
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hi i h) (hp i h)
    _ ≤ _ := by rw [← mul_sum,sq]; exact mul_le_mul_of_nonneg_left ha pos

-- Index by a pair of eigenvectors of S and H with S-eigenvalue s>0.
-- Take x = s^L, a = s^r * squared overlap / Z and y = eigenvalue of H.
-- The remainder r can be nonzero. No positivity of H is required.
theorem windows (s : Finset I) (a x y : I → ℝ) (k : ℕ) (hk : Even k)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hx : ∀ i ∈ s, 0 < x i)
    (hw : ∑ i ∈ s, a i * x i ^ k = 1) :
    (∑ i ∈ s, a i * x i ^ k * (y i / x i)) ^ k ≤
       ∑ i ∈ s, a i * y i ^ k := by
  refine (Real.pow_arith_mean_le_arith_mean_pow_of_even s
    (fun i => a i * x i ^ k) (fun i => y i / x i)
    (fun i hi => mul_nonneg (ha i hi) (pow_nonneg (hx i hi).le _)) hw hk).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  rw [mul_assoc, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (hx i hi).ne')]

-- A count of fresh roots, given components of size at least two.
theorem roots (sizes : List ℕ) (h : ∀ a ∈ sizes, 2 ≤ a) :
    2*sizes.length ≤ sizes.sum := by
  induction sizes with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [List.length_cons,List.sum_cons]
    have t := ih h.2
    omega

theorem forestCost (k r M : ℕ) (hr : r ≤ k) (hm : k ≤ M) :
    M^r * (2*k)^(2*k-r) ≤ 4^k * (M*k)^k := by
  have hc : 2*k-r = k + (k-r) := by omega
  have h2 : 2^(2*k-r) ≤ (4:ℕ)^k := by
    rw [show (4:ℕ) = 2^2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_pow, hc, pow_add k]
  calc
    _ ≤ M^r * (4^k * (k^k * M^(k-r))) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (hc ▸ h2) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _))
    _ = 4^k * (M^r * M^(k-r) * k^k) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hr, mul_pow]

theorem evenChoice (n : ℕ) : Even (2*(n/2)) ∧ 2*(n/2) ≤ n ∧ n < 2*(n/2)+2 := by
  exact ⟨even_two_mul _, by omega, by omega⟩

#print axioms gramIdentity
#print axioms retained
#print axioms discard
#print axioms columnTail
#print axioms windows
#print axioms roots
#print axioms forestCost
#print axioms evenChoice
end ColdTrace
