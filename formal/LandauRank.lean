import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
Algebra for the magnetic energy. L and R can act on the space of
smooth sections. The Fourier and limiting arguments are separate.
-/

set_option autoImplicit false
namespace LandauRank

section Algebra
variable {A : Type} [Ring A]

theorem ladder (L R : A) (h : L*R=R*L+2) (n : ℕ) :
    L*R^(n+1) = R^(n+1)*L+((n:A)+1)*2*R^n := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ R (n+1),← mul_assoc,ih,add_mul,mul_assoc _ L R,h,Nat.cast_succ]
    noncomm_ring

theorem ordered (L R : A) (h : L*R=R*L+2) (j : ℕ) :
    ((R*L)-2*(j:A))*(R^j*L^j)=R^(j+1)*L^(j+1) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [sub_mul,← mul_assoc, mul_assoc R L, ladder L R h j,
        mul_add,← mul_assoc R (R^(j+1)), ← pow_succ' R,add_mul,
        mul_assoc (R^(j+1+1)) L, ← pow_succ' L]
    rw [Nat.cast_succ]
    have e : R*((j:A)+1)=((j:A)+1)*R := by
      rw [mul_add,add_mul,mul_one,one_mul,(Nat.cast_commute j R).eq]
    rw [show R*(((j:A)+1)*2*R^j)=((j:A)+1)*2*R^(j+1) by
          rw [← mul_assoc,← mul_assoc,e,pow_succ' R]; noncomm_ring]
    noncomm_ring

end Algebra

noncomputable section
def coeff (q : ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j=0 then 1 else 0
  | _+1, 0 => 1
  | n+1,j+1 => (1-2*(j+1:ℝ)/q)*coeff q n (j+1)-coeff q n j

theorem coeffBound (q : ℝ) (hq : 0 < q) (n : ℕ) (hn : (n:ℝ) ≤ q) :
    ∀ j, |coeff q n j| ≤ (n.choose j : ℝ) := by
  induction n with
  | zero =>
    intro j
    cases j <;> simp [coeff]
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    specialize ih (by linarith)
    intro j
    cases j with
    | zero => simp [coeff]
    | succ j =>
      rw [coeff,Nat.choose_succ_succ,Nat.cast_add,add_comm (n.choose j:ℝ)]
      apply (abs_sub _ _).trans
      apply add_le_add _ (ih j)
      rw [abs_mul]
      by_cases h : j+1 ≤ n
      · have h1 : (j:ℝ)+1 ≤ n := by exact_mod_cast h
        have h2 : |1-2*(j+1:ℝ)/q| ≤ 1 := by
          apply abs_le.mpr
          have p : 0 ≤ 2*(j+1:ℝ)/q := div_nonneg (by positivity) hq.le
          have r : 2*(j+1:ℝ)/q ≤ 2 := (div_le_iff₀ hq).mpr (by linarith)
          constructor <;> linarith
        exact (mul_le_of_le_one_left (abs_nonneg _) h2).trans (ih _)
      · have v := ih (j+1)
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h),Nat.cast_zero] at v ⊢
        rw [le_antisymm v (abs_nonneg _),mul_zero]

def moment (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-s)*moment s n + 1

theorem residual (s : ℝ) (n : ℕ) :
    1-s*moment s n=(1-s)^n := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    rw [moment,pow_succ,← ih]
    ring

theorem spectralTransfer {I : Type} [Fintype I] [DecidableEq I] (z : I)
    (w f g v b : I → ℝ) (m d : ℝ)
    (hp : ∀ i, 0 ≤ w i) (hm : m ≤ w z)
    (hd : ∀ i, f i ≤ g i)
    (hv : ∀ i, 0 ≤ v i) (hb : ∀ i, 0 ≤ b i)
    (h0 : m*d ≤ v z) (hft : ∑ i,w i*f i = ∑ i,v i*b i) :
    m*(g z-f z+d*b z) ≤ ∑ i, w i*g i := by
  have v1 : m*(g z-f z) ≤ ∑ i,w i*(g i-f i) := by
    apply (mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr (hd z))).trans
    apply Finset.single_le_sum _ (Finset.mem_univ z)
    intro i _
    exact mul_nonneg (hp i) (sub_nonneg.mpr (hd i))
  have v2 : m*d*b z ≤ ∑ i,v i*b i := by
    apply (mul_le_mul_of_nonneg_right h0 (hb z)).trans
    apply Finset.single_le_sum _ (Finset.mem_univ z)
    intro i _
    exact mul_nonneg (hv i) (hb i)
  simp_rw [mul_sub,Finset.sum_sub_distrib] at v1
  linarith

theorem rankTwo (m e v : ℝ)
    (hm : 1-e/2 ≤ m)
    (h1 : (8477675581441:ℝ)/2000000000000000*m^2 ≤ v)
    (h2 : v ≤ 9*e/2) : (47:ℝ)/50000 < e := by
  by_contra! h
  have h3 : (99953:ℝ)/100000 ≤ m := by linarith
  have h4 : ((99953:ℝ)/100000)^2 ≤ m^2 := by nlinarith
  linarith

theorem rankTwoGradient (m e v : ℝ)
    (hm : 1-e/2 ≤ m)
    (h1 : (125898142350693:ℝ)/2000000000000000*m^2 ≤ v)
    (h2 : v ≤ (103004649:ℝ)/4000000*e) : (243:ℝ)/100000 < e := by
  by_contra! h
  have h3 : (199757:ℝ)/200000 ≤ m := by linarith
  have h4 : ((199757:ℝ)/200000)^2 ≤ m^2 := by nlinarith
  linarith

theorem scaledPacking (s t k m v : ℝ)
    (ht : 0<t) (hk : 0<k)
    (hf : m^2*((2*(s*k+1))*t/(2*k)-s*t) ≤ v) :
    m^2*t ≤ k*v := by
  have h : (2*(s*k+1))*t/(2*k)-s*t=t/k := by
    field_simp
    ring
  rw [h,← mul_div_assoc] at hf
  simpa [mul_comm] using (div_le_iff₀ hk).mp hf

theorem reciprocalTerms (z : ℝ) :
    (1+2*z+8*z^2+48*z^3)*(1-2*z-4*z^2-24*z^3) =
        1-176*z^4-384*z^5-1152*z^6 := by ring

end
end LandauRank

#print axioms LandauRank.ladder
#print axioms LandauRank.ordered
#print axioms LandauRank.coeffBound
#print axioms LandauRank.residual
#print axioms LandauRank.spectralTransfer
#print axioms LandauRank.rankTwo
#print axioms LandauRank.rankTwoGradient
#print axioms LandauRank.scaledPacking
#print axioms LandauRank.reciprocalTerms
