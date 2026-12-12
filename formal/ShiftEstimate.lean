import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A finite weighted-kernel version of the shifted partition-function estimate.
A is the squared modulus of the normalized insertion matrix. p is the square
root of the thermal distribution. v i = |u_i - 1|² / 4 and L i j = |u_i - u_j|².
The row and column inputs follow from the four-word trace estimate in the paper.
The proof allows sub-probability mass, for finite sections of an infinite matrix.
-/

open Finset

namespace WilsonShift

variable {ι : Type*}

theorem weightedHolder (s : Finset ι) (f g : ι → ℝ) (a : ℝ)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (ha : 0 < a) (hb : a < 1) :
    ∑ i ∈ s, (f i)^a * (g i)^(1-a) ≤
      (∑ i ∈ s, f i)^a * (∑ i ∈ s, g i)^(1-a) := by
  have hba : 0 < 1-a := by linarith
  have aux := Real.inner_le_Lp_mul_Lq_of_nonneg s
    (f := fun i => (f i)^a) (g := fun i => (g i)^(1-a))
    (Real.HolderConjugate.inv_one_sub_inv ha hb)
    (fun i _ => Real.rpow_nonneg (hf i) _) (fun i _ => Real.rpow_nonneg (hg i) _)
  simpa only [one_div, inv_inv, Real.rpow_rpow_inv (hf _) ha.ne',
    Real.rpow_rpow_inv (hg _) hba.ne'] using aux

theorem rowEndpoint (s : Finset ι) (A : ι → ι → ℝ) (p v : ι → ℝ)
    (G d : ℝ)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hA : ∑ i ∈ s, (∑ j ∈ s, A i j)^2 ≤ G)
    (hp : ∑ i ∈ s, p i ^ 2 * v i ≤ d) :
    (∑ z ∈ s ×ˢ s, A z.1 z.2 * v z.1 * p z.1)^2 ≤ G*d := by
  have hsq : ∑ i ∈ s, (v i*p i)^2 ≤ d := by
    refine le_trans (sum_le_sum fun i _ => ?_) hp
    rw [mul_pow, mul_comm]
    rw [pow_two (v i)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hv i).1 (hv i).2) (sq_nonneg _)
  have cs := sum_mul_sq_le_sq_mul_sq s (fun i => ∑ j ∈ s, A i j) (fun i => v i*p i)
  rw [sum_product]
  simp only [← sum_mul, mul_assoc]
  exact cs.trans (mul_le_mul hA hsq (sum_nonneg fun i _ => sq_nonneg _)
    ((sum_nonneg fun i _ => sq_nonneg _).trans hA))

theorem colEndpoint (s : Finset ι) (A : ι → ι → ℝ) (p v : ι → ℝ)
    (G : ℝ) (hA0 : ∀ i j, 0 ≤ A i j)
    (hp0 : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hA : ∑ j ∈ s, (∑ i ∈ s, A i j)^2 ≤ G)
    (hp : ∑ j ∈ s, p j ^ 2 ≤ 1) :
    (∑ z ∈ s ×ˢ s, A z.1 z.2 * v z.1 * p z.2)^2 ≤ G := by
  have hcmp : ∀ i j, A i j*v i*p j ≤ A i j*p j :=
    fun i j => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (hA0 i j) (hv i).2) (hp0 j)
  have hnon : 0 ≤ ∑ z ∈ s ×ˢ s, A z.1 z.2 * v z.1 * p z.2 :=
    sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hA0 _ _) (hv _).1) (hp0 _)
  have cs := sum_mul_sq_le_sq_mul_sq s (fun j => ∑ i ∈ s, A i j) p
  refine le_trans (pow_le_pow_left₀ hnon (sum_le_sum (fun z _ => hcmp z.1 z.2)) 2) ?_
  rw [sum_product, sum_comm]
  simp only [← sum_mul]
  refine cs.trans ?_
  apply le_trans _ hA
  exact mul_le_of_le_one_right (sum_nonneg fun i _ => sq_nonneg _) hp

theorem oneSide (s : Finset ι) (A : ι → ι → ℝ) (p v : ι → ℝ)
    (G d a : ℝ) (hG : 0 ≤ G) (hd : 0 ≤ d)
    (ha : 0 < a) (hb : a < 1)
    (hA0 : ∀ i j, 0 ≤ A i j) (hp0 : ∀ i, 0 ≤ p i)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hrow : ∑ i ∈ s, (∑ j ∈ s, A i j)^2 ≤ G)
    (hcol : ∑ j ∈ s, (∑ i ∈ s, A i j)^2 ≤ G)
    (hp : ∑ i ∈ s, p i ^ 2 ≤ 1)
    (hdp : ∑ i ∈ s, p i ^ 2 * v i ≤ d) :
    ∑ z ∈ s ×ˢ s, A z.1 z.2 * (p z.1)^a * (p z.2)^(1-a) * v z.1 ≤
      Real.sqrt G * d^(a/2) := by
  let X := fun z : ι × ι => A z.1 z.2 * v z.1 * p z.1
  let Y := fun z : ι × ι => A z.1 z.2 * v z.1 * p z.2
  have hX : ∀ z, 0 ≤ X z := fun z => mul_nonneg (mul_nonneg (hA0 _ _) (hv _).1) (hp0 _)
  have hY : ∀ z, 0 ≤ Y z := fun z => mul_nonneg (mul_nonneg (hA0 _ _) (hv _).1) (hp0 _)
  have eX : (∑ z ∈ s ×ˢ s, X z) ≤ Real.sqrt (G*d) :=
    Real.le_sqrt_of_sq_le (rowEndpoint s A p v G d hv hrow hdp)
  have eY : (∑ z ∈ s ×ˢ s, Y z) ≤ Real.sqrt G :=
    Real.le_sqrt_of_sq_le (colEndpoint s A p v G hA0 hp0 hv hcol hp)
  have hba : 0 < 1 - a := by linarith
  have hid : ∀ z : ι × ι, A z.1 z.2 * (p z.1)^a * (p z.2)^(1-a) * v z.1 =
          (X z)^a * (Y z)^(1-a) := by
    intro z
    have h := mul_nonneg (hA0 z.1 z.2) (hv z.1).1
    have hadd := Real.rpow_add_of_nonneg h ha.le hba.le
    rw [show a+(1-a)=1 by ring, Real.rpow_one] at hadd
    dsimp [X,Y]
    rw [Real.mul_rpow h (hp0 _), Real.mul_rpow h (hp0 _)]
    calc
      _ = (A z.1 z.2 * v z.1) * ((p z.1)^a * (p z.2)^(1-a)) := by ring
      _ = _ := by rw [congrArg (fun x => x * ((p z.1)^a * (p z.2)^(1-a))) hadd]; ring
  refine le_trans (sum_le_sum fun z _ => (hid z).le) ?_
  refine le_trans (weightedHolder (s ×ˢ s) X Y a hX hY ha hb) ?_
  refine le_trans (mul_le_mul (Real.rpow_le_rpow (sum_nonneg fun z _ => hX z) eX ha.le)
    (Real.rpow_le_rpow (sum_nonneg fun z _ => hY z) eY hba.le)
    (Real.rpow_nonneg (sum_nonneg fun z _ => hY z) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) ?_
  rw [Real.sqrt_mul hG, Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  rw [mul_right_comm, ← Real.rpow_add_of_nonneg (Real.sqrt_nonneg G) ha.le hba.le,
      show a+(1-a)=1 by ring, Real.rpow_one, Real.sqrt_eq_rpow d,
      ← Real.rpow_mul hd, show (1:ℝ)/2*a=a/2 by ring]

theorem shiftEstimate (s : Finset ι) (A L : ι → ι → ℝ) (p v : ι → ℝ)
    (G d a : ℝ) (hG : 0 ≤ G) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (ha : 0 < a) (ha2 : a ≤ 1/2)
    (hA0 : ∀ i j, 0 ≤ A i j) (hp0 : ∀ i, 0 ≤ p i)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1)
    (hL : ∀ i j, L i j ≤ 8 * (v i+v j))
    (hrow : ∑ i ∈ s, (∑ j ∈ s, A i j)^2 ≤ G)
    (hcol : ∑ j ∈ s, (∑ i ∈ s, A i j)^2 ≤ G)
    (hp : ∑ i ∈ s, p i ^ 2 ≤ 1)
    (hdp : ∑ i ∈ s, p i ^ 2 * v i ≤ d) :
    ∑ z ∈ s ×ˢ s, A z.1 z.2 * (p z.1)^a * (p z.2)^(1-a) * L z.1 z.2 ≤
      16 * Real.sqrt G * d^(a/2) := by
  have hb : a < 1 := by linarith
  have left := oneSide s A p v G d a hG hd ha hb hA0 hp0 hv hrow hcol hp hdp
  have right := oneSide s (fun i j => A j i) p v G d (1-a) hG hd (by linarith)
    (by linarith) (fun i j => hA0 j i) hp0 hv hcol hrow hp hdp
  rw [show 1-(1-a)=a by ring, sum_product, sum_comm] at right
  have small := Real.rpow_le_rpow_of_exponent_ge' hd hd1
    (show 0 ≤ a/2 by linarith) (show a/2 ≤ (1-a)/2 by linarith)
  let M := fun i j => A i j * (p i)^a * (p j)^(1-a)
  have hM : ∀ i j, 0 ≤ M i j :=
    fun i j => mul_nonneg (mul_nonneg (hA0 i j) (Real.rpow_nonneg (hp0 i) _))
      (Real.rpow_nonneg (hp0 j) _)
  have r : ∑ z ∈ s ×ˢ s, M z.1 z.2 * v z.2 ≤ Real.sqrt G * d^(a/2) := by
    rw [sum_product]
    refine le_trans (le_of_eq ?_) (right.trans (mul_le_mul_of_nonneg_left small (Real.sqrt_nonneg G)))
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp [M]
    ring
  calc
    _ ≤ ∑ z ∈ s ×ˢ s, 8*(M z.1 z.2 * v z.1 + M z.1 z.2 * v z.2) := by
      apply sum_le_sum
      intro z _
      refine le_trans (mul_le_mul_of_nonneg_left (hL z.1 z.2) (hM z.1 z.2)) ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      change (∑ z ∈ s ×ˢ s, M z.1 z.2 * v z.1) ≤ Real.sqrt G * d^(a/2) at left
      linarith

#print axioms shiftEstimate

open scoped ComplexConjugate
open Complex (normSq)

/-- The Gram matrix of the columns of an insertion. -/
def gram (s : Finset ι) (J : ι → ι → ℂ) (i j : ι) : ℂ :=
  ∑ k ∈ s, conj (J k i) * J k j

def hs4 (s : Finset ι) (J : ι → ι → ℂ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, normSq (gram s J i j)

def trace4 (s : Finset ι) (J : ι → ι → ℂ) (b : ι → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ s, normSq (gram s J i j) * (b j)^4

theorem diagBound (s : Finset ι) (J : ι → ι → ℂ) :
    ∑ i ∈ s, (∑ j ∈ s, normSq (J j i))^2 ≤ hs4 s J := by
  unfold hs4
  apply sum_le_sum
  intro i hi
  have eq : gram s J i i = ((∑ j ∈ s, normSq (J j i) : ℝ) : ℂ) := by
    simp only [gram, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  have hh := single_le_sum (f := fun j => normSq (gram s J i j))
    (fun j _ => Complex.normSq_nonneg _) hi
  rw [eq, Complex.normSq_ofReal, ← pow_two] at hh
  exact hh

theorem swapPairs {α : Type*} [AddCommMonoid α] (s : Finset ι)
    (F : ι → ι → ι → ι → α) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s, F i j k l) =
      ∑ k ∈ s, ∑ l ∈ s, ∑ i ∈ s, ∑ j ∈ s, F i j k l := by
  have h := sum_comm (s := s ×ˢ s) (t := s ×ˢ s)
    (f := fun x y => F x.1 x.2 y.1 y.2)
  simpa only [sum_product] using h

theorem hsFlip (s : Finset ι) (J : ι → ι → ℂ) :
    hs4 s (fun i j => J j i) = hs4 s J := by
  apply Complex.ofReal_injective
  simp only [hs4, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    gram, map_sum, map_mul, starRingEnd_self_apply, sum_mul_sum]
  rw [swapPairs]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

theorem hsBound (s : Finset ι) (J : ι → ι → ℂ) (b : ι → ℝ) :
    hs4 s (fun i j => J i j * (b j : ℂ)) ≤ trace4 s J b := by
  have symm (i j : ι) : normSq (gram s J j i) = normSq (gram s J i j) := by
    have h : gram s J j i = conj (gram s J i j) := by
      simp only [gram, map_sum, map_mul, starRingEnd_self_apply]
      apply sum_congr rfl
      intro k _
      ring
    rw [h, Complex.normSq_conj]
  have scale (i j : ι) :
      gram s (fun k l => J k l * (b l : ℂ)) i j =
      gram s J i j * (b i : ℂ) * (b j : ℂ) := by
    simp only [gram, sum_mul, map_mul, Complex.conj_ofReal]
    apply sum_congr rfl
    intro k _
    ring
  let t := fun i j => normSq (gram s J i j) * b j ^ 4
  have haux : hs4 s (fun i j => J i j * (b j : ℂ)) + hs4 s (fun i j => J i j * (b j : ℂ))
      ≤ (∑ i ∈ s, ∑ j ∈ s, t j i) + ∑ i ∈ s, ∑ j ∈ s, t i j := by
    unfold hs4
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro j _
    dsimp only [t]
    rw [scale, map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, symm i j]
    have hp := mul_nonneg (Complex.normSq_nonneg (gram s J i j))
      (sq_nonneg (b i ^ 2 - b j ^ 2))
    linarith
  rw [sum_comm (s := s) (t := s) (f := fun i j => t j i)] at haux
  change _ ≤ trace4 s J b + trace4 s J b at haux
  linarith

#print axioms hsBound

/-- The estimate for an arbitrary finite complex insertion J. Write
p i = t_i^(P/2)/√Z, b i = t_i^(P/4-m)/Z^(1/4), a = 2n/P.
Then the left side is exactly the finite shifted correlator and trace4 is G. -/
theorem fourWordShift (s : Finset ι) (J : ι → ι → ℂ) (b p : ι → ℝ) (u : ι → ℂ)
    (d a : ℝ) (hd1 : d ≤ 1) (ha : 0 < a) (ha2 : a ≤ 1/2)
    (hp0 : ∀ i, 0 ≤ p i) (hu : ∀ i, normSq (u i) = 1)
    (hp : ∑ i ∈ s, p i ^ 2 ≤ 1)
    (hdp : ∑ i ∈ s, p i ^ 2 * (normSq (u i - 1) / 4) ≤ d) :
    ∑ z ∈ s ×ˢ s, normSq (J z.1 z.2 * (b z.2 : ℂ)) *
      (p z.1)^a * (p z.2)^(1-a) * normSq (u z.1-u z.2) ≤
    16 * Real.sqrt (trace4 s J b) * d^(a/2) := by
  have hd : 0 ≤ d := le_trans
    (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
      (div_nonneg (Complex.normSq_nonneg _) (by norm_num))) hdp
  have hG : 0 ≤ trace4 s J b := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (Complex.normSq_nonneg _) (by positivity)
  have hv : ∀ i, 0 ≤ normSq (u i - 1)/4 ∧ normSq (u i - 1)/4 ≤ 1 := by
    intro i
    constructor
    · exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)
    · have hn := Complex.normSq_nonneg (u i + 1)
      have h := hu i
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at hn h ⊢
      linarith
  have hl : ∀ i j, normSq (u i - u j) ≤
      8*(normSq (u i - 1)/4 + normSq (u j - 1)/4) := by
    intro i j
    have hn := Complex.normSq_nonneg ((u i - 1)+(u j - 1))
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im] at hn ⊢
    linarith
  let W := fun i j => J i j * (b j : ℂ)
  have hrow := (diagBound s (fun i j => W j i)).trans ((hsFlip s W).le.trans (hsBound s J b))
  have hcol := (diagBound s W).trans (hsBound s J b)
  exact shiftEstimate s (fun i j => normSq (W i j)) (fun i j => normSq (u i - u j))
    p (fun i => normSq (u i - 1) / 4) (trace4 s J b) d a hG hd hd1 ha ha2
    (fun _ _ => Complex.normSq_nonneg _) hp0 hv hl hrow hcol hp hdp

#print axioms fourWordShift
end WilsonShift
