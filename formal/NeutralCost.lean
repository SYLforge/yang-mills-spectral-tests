import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped InnerProductSpace

/-! Finite algebra for the local neutral excitation estimate.
The first theorem on normal ordering works in any unital ring, after
rescaling the commutator to one. The Wilson measure is not axiomatized. -/

set_option autoImplicit false
noncomputable section
namespace NeutralCost

section Ordering

variable {R : Type} [Ring R] {X Y : R}

theorem firstPower (h : X*Y = Y*X+1) (n : ℕ) :
    X*Y^n = Y^n*X + n • Y^(n-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : Y*(n • Y^(n-1)) = n • Y^n := by
      cases n with
      | zero => simp
      | succ k => rw [mul_smul_comm,Nat.succ_sub_one,← pow_succ']
    rw [pow_succ' Y n,← mul_assoc,h,add_mul,mul_assoc,ih,mul_add,e,
       one_mul,← mul_assoc,Nat.succ_sub_one,succ_nsmul,add_assoc]

theorem splitRow (m : ℕ) (a : ℕ → R) :
    ∑ i ∈ range (m+2), (m+1).choose i • a i =
      ∑ i ∈ range (m+1), (m.choose i • a i + m.choose i • a (i+1)) := by
  rw [sum_add_distrib]
  have pad : (∑ i ∈ range (m+1), m.choose i • a i) =
          ∑ i ∈ range (m+2), m.choose i • a i := by
    rw [sum_range_succ _ (m+1)]
    simp
  rw [pad,sum_range_succ' _ (m+1),sum_range_succ' (fun i => m.choose i • a i) (m+1)]
  simp only [Nat.choose_succ_succ,add_smul,sum_add_distrib,Nat.choose_zero_right,one_smul]
  ac_rfl

def term (X Y : R) (m n i : ℕ) : R :=
    n.descFactorial i • (Y^(n-i) * X^(m-i))

theorem step (h : X*Y = Y*X+1) (n m i : ℕ) (hi : i ≤ m) :
    X*term X Y m n i = term X Y (m+1) n i + term X Y (m+1) n (i+1) := by
  unfold term
  rw [mul_smul_comm,← mul_assoc,firstPower h,add_mul,mul_assoc,← pow_succ',
      smul_mul_assoc,smul_add,Nat.descFactorial_succ,
      show m+1-i=m-i+1 by omega,show m+1-(i+1)=m-i by omega,
      show n-(i+1)=n-i-1 by omega,
      mul_comm (n-i) (n.descFactorial i),mul_smul]

theorem normal (h : X*Y = Y*X+1) (m n : ℕ) :
    X^m * Y^n = ∑ i ∈ range (m+1), m.choose i • term X Y m n i := by
  induction m with
  | zero => simp [term]
  | succ m ih =>
    rw [pow_succ',mul_assoc,ih,mul_sum,splitRow m (term X Y (m+1) n)]
    apply sum_congr rfl
    intro i hi
    rw [mul_smul_comm,step h n m i (Nat.le_of_lt_succ (mem_range.mp hi)),smul_add]
end Ordering

theorem featureIdentity {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : 2*⟪x,y⟫_ℝ - 2*‖x‖^2 = ‖y‖^2-‖x‖^2-‖x-y‖^2 := by
  rw [norm_sub_sq_real]
  ring

theorem squareRoot (u v a : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) :
    (Real.sqrt (u+a)-Real.sqrt (v+a))^2 ≤ (u-v)^2/(u+v+2*a) := by
  have e := Real.sq_sqrt (show 0 ≤ u+a by linarith)
  have f := Real.sq_sqrt (show 0 ≤ v+a by linarith)
  have s : u+v+2*a ≤ (Real.sqrt (u+a)+Real.sqrt (v+a))^2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg (u+a)) (Real.sqrt_nonneg (v+a))]
  apply (le_div_iff₀ (by linarith : 0 < u+v+2*a)).mpr
  apply (mul_le_mul_of_nonneg_left s (sq_nonneg (Real.sqrt (u+a)-Real.sqrt (v+a)))).trans
  rw [← mul_pow,mul_comm (_-_) (_+_),← sq_sub_sq,e,f,show u+a-(v+a)=u-v by ring]

section Loads

variable {I E : Type}

theorem weighted (s : Finset I) (a p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) :
    (∑ i ∈ s, a i*p i)^2 ≤ (∑ i ∈ s, p i) * ∑ i ∈ s, (a i)^2*p i := by
  have u := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
    (fun i => a i * Real.sqrt (p i))
  have e (i : I) : Real.sqrt (p i) * (a i * Real.sqrt (p i)) = a i*p i := by
    rw [mul_left_comm,← sq,Real.sq_sqrt (hp i)]
  simp only [e,mul_pow,Real.sq_sqrt (hp _)] at u
  exact u

theorem edgeLoad (s : Finset I) (t : Finset E) (a : I → ℝ) (p : I → E → ℝ)
    {B L : ℝ} (hb : 0 ≤ B) (hp : ∀ i e, 0 ≤ p i e)
    (h : ∀ e, ∑ i ∈ s, p i e ≤ B) (hl : ∀ i, ∑ e ∈ t, p i e ≤ L) :
    ∑ e ∈ t, (∑ i ∈ s, a i*p i e)^2 ≤ B * (∑ i ∈ s, (a i)^2)*L := by
  calc
    _ ≤ ∑ e ∈ t, B * ∑ i ∈ s, (a i)^2*p i e := by
      apply sum_le_sum
      intro e _
      apply (weighted s a (fun i => p i e) (fun i => hp i e)).trans
      exact mul_le_mul_of_nonneg_right (h e)
        (sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hp i e)))
    _ = B * ∑ i ∈ s, (a i)^2 * ∑ e ∈ t, p i e := by
      rw [← mul_sum, sum_comm]
      simp only [mul_sum]
    _ ≤ _ := by
      rw [mul_assoc B _ L, sum_mul]
      apply mul_le_mul_of_nonneg_left _ hb
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (sq_nonneg _)

theorem pairBound (s : Finset I) (t : Finset E) (w : I → E → ℝ)
    {D : ℝ} (hn : 0 ≤ D) (h : ∀ i e, 0 ≤ w i e)
    (b : ∀ i, ∑ e ∈ t, (w i e)^2 ≤ D) :
    ∑ e ∈ t, ∑ f ∈ t, (∑ i ∈ s, w i e*w i f)^2 ≤ D*∑ e ∈ t, (∑ i ∈ s, w i e)^2 := by
  have cs (i j : I) : ∑ e ∈ t, w i e*w j e ≤ D := by
    have q := sum_mul_sq_le_sq_mul_sq t (w i) (w j)
    have f := mul_le_mul (b i) (b j)
        (sum_nonneg (fun e _ => sq_nonneg (w j e))) hn
    nlinarith
  have r (i j : I) : (∑ e ∈ t, w i e*w j e)^2 =
      ∑ e ∈ t, ∑ f ∈ t, w i e*w i f*(w j e*w j f) := by
    rw [sq,sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by ring
  have switch (g : E → E → I → I → ℝ) :
      (∑ e ∈ t, ∑ f ∈ t, ∑ i ∈ s, ∑ j ∈ s, g e f i j)
        = ∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ t, ∑ f ∈ t, g e f i j := by
    calc
      _ = ∑ i ∈ s, ∑ e ∈ t, ∑ f ∈ t, ∑ j ∈ s, g e f i j := by
        rw [sum_comm (s:=s) (t:=t)]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        apply sum_congr rfl
        intro i _
        rw [sum_comm (s:=s) (t:=t)]
        exact sum_congr rfl fun _ _ => sum_comm
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (∑ e ∈ t, w i e*w j e)^2 := by
      have z (e f : E) : (∑ i ∈ s, w i e*w i f)^2 =
          ∑ i ∈ s, ∑ j ∈ s, w i e*w i f*(w j e*w j f) := by
        rw [sq,sum_mul]
        simp_rw [mul_sum]
      simp_rw [z]
      rw [switch]
      simp_rw [← r]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, D*(∑ e ∈ t, w i e*w j e) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [sq]
      exact mul_le_mul_of_nonneg_right (cs i j)
        (sum_nonneg fun e _ => mul_nonneg (h i e) (h j e))
    _ = _ := by
      simp only [← mul_sum]
      congr 1
      have y (i : I) : (∑ j ∈ s, ∑ e ∈ t, w i e*w j e) =
          ∑ e ∈ t, ∑ j ∈ s, w i e*w j e := sum_comm
      simp_rw [y]
      rw [sum_comm (s:=s) (t:=t)]
      apply sum_congr rfl
      intro e _
      rw [sq,sum_mul]
      simp_rw [mul_sum]
end Loads

theorem shiftAction (u v n : ℝ) (hn : 0 ≤ n) :
    u^2+2*n*u*v ≤ (1+n)*u^2+n*v^2 := by
  nlinarith [mul_nonneg hn (sq_nonneg (u-v))]

theorem probabilityLower {p eps g d : ℝ}
    (hd : 0 ≤ d) (hp : g ≤ (1+2*d)*p+2*d*eps) (he : 2*d*eps ≤ g/2) :
    g/(2*(1+2*d)) ≤ p := by
  rw [div_le_iff₀ (by linarith : 0 < 2*(1+2*d))]
  linarith

theorem overlap {x y c k M d : ℝ}
    (hl : c*k ≤ x)
    (hu : x ≤ y*M+d) (hd : d ≤ c*k/2) (hy : 0 < y) :
    c*k/(2*y) ≤ M := by
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem massAway {x y c r a : ℝ} (hp : 0 < a)
    (h : c ≤ x+y) (h1 : a*y ≤ r) (ha : r*2 ≤ a*c) :
    c/2 ≤ x := by
  have f := (mul_le_mul_iff_right₀ hp).mp (show a*y ≤ a*(c/2) by linarith)
  linarith

theorem sparseWeight {p r : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (hr : 0 ≤ r) (hl : r ≤ 1) :
    (1-p+p*r)^2 ≤ 1-p*(1-r) := by
  have u : 0 ≤ 1-p+p*r := by nlinarith
  have v : 1-p+p*r ≤ 1 := by nlinarith
  nlinarith

theorem missingMass {p h l : ℝ} (bound : l^2 ≤ 1-p*h) :
    p*h/2 ≤ 1-l := by
  nlinarith [sq_nonneg (l-1)]

theorem sparseProduct {I : Type} (s : Finset I) (p : I → ℝ)
    (hn : ∀ i, 0 ≤ p i) (hu : ∀ i, p i ≤ 1) :
    ∏ i ∈ s, (1-p i+p i*Real.exp (-1)) ≤
         Real.exp (-((1-Real.exp (-1))*∑ i ∈ s, p i)) := by
  have base (i : I) : 0 ≤ 1-p i+p i*Real.exp (-1) :=
    add_nonneg (sub_nonneg.mpr (hu i)) (mul_nonneg (hn i) (Real.exp_pos _).le)
  calc
    _ ≤ ∏ i ∈ s, Real.exp (-((1-Real.exp (-1))*p i)) := by
      apply prod_le_prod (fun i _ => base i)
      intro i _
      linarith [Real.add_one_le_exp (-((1-Real.exp (-1))*p i))]
    _ = _ := by rw [← Real.exp_sum, mul_sum, sum_neg_distrib]

theorem scarcity {D : ℝ} (h : 0 ≤ D) (he : Real.exp (-1) ≤ 3/8) :
    Real.exp (D/2) * Real.exp (-((1-Real.exp (-1))*D)) ≤ Real.exp (-D/8) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

theorem finiteTimePair {x : ℝ} (s m : ℕ) (hs : s ≤ m) :
    x^s+x^(m-s)-(1+x^m)*x^s = x^(m-s)*(1-x^(2*s)) := by
  have t : x^(m-s)*x^s = x^m := by rw [← pow_add,Nat.sub_add_cancel hs]
  rw [two_mul,pow_add]
  linarith [congrArg (fun z => z*x^s) t]

#print axioms sparseWeight
#print axioms missingMass
#print axioms sparseProduct
#print axioms scarcity
#print axioms finiteTimePair
#print axioms shiftAction
#print axioms probabilityLower
#print axioms overlap
#print axioms massAway
#print axioms weighted
#print axioms edgeLoad
#print axioms pairBound

#print axioms firstPower
#print axioms splitRow
#print axioms step
#print axioms normal
#print axioms featureIdentity
#print axioms squareRoot
end NeutralCost
end
