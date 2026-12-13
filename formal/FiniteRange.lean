import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Operator and finite-sum identities for the finite-range comparison. These
declarations are independent of the probability estimates on Wilson fields.
-/

open Finset Real
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace FiniteRange

variable {A : Type} [Ring A]

theorem homotopy {ι : Type} [Fintype ι] (g a R : ι → A) (p : A)
    (h : ∑ i,R i*g i = 1-p) (i : ι) (hc : ∀ j,g i*R j=R j*g i) :
    p*a i + g i*(∑ j,R j*a j) + ∑ j,R j*(g j*a i-g i*a j) = a i := by
  have q (j : ι) : R j*(g j*a i-g i*a j)=R j*g j*a i-g i*(R j*a j) := by
    rw [mul_sub,← mul_assoc,← mul_assoc,← hc,mul_assoc (g i)]
  simp_rw [q]
  rw [sum_sub_distrib,← sum_mul,← mul_sum,h]
  noncomm_ring

theorem coexact (C H g : A) (h : C*g=0) :
    C*(g*H)=0 := by rw [← mul_assoc,h,zero_mul]

theorem localInverse (C H q Q P : A) (hh : C*H=C*q)
    (h : q*Q=1-P*P) (hs : H*Q=Q*H) :
    C*Q*H+C*P*P=C := by
  rw [mul_assoc C Q H,← hs,← mul_assoc,hh,mul_assoc C q Q,h]
  noncomm_ring

theorem visit (U V x : A) :
    (1-U)*x+U*(1-V)*x=(1-U*V)*x := by noncomm_ring

theorem joinTerms (U V W : A) :
    U*V*W-1=(U-1)+(V-1)+(W-1)+(U-1)*(V-1)+(U*V-1)*(W-1) := by
  noncomm_ring

theorem geometric (p : ℝ) (n : ℕ) :
    (1-p)*(∑ j ∈ range n,p^j)=1-p^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem splitFilter (x s u : ℝ)
    (h : x^2+(1-s^2)*u^2=1) :
    1-x^32 = (1-s)*(1+s)*u^2*(∑ j ∈ range 16,(x^2)^j) := by
  have e : (1-s)*(1+s)*u^2=1-x^2 := by linarith
  rw [e,geometric,← pow_mul]

theorem doubleAngle (z : ℝ) (n : ℕ) :
    sin ((2*(n:ℝ))*z)=2*(sin (n*z)*cos (n*z)) := by
  rw [mul_assoc,sin_two_mul]
  ring

theorem increment (a b x : ℝ) (h : b=a*x) :
    (1-b^32)-(1-a^32)=a^32*(1-x^32) := by
  rw [h,mul_pow]
  ring

theorem incrementSum (a : ℕ → ℝ) (h : a 0=1) (n : ℕ) :
    (∑ k ∈ range n,(a k-a (k+1)))=1-a n := by
  induction n with
  | zero => simp [h]
  | succ k ih =>
    rw [sum_range_succ,ih]
    ring

theorem absorbed (C B x e : ℝ) (hb : 0≤B) (h : e≤1/2) (u : x≤C+e*B) :
    x≤C+B/2 := by
  linarith [mul_le_mul_of_nonneg_right h hb]

theorem layers (C : ℝ) (x : ℕ → ℝ) (n : ℕ)
    (h : ∀ j<n,x j≤C+x (j+1)/2) :
    x 0 ≤ 2*C*(1-(1/2)^n)+(1/2)^n*x n := by
  induction n with
  | zero => simp
  | succ k ih =>
    specialize ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have u := mul_le_mul_of_nonneg_left (h k (Nat.lt_succ_self k))
      (show 0≤((1/2:ℝ)^k) by positivity)
    rw [pow_succ]
    linarith

theorem colorTrace {ι : Type} [Fintype ι] (T : ι → ι → ℝ)
    (h : ∀ i j,T i j= -T j i) (x : ℝ) :
    ∑ i,x*T i i=0 := by
  exact sum_eq_zero fun i _ => by rw [show T i i=0 by linarith [h i i],mul_zero]

theorem kernelSum {ι : Type} [Fintype ι] (u v : ι → ℝ) :
    (∑ i,u i*v i)^2 ≤ (∑ i,u i^2)*(∑ i,v i^2) :=
  sum_mul_sq_le_sq_mul_sq univ u v

theorem blockSum (y : ℕ → ℝ) (n : ℕ) (k : ℕ → ℝ) :
    (∑ i ∈ range n,k i*(y (i+1)-y i)) =
     k n*y n-k 0*y 0-(∑ i ∈ range n,(k (i+1)-k i)*y (i+1)) := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,sum_range_succ,ih]
    ring

theorem variance (v x d : ℝ) (h : 0≤v)
    (a : |x^2-v|≤d*x) (hd : 0≤d) :
    x≤Real.sqrt v + d := by
  by_contra! h'
  have b := (abs_le.mp a).2
  nlinarith [Real.sq_sqrt h,Real.sqrt_nonneg v,
    mul_pos (show 0<x by linarith [Real.sqrt_nonneg v]) (sub_pos.mpr h')]

theorem pairAngles (p q : ℝ) :
    sin p * sin q + cos p * cos q = cos (p-q) := by rw [cos_sub,add_comm]

end FiniteRange

#print axioms FiniteRange.homotopy
#print axioms FiniteRange.coexact
#print axioms FiniteRange.localInverse
#print axioms FiniteRange.visit
#print axioms FiniteRange.joinTerms
#print axioms FiniteRange.geometric
#print axioms FiniteRange.splitFilter
#print axioms FiniteRange.doubleAngle
#print axioms FiniteRange.increment
#print axioms FiniteRange.incrementSum
#print axioms FiniteRange.absorbed
#print axioms FiniteRange.layers
#print axioms FiniteRange.colorTrace
#print axioms FiniteRange.kernelSum
#print axioms FiniteRange.blockSum
#print axioms FiniteRange.variance
#print axioms FiniteRange.pairAngles
