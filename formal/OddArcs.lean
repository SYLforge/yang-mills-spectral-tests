import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Finite-dimensional parts of the time-reversal argument. The operator
domains, path integrals and asymptotic estimates are separate obligations.
-/

open Finset Matrix
open scoped RealInnerProductSpace
set_option autoImplicit false
noncomputable section
namespace OddArcs

section Signs
variable {ι : Type} [Fintype ι]

theorem traceSquares (A : Matrix ι ι ℝ) :
    0 ≤ (Aᵀ*A).trace := by
  unfold Matrix.trace
  apply sum_nonneg
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  exact sum_nonneg fun j _ => by rw [Matrix.transpose_apply]; exact mul_self_nonneg _

theorem oddFactorization (J B C : Matrix ι ι ℝ) (h : Jᵀ = -J) :
    (J*(B*Bᵀ)*J*(C*Cᵀ)).trace = -((Bᵀ*J*C)ᵀ*(Bᵀ*J*C)).trace := by
  rw [← Matrix.mul_assoc (J*(B*Bᵀ)*J) C Cᵀ,Matrix.trace_mul_comm]
  simp only [Matrix.transpose_mul,transpose_transpose,h,neg_mul,mul_neg,
    Matrix.trace_neg,neg_neg,Matrix.mul_assoc]

theorem negativeCross (J B C : Matrix ι ι ℝ) (h : Jᵀ = -J) :
    (J*(B*Bᵀ)*J*(C*Cᵀ)).trace ≤ 0 := by
  rw [oddFactorization J B C h]
  exact neg_nonpos.mpr (traceSquares _)

theorem evenFactorization (J B C : Matrix ι ι ℝ) (h : Jᵀ = J) :
    (J*(B*Bᵀ)*J*(C*Cᵀ)).trace = ((Bᵀ*J*C)ᵀ*(Bᵀ*J*C)).trace := by
  rw [← Matrix.mul_assoc (J*(B*Bᵀ)*J) C Cᵀ,Matrix.trace_mul_comm]
  simp only [Matrix.transpose_mul,transpose_transpose,h,Matrix.mul_assoc]

theorem positiveCross (J B C : Matrix ι ι ℝ) (h : Jᵀ = J) :
    0 ≤ (J*(B*Bᵀ)*J*(C*Cᵀ)).trace := by
  rw [evenFactorization J B C h]
  exact traceSquares _

omit [Fintype ι] in
theorem skewKernel (A : ι → ι → ℝ) (h : ∀ i j, A i j = -A j i) :
    (Matrix.of A)ᵀ = -Matrix.of A := by
  ext i j
  exact h j i

end Signs

section Norm
variable {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem diagonalEstimate (s : Finset ι) (a : ι → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪a i,a j⟫ ≤ 0) :
    ‖∑ i ∈ s,a i‖^2 ≤ ∑ i ∈ s, ‖a i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_le_sum
  intro i hi
  rw [inner_sum,← real_inner_self_eq_norm_sq,
    ← add_sum_erase s (fun j => ⟪a i,a j⟫) hi]
  apply add_le_of_nonpos_right
  exact sum_nonpos fun j hj =>
    h i hi j (mem_erase.mp hj).2 (Ne.symm (mem_erase.mp hj).1)

theorem rootCount (s : Finset ι) (a : ι → E) (M : ℝ) (hm : 0≤M)
    (u : ∀ i ∈ s, ‖a i‖≤M)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪a i,a j⟫ ≤ 0) :
    ‖∑ i ∈ s,a i‖ ≤ Real.sqrt s.card*M := by
  have t := diagonalEstimate s a h
  have z : (∑ i ∈ s, ‖a i‖^2) ≤ ∑ _i ∈ s, M^2 :=
    sum_le_sum (fun i hi => pow_le_pow_left₀ (norm_nonneg _) (u i hi) 2)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  simpa [nsmul_eq_mul] using t.trans z

theorem mixedSquare (x y : E) :
    ‖x‖^2-‖x-y‖^2 = 2*⟪x,y⟫-‖y‖^2 := by
  rw [norm_sub_sq_real]
  ring

end Norm

theorem crossedOrder {A : Type} [Ring A] (b c bd cd : A) :
    b*c+bd*cd-bd*c-cd*b = -(bd-b)*(c-cd)+(b*cd-cd*b) := by
  noncomm_ring

theorem symSquare (a b : ℝ) :
    ((a+b)/2)^2=a*b+(a-b)^2/4 := by ring

theorem symCurrent (a b v w : ℝ) :
    (a+b)/2*(v-w) = -(b+a)/2*(w-v) := by ring

def flux (a b u v : ℝ) := (a+b)/2*(u-v)

def defect (a b c u v w : ℝ) :=
  flux a c u w-flux a b u v-flux b c v w

theorem crossDefect (a b c u v w : ℝ) :
    2*defect a b c u v w = (c-b)*(u-v)+(a-b)*(v-w) := by
  unfold defect flux
  ring

theorem oddDefect (a b c u v w : ℝ) :
    defect c b a w v u = -defect a b c u v w := by
  unfold defect flux
  ring

theorem dyadicTelescope (x : ℕ → ℝ) (n : ℕ) :
    x n = x 0 + ∑ k ∈ range n,(x (k+1)-x k) := by
  induction n with
  | zero => simp
  | succ m ih => rw [sum_range_succ,← add_assoc,← ih]; ring

theorem sameScale (t k e : ℝ) (ht : 0≤t) (hk : 0<k) :
    Real.sqrt (t/k)*(e*Real.sqrt (k*t))=e*t := by
  rw [← mul_assoc,mul_comm (Real.sqrt _),mul_assoc,
      ← Real.sqrt_mul (div_nonneg ht hk.le)]
  have h : t/k*(k*t)=t^2 := by field_simp
  rw [h,Real.sqrt_sq ht]

theorem entryIdentity (a b c d : ℝ) :
    a-b-c+d=(a-c)-(b-d) := by ring

theorem rectanglePrefix (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (f i - f (i+1))) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; ring

theorem telescopeFrame {A : Type} [Ring A] (f g y z : A) :
    f*y-g*z = f*(y-z)+(f-g)*z := by noncomm_ring

theorem freeze {A : Type} [Ring A] (a b L M : A) :
    L*a-M*b = L*(a-b)+(L-M)*b := by noncomm_ring

theorem trilinearTrace (a x da dx : ℝ) :
    (a+da)*(x+dx)-a*x=da*x+a*dx+da*dx := by ring

theorem smallLarge (s t : ℝ) (hs : 0<s) (ht : 0<t) (h : s^2 ≤ t) :
    s/t ≤ 1/s := by
  rw [div_le_div_iff₀ ht hs,one_mul,← pow_two]
  exact h

end OddArcs

#print axioms OddArcs.traceSquares
#print axioms OddArcs.oddFactorization
#print axioms OddArcs.negativeCross
#print axioms OddArcs.evenFactorization
#print axioms OddArcs.positiveCross
#print axioms OddArcs.skewKernel
#print axioms OddArcs.diagonalEstimate
#print axioms OddArcs.rootCount
#print axioms OddArcs.mixedSquare
#print axioms OddArcs.crossedOrder
#print axioms OddArcs.symSquare
#print axioms OddArcs.symCurrent
#print axioms OddArcs.crossDefect
#print axioms OddArcs.oddDefect
#print axioms OddArcs.dyadicTelescope
#print axioms OddArcs.sameScale
#print axioms OddArcs.entryIdentity
#print axioms OddArcs.rectanglePrefix
#print axioms OddArcs.telescopeFrame
#print axioms OddArcs.freeze
#print axioms OddArcs.trilinearTrace
#print axioms OddArcs.smallLarge
