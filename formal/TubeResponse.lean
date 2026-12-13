import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Finite identities in the SU(2) Dirichlet column calculation.
The score integration and the covariance estimates are analytic inputs.
-/

set_option autoImplicit false
open Matrix
noncomputable section
namespace TubeResponse

variable {I J K : Type} [Fintype I] [Fintype J]

section Inverse
variable [DecidableEq I]

theorem wedgeTrace (P L G : Matrix I I ℝ)
    (hp : Pᵀ = P) (hl : Lᵀ = L) (h : L * G = 1) (k : G * L = 1) :
    trace ((P*L-L*P)ᵀ*G*((P*L-L*P)*G)) =
       2*trace (G*P*L*P)-2*trace (P*P) := by
  have u : L*P*G*(L*P*G) = L*(P*P)*G := by
    calc
      _ = L*P*(G*L)*P*G := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [k,Matrix.mul_one,Matrix.mul_assoc L]
  have a : trace (L*(P*P)*G) = trace (P*P) := by
    rw [trace_mul_cycle,k,Matrix.one_mul]
  have b : trace (L*P*G*P) = trace (G*P*L*P) := by
    rw [Matrix.mul_assoc (L*P), trace_mul_comm (L*P), Matrix.mul_assoc (G*P)]
  have c : trace (P*(L*P*G)) = trace (G*P*L*P) := by
    rw [trace_mul_comm P,b]
  have e : P*L*G = P := by rw [Matrix.mul_assoc,h,Matrix.mul_one]
  rw [transpose_sub,transpose_mul,transpose_mul,hp,hl]
  rw [sub_mul (L*P),sub_mul (P*L),e]
  rw [sub_mul,mul_sub,mul_sub,u,trace_sub,trace_sub,trace_sub,a,b,c]
  ring

theorem eraseGradient (P L G D : Matrix I I ℝ) (M : Matrix I J ℝ)
    (W : Matrix J J ℝ) (inc : Matrix J I ℝ)
    (left : G*L = 1) (eq : M*inc = L*P-D)
    (weight : Mᵀ*P = W*inc) (root : Mᵀ*G*D = 0) :
    (W-Mᵀ*G*M)*inc = 0 := by
  rw [Matrix.sub_mul,Matrix.mul_assoc (Mᵀ*G),eq,Matrix.mul_sub,root,sub_zero]
  rw [← Matrix.mul_assoc (Mᵀ*G), Matrix.mul_assoc Mᵀ G L,left,Matrix.mul_one,weight,sub_self]

end Inverse

theorem eraseFrames (T : Matrix J J ℝ) (inc : Matrix J I ℝ)
    (H : Matrix I K ℝ) (A : Matrix J K ℝ) (hs : Tᵀ = T) (hz : T*inc = 0) :
    (A+inc*H)ᵀ*T*(A+inc*H) = Aᵀ*T*A := by
  have hl : incᵀ*T = 0 := by
    rw [← show (T*inc)ᵀ = incᵀ*T by rw [transpose_mul,hs],hz,transpose_zero]
  rw [transpose_add,transpose_mul,Matrix.add_mul,Matrix.mul_assoc Hᵀ,hl,Matrix.mul_zero,add_zero]
  rw [Matrix.mul_add,← Matrix.mul_assoc (Aᵀ*T),Matrix.mul_assoc Aᵀ T inc,hz,Matrix.mul_zero,Matrix.zero_mul,add_zero]

theorem completedSquare (x y p q : ℝ) :
    (p*x-q*y)^2 = p*q*(x-y)^2+(p-q)*(p*x^2-q*y^2) := by ring

theorem variancePair (a b h e m k : ℝ)
    (ha : 3*e*a = 1-m)
    (hb : b = a-(2*h+3*h^2*e)*m+k) :
    (1+3*h*e)^2*a = b+2*h+3*h^2*e-k := by
  rw [show m = 1-3*e*a by linarith] at hb
  rw [hb]
  ring

theorem varianceFirst (a h e m : ℝ) (ha : 3*e*a = 1-m) :
    (1+3*h*e)*a = h+(a-h*m) := by
  rw [show m = 1-3*e*a by linarith]
  ring

theorem simplifyCorrection (h d w q b t : ℝ)
    (hw : w = 3*d-h/2) (hq : q-b = h^2-d) :
    3*h/4-5*h^2/2+2*q+w-2*b-2*t = h/4-h^2/2+d-2*t := by
  linarith

theorem compactGroup (h d w q b t σ κ : ℝ)
    (hw : w = 3*d-h/2) (hq : q-b = h^2-d) :
    σ*h/4-(σ/2+κ/8)*h^2+κ/4*(q+w/2-b-t) =
      (σ-κ/4)*(h/4-h^2/2)+κ/8*(d-2*t) := by
  rw [hw,show q = h^2-d+b by linarith]
  ring

theorem specialUnitary (n u v : ℝ) :
    (n^2-1-2*n^2/4)*u+2*n^2/8*v = (n^2/4)*(2*u+v)-u := by ring

theorem unitaryFamily (n u v : ℝ) :
    (n^2-2*(n^2-1)/4)*u+2*(n^2-1)/8*v = ((n^2-1)/4)*(2*u+v)+u := by ring

theorem signLimit (z : ℝ) (hz : 1/8 < z) :
    1-4*(2*(z+(z-1/8))) = 2-16*z ∧ 2-16*z < 0 := by
  constructor <;> linarith

theorem oneSite : ((1/6:ℝ)/4-(1/6)^2/2+(1/6)^2) = 1/18 := by norm_num

end TubeResponse

#print axioms TubeResponse.wedgeTrace
#print axioms TubeResponse.eraseGradient
#print axioms TubeResponse.eraseFrames
#print axioms TubeResponse.completedSquare
#print axioms TubeResponse.variancePair
#print axioms TubeResponse.varianceFirst
#print axioms TubeResponse.simplifyCorrection
#print axioms TubeResponse.compactGroup
#print axioms TubeResponse.specialUnitary
#print axioms TubeResponse.unitaryFamily
#print axioms TubeResponse.signLimit
#print axioms TubeResponse.oneSite
