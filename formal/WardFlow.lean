import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Identities for a field-dependent variation of Wilson links.
The dagger in the operator applications is represented by a separate
variable. The longitudinal calculation needs no star assumptions.
-/
set_option autoImplicit false
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace WardFlow

section Algebra
variable {A : Type} [Ring A]

def bracket (X Y : A) := X*Y-Y*X

theorem face (X a b d : A) :
    bracket X b + bracket X (a-X) + bracket X (-d) +
    bracket b (a-X) + bracket b (-d) + bracket (a-X) (-d)
      = bracket X (a+b+b) + bracket b a - bracket b d - bracket a d := by
  unfold bracket
  noncomm_ring

theorem ward (H H1 H2 D E B g g1 R : A)
    (h0 : H*g=0)
    (h1 : H1*g=-(H*g1))
    (h2 : H2*g= -(2*(H1*g1)) + H*(B*g1))
    (hg : D*g=g1-R) :
    H2*g + 2*(H1*(D*g)) + 2*(E*(H1*g)) + 2*(E*(H*(D*g))) -
        H*(B*(D*g)) + E*(B*(H*g)) =
      -(2*(H1*R)) - 2*(E*(H*R)) + H*(B*R) := by
  rw [h0,h1,h2,hg]
  noncomm_ring

theorem gaugeMode (D B F g R h : A) (cut : D*g=F*B-B) :
    D*h*(1-g*R)-B*h*R = D*h-F*B*h*R-D*bracket h g*R := by
  unfold bracket
  have e : D*g*h*R = (F*B-B)*h*R := by rw [cut]
  calc
    _ = D*h-D*h*g*R-B*h*R+D*g*h*R-D*g*h*R := by noncomm_ring
    _ = _ := by
      conv_lhs => arg 2; rw [e]
      noncomm_ring

theorem transverse (H g T L : A) (kill : H*g=0) :
    (L*T*H)*g=0 := by rw [mul_assoc,kill,mul_zero]

theorem filterCommutator (S g h V : A) (kill : S*g=0) :
    S*(h*(1-g*V)) = S*h-S*bracket h g*V := by
  unfold bracket
  calc
    _ = S*h-S*(h*g)*V := by noncomm_ring
    _ = S*h-S*(h*g)*V+S*g*h*V := by rw [kill,zero_mul,zero_mul,add_zero]
    _ = _ := by noncomm_ring

theorem leibniz (X Y h : A) :
    bracket (X*Y) h = X*bracket Y h + bracket X h*Y := by
  unfold bracket
  noncomm_ring

end Algebra

theorem cancellation (dim t lam u x y m m2 z : ℝ)
    (h : t=u+x^2+y^2+z) (hlam : lam=2*x) :
    (dim-1)*t+2*lam*m-2*u+u+(x^2-y^2)-z+2*m2 =
        (dim-2)*(t-lam^2/2)+2*(m2+lam*m+(dim-1)*lam^2/4) := by
  rw [h,hlam]
  ring

theorem regulated (t α l u x y z : ℝ)
    (h : t=u+x^2+y^2+z) (hl : l=2*x) :
    3*t-3*α^2*l^2 + 3*α^4*l^2/2 + (α^2-2*α)*u +
        α^2*(x^2-y^2) - α*z =
      (3-α)*t+(-5*α^2/2+3*α^4/2)*l^2 +
        α*(1-α)*(x^2+y^2-u) := by
  rw [h,hl]
  ring

theorem sphere (F : ℝ) :
    F*(1-(1-F)/2) + (3*(1-(1-F)^2)^2-(1-(1-F)^2))/2 =
        -F/2+7*F^2-6*F^3+3*F^4/2 := by ring

theorem integral : -(1:ℝ)/2+7/2-6/3+(3/2)/4=11/8 := by norm_num

theorem heat (t : ℝ) (m : ℕ) :
    (1-t) * ∑ i ∈ range m,t^i = 1-t^m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ]
    ring

theorem filter (q x : ℝ) (m : ℕ) (h : q=16*(1-x)) :
    q*((∑ j ∈ range m,x^j)/16)=1-x^m := by
  rw [h,← heat x m]
  ring

def improve (p : ℝ) := min 1 (1/2+3*p/4)

theorem threePass : improve (improve (improve 0))=1 := by
  norm_num [improve,min_def]

theorem track (s : ℝ) (h : 0<s) :
    (s^2)^4/(s*(s^2)^2*s^3)=1 := by
  field_simp

theorem stable (x y v : ℝ) (hx : 0≤x) (h : 0 ≤ y) (hv : v^2≤x*y) :
    2*|v|≤x+y := by
  nlinarith [sq_nonneg (x-y),sq_abs v,abs_nonneg v]

theorem traceCross {ι : Type} [Fintype ι] (A B : ι → ι → ℝ) :
    2*|∑ i,∑ j,A i j*B j i| ≤ (∑ i,∑ j,A i j^2)+(∑ i,∑ j,B i j^2) := by
  have ref : (∑ i,∑ j,B i j^2) = ∑ i,∑ j,B j i^2 := by rw [sum_comm]
  rw [ref,← sum_add_distrib,le_div_iff₀' (by norm_num : (0:ℝ)<2) |>.symm]
  rw [abs_le]
  constructor
  · rw [← neg_div]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    simp_rw [sum_mul,← sum_add_distrib,← sum_neg_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (A i j+B j i)]
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    simp_rw [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith [sq_nonneg (A i j-B j i)]

theorem transferTail {ι : Type} [Fintype ι] (mass loss : ι → ℝ)
    (h : ∀ i,0≤mass i) (hl : ∀ i,0≤loss i)
    (R : ℝ) (b : Finset ι) (l : ∀ i ∈ b,R≤loss i) :
    R*(∑ i ∈ b,mass i) ≤ ∑ i,loss i*mass i := by
  rw [mul_sum]
  exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (l i hi) (h i))).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ b) (fun i _ _ => mul_nonneg (hl i) (h i)))


theorem frameColumn {ι : Type} [Fintype ι] (p a : ι → ℝ)
    (hp : ∀ i,0≤p i) (B : ℝ) (h : ∀ i,a i≤B) :
    (∑ i,p i*a i) ≤ B*(∑ i,p i) := by
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (h i) (hp i)

theorem weightedTrace {ι : Type} [Fintype ι]
    (a b h : ι → ℝ) (s : ι → ℝ) (m : ℝ)
    (he : ∀ i,(a i-h i*s i)^2≤m^2) :
    (∑ i,(a i-h i*s i)*b i)^2 ≤
      (Fintype.card ι:ℝ)*m^2*∑ i,b i^2 := by
  have g := sum_mul_sq_le_sq_mul_sq univ (fun i => a i-h i*s i) b
  refine g.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun i _ => sq_nonneg _))
  calc
    _ ≤ ∑ _i : ι,m^2 := sum_le_sum fun i _ => he i
    _ = _ := by simp

theorem axisSkew {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) (h : ⟪x,y⟫=0) :
    ‖x+y‖^2=‖x‖^2+‖y‖^2 := by
  rw [norm_add_sq_real,h]
  ring

end WardFlow

#print axioms WardFlow.face
#print axioms WardFlow.ward
#print axioms WardFlow.gaugeMode
#print axioms WardFlow.transverse
#print axioms WardFlow.filterCommutator
#print axioms WardFlow.leibniz
#print axioms WardFlow.cancellation
#print axioms WardFlow.regulated
#print axioms WardFlow.sphere
#print axioms WardFlow.integral
#print axioms WardFlow.heat
#print axioms WardFlow.filter
#print axioms WardFlow.threePass
#print axioms WardFlow.track
#print axioms WardFlow.stable
#print axioms WardFlow.traceCross
#print axioms WardFlow.transferTail
#print axioms WardFlow.frameColumn
#print axioms WardFlow.weightedTrace
#print axioms WardFlow.axisSkew
