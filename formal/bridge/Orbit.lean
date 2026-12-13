import ThreeTimes
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

open YangMills MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! A Lorentz orbit argument on the energy-momentum measure in the
public Wilson construction. The dual coordinates use the Euclidean pairing.
Two rank-one reflections construct a proper, time-preserving boost. -/
set_option autoImplicit false
noncomputable section
namespace ColdTrace
namespace Orbit

abbrev SpaceMap := Spacetime →L[ℝ] Spacetime

def e : Spacetime := EuclideanSpace.single timeAxis 1

@[simp] theorem time_e : time e = 1 := by simp [time,e]
@[simp] theorem dot_e_left (x : Spacetime) : ⟪e,x⟫_ℝ = time x := by
  simp [time,e,EuclideanSpace.inner_single_left]
@[simp] theorem dot_e_right (x : Spacetime) : ⟪x,e⟫_ℝ = time x := by
  rw [real_inner_comm,dot_e_left]
@[simp] theorem time_add (x y : Spacetime) : time (x+y) = time x + time y := rfl
@[simp] theorem time_smul (b : ℝ) (x : Spacetime) : time (b • x) = b * time x := rfl
@[simp] theorem time_neg (x : Spacetime) : time (-x) = - time x := rfl

theorem split (x y : Spacetime) :
    ⟪x,y⟫_ℝ = ⟪spatial x,spatial y⟫_ℝ + time x*time y := by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc,PiLp.inner_apply]
  simp [spatial,time,timeAxis,mul_comm]

theorem normSplit (x : Spacetime) : ‖x‖^2 = ‖spatial x‖^2 + time x ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq,pow_two] using split x x

theorem square (x : Spacetime) :
    minkowskiSquare x = 2*(time x)^2 - ⟪x,x⟫_ℝ := by
  rw [minkowskiSquare,real_inner_self_eq_norm_sq,normSplit]
  ring

theorem coneIff (x : Spacetime) :
    x ∈ forwardCone ↔ 0 ≤ time x ∧ 0 ≤ minkowskiSquare x := by
  change ‖spatial x‖ ≤ time x ↔ _
  rw [minkowskiSquare]
  have h := norm_nonneg (spatial x)
  constructor
  · intro t
    exact ⟨h.trans t, by nlinarith⟩
  · rintro ⟨a,b⟩
    nlinarith

theorem detUpdate (f : Spacetime →L[ℝ] ℝ) (u : Spacetime) :
    LinearMap.det ((1 : SpaceMap) + f.smulRight u).toLinearMap = 1+f u := by
  let b := (EuclideanSpace.basisFun Axis ℝ).toBasis
  let v : Axis → ℝ := fun i => b.repr u i
  let w : Axis → ℝ := fun i => f (b i)
  have linear : ((1 : SpaceMap) + f.smulRight u).toLinearMap =
      (1 : Module.End ℝ Spacetime) + (f.toLinearMap.smulRight u) := rfl
  rw [linear,← LinearMap.det_toMatrix b,map_add,LinearMap.toMatrix_one]
  have m : LinearMap.toMatrix b b (f.toLinearMap.smulRight u) =
      Matrix.replicateCol Unit v * Matrix.replicateRow Unit w := by
    ext i j
    simp [LinearMap.toMatrix_apply,Matrix.mul_apply,Matrix.replicateCol,Matrix.replicateRow,
      v,w,LinearMap.smulRight_apply,mul_comm]
  rw [m,Matrix.det_one_add_replicateCol_mul_replicateRow]
  congr 1
  calc
    _ = f (∑ i, b.repr u i • b i) := by
      simp only [map_sum,map_smul,smul_eq_mul,dotProduct,v,w,mul_comm]
    _ = _ := congrArg f (b.sum_repr u)

def polar (u : Spacetime) : Spacetime →L[ℝ] ℝ :=
  innerSL ℝ u - (2*time u) • innerSL ℝ e

theorem polarValue (u x : Spacetime) :
    polar u x = ⟪u,x⟫_ℝ - 2*time u*time x := by simp [polar]

def bounce (w : Spacetime) (a : ℝ) : SpaceMap :=
    1 + (a • polar w).smulRight w

theorem bounceValue (w : Spacetime) (a : ℝ) (x : Spacetime) :
    bounce w a x = x+(a*polar w x) • w := by
  simp [bounce,ContinuousLinearMap.smulRight_apply]

theorem polarSelf (w : Spacetime) : polar w w = -minkowskiSquare w := by
  rw [polarValue,square]; ring

theorem bounceTwice {w : Spacetime} {a : ℝ} (h : a*minkowskiSquare w = 2) :
    bounce w a * bounce w a = 1 := by
  ext x : 1
  change bounce w a (bounce w a x) = x
  rw [bounceValue,bounceValue,map_add,map_smul,smul_eq_mul,polarSelf]
  rw [add_assoc,← add_smul]
  have hn : a*polar w x + a*(polar w x + a*polar w x*(-minkowskiSquare w))=0 := by
    linear_combination -a*polar w x*h
  rw [hn,zero_smul,add_zero]

theorem bounceDet {w : Spacetime} {a : ℝ} (h : a*minkowskiSquare w=2) :
    LinearMap.det (bounce w a).toLinearMap = -1 := by
  rw [bounce,detUpdate,smul_apply,smul_eq_mul,polarSelf]
  linarith

theorem bounceSquare {w : Spacetime} {a : ℝ} (h : a*minkowskiSquare w=2)
    (x : Spacetime) : minkowskiSquare (bounce w a x) = minkowskiSquare x := by
  have hx : polar w x = ⟪w,x⟫_ℝ - 2*time w*time x := polarValue _ _
  have he : ⟪w,w⟫_ℝ = 2*time w^2 - minkowskiSquare w := by rw [square]; ring
  rw [square,square,bounceValue,time_add,time_smul,inner_add_left,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,he,real_inner_comm w x]
  linear_combination a*(polar w x)^2*h + 2*a*polar w x*hx


theorem flipNorm : 2 * minkowskiSquare e = 2 := by
  rw [square,dot_e_left,time_e]
  norm_num

theorem normBoost {u : Spacetime} (hs : minkowskiSquare u = 1)
    (ht : 0 < time u) :
    (1+time u)⁻¹ * minkowskiSquare (e+u) = 2 := by
  have hz : 0 < 1+time u := by linarith
  rw [square] at hs
  rw [square,time_add,time_e,inner_add_left,inner_add_right,inner_add_right]
  simp only [dot_e_left,dot_e_right,time_e]
  field_simp
  linarith

def boost (u : Spacetime) : SpaceMap :=
    bounce (e+u) (1+time u)⁻¹ * bounce e 2

theorem boostValue (u x : Spacetime) :
    boost u x = x+(-2*time x) • e +
                   ((1+time u)⁻¹ * ⟪e+u,x⟫_ℝ) • (e+u) := by
  change bounce (e+u) (1+time u)⁻¹ (bounce e 2 x) = _
  have h : 2*polar e x = -2*time x := by simp [polarValue]; ring
  rw [bounceValue,bounceValue,h]
  have v : polar (e+u) (x+(-2*time x) • e) = ⟪e+u,x⟫_ℝ := by
    rw [polarValue,time_add,time_add,time_smul,inner_add_right,real_inner_smul_right,
      dot_e_right,time_add,time_e]
    ring
  rw [v]

theorem boostSymmetric (u x y : Spacetime) :
    ⟪boost u x,y⟫_ℝ = ⟪x,boost u y⟫_ℝ := by
  simp only [boostValue,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,dot_e_left,dot_e_right]
  rw [real_inner_comm u x]
  ring

theorem boostTime {u : Spacetime} (ht : 0 < time u) (x : Spacetime) :
    time (boost u x) = ⟪u,x⟫_ℝ := by
  have hz : 0 < 1+time u := by linarith
  simp only [boostValue,time_add,time_smul,time_e,inner_add_left,dot_e_left]
  field_simp
  ring

theorem dotFuture {u : Spacetime} (hs : minkowskiSquare u = 1) (ht : 0 < time u)
    {x : Spacetime} (hm : 0 ≤ minkowskiSquare x) (hx : 0 < time x) :
    0 < ⟪u,x⟫_ℝ := by
  have hu : ‖spatial u‖ < time u := by
    rw [minkowskiSquare] at hs
    nlinarith [norm_nonneg (spatial u)]
  have hc : ‖spatial x‖ ≤ time x := (coneIff x).mpr ⟨hx.le,hm⟩
  have r := abs_real_inner_le_norm (spatial u) (spatial x)
  rw [split]
  have hb := (abs_le.mp r).1
  linarith [mul_le_mul_of_nonneg_left hc (norm_nonneg (spatial u)),
            mul_lt_mul_of_pos_right hu hx]

theorem tip {x : Spacetime} (hm : 0 ≤ minkowskiSquare x) (ht : time x = 0) : x = 0 := by
  rw [minkowskiSquare,ht] at hm
  have t := normSplit x
  rw [ht] at t
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖spatial x‖]

theorem boostCone {u : Spacetime} (hs : minkowskiSquare u = 1) (ht : 0 < time u)
    (x : Spacetime) : boost u x ∈ forwardCone ↔ x ∈ forwardCone := by
  rw [coneIff,coneIff,boostTime ht]
  have eq : minkowskiSquare (boost u x) = minkowskiSquare x :=
    (bounceSquare (normBoost hs ht) _).trans (bounceSquare flipNorm x)
  rw [eq]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_,b⟩
    by_contra! h
    have z : -x ∈ forwardCone := by
      rw [coneIff]
      have n : minkowskiSquare (-x) = minkowskiSquare x := by
        rw [square,square,time_neg,inner_neg_left,inner_neg_right]; ring
      exact ⟨by rw [time_neg];linarith,b.trans n.ge⟩
    have t := dotFuture hs ht ((coneIff _).mp z).2 (by rw [time_neg];linarith)
    rw [inner_neg_right] at t
    linarith
  · rintro ⟨a,b⟩
    refine ⟨?_,b⟩
    rcases a.eq_or_lt with h|h
    · rw [tip b h.symm,inner_zero_right]
    · exact (dotFuture hs ht b h).le

def properBoost (u : Spacetime) (hs : minkowskiSquare u = 1)
    (ht : 0 < time u) : ProperLorentz := by
  let A := bounce (e+u) (1+time u)⁻¹
  let B := bounce e 2
  have p : A*A = 1 := bounceTwice (normBoost hs ht)
  have q : B*B = 1 := bounceTwice flipNorm
  refine ⟨⟨boost u,B*A,?_,?_⟩,?_,?_,boostCone hs ht⟩
  · change A*B*(B*A) = 1
    rw [mul_assoc,← mul_assoc B,q,one_mul,p]
  · change B*A*(A*B) = 1
    rw [mul_assoc,← mul_assoc A,p,one_mul,q]
  · change LinearMap.det (A.toLinearMap.comp B.toLinearMap) = 1
    rw [LinearMap.det_comp,bounceDet (normBoost hs ht),bounceDet flipNorm]
    norm_num
  · intro x
    exact (bounceSquare (normBoost hs ht) _).trans (bounceSquare flipNorm x)

theorem makeUnit {x : Spacetime} (h : x ∈ forwardCone) (hx : x ≠ 0)
    {d : ℝ} (hd : 0 < d) (hm : minkowskiSquare x < d^2) :
    ∃ u : Spacetime, minkowskiSquare u = 1 ∧ 0 < time u ∧
      0 < ⟪u,x⟫_ℝ ∧ ⟪u,x⟫_ℝ < d := by
  obtain ⟨ht,hM⟩ := (coneIff x).mp h
  have hp : 0 < time x := lt_of_le_of_ne ht fun he => hx (tip hM he.symm)
  let r := ‖spatial x‖
  by_cases hr : r=0
  · refine ⟨e,by rw [square,dot_e_left,time_e]; norm_num,by simp,by simpa using hp,?_⟩
    rw [minkowskiSquare,show ‖spatial x‖=0 from hr] at hm
    rw [dot_e_left]
    nlinarith
  have hrp : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  let y := r⁻¹ • (x - time x • e)
  have ty : time y = 0 := by
    change time (r⁻¹ • (x-time x • e)) = 0
    simp [sub_eq_add_neg]
  have hx1 : ⟪x,x⟫_ℝ = r^2+time x^2 := by
    rw [real_inner_self_eq_norm_sq,normSplit]
  have xy : ⟪y,x⟫_ℝ = r := by
    dsimp only [y]
    rw [real_inner_smul_left, inner_sub_left,hx1,real_inner_smul_left,dot_e_left]
    field_simp
    ring
  have yy : ⟪y,y⟫_ℝ = 1 := by
    nth_rw 2 [show y=r⁻¹ • (x-time x • e) from rfl]
    rw [real_inner_smul_right,inner_sub_right,xy,real_inner_smul_right,dot_e_right,ty]
    field_simp
    ring
  let l := d/(time x+r)
  have hl : 0 < l := div_pos hd (add_pos hp hrp)
  let a := (l+l⁻¹)/2
  let b := (l-l⁻¹)/2
  let u := a • e + b • y
  have tu : time u = a := by simp [u,ty]
  have hu : 0 < time u := by rw [tu]; unfold a; positivity
  have A : minkowskiSquare u = 1 := by
    rw [square,tu]
    simp only [u,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      dot_e_left,dot_e_right,yy,ty,time_e]
    unfold a b
    field_simp
    ring
  refine ⟨u,A,hu,dotFuture A hu hM hp,?_⟩
  have f : ⟪u,x⟫_ℝ = (d^2 + minkowskiSquare x)/(2*d) := by
    rw [show u = a • e + b • y from rfl,inner_add_left,real_inner_smul_left,
       real_inner_smul_left,dot_e_left,xy,minkowskiSquare]
    change a*time x+b*r = (d^2+(time x^2-r^2))/(2*d)
    have pos : 0 < time x+r := by linarith
    unfold a b l
    field_simp
    ring
  rw [f]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith)

def opposite (l : ProperLorentz) : ProperLorentz := by
  have c : ContinuousLinearMap.comp l.val.val l.val.inv = 1 := l.val.val_inv
  have y (x : Spacetime) : l.val.val (l.val.inv x) = x :=
    DFunLike.congr_fun c x
  refine ⟨l.val⁻¹,?_,?_,?_⟩
  · have h := LinearMap.det_comp l.val.val.toLinearMap l.val.inv.toLinearMap
    rw [l.property.1,one_mul] at h
    have w : l.val.val.toLinearMap.comp l.val.inv.toLinearMap = 1 :=
      congrArg ContinuousLinearMap.toLinearMap c
    rw [w,map_one] at h
    exact h.symm
  · intro x
    have h := l.property.2.1 (l.val.inv x)
    rw [y] at h
    exact h.symm
  · intro x
    have h := l.property.2.2 (l.val.inv x)
    rw [y] at h
    exact h.symm

variable {H : HilbertSpace} {L : FieldLabels}

theorem orbitLaw (T : WightmanTheory H L) (hw : T.W0) (l : ProperLorentz)
    (a : Spacetime →L[ℝ] Spacetime) (dual : ∀ x y, ⟪a x,y⟫_ℝ = ⟪x,l.val.val y⟫_ℝ)
    (v : H.carrier) : ∃ w : H.carrier, (T.energyMomentum.diagonal v).map a =
        T.energyMomentum.diagonal w := by
  let G := T.poincare
  let f := G.coordinates.symm (l,0)
  let b := G.coordinates.symm (opposite l,0)
  have cf : G.coordinates f = (l,0) := G.coordinates.apply_symm_apply _
  have cb : G.coordinates b = (opposite l,0) := G.coordinates.apply_symm_apply _
  have fb : f*b = 1 := by
    apply G.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(G.productCoordinates f b).1,cf,cb,G.identityCoordinates.1]
      exact mul_inv_cancel l.val
    · rw [(G.productCoordinates f b).2,cf,cb,G.identityCoordinates.2]
      simp
  have move (x : Spacetime) :
      f*G.pureTranslation x = G.pureTranslation (l.val.val x)*f := by
    apply G.coordinates.injective
    apply Prod.ext
    · apply Subtype.ext
      rw [(G.productCoordinates _ _).1,(G.productCoordinates _ _).1,
        (G.translationCoordinates _).1,(G.translationCoordinates _).1,one_mul,mul_one]
    · rw [(G.productCoordinates _ _).2,(G.productCoordinates _ _).2,
        (G.translationCoordinates _).1,(G.translationCoordinates _).2,
        (G.translationCoordinates _).2,cf]
      simp
  let U : H.carrier →ₗᵢ[ℂ] H.carrier := ⟨(G.onStates f).toLinearMap,G.unitary f⟩
  let w := G.onStates b v
  have e : G.onStates f w = v := by
    change ((G.onStates f).comp (G.onStates b)) v = _
    rw [← G.composition,fb,G.identity]
    rfl
  have ev (x : Spacetime) :
      G.onStates f (T.translations.operator x w) = T.translations.operator (l.val.val x) v := by
    rw [← T.translationCompatibility,← T.translationCompatibility]
    change ((G.onStates f).comp (G.onStates (G.pureTranslation x))) w = _
    rw [← G.composition,move,G.composition,ContinuousLinearMap.comp_apply,e]
  refine ⟨w,Measure.ext_of_charFun ?_⟩
  funext x
  have eq : charFun ((T.energyMomentum.diagonal v).map a) x =
      charFun (T.energyMomentum.diagonal v) (l.val.val x) := by
    rw [charFun_apply,charFun_apply,integral_map a.continuous.aemeasurable]
    · simp only [dual]
    · exact (by fun_prop : Continuous fun y : Spacetime =>
        Complex.exp (↑⟪y,x⟫_ℝ * Complex.I)).aestronglyMeasurable
  rw [eq,hw.spectralRepresentation,hw.spectralRepresentation,← U.inner_map_map w]
  change _ = ⟪G.onStates f w,G.onStates f (T.translations.operator x w)⟫_ℂ
  rw [ev,e]

theorem timeContinuous : Continuous time := (EuclideanSpace.proj timeAxis).continuous

theorem massContinuous : Continuous minkowskiSquare := by
  have e : minkowskiSquare = fun x => 2 * time x ^ 2 - ⟪x,x⟫_ℝ := funext square
  rw [e]
  exact (continuous_const.mul (timeContinuous.pow 2)).sub (continuous_id.inner continuous_id)

theorem closedCone : IsClosed forwardCone := by
  have t : forwardCone = {x | 0 ≤ time x} ∩ {x | 0 ≤ minkowskiSquare x} :=
    Set.ext fun x => coneIff x
  rw [t]
  exact (isClosed_le continuous_const timeContinuous).inter
         (isClosed_le continuous_const massContinuous)

theorem timeOpen (d : ℝ) : IsOpen {k | 0 < time k ∧ time k < d} :=
  (isOpen_lt continuous_const timeContinuous).inter (isOpen_lt timeContinuous continuous_const)

def lightBand (d : ℝ) := {k : Spacetime | k ≠ 0 ∧ minkowskiSquare k < d^2}

theorem massOpen (d : ℝ) : IsOpen (lightBand d) :=
  isOpen_ne_fun continuous_id continuous_const |>.inter
       (isOpen_lt massContinuous continuous_const)

theorem SupportCone (T : WightmanTheory H L) (hw : T.W0) (v : H.carrier) :
    (T.energyMomentum.diagonal v).support ⊆ forwardCone := by
  apply Measure.support_subset_of_isClosed closedCone
  change T.energyMomentum.diagonal v forwardConeᶜ = 0
  rw [diagonalZero T.energyMomentum closedCone.measurableSet.compl,hw.positiveEnergy]
  rfl

theorem sharp (T : WightmanTheory H L) (hw : T.W0) {d : ℝ} (hd : 0 < d) (hgap : Gap T d)
    (v : H.carrier) (x : Spacetime) (hx : x ∈ (T.energyMomentum.diagonal v).support)
    (hn : x ≠ 0) : d^2 ≤ minkowskiSquare x := by
  by_contra! small
  obtain ⟨u,hu,hp,b,c⟩ := makeUnit (SupportCone T hw v hx) hn hd small
  obtain ⟨w,eq⟩ := orbitLaw T hw (properBoost u hu hp) (boost u) (boostSymmetric u) v
  let S := {k | 0 < time k ∧ time k < d}
  have ms : MeasurableSet S := (timeOpen d).measurableSet
  have src : boost u x ∈ S := by
    change 0 < time _ ∧ time _ < d
    rw [boostTime hp]
    exact ⟨b,c⟩
  have nb : (boost u) ⁻¹' S ∈ 𝓝 x :=
    (boost u).continuous.continuousAt.preimage_mem_nhds ((timeOpen d).mem_nhds src)
  have pos := (Measure.mem_support_iff_forall x).mp hx _ nb
  have zero : T.energyMomentum.diagonal w S = 0 := by
    rw [diagonalZero T.energyMomentum ms,show T.energyMomentum.projection S = 0 from hgap]
    rfl
  rw [← eq,Measure.map_apply (boost u).continuous.measurable ms] at zero
  exact pos.ne' zero

end Orbit

def MassGap {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (d : ℝ) : Prop :=
  T.energyMomentum.projection (Orbit.lightBand d) = 0

theorem invariantCriterion {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hw : T.W0) {d : ℝ} (hd : 0 < d) : MassGap T d ↔ Gap T d := by
  constructor
  · intro h
    have sub : {k | 0 < time k ∧ time k < d} ⊆ Orbit.lightBand d := by
      rintro k ⟨a,b⟩
      refine ⟨?_,?_⟩
      · intro hk
        rw [hk] at a
        exact lt_irrefl (0 : ℝ) a
      · unfold minkowskiSquare
        nlinarith [sq_nonneg ‖spatial k‖]
    unfold Gap
    ext v
    change T.energyMomentum.projection _ v = 0
    rw [← diagonalZero T.energyMomentum (Orbit.timeOpen d).measurableSet]
    apply measure_mono_null sub
    rw [diagonalZero T.energyMomentum (Orbit.massOpen d).measurableSet,
        show T.energyMomentum.projection (Orbit.lightBand d) = 0 from h]
    rfl
  · intro h
    unfold MassGap
    ext v
    change T.energyMomentum.projection _ v = 0
    rw [← diagonalZero T.energyMomentum (Orbit.massOpen d).measurableSet]
    apply measure_mono_null _ Measure.measure_compl_support
    intro k hk hm
    exact not_lt.mpr (Orbit.sharp T hw hd h v k hm hk.1) hk.2

theorem massCriterion {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (hw : T.Axioms) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    MassGap T d ↔ Returns T d t :=
  (invariantCriterion T hw.w0 hd).trans (domainCriterion T hw hd ht)

#print axioms Orbit.detUpdate
#print axioms Orbit.bounceTwice
#print axioms Orbit.bounceSquare
#print axioms Orbit.boostSymmetric
#print axioms Orbit.boostCone
#print axioms Orbit.properBoost
#print axioms Orbit.makeUnit
#print axioms Orbit.orbitLaw
#print axioms Orbit.SupportCone
#print axioms Orbit.sharp
#print axioms invariantCriterion
#print axioms massCriterion
end ColdTrace
end
