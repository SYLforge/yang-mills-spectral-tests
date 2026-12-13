import Orbit
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.NormNum

open YangMills MeasureTheory Filter
open scoped InnerProductSpace Topology

/-! For the relativistic energy-momentum measure, an open interval of
positive energies cannot contain a finite nonzero spectral subspace. -/
set_option autoImplicit false
noncomputable section
namespace ColdTrace
open Orbit

theorem higherBoost (x : Spacetime) {s : ℝ} (hp : 0 < time x) (hs : time x ≤ s) :
    ∃ u : Spacetime, minkowskiSquare u = 1 ∧ 0 < time u ∧ ⟪u,x⟫_ℝ = s := by
  let a : Spacetime := EuclideanSpace.single (0:Axis) 1
  have ta : time a = 0 := by simp [a,time,timeAxis]
  have aa : ⟪a,a⟫_ℝ = 1 := by
    simp [a]
  let v := if 0 ≤ ⟪a,x⟫_ℝ then a else -a
  have tv : time v = 0 := by
    unfold v
    split <;> simp [ta]
  have vv : ⟪v,v⟫_ℝ = 1 := by
    unfold v
    split
    · exact aa
    · rw [inner_neg_left,inner_neg_right,aa]; ring
  have sign : 0 ≤ ⟪v,x⟫_ℝ := by
    unfold v
    split
    · assumption
    · rw [inner_neg_left]; linarith
  let b := s/time x
  have hb : 0 < b := div_pos (hp.trans_le hs) hp
  let R (t : ℝ) := Real.sqrt (1+t^2)
  let f (t : ℝ) := R t * time x + t * ⟪v,x⟫_ℝ
  have z : f 0 ≤ s := by simpa [f,R] using hs
  have zz : s ≤ f b := by
    have p : b ≤ R b := by
      have h : (R b)^2=1+b^2 := Real.sq_sqrt (by positivity)
      have u : 0 ≤ R b := Real.sqrt_nonneg _
      nlinarith
    unfold f
    have h : b * time x = s := div_mul_cancel₀ s hp.ne'
    linarith [mul_le_mul_of_nonneg_right p hp.le,mul_nonneg hb.le sign]
  have hc : Continuous f := by unfold f R; fun_prop
  obtain ⟨t,he⟩ := intermediate_value_univ 0 b hc (show s ∈ Set.Icc _ _ from ⟨z,zz⟩)
  refine ⟨R t • e+t • v,?_,?_,?_⟩
  · rw [square]
    simp only [time_add,time_smul,time_e,tv,inner_add_left,inner_add_right,real_inner_smul_left,
      real_inner_smul_right,dot_e_left,dot_e_right,vv]
    have h : (R t)^2=1+t^2 := Real.sq_sqrt (by positivity)
    nlinarith
  · simp only [time_add,time_smul,time_e,tv,mul_zero,add_zero,mul_one]
    unfold R
    positivity
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,dot_e_left]
    exact he

variable {H : HilbertSpace} {L : FieldLabels}
variable (T : WightmanTheory H L)

def band (a b : ℝ) : Set Spacetime := {k | a < time k ∧ time k < b}

theorem openBand (a b : ℝ) : IsOpen (band a b) :=
  (isOpen_lt continuous_const timeContinuous).inter (isOpen_lt timeContinuous continuous_const)

theorem inBand (hw : T.W0) {v : H.carrier} {x : Spacetime}
    (hx : x ∈ (T.energyMomentum.diagonal v).support) (hp : 0 < time x)
    {a b : ℝ} (ha : time x ≤ a) (hb : a < b) :
    ∃ z : H.carrier, T.energyMomentum.projection (band a b) z ≠ 0 := by
  obtain ⟨u,hs,ht,t⟩ := higherBoost x (s:=(a+b)/2) hp (by linarith)
  obtain ⟨w,eq⟩ := orbitLaw T hw (properBoost u hs ht) (boost u) (boostSymmetric u) v
  have hi : boost u x ∈ band a b := by
    change _ < time _ ∧ time _ < _
    rw [boostTime ht,t]
    constructor <;> linarith
  have nb : (boost u) ⁻¹' band a b ∈ 𝓝 x :=
    (boost u).continuous.continuousAt.preimage_mem_nhds ((openBand a b).mem_nhds hi)
  have h := (Measure.mem_support_iff_forall x).mp hx _ nb
  refine ⟨w,?_⟩
  intro hz
  have zero := (diagonalZero T.energyMomentum (openBand a b).measurableSet w).mpr hz
  rw [← eq,Measure.map_apply (boost u).continuous.measurable (openBand a b).measurableSet] at zero
  exact h.ne' zero


theorem findPoint {d : ℝ} (h : ¬ Gap T d) :
    ∃ v : H.carrier, ∃ x ∈ (T.energyMomentum.diagonal v).support,
       0 < time x ∧ time x < d := by
  by_contra! no
  apply h
  unfold Gap
  ext v
  change T.energyMomentum.projection _ v = 0
  rw [← diagonalZero T.energyMomentum (timeOpen d).measurableSet]
  apply measure_mono_null _ Measure.measure_compl_support
  rintro k ⟨lo,hi⟩ hs
  exact (no v k hs lo).not_gt hi

def OpenSpace (T : WightmanTheory H L) (d : ℝ) : Submodule ℂ H.carrier :=
  LinearMap.range (T.energyMomentum.projection (band 0 d)).toLinearMap

theorem orthogonalBands (a b c d : ℝ) (h : b ≤ c) (x y : H.carrier) :
    ⟪T.energyMomentum.projection (band a b) x,
     T.energyMomentum.projection (band c d) y⟫_ℂ = 0 := by
  let P := T.energyMomentum
  have eq : band a b ∩ band c d = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro p ⟨⟨_,u⟩,v,_⟩
    exact not_lt.mpr h (v.trans u)
  have A := (openBand a b).measurableSet
  have B := (openBand c d).measurableSet
  change ⟪P.projection (band a b) x,P.projection (band c d) y⟫_ℂ = _
  have e := (P.projection (band a b)).adjoint_inner_left
    (P.projection (band c d) y) x
  rw [P.selfAdjoint A,← ContinuousLinearMap.comp_apply,P.intersection A B,eq,P.empty] at e
  simpa using e

def Slice (a d : ℝ) : Submodule ℂ H.carrier :=
  LinearMap.range (T.energyMomentum.projection (band a d)).toLinearMap

theorem infiniteSlice (hw : T.W0) {v : H.carrier} {x : Spacetime}
    (hx : x ∈ (T.energyMomentum.diagonal v).support) (hp : 0 < time x)
    {a d : ℝ} (ha : time x ≤ a) (hd : a < d) :
    ¬ FiniteDimensional ℂ (Slice T a d) := by
  let t (i : ℕ) := d-(d-a)/((i:ℝ)+1)
  have top (i : ℕ) : t i < d := by
    exact sub_lt_self _ (div_pos (sub_pos.mpr hd) (by positivity))
  have mono : StrictMono t := by
    intro i j hij
    exact sub_lt_sub_left (div_lt_div_of_pos_left (sub_pos.mpr hd)
       (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)) _
  have left (i : ℕ) : a ≤ t i := by
    have a : t 0 = a := by simp [t]
    exact a.ge.trans (mono.monotone (Nat.zero_le i))
  let Q (i : ℕ) := T.energyMomentum.projection (band (t i) (t (i+1)))
  have ne (i : ℕ) : ∃ z : H.carrier, Q i z ≠ 0 :=
    inBand T hw hx hp (ha.trans (left i)) (mono (Nat.lt_succ_self i))
  choose z nz using ne
  have sub (i : ℕ) : band (t i) (t (i+1)) ⊆ band a d := by
    rintro y ⟨lo,hi⟩
    exact ⟨(left i).trans_lt lo, hi.trans (top _)⟩
  have belongs (i : ℕ) : Q i (z i) ∈ Slice T a d := by
    refine ⟨Q i (z i),?_⟩
    change T.energyMomentum.projection (band a d)
       (T.energyMomentum.projection (band (t i) (t (i+1))) (z i)) = _
    rw [← ContinuousLinearMap.comp_apply,
       T.energyMomentum.intersection (openBand a d).measurableSet
         (openBand (t i) (t (i+1))).measurableSet,Set.inter_eq_self_of_subset_right (sub i)]
  let q (i : ℕ) : Slice T a d := ⟨Q i (z i),belongs i⟩
  have nzq (i : ℕ) : q i ≠ 0 := fun e => nz i (congrArg Subtype.val e)
  have pair {i j : ℕ} (hij : i < j) : ⟪q i,q j⟫_ℂ = 0 :=
    orthogonalBands T _ _ _ _ (mono.monotone (Nat.succ_le_of_lt hij)) (z i) (z j)
  have ortho : Pairwise (fun i j => ⟪q i,q j⟫_ℂ = 0) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact pair h
    · rw [← inner_conj_symm,pair h,map_zero]
  have free := linearIndependent_of_ne_zero_of_inner_eq_zero nzq ortho
  intro fd
  haveI := free.finite
  exact Infinite.false (inferInstance : Infinite ℕ)

theorem infiniteSubspace (hw : T.W0) {d : ℝ} (h : ¬ Gap T d) :
    ¬ FiniteDimensional ℂ (OpenSpace T d) := by
  obtain ⟨v,x,hx,hp,hd⟩ := findPoint T h
  have le : Slice T (time x) d ≤ OpenSpace T d := by
    rintro _ ⟨z,rfl⟩
    let Q := T.energyMomentum.projection (band (time x) d)
    have inc : band (time x) d ⊆ band 0 d :=
      fun _ hy => ⟨hp.trans hy.1,hy.2⟩
    refine ⟨Q z,?_⟩
    change T.energyMomentum.projection (band 0 d) (Q z) = Q z
    unfold Q
    rw [← ContinuousLinearMap.comp_apply,
      T.energyMomentum.intersection (openBand 0 d).measurableSet
        (openBand (time x) d).measurableSet,Set.inter_eq_self_of_subset_right inc]
  intro fd
  exact infiniteSlice T hw hx hp le_rfl hd (FiniteDimensional.of_injective
    (Submodule.inclusion le) (Submodule.inclusion_injective le))

theorem finiteBandCriterion (hw : T.W0) {d : ℝ} (hd : 0 < d) :
    MassGap T d ↔ FiniteDimensional ℂ (OpenSpace T d) := by
  rw [invariantCriterion T hw hd]
  constructor
  · intro h
    have e : T.energyMomentum.projection (band 0 d) = 0 := h
    have z : OpenSpace T d = ⊥ := by
      unfold OpenSpace
      rw [e]
      exact LinearMap.range_zero
    rw [z]
    infer_instance
  · intro h
    exact by_contra fun hn => infiniteSubspace T hw hn h

#print axioms higherBoost
#print axioms inBand
#print axioms findPoint
#print axioms orthogonalBands
#print axioms infiniteSlice
#print axioms infiniteSubspace
#print axioms finiteBandCriterion
end ColdTrace
end
