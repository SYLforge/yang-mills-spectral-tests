import InfiniteBand

/-! Identify the exact zero-momentum space, including the converse
to vacuum uniqueness, using the joint spectral law. -/

set_option autoImplicit false
noncomputable section

open YangMills MeasureTheory
open scoped InnerProductSpace

namespace ColdTrace
variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

theorem equalNorm (x y : H.carrier) (h : ‖y‖ = ‖x‖)
    (q : ⟪x,y⟫_ℂ = ⟪x,x⟫_ℂ) : y = x := by
  have a : ‖x - y‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜:=ℂ),h,q,inner_self_eq_norm_sq_to_K]
    simp [sq]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp a))).symm

theorem fixedAtZero (hw : T.W0) (x : H.carrier)
    (hx : T.energyMomentum.projection {0} x = x) :
    ∀ a : Spacetime, T.translations.operator a x = x := by
  let P := T.energyMomentum
  have hm : MeasurableSet ({0} : Set Spacetime) := measurableSet_singleton _
  have h : ∀ᵐ k ∂P.diagonal x, k = 0 := by
    rw [ae_iff]
    change P.diagonal x ({0} : Set Spacetime)ᶜ = 0
    rw [diagonalZero P hm.compl]
    calc
      _ = P.projection {0}ᶜ (P.projection {0} x) := by rw [show P.projection {0} x = x from hx]
      _ = 0 := by
        rw [← ContinuousLinearMap.comp_apply,P.intersection hm.compl hm,Set.compl_inter_self,P.empty]
        rfl
  intro a
  apply equalNorm x _ (T.translations.unitary a x)
  have e : charFun (P.diagonal x) a = charFun (P.diagonal x) 0 := by
    rw [charFun_apply,charFun_apply]
    apply integral_congr_ae
    filter_upwards [h] with k hk
    simp [hk]
  rw [← hw.spectralRepresentation,e,hw.spectralRepresentation,T.translations.identity]
  rfl

theorem vacuumMeasure (hw : T.Axioms) :
    T.energyMomentum.diagonal T.fields.vacuum.1 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext a
  have h := hw.w2.vacuumInvariant (T.poincare.pureTranslation a)
  rw [T.translationCompatibility] at h
  rw [hw.w0.spectralRepresentation,h,charFun_dirac,inner_self_eq_norm_sq_to_K,
    hw.w1.domain.normalizedVacuum]
  simp

theorem vacuumProjected (hw : T.Axioms) :
    T.energyMomentum.projection {0} T.fields.vacuum.1 = T.fields.vacuum.1 := by
  let x := T.fields.vacuum.1
  let P := T.energyMomentum
  let y := P.projection {0} x
  have hm : MeasurableSet ({0} : Set Spacetime) := measurableSet_singleton _
  have u : ⟪x,y⟫_ℂ = ⟪x,x⟫_ℂ := by
    unfold y
    rw [← P.diagonalIdentity hm,show P.diagonal x = Measure.dirac 0 from vacuumMeasure T hw,
      inner_self_eq_norm_sq_to_K,show ‖x‖ = 1 from hw.w1.domain.normalizedVacuum]
    simp [measureReal_def]
  have z : ⟪y,y⟫_ℂ = ⟪x,x⟫_ℂ := by
    have e := (P.projection {0}).adjoint_inner_left y x
    rw [P.selfAdjoint hm,show P.projection {0} y = y from projectedTwice P hm x] at e
    exact e.trans u
  apply equalNorm x y _ u
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at z
  have a := congrArg Complex.re z
  simp [sq] at a
  nlinarith [norm_nonneg x,norm_nonneg y]

theorem vacuumRay (hw : T.Axioms) :
    LinearMap.range (T.energyMomentum.projection {0}).toLinearMap =
      Submodule.span ℂ ({T.fields.vacuum.1} : Set H.carrier) := by
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨y,rfl⟩
    apply hw.w0.uniqueVacuum
    exact fixedAtZero T hw.w0 _ (projectedTwice _ (measurableSet_singleton _) y)
  · rintro ⟨c,rfl⟩
    refine ⟨c • T.fields.vacuum.1,?_⟩
    change T.energyMomentum.projection {0} (c • T.fields.vacuum.1) = _
    rw [map_smul,vacuumProjected T hw]

#print axioms equalNorm
#print axioms fixedAtZero
#print axioms vacuumMeasure
#print axioms vacuumProjected
#print axioms vacuumRay
end ColdTrace
end
