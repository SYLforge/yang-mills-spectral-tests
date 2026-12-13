import VacuumRay

/-! An arbitrarily small uniform quadratic loss and an arbitrary
finite-dimensional continuous error term at each precision suffice.
Neither the dimension nor the norm needs a common bound. -/

open YangMills MeasureTheory Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false
noncomputable section
namespace ColdTrace

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

theorem fixedMass (P : EnergyMomentumMeasure H) {S : Set Spacetime} (hs : MeasurableSet S)
    (x : H.carrier) (hx : P.projection S x = x) : (P.diagonal x).real S = ‖x‖^2 := by
  apply Complex.ofReal_injective
  rw [P.diagonalIdentity hs,hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

theorem finiteSliceOfLoss {f : Spacetime → ℝ} (hf : Continuous f)
    (hl : ∀ k, -1 ≤ f k) (hu : ∀ k, f k ≤ 1)
    {a b c ε : ℝ} (lower : ∀ k ∈ band a b, c ≤ f k) (less : ε < c)
    {n : ℕ} (F : H.carrier →L[ℂ] (Fin n → ℂ))
    (A : Set H.carrier) (ha : Dense A)
    (test : ∀ x ∈ A, (∫ k, f k ∂T.energyMomentum.diagonal x) ≤ ε * ‖x‖^2 + ‖F x‖^2) :
    FiniteDimensional ℂ (Slice T a b) := by
  let S := band a b
  have hs : MeasurableSet S := (openBand _ _).measurableSet
  let P := T.energyMomentum
  have bound (y : H.carrier) (hy : y ∈ A) :
      c * (P.diagonal y).real S - (P.diagonal y).real Sᶜ ≤ ε * ‖y‖^2 + ‖F y‖^2 := by
    let μ := P.diagonal y
    have hI : Integrable f μ := by
      refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
      exact Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨hl k,hu k⟩
    have le : (∫ k, S.indicator (fun _ => c) k -
                Sᶜ.indicator (fun _ => (1:ℝ)) k ∂μ) ≤ ∫ k, f k ∂μ := by
      refine integral_mono (((integrable_const c).indicator hs).sub
        ((integrable_const (1:ℝ)).indicator hs.compl)) hI ?_
      intro k
      by_cases hk : k ∈ S
      · simp only [Set.indicator_of_mem hk, Set.indicator_of_notMem
          (show k ∉ Sᶜ from fun h => h hk),sub_zero]
        exact lower k hk
      · simp only [Set.indicator_of_notMem hk,
          Set.indicator_of_mem (show k ∈ Sᶜ from hk),zero_sub]
        exact hl k
    rw [integral_sub ((integrable_const c).indicator hs)
        ((integrable_const (1:ℝ)).indicator hs.compl),
        integral_indicator hs,integral_indicator hs.compl,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ c] at le
    exact le.trans (test y hy)
  have all (y : H.carrier) :
      c * (P.diagonal y).real S - (P.diagonal y).real Sᶜ ≤ ε * ‖y‖^2 + ‖F y‖^2 :=
    closure_minimal (t:={u : H.carrier | c * (P.diagonal u).real S -
        (P.diagonal u).real Sᶜ ≤ ε * ‖u‖^2 + ‖F u‖^2})
      (fun y hy => bound y hy) (isClosed_le
       ((continuous_const.mul (diagonalContinuous P hs)).sub (diagonalContinuous P hs.compl))
       ((continuous_const.mul (continuous_id.norm.pow 2)).add (F.continuous.norm.pow 2))) (ha y)
  apply FiniteDimensional.of_injective (F.toLinearMap.domRestrict (Slice T a b))
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro y hy
  have z : F y.val = 0 := hy
  have fix : P.projection S y.val = y.val := by
    obtain ⟨u,hu⟩ := y.property
    change P.projection S u = y.val at hu
    rw [← hu,projectedTwice P hs]
  have comp : (P.diagonal y.val).real Sᶜ = 0 := by
    rw [measureReal_eq_zero_iff,diagonalZero P hs.compl]
    calc
      _ = P.projection Sᶜ (P.projection S y.val) := by rw [fix]
      _ = 0 := by
        rw [← ContinuousLinearMap.comp_apply,P.intersection hs.compl hs,
          Set.compl_inter_self,P.empty]
        rfl
  have q := all y.val
  rw [fixedMass P hs _ fix,comp,z,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at q
  apply Subtype.ext
  change y.val = 0
  by_contra no
  exact (not_le.mpr (mul_lt_mul_of_pos_right less (sq_pos_of_pos (norm_pos_iff.mpr no)))) q

/-- The exceptional directions may change at every scale. -/
def LossReturns (d t : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∃ F : H.carrier →L[ℂ] (Fin n → ℂ),
    ∀ x ∈ T.fields.domain, observed T.energyMomentum x t - observed T.energyMomentum x (2*t)
      ≤ Real.exp (-t*d)*(observed T.energyMomentum x 0-observed T.energyMomentum x t)
         + (ε * ‖x‖^2 + ‖F x‖^2)

theorem boundedBelow {a b d t : ℝ} (ha : 0 < a) (hc : b < d) (ht : 0 < t) :
    ∃ c > 0, ∀ k ∈ band a b, c ≤ mark d t k := by
  have f : 0 < 1 - Real.exp (-t*a) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have g : 0 < Real.exp (-t*b) - Real.exp (-t*d) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  refine ⟨_,mul_pos f g,?_⟩
  rintro k ⟨lo,hi⟩
  unfold mark decay
  rw [max_eq_left (ha.trans lo).le]
  have u : Real.exp (-t * time k) ≤ Real.exp (-t*a) := Real.exp_le_exp.mpr (by nlinarith)
  have v : Real.exp (-t*b) ≤ Real.exp (-t * time k) := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul (by linarith) (by linarith) g.le (by linarith)

theorem finiteLossCriterion (hw : T.Axioms) {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    MassGap T d ↔ LossReturns T d t := by
  constructor
  · intro gap ε hε
    refine ⟨0,0,?_⟩
    intro x hx
    exact ((massCriterion T hw hd ht).mp gap x hx).trans (le_add_of_nonneg_right
      (add_nonneg (mul_nonneg hε.le (sq_nonneg _)) (sq_nonneg _)))
  · intro loss
    apply (invariantCriterion T hw.w0 hd).mpr
    by_contra no
    obtain ⟨v,x,hx,hp,hb⟩ := findPoint T no
    obtain ⟨b,lo,hi⟩ := exists_between hb
    obtain ⟨c,hc,lower⟩ := boundedBelow hp hi ht
    obtain ⟨n,F,test⟩ := loss (c/2) (half_pos hc)
    have cont : Continuous (mark d t) :=
      (continuous_const.sub (decayContinuous t)).mul
        ((decayContinuous t).sub continuous_const)
    apply infiniteSlice T hw.w0 hx hp le_rfl lo
    apply finiteSliceOfLoss T cont (fun k => (markBounds hd ht k).1)
      (fun k => (markBounds hd ht k).2) lower (half_lt_self hc) F _ hw.w1.domain.denseDomain
    intro y hy
    rw [observedDifference _ _ _ _ ht]
    exact sub_le_iff_le_add'.mpr (test y hy)

#print axioms fixedMass
#print axioms finiteSliceOfLoss
#print axioms boundedBelow
#print axioms finiteLossCriterion
end ColdTrace
end
