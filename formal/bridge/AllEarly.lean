import Early
import YangMills.FieldMeasurements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FinCases

open YangMills Filter
open scoped Topology

/-! A uniform short-distance bound over all characters and the unselected
mixture. The subtraction is fixed at the selected vacuum value throughout. -/

set_option autoImplicit false
noncomputable section
namespace ColdTrace

theorem pairScaled (r : ℝ) : r • Hierarchy.timePair 1 = Hierarchy.timePair r := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Hierarchy.timePair,Fin.snoc,Fin.append]
  · change r * (-(1/2)) = -(r/2)
    ring
  · change r * (1/2) = r/2
    ring

theorem pairSeparated : Hierarchy.timePair 1 ∈ YangMills.separated 2 := by
  change Function.Injective (Hierarchy.timePair 1).ofLp
  intro i j h
  have e := congrArg (fun x : Spacetime => x timeAxis) h
  fin_cases i <;> fin_cases j <;> norm_num [Hierarchy.timePair,Fin.snoc,Fin.append,timeAxis] at e ⊢
  · change -(1/2:ℝ) = 1/2 at e
    norm_num at e
  · change (1/2:ℝ) = -(1/2) at e
    norm_num at e

theorem logSmall :
    Tendsto (fun r : ℝ => (Real.log r⁻¹)^2 * (2 * r^(1-(1:ℝ)/2))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1/4)
  have u := (h.pow 2).const_mul 2
  norm_num at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [show 1-(1:ℝ)/2 = 1/4+1/4 by norm_num,Real.rpow_add hr,Real.log_inv]
  ring

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

def pairValue (i : Option T.Character) (r : ℝ) :=
  T.correlation i (fun _ : Fin 2 => ⟨4,T.centeredTrace⟩) (Hierarchy.timePair r)

def phaseTrace (i : Option T.Character) (r : ℝ) := (pairValue T i r).re

theorem switchedTrace (tr : T.TraceTest) (p : FixedFields.PhaseBound T)
    (i : ℝ → Option T.Character) :
    Tendsto (fun t : ℝ => weight t * phaseTrace T (i t) t) (𝓝[>] 0) (𝓝 (amp g)) := by
  have h : Tendsto (fun r : ℝ => weight r •
        (pairValue T (i r) r - T.traceTwo r)) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ logSmall
    have w := p 2 (fun _ => ⟨4,T.centeredTrace⟩) {Hierarchy.timePair 1}
      isCompact_singleton (Set.singleton_subset_iff.mpr pairSeparated) (1/2) (by norm_num)
    filter_upwards [w] with t ht
    have b := ht _ (Set.mem_singleton (Hierarchy.timePair 1)) (i t) (some T.selected)
    rw [pairScaled] at b
    simp only [Fin.sum_univ_two] at b
    change ‖(t^8:ℝ) • (pairValue T (i t) t - T.traceTwo t)‖ ≤ 2 * t^(1-(1:ℝ)/2) at b
    unfold weight
    rw [mul_comm (t^8),mul_smul,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left b (sq_nonneg _)
  have u := h.add tr.shortDistance
  rw [zero_add] at u
  apply ((Complex.continuous_re.tendsto _).comp u).congr'
  filter_upwards with t
  change (weight t • (pairValue T (i t) t - T.traceTwo t) + weight t • T.traceTwo t).re = _
  rw [← smul_add,sub_add_cancel,Complex.smul_re]
  rfl

theorem scaledPhase (tr : T.TraceTest) (p : FixedFields.PhaseBound T)
    (i : ℝ → Option T.Character) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => weight t * phaseTrace T (i t) (a*t)) (𝓝[>] 0) (𝓝 (amp g / a^8)) := by
  let j (x : ℝ) := i (x/a)
  have h := switchedTrace T tr p j
  have e (t : ℝ) : j (a*t) = i t := by unfold j; rw [mul_div_cancel_left₀ _ ha.ne']
  have hlog : Tendsto (fun t : ℝ => Real.log (a*t)⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (shrink ha))
  have u := ((h.comp (shrink ha)).mul ((logQuot ha).pow 2)).div_const (a^8)
  rw [one_pow,mul_one] at u
  apply u.congr'
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with t hn
  change 0 < Real.log (a*t)⁻¹ at hn
  change weight (a*t) * phaseTrace T (j (a*t)) (a*t) * (Real.log t⁻¹ / Real.log (a*t)⁻¹)^2 / a^8 =
    weight t * phaseTrace T (i t) (a*t)
  rw [e]
  have alg (w r y : ℝ) (hw : 0 < w) :
      ((a*t)^8*w^2*y)*(r/w)^2/a^8 = t^8*r^2*y := by
    field_simp
  exact alg _ _ _ hn

theorem phasePositive (tr : T.TraceTest) (p : FixedFields.PhaseBound T)
    (i : ℝ → Option T.Character) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < phaseTrace T (i t) (a*t) := by
  have q : 0 < amp g := tr.amplitudePositive
  filter_upwards [(scaledPhase T tr p i ha).eventually_const_lt
       (div_pos q (pow_pos ha _))] with t h
  have hw : 0 ≤ weight t := by unfold weight; positivity
  exact pos_of_mul_pos_right h hw

theorem phaseRatio (tr : T.TraceTest) (p : FixedFields.PhaseBound T)
    (i : ℝ → Option T.Character) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => phaseTrace T (i t) (b*t) / phaseTrace T (i t) (a*t)) (𝓝[>] 0) (𝓝 ((a/b)^8)) := by
  have q : 0 < amp g := tr.amplitudePositive
  have u := (scaledPhase T tr p i hb).div (scaledPhase T tr p i ha) (div_pos q (pow_pos ha _)).ne'
  rw [show amp g / b^8 / (amp g / a^8) = (a/b)^8 by rw [div_pow]; field_simp] at u
  apply u.congr'
  filter_upwards [(scaledPhase T tr p i ha).eventually_const_lt
       (div_pos q (pow_pos ha _))] with t h
  have nz : weight t ≠ 0 := left_ne_zero_of_mul h.ne'
  exact mul_div_mul_left _ _ nz

def isLarge (t : ℝ) (i : Option T.Character) : Prop :=
  0 < phaseTrace T i (10*t) ∧ 233/1000 * phaseTrace T i (10*t) <
      phaseTrace T i (11*t) - phaseTrace T i (12*t)

theorem phaseLarge (tr : T.TraceTest) (p : FixedFields.PhaseBound T)
    (i : ℝ → Option T.Character) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, isLarge T t (i t) := by
  have a : (0:ℝ)<10 := by norm_num
  have b : (0:ℝ)<11 := by norm_num
  have c : (0:ℝ)<12 := by norm_num
  have u := (phaseRatio T tr p i a b).sub (phaseRatio T tr p i a c)
  have low : (233/1000:ℝ) < (10/11)^8-(10/12)^8 := by norm_num
  filter_upwards [phasePositive T tr p i a,u.eventually_const_lt low] with t ht h
  refine ⟨ht,?_⟩
  rw [← lt_div_iff₀ ht,sub_div]
  exact h

def AllEarly : Prop :=
    (∀ (i : ℝ → Option T.Character) (a b : ℝ), 0 < a → 0 < b →
      Tendsto (fun t : ℝ => phaseTrace T (i t) (b*t) / phaseTrace T (i t) (a*t))
        (𝓝[>] 0) (𝓝 ((a/b)^8))) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : Option T.Character, isLarge T t i

theorem allEarly (tr : T.TraceTest) (p : FixedFields.PhaseBound T) : AllEarly T := by
  classical
  refine ⟨fun i _ _ ha hb => phaseRatio T tr p i ha hb,?_⟩
  have select (t : ℝ) : ∃ i, isLarge T t i → ∀ j, isLarge T t j := by
    by_cases h : ∀ j, isLarge T t j
    · exact ⟨none,fun _ => h⟩
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact ⟨j,fun q => False.elim (hj q)⟩
  choose i u using select
  exact (phaseLarge T tr p i).mono u

#print axioms scaledPhase
#print axioms phasePositive
#print axioms phaseRatio
#print axioms phaseLarge
#print axioms allEarly

#print axioms pairScaled
#print axioms pairSeparated
#print axioms logSmall
#print axioms switchedTrace
end ColdTrace
end
