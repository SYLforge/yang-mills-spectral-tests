import YangMills.CorrelationHierarchy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
open YangMills MeasureTheory Filter
open scoped Topology

/-! Short-distance rejection of a one-step test on the selected trace.
The ratio and the strict inequality are about Euclidean point values.
The spectral interpretation of the point vectors is separate. -/

set_option autoImplicit false
noncomputable section
namespace ColdTrace

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

def amp (group : GaugeGroup) := 3 * (Module.finrank ℝ group.lieAlgebra : ℝ) / Real.pi^4
def weight (t : ℝ) := t^8 * (Real.log t⁻¹)^2
def trace (t : ℝ) := (T.traceTwo t).re

theorem shrink {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => a*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    simpa using h.const_mul a
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ha ht

theorem logQuot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.log t⁻¹ / Real.log (a*t)⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => Real.log (a*t)⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (shrink ha))
  have u := (tendsto_const_nhds (x:=(1:ℝ))).add (h.inv_tendsto_atTop.const_mul (Real.log a))
  rw [mul_zero,add_zero] at u
  apply u.congr'
  filter_upwards [self_mem_nhdsWithin, h.eventually (eventually_gt_atTop 0)] with t ht hn
  change 0 < t at ht
  change 0 < Real.log (a*t)⁻¹ at hn
  change 1 + Real.log a * (Real.log (a*t)⁻¹)⁻¹ = _
  have v : Real.log (a*t)⁻¹ = Real.log t⁻¹ - Real.log a := by
    rw [Real.log_inv,Real.log_inv,Real.log_mul ha.ne' ht.ne']
    ring
  rw [eq_div_iff hn.ne',add_mul,one_mul,mul_assoc,inv_mul_cancel₀ hn.ne',mul_one]
  linarith

theorem scaledTrace (tr : T.TraceTest) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => weight t * trace T (a*t)) (𝓝[>] 0) (𝓝 (amp g / a^8)) := by
  have h : Tendsto (fun t : ℝ => weight t * trace T t) (𝓝[>] 0) (𝓝 (amp g)) := by
    simpa only [Function.comp_def,weight,trace,amp,Complex.smul_re,smul_eq_mul,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp tr.shortDistance
  have hlog : Tendsto (fun t : ℝ => Real.log (a*t)⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (shrink ha))
  have u := ((h.comp (shrink ha)).mul ((logQuot ha).pow 2)).div_const (a^8)
  rw [one_pow,mul_one] at u
  apply u.congr'
  filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with t hn
  change 0 < Real.log (a*t)⁻¹ at hn
  change weight (a*t) * trace T (a*t) * (Real.log t⁻¹ / Real.log (a*t)⁻¹)^2 / a^8 =
    weight t * trace T (a*t)
  have alg (w r y : ℝ) (hw : 0 < w) :
      ((a*t)^8*w^2*y)*(r/w)^2/a^8 = t^8*r^2*y := by
    field_simp
  exact alg _ _ _ hn

theorem tracePositive (tr : T.TraceTest) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < trace T (a*t) := by
  have q : 0 < amp g := tr.amplitudePositive
  filter_upwards [(scaledTrace T tr ha).eventually_const_lt
       (div_pos q (pow_pos ha _))] with t h
  have hw : 0 ≤ weight t := by unfold weight; positivity
  exact pos_of_mul_pos_right h hw

theorem traceRatio (tr : T.TraceTest) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ => trace T (b*t) / trace T (a*t)) (𝓝[>] 0) (𝓝 ((a/b)^8)) := by
  have q : 0 < amp g := tr.amplitudePositive
  have u := (scaledTrace T tr hb).div (scaledTrace T tr ha) (div_pos q (pow_pos ha _)).ne'
  rw [show amp g / b^8 / (amp g / a^8) = (a/b)^8 by rw [div_pow]; field_simp] at u
  apply u.congr'
  filter_upwards [(scaledTrace T tr ha).eventually_const_lt
       (div_pos q (pow_pos ha _))] with t h
  have nz : weight t ≠ 0 := left_ne_zero_of_mul h.ne'
  exact mul_div_mul_left _ _ nz

def Early : Prop :=
    (∀ a b : ℝ, 0 < a → 0 < b →
      Tendsto (fun t : ℝ => trace T (b*t) / trace T (a*t)) (𝓝[>] 0) (𝓝 ((a/b)^8))) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < trace T (10*t) ∧
      233/1000 * trace T (10*t) < trace T (11*t) - trace T (12*t)

theorem early (tr : T.TraceTest) : Early T := by
  refine ⟨fun _ _ ha hb => traceRatio T tr ha hb,?_⟩
  have a : (0:ℝ)<10 := by norm_num
  have b : (0:ℝ)<11 := by norm_num
  have c : (0:ℝ)<12 := by norm_num
  have u := (traceRatio T tr a b).sub (traceRatio T tr a c)
  have low : (233/1000:ℝ) < (10/11)^8-(10/12)^8 := by norm_num
  filter_upwards [tracePositive T tr a,u.eventually_const_lt low] with t ht h
  refine ⟨ht,?_⟩
  rw [← lt_div_iff₀ ht,sub_div]
  exact h

#print axioms shrink
#print axioms logQuot
#print axioms scaledTrace
#print axioms tracePositive
#print axioms traceRatio
#print axioms early
end ColdTrace
end
