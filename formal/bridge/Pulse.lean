import FiniteLoss
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A universal fixed-error test at one physical time.
The two roots of x(1-x) = 3/16 are 1/4 and 3/4. Boosts bypass
the otherwise undetectable tail at x close to one. -/

open YangMills MeasureTheory Filter
open scoped InnerProductSpace Topology

set_option autoImplicit false
noncomputable section
namespace ColdTrace

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)

def pulse (t : ℝ) (k : Spacetime) : ℝ := decay t k * (1 - decay t k)

theorem pulseContinuous (t : ℝ) : Continuous (pulse t) :=
  (decayContinuous t).mul (continuous_const.sub (decayContinuous t))

theorem pulseBounds {t : ℝ} (ht : 0 < t) (k : Spacetime) :
    0 ≤ pulse t k ∧ pulse t k ≤ 1 := by
  obtain ⟨lo,hi⟩ := decayBounds ht.le k
  unfold pulse
  constructor
  · exact mul_nonneg lo.le (sub_nonneg.mpr hi)
  · nlinarith [sq_nonneg (decay t k)]

theorem pulseDifference (P : EnergyMomentumMeasure H) (x : H.carrier)
    {t : ℝ} (ht : 0 < t) :
    (∫ k, pulse t k ∂P.diagonal x) = observed P x t - observed P x (2*t) := by
  have ok (s : ℝ) (hs : 0 ≤ s) : Integrable (decay s) (P.diagonal x) := by
    refine Integrable.of_bound (decayContinuous s).aestronglyMeasurable 1 ?_
    filter_upwards with k
    obtain ⟨a,b⟩ := decayBounds hs k
    rw [Real.norm_eq_abs,abs_of_pos a]
    exact b
  have e : pulse t = fun k => decay t k - decay (2*t) k := by
    funext k
    have h : decay (2*t) k = decay t k * decay t k := by
      unfold decay
      rw [← Real.exp_add]
      congr 1
      ring
    unfold pulse
    rw [h]
    ring
  rw [e,integral_sub (ok t ht.le) (ok (2*t) (by positivity))]
  rfl

def PulseTest (t η : ℝ) : Prop :=
  ∃ n : ℕ, ∃ F : H.carrier →L[ℂ] (Fin n → ℂ),
    ∀ x ∈ T.fields.domain,
      observed T.energyMomentum x t - observed T.energyMomentum x (2*t) ≤
      η * ‖x‖^2 + ‖F x‖^2

theorem pulseOfGap (hw : T.W0) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (horizon : Real.exp (-t*d) < 1/2) (h : MassGap T d) (x : H.carrier) :
    observed T.energyMomentum x t - observed T.energyMomentum x (2*t) ≤
      (Real.exp (-t*d) * (1-Real.exp (-t*d))) * ‖x‖^2 := by
  let P := T.energyMomentum
  let r := Real.exp (-t*d)
  have hr : 0 < r := Real.exp_pos _
  have hs : r < 1/2 := horizon
  have ae : ∀ᵐ k ∂P.diagonal x, ¬ (0 < time k ∧ time k < d) := by
    rw [ae_iff]
    simp only [not_not]
    rw [diagonalZero P (Orbit.timeOpen d).measurableSet,
      show P.projection {k | 0 < time k ∧ time k < d} = 0 from
        (invariantCriterion T hw hd).mp h]
    rfl
  have bound : ∀ᵐ k ∂P.diagonal x, pulse t k ≤ r*(1-r) := by
    filter_upwards [ae] with k hk
    by_cases z : 0 < time k
    · have u : d ≤ time k := not_lt.mp (fun v => hk ⟨z,v⟩)
      have v : decay t k ≤ r := by
        unfold decay r
        rw [max_eq_left z.le,Real.exp_le_exp]
        nlinarith
      unfold pulse
      nlinarith [mul_nonneg (sub_nonneg.mpr v)
        (show 0 ≤ 1-r-decay t k by linarith)]
    · simp only [pulse,decay,max_eq_right (not_lt.mp z),mul_zero,
        Real.exp_zero,sub_self]
      nlinarith
  have hi : Integrable (pulse t) (P.diagonal x) := by
    refine Integrable.of_bound (pulseContinuous t).aestronglyMeasurable 1 ?_
    filter_upwards with k
    rw [Real.norm_eq_abs,abs_of_nonneg (pulseBounds ht k).1]
    exact (pulseBounds ht k).2
  have le := integral_mono_ae hi (integrable_const (r*(1-r))) bound
  rw [integral_const,smul_eq_mul,fixedMass P MeasurableSet.univ x
       (by rw [P.univ]; rfl),mul_comm _ (r*(1-r)),pulseDifference P x ht] at le
  exact le

theorem pulseIncreasing {x y : ℝ} (h : x < y) (b : y < 1/2) :
    x * (1-x) < y * (1-y) := by
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1-x-y by linarith)]

theorem pulseCriterion (hw : T.Axioms) {d t : ℝ} (hd : 0 < d) (ht : 0 < t)
    (horizon : Real.exp (-t*d) < 1/2) :
    MassGap T d ↔ PulseTest T t (Real.exp (-t*d) * (1-Real.exp (-t*d))) := by
  constructor
  · intro h
    refine ⟨0,0,fun x _ => ?_⟩
    exact (pulseOfGap T hw.w0 hd ht horizon h x).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rintro ⟨n,F,test⟩
    apply (invariantCriterion T hw.w0 hd).mpr
    by_contra no
    obtain ⟨v,x,hx,hp,hb⟩ := findPoint T no
    let a₀ := Real.log 2 / t
    have ha₀ : a₀ < d := by
      have el : Real.exp (-t*d) < Real.exp (-Real.log 2) := by
        rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),← one_div]
        exact horizon
      rw [Real.exp_lt_exp] at el
      exact (div_lt_iff₀ ht).mpr (by linarith)
    obtain ⟨a,ha,ad⟩ := exists_between (max_lt hb ha₀)
    obtain ⟨xa,sa⟩ := max_lt_iff.mp ha
    obtain ⟨b,ab,bd⟩ := exists_between ad
    have fa : Real.exp (-t*a) < 1/2 := by
      have e := (div_lt_iff₀ ht).mp sa
      have q : Real.exp (-t*a) < Real.exp (-Real.log 2) :=
        Real.exp_lt_exp.mpr (by linarith)
      rwa [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2),← one_div] at q
    have down {u w : ℝ} (h : u < w) : Real.exp (-t*w) < Real.exp (-t*u) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have lower (k : Spacetime) (h : k ∈ band a b) :
        Real.exp (-t*b) * (1-Real.exp (-t*b)) ≤ pulse t k := by
      unfold pulse decay
      rw [max_eq_left ((hp.trans xa).trans h.1).le]
      exact (pulseIncreasing (down h.2) ((down h.1).trans fa)).le
    apply infiniteSlice T hw.w0 hx hp xa.le ab
    apply finiteSliceOfLoss T (pulseContinuous t)
      (fun k => (show (-1:ℝ) ≤ 0 by norm_num).trans (pulseBounds ht k).1)
      (fun k => (pulseBounds ht k).2) lower
      (pulseIncreasing (down bd) ((down ab).trans fa)) F _ hw.w1.domain.denseDomain
    intro y hy
    rw [pulseDifference _ _ ht]
    exact test y hy

theorem threeSixteenths (hw : T.Axioms) {t : ℝ} (ht : 0 < t) :
    MassGap T (Real.log 4 / t) ↔ PulseTest T t (3/16) := by
  have log : 0 < Real.log 4 / t := div_pos (Real.log_pos (by norm_num)) ht
  have eq : Real.exp (-t*(Real.log 4/t)) = 1/4 := by
    rw [neg_mul,mul_div_cancel₀ _ ht.ne',Real.exp_neg,
        Real.exp_log (by norm_num : (0:ℝ)<4),one_div]
  have h := pulseCriterion T hw log ht (by rw [eq]; norm_num)
  rw [eq,show 1/4*((1:ℝ)-1/4)=3/16 by norm_num] at h
  exact h

#print axioms pulseContinuous
#print axioms pulseBounds
#print axioms pulseDifference
#print axioms pulseOfGap
#print axioms pulseIncreasing
#print axioms pulseCriterion
#print axioms threeSixteenths
end ColdTrace
end
