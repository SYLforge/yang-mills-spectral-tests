import YangMills.Wightman
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open YangMills MeasureTheory Filter
open scoped InnerProductSpace

/-! A test of the open positive-energy band of a Wightman theory.
It uses three moments of a single spectral multiplier on the common field
domain. The passage from Euclidean point words is a separate analytic argument. -/

set_option autoImplicit false
noncomputable section

namespace ColdTrace

variable {H : HilbertSpace} {L : FieldLabels}
variable (P : EnergyMomentumMeasure H)

theorem projectedTwice {S : Set Spacetime} (hs : MeasurableSet S) (x : H.carrier) :
    P.projection S (P.projection S x) = P.projection S x := by
  rw [← ContinuousLinearMap.comp_apply, P.intersection hs hs, Set.inter_self]

theorem diagonalZero {S : Set Spacetime} (hs : MeasurableSet S) (x : H.carrier) :
    (P.diagonal x) S = 0 ↔ P.projection S x = 0 := by
  rw [← measureReal_eq_zero_iff, ← Complex.ofReal_eq_zero, P.diagonalIdentity hs]
  have eq := (P.projection S).adjoint_inner_left (P.projection S x) x
  rw [P.selfAdjoint hs, projectedTwice P hs] at eq
  rw [← eq,inner_self_eq_zero]

theorem diagonalContinuous {S : Set Spacetime} (hs : MeasurableSet S) :
    Continuous (fun x : H.carrier => (P.diagonal x).real S) := by
  have e : (fun x : H.carrier => (P.diagonal x).real S) =
      (fun x => (⟪x, P.projection S x⟫_ℂ).re) := by
    funext x
    rw [← P.diagonalIdentity hs]
    rfl
  rw [e]
  exact Complex.continuous_re.comp (continuous_id.inner (P.projection S).continuous)

theorem vanishLevel {f : Spacetime → ℝ} (hf : Continuous f)
    (hl : ∀ k, -1 ≤ f k) (hu : ∀ k, f k ≤ 1)
    (A : Set H.carrier) (ha : Dense A)
    (test : ∀ x ∈ A, (∫ k, f k ∂P.diagonal x) ≤ 0)
    {c : ℝ} (hc : 0 < c) (x : H.carrier) :
    P.diagonal x {k | c ≤ f k} = 0 := by
  let S := {k | c ≤ f k}
  have hs : MeasurableSet S := (isClosed_le continuous_const hf).measurableSet
  have bound (y : H.carrier) (hy : y ∈ A) :
      c * (P.diagonal y).real S ≤ (P.diagonal y).real Sᶜ := by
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
        exact hk
      · simp only [Set.indicator_of_notMem hk,
          Set.indicator_of_mem (show k ∈ Sᶜ from hk),zero_sub]
        exact hl k
    rw [integral_sub ((integrable_const c).indicator hs)
        ((integrable_const (1:ℝ)).indicator hs.compl),
        integral_indicator hs,integral_indicator hs.compl,
        setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_comm _ c] at le
    exact sub_nonpos.mp (le.trans (test y hy))
  have all (y : H.carrier) :
      c * (P.diagonal y).real S ≤ (P.diagonal y).real Sᶜ :=
    closure_minimal (t:={u : H.carrier | c * (P.diagonal u).real S ≤ (P.diagonal u).real Sᶜ})
      (fun y hy => bound y hy) (isClosed_le
       (continuous_const.mul (diagonalContinuous P hs)) (diagonalContinuous P hs.compl)) (ha y)
  let z := P.projection S x
  have cz : (P.diagonal z).real Sᶜ = 0 := by
    rw [measureReal_eq_zero_iff, diagonalZero P hs.compl]
    change P.projection Sᶜ (P.projection S x) = _
    rw [← ContinuousLinearMap.comp_apply, P.intersection hs.compl hs,
      Set.compl_inter_self, P.empty]
    rfl
  have non := all z
  rw [cz] at non
  have small : (P.diagonal z).real S ≤ 0 :=
    nonpos_of_mul_nonpos_right non hc
  have zero : (P.diagonal z).real S = 0 := le_antisymm small measureReal_nonneg
  rw [measureReal_eq_zero_iff,diagonalZero P hs] at zero
  rw [diagonalZero P hs]
  exact (projectedTwice P hs x).symm.trans zero


theorem testBand {f : Spacetime → ℝ} (hf : Continuous f)
    (hl : ∀ k, -1 ≤ f k) (hu : ∀ k, f k ≤ 1)
    (A : Set H.carrier) (ha : Dense A) :
    P.projection {k | 0 < f k} = 0 ↔
    ∀ x ∈ A, (∫ k, f k ∂P.diagonal x) ≤ 0 := by
  have hm : MeasurableSet {k | 0 < f k} := measurableSet_lt measurable_const hf.measurable
  constructor
  · intro h x _
    have hnull : P.diagonal x {k | 0 < f k} = 0 :=
      (diagonalZero P hm x).mpr (by rw [h]; rfl)
    apply integral_nonpos_of_ae
    change ∀ᵐ k ∂P.diagonal x, f k ≤ 0
    rw [ae_iff]
    simpa only [not_le] using hnull
  · intro h
    ext x
    change P.projection {k | 0 < f k} x = 0
    rw [← diagonalZero P hm]
    have e : {k | 0 < f k} ⊆ ⋃ n : ℕ, {k | 1/((n:ℝ)+1) ≤ f k} := by
      intro k hk
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < f k from hk)
      exact Set.mem_iUnion.mpr ⟨n,hn.le⟩
    exact measure_mono_null e (measure_iUnion_null fun n =>
      vanishLevel P hf hl hu A ha h (by positivity) x)

/-- The positive part just makes the integrand bounded off the forward cone. -/
def decay (t : ℝ) (k : Spacetime) : ℝ := Real.exp (-t*max (time k) 0)

theorem decayContinuous (t : ℝ) : Continuous (decay t) := by
  have htime : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  exact Real.continuous_exp.comp (continuous_const.mul (htime.max continuous_const))

theorem decayBounds {t : ℝ} (ht : 0 ≤ t) (k : Spacetime) :
    0 < decay t k ∧ decay t k ≤ 1 := by
  exact ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _))⟩

def mark (d t : ℝ) (k : Spacetime) : ℝ :=
  (1-decay t k)*(decay t k-Real.exp (-t*d))

theorem markSet {d t : ℝ} (ht : 0 < t) :
    {k | 0 < mark d t k} = {k | 0 < time k ∧ time k < d} := by
  ext k
  change 0 < (1-decay t k)*(decay t k-Real.exp (-t*d)) ↔ _
  have a := (decayBounds ht.le k).2
  rw [mul_pos_iff]
  simp only [Set.mem_setOf_eq,sub_pos,sub_neg]
  constructor
  · rintro (⟨p,q⟩|⟨p,_⟩)
    · unfold decay at p q
      rw [Real.exp_lt_one_iff] at p
      rw [Real.exp_lt_exp] at q
      have h : 0 < max (time k) 0 := by
        by_contra! hn
        have z : max (time k) 0 = 0 := le_antisymm hn (le_max_right _ _)
        rw [z,mul_zero] at p
        exact lt_irrefl _ p
      have hb : 0 < time k := by simpa using h
      rw [max_eq_left hb.le] at q
      exact ⟨hb,by nlinarith⟩
    · exact False.elim (not_lt.mpr a p)
  · rintro ⟨p,q⟩
    left
    unfold decay
    rw [max_eq_left p.le,Real.exp_lt_one_iff,Real.exp_lt_exp]
    exact ⟨by nlinarith,by nlinarith⟩

theorem markBounds {d t : ℝ} (hd : 0 < d) (ht : 0 < t) (k : Spacetime) :
    -1 ≤ mark d t k ∧ mark d t k ≤ 1 := by
  have hp := Real.exp_pos (-t*d)
  have hq : Real.exp (-t*d) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  obtain ⟨hx,hy⟩ := decayBounds ht.le k
  unfold mark
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ 1-decay t k by linarith)
      (show 0 ≤ decay t k-Real.exp (-t*d)+1 by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 1-decay t k by linarith)
      (show 0 ≤ 1-(decay t k-Real.exp (-t*d)) by linarith)]

def observed (x : H.carrier) (t : ℝ) : ℝ := ∫ k, decay t k ∂P.diagonal x

theorem observedDifference (x : H.carrier) (d t : ℝ) (ht : 0 < t) :
    (∫ k, mark d t k ∂P.diagonal x) =
       (observed P x t-observed P x (2*t))
          - Real.exp (-t*d)*(observed P x 0-observed P x t) := by
  have ok (s : ℝ) (hs : 0 ≤ s) : Integrable (decay s) (P.diagonal x) := by
    refine Integrable.of_bound (decayContinuous s).aestronglyMeasurable 1 ?_
    filter_upwards with k
    obtain ⟨a,b⟩ := decayBounds hs k
    rw [Real.norm_eq_abs,abs_of_pos a]
    exact b
  have hk (k : Spacetime) : mark d t k = (decay t k - decay (2*t) k) -
      Real.exp (-t*d)*(decay 0 k-decay t k) := by
    have h : decay (2*t) k = decay t k * decay t k := by
      unfold decay
      rw [← Real.exp_add]
      congr 1
      ring
    have z : decay 0 k = 1 := by simp [decay]
    unfold mark
    rw [h,z]
    ring
  simp_rw [hk]
  have hf : Integrable (fun k => decay t k - decay (2*t) k) (P.diagonal x) :=
    (ok t ht.le).sub (ok (2*t) (by positivity))
  have hg : Integrable (fun k => Real.exp (-t*d)*(decay 0 k - decay t k)) (P.diagonal x) :=
    ((ok 0 le_rfl).sub (ok t ht.le)).const_mul _
  rw [integral_sub hf hg,
      integral_sub (ok t ht.le) (ok (2*t) (by positivity)),
      integral_const_mul, integral_sub (ok 0 le_rfl) (ok t ht.le)]
  rfl

/-- Arbitrary dense subsets suffice. -/
theorem threeTimes (A : Set H.carrier) (ha : Dense A)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    P.projection {k | 0 < time k ∧ time k < d} = 0 ↔
    ∀ x ∈ A, observed P x t - observed P x (2*t) ≤
          Real.exp (-t*d)*(observed P x 0-observed P x t) := by
  have hc : Continuous (mark d t) :=
    (continuous_const.sub (decayContinuous t)).mul
      ((decayContinuous t).sub continuous_const)
  have e := testBand P hc (fun k => (markBounds hd ht k).1)
    (fun k => (markBounds hd ht k).2) A ha
  rw [markSet ht] at e
  simp_rw [observedDifference P _ d t ht,sub_nonpos] at e
  exact e

def Gap (T : WightmanTheory H L) (d : ℝ) : Prop :=
  T.energyMomentum.projection {k | 0 < time k ∧ time k < d} = 0

def Returns (T : WightmanTheory H L) (d t : ℝ) : Prop :=
  ∀ x ∈ T.fields.domain, observed T.energyMomentum x t - observed T.energyMomentum x (2*t)
       ≤ Real.exp (-t*d)*(observed T.energyMomentum x 0-observed T.energyMomentum x t)

theorem domainCriterion (T : WightmanTheory H L) (hw : T.Axioms)
    {d t : ℝ} (hd : 0 < d) (ht : 0 < t) : Gap T d ↔ Returns T d t :=
  threeTimes T.energyMomentum _ hw.w1.domain.denseDomain hd ht

#print axioms projectedTwice
#print axioms diagonalZero
#print axioms diagonalContinuous
#print axioms vanishLevel
#print axioms testBand
#print axioms decayContinuous
#print axioms decayBounds
#print axioms markSet
#print axioms markBounds
#print axioms observedDifference
#print axioms threeTimes
#print axioms domainCriterion
end ColdTrace
end
