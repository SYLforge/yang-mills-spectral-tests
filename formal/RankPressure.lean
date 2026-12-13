import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter MeasureTheory Finset
open scoped Topology

noncomputable section
set_option autoImplicit false
namespace RankPressure

/-! The extraction of a spectral counting law from convergence of a log
determinant. The spectrum of the finite matrices is an arbitrary sequence
of finite nonnegative lists. This file does not assume Toeplitz structure. -/

def score (t p x : ℝ) := Real.log (1+Real.exp (t*p) * x)
def active (t p x : ℝ) : ℝ := if 1 < Real.exp (t*p) * x then 1 else 0

theorem softLeft {t p h x : ℝ} (ht : 0 < t) (hp : 0 < h) (hx : 0 ≤ x) :
    score t p x - score t (p-h) x ≤ t*h*active t p x + Real.log 2 := by
  have small : 1 ≤ Real.exp (t*h) := Real.one_le_exp_iff.mpr (mul_pos ht hp).le
  have z : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold score active
  split
  · have cmp : 1+Real.exp (t*p)*x ≤ Real.exp (t*h)*(1+Real.exp (t*(p-h))*x) := by
      rw [mul_add,mul_one,← mul_assoc,← Real.exp_add,show t*h+t*(p-h)=t*p by ring]
      linarith
    have a := Real.log_le_log (by positivity) cmp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp] at a
    linarith
  · rename_i q
    have c := Real.log_le_log (by positivity : 0 < 1+Real.exp (t*p)*x)
      (show 1+Real.exp (t*p)*x ≤ 2 by linarith)
    linarith [Real.log_nonneg (show 1 ≤ 1+Real.exp (t*(p-h))*x by
      linarith [mul_nonneg (Real.exp_pos (t*(p-h))).le hx])]

theorem softRight {t p h x : ℝ} (ht : 0 < t) (hp : 0 < h) (hx : 0 ≤ x) :
    t*h*active t p x ≤ score t (p+h) x - score t p x + Real.log 2 := by
  have small : 1 ≤ Real.exp (t*h) := Real.one_le_exp_iff.mpr (mul_pos ht hp).le
  have z : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have e : Real.exp (t*(p+h))*x = Real.exp (t*h)*(Real.exp (t*p)*x) := by
    rw [← mul_assoc,← Real.exp_add]
    ring_nf
  unfold score active
  split
  · rename_i q
    have cmp : Real.exp (t*h)*(1+Real.exp (t*p)*x) ≤ 2*(1+Real.exp (t*(p+h))*x) := by
      rw [e]
      linarith [mul_le_mul_of_nonneg_left q.le (Real.exp_pos (t*h)).le]
    have a := Real.log_le_log (by positivity) cmp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,
      Real.log_mul (by positivity) (by positivity)] at a
    linarith
  · have a := Real.log_le_log (by positivity : 0 < 1+Real.exp (t*p)*x)
      (show 1+Real.exp (t*p)*x ≤ 1+Real.exp (t*(p+h))*x by
        rw [e]
        linarith [mul_le_mul_of_nonneg_right small (mul_nonneg (Real.exp_pos (t*p)).le hx)])
    linarith

def pressure {n : ℕ} (v : Fin n → ℝ) (t p : ℝ) :=
    (∑ i, score t p (v i))/((n:ℝ)*t)
def fraction {n : ℕ} (v : Fin n → ℝ) (t p : ℝ) :=
    (∑ i, active t p (v i))/(n:ℝ)

theorem bounds {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    {t h : ℝ} (ht : 0 < t) (hh : 0 < h) (p : ℝ) :
    pressure v t p - pressure v t (p-h) - Real.log 2/t ≤ h*fraction v t p ∧
    h*fraction v t p ≤ pressure v t (p+h) - pressure v t p + Real.log 2/t := by
  have u := sum_le_sum (s:=univ) (fun i _ => softLeft (p:=p) ht hh (hv i))
  have w := sum_le_sum (s:=univ) (fun i _ => softRight (p:=p) ht hh (hv i))
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum] at u w
  unfold pressure fraction
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

def V (m x : ℝ) := Real.sqrt (m^2+x^2)
def size (m p : ℝ) := min 1 (Real.sqrt (p^2-m^2))
def limit (m p : ℝ) := ∫ x : ℝ in Set.Ioc 0 1, max (p-V m x) 0

theorem sizeContinuous (m : ℝ) : Continuous (size m) :=
  continuous_const.min (Real.continuous_sqrt.comp ((continuous_id.pow 2).sub continuous_const))

theorem threshold {x m p : ℝ} (hp : 0 ≤ p) (hx : x ∈ Set.Ioc (0:ℝ) 1) :
    x ≤ size m p ↔ V m x ≤ p := by
  rw [size,le_min_iff,and_iff_right hx.2]
  have hx0 := hx.1
  unfold V
  rw [Real.sqrt_le_iff]
  constructor
  · intro h
    refine ⟨hp,?_⟩
    have z : (Real.sqrt (p^2-m^2))^2 = max (p^2-m^2) 0 := Real.sq_sqrt'
    rcases le_total 0 (p^2-m^2) with t|t
    · rw [max_eq_left t] at z
      nlinarith
    · rw [max_eq_right t] at z
      nlinarith
  · intro h
    exact Real.le_sqrt_of_sq_le (by linarith [h.2])

theorem spanIntegral (m p h : ℝ) :
    (∫ x : ℝ in Set.Ioc 0 1,
      (Set.Ioc 0 (size m p)).indicator (fun _ => h) x) = h*size m p := by
  have hu : size m p ≤ 1 := min_le_left _ _
  have hl : 0 ≤ size m p := le_min (by norm_num) (Real.sqrt_nonneg _)
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right
    (Set.Ioc_subset_Ioc le_rfl hu),setIntegral_const,Real.volume_real_Ioc,
    sub_zero,max_eq_left hl,smul_eq_mul,mul_comm]

theorem posSlope (m : ℝ) {p h : ℝ} (hp : 0 ≤ p) (hh : 0 < h) :
    h*size m p ≤ limit m (p+h)-limit m p ∧
    limit m (p+h)-limit m p ≤ h*size m (p+h) := by
  have hi (b : ℝ) : IntegrableOn (fun x => max (b-V m x) 0) (Set.Ioc (0:ℝ) 1) := by
    apply Continuous.integrableOn_Ioc
    unfold V
    fun_prop
  have good (b : ℝ) : IntegrableOn ((Set.Ioc 0 (size m b)).indicator (fun _ => h))
      (Set.Ioc 0 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Ioc
  unfold limit
  rw [← integral_sub (hi (p+h)) (hi p)]
  constructor
  · rw [← spanIntegral]
    apply setIntegral_mono_on (good p) ((hi (p+h)).sub (hi p)) measurableSet_Ioc
    intro x hx
    simp only [Pi.sub_apply]
    by_cases q : x ≤ size m p
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 (size m p) from ⟨hx.1,q⟩)]
      have a := (threshold hp hx).mp q
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc 0 (size m p) from fun e => q e.2)]
      exact sub_nonneg.mpr (max_le_max (by linarith) le_rfl)
  · rw [← spanIntegral]
    apply setIntegral_mono_on ((hi (p+h)).sub (hi p)) (good (p+h)) measurableSet_Ioc
    intro x hx
    simp only [Pi.sub_apply]
    by_cases q : x ≤ size m (p+h)
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 (size m (p+h)) from ⟨hx.1,q⟩)]
      have a := (threshold (add_nonneg hp hh.le) hx).mp q
      rw [max_eq_left (by linarith)]
      linarith [le_max_left (p-V m x) 0]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioc 0 (size m (p+h)) from fun e => q e.2)]
      have a := not_le.mp (mt (threshold (add_nonneg hp hh.le) hx).mpr q)
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      linarith

/-- Extract the fraction above exp(-t p) from convergence of normalized
log determinants at the corresponding family of parameters. -/
theorem countLaw {m : ℝ} (d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    (v : (n : ℕ) → Fin (d n) → ℝ) (hv : ∀ n i, 0 ≤ v n i)
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (hlim : ∀ p : ℝ, 0 < p →
      Tendsto (fun n => pressure (v n) (t n) p) atTop (𝓝 (limit m p)))
    {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n => fraction (v n) (t n) p) atTop (𝓝 (size m p)) := by
  have z : Tendsto (fun n => Real.log 2 / t n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have pos := ht.eventually (eventually_gt_atTop 0)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨u,hu,lo,hi⟩ : ∃ u, y < size m u ∧ 0 < u ∧ u < p := by
      have a := ((sizeContinuous m).tendsto p).eventually_const_lt hy
      have b : ∀ᶠ u in 𝓝[<] p, y < size m u ∧ 0 < u ∧ u < p :=
        (eventually_nhdsWithin_of_eventually_nhds a).and
          ((eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hp)).and
             self_mem_nhdsWithin)
      exact b.exists
    let h := p-u
    have hh : 0 < h := sub_pos.mpr hi
    have a := (posSlope m lo.le hh).1
    rw [show u+h=p by unfold h;ring] at a
    have dist : h*y < limit m p - limit m u - 0 := by
      linarith [mul_lt_mul_of_pos_left hu hh]
    have r := (((hlim p hp).sub (hlim u lo)).sub z).eventually_const_lt dist
    filter_upwards [r,pos] with n hn tn
    have b := (bounds (hd n) (v n) (hv n) tn hh p).1
    rw [show p-h=u by unfold h;ring] at b
    exact lt_of_mul_lt_mul_left (hn.trans_le b) hh.le
  · intro y hy
    obtain ⟨u,hu,hi⟩ : ∃ u, size m u < y ∧ p < u := by
      have a := ((sizeContinuous m).tendsto p).eventually_lt_const hy
      have b : ∀ᶠ u in 𝓝[>] p, size m u < y ∧ p < u :=
        (eventually_nhdsWithin_of_eventually_nhds a).and self_mem_nhdsWithin
      exact b.exists
    let h := u-p
    have hh : 0 < h := sub_pos.mpr hi
    have a := (posSlope m hp.le hh).2
    rw [show p+h=u by unfold h;ring] at a
    have dist : limit m u - limit m p + 0 < h*y := by
      linarith [mul_lt_mul_of_pos_left hu hh]
    have r := (((hlim u (hp.trans hi)).sub (hlim p hp)).add z).eventually_lt_const dist
    filter_upwards [r,pos] with n hn tn
    have b := (bounds (hd n) (v n) (hv n) tn hh p).2
    rw [show p+h=u by unfold h;ring] at b
    exact lt_of_mul_lt_mul_left (b.trans_lt hn) hh.le

theorem deficit {m : ℝ} (hm : 0 ≤ m) : size m 1 < 1 ↔ 0 < m := by
  unfold size
  simp only [one_pow,min_lt_iff,lt_self_iff_false,false_or]
  rw [Real.sqrt_lt' (by norm_num : (0:ℝ) < 1)]
  constructor
  · intro h
    by_contra! q
    have a : m = 0 := le_antisymm q hm
    norm_num [a] at h
  · intro h
    nlinarith

theorem calibrated {t n : ℝ} (ht : 1 ≤ t) (hn : 0 < n)
    (he : Real.exp 1 < 3) :
    1/(36*n*t^8) < (1 - (t/(t+1))^7)/(6*t^7 * Real.exp 1 * n) := by
  have pt : 0 < t := by linarith
  have u : 0 < t/(t+1) := by positivity
  have v : t/(t+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have c : (t/(t+1))^7 ≤ t/(t+1) := by
    simpa using pow_le_pow_of_le_one u.le v (show 1 ≤ (7:ℕ) by norm_num)
  have lo : 1/(t+1) ≤ 1-(t/(t+1))^7 := by
    have y : 1/(t+1) + t/(t+1) = 1 := by field_simp; ring
    linarith
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_right lo (by positivity))
  field_simp
  nlinarith [mul_lt_mul_of_pos_left he (show 0 < t+1 by linarith)]

theorem zeroMass : limit 0 1 = 1/2 := by
  have e : (∫ x in Set.Ioc (0:ℝ) 1, x) = 1/2 := by
    rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),integral_id]
    norm_num
  have a : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Set.Ioc 0 1) :=
    continuous_const.integrableOn_Ioc
  have b : IntegrableOn (fun x : ℝ => x) (Set.Ioc 0 1) :=
    continuous_id.integrableOn_Ioc
  have f : limit 0 1 = ∫ x in Set.Ioc (0:ℝ) 1, 1-x := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    simp only [V,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs,abs_of_pos hx.1,
      max_eq_left (sub_nonneg.mpr hx.2)]
  rw [f,integral_sub a b,e,setIntegral_const,Real.volume_real_Ioc]
  norm_num

theorem comparison (m p : ℝ) : limit m p ≤ limit 0 p := by
  have hi (u : ℝ) : IntegrableOn (fun x => max (p-V u x) 0) (Set.Ioc (0:ℝ) 1) := by
    apply Continuous.integrableOn_Ioc
    unfold V
    fun_prop
  apply setIntegral_mono_on (hi m) (hi 0) measurableSet_Ioc
  intro x _
  exact max_le_max (sub_le_sub_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg m])) _) le_rfl

theorem pressureGap {m : ℝ} (hm : 0 ≤ m) : limit m 1 < 1/2 ↔ 0 < m := by
  constructor
  · intro h
    by_contra! no
    rw [le_antisymm no hm,zeroMass] at h
    exact lt_irrefl _ h
  · intro pos
    have a := (deficit hm).mpr pos
    obtain ⟨q,hq,hq'⟩ := exists_between a
    have c : 0 ≤ size m 1 := le_min (by norm_num) (Real.sqrt_nonneg _)
    have q0 := c.trans hq.le
    have left := (posSlope 0 q0 (sub_pos.mpr hq')).1
    have right := (posSlope m q0 (sub_pos.mpr hq')).2
    have z : size 0 q = q := by
      simp [size,Real.sqrt_sq_eq_abs,abs_of_nonneg q0,min_eq_right hq'.le]
    rw [show q+(1-q)=1 by ring,zeroMass,z] at left
    rw [show q+(1-q)=1 by ring] at right
    linarith [comparison m q, mul_lt_mul_of_pos_left hq (sub_pos.mpr hq')]

#print axioms zeroMass
#print axioms comparison
#print axioms pressureGap
#print axioms countLaw
#print axioms deficit
#print axioms calibrated
#print axioms softLeft
#print axioms softRight
#print axioms bounds
#print axioms sizeContinuous
#print axioms threshold
#print axioms spanIntegral
#print axioms posSlope
end RankPressure
end
