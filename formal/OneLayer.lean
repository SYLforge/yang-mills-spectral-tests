import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A weighted two-variable estimate, a product of layer maps,
finite kernel domination and a plaquette derivative comparison. -/
set_option autoImplicit false
open Finset
namespace OneLayer

variable {I J : Type}

theorem negativePair (a b x y c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) :
    (a^2+b^2)*c*x*y ≤ c*((a/b+b/a)/2)*(a^2*x^2+b^2*y^2) := by
  have pos : 0 ≤ c*(a^2+b^2)*(a*x-b*y)^2 := by positivity
  field_simp
  nlinarith

theorem gapThreshold (c q x : ℝ) (hc : 0 < c) (he : 2*c*(x+q) = 1)
    (m : ℝ) (hm : m < x) :
    0 < 1-c*(2*q+2*m) := by
  nlinarith [mul_pos hc (sub_pos.mpr hm)]

theorem energyCost (s k v u : ℝ) (hs : 0 ≤ s) (hk : 0 < k)
    (hu : 0 ≤ u) (h : k*s^2 ≤ s*u) (hv : v ≤ s) :
    k*v ≤ u := by
  by_cases h0 : s = 0
  · subst s
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hk.le hv) hu
  have ht := lt_of_le_of_ne hs (Ne.symm h0)
  have le : k*s ≤ u := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith
  exact (mul_le_mul_of_nonneg_left hv hk.le).trans le

theorem hilbertSchmidt (s : Finset I) (t : Finset J)
    (m : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (r d : ℝ)
    (hx : ∑ i ∈ s, (x i)^2=d) (hy : ∑ j ∈ t, (y j)^2=d)
    (h : ∀ i ∈ s, ∀ j ∈ t, (m i j)^2 ≤ (r*x i*y j)^2) :
    (∑ i ∈ s, ∑ j ∈ t, (m i j)^2) ≤ (r*d)^2 := by
  refine le_trans (sum_le_sum fun i hi => sum_le_sum fun j hj => h i hi j hj) ?_
  simp only [mul_pow, ← mul_sum, ← sum_mul, hx,hy]
  exact le_of_eq (by ring)

-- The rightmost map in a list acts first.
theorem transport {E : Type} [SeminormedAddCommGroup E]
    (F : I → E → E) (r : ℝ) (hr : 0 ≤ r)
    (hf : ∀ i x, ‖F i x‖ ≤ r*‖x‖) (v : E) (w : List I) :
    ‖w.foldr F v‖ ≤ r^w.length * ‖v‖ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.foldr_cons,List.length_cons]
    exact (hf a _).trans ((mul_le_mul_of_nonneg_left ih hr).trans_eq
      (by rw [pow_succ]; ring))

-- Apply the bound to each cyclic trace integrand before summing.
theorem traceProduct (s : Finset I) (t : Finset J)
    (f g : I → J → ℝ) (r : ℝ)
    (h : ∀ i ∈ s, ∀ j ∈ t, |f i j| ≤ r*g i j) :
    |∑ i ∈ s, ∏ j ∈ t, f i j| ≤ r^t.card * ∑ i ∈ s, ∏ j ∈ t, g i j := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [← Finset.prod_const,mul_comm,← Finset.prod_mul_distrib,Finset.abs_prod]
  exact prod_le_prod (fun _ _ => abs_nonneg _) (fun j hj => (h i hi j hj).trans_eq (mul_comm _ _))

theorem twistLoss (s : Finset I) (w f : I → ℝ) (x r : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : ∑ i ∈ s, w i = 1)
    (h : ∀ i ∈ s, |x-f i| ≤ r) : |x-∑ i ∈ s, w i*f i| ≤ r := by
  have he : x-(∑ i ∈ s, w i*f i) = ∑ i ∈ s, w i*(x-f i) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hn,one_mul]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, w i*r := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)
    _ = r := by rw [← sum_mul,hn,one_mul]

theorem derivativeSign (b g p q : ℝ) (hb : 0 < b) (hg : b*g ≤ 1)
    (hp : 0 ≤ p) (hq : p ≤ b*q) : g*p ≤ q := by
  apply le_of_mul_le_mul_left _ hb
  nlinarith [mul_le_mul_of_nonneg_right hg hp]

theorem cases :
    2*(31/250:ℝ)*(63/31+2)=1 ∧ 2*(507/4000:ℝ)*(986/507+2)=1 ∧
    2*(1/8:ℝ)*(2+2)=1 := by norm_num

#print axioms negativePair
#print axioms gapThreshold
#print axioms energyCost
#print axioms hilbertSchmidt
#print axioms transport
#print axioms traceProduct
#print axioms twistLoss
#print axioms derivativeSign
#print axioms cases
end OneLayer
