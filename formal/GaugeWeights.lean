import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite algebra in "Gauge cuts and the SU(2) Wilson measure".
The analytic hypotheses on conditional projections, local symmetries and
maximal correlations are inputs. No finite data tables are imported.
-/
set_option autoImplicit false

open Finset
namespace GaugeWeights

variable {I J : Type*}

-- A pair of one-variable projection lines and their common complement.
-- A and B are the norms of the line components, q is the squared norm
-- of the component in the common range. Losses u,v include q.
theorem pairAssembly (a b A B q s t η r u v : ℝ)
    (hs : 0 ≤ s) (ht : 1 ≤ t)
    (hθ : 2*a*b*t = a^2+b^2) (hη : 0 ≤ η)
    (hh : η*(1-s^2) ≤ 1+s) (hq : 0 ≤ q)
    (hr : q-s*A*B ≤ r)
    (hu : u ≤ q+s^2*A^2) (hv : v ≤ q+s^2*B^2) :
    η*(a^2*u+b^2*v) ≤
       (a^2+b^2)*r + (s*t+η*s^2)*(a^2*(A^2+q)+b^2*(B^2+q)) := by
  have tt : 0 ≤ t := by linarith
  have h1 := mul_le_mul_of_nonneg_left hu (sq_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left hv (sq_nonneg b)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hη
  have h4 := mul_le_mul_of_nonneg_left hr (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have h5 : 0 ≤ 1 + s*t + η*s^2 - η := by
    nlinarith [mul_le_mul_of_nonneg_left ht hs]
  have h6 := mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) hq) h5
  have h7 : 0 ≤ s*t*(a*A-b*B)^2 := by positivity
  have h8 := congrArg (fun x : ℝ => s*A*B*x) hθ
  linarith only [h3,h4,h6,h7,h8]

-- A weighted graph with a nonnegative symmetric adjacency matrix.
-- Diagonal dominance after scaling by u. The variable x is already
-- divided by u, so the statement needs no division or inverses.
theorem diagonalComparison (L : Finset I) (C : I → I → ℝ) (u d x : I → ℝ)
    (hc : ∀ i j, 0 ≤ C i j) (sym : ∀ i j, C i j = C j i)
    (hu : ∀ i, 0 ≤ u i)
    (row : ∀ i ∈ L, ∑ j ∈ L, C i j * u j ≤ d i * u i) :
    ∑ i ∈ L, ∑ j ∈ L, C i j * (u i*x i) * (u j*x j) ≤
       ∑ i ∈ L, d i * (u i*x i)^2 := by
  let p := fun i j => C i j*u i*u j*(x i)^2
  have point : ∀ i j, 2*(C i j*(u i*x i)*(u j*x j)) ≤ p i j + p j i := by
    intro i j
    dsimp [p]
    rw [← sym i j]
    have h := mul_nonneg (mul_nonneg (mul_nonneg (hc i j) (hu i)) (hu j))
      (sq_nonneg (x i-x j))
    linarith only [h]
  have hp : ∑ i ∈ L, ∑ j ∈ L, p i j ≤ ∑ i ∈ L, d i * (u i*x i)^2 := by
    apply sum_le_sum
    intro i hi
    calc
      _ = (∑ j ∈ L, C i j*u j)*(u i*(x i)^2) := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        dsimp [p]
        ring
      _ ≤ d i*u i*(u i*(x i)^2) :=
        mul_le_mul_of_nonneg_right (row i hi) (mul_nonneg (hu i) (sq_nonneg _))
      _ = _ := by ring
  have h := sum_le_sum (s:=L) (fun i _ => sum_le_sum (s:=L) (fun j _ => point i j))
  simp only [sum_add_distrib, ← mul_sum] at h
  have hf : ∑ i ∈ L, ∑ j ∈ L, p j i = ∑ i ∈ L, ∑ j ∈ L, p i j := by rw [sum_comm]
  rw [hf] at h
  linarith only [h,hp]

-- Combining arbitrary overlapping cuts subject to per-link capacities.
theorem combineCuts (L : Finset I) (T : Finset J) (α : J → ℝ)
    (w : J → I → ℝ) (budget loss : I → ℝ) (q : ℝ)
    (ha : ∀ s ∈ T, 0 ≤ α s) (hl : ∀ i ∈ L, 0 ≤ loss i)
    (hcut : ∀ s ∈ T, q ≤ ∑ i ∈ L, w s i * loss i)
    (cap : ∀ i ∈ L, ∑ s ∈ T, α s * w s i ≤ budget i) :
    (∑ s ∈ T, α s)*q ≤ ∑ i ∈ L, budget i*loss i := by
  rw [sum_mul]
  calc
    _ ≤ ∑ s ∈ T, α s*(∑ i ∈ L, w s i*loss i) := by
        exact sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hcut s hs) (ha s hs)
    _ = ∑ i ∈ L, (∑ s ∈ T, α s*w s i)*loss i := by
        simp only [mul_sum,sum_mul,mul_assoc]
        rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (cap i hi) (hl i hi)

-- Sum the pair estimates. The diagonal is included in D with D_ii = H_ii.
-- a is the square of the local exponential weight.
theorem coercive (L : Finset I) (a : I → ℝ) (H D C : I → I → ℝ) (f cost : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hdiag : ∀ i, 0 ≤ H i i)
    (hp : ∀ i j,
        a i * D i j + a j * D j i ≤
        (a i*H i j + a i*H i i*C i j) + (a j*H j i + a j*H j j*C j i))
    (hd : ∀ i ∈ L, (1+f)*H i i ≤ ∑ j ∈ L, D i j)
    (hc : ∀ i ∈ L, ∑ j ∈ L, C i j ≤ cost) :
    (1+f-cost)*(∑ i ∈ L, a i*H i i) ≤
        ∑ i ∈ L, a i*(∑ j ∈ L, H i j) := by
  let p := fun i j => a i*D i j
  let t := fun i j => a i*H i j + a i*H i i*C i j
  have swap (v : I → I → ℝ) :
      ∑ i ∈ L, ∑ j ∈ L, (v i j + v j i) =
      2*(∑ i ∈ L, ∑ j ∈ L, v i j) := by
    simp only [sum_add_distrib,two_mul]
    rw [sum_comm (s:=L) (t:=L) (f:=fun i j => v j i)]
  have full : ∑ i ∈ L, ∑ j ∈ L, (p i j+p j i) ≤
         ∑ i ∈ L, ∑ j ∈ L, (t i j+t j i) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j
  rw [swap,swap] at full
  have mid : ∑ i ∈ L, ∑ j ∈ L, p i j ≤ ∑ i ∈ L, ∑ j ∈ L, t i j := by
    linarith only [full]
  have side : ∑ i ∈ L, (1+f-cost)*(a i*H i i) ≤
       (∑ i ∈ L, ∑ j ∈ L, p i j) - (∑ i ∈ L, ∑ j ∈ L, t i j)
            + (∑ i ∈ L, a i*(∑ j ∈ L, H i j)) := by
    rw [← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    dsimp [p,t]
    simp only [sum_add_distrib,← mul_sum]
    have l := mul_le_mul_of_nonneg_left (hd i hi) (ha i)
    have r := mul_le_mul_of_nonneg_left (hc i hi) (mul_nonneg (ha i) (hdiag i))
    linarith only [l,r]
  rw [← mul_sum] at side
  linarith only [mid,side]

-- Pure Wilson margin at m=2 log(31/30).
noncomputable def excess (z : ℝ) := z^2 + 1/z^2 - 2 + 2*(z+1/z-2)

theorem pureRate :
    let c : ℝ := 507/4000
    let f : ℝ := 806880948203/500000000000
    (1:ℝ)/4000 < 1+f-18*c/(1-c)-c*excess (31/30) := by
  norm_num [excess]

theorem perturbedRate :
    let s : ℝ := 507/4000
    let c : ℝ := 31/250
    let f : ℝ := 806880948203/500000000000
    let R : ℝ := 3/500
    (1:ℝ)/200 < 1+(1-s)/(1-c)*(1-R/(1-6*s))*f-18*c/(1-c)-
      c*excess (11/10)-(1+2*c/(1-c)+R/(1-c))*R := by
  norm_num [excess]

-- Scalar square completion behind the linear-subspace test. Here h is
-- the complementary lower bound, g the linear diagonal and d the cross cost.
theorem linearComplement (h g d x y : ℝ) (hh : 0 < h) (hmargin : d^2 ≤ g*h) :
    2*d*x*y ≤ g*x^2+h*y^2 := by
  have u := mul_le_mul_of_nonneg_right hmargin (sq_nonneg x)
  apply le_of_mul_le_mul_right _ hh
  linarith only [u,sq_nonneg (h*y-d*x)]

theorem scaledMarginal (x r : ℝ) (hx : x ≤ 1) (hr : r ≤ 1) (h0 : 0 ≤ x) :
    x*(1+r) ≤ 1+x^2*r := by
  have hxr : x*r ≤ 1 := le_trans (mul_le_of_le_one_right h0 hr) hx
  linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hxr)]

#print axioms linearComplement
#print axioms scaledMarginal
#print axioms pairAssembly
#print axioms diagonalComparison
#print axioms combineCuts
#print axioms coercive
#print axioms pureRate
#print axioms perturbedRate
end GaugeWeights
