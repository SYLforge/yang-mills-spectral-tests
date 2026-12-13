import OAI.Analysis.Triangular.Energy.Gaussian

/-!
A comparison for normalized positive measures after removing equal
masses at the origin. The hypotheses include the Fourier identity,
not the Gaussian comparison. No Landau projection is assumed here.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory OAI OAI.AtomicTriangular
open scoped ENNReal SchwartzMap

namespace MagneticShell

structure SpectralPair (p q : Measure Plane) (m : ℝ) : Prop where
  nonnegative : 0 ≤ m
  primal : ∀ f : 𝓢(Plane,ℝ), Integrable f p
  dual : ∀ f : 𝓢(Plane,ℝ), Integrable f q
  transfer : ∀ f g : 𝓢(Plane,ℝ), (∀ x, realFourier f x=(g x : ℂ)) →
    (∫ x, f x ∂p)+m*f 0 = (∫ x, g x ∂q)+m*g 0

variable {p q : Measure Plane} {m : ℝ}

theorem gaussianBound (hp : SpectralPair p q m) (α : ℝ) (ha : 0<α) :
    ENNReal.ofReal m * latticeEnergy (gaussPot α) ≤
      ENNReal.ofReal (∫ x, gaussian α x ∂p) := by
  let c := gaussianPair α ha
  have hi : Integrable (gaussian α) p := by
    rw [←gaussianSchwartz_coe α ha]
    exact hp.primal _
  have hm := integral_mono (hp.primal c.first) hi c.minorant
  have hn : 0 ≤ ∫ x, c.second x ∂q := integral_nonneg c.positive
  have ht := hp.transfer c.first c.second c.fourier_first
  have hs : latticeEnergy (gaussPot α)=ENNReal.ofReal (c.second 0-c.first 0) :=
    c.sharp_value (gaussianPair_poisson α ha)
  rw [hs,← ENNReal.ofReal_mul hp.nonnegative]
  apply ENNReal.ofReal_le_ofReal
  linarith

abbrev Site := {v : ℤ × ℤ // v≠0}

def six : Finset Site :=
  {⟨(1,0),by decide⟩,⟨(0,1),by decide⟩,⟨(1,-1),by decide⟩,
   ⟨(-1,0),by decide⟩,⟨(0,-1),by decide⟩,⟨(-1,1),by decide⟩}

theorem sixNorm (z : Site) (hz : z ∈ six) :
    ‖TriangularUniversal.triangularPoint z.val‖^2 = 1/b := by
  rw [←triangularPoint_eq_support]
  apply (eq_div_iff b_pos.ne').mpr
  rw [mul_comm]
  have h := triangularPoint_norm_sq z.val.1 z.val.2
  change b * ‖triangularPoint z.val‖ ^ 2 = _ at h
  rw [h]
  simp only [six,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem shortestShell (α : ℝ) :
    6*ENNReal.ofReal (Real.exp (-Real.pi*α*(1/b))) ≤
       latticeEnergy (gaussPot α) := by
  rw [latticeEnergy_eq_support,TriangularUniversal.latticeEnergy_nonzero_index]
  let F := fun x : Site =>
    ENNReal.ofReal (gaussPot α (‖TriangularUniversal.triangularPoint x.val‖^2))
  have he : ∑ x ∈ six, F x = ∑ _x ∈ six,
      ENNReal.ofReal (Real.exp (-Real.pi*α*(1/b))) := by
    apply Finset.sum_congr rfl
    intro z hz
    simp only [F,gaussPot,sixNorm z hz]
  have hh : six.card=6 := by decide
  rw [Finset.sum_const,hh,nsmul_eq_mul,Nat.cast_ofNat] at he
  rw [←he]
  exact ENNReal.sum_le_tsum six

theorem shellBound (hp : SpectralPair p q m) (α : ℝ) (ha : 0<α) :
    ENNReal.ofReal m * (6*ENNReal.ofReal (Real.exp (-Real.pi*α*(1/b)))) ≤
       ENNReal.ofReal (∫ x, gaussian α x ∂p) :=
  (mul_le_mul_right (shortestShell α) _).trans (gaussianBound hp α ha)

end MagneticShell

#print axioms MagneticShell.gaussianBound
#print axioms MagneticShell.sixNorm
#print axioms MagneticShell.shortestShell
#print axioms MagneticShell.shellBound
