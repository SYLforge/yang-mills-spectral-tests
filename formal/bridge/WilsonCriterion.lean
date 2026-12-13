import JointGrid
import Pulse
import AllEarly

/-! Add tests on the selected Wightman theory and every reconstructed phase
to the fixed-grid estimate. There is no assertion of success at positive mass. -/
set_option autoImplicit false
open YangMills YangMills.Wilson

namespace ColdTrace

def SpectralCriterion {H : HilbertSpace} {L : FieldLabels}
    (A : WightmanTheory H L) : Prop :=
    LinearMap.range (A.energyMomentum.projection {0}).toLinearMap =
      Submodule.span ℂ ({A.fields.vacuum.1} : Set H.carrier) ∧
    (∀ t : ℝ, 0 < t → (MassGap A (Real.log 4 / t) ↔ PulseTest A t (3/16))) ∧
    ∀ d t : ℝ, 0 < d → 0 < t → (MassGap A d ↔ Returns A d t) ∧
      (MassGap A d ↔ LossReturns A d t) ∧
      (MassGap A d ↔ FiniteDimensional ℂ (OpenSpace A d))

theorem ofAxioms {H : HilbertSpace} {L : FieldLabels}
    (A : WightmanTheory H L) (h : A.Axioms) : SpectralCriterion A :=
  ⟨vacuumRay A h, fun _ ht => threeSixteenths A h ht,
    fun _ _ hd ht => ⟨massCriterion A h hd ht,finiteLossCriterion A h hd ht,
    finiteBandCriterion A h.w0 hd⟩⟩

def AllPhaseTests {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C) : Prop :=
  Early T ∧ AllEarly T ∧ SpectralCriterion T.theory ∧ Nonempty (Reconstruction.Phases T) ∧
  ∀ (A : Reconstruction.Phases T) (i : T.Character), SpectralCriterion (A.phaseTheory i).2

theorem onRun {g : GaugeGroup} {B : Maxwell.Reference g} {run : Construction g}
    (h : run.Realizes B) (p : ℕ → ℕ) (hp : StrictMono p) :
    AllPhaseTests (run.refine p hp).hierarchy := by
  obtain ⟨_, D, points, _, limits⟩ := h
  have L := limits p hp
  obtain ⟨_,uv⟩ := L.ultraviolet
  exact ⟨early _ L.trace,allEarly _ L.trace uv.fixedFields.phaseBound,
    ofAxioms _ L.reconstruction.axioms,L.vacuumSectors,
    fun A i => ofAxioms _ (A.source i).axioms⟩

theorem wilsonTests (g : GaugeGroup) (simple : g.IsSimple) :
    ∃ (free : Maxwell.Reference g) (run : Construction g),
    run.Realizes free ∧ FixedGrids run.family ∧
      ∀ p : ℕ → ℕ, ∀ hp : StrictMono p, AllPhaseTests (run.refine p hp).hierarchy := by
  obtain ⟨free,run,h,q⟩ := YangMills.jointExistenceGrids g simple
  exact ⟨free,run,h,q,onRun h⟩

#check wilsonTests
#print axioms ofAxioms
#print axioms onRun
#print axioms wilsonTests
end ColdTrace
