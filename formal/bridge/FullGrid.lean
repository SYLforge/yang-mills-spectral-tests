import AllSeparated

/-! A statement on the publicly observable family, with no extraction
indices or hypotheses on an internal choice of table. -/

set_option autoImplicit false
open Filter YM.Lattice
open scoped Topology

namespace ColdTrace

variable {g : YangMills.GaugeGroup}

abbrev torus (C : YangMills.WilsonFamily g) (N p : ℕ) :=
  C.period p * C.denominator N

structure FixedGrids (C : YangMills.WilsonFamily g) : Prop where
  four (p : ℕ) : 4 ∣ (C.period p).val
  nested {m N : ℕ} (h : m ≤ N) (p : ℕ) : Nonempty (Ratio (torus C m p) (torus C N p))
  product {d : ℕ} (list : Fin d → C.Token) :
    ∀ᶠ m : ℕ in atTop, ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ S : Ratio (torus C m p) (torus C N p), ∀ n : ℕ, ∀ v : Fin n → Fin d,
        ∀ c : Fin n → Site (torus C m p), Function.Injective c →
          ‖C.finiteMoment N p (list ∘ v) (S.embed ∘ c)‖ ≤ B^n

theorem grids (C : YM.Family g.core) (h : C.Makes) (w : YM.Extraction.Wcmain C) :
    FixedGrids (YangMills.wilsonFamily C) := by
  constructor
  · exact C.S.period_four
  · exact fun h p => ⟨C.S.toDepth h p⟩
  intro d list
  refine (subgrid YM.Extraction.Order.full C h w list).mono ?_
  intro m hm
  obtain ⟨B,hB,u⟩ := hm
  refine ⟨B,hB,?_⟩
  unfold YM.Extraction.Order.late at u
  refine u.mono (fun p hp => hp.mono ?_)
  rintro N ⟨e,v⟩
  exact ⟨C.S.toDepth e p,v⟩

#print axioms grids
end ColdTrace
