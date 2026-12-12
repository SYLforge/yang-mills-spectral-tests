import YM.Extraction.Held
import YangMills.WilsonProof.WilsonBridge

/-!
  One use of the centered estimates in the Wilson history. The set
  of grid positions is allowed to depend on both regulator indices.
  No assertion about the existence of a chosen history is used here.
-/

set_option autoImplicit false
open Filter YM YM.Lattice YM.Extraction
open scoped Topology

namespace ColdTrace

variable {G : Gauge} (C : Family G) (f : Extraction.Order)

theorem allSeparated (h : C.Makes) (w : Wcmain C)
    {n : ℕ} (labels : Fin n → C.book.Token) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ f.late (fun N p =>
      ∀ u : Fin n → Cover,
        Gaps.someFine C.S p r (tag (C.S.a N) u) →
        ‖lifted C N p labels u‖ ≤ M) := by
  have he : CenteredBook C f := CenterPort.book C f (Wcmain.projects C f h w)
  obtain ⟨m, hm⟩ := (C.S.shrinks.eventually (gt_mem_nhds hr)).exists
  have shrink : Tendsto (fun k => (n:ℝ)*(2*(3*C.S.a k))) atTop (𝓝 0) := by
    simpa using (C.S.shrinks.const_mul (3:ℝ) |>.const_mul (2:ℝ) |>.const_mul (n:ℝ))
  have room := shrink.eventually (gt_mem_nhds (C.S.a_pos m))
  have seq := (Around.image_ labels he).2
  obtain ⟨k, ⟨M, hM, budget⟩, mk, size⟩ :=
    (seq.and ((eventually_ge_atTop m).and room)).exists
  refine ⟨M^n, pow_nonneg hM n, ?_⟩
  unfold Extraction.Order.late at budget ⊢
  refine budget.mono ?_
  intro i hi
  refine hi.mono ?_
  intros j hj u hu
  exact Around.fits_budget h labels
    {x | Gaps.someFine C.S (f.per i) r x} r (fun _ hx => hx)
    M hm mk size hj u hu

#print axioms allSeparated

theorem finiteMoments {g : YangMills.GaugeGroup}
    (L : YM.Family g.core) (h : L.Makes) (w : Wcmain L)
    {n : ℕ} (labels : Fin n → L.book.Token) {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, 0 ≤ M ∧ f.late (fun N p =>
      ∀ u : Fin n → Cover,
        Gaps.someFine L.S p r (tag (L.S.a N) u) →
        ‖(YangMills.wilsonFamily L).finiteMoment N p labels
          (wrap (L.side N p) ∘ u)‖ ≤ M) := by
  simp only [YangMills.moment_eq]
  exact allSeparated L f h w labels hr

#print axioms finiteMoments

open YM.Cells

-- A single base M for all arities on one fixed subgrid. A label may
-- occur at arbitrarily many distinct cell addresses.
theorem subgrid {g : YangMills.GaugeGroup}
    (L : YM.Family g.core) (h : L.Makes) (w : Wcmain L)
    {d : ℕ} (book : Fin d → L.book.Token) :
    ∀ᶠ m : ℕ in atTop, ∃ M : ℝ, 0 ≤ M ∧ f.late (fun N p =>
      ∃ e : m ≤ N, ∀ n : ℕ, ∀ tagOf : Fin n → Fin d,
      ∀ c : Fin n → Site (L.side m p), Function.Injective c →
        ‖(YangMills.wilsonFamily L).finiteMoment N p (book ∘ tagOf)
          ((L.S.toDepth e p).embed ∘ c)‖ ≤ M^n) := by
  classical
  have he : CenteredBook L f := CenterPort.book L f (Wcmain.projects L f h w)
  refine (Around.image_ book he).2.mono ?_
  rintro m ⟨M,hM,H⟩
  refine ⟨M,hM,?_⟩
  unfold Extraction.Order.late at H ⊢
  refine H.mono (fun i hi => hi.mono ?_)
  intro j hj
  obtain ⟨e,paid⟩ := hj
  refine ⟨e,?_⟩
  intro n tagOf c hc
  let N := f.mesh j
  let p := f.per i
  let T := center L.S p e 0
  let b (a : Fin n) := Spin.way T (c a)
  let l (a : Fin n) := Spin.token L.book (book (tagOf a)) ((b a).1⁻¹,(b a).2)
  let v (a : Fin n) := L.seen (N:=N) (p:=p) (l a) 0
  have receipt (a : Fin n) : centeredBudget L (l a) M m N p :=
    (paid (tagOf a) ((b a).1⁻¹,(b a).2)).1
  have interior (a : Fin n) : Interior (T.chamber 0) (v a) :=
    ((receipt a).choose_spec.2 0).1
  have price (a : Fin n) : T.rootTest (L.beta N p) (v a) ≤ M :=
    ((receipt a).choose_spec.2 0).2
  have copied (a : Fin n) :
      T.copy (c a) (v a) = L.seen (book (tagOf a)) ((L.S.toDepth e p).embed (c a)) := by
    rw [Spin.uses h T (c a) 0 (l a) (receipt a).choose_spec.1]
    have back : Spin.token L.book (l a) (Spin.way T (c a)) = book (tagOf a) :=
      Spin.isotropy L.book (book (tagOf a)) (b a)
    have loc : T.copyMap (c a) 0 = (L.S.toDepth e p).embed (c a) :=
      (copy_home L.S e (p:=p) 0 (c a)).trans (zero_add _)
    rw [back,loc]
  have cap := (T.planted (seamless h N p) c hc v interior).trans
    (Finset.prod_le_prod (fun a _ => T.root_nonneg _ (v a)) (fun a _ => price a))
  simp_rw [copied, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at cap
  rw [YangMills.moment_eq]
  exact cap

#print axioms subgrid
end ColdTrace
