import Lean_Code.Proofs.Family.BeltRead

/-! R2 §8, lines 1865–1888. The sum of the unsigned displacements for
the independent angular flows equals a full turn of the actual edge. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower
open CFMP7 CFMP7.Ball CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing CFMP7.Combinatorics.StepTower
open CFMPA.Quant.Axis CFMPA.Descent.Actual CFMP7.Winding Real
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}
    (w : Tower Q) (seven : Seven P) (rel : Relabel P (Glue.pairing Q))
    {n : ↥(Labels rel w.componentRoot) → V4} {t : Members Q w.componentRoot → Tile n}
    (labels : ∀ u, (t u).label = label rel u)
    {x y : (w.stage 0).V} (star : SeedStar.Single (w.stage 0).ball x y)
    {d : ℕ} (r : Belt (w.stage 0).ball x y d)
include labels star

theorem belt_turns (hd : d = valence (w.stage 0).ball x y)
    (p : Poles n ((w.address seven rel).code 0 y) ((w.address seven rel).code 0 x))
    (hn : WallNormals n) {L : Spec.Edge P → ℝ} (g : Geometry P L)
    (reads : ∀ j i, Frame.slots (t j).A i = Real.cosh (L (read P (base j,i)))) :
    ∑ i : Fin d, p.turn ((w.address seven rel).code 0 (r.p (nxt d i.val)))
      ((w.address seven rel).code 0 (r.p i.val)) = 2*π := by
  let src := w.stage 0
  obtain ⟨c⟩ := r.circuit src.ok src.long star
  let v (i : Fin d) : Idx → src.V := (c.start i).order ∘ Equiv.swap 0 1
  have v0 (i) : v i 0 = y := c.side i true
  have v1 (i) : v i 1 = x := c.side i false
  have v2 (i) : v i 2 = r.p (nxt d i.val) := c.first i
  have v3 (i) : v i 3 = r.p i.val := c.last i
  have pick (i : Fin d) : ∃ u : src.Cell, Set.range u.val = {x,y,r.p i.val,r.p (nxt d i.val)} := by
    obtain ⟨b,hb,he⟩ := r.belt i i.isLt
    exact ⟨⟨b,hb⟩,he⟩
  choose u supp using pick
  have mem (i j) : v i j ∈ Set.range (u i).val := by
    rw [supp]
    fin_cases j <;> simp [v0,v1,v2,v3]
  let q (i) := w.chamber seven rel 0 (u i)
  let m := Component.mark Q
  let τ (i) := rel.σ (base (q i))
  let s (i) := (τ i).symm ∘ src.num (u i) ∘ v i
  have hi (i) : Function.Injective (s i) := by
    intro a b h
    apply (c.start i).order_inj.comp (Equiv.swap (0:Idx) 1).injective
    exact src.paint.inj _ (u i).property (mem i a) (mem i b) ((τ i).symm.injective h)
  let σ (i) := Equiv.ofBijective (s i) (Finite.injective_iff_bijective.mp (hi i))
  have eq (i j) : τ i (σ i j) = src.num (u i) (v i j) := (τ i).apply_symm_apply _
  have label_eq (i j) : (t (q i)).label (σ i j) = (w.address seven rel).code 0 (v i j) := by
    rw [labels]
    apply Subtype.ext
    change vertexOf _ (src.tag (u i)) (τ i (σ i j)) = src.liftVertex (v i j)
    rw [eq,← Stage.liftVertex_verts,Stage.verts_num _ _ (mem _ _)]
  let k (i) := Glue.index (σ i 0) (σ i 1)
  obtain ⟨axis,hv,he⟩ := src.valid x y star.axis
  have e (i) : m.slot rel (src.tag (u i)) (k i) = axis := by
    unfold k
    rw [Marking.slot,rel.slot_index _ _ _ ((σ i).injective.ne (by decide))]
    change Glue.lookup (Flags.edge (restricted Q)) (src.tag (u i)) (τ i (σ i 0)) (τ i (σ i 1)) = _
    rw [eq,eq,v0,v1,Glue.lookup_symm]
    exact he _ (u i).property (star.cover _ (u i).property)
  refine Eq.trans ?_ (slot_sum seven rel u (distinct_cells r u supp) k axis (hd.trans hv) e g)
  apply Finset.sum_congr rfl
  intro i _
  have h := single_turn p hn (t (q i)) (σ i) (by rw [label_eq,v0]) (by rw [label_eq,v1])
  rw [label_eq,label_eq,v2,v3] at h
  exact h.trans (Sharp.slot_read g.2.1.pos (base (q i)) (reads (q i)) (σ i))

end CFMPA.Quant.Physical.Tower
