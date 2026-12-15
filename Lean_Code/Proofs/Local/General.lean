import Lean_Code.Proofs.Local.Rigidity
import Lean_Code.Proofs.Descent.Strict
import Lean_Code.Proofs.Descent.Nearby

/-! R2 §12. Invariance of a finite canonical cellulation under a
homeomorphism. The source and target need not share a labelling type. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Descent.Rigidity.WallStep
open CFMPA.Family Set Filter Topology
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {P : Pairing X} {Q : Pairing Y} {A : X → Realization.Gram}
    {B : Y → Realization.Gram} {c : Compatible P A} {e : Compatible Q B}
    {d : MetricSpace (Glued c)} {d' : MetricSpace (Glued e)}

theorem straighten_any (S : Model c d) (T : Model e d')
    (f : Glued c ≃ₜ Glued e) (g : wallRegion S.n ≃ₜ wallRegion T.n)
    (pg : ∀ a, T.π (g a) = f (S.π a)) :
    ∃ (q : S.I ≃ T.I) (L : V4 ≃ₗ[ℝ] V4), LinearLift g q L := by
  obtain ⟨q,hq⟩ := Review.Walls.permute_all S.hn T.hn g
  obtain ⟨δ,hδ,h⟩ := Deck.uniform S T f g pg 1 one_pos
  obtain ⟨δ',hδ',h'⟩ := Deck.uniform T S f.symm g.symm (fun x => by
    apply f.injective;rw [← pg,g.apply_symm_apply,f.apply_symm_apply]) 1 one_pos
  obtain ⟨F,G,r,hb,hF⟩ := coarse_bridge g (Deck.coarse g hδ h) (Deck.coarse g.symm hδ' h')
  have planes (i) : F '' plane (S.n i) = plane (T.n (q i)) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      let a : wallRegion S.n := ⟨z,S.hn.boundary.2 i hz⟩
      exact (hF a).symm ▸ (hq i a).mp hz
    · intro hx
      let a : wallRegion T.n := ⟨x,T.hn.boundary.2 (q i) hx⟩
      refine ⟨(g.symm a).val,(hq i _).mpr ?_,(hF _).trans (congrArg Subtype.val (g.apply_symm_apply _))⟩
      rwa [g.apply_symm_apply]
  obtain ⟨j,_⟩ := S.surjective (Classical.arbitrary X)
  obtain ⟨l,_⟩ := T.surjective (Classical.arbitrary Y)
  have sw := walls_of_tile S.hn (S.t j)
  have tw := walls_of_tile T.hn (T.t l)
  have tw' : Walls (wallRegion T.n) (T.n ∘ q) := by
    refine ⟨tw.closed,tw.inside,fun i => tw.unit _,?_,
      fun i j h => tw.disjoint (q.injective.ne h),fun i => tw.out _⟩
    rw [tw.boundary]
    exact (q.surjective.iUnion_comp (fun i => plane (T.n i))).symm
  have pr := Coarse.products hb sw tw' S.null_at_infinity T.null_at_infinity planes S.strict
    (fun i j ne => T.strict _ _ (q.injective.ne ne))
  have top : Submodule.span ℝ (Set.range (T.n ∘ q)) = ⊤ := by
    rw [Function.Surjective.range_comp q.surjective]
    exact span_walls _ (T.ord l)
  obtain ⟨L,iso,col⟩ := gram_extension (span_walls (S.t j) (S.ord j)) top pr
  exact ⟨q,L,iso,col,hq⟩


theorem homeo_cellular (M : Model c d) (N : Model e d') (u : Glued c ≃ₜ Glued e) :
    ∃ (f : Glued c ≃ₜ Glued e) (a : X → Y) (σ : X → Equiv.Perm Idx), Cellular c e f a σ ∧
      Nonempty ((⟨u,u.continuous⟩ : C(Glued c,Glued e)).HomotopyWith ⟨f,f.continuous⟩
        (fun b => Set.MapsTo b (boundary c) (boundary e))) := by
  obtain ⟨j,_⟩ := M.surjective (Classical.arbitrary X)
  obtain ⟨l,_⟩ := N.surjective (Classical.arbitrary Y)
  obtain ⟨x,hx,_⟩ := cell_inner (M.t j) (M.ord j) M.hn
  obtain ⟨r,pr⟩ := lift_homeo M.proj.cover N.proj.cover N.proj.onto u ⟨x,hx⟩
  obtain ⟨q,L,h⟩ := straighten_any M N u r pr
  obtain ⟨g,he⟩ := h.realize M.hn N.hn (M.t j) (N.t l)
  obtain ⟨f,pg,hom⟩ := straighten_base M N u r g pr h he
  have hL := h.iso
  have H (t : X) : ∃ (s : Y) (σ : Equiv.Perm Idx), ∀ v : Piece (A t),
      ∃ w : Piece (B s), w.val = move σ v.val ∧ f (point c t v) = point e s w := by
    obtain ⟨j,rfl⟩ := M.surjective t
    obtain ⟨k,σ,hσ⟩ := transport_pole M.decomp N.decomp g L hL he j
    refine ⟨N.base k,σ,fun v => ?_⟩
    let r : Piece (M.t j).A := ⟨v.val,by rw [M.eq]; exact v.property⟩
    obtain ⟨s,hs,eq⟩ := transport_point (hn := M.hn) (hm := N.hn)
      (a := M.t j) (b := N.t k) hL hσ r
    let w : Piece (B (N.base k)) := ⟨s.val,by rw [← N.eq]; exact s.property⟩
    refine ⟨w,hs,?_⟩
    rw [← M.proj.marked j r v rfl,← N.proj.marked k s w rfl,← pg]
    exact congrArg N.π (Subtype.ext (Subtype.ext ((he ⟨_,(M.t j).mem M.hn r⟩).symm.trans eq)))
  choose a σ h using H
  exact ⟨f,a,σ,h,hom⟩


theorem card_eq (M : Model c d) (N : Model e d') (u : Glued c ≃ₜ Glued e) :
    Fintype.card X = Fintype.card Y := by
  obtain ⟨f,a,σ,h,_⟩ := homeo_cellular M N u
  obtain ⟨g,b,τ,k,_⟩ := homeo_cellular N M u.symm
  exact le_antisymm (Fintype.card_le_of_injective a (h.inj f.injective))
    (Fintype.card_le_of_injective b (k.inj g.injective))

theorem WordSpace.homeo_size {n m : ℕ} [NeZero n] [NeZero m]
    {w : Word n} {v : Word m} (M : WordSpace w) (N : WordSpace v)
    (hn : 2 ≤ n) (hm : 2 ≤ m) (f : M.Space ≃ₜ N.Space) : n = m := by
  obtain ⟨S⟩ := Family.word_model w hn M.geo M.h M.d M.localPieces
  obtain ⟨T⟩ := Family.word_model v hm N.geo N.h N.d N.localPieces
  have h := card_eq S T ((M.identify.symm.trans f).trans N.identify)
  rw [tet_card,tet_card] at h
  omega

end CFMPA.Kojima
