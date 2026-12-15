import Lean_Code.Foundations.Descent.WallStepData
import Lean_Code.Foundations.Descent.TilePacking

noncomputable section
namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Descent.Rigidity.WallStep Realization Descent.LogDisk Real

variable {T U E Γ : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T}
    {m : Lifts P U E Γ} {l : E → ℝ}

def MarkedCarpets (m : Lifts P U E Γ) (l : E → ℝ) : Prop :=
  ∀ a e, ∃ (I : Type) (_ : Countable I) (c : I → ℂ) (r : I → ℝ) (b : I → ℂ) (s : I → ℝ),
    Nonempty (Marked (l e) (l (m.act a e)) c r b s)

theorem marked_of_packing (h7 : Seven P) (hl : m.LimitData l)
    (h : ∀ a e, ∃ (I J : Type) (n : I → V4) (t : J → Tile n) (u : J → U)
      (p : Equiv.Perm J) (q : Equiv.Perm I) (j : J) (r s : Idx), r ≠ s ∧
      (∀ k, Frame.slots (t k).A = Limits.X l ∘ m.slot (u k)) ∧
      m.slot (u j) (Glue.index r s) = e ∧ m.slot (u (p j)) (Glue.index r s) = m.act a e ∧
      WallNormals n ∧ PairedTiles t ∧ SeparateTiles t ∧
      (∀ k i, (t (p k)).label i = q ((t k).label i))) :
    m.MarkedCarpets l := by
  obtain ⟨b,hb,_,hB⟩ := compact_lift_shapes h7 hl
  intro a e
  obtain ⟨I,J,n,t,u,p,q,j,r,s,ne,read,hr,hr',hn,pair,sep,hq⟩ := h a e
  letI : Nonempty J := ⟨j⟩
  have hs (k : J) : Frame.slots (t k).A ∈ Frame.shapeSet b := by
    rw [read]; exact (hB _).1
  have ha (k : J) : Ordinary (t k).A := ordinary_of_shape (hs k)
  have lf := tile_locallyFinite hn t sep.distinct (sub_pos.mpr hb)
    (fun k => bounded_of_shape (hs k))
  let tiles : Tiling n J := ⟨hn,t,sep.distinct,cover_tiles (across_of_paired ha pair sep) hn lf⟩
  obtain ⟨f,g,hf,hg,onto,left⟩ := tiles.maps p (tiles.preserves_of_paired p q ha pair sep lf hq)
  obtain ⟨L,hL,bf,bg⟩ := tiles.bounds p hb hs hf hg
  have bounds := lipschitz_of_local hL (Set.image_subset_iff.mp onto.subset) left bf.local bg.local
  let labels : Fin 2 → I := ![(t j).label r,(t j).label s]
  have source : m.ReadsPair l n e labels :=
    ⟨u j,(t j).A,(t j).F,r,s,ne,hr,read j,(t j).gram,(t j).col _,(t j).col _⟩
  have target : m.ReadsPair l (n ∘ q) (m.act a e) labels := by
    refine ⟨u (p j),(t (p j)).A,(t (p j)).F,r,s,ne,hr',read _,(t _).gram,?_,?_⟩
    · change n (q ((t j).label r)) = _
      rw [← hq]; exact (t (p j)).col _
    · change n (q ((t j).label s)) = _
      rw [← hq]; exact (t (p j)).col _
  have different : labels 1 ≠ labels 0 := by
    intro eq
    have prod := source.product
    rw [eq,hn.1] at prod
    linarith [hl.2.1 e]
  have dom := wall_domain hn.1 hn.boundary.1 hn.boundary.2 different
  have walls : Walls (wallRegion n) n :=
    ⟨dom.closed,dom.inside,hn.1,hn.frontier,hn.boundary.1,fun i _ hx => hx i⟩
  have cov : m.Covers l (wallRegion n) n := by
    intro y hy
    obtain ⟨k,x,rfl⟩ := tiles.cover y hy
    exact ⟨u k,_,x,_,_,read k,(t k).gram,(t k).col,rfl⟩
  obtain ⟨count,data⟩ := marked_of_planes h7 hl walls dom.convex cov hyp_distance onto hL bounds
    (tiles.map_planes p q hq hf) source target
  exact ⟨Other labels,count,data⟩

omit [Nonempty T] in
theorem MarkedCarpets.invariant (h : m.MarkedCarpets l)
    (analytic : ∀ {I : Type} [Countable I] {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ},
      Marked L M c r b s → ∃ u v : I → ℝ → ℝ,
        (∀ i, Image (ratio c r i) (ratio b s i) (u i) (v i)) ∧
        HasSum (fun i => flux (ratio c r i) (u i) (v i)) (2*π*(M-L)))
    (a : Γ) (e : E) : l (m.act a e) = l e := by
  obtain ⟨I,count,c,r,b,s,⟨tr⟩⟩ := h a e
  obtain ⟨u,v,image,total⟩ := analytic tr
  exact tr.rigid image total

theorem MarkedCarpets.closed (h : m.MarkedCarpets l) (hl : m.LimitData l)
    (analytic : ∀ {I : Type} [Countable I] {L M : ℝ} {c b : I → ℂ} {r s : I → ℝ},
      Marked L M c r b s → ∃ u v : I → ℝ → ℝ,
        (∀ i, Image (ratio c r i) (ratio b s i) (u i) (v i)) ∧
        HasSum (fun i => flux (ratio c r i) (u i) (v i)) (2*π*(M-L))) :
    ∃ b : Spec.Edge P → ℝ, (∀ e, b (m.proj e) = l e) ∧
      (∀ e, 0 < b e ∧ b e ≤ 4) ∧ Closed P (Limits.X b) :=
  m.common_of_invariant hl (h.invariant analytic)

end CFMP7.Assembly.Lifts
