import Lean_Code.Foundations.Descent.LocalControl

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec Filter Topology
noncomputable section

variable {J : Type} {K : Set H} {f : H → H} {L : ℝ}

/-- The deleted star is closed for a locally finite family of closed
developed blocks. Every sufficiently nearby point is in a block
containing the center, including when the center lies on the rim. -/
theorem local_of_pieces (A : J → Set H) (cov : K ⊆ ⋃ j, A j)
    (lf : LocallyFinite A) (closed : ∀ i, IsClosed (A i))
    (cmp : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, hypDist (f x) (f y) ≤ L*hypDist x y) :
    LocalControl K L f := by
  intro x hx
  let B (i : J) := A i ∩ {_y : H | x ∉ A i}
  have lc : LocallyFinite B := lf.subset fun i => Set.inter_subset_left
  have hc : IsClosed (⋃ i, B i) := lc.isClosed_iUnion fun i => (closed i).inter isClosed_const
  have hn : x ∈ (⋃ i, B i)ᶜ := by
    intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    exact hi.2 hi.1
  have ho : IsOpen (Model.pt ⁻¹' (⋃ i, B i)ᶜ) := hc.isOpen_compl.preimage model_inverse
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (ho.mem_nhds (show identifyH x ∈ Model.pt ⁻¹' (⋃ i, B i)ᶜ from hn))
  refine ⟨r,hr,?_⟩
  intro y hy hd
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (cov hy)
  have he : identifyH y ∈ Metric.ball (identifyH x) r := by
    rw [Metric.mem_ball,dist_comm]
    exact hd
  have ne : y ∉ ⋃ i, B i := hsub he
  have mem : x ∈ A i := by
    by_contra h
    exact ne (Set.mem_iUnion.mpr ⟨i,hi,h⟩)
  exact cmp i x mem y hi

end
end CFMP7.Descent.Rigidity

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity
noncomputable section

/-- Only per-block comparison on a locally finite closed cover is
needed. The forward and inverse covers may differ. -/
def BlockControl (K : Set H) (L : ℝ) (f : H → H) : Prop :=
  ∃ (J : Type) (A : J → Set H), K ⊆ ⋃ j, A j ∧ LocallyFinite A ∧
    (∀ i, IsClosed (A i)) ∧ ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, hypDist (f x) (f y) ≤ L*hypDist x y

theorem BlockControl.local {K : Set H} {L : ℝ} {f : H → H}
    (h : BlockControl K L f) : LocalControl K L f := by
  obtain ⟨_,A,ha,hf,hc,h⟩ := h
  exact local_of_pieces A ha hf hc h

variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ}

theorem pairs_of_blocks (hl : m.LimitData l)
    (h : ∀ a e, ∃ (I : Type) (n : I → V4) (f g : H → H) (L : ℝ) (p q : Fin 2 → I),
      WallNormals n ∧ m.Covers l (wallRegion n) n ∧ f '' wallRegion n = wallRegion n ∧
      Set.LeftInvOn g f (wallRegion n) ∧ 1 ≤ L ∧ BlockControl (wallRegion n) L f ∧
      BlockControl (wallRegion n) L g ∧
      m.ReadsPair l n e p ∧ m.ReadsPair l n (m.act a e) q ∧
      ∀ i, f '' plane (n (p i)) = plane (n (q i))) :
    m.PairDevelopment l := by
  apply pairs_of_walls hl
  intro a e
  obtain ⟨I,n,f,g,L,p,q,hn,cov,onto,left,hL,hf,hg,hp,hq,hw⟩ := h a e
  have map : Set.MapsTo f (wallRegion n) (wallRegion n) := Set.image_subset_iff.mp onto.subset
  exact ⟨I,n,f,L,p,q,hn,cov,onto,hL,lipschitz_of_local hL map left hf.local hg.local,hp,hq,hw⟩

end
end CFMP7.Assembly.Lifts
