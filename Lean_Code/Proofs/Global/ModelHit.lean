import Lean_Code.Proofs.Global.TileChange
import Lean_Code.Proofs.Descent.Avoid

/-! Compact lifted images meet finitely many tiles. For almost every
point of each original tetrahedron, a preimage must belong to a
noncollapsed competitor tetrahedron. -/
noncomputable section
namespace CFMPA.Density.Transport
open CFMP7 CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology MeasureTheory
open CFMP7.Spec (V4 lorentz)
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)}
  (M : Family.Weak.Model c d)

abbrev Std := Piece Kernel.standard

def FullPiece (g : Std → wallRegion M.n) : Prop :=
  ∃ a : Tile M.n, Function.Injective a.F ∧ ∀ x, (g x).val ∈ Set.range (a.point M.hn)

def SmallPiece (g : Std → wallRegion M.n) : Prop :=
  ∃ W : Submodule ℝ V4, W ≠ ⊤ ∧ ∀ x, (g x).val.val ∈ W ∨ ∃ i, (g x).val ∈ plane (M.n i)

variable (G : U → Std → wallRegion M.n)

theorem tiles_hit [Fintype U] (hc : ∀ u, Continuous (G u)) :
    ∃ S : Finset M.J, ∀ u x j z, (M.t j).point M.hn z = (G u x).val → j ∈ S := by
  let s := ⋃ u, Set.range (fun x => (G u x).val)
  have hk : IsCompact s := isCompact_iUnion fun u => isCompact_range (hc u).subtype_val
  have ht := M.finite.finite_nonempty_inter_compact hk
  refine ⟨ht.toFinset,fun u x j z hz => ht.mem_toFinset.mpr ?_⟩
  exact ⟨_,⟨z,hz⟩,Set.mem_iUnion.mpr ⟨u,x,rfl⟩⟩

theorem hits (ho : ∀ y, ∃ u x, M.π (G u x) = y) (t : T) (p : Param) (hp : p ∈ region (A t))
    (hl : ∀ i, 0 < point p i) :
    ∃ u x j, ∃ z : Piece (M.t j).A,
      (M.t j).point M.hn z = (G u x).val ∧ M.base j = t ∧ z.val = point p := by
  obtain ⟨u,x,hx⟩ := ho (Spec.point c t ⟨point p,hp⟩)
  obtain ⟨j,z,hz⟩ := M.cover (G u x).val (G u x).property
  let v : Piece (A (M.base j)) := ⟨z.val,by rw [← M.eq];exact z.property⟩
  have he : Spec.point c t ⟨point p,hp⟩ = Spec.point c (M.base j) v := by
    rw [← hx,← M.proj.marked j z v rfl]
    exact congrArg M.π (Subtype.ext hz.symm)
  have hu := Kojima.interior_unique c (u := ⟨t,⟨point p,hp⟩⟩) (v := ⟨M.base j,v⟩) hl he
  exact ⟨u,x,j,z,hz,congrArg Sigma.fst hu.symm,congrArg (fun w : Pieces A => w.2.val) hu.symm⟩

theorem small_null (g : Std → wallRegion M.n) (hs : SmallPiece M g) (j : M.J) :
    ∀ᵐ p : Param, ∀ x (z : Piece (M.t j).A), z.val = point p →
      (M.t j).point M.hn z ≠ (g x).val := by
  obtain ⟨W,hw,hg⟩ := hs
  have hF : Function.Surjective (M.t j).F :=
    LinearMap.injective_iff_surjective.mp ((M.t j).injective (M.ord j))
  filter_upwards [ae_avoid (M.t j).F hF W hw,ae_rim (M.t j).A] with p hp hr
  intro x z hz h
  rcases hg x with h'|⟨i,h'⟩
  · rw [← h] at h'
    have h0 := Frame.scale_pos z.property
    change (M.t j).F ((Real.sqrt (-form (M.t j).A z.val z.val))⁻¹ • z.val) ∈ W at h'
    rw [map_smul,W.smul_mem_iff h0.ne',hz] at h'
    exact hp h'
  rw [← h] at h'
  obtain ⟨i,_,hi⟩ := ((M.t j).mem_plane M.hn z i).mp h'
  exact hr i (hz ▸ hi)

theorem good_hits [Fintype U] (S : Finset M.J)
    (hs : ∀ u x j z, (M.t j).point M.hn z = (G u x).val → j ∈ S)
    (ho : ∀ y, ∃ u x, M.π (G u x) = y)
    (hg : ∀ u, FullPiece M (G u) ∨ SmallPiece M (G u)) (t : T) :
    ∀ᵐ p ∂(MeasureTheory.volume.restrict (region (A t))),
      ∃ (u : {u // FullPiece M (G u)}) (j : S) (x : Std) (z : Piece (M.t j.val).A),
        (M.t j.val).point M.hn z = (G u.val x).val ∧ M.base j.val = t ∧
        z.val = point p ∧ ∀ i, 0 < z.val i := by
  have hn : ∀ᵐ p : Param, ∀ u, ∀ j : S, ∀ x (z : Piece (M.t j.val).A), z.val = point p →
      (M.t j.val).point M.hn z = (G u x).val → FullPiece M (G u) := by
    apply eventually_all.mpr
    intro u
    apply eventually_all.mpr
    intro j
    rcases hg u with hu|hu
    · exact Eventually.of_forall fun _ _ _ _ _ => hu
    filter_upwards [small_null M (G u) hu j.val] with p hp
    exact fun x z hz he => (hp x z hz he).elim
  filter_upwards [ae_restrict_of_ae hn,ae_restrict_of_ae ae_lateral,
    ae_restrict_mem (region_compact (A t)).measurableSet] with p ha hp hm
  have hl (i) := (hm.nonneg i).lt_of_ne (hp i).symm
  obtain ⟨u,x,j,z,he,hj,hz⟩ := hits M G ho t p hm hl
  let k : S := ⟨j,hs u x j z he⟩
  exact ⟨⟨u,ha u k x z hz he⟩,k,x,z,he,hj,hz,by rw [hz]; exact hl⟩

end CFMPA.Density.Transport
