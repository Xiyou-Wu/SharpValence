import Lean_Code.Proofs.Descent.DirVertex
import Lean_Code.Proofs.Sharp.Bisectors
import Lean_Code.Proofs.Hessian.DirPoly
import Lean_Code.Proofs.Local.Polygon

/-! R2 Lemma 7.2. Exact incidence in the Dirichlet region, including
possible redundant bisectors through a vertex. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology
open scoped Classical
variable {Γ : Type} [Group Γ] [MulAction Γ H]

abbrev SideIndex (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) :=
  {γ : Γ // γ ≠ 1 ∧ (face Γ o γ).Nontrivial}
abbrev CornerIndex (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) :=
  {z : H // vertex Γ o z}

theorem Action.incidence (h : Action Γ) (o : H) :
    Finite (SideIndex Γ o) ∧
    (∀ i : SideIndex Γ o, ∃ x y : H, x ≠ y ∧
      ∀ z, vertex Γ o z ∧ z ∈ face Γ o i.val ↔ z = x ∨ z = y) ∧
    (∀ z : CornerIndex Γ o, Nat.card {i : SideIndex Γ o // z.val ∈ face Γ o i.val} = 2) := by
  obtain ⟨S,hs,hh,he,hc⟩ := h.polytope o
  let L (i : ↥S) := bisect o (i.val • o)
  have hn (i : ↥S) : i.val ≠ 1 := fun e => hs (e ▸ i.property)
  have hm (i : ↥S) : i.val • o ≠ o := fun e => hn i (h.free _ _ e)
  have ho (i : ↥S) : L i (liftK o) < 0 := (bisect_lt _ _ _).mpr (center_inCell h o _ (hn i))
  have distinct (i j : ↥S) (ne : i ≠ j) (x : XY) (hx : x ∈ side L i)
      (y : XY) (hy : y ∈ side L i) (xy : x ≠ y) (hu : x ∈ side L j) : y ∉ side L j := by
    have neq : i.val • o ≠ j.val • o := by
      intro eq
      have hh' : i.val⁻¹ * j.val = 1 :=
        h.free _ o (by rw [mul_smul,← eq,inv_smul_smul])
      exact ne (Subtype.ext (inv_mul_eq_one.mp hh'))
    exact fun hv => distinct_bisectors (hm i) (hm j) neq xy hx.2 hy.2 hu.2 hv.2
  have eq (z : H) (i : ↥S) : liftK z ∈ side L i ↔ z ∈ face Γ o i.val := by
    have eq' : liftK z ∈ poly L ↔ z ∈ cell Γ o := by
      rw [show poly L = liftK '' cell Γ o from he]
      exact liftK_inj.mem_set_image
    exact and_congr eq' (bisect_eq _ _ _)
  have hit {p : XY} {i : ↥S} (hp : p ∈ side L i) : ∃ z, liftK z = p := by
    have h' := hp.1
    rw [show poly L = liftK '' cell Γ o from he] at h'
    obtain ⟨z,_,e⟩ := h'
    exact ⟨z,e⟩
  have act (i : ↥S) : active L i ↔ (face Γ o i.val).Nontrivial := by
    constructor
    · rintro ⟨x,hx,y,hy,ne⟩
      obtain ⟨a,rfl⟩ := hit hx
      obtain ⟨b,rfl⟩ := hit hy
      exact ⟨_,(eq _ _).mp hx,_,(eq _ _).mp hy,fun e => ne (congrArg liftK e)⟩
    rintro ⟨x,hx,y,hy,ne⟩
    exact ⟨_,(eq _ _).mpr hx,_,(eq _ _).mpr hy,liftK_inj.ne ne⟩
  have vt (z : H) : vertex Γ o z ↔ ∃ i j : ↥S, i ≠ j ∧ liftK z ∈ side L i ∧ liftK z ∈ side L j := by
    constructor
    · rintro ⟨γ,δ,hγ,hδ,ne,hz,hw⟩
      exact ⟨⟨γ,hh _ hγ ⟨_,hz⟩⟩,⟨δ,hh _ hδ ⟨_,hw⟩⟩,fun e => ne (congrArg Subtype.val e),
        (eq _ _).mpr hz,(eq _ _).mpr hw⟩
    rintro ⟨i,j,ne,hz,hw⟩
    exact ⟨_,_,hn i,hn j,fun e => ne (Subtype.ext e),(eq _ _).mp hz,(eq _ _).mp hw⟩
  let idx (i : SideIndex Γ o) : ↥S := ⟨i.val,hh _ i.property.1 i.property.2.nonempty⟩
  have inj : Function.Injective idx := fun _ _ e => Subtype.ext (congrArg (fun x : ↥S => x.val) e)
  refine ⟨Finite.of_injective idx inj,?_,?_⟩
  · intro g
    let i := idx g
    obtain ⟨x,y,hxy,seg⟩ := side_segment L (liftK o) ho hc i ((act i).mpr g.property.2)
    have h1 : x ∈ side L i := seg.symm ▸ left_mem_segment ℝ x y
    have h2 : y ∈ side L i := seg.symm ▸ right_mem_segment ℝ x y
    obtain ⟨a,rfl⟩ := hit h1
    obtain ⟨b,rfl⟩ := hit h2
    refine ⟨a,b,fun e => hxy (congrArg liftK e),fun z => ?_⟩
    change vertex Γ o z ∧ z ∈ face Γ o i.val ↔ _
    rw [vt,← eq]
    constructor
    · rintro ⟨⟨u,v,ne,hu,hv⟩,hz⟩
      obtain ⟨k,hk,hz'⟩ : ∃ k, k ≠ i ∧ liftK z ∈ side L k := by
        by_cases e : v = i
        · exact ⟨u,e ▸ ne,hu⟩
        exact ⟨v,e,hv⟩
      exact (side_endpoint L distinct hk hxy seg _ hz hz').imp (fun e => liftK_inj e) (fun e => liftK_inj e)
    rintro (rfl|rfl)
    · obtain ⟨k,hk,hz⟩ := endpoint_tie i hxy seg
      exact ⟨⟨k,i,hk,hz,h1⟩,h1⟩
    obtain ⟨k,hk,hz⟩ := endpoint_tie i hxy.symm (seg.trans (segment_symm _ _ _))
    exact ⟨⟨k,i,hk,hz,h2⟩,h2⟩
  intro z
  let f (i : {i : SideIndex Γ o // z.val ∈ face Γ o i.val}) :
      {i // active L i ∧ liftK z.val ∈ side L i} :=
    ⟨idx i.val,(act _).mpr i.val.property.2,(eq _ _).mpr i.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)),?_⟩
    rintro ⟨k,hk,hk'⟩
    exact ⟨⟨⟨_,hn k,(act k).mp hk⟩,(eq _ k).mp hk'⟩,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).trans
    (vertex_degree L (liftK o) ho distinct _ ((vt _).mp z.property))

end CFMPA.Dir
