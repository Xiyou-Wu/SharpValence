import Lean_Code.Proofs.Sharp.FanFacts
import Lean_Code.Proofs.Local.Polygon
import Lean_Code.Proofs.Descent.DirVertex

/-! The finite star cut of a Dirichlet region. Each fan triangle is
indexed by its genuine paired side, not by an auxiliary list of tests. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology
open scoped Classical
variable (Γ : Type) [Group Γ] [MulAction Γ H]

abbrev Edge (o : H) := {γ : Γ // γ ≠ 1 ∧ (face Γ o γ).Nontrivial}

structure Paving (o : H) where
  a : Edge Γ o → H
  b : Edge Γ o → H
  endpoint : ∀ i, a i ≠ b i ∧ a i ∈ face Γ o i.val ∧ b i ∈ face Γ o i.val ∧
    vertex Γ o (a i) ∧ vertex Γ o (b i)
  corners : ∀ i z, z ∈ face Γ o i.val → vertex Γ o z → z = a i ∨ z = b i
  sep : ∀ i j, i ≠ j → Disjoint
    (interior (fan (liftK o) (liftK (a i)) (liftK (b i))))
    (interior (fan (liftK o) (liftK (a j)) (liftK (b j))))
  cover : liftK '' cell Γ o = ⋃ i, fan (liftK o) (liftK (a i)) (liftK (b i))

variable {Γ}

theorem orbit_distinct (h : Action Γ) (o : H) {g k : Γ} (hg : g ≠ k) : g • o ≠ k • o := by
  intro e
  apply hg
  have H := h.free (k⁻¹*g) o (by rw [mul_smul,e,inv_smul_smul])
  exact (inv_mul_eq_one.mp H).symm

theorem finite_edges (h : Action Γ) (o : H) : Finite (Edge Γ o) := by
  obtain ⟨S,_,hm,_⟩ := h.polytope o
  exact Finite.of_injective
    (fun g : Edge Γ o => (⟨g.val,hm g.val g.property.1 g.property.2.nonempty⟩ : ↥S))
    (fun _ _ he => Subtype.ext (congrArg (fun z : ↥S => z.val) he))

theorem paving (h : Action Γ) (o : H) : Nonempty (Paving Γ o) := by
  obtain ⟨S,h1,hm,hl,hc⟩ := h.polytope o
  let L (i : ↥S) := bisect o (i.val • o)
  have hn (i : ↥S) : i.val ≠ 1 := fun e => h1 (e ▸ i.property)
  have ho (i : ↥S) : L i (liftK o) < 0 := (bisect_lt _ _ _).mpr (center_inCell h o _ (hn i))
  have hd (i j : ↥S) (he : i ≠ j) (x) (hx : x ∈ side L i)
      (y) (hy : y ∈ side L i) (ne : x ≠ y) (hu : x ∈ side L j) : y ∉ side L j :=
    fun hv => distinct_bisectors (show i.val • o ≠ o from fun e => hn i (h.free _ _ e))
      (show j.val • o ≠ o from fun e => hn j (h.free _ _ e))
      (orbit_distinct h o (mt Subtype.ext he)) ne hx.2 hy.2 hu.2 hv.2
  obtain ⟨a,b,he,ht,hsep,hu⟩ := polygon L _ ho hc hd
  have hp (z) (hz : z ∈ poly L) : ∃ w ∈ cell Γ o, liftK w = z := by
    change z ∈ liftK '' cell Γ o
    rw [← hl]; exact hz
  have ha (i) : a i ∈ side L i.val := (he i).2.symm ▸ left_mem_segment _ _ _
  have hb (i) : b i ∈ side L i.val := (he i).2.symm ▸ right_mem_segment _ _ _
  choose x hx ex using fun i => hp _ (ha i).1
  choose y hy ey using fun i => hp _ (hb i).1
  have hf (i : ↥S) (z) (hz : z ∈ cell Γ o) (hs : liftK z ∈ side L i) : z ∈ face Γ o i.val :=
    ⟨hz,(bisect_eq _ _ _).mp hs.2⟩
  have hx' (i) := hf _ _ (hx i) ((ex i).symm ▸ ha i)
  have hy' (i) := hf _ _ (hy i) ((ey i).symm ▸ hb i)
  have hxy (i) : x i ≠ y i := fun e => (he i).1 ((ex i).symm.trans ((congrArg liftK e).trans (ey i)))
  let I := {i // active L i}
  let toE (i : I) : Edge Γ o := ⟨i.val.val,hn i.val,x i,hx' i,y i,hy' i,hxy i⟩
  have hinj : Function.Injective toE :=
    fun i j he => Subtype.ext (Subtype.ext (congrArg (fun e : Edge Γ o => e.val) he))
  have hs (g : Γ) (hg : g ≠ 1) (z : H) (hz : z ∈ face Γ o g) :
      liftK z ∈ side L ⟨g,hm g hg ⟨z,hz⟩⟩ :=
    ⟨hl.symm ▸ (show liftK z ∈ liftK '' cell Γ o from ⟨_,hz.1,rfl⟩),
      (bisect_eq _ _ _).mpr hz.2⟩
  have hsur : Function.Surjective toE := by
    rintro ⟨g,hg,u,hu,v,hv,ne⟩
    exact ⟨⟨⟨g,hm g hg ⟨u,hu⟩⟩,liftK u,hs g hg u hu,liftK v,hs g hg v hv,
      liftK_inj.ne ne⟩,rfl⟩
  let e := Equiv.ofBijective toE ⟨hinj,hsur⟩
  refine ⟨⟨x ∘ e.symm,y ∘ e.symm,?_,?_,?_,?_⟩⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    obtain ⟨k,hk,hk'⟩ := endpoint_tie i.val (he i).1 (he i).2
    obtain ⟨l,hl',hl''⟩ := endpoint_tie i.val (he i).1.symm
      ((he i).2.trans (segment_symm _ _ _))
    exact ⟨hxy i,hx' i,hy' i,
      ⟨_,_,hn k,hn i.val,mt Subtype.ext hk,hf k _ (hx i) ((ex i).symm ▸ hk'),hx' i⟩,
      ⟨_,_,hn l,hn i.val,mt Subtype.ext hl',hf l _ (hy i) ((ey i).symm ▸ hl''),hy' i⟩⟩
  · intro j z hz hv
    obtain ⟨i,rfl⟩ := e.surjective j
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    obtain ⟨g,hg,ne,hg'⟩ : ∃ g : Γ, g ≠ 1 ∧ g ≠ i.val.val ∧ z ∈ face Γ o g := by
      obtain ⟨g,k,hg,hk,ne,fg,fk⟩ := hv
      rcases ne_or_eq g i.val.val with h|h
      · exact ⟨_,hg,h,fg⟩
      exact ⟨_,hk,h ▸ ne.symm,fk⟩
    have H := ht i ⟨g,hm g hg ⟨z,hg'⟩⟩ (fun h => ne (congrArg Subtype.val h))
      (liftK z) (hs _ (hn i.val) z hz) (hs g hg z hg')
    exact H.imp (fun h => liftK_inj (h.trans (ex i).symm))
      (fun h => liftK_inj (h.trans (ey i).symm))
  · intro i j ne
    simp only [Function.comp_apply,ex,ey]
    exact hsep _ _ (e.symm.injective.ne ne)
  · simp only [Function.comp_apply,ex,ey]
    exact hl.symm.trans (hu.trans (e.symm.surjective.iUnion_comp _).symm)

end CFMPA.Dir
