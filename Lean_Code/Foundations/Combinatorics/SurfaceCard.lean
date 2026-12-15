import Lean_Code.Foundations.Winding.MarkedSurface
import Lean_Code.Foundations.Winding.ShellStep

/-! A direct count of unordered boundary triangles. Each shell step
excludes the common triangles from both boundary contributions. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics
open scoped Classical
variable {V : Type} [Fintype V] {D E : Ball.Complex V} {t : Tet V} {a b c d : V}

namespace Count

def verts (t : Tet V) : Finset V := univ.image t
def facets (t : Tet V) := powersetCard 3 (verts t)
def bdry (D : Ball.Complex V) := univ.filter fun A : Finset V =>
  ∃! t, t ∈ D.blocks ∧ A ∈ facets t
def bodyPts (D : Ball.Complex V) := univ.filter fun x => ∃ t ∈ D.blocks, x ∈ Set.range t

omit [Fintype V] in
theorem vmem {x : V} : x ∈ verts t ↔ x ∈ Set.range t := by simp [verts]

omit [Fintype V] in
theorem vcard (ht : Function.Injective t) : (verts t).card = 4 := by
  rw [verts,card_image_of_injective _ ht,card_univ,Fintype.card_fin]

omit [Fintype V] in
theorem fcard (ht : Function.Injective t) : (facets t).card = 4 := by
  rw [facets,card_powersetCard,vcard ht]
  decide

theorem mem {A : Finset V} : A ∈ bdry D ↔ ∃! t, t ∈ D.blocks ∧ A ∈ facets t :=
  by simp [bdry]

omit [Fintype V] in
theorem tri (h : face D a b c) :
    ({a,b,c} : Finset V) ∈ facets t ↔ contains t a b ∧ c ∈ Set.range t := by
  have hc : ({a,b,c} : Finset V).card = 3 := by
    obtain ⟨hab,hac,hbc,_⟩ := h
    simp [hab,hac,hbc]
  rw [facets,mem_powersetCard,hc,and_iff_left rfl]
  simp [insert_subset_iff,vmem,contains,and_assoc]

theorem outside (h : outer D a b c) : ({a,b,c} : Finset V) ∈ bdry D := by
  rw [mem]
  simp only [tri h.1]
  exact h.2

theorem increase (hb : E.blocks = insert t D.blocks) (hf : t ∉ D.blocks) :
    (bdry E).card + 2 * (bdry D ∩ facets t).card ≤ (bdry D).card + 4 := by
  have hsub : bdry E ⊆ (bdry D \ facets t) ∪ (facets t \ bdry D) := by
    intro A hA
    obtain ⟨s,⟨hs,ha⟩,hu⟩ := mem.mp hA
    rw [hb,mem_insert] at hs
    rw [mem_union,mem_sdiff,mem_sdiff]
    rcases hs with rfl|hs
    · refine Or.inr ⟨ha,fun h => ?_⟩
      obtain ⟨u,⟨h₁,h₂⟩,_⟩ := mem.mp h
      exact hf ((hu u ⟨by rw [hb];exact mem_insert_of_mem h₁,h₂⟩) ▸ h₁)
    · refine Or.inl ⟨mem.mpr ⟨s,⟨hs,ha⟩,fun u h => hu u
        ⟨by rw [hb];exact mem_insert_of_mem h.1,h.2⟩⟩,fun h => ?_⟩
      exact hf ((hu t ⟨by rw [hb];exact mem_insert_self _ _,h⟩).symm ▸ hs)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ := card_sdiff_add_card_inter (bdry D) (facets t)
  have h₂ := card_sdiff_add_card_inter (facets t) (bdry D)
  rw [inter_comm, fcard (E.simple t (by rw [hb]; exact mem_insert_self _ _))] at h₂
  omega

theorem count (hs : Shellable D) : (bdry D).card + 4 ≤ 2 * (bodyPts D).card := by
  induction hs with
  | @single D t hb =>
    have ht := D.simple t (by simp [hb])
    have hsub : bdry D ⊆ facets t := by
      intro A hA
      obtain ⟨s,⟨hs,ha⟩,_⟩ := mem.mp hA
      rw [hb,mem_singleton] at hs
      exact hs ▸ ha
    have he : bodyPts D = verts t := by ext x; simp [bodyPts,hb,vmem]
    rw [he,vcard ht]
    have h := (card_le_card hsub).trans (fcard ht).le
    omega
  | @cap D E t a b c d _ hc fresh hb hr ih =>
    have s := Relative.Step.cap hc fresh hb hr
    have hp : insert d (bodyPts D) ⊆ bodyPts E := by
      intro v hv
      simp only [bodyPts,mem_insert,mem_filter,mem_univ,true_and] at hv ⊢
      rcases hv with rfl|⟨u,hu,h⟩
      · exact s.mem (by rw [hr];simp)
      exact ⟨u,s.sub hu,h⟩
    have hd : d ∉ bodyPts D := by
      simp only [bodyPts,mem_filter,mem_univ,true_and]
      rintro ⟨u,hu,h⟩
      exact fresh u hu h
    have h := card_le_card hp
    rw [card_insert_of_notMem hd] at h
    have hm : 0 < (bdry D ∩ facets t).card :=
      card_pos.mpr ⟨{a,b,c},mem_inter.mpr ⟨outside hc,(tri hc.1).mpr
        (by unfold contains;rw [hr];simp)⟩⟩
    have hi := increase hb s.fresh
    omega
  | @hinge D E t a b c d _ hc hd fresh hb hr sealed ih =>
    have s := Relative.Step.hinge hc hd fresh hb hr sealed
    have hp : bodyPts D ⊆ bodyPts E := by
      intro v hv
      simp only [bodyPts,mem_filter,mem_univ,true_and] at hv ⊢
      obtain ⟨u,hu,h⟩ := hv
      exact ⟨u,s.sub hu,h⟩
    have hcd : c ≠ d := by
      obtain ⟨u,hu,_,h⟩ := hc.1.2.2.2
      exact fun he => fresh u hu ⟨h,he ▸ h⟩
    have hn : ({a,b,c} : Finset V) ≠ {a,b,d} := by
      intro he
      have hm : c ∈ ({a,b,d} : Finset V) := by rw [← he];simp
      simp [hc.1.2.1.symm,hc.1.2.2.1.symm,hcd] at hm
    have hm : ({({a,b,c} : Finset V),{a,b,d}} : Finset (Finset V)) ⊆ bdry D ∩ facets t := by
      rw [insert_subset_iff,singleton_subset_iff,mem_inter,mem_inter,tri hc.1,tri hd.1]
      exact ⟨⟨outside hc,by unfold contains;rw [hr];simp⟩,⟨outside hd,by unfold contains;rw [hr];simp⟩⟩
    have hi := increase hb s.fresh
    have h := card_le_card hp
    have h₂ := card_le_card hm
    simp only [card_pair hn] at h₂
    omega

def key (t : Tri V) : Finset V := {t.a,t.b,t.c}

omit [Fintype V] in
theorem no_flip (h : Facet D a b c) (k : Facet D a c b) : False := by
  obtain ⟨t,ht,ho⟩ := h.rotate.rotate.2
  obtain ⟨s,hs,hu⟩ := k.2
  obtain ⟨⟨hc,ha⟩,hb⟩ := Relative.orient_triple ho
  obtain ⟨⟨sa,sc⟩,sb⟩ := Relative.orient_triple hu
  have he := h.1.2.unique (show t ∈ D.blocks ∧ contains t a b ∧ c ∈ Set.range t from
    ⟨ht,⟨ha,hb⟩,hc⟩) (show s ∈ D.blocks ∧ contains s a b ∧ c ∈ Set.range s from
      ⟨hs,⟨sa,sb⟩,sc⟩)
  subst s
  exact Relative.no_reverse (D.simple _ ht) ho hu

theorem injective : Set.InjOn key (↑(surface D) : Set (Tri V)) := by
  rintro ⟨a,b,c⟩ ht ⟨x,y,z⟩ hu he
  obtain ⟨hf,h₁,h₂⟩ := mem_surface.mp ht
  obtain ⟨hg,h₃,h₄⟩ := mem_surface.mp hu
  dsimp only [key] at he
  dsimp only at hf hg h₁ h₂ h₃ h₄
  have hx : x ∈ ({a,b,c} : Finset V) := by rw [he];simp
  have ha : a ∈ ({x,y,z} : Finset V) := by rw [← he];simp
  simp only [mem_insert,mem_singleton] at hx ha
  have e : x = a := by grind
  subst x
  have hy : y ∈ ({a,b,c} : Finset V) := by rw [he];simp
  have hz : z ∈ ({a,b,c} : Finset V) := by rw [he];simp
  simp only [mem_insert,mem_singleton] at hy hz
  have ne := hg.1.1.2.2.1
  have hp : y = b ∧ z = c ∨ y = c ∧ z = b := by grind
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact (no_flip hf hg).elim

end Count

theorem card_surface_shell (hs : Shellable D) :
    (surface D).card + 4 ≤ 2 * Fintype.card V := by
  have h : (surface D).card ≤ (Count.bdry D).card :=
    card_le_card_of_injOn Count.key (fun _ ht => Count.outside (mem_surface.mp ht).1.1)
      Count.injective
  have hu := card_le_univ (Count.bodyPts D)
  have hc := Count.count hs
  omega

theorem card_surface (hs : Shellable D) (_hq : Qualified D) :
    (surface D).card + 4 ≤ 2 * Fintype.card V :=
  card_surface_shell hs

end CFMP7.Winding.Radii
