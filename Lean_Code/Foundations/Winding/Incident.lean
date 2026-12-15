import Lean_Code.Foundations.Winding.PeelSurface
import Lean_Code.Foundations.Winding.FaceCounts

/-! R2. Strict lower bound on the number of faces incident to a set
of vertices that misses some triangle. Split disconnected induced
graphs first and peel each connected subcomplex separately. -/
namespace CFMP7.Winding.Radii
open Finset Ball
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {S T : Finset V}

theorem connected_incident (hq : Qualified D) (hf : FanConnected D) (hc : LinkedRim D)
    (hs : S.Nonempty) (ho : ∃ t ∈ surface D, ¬t.meets S)
    (hconn : ConnectedOn S (induced D S)) :
    2*S.card < incidentCount (surface D) S := by
  have he : GraphOn S (induced D S) := by
    refine ⟨fun a b h => ⟨(mem_induced.mp h).1,(mem_induced.mp h).2.1⟩,?_,hconn⟩
    intro a b h
    obtain ⟨ha,hb,hr⟩ := mem_induced.mp h
    obtain ⟨c,hc⟩ := ((show Balanced D from Ball.balanced hq) _ _ hr).1
    exact mem_induced.mpr ⟨hb,ha,hc.rotate.right⟩
  let F := (surface D).filter (fun t => t.inside S)
  have hw : carries F (induced D S) := by
    rintro a b ⟨c,t,ht,hw⟩
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    have hu := surface_wedge.mp ⟨_,ht,hw⟩
    apply mem_induced.mpr
    unfold Tri.inside at hi
    unfold Tri.wedge at hw
    exact ⟨by grind,by grind,hu.left⟩
  have hx : ∃ t ∈ surface D, t ∉ F := by
    obtain ⟨t,ht,hm⟩ := ho
    exact ⟨t,ht,fun h => hm (Or.inl (mem_filter.mp h).2.1)⟩
  have h1 := peel_bound (regular_rim hq) hf hc hs (filter_subset _ _) hx he hw
  have h2 := face_counts hq S
  have h3 := three_singles hq hf hc hs ho
  change 2*S.card + 2*interiorCount (surface D) S ≤ _ at h1
  omega


theorem split_incident (P : V → Prop) (h : ∀ a b, (a,b) ∈ induced D S → (P a ↔ P b)) :
    incidentCount (surface D) (S.filter P) +
      incidentCount (surface D) (S.filter fun a => ¬P a) ≤ incidentCount (surface D) S := by
  let A := touching D (S.filter P)
  let B := touching D (S.filter fun a => ¬P a)
  have he : A ∪ B ⊆ touching D S := by
    intro t ht
    simp only [A,B,touching,mem_union,mem_filter,Tri.meets] at ht ⊢
    tauto
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨ht,hm⟩ := mem_filter.mp ht
    have hu := (mem_filter.mp hu).2
    have hf := (mem_surface.mp ht).1
    have hi (a b : V) (hab : rim D a b) (ha : a ∈ S) (hb : b ∈ S) : P a ↔ P b :=
      h _ _ (mem_induced.mpr ⟨ha,hb,hab⟩)
    have h1 := hi _ _ hf.left
    have h2 := hi _ _ hf.right
    have h3 := hi _ _ hf.rotate.left
    simp only [Tri.meets,mem_filter] at hm hu
    grind
  have hl := card_le_card he
  rw [card_union_of_disjoint hd] at hl
  exact hl

theorem avoids_sub (ho : ∃ t ∈ surface D, ¬t.meets S) (h : T ⊆ S) :
    ∃ t ∈ surface D, ¬t.meets T := by
  obtain ⟨o,ho,hno⟩ := ho
  exact ⟨o,ho,fun hm => hno (Or.imp (fun x => h x) (Or.imp (fun x => h x) (fun x => h x)) hm)⟩

theorem incident_surface (hq : Qualified D) (hf : FanConnected D)
    (hc : ∀ P : V → Prop, (∀ a b, rim D a b → (P a ↔ P b)) → ∀ a b, P a → P b)
    (S : Finset V) (hs : S.Nonempty) (ho : ∃ t ∈ surface D, ¬t.meets S) :
    2*S.card < incidentCount (surface D) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ConnectedOn S (induced D S)
    · exact connected_incident hq hf hc hs ho h
    unfold ConnectedOn at h
    push Not at h
    obtain ⟨P,h,a,ha,b,hb,hpa,hpb⟩ := h
    have hit : S.filter P ⊂ S := ⟨filter_subset _ _,fun f => hpb (mem_filter.mp (f hb)).2⟩
    have miss : (S.filter fun a => ¬P a) ⊂ S :=
      ⟨filter_subset _ _,fun f => (mem_filter.mp (f ha)).2 hpa⟩
    have h1 := ih _ hit ⟨a,mem_filter.mpr ⟨ha,hpa⟩⟩ (avoids_sub ho hit.1)
    have h2 := ih _ miss ⟨b,mem_filter.mpr ⟨hb,hpb⟩⟩ (avoids_sub ho miss.1)
    have h3 := split_incident P h
    have h4 := card_filter_add_card_filter_not (s := S) P
    omega

end
end CFMP7.Winding.Radii
