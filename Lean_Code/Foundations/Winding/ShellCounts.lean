import Lean_Code.Foundations.Winding.ShellConnected
import Lean_Code.Foundations.Winding.ShellGraph
import Lean_Code.Foundations.Winding.ShellFan
import Lean_Code.Foundations.Combinatorics.SurfaceCard

/-! Obtain both disk counting inequalities from a single incidence
estimate on the whole surface, using the complement for the inner count. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {o : Tri V}

theorem punctured_counts (hs : Shellable D) (ho : o ∈ surface D)
    (bound : ∀ S : Finset V, S.Nonempty → (∃ t ∈ surface D, ¬t.meets S) →
      2*S.card < incidentCount (surface D) S) :
    Counts (punctured D o) (free o) := by
  have off (S : Finset V) (hS : S ⊆ free o) : ¬o.meets S := by
    have hh (i) (hi : i ∈ S) : ¬o.has i := (mem_filter.mp (hS hi)).2
    rintro (ha|hb|hc)
    · exact hh _ ha (.inl rfl)
    · exact hh _ hb (.inr (.inl rfl))
    exact hh _ hc (.inr (.inr rfl))
  constructor
  · intro S hS hn
    have hv := card_pos.mpr hn
    by_cases h : ((punctured D o).filter (fun t => t.inside S)).Nonempty
    · obtain ⟨t,ht⟩ := h
      obtain ⟨ht,h1,h2,h3⟩ := mem_filter.mp ht
      have ha : o.a ∉ S := fun h => off _ hS (.inl h)
      have hm : ¬t.meets Sᶜ := by simp [Tri.meets,h1,h2,h3]
      have he := bound Sᶜ ⟨_,mem_compl.mpr ha⟩ ⟨_,(mem_erase.mp ht).2,hm⟩
      have sub : (punctured D o).filter (fun t => t.inside S) ⊆
          (surface D).filter (fun t => ¬t.meets Sᶜ) := by
        intro u hu
        obtain ⟨hu,h1,h2,h3⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨(mem_erase.mp hu).2,by simp [Tri.meets,h1,h2,h3]⟩
      have hle := card_le_card sub
      have eq := card_filter_add_card_filter_not (s:=surface D) (fun t => t.meets Sᶜ)
      have hcard := card_surface_shell hs
      have hc := card_compl_add_card S
      unfold incidentCount at he
      unfold interiorCount
      omega
    unfold interiorCount
    rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    omega
  · intro S hS hn
    have eq : (punctured D o).filter (fun t => t.meets S) =
        (surface D).filter (fun t => t.meets S) := by
      ext t
      simp only [punctured,mem_filter,mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,
        fun h => ⟨⟨fun e => off _ hS (e ▸ h.2),h.1⟩,h.2⟩⟩
    rw [incidentCount,eq]
    exact bound S hn ⟨_,ho,off _ hS⟩

theorem surface_nonempty (hs : Shellable D) (hq : Qualified D) : (surface D).Nonempty := by
  have vv : Nonempty V := by
    cases hs with
    | @single D t _ => exact ⟨t 0⟩
    | @cap D E t _ _ _ _ _ _ _ _ _ => exact ⟨t 0⟩
    | @hinge D E t _ _ _ _ _ _ _ _ _ _ _ => exact ⟨t 0⟩
  obtain ⟨x⟩ := vv
  obtain ⟨y,z,ho⟩ := hq.2.1 x
  obtain ⟨u,hu⟩ := ((show Balanced D from Ball.balanced hq) _ _ ⟨z,ho⟩).1
  obtain ⟨t,ht,_⟩ := surface_wedge.mpr hu
  exact ⟨t,ht⟩

theorem disk_of_counts (hs : Shellable D) (hq : Qualified D) (hr : RegularRim D)
    (ho : o ∈ surface D) (hc : Counts (punctured D o) (free o)) : Nonempty (DiskData D) := by
  obtain ⟨L⟩ := ordered_surface hq hr (fan_of_shell hs hq hr) ho
  refine ⟨⟨punctured D o,free o,o.rev,hc,L,disk_graph_of_shell hs hq hr ho,
    ?_,puncture_full hq o ho,puncture_label o⟩⟩
  apply Paired.boundary
  · change Paired (insert o ((surface D).erase o))
    rw [insert_erase ho]
    exact surface_paired hq hr
  change o ∉ (surface D).erase o
  simp

end CFMP7.Winding.Radii

