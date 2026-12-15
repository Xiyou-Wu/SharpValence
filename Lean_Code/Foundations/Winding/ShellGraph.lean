import Lean_Code.Foundations.Winding.ShellPrimitive
import Lean_Code.Foundations.Winding.SurfaceLinks

/-! Restore the missing triangular relation by cancellation on the
oriented surface, then apply exactness of the entire boundary. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics Relative
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {o : Tri V}

omit [Fintype V] in
private theorem reverse_rim {x y : V} (h : rim D x y) : rim D y x := by
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  unfold outer face contains at hz ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hz ⊢
  exact hz

theorem disk_graph_of_shell (hs : Shellable D) (hq : Qualified D)
    (hr : RegularRim D) (ho : o ∈ surface D) : DiskGraph (punctured D o) (rim D) := by
  refine ⟨?_,fun _ _ h => reverse_rim h,?_⟩
  · rintro x y z ⟨t,ht,hw⟩
    exact (punctured_facet ht hw).left
  intro G _ ω hsk hcl
  let α := fun x y => if rim D x y then ω x y else 0
  have eq (x y) (h : rim D x y) : α x y = ω x y := if_pos h
  have sym (x y) : α y x = -α x y := by
    by_cases h : rim D x y
    · rw [eq _ _ h,eq _ _ (reverse_rim h),hsk _ _ h]
    simp [α,h,show ¬rim D y x from fun k => h (reverse_rim k)]
  have diag (x) : α x x = 0 := if_neg (fun h => h.choose_spec.1.1 rfl)
  have old (t : Tri V) (ht : t ∈ punctured D o) : t.sumEdges α = 0 := by
    have hw : t.wedge t.a t.b t.c := .inl ⟨rfl,rfl,rfl⟩
    have hf := punctured_facet ht hw
    rw [Tri.sumEdges,sym t.a t.c,eq _ _ hf.left,eq _ _ hf.opposite,eq _ _ hf.right,
      hcl _ _ _ ⟨t,ht,hw⟩,add_neg_cancel]
  have allFaces (t : Tri V) (ht : t ∈ surface D) : t.sumEdges α = 0 := by
    by_cases he : t = o
    · subst t
      have hh := (surface_paired hq hr).cancel α sym
      rw [sum_eq_single_of_mem o ho] at hh
      · exact hh
      exact fun _ hx hn => old _ (mem_erase.mpr ⟨hn,hx⟩)
    exact old _ (mem_erase.mpr ⟨he,ht⟩)
  have ordered (x y z) (h : Facet D x y z) : α x y + α y z = α x z := by
    obtain ⟨t,ht,hw⟩ := surface_wedge.mpr h
    have hh := allFaces t ht
    have hz : α x y + α y z + α z x = 0 := by
      unfold Tri.sumEdges at hh
      rcases hw with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
        rw [← hh] <;> abel
    rw [sym x z,add_neg_eq_zero] at hz
    exact hz
  have clos (x y z) (h : outer D x y z) : α x y + α y z = α x z := by
    obtain ⟨xy,xz,yz,w,hw,hh,hz⟩ := h.1
    rcases face_order xy xz yz hh hz with u|u
    · exact ordered _ _ _ ⟨h,_,hw,u⟩
    have h' : outer D y x z := by
      unfold outer face contains at h ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at h ⊢
      exact h
    have q := ordered _ _ _ ⟨h',_,hw,u⟩
    rw [← q,sym x y]
    abel
  obtain ⟨p,hp⟩ := ExactRim.of_shell hs G α sym diag clos
  exact ⟨_,fun x y h => (hp x y h).trans (eq _ _ h)⟩

end CFMP7.Winding.Radii

