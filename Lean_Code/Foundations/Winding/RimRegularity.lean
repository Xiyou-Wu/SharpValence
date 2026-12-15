import Lean_Code.Foundations.Winding.EdgeConnected
import Lean_Code.Foundations.Winding.MixedCorners
import Lean_Code.Foundations.Winding.RelativeIncidence

/-! R2. The oriented link is a single chain at every rim edge. Its
initial vertex is unique, so every directed rim edge has one outgoing
boundary triangle. -/
namespace CFMP7.Winding.Radii
open Ball Ball.StarBlock
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z w : V} {ne : x ≠ y}

theorem facet_start (h : Facet D x y z) (ne : x ≠ y) (t : StarBlock D x y) :
    (minus ne t).val ≠ z := by
  obtain ⟨ho,u,hu,hp⟩ := h
  have hc : contains u x y ∧ z ∈ Set.range u := by
    obtain ⟨σ,_,rfl,rfl,rfl⟩ := hp
    exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩
  let s : StarBlock D x y := ⟨u,Finset.mem_filter.mpr ⟨hu,hc.1⟩⟩
  have he : (plus ne s).val = z := Relative.oriented_unique (D.simple _ s.mem) (s.pos ne) hp
  intro hh
  exact no_both ne (plus ne s) (he.symm ▸ ho) s t rfl (Subtype.ext (hh.trans he.symm))

inductive Forward (D : Ball.Complex V) (x y z : V) (ne : x ≠ y) : V → Prop
  | start : Forward D x y z ne z
  | next (t : StarBlock D x y) : Forward D x y z ne (plus ne t).val →
      Forward D x y z ne (minus ne t).val

theorem Forward.back (h : Qualified D) (hz : Facet D x y z) (t : StarBlock D x y)
    (hu : Forward D x y z ne (minus ne t).val) : Forward D x y z ne (plus ne t).val := by
  generalize he : (minus ne t).val = i at hu
  cases hu with
  | start => exact (facet_start hz ne t he).elim
  | next s hs =>
    obtain rfl := minus_inj h ne (Subtype.ext he : minus ne t = minus ne s)
    exact hs

theorem regular_rim (h : Qualified D) : RegularRim D := by
  intro x y z w hz hw
  have ne := hz.1.1.1
  have he : Forward D x y z ne w := by
    refine Puncture.connected h hz.1.1 hw.1.1 (Forward D x y z ne) Forward.start ?_
    intro u hu hi i him hix hiy j hjm hjx hjy hp
    let t : StarBlock D x y := ⟨u,Finset.mem_filter.mpr ⟨hu,hi⟩⟩
    have split (a : V) (ha : a ∈ Set.range u) (hx : a ≠ x) (hy : a ≠ y) :
        (plus ne t).val = a ∨ (minus ne t).val = a := by
      let v : ↥(link D x y) := ⟨a,mem_link.mpr ⟨ne,hx.symm,hy.symm,u,hu,hi,ha⟩⟩
      exact (t.split ne v ha).imp (congrArg Subtype.val) (congrArg Subtype.val)
    have h1 : Forward D x y z ne (plus ne t).val := by
      rcases split i him hix hiy with hi|hi
      · exact hi.symm ▸ hp
      exact Forward.back h hz t (hi.symm ▸ hp)
    rcases split j hjm hjx hjy with hj|hj
    · exact hj ▸ h1
    exact hj ▸ Forward.next t h1
  cases he with
  | start => rfl
  | next t ht => exact (facet_start hw ne t rfl).elim

theorem packing_of_vertex_links
    (links : ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D →
      FanConnected D ∧ ∃ o ∈ surface D, ∃ r : V → ℕ, Canonical D o r) :
    EuclideanPacking := euclideanPacking_of_boundary (fun V _ D h => ⟨regular_rim h,links V D h⟩)

end
end CFMP7.Winding.Radii
