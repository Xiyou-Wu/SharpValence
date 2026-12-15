import Lean_Code.Foundations.Winding.SupportCones
import Lean_Code.Foundations.Combinatorics.OrientedLink

/-! R2. Strict supporting triangles imply that distinct edges have disjoint
relative interiors. A tangent chord with different endpoints is exterior. -/
namespace CFMP7.Winding
open Ball Spec
noncomputable section

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {x a b c y u v : V}

theorem Facet.off (h : Facet D x a b) (hp : Facing D p) :
    ∃ c, 0 < faceSide p x a b c := by
  obtain ⟨ho,t,ht,σ,hs,rfl,rfl,rfl⟩ := h
  have hh := (D.simple t ht).comp σ.injective
  exact ⟨_,(hp t ht _ _ _ ⟨σ,hs,rfl,rfl,rfl⟩ ho).2 (t (σ 3))
    (hh.ne (by decide)) (hh.ne (by decide)) (hh.ne (by decide))⟩

theorem Facet.inj (h : Facet D x a b) (hp : Facing D p) : p x ≠ p a := by
  intro he
  obtain ⟨c,hc⟩ := h.off hp
  have e : faceSide p x a b c = faceSide p x x b c := by unfold faceSide; rw [he]
  rw [e] at hc
  have hz : faceSide p x x b c = 0 := by
    unfold faceSide det4
    exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 1) (by decide) rfl
  exact hc.ne' hz

private theorem tangent_in_face (hp : Facing D p) (h : Facet D x a b)
    {r : V3} (hy : y = a ∨ y = b)
    (h1 : Tangent (p x) (p y) r) (h2 : Tangent (p u) (p v) r) :
    u = x ∨ u = a ∨ u = b := by
  by_contra! hne
  let F := lastRow (Ball.lift (p x)) (Ball.lift (p a)) (Ball.lift (p b))
  have hz : F (Ball.lift r) = 0 := by
    obtain ⟨s,t,_,_,hs,hr,_⟩ := h1
    have e1 : F (Ball.lift (p x)) = 0 := by
      change faceSide p x a b x = 0
      unfold faceSide det4
      exact Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 3) (by decide) rfl
    have e2 : F (Ball.lift (p y)) = 0 := by
      change faceSide p x a b y = 0
      unfold faceSide det4
      rcases hy with rfl|rfl
      · exact Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 3) (by decide) rfl
      · exact Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := 3) (by decide) rfl
    rw [hr,lift_chord hs,map_add,map_smul,map_smul,e1,e2,smul_zero,smul_zero,add_zero]
  obtain ⟨s,t,hs,ht,he,hr,_⟩ := h2
  rw [hr,lift_chord he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  exact (add_pos_of_pos_of_nonneg
    (mul_pos hs (h.strict hp hne.1 hne.2.1 hne.2.2))
    (mul_nonneg ht.le (h.sign hp v))).ne' hz

theorem Facing.distinct (hp : Facing D p) (hb : Balanced D)
    {r : V3} (ha : rim D x a) (h1 : Tangent (p x) (p a) r)
    (h2 : Tangent (p u) (p v) r) : u = x ∨ u = a := by
  obtain ⟨⟨b,hb'⟩,⟨c,hc⟩⟩ := hb _ _ ha
  have hbc : b ≠ c := by
    rintro rfl
    obtain ⟨z,hz⟩ := hb'.off hp
    rw [side_flip] at hz
    exact (hc.sign hp z).not_gt (neg_pos.mp hz)
  have f := tangent_in_face hp hb' (Or.inl rfl) h1 h2
  have g := tangent_in_face hp hc (Or.inr rfl) h1 h2
  grind

theorem Tangent.exterior {x y r : V3} (h : Tangent x y r) (hne : x ≠ y) :
    1 < dot x x := by
  obtain ⟨a,b,ha,hb,hs,hr,h1,h2⟩ := h
  have hnr : x ≠ r := by
    intro he
    apply hne
    funext j
    have e := congrFun (he.trans hr) j
    unfold chord at e
    apply mul_left_cancel₀ hb.ne'
    linarith only [e,congrArg (fun t => t * x j) hs]
  have hu : dot r r = 1 := by
    conv_lhs => rhs; rw [hr]
    rw [dot_right,h1,h2]
    linarith only [hs]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hnr
  have hpos : 0 < ∑ j, (x j - r j)^2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _,sq_pos_of_ne_zero
      (sub_ne_zero.mpr hi)⟩
  simp [dot,Fin.sum_univ_succ] at hu h1 hpos ⊢
  linarith only [hu,h1,hpos]

variable [Fintype V]

theorem Facing.centeredType {E : Type} [Fintype E] {e : E → V × V} {r : E → V3}
    (hp : Facing D p) (h : Qualified D) (hc : Centered p e r)
    (hi : ∀ x y, rim D x y → ∃ j, e j = (x,y)) : CenteredType D p e r := by
  have hb : Balanced D := Ball.balanced h
  have hr (x : V) : ∃ a, rim D x a := h.2.1 x
  refine ⟨hc,?_,hi,fun _ _ _ _ _ ha _ h1 h2 => hp.distinct hb ha h1 h2,
    hp.edgeCones hb hr⟩
  intro x
  obtain ⟨a,ha⟩ := hr x
  obtain ⟨b,hb'⟩ := (hb _ _ ha).1
  obtain ⟨i,he⟩ := hi _ _ ha
  have ht : Tangent (p x) (p a) (r i) := by simpa [he] using hc.tangent i
  exact ht.exterior (hb'.inj hp)

theorem Facing.mesh {E : Type} [Fintype E] {e : E → V × V} {r : E → V3}
    (hp : Facing D p) (h : Qualified D) (hc : Centered p e r)
    (hi : ∀ x y, rim D x y → ∃ j, e j = (x,y)) : Mesh D p :=
  (hp.centeredType h hc hi).mesh hp

end
end CFMP7.Winding
