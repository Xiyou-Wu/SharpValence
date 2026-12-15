import Lean_Code.Foundations.Winding.Centering

/-! R2. Derive all edge cones by projecting the oriented boundary link.
No hypothesis about the embedding, connectedness or winding of this link is used. -/
namespace CFMP7.Winding
open Ball Spec
noncomputable section
open scoped Classical

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {x a b c y : V}

def Facet (D : Ball.Complex V) (x a b : V) : Prop :=
  outer D x a b ∧ ∃ t ∈ D.blocks, oriented t x a b

def Balanced (D : Ball.Complex V) : Prop :=
  ∀ x a, rim D x a → (∃ b, Facet D x a b) ∧ (∃ c, Facet D x c a)

theorem Facet.left (h : Facet D x a b) : rim D x a := ⟨_, h.1⟩

theorem flip_outer (h : outer D x a b) : outer D x b a := by
  obtain ⟨⟨hxa,hxb,hab,t,ht,⟨hx,ha⟩,hb⟩,u,⟨hu,⟨hux,hua⟩,hub⟩,he⟩ := h
  exact ⟨⟨hxb,hxa,hab.symm,t,ht,⟨hx,hb⟩,ha⟩,u,⟨hu,⟨hux,hub⟩,hua⟩,
    fun v hv => he v ⟨hv.1,⟨hv.2.1.1,hv.2.2⟩,hv.2.1.2⟩⟩

theorem Facet.right (h : Facet D x a b) : rim D x b := ⟨_, flip_outer h.1⟩

theorem Facet.sign (h : Facet D x a b) (hp : Facing D p) (y : V) :
    0 ≤ faceSide p x a b y := by
  obtain ⟨ho,t,ht,ht'⟩ := h
  exact (hp t ht x a b ht' ho).1 y

theorem Facet.strict (h : Facet D x a b) (hp : Facing D p)
    (hyx : y ≠ x) (hya : y ≠ a) (hyb : y ≠ b) : 0 < faceSide p x a b y := by
  obtain ⟨ho,t,ht,ht'⟩ := h
  exact (hp t ht x a b ht' ho).2 y hyx hya hyb

private def vol (u v w : V3) :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
    u 2 * (v 0 * w 1 - v 1 * w 0)

private theorem side_vol (p : V → V3) (x a b c : V) :
    faceSide p x a b c = vol (p a - p x) (p b - p x) (p c - p x) := by
  unfold faceSide det4
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Ball.lift, Matrix.submatrix_apply,
    Fin.succAbove, vol]
  ring

theorem side_flip (p : V → V3) (x a b c : V) :
    faceSide p x a b c = -faceSide p x b a c := by
  simp only [side_vol, vol]
  ring

theorem side_rev (p : V → V3) (x a b c : V) :
    faceSide p x a b c = -faceSide p x a c b := by
  simp only [side_vol, vol]
  ring

theorem side_cycle (p : V → V3) (x a b c : V) :
    faceSide p x a b c = faceSide p x b c a := by
  rw [side_flip, side_rev p x b a c, neg_neg]

private theorem vol_expand (u v w z : V3) (i : Fin 3) :
    vol u v w * z i = vol v w z * u i - vol u w z * v i + vol u v z * w i := by
  fin_cases i <;> simp [vol] <;> ring

theorem Facet.uniqueLeft (hp : Facing D p) (h : Facet D x a b) (k : Facet D x c b) :
    a = c := by
  by_contra hne
  have hh := h.strict hp k.1.1.1.symm (Ne.symm hne) k.1.1.2.2.1
  rw [side_cycle, side_flip] at hh
  exact (k.sign hp a).not_gt (neg_pos.mp hh)

theorem Facing.transition [Fintype V] (hp : Facing D p) (hb : Balanced D)
    (hr : rim D x a) (hn : ¬rim D x y) (hne : x ≠ y) :
    ∃ b c, Facet D x b c ∧ 0 < faceSide p x a b y ∧ faceSide p x a c y ≤ 0 := by
  let S := {b : V // rim D x b ∧ 0 < faceSide p x a b y}
  have step (b : S) : ∃ c, Facet D x b.val c := (hb _ _ b.property.1).1
  choose f hf using step
  by_contra! hno
  let g : S → S := fun b =>
    ⟨f b,(hf b).right,hno _ _ (hf b) b.property.2⟩
  have hi : Function.Injective g := by
    intro b c he
    have e : f b = f c := congrArg Subtype.val he
    exact Subtype.ext (Facet.uniqueLeft hp (hf b) (e.symm ▸ hf c : Facet D x c.val (f b)))
  obtain ⟨b,hb'⟩ := (hb _ _ hr).1
  have pos := hb'.strict hp hne.symm (fun e => hn (e.symm ▸ hr))
    (fun e => hn (e.symm ▸ hb'.right))
  obtain ⟨c,hc⟩ := Finite.surjective_of_injective hi ⟨b,hb'.right,pos⟩
  have e : f c = b := congrArg Subtype.val hc
  have eq := Facet.uniqueLeft hp (hf c) (e.symm ▸ hb' : Facet D x a (f c))
  have hs := c.property.2
  rw [eq] at hs
  linarith only [hs,side_flip p x a a y]

private theorem cone_three (hp : Facing D p) (hf : Facet D x b c)
    (hr : rim D x a) (hy : 0 < faceSide p x a b y) (hz : faceSide p x a c y ≤ 0) :
    ∃ (s : Finset V) (w : V → ℝ), s.Nonempty ∧
    (∀ i ∈ s, rim D x i ∧ 0 < w i) ∧
    ∀ j, p y j - p x j = ∑ i ∈ s, w i * (p i j - p x j) := by
  have hab : a ≠ b := by
    rintro rfl
    linarith only [hy, side_flip p x a a y]
  have hac : a ≠ c := by
    rintro rfl
    rw [side_flip] at hy
    exact (hf.sign hp y).not_gt (neg_pos.mp hy)
  have hbc := hf.1.1.2.2.1
  have hax : a ≠ x := (Classical.choose_spec hr).1.1.symm
  let d := faceSide p x a b c
  have hd : 0 < d := by
    unfold d
    rw [side_cycle]
    exact hf.strict hp hax hab hac
  let s : Finset V := {a,b,c}
  let w (i : V) := if i = a then faceSide p x b c y / d
    else if i = b then -faceSide p x a c y / d else faceSide p x a b y / d
  have hw (i : V) : 0 ≤ w i := by
    unfold w
    split
    · exact div_nonneg (hf.sign hp y) hd.le
    split
    · exact div_nonneg (neg_nonneg.mpr hz) hd.le
    exact div_nonneg hy.le hd.le
  refine ⟨s.filter (fun i => 0 < w i),w,⟨c,Finset.mem_filter.mpr
    ⟨by simp [s], by simpa [w,hac.symm,hbc.symm] using div_pos hy hd⟩⟩,?_,?_⟩
  · intro i hi
    obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hi
    refine ⟨?_,hp'⟩
    simp [s] at hs
    rcases hs with rfl|rfl|rfl
    · exact hr
    · exact hf.left
    · exact hf.right
  intro j
  rw [Finset.sum_filter]
  have eq (i : V) : (if 0 < w i then w i * (p i j - p x j) else 0) =
      w i * (p i j - p x j) := by
    split
    · rfl
    · rename_i h
      rw [le_antisymm (le_of_not_gt h) (hw i),zero_mul]
  simp only [eq]
  simp [s,w,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  field_simp
  have he := vol_expand (p a - p x) (p b - p x) (p c - p x) (p y - p x) j
  simp only [← side_vol,Pi.sub_apply] at he
  unfold d
  linarith only [he]

theorem Facing.edgeCones [Fintype V] (hp : Facing D p) (hb : Balanced D)
    (h : ∀ x, ∃ a, rim D x a) : EdgeCones D p := by
  intro x y he
  by_cases hr : rim D x y
  · exact ⟨{y},fun _ => 1,Finset.singleton_nonempty _,
      fun i hi => by simpa [Finset.mem_singleton.mp hi] using hr,fun j => by simp⟩
  obtain ⟨a,ha⟩ := h x
  obtain ⟨_,_,hf,hy,hz⟩ := hp.transition hb ha hr he
  exact cone_three hp hf ha hy hz

end
end CFMP7.Winding
