import Lean_Code.Foundations.Winding.PlanarStars

/-! R2. Strict disk overlap persists under a perturbation into the outer
triangle and away from every line through a pair of centers. -/
namespace CFMP7.Winding.Radii
open PlaneCircle Filter
open scoped Classical Topology
noncomputable section

variable {V : Type} {p : V → PlaneCircle} {a b c q : PlaneCircle}
  {F : Finset (Tri V)} {o : Tri V}

def stable (P : PlaneCircle → Prop) :=
  ∀ q d, P q → ∀ᶠ t in 𝓝[>] (0:ℝ), P (blend q d t)

theorem stable.and {P Q : PlaneCircle → Prop} (hp : stable P) (hq : stable Q) :
    stable (fun q => P q ∧ Q q) :=
  fun x d h => (hp x d h.1).and (hq x d h.2)

theorem stable.covers (a : PlaneCircle) : stable (covers a) := by
  intro q d h
  have he : Continuous (fun t => dist2 a (blend q d t)) := by
    unfold dist2 blend
    fun_prop
  have hz : dist2 a (blend q d 0) < a.r^2 := by simpa [dist2,blend,covers] using h
  exact ((he.tendsto 0).eventually (gt_mem_nhds hz)).filter_mono nhdsWithin_le_nhds

theorem stable.face (a b c : PlaneCircle) : stable (fun q => interior q a b c) :=
  fun _ d h => (area_pos_near d h.1).and
    ((area_pos_near d h.2.1).and (area_pos_near d h.2.2))

theorem stable.avoid (a b : PlaneCircle) : stable (fun q => area a b q ≠ 0) := by
  intro q d h
  rcases h.lt_or_gt with h|h
  · have hh : 0 < area b a q := by rw [area_reverse a b]; exact neg_pos.mpr h
    exact (area_pos_near d hh).mono (fun t ht => by
      rw [area_reverse a b] at ht
      exact (neg_pos.mp ht).ne)
  exact (area_pos_near d h).mono (fun t ht => ht.ne')

theorem perturb (p : V → PlaneCircle) (s : Finset (V × V)) (P : PlaneCircle → Prop)
    (hp : stable P) (hne : ∃ q, P q) : ∃ q, P q ∧
      ∀ e ∈ s, ∀ k, 0 < area (p e.1) (p e.2) (p k) → area (p e.1) (p e.2) q ≠ 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty => simpa
  | @insert e s _ ih =>
    by_cases h : ∃ k, 0 < area (p e.1) (p e.2) (p k)
    · obtain ⟨k,hk⟩ := h
      have he : ∃ q, P q ∧ area (p e.1) (p e.2) q ≠ 0 := by
        obtain ⟨q,hq⟩ := hne
        by_cases he : area (p e.1) (p e.2) q = 0
        · obtain ⟨t,ht,ht'⟩ := ((hp q (p k) hq).and
            (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin)).exists
          exact ⟨_,ht,by rw [area_blend,he,mul_zero,zero_add]; exact (mul_pos ht' hk).ne'⟩
        exact ⟨q,hq,he⟩
      obtain ⟨q,⟨hq,hq'⟩,hv⟩ := ih _ (hp.and (stable.avoid _ _)) he
      refine ⟨q,hq,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact fun _ _ => hq'
      exact hv i hi
    obtain ⟨q,hq,hv⟩ := ih _ hp hne
    refine ⟨q,hq,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact fun k hk => (h ⟨k,hk⟩).elim
    exact hv i hi

theorem overlap (h : gap a b < 0) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    covers a (blend a b t) ∧ covers b (blend a b t) := by
  have ha := a.pos
  have hb := b.pos
  have hab := add_pos ha hb
  let t := a.r/(a.r+b.r)
  have ht : 0 < t := div_pos ha hab
  have ht' : t < 1 := (div_lt_one hab).mpr (by linarith)
  have hd : dist2 a b < (a.r+b.r)^2 := by unfold gap at h; unfold dist2; linarith
  refine ⟨t,ht,ht',?_,?_⟩
  · have he : dist2 a (blend a b t) = t^2*dist2 a b := by unfold dist2 blend; ring
    rw [covers,he]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hd (sq_pos_of_pos ht))
    rw [← mul_pow,show t*(a.r+b.r) = a.r from div_mul_cancel₀ _ hab.ne']
  have he : dist2 b (blend a b t) = (1-t)^2*dist2 a b := by unfold dist2 blend; ring
  rw [covers,he]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left hd (sq_pos_of_pos (sub_pos.mpr ht')))
  rw [← mul_pow,sub_mul,one_mul,show t*(a.r+b.r) = a.r from div_mul_cancel₀ _ hab.ne']
  ring

theorem interior_blend (hq : 0 ≤ area a b q) {d : PlaneCircle} (hd : 0 < area a b d)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : 0 < area a b (blend q d t) := by
  rw [area_blend]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_pos.mpr ht').le hq) (mul_pos ht hd)

theorem FlatDisk.probe_inside [Fintype V] (h : FlatDisk F o p) {x y : V}
    (hne : gap (p x) (p y) < 0) :
    ∃ q, generic p q ∧ o.strictAt p q ∧ covers (p x) q ∧ covers (p y) q := by
  obtain ⟨u,hu,hu',hx,hy⟩ := overlap hne
  let q := blend (p x) (p y) u
  obtain ⟨_,_,i,hi,_⟩ := h.full x
  have hs := h.bound.sign h.pos ⟨i,hi⟩
  obtain ⟨d,hd⟩ := near_face hs
  obtain ⟨v,hv⟩ := hd.exists
  let m := blend (p o.a) d v
  obtain ⟨t,⟨ht,ht'⟩,hx',hy'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (((stable.covers (p x)).and
      (stable.covers (p y))) q m ⟨hx,hy⟩)).exists
  have hmid {a b : PlaneCircle} (ha : 0 ≤ area a b (p o.a)) (hb : 0 ≤ area a b (p o.b))
      (hc : 0 ≤ area a b (p o.c)) : 0 ≤ area a b q := by
    unfold q
    rw [area_blend]
    exact add_nonneg (mul_nonneg (sub_pos.mpr hu').le (h.support ha hb hc x))
      (mul_nonneg hu.le (h.support ha hb hc y))
  have hs' := hs
  unfold Tri.sign at hs hs'
  rw [area_cycle] at hs'
  have hs'' := hs'
  rw [area_cycle] at hs''
  have hp : o.strictAt p (blend q m t) :=
    ⟨interior_blend (hmid (area_self _ _).ge (area_last _ _).ge hs.le) hv.1 ht ht',
      interior_blend (hmid hs'.le (area_self _ _).ge (area_last _ _).ge) hv.2.1 ht ht',
      interior_blend (hmid (area_last _ _).ge hs''.le (area_self _ _).ge) hv.2.2 ht ht'⟩
  obtain ⟨z,hz,hg⟩ := perturb p Finset.univ _
    ((stable.face (p o.a) (p o.b) (p o.c)).and ((stable.covers (p x)).and
      (stable.covers (p y)))) ⟨_,hp,hx',hy'⟩
  exact ⟨z,fun a b => hg (a,b) (Finset.mem_univ _),hz⟩

theorem Contacts.common (h : Contacts F p) {x y : V} {t : Tri V}
    (ht : t ∈ F) (hx : t.has x) (hy : t.has y) (hne : x ≠ y) : gap (p x) (p y) = 0 := by
  obtain ⟨i,j,hw⟩ := Tri.has_wedge hx
  have hh : Wedge F x i j := ⟨t,ht,hw⟩
  have he : y = i ∨ y = j := by
    unfold Tri.has at hy
    unfold Tri.wedge at hw
    grind
  rcases he with rfl|rfl
  · exact h _ _ _ hh
  have h' := h _ _ _ hh.rotate.rotate
  unfold gap at h' ⊢
  linarith only [h']

theorem FlatDisk.separate [Fintype V] (h : FlatDisk F o p) (ht : Contacts F p)
    (x y : V) (hne : x ≠ y) : 0 ≤ gap (p x) (p y) := by
  by_contra! hneg
  obtain ⟨q,hg,hq,hx,hy⟩ := h.probe_inside hneg
  obtain ⟨i,hi,hix,hi'⟩ := h.disk_in_star ht hg hq hx
  obtain ⟨j,hj,hjy,hj'⟩ := h.disk_in_star ht hg hq hy
  have he := h.bound.unique h.pos hi hj hi' hj'
  subst j
  exact hneg.ne (ht.common hi hix hjy hne)

end
end CFMP7.Winding.Radii
