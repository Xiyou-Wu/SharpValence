import Lean_Code.Foundations.Winding.PlanarIndex

/-! R2. Signed incidence and local positive orientation force support of
the outer triangle and emptiness of every bounded open face. -/
namespace CFMP7.Winding.Radii
open PlaneCircle Filter
open scoped Classical Topology
noncomputable section

variable {V : Type} {p : V → PlaneCircle} {a b c q : PlaneCircle}
  {F : Finset (Tri V)} {o : Tri V}

def blend (a b : PlaneCircle) (t : ℝ) : PlaneCircle :=
  ⟨(1-t)*a.x+t*b.x,(1-t)*a.y+t*b.y,1,zero_lt_one⟩

theorem area_blend (a b c d : PlaneCircle) (t : ℝ) :
    area a b (blend c d t) = (1-t)*area a b c + t*area a b d := by
  unfold area blend
  ring

theorem area_self (a b : PlaneCircle) : area a b a = 0 := by simp [area]
theorem area_last (a b : PlaneCircle) : area a b b = 0 := by unfold area; ring

theorem area_pos_near (c : PlaneCircle) (h : 0 < area a b q) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < area a b (blend q c t) := by
  have he : Continuous (fun t => (1-t)*area a b q + t*area a b c) := by fun_prop
  simp only [area_blend]
  exact ((he.tendsto 0).eventually (lt_mem_nhds (by simpa using h))).filter_mono
    nhdsWithin_le_nhds

theorem near_face (h : 0 < area a b c) :
    ∃ d, ∀ᶠ t in 𝓝[>] (0:ℝ), interior (blend a d t) a b c := by
  let d := blend b c (1/2)
  have he := h
  rw [area_cycle] at he
  have he' := he
  rw [area_cycle] at he'
  refine ⟨d,?_⟩
  filter_upwards [self_mem_nhdsWithin,area_pos_near d he] with t ht ht'
  change 0 < t at ht
  refine ⟨?_,ht',?_⟩
  · rw [area_blend,area_self,area_blend,area_last]
    nlinarith only [mul_pos ht h]
  rw [area_blend,area_last,area_blend,area_self]
  nlinarith only [mul_pos ht he']

theorem Tri.wedge_strict {t : Tri V} {x y z : V}
    (h : t.wedge x y z) : t.strictAt p q ↔ interior q (p x) (p y) (p z) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    unfold Tri.strictAt interior <;> tauto

theorem Tri.wedge_sign {t : Tri V} {x y z : V}
    (h : t.wedge x y z) : t.sign p = area (p x) (p y) (p z) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · exact area_cycle _ _ _
  · exact (area_cycle _ _ _).symm

theorem Tri.forbid (t : Tri V) (p : V → PlaneCircle) :
    ¬ t.strictAt p (p t.a) := fun h => h.1.ne' (area_self _ _)

structure FlatDisk (F : Finset (Tri V)) (o : Tri V) (p : V → PlaneCircle) : Prop where
  bound : Boundary F o
  pos : ∀ t ∈ F, 0 < t.sign p
  full : ∀ x, ∃ y z, Wedge F x y z

theorem FlatDisk.proximity (h : FlatDisk F o p) (x : V) :
    ∃ (i : Tri V) (d : PlaneCircle), i ∈ F ∧ ¬i.strictAt p (p x) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), i.strictAt p (blend (p x) d t) := by
  obtain ⟨y,z,i,hi,hw⟩ := h.full x
  obtain ⟨d,hd⟩ := near_face ((h.pos i hi).trans_eq (Tri.wedge_sign hw))
  refine ⟨i,d,hi,fun hh => ((Tri.wedge_strict hw).mp hh).1.ne' (area_self _ _),?_⟩
  exact hd.mono (fun _ ht => (Tri.wedge_strict hw).mpr ht)

theorem FlatDisk.empty (h : FlatDisk F o p) {x y z : V} (hw : Wedge F x y z) (w : V) :
    ¬interior (p w) (p x) (p y) (p z) := by
  obtain ⟨i,d,hi,hne,hd⟩ := h.proximity w
  obtain ⟨j,hj,hj'⟩ := hw
  rintro ⟨h1,h2,h3⟩
  obtain ⟨t,ht,ht1,ht2,ht3⟩ := (hd.and ((area_pos_near d h1).and
    ((area_pos_near d h2).and (area_pos_near d h3)))).exists
  have he := h.bound.unique h.pos hi hj ht ((Tri.wedge_strict hj').mpr ⟨ht1,ht2,ht3⟩)
  subst j
  exact hne ((Tri.wedge_strict hj').mpr ⟨h1,h2,h3⟩)

private theorem edge_proj (a b q : PlaneCircle) :
    proj (a.y-b.y) (b.x-a.x) q = area a b q - (a.x*b.y-a.y*b.x) := by
  unfold area proj
  ring

theorem FlatDisk.support (h : FlatDisk F o p)
    (ha : 0 ≤ area a b (p o.a)) (hb : 0 ≤ area a b (p o.b)) (hc : 0 ≤ area a b (p o.c))
    (x : V) : 0 ≤ area a b (p x) := by
  by_contra! hneg
  have hS : a.y-b.y ≠ 0 ∨ b.x-a.x ≠ 0 := by
    by_contra! he
    unfold area at hneg
    rw [he.2,sub_eq_zero.mp he.1] at hneg
    linarith
  obtain ⟨i,d,hi,_,hd⟩ := h.proximity x
  obtain ⟨t,ht,hn⟩ := (hd.and (area_pos_near d
    (show 0 < area b a (p x) by rw [area_reverse a b]; exact neg_pos.mpr hneg))).exists
  rw [area_reverse a b] at hn
  exact h.bound.probe h.pos hi ht hS
    (by rw [edge_proj,edge_proj]; linarith)
    (by rw [edge_proj,edge_proj]; linarith)
    (by rw [edge_proj,edge_proj]; linarith)

theorem FlatDisk.outer_face (h : FlatDisk F o p) (x : V) :
    PlaneFace (p o.a) (p o.c) (p o.b) (p x) := by
  obtain ⟨_,_,i,hi,_⟩ := h.full x
  have hs := h.bound.sign h.pos ⟨i,hi⟩
  unfold Tri.sign at hs
  have ht := hs
  rw [area_cycle] at ht
  have hu := ht
  rw [area_cycle] at hu
  right
  refine ⟨?_,?_,?_,?_⟩
  · rw [area_reverse (p o.c),area_cycle]; linarith
  · rw [area_reverse (p o.b),neg_nonpos]
    exact h.support ht.le (area_self _ _).ge (area_last _ _).ge x
  · rw [area_reverse (p o.a),neg_nonpos]
    exact h.support (area_self _ _).ge (area_last _ _).ge hs.le x
  rw [area_reverse (p o.c),neg_nonpos]
  exact h.support (area_last _ _).ge hu.le (area_self _ _).ge x

theorem FlatDisk.bounded_face (h : FlatDisk F o p) {x y z : V} (hw : Wedge F x y z) (w : V) :
    PlaneFace (p x) (p y) (p z) (p w) := by
  have he := h.empty hw w
  obtain ⟨i,hi,hw⟩ := hw
  left
  refine ⟨(h.pos i hi).trans_eq (Tri.wedge_sign hw),?_⟩
  unfold interior at he
  by_contra! hn
  exact he hn

end
end CFMP7.Winding.Radii
