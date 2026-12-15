import Lean_Code.Foundations.Winding.MarkedOrder

/-! R2. A connected proper lower link has exactly two transitions.
Prove uniqueness by cutting at a higher ray and using first-visit time
as a discrete coordinate along all lower rays. -/
namespace CFMP7.Winding.Radii
open Ball
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {x a b c d : V} {r : V → ℕ}

theorem Steps.crossing {n : ℕ} (h : Steps D x a b n) (P : V → Prop)
    (ha : P a) (hb : ¬P b) :
    ∃ i j, Facet D x i j ∧ P i ∧ ¬P j := by
  induction h with
  | start => exact (hb ha).elim
  | @next y z n g e ih =>
    by_cases h : P y
    · exact ⟨_,_,e,h,hb⟩
    exact ih h

theorem time_injective (hr : RegularRim D) (hf : FanConnected D) (ha : rim D x a)
    (hb : rim D x b) (hc : rim D x c) (he : time D x a b = time D x a c) :
    b = c := Steps.unique hr (he ▸ time_spec hf ha hb : Steps D x a b (time D x a c))
      (time_spec hf ha hc)

variable [Fintype V] {o : Tri V}

abbrev Lower (D : Ball.Complex V) (o : Tri V) (r : V → ℕ) :=
  LowerConnected (punctured D o) (rim D) r

theorem wedge_facet {y z : V} (h : Wedge (punctured D o) x y z) : Facet D x y z := by
  obtain ⟨_,ht,hw⟩ := h
  exact punctured_facet ht hw

theorem lower_unique_out (hr : RegularRim D) (hf : FanConnected D) (hl : Lower D o r)
    (ha : r a < r x) (hb : r x < r b) (hc : r c < r x) (hd : r x < r d)
    (h1 : Facet D x a b) (h2 : Facet D x c d) : a = c := by
  let t := time D x b
  have he (i j : V) (hj : r j < r x) (h : Facet D x i j) : t j = t i + 1 :=
    time_step hr hf h1.right h (by intro e; subst j; omega)
  have ht : ∀ i, rim D x i → r i < r x → t i ≤ t c := by
    refine hl.chain x (fun i => t i ≤ t c) ⟨c,h2.left,hc,le_rfl⟩ ?_
    intro i j hi hj hw hle
    rcases hw with hw|hw
    · have h := wedge_facet hw
      have hh := he i j hj h
      by_cases eq : t i = t c
      · have e := time_injective hr hf h1.right h.left h2.left eq
        subst i
        have := hr _ _ _ _ h h2
        subst j
        omega
      omega
    have hh := he j i hi (wedge_facet hw)
    omega
  exact time_injective hr hf h1.right h1.left h2.left
    (le_antisymm (ht a h1.left ha) (time_end hr hf h1.right h1 h2.left))

theorem lower_unique_in (hr : RegularRim D) (hf : FanConnected D) (hl : Lower D o r)
    (ha : r x < r a) (hb : r b < r x) (hc : r x < r c) (hd : r d < r x)
    (h1 : Facet D x a b) (h2 : Facet D x c d) : b = d := by
  let t := time D x a
  have he (i j : V) (hj : r j < r x) (h : Facet D x i j) : t j = t i + 1 :=
    time_step hr hf h1.left h (by intro e; subst j; omega)
  have ht : ∀ i, rim D x i → r i < r x → t d ≤ t i := by
    refine hl.chain x (fun i => t d ≤ t i) ⟨d,h2.right,hd,le_rfl⟩ ?_
    intro i j hi hj hw hle
    rcases hw with hw|hw
    · have hh := he i j hj (wedge_facet hw)
      omega
    have h := wedge_facet hw
    have hh := he j i hi h
    by_cases eq : t i = t d
    · have e := time_injective hr hf h1.left h.right h2.right eq
      subst i
      have := hr _ _ _ _ h.rotate.rotate h2.rotate.rotate
      subst j
      omega
    omega
  have hb' := he a b hb h1
  have hd' := he c d hd h2
  have ha' : t a = 0 := time_start _ _ _
  have hh := ht b h1.right hb
  exact time_injective hr hf h1.left h1.right h2.right (show t b = t d by omega)

def between (r : V → ℕ) (x y z : V) :=
  (r y < r x ∧ r x < r z) ∨ (r z < r x ∧ r x < r y)

def Tri.mid (r : V → ℕ) (t : Tri V) :=
  if between r t.a t.b t.c then t.a else if between r t.b t.c t.a then t.b else t.c

variable {t u : Tri V}

omit [Fintype V] in
theorem Tri.mid_has (t : Tri V) (r : V → ℕ) : t.has (t.mid r) := by
  unfold Tri.has Tri.mid
  split_ifs <;> tauto

theorem Tri.mid_iff (hl : Lower D o r) (ht : t ∈ punctured D o)
    (hw : t.wedge x a b) : t.mid r = x ↔ between r x a b := by
  have hh := punctured_facet ht hw
  have h1 := hl.distinct _ _ hh.left
  have h2 := hl.distinct _ _ hh.right
  have h3 := hl.distinct _ _ hh.opposite
  rcases hw with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    unfold Tri.mid between <;> split_ifs <;> grind

theorem free_wedge (hx : x ∈ free o) (hf : Facet D x a b) :
    Wedge (punctured D o) x a b := by
  rcases puncture_label o _ _ _ hf with hh|hh
  · exact hh
  have hn := (Finset.mem_filter.mp hx).2
  exact (hn (by unfold Tri.has; unfold Tri.wedge Tri.rev at hh; grind)).elim

theorem mixed_unique (hr : RegularRim D) (hf : FanConnected D) (hl : Lower D o r)
    (ht : t ∈ punctured D o) (hu : u ∈ punctured D o)
    (hw : t.wedge x a b) (hw' : u.wedge x c d)
    (hm : between r x a b) (hm' : between r x c d)
    (he : r a < r x ↔ r c < r x) : t = u := by
  have h1 := punctured_facet ht hw
  have h2 := punctured_facet hu hw'
  rcases hm with ⟨ha,hb⟩|⟨hb,ha⟩ <;> rcases hm' with ⟨hc,hd⟩|⟨hd,hc⟩
  · obtain rfl := lower_unique_out hr hf hl ha hb hc hd h1 h2
    exact punctured_unique hr ht hu hw hw'
  · omega
  · omega
  obtain rfl := lower_unique_in hr hf hl ha hb hc hd h1 h2
  obtain rfl := hr _ _ _ _ h1.rotate.rotate h2.rotate.rotate
  exact punctured_unique hr ht hu hw hw'

theorem unique_starter (ht : t ∈ punctured D o) (hw : t.wedge x a b)
    (hw' : t.wedge x c d) : a = c := by
  obtain ⟨ha,hb,hc,_⟩ := (mem_surface.mp (Finset.mem_erase.mp ht).2).1.1.1
  unfold Tri.wedge at hw hw'
  grind

theorem two_middle (hr : RegularRim D) (hf : FanConnected D) (hl : Lower D o r)
    (hx : x ∈ free o) (ha : rim D x a) (hb : rim D x b)
    (h1 : r a < r x) (h2 : r x < r b) :
    ((punctured D o).filter (fun t => t.mid r = x)).card = 2 := by
  obtain ⟨_,hab⟩ := hf _ _ _ ha hb
  obtain ⟨_,hba⟩ := hf _ _ _ hb ha
  obtain ⟨i,j,hij,hi,hj⟩ := hab.crossing (fun k => r k < r x) h1 h2.not_gt
  obtain ⟨k,l,hkl,hk,hl'⟩ := hba.crossing (fun k => r x < r k) h2 h1.not_gt
  have hj' : r x < r j := (hl.distinct _ _ hij.right).lt_or_gt.resolve_right hj
  have hl'' : r l < r x := (hl.distinct _ _ hkl.right).lt_or_gt.resolve_left hl'
  obtain ⟨t,ht,hw⟩ := free_wedge hx hij
  obtain ⟨u,hu,hw'⟩ := free_wedge hx hkl
  have hm : between r x i j := Or.inl ⟨hi,hj'⟩
  have hm' : between r x k l := Or.inr ⟨hl'',hk⟩
  have hne : t ≠ u := by
    rintro rfl
    obtain rfl := unique_starter ht hw hw'
    omega
  suffices (punctured D o).filter (fun t => t.mid r = x) = {t,u} by
    rw [this,Finset.card_pair hne]
  ext v
  simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hv,he⟩
    have hh := v.mid_has r
    rw [he] at hh
    obtain ⟨p,q,hv'⟩ := Tri.has_wedge hh
    have hp := (Tri.mid_iff hl hv hv').mp he
    by_cases h : r p < r x
    · exact Or.inl (mixed_unique hr hf hl hv ht hv' hw hp hm (by tauto))
    exact Or.inr (mixed_unique hr hf hl hv hu hv' hw' hp hm' (by omega))
  rintro (rfl|rfl)
  · exact ⟨ht,(Tri.mid_iff hl ht hw).mpr hm⟩
  exact ⟨hu,(Tri.mid_iff hl hu hw').mpr hm'⟩

structure Canonical (D : Ball.Complex V) (o : Tri V) (r : V → ℕ) : Prop where
  lower : Lower D o r
  before : ∀ i ∈ free o, ∃ a b, Facet D i a b ∧ r a < r i ∧ r b < r i
  after : ∀ i ∈ free o, ∃ c, rim D i c ∧ r i < r c

def Canonical.bipolar (h : Canonical D o r) (hr : RegularRim D) (hf : FanConnected D) :
    Bipolar (punctured D o) (free o) where
  rank := r
  middle := Tri.mid r
  mem t _ := t.mid_has _
  before := by
    intro t ht
    obtain ⟨i,j,hw⟩ := Tri.has_wedge (t.mid_has r)
    have hm := (Tri.mid_iff h.lower ht hw).mp rfl
    rcases hm with hm|hm
    · exact ⟨i,by unfold Tri.has; unfold Tri.wedge at hw; tauto,hm.1⟩
    exact ⟨j,by unfold Tri.has; unfold Tri.wedge at hw; tauto,hm.1⟩
  twice := by
    intro i hi
    obtain ⟨a,b,ha,h1,_⟩ := h.before i hi
    obtain ⟨c,hc,h2⟩ := h.after i hi
    exact two_middle hr hf h.lower hi ha.left hc h1 h2
  lower := by
    intro i hi
    obtain ⟨a,b,ha,h1,h2⟩ := h.before i hi
    obtain ⟨t,ht,hw⟩ := free_wedge hi ha
    refine ⟨t,ht,by unfold Tri.has; unfold Tri.wedge at hw; tauto,?_⟩
    have he : t.mid r ≠ i := by
      rw [Ne,Tri.mid_iff h.lower ht hw]
      unfold between
      omega
    have hm := t.mid_has r
    unfold Tri.has at hm
    unfold Tri.wedge at hw
    grind

theorem Canonical.mesh (h : Canonical D o r) (hq : Qualified D)
    (hr : RegularRim D) (hf : FanConnected D) (ho : o ∈ surface D) : ∃ p, Mesh D p :=
  marked_mesh hq hr hf ho (h.bipolar hr hf) h.lower

def OrderedBoundary := ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D →
  RegularRim D ∧ FanConnected D ∧ ∃ o ∈ surface D, ∃ r : V → ℕ, Canonical D o r

theorem euclideanPacking_of_boundary (h : OrderedBoundary) : EuclideanPacking := by
  intro V _ D hd
  obtain ⟨hr,hf,o,ho,r,hc⟩ := h V D hd
  exact hc.mesh hd hr hf ho

end
end CFMP7.Winding.Radii
