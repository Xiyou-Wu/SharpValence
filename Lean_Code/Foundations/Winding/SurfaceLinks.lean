import Lean_Code.Foundations.Winding.MarkedSurface

/-! R2. Derive link prefix sets by first-visit times in the marked
oriented boundary. The cut is chosen immediately after the omitted face. -/
namespace CFMP7.Winding.Radii
open Ball
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {x a b c y z : V}

inductive Steps (D : Ball.Complex V) (x a : V) : V → ℕ → Prop
  | start : Steps D x a a 0
  | next {y z n} : Steps D x a y n → Facet D x y z → Steps D x a z (n+1)

def FanConnected (D : Ball.Complex V) := ∀ x a b, rim D x a → rim D x b →
  ∃ n, Steps D x a b n

theorem Steps.unique (hr : RegularRim D) {n : ℕ} (h : Steps D x a y n)
    (k : Steps D x a z n) : y = z := by
  induction h generalizing z with
  | start => cases k; rfl
  | next h f ih =>
    cases k with
    | next g e =>
      obtain rfl := ih g
      exact hr _ _ _ _ f e

def time (D : Ball.Complex V) (x a y : V) : ℕ :=
  if h : ∃ n, Steps D x a y n then Nat.find h else 0

theorem time_spec (hf : FanConnected D) (ha : rim D x a) (hy : rim D x y) :
    Steps D x a y (time D x a y) := by
  rw [time,dif_pos (hf _ _ _ ha hy)]
  exact Nat.find_spec _

theorem time_le {n : ℕ} (h : Steps D x a y n) : time D x a y ≤ n := by
  rw [time,dif_pos (show ∃ n, Steps D x a y n from ⟨_,h⟩)]
  exact Nat.find_min' _ h

theorem time_start (D : Ball.Complex V) (x a : V) : time D x a a = 0 :=
  Nat.eq_zero_of_le_zero (time_le Steps.start)

theorem time_step (hr : RegularRim D) (hf : FanConnected D) (ha : rim D x a)
    (h : Facet D x y z) (hne : z ≠ a) :
    time D x a z = time D x a y + 1 := by
  apply le_antisymm (time_le ((time_spec hf ha h.left).next h))
  suffices ∀ n, Steps D x a z n → time D x a y + 1 ≤ n from
    this _ (time_spec hf ha h.right)
  intro n hn
  cases hn with
  | start => exact (hne rfl).elim
  | next g e =>
    obtain rfl := hr _ _ _ _ h.rotate.rotate e.rotate.rotate
    exact Nat.succ_le_succ (time_le g)

theorem time_end (hr : RegularRim D) (hf : FanConnected D) (ha : rim D x a)
    (h : Facet D x y a) (hb : rim D x b) : time D x a b ≤ time D x a y := by
  by_contra! hlt
  have aux {n : ℕ} {u : V} (hs : Steps D x a u n) (hmin : time D x a u = n)
      (hlt : time D x a y < n) : False := by
    induction hs with
    | start => omega
    | @next w v n g e ih =>
      have hw : time D x a w = n := by
        have h1 := time_le g
        have h2 := time_le ((time_spec hf ha e.left).next e)
        omega
      by_cases he : time D x a y < n
      · exact ih hw he
      have hy : time D x a y = n := by omega
      have e1 : y = w := Steps.unique hr (hy ▸ time_spec hf ha h.left : Steps D x a y n) g
      subst w
      have e2 := hr _ _ _ _ h e
      subst v
      rw [time_start] at hmin
      omega
  exact aux (time_spec hf ha hb) rfl hlt

variable [Fintype V] {o t u : Tri V}

def punctured (D : Ball.Complex V) (o : Tri V) := (surface D).erase o
def free (o : Tri V) : Finset V := Finset.univ.filter fun x => ¬o.has x

theorem punctured_facet (ht : t ∈ punctured D o) (hw : t.wedge x y z) : Facet D x y z :=
  surface_wedge.mp ⟨_,(Finset.mem_erase.mp ht).2,hw⟩

theorem punctured_unique (hr : RegularRim D) (ht : t ∈ punctured D o)
    (hu : u ∈ punctured D o) (hw : t.wedge x y z) (hu' : u.wedge x y b) : t = u := by
  obtain rfl := hr _ _ _ _ (punctured_facet ht hw) (punctured_facet hu hu')
  exact surface_unique (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp hu).2 hw hu'

theorem punctured_start (h : Qualified D) (ho : o ∈ surface D) (x : V) :
    ∃ a, rim D x a ∧ (x ∈ free o ∨ ∃ b, o.wedge x b a) := by
  by_cases hx : o.has x
  · obtain ⟨b,a,hw⟩ := Tri.has_wedge hx
    exact ⟨a,(surface_wedge.mp ⟨o,ho,hw⟩).right,Or.inr ⟨b,hw⟩⟩
  obtain ⟨a,b,ha⟩ := h.2.1 x
  exact ⟨a,⟨b,ha⟩,Or.inl (by simp [free,hx])⟩

theorem punctured_end (hr : RegularRim D) (ho : o ∈ surface D)
    (ht : t ∈ punctured D o) (hw : t.wedge x y z)
    (hs : x ∈ free o ∨ ∃ b, o.wedge x b z) : x ∈ free o := by
  rcases hs with hx|⟨b,hb⟩
  · exact hx
  have he := hr _ _ _ _ (punctured_facet ht hw).rotate.rotate
    (surface_wedge.mp ⟨_,ho,hb⟩).rotate.rotate
  subst b
  exact ((Finset.mem_erase.mp ht).1 (surface_unique (Finset.mem_erase.mp ht).2 ho hw hb)).elim

def prior (D : Ball.Complex V) (o : Tri V) (x a y : V) :=
  (punctured D o).filter (fun t => ∃ j k, t.wedge x j k ∧ time D x a j < time D x a y)

theorem prior_not_mem (ht : t ∈ punctured D o) (hw : t.wedge x y z) :
    t ∉ prior D o x a y := by
  intro h
  obtain ⟨_,j,k,hk,hlt⟩ := Finset.mem_filter.mp h
  obtain ⟨ha,hb,hc,_⟩ := (mem_surface.mp (Finset.mem_erase.mp ht).2).1.1.1
  unfold Tri.wedge at hw hk
  grind

theorem prior_step (hr : RegularRim D) (hf : FanConnected D) (ha : rim D x a)
    (ht : t ∈ punctured D o) (hw : t.wedge x y z) (hne : z ≠ a) :
    prior D o x a z = insert t (prior D o x a y) := by
  have hh := punctured_facet ht hw
  have he := time_step hr hf ha hh hne
  ext u
  simp only [prior,Finset.mem_insert,Finset.mem_filter,he]
  constructor
  · rintro ⟨hu,j,k,hk,hlt⟩
    by_cases hj : time D x a j < time D x a y
    · exact Or.inr ⟨hu,j,k,hk,hj⟩
    have eq : time D x a j = time D x a y := by omega
    have heq : j = y := Steps.unique hr
      (eq ▸ time_spec hf ha (punctured_facet hu hk).left : Steps D x a j (time D x a y))
      (time_spec hf ha hh.left)
    subst j
    exact Or.inl (punctured_unique hr hu ht hk hw)
  rintro (rfl|⟨hu,j,k,hk,hlt⟩)
  · exact ⟨ht,y,z,hw,by omega⟩
  exact ⟨hu,j,k,hk,by omega⟩

theorem prior_end (hr : RegularRim D) (hf : FanConnected D) (ha : rim D x a)
    (ht : t ∈ punctured D o) (hw : t.wedge x y a) :
    star (punctured D o) x = insert t (prior D o x a y) := by
  have hh := punctured_facet ht hw
  ext u
  simp only [prior,star,Finset.mem_insert,Finset.mem_filter]
  constructor
  · rintro ⟨hu,hx⟩
    obtain ⟨j,k,hk⟩ := Tri.has_wedge (t := u) hx
    have hj := (punctured_facet hu hk).left
    rcases (time_end hr hf ha hh hj).lt_or_eq with hlt|eq
    · exact Or.inr ⟨hu,j,k,hk,hlt⟩
    have heq : j = y := Steps.unique hr
      (eq ▸ time_spec hf ha hj : Steps D x a j (time D x a y)) (time_spec hf ha hh.left)
    subst j
    exact Or.inl (punctured_unique hr hu ht hk hw)
  rintro (rfl|⟨hu,j,k,hk,hlt⟩)
  · exact ⟨ht,by unfold Tri.wedge at hw; tauto⟩
  exact ⟨hu,by unfold Tri.wedge at hk; tauto⟩

theorem ordered_surface (h : Qualified D) (hr : RegularRim D) (hf : FanConnected D)
    (ho : o ∈ surface D) : Nonempty (OrderedLinks (punctured D o) (free o)) := by
  choose f hs using punctured_start h ho
  refine ⟨⟨fun x y => prior D o x (f x) y,?_,?_⟩⟩
  · intro t ht
    obtain ⟨ha,hb,hc,_⟩ := (mem_surface.mp (Finset.mem_erase.mp ht).2).1.1.1
    exact ⟨ha,hc,hb.symm⟩
  rintro x y z ⟨t,ht,hw⟩
  refine ⟨t,ht,hw,prior_not_mem ht hw,?_⟩
  by_cases e : z = f x
  · subst z
    refine Or.inr ⟨punctured_end hr ho ht hw (hs x).2,?_,prior_end hr hf (hs x).1 ht hw⟩
    simp [prior,time_start]
  exact Or.inl (prior_step hr hf (hs x).1 ht hw e)

end
end CFMP7.Winding.Radii
