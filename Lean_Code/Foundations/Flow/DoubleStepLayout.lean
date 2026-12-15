import Lean_Code.Foundations.Flow.DoubleStepSchedule

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Curvature Combinatorics Finset Wave
open scoped Classical

variable {V : Type} [Fintype V] {D : Ball.Complex V} {v t : Tet V} {f : Split V} {d : Map4 V}
  {X Y : Axis V} {m : Marks V} {p : Arm} {u : V}

structure Core (D : Ball.Complex V) (v : Tet V) (f : Split V) : Prop where
  frame : Frame D (lhs v) (rhs v)
  first : Panel D (lhs v) (rhs v) f.x
  second : Panel D (rhs v) (lhs v) f.y

omit [Fintype V] in
theorem axes_frame (ht : t ∈ D.blocks) (a : Pair) (hi : Inside D t a.1) :
    Frame D (lhs (axes t a)) (rhs (axes t a)) := by
  refine ⟨axes_lower a hi,?_,?_⟩
  · obtain ⟨j,b⟩ := a
    cases b
    · exact hi.2
    exact hi.1
  have he (i j : Fin 4) (ne : i ≠ j) : Adj D (axes t a i) (axes t a j) :=
    ⟨(Ball.axes_inj (D.simple _ ht) a).ne ne,t,ht,axes_mem t a i,axes_mem t a j⟩
  intro i j
  fin_cases i <;> fin_cases j <;> exact he _ _ (by decide)

theorem core (hl : LongConstruction D) (q : Qualified D) (ht : t ∈ D.blocks)
    (a : Pair) (hi : Inside D t a.1) : ∃ f, Core D (axes t a) f := by
  have h := axes_frame ht a hi
  obtain ⟨m,hm⟩ := h.select hl q
  obtain ⟨n,hn⟩ := h.rev.select hl q
  exact ⟨emptyBatch m n,h,hm,hn⟩

omit [Fintype V] in
theorem off_axis (hu : ∀ i, u ≠ lhs v i) (hv : ∀ i, u ≠ rhs v i) : u ∉ Set.range v := by
  rintro ⟨i,rfl⟩
  fin_cases i
  · exact hu 0 rfl
  · exact hu 1 rfl
  · exact hv 0 rfl
  exact hv 1 rfl

omit [Fintype V] in
theorem Core.seed [DecidableEq V] (h : Core D v f) (hl : LongConstruction D) : SeedOK D v f := by
  have hd : Disjoint (univ.image f.x) (univ.image f.y) := by
    refine disjoint_left.mpr ?_
    intro z hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,he⟩ := mem_image.mp hy
    have hy' := h.second.faces j
    rw [he] at hy'
    exact h.frame.clear hl (h.first.faces i) (atRoot hy' 0) (atRoot hy' 1)
  refine ⟨by simp [old,card_union_of_disjoint hd,card_image_of_injective _ h.first.inj,
    card_image_of_injective _ h.second.inj],?_,h.first.faces,h.second.faces⟩
  intro z hz
  rcases mem_union.mp hz with hx|hy
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact off_axis (fun j => (atRoot (h.first.faces i) j).1.symm) (h.first.away i)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  exact off_axis (h.second.away i) (fun j => (atRoot (h.second.faces i) j).1.symm)

def Choice (D : Ball.Complex V) (v : Tet V) (f : Split V) : Slot → (Fin 4 → V) → Prop
  | .inl p, g => Offer D (lhs v) (rhs v) f.x p g
  | .inr (.inl p), g => Offer D (rhs v) (lhs v) f.y p g
  | .inr (.inr j), g => ∀ k,
    Safe D (lhs v (pair j).1) (lhs v (bar (pair j).1)) (rhs v (pair j).2) (g k) ∧
    Safe D (rhs v (pair j).2) (rhs v (bar (pair j).2)) (lhs v (pair j).1) (g k)

structure Layout (D : Ball.Complex V) (v : Tet V) (f : Split V) (d : Map4 V) : Prop extends
    Core D v f where
  choice : ∀ i ∈ live D v f, Choice D v f i (d i)

omit [Fintype V] in
theorem arm_inner (hi : inner D (armPair X m p).1 (armPair X m p).2) :
    inner D (X p.2) (m p.1) := by
  obtain ⟨j,k⟩ := p
  fin_cases k
  · exact hi
  exact inner_swap hi

theorem Core.layout (h : Core D v f) (hl : LongConstruction D) (q : Qualified D) :
    ∃ d, Layout D v f d := by
  have aux (i : Slot) : ∃ g, i ∈ live D v f → Choice D v f i g := by
    by_cases hh : i ∈ live D v f
    · have hi := live_iff.mp hh
      rcases i with p | (p | j)
      · obtain ⟨g,hg⟩ := Panel.offer h.frame h.first hl q p (arm_inner hi)
        exact ⟨g,fun _ => hg⟩
      · obtain ⟨g,hg⟩ := Panel.offer h.frame.rev h.second hl q p (arm_inner hi)
        exact ⟨g,fun _ => hg⟩
      obtain ⟨u,hu⟩ := private_waist h.frame hl q (pair j).1 (pair j).2 hi
      exact ⟨fun _ => u,fun _ _ => hu⟩
    exact ⟨fun _ => v 0,fun hi => (hh hi).elim⟩
  choose d hd using aux
  exact ⟨d,h,hd⟩

omit [Fintype V] in
theorem Panel.edge (hm : Panel D X Y m) (p : Arm) :
    Adj D (armPair X m p).1 (armPair X m p).2 := by
  unfold armPair
  split
  · exact atRoot (hm.faces _) 0
  exact (atRoot (hm.faces _) 1).flip

theorem Offer.via {g : Fin 4 → V} (h : Offer D X Y m p g) (k) :
    face D (armPair X m p).1 (armPair X m p).2 (g k) := by
  have hh := (outside_mem (h.2 k).1).1
  obtain ⟨j,i⟩ := p
  fin_cases i
  · exact hh
  exact swap hh

theorem Layout.legal (h : Layout D v f d) : LegalMap D v f d := by
  constructor
  · rintro (p | (p | j))
    · exact h.first.edge p
    · exact h.second.edge p
    exact h.frame.cross (pair j).1 (pair j).2
  intro i hi k
  have hh := h.choice i hi
  rcases i with p | (p | j) <;> rw [Choice] at hh
  · exact hh.via k
  · exact hh.via k
  exact (outside_mem (hh k).1.1).1

omit [Fintype V] in
theorem fresh_old [DecidableEq V] (hx : ∀ i, u ≠ f.x i) (hy : ∀ i, u ≠ f.y i) : u ∉ old f := by
  simp [old,Ne.symm (hx _),Ne.symm (hy _)]

theorem safe_root {i : Fin 2} (h : Safe D (X i) (X (bar i)) z u) (j) : u ≠ X j := by
  obtain ⟨hf,ne,_⟩ := outside_mem h.1
  by_cases he : i = j
  · rw [← he]; exact hf.2.1.symm
  rw [other _ _ he]; exact ne

theorem safe_mark {i : Fin 2} (h : Safe D (X i) (X (bar i)) z u) (hm : Panel D X Y m)
    (j) : u ≠ m j := by
  intro he
  apply (outside_mem h.1).2.2
  rw [he]
  exact atRoot (hm.faces j) _

theorem Layout.avoids [DecidableEq V] (h : Layout D v f d) (hl : LongConstruction D) :
    (schedule D v f d).Avoids v f := by
  intro e k
  change d ((number (live D v f)).symm e).val k ∉ Set.range v ∧
    d ((number (live D v f)).symm e).val k ∉ old f
  have hh := h.choice _ ((number (live D v f)).symm e).property
  generalize ((number (live D v f)).symm e).val = i at hh ⊢
  rcases i with p | (p | j) <;> rw [Choice] at hh
  · obtain ⟨hx,hy,hm,hn⟩ := h.first.free h.frame hl hh k
    exact ⟨off_axis hx hy,fresh_old hm (fun j he => hn (he.symm ▸ h.second.faces j))⟩
  · obtain ⟨hy,hx,hm,hn⟩ := h.second.free h.frame.rev hl hh k
    exact ⟨off_axis hx hy,fresh_old (fun j he => hn (he.symm ▸ h.first.faces j)) hm⟩
  obtain ⟨hx,hy⟩ := hh k
  exact ⟨off_axis (safe_root hx) (safe_root hy),fresh_old (safe_mark hx h.first) (safe_mark hy h.second)⟩

theorem Layout.fresh [DecidableEq V] (h : Layout D v f d) (hl : LongConstruction D) :
    (schedule D v f d).Fresh := by
  intro e k hi
  exact (h.avoids hl e k).2 ((sdiff_eq_empty_iff_subset.mp (seed_support D v f)) hi)

end CFMP7.Flow.DoubleStep
