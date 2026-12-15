import Lean_Code.Foundations.Winding.ShellStep

/-! Extend a relative filling over a new tetrahedron. Its coefficient is
fixed by one old face. The second old face, if present, follows by
summing around the sealed edge. -/
noncomputable section
namespace CFMP7.Winding.Relative
open Ball Finset Combinatorics
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t : Tet V} {x y z a b c d : V}

def restrict (D : Ball.Complex V) (A : Two V) : Two V :=
  fun x y z => if face D x y z then A x y z else 0

theorem restrict_alt {A : Two V} (ha : Alt A) : Alt (restrict D A) := by
  constructor
  · intro x y z
    have e : face D x y z ↔ face D y z x := by
      unfold face contains
      simp only [and_assoc,and_left_comm,and_comm,ne_comm]
    simp only [restrict,e,ha.cycle x y z]
  · intro x y z
    have e : face D x y z ↔ face D y x z := by
      unfold face contains
      simp only [and_assoc,and_left_comm,and_comm,ne_comm]
    simp only [restrict,e,ha.swap x y z]
    split <;> simp

theorem restrict_support (D : Ball.Complex V) (A : Two V) :
    Supported (restrict D A) (face D) := by
  intro x y z h
  by_contra hn
  exact h (if_neg hn)

theorem Alt.permute {A : Two V} (ha : Alt A) (h0 : A a b c = 0)
    (hx : x ∈ ({a,b,c} : Set V)) (hy : y ∈ ({a,b,c} : Set V))
    (hz : z ∈ ({a,b,c} : Set V)) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : A x y z = 0 := by
  have h1 : A b c a = 0 := (ha.cycle _ _ _).symm.trans h0
  have h2 : A c a b = 0 := (ha.cycle _ _ _).symm.trans h1
  have h3 : A b a c = 0 := by rw [ha.swap,h0,neg_zero]
  have h4 : A c b a = 0 := by rw [ha.swap,h1,neg_zero]
  have h5 : A a c b = 0 := by rw [ha.swap,h2,neg_zero]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
  grind

theorem incidence_support (D : Ball.Complex V) (f : Tet V → ℝ) :
    Supported (incidence D f) (face D) := by
  intro x y z hn
  obtain ⟨t,ht,ho,_⟩ := incidence_mem hn
  rcases ho with ho|ho
  · exact oriented_face ht ho
  · have hh := oriented_face ht ho
    unfold face contains at hh ⊢
    simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hh ⊢
    exact hh

theorem incidence_insert (s : Step D E t a b c d)
    (f : Tet V → ℝ) (r : ℝ) (x y z : V) :
    incidence E (Function.update f t r) x y z =
      incidence D f x y z + r * (contribution t x y z - contribution t y x z) := by
  have eq (x y z) : (∑ w ∈ E.blocks, Function.update f t r w * contribution w x y z) =
      r * contribution t x y z + ∑ w ∈ D.blocks, f w * contribution w x y z := by
    rw [s.blocks,sum_insert s.fresh,Function.update_self]
    congr 1
    exact sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw s.fresh)]
  unfold incidence
  rw [eq,eq]
  ring

theorem choose_coeff (s : Step D E t a b c d) (A : Two V) (f : Tet V → ℝ) :
    ∃ r : ℝ, (A - incidence E (Function.update f t r)) a b c = 0 := by
  have ht : t ∈ E.blocks := by rw [s.blocks]; exact mem_insert_self _ _
  have hh : Triple t a b c := by unfold Triple contains; rw [s.loc]; simp
  obtain ⟨ab,ac,bc,_⟩ := s.old.1
  rcases face_order ab ac bc hh.1 hh.2 with ho|ho
  · refine ⟨A a b c - incidence D f a b c,?_⟩
    simp only [Pi.sub_apply,incidence_insert s,contribution,if_pos ho,
      if_neg (no_reverse (E.simple _ ht) ho)]
    ring
  · refine ⟨incidence D f a b c - A a b c,?_⟩
    simp only [Pi.sub_apply,incidence_insert s,contribution,if_pos ho,
      if_neg (no_reverse (E.simple _ ht) ho)]
    ring

variable [Fintype V]

def RelCycle (D : Ball.Complex V) (A : Two V) : Prop :=
  Alt A ∧ Supported A (face D) ∧ (∀ x y, ¬rim D x y → ∑ z, A x y z = 0)

def Fill (D : Ball.Complex V) : Prop :=
  ∀ A, RelCycle D A → ∃ f, Supported (A - incidence D f) (outer D)

theorem restrict_cycle (s : Step D E t a b c d) {A : Two V} (ha : RelCycle E A) :
    RelCycle D (restrict D A) := by
  refine ⟨restrict_alt ha.1, restrict_support _ _,?_⟩
  intro x y hn
  by_cases hi : Ball.inner D x y
  · obtain ⟨nt,he⟩ := s.inner_up hi
    rw [← ha.2.2 x y he.2.2]
    apply sum_congr rfl
    intro z _
    unfold restrict
    split
    · rfl
    next h =>
      by_contra h'
      exact h (s.face_old nt (ha.2.1 _ _ _ (Ne.symm h')))
  · apply sum_eq_zero
    intro z _
    by_contra he
    obtain ⟨n,_,_,w,hw,hc,_⟩ := restrict_support D A _ _ _ he
    exact hi ⟨n,⟨w,hw,hc⟩,hn⟩

theorem RelCycle.sub_incidence {A : Two V} (ha : RelCycle D A) (f : Tet V → ℝ) :
    RelCycle D (A - incidence D f) := by
  refine ⟨⟨fun i j k => congrArg₂ (· - ·) (ha.1.cycle i j k) ((incidence_alt (D:=D) f).cycle i j k),
    ?_⟩,?_,?_⟩
  · intro i j k
    simp only [Pi.sub_apply,ha.1.swap i j k,(incidence_alt (D:=D) f).swap i j k]
    ring
  · intro i j k h
    by_cases h' : A i j k = 0
    · exact incidence_support D f i j k (fun e => h (by simp [e,h']))
    exact ha.2.1 _ _ _ h'
  · intro i j hn
    simp only [Pi.sub_apply,sum_sub_distrib,ha.2.2 i j hn,incidence_zero,sub_zero]

theorem Step.fill (s : Step D E t a b c d) (ih : Fill D) : Fill E := by
  intro A hA
  obtain ⟨f,hf⟩ := ih _ (restrict_cycle s hA)
  obtain ⟨r,hr⟩ := choose_coeff s A f
  let g := Function.update f t r
  let B := A - incidence E g
  have hB : RelCycle E B := hA.sub_incidence g
  have claim (x y z) (hne : B x y z ≠ 0) (hn : ¬outer E x y z) :
      Ball.inner E a b ∧ x ∈ ({a,b,d} : Set V) ∧ y ∈ ({a,b,d} : Set V) ∧
        z ∈ ({a,b,d} : Set V) := by
    have h := hB.2.1 _ _ _ hne
    have hd := s.face_of_internal h hn
    by_cases ht : Triple t x y z
    · rcases s.shared x y z hd ht with h'|h'
      · exact (hne (hB.1.permute hr h'.1 h'.2.1 h'.2.2 h.1 h.2.1 h.2.2.1)).elim
      exact h'
    · have h₁ : ¬oriented t x y z := fun ho => ht (orient_triple ho)
      have h₂ : ¬oriented t y x z := by
        intro ho
        obtain ⟨⟨hy,hx⟩,hz⟩ := orient_triple ho
        exact ht ⟨⟨hx,hy⟩,hz⟩
      apply False.elim
      apply hn
      apply s.outer_up ht
      apply hf
      simpa only [B,g,Pi.sub_apply,incidence_insert s,contribution,if_neg h₁,if_neg h₂,
        sub_zero,mul_zero,add_zero,restrict,if_pos hd] using hne
  refine ⟨g,?_⟩
  intro x y z hne
  by_contra hn
  obtain ⟨hi,hx,hy,hz⟩ := claim _ _ _ hne hn
  have hd : B a b d = 0 := by
    have he := hB.2.2 a b hi.2.2
    rw [sum_eq_single_of_mem d (mem_univ _)] at he
    · exact he
    intro w _ hw
    by_contra h
    obtain ⟨_,_,_,hh⟩ := claim a b w h (fun ho => hi.2.2 ⟨w,ho⟩)
    have h' := hB.2.1 a b w h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
    exact hw ((hh.resolve_left h'.2.1.symm).resolve_left h'.2.2.1.symm)
  obtain ⟨n,m,k,_⟩ := hB.2.1 x y z hne
  exact hne (hB.1.permute hd hx hy hz n m k)

theorem fill_shellable (h : Shellable D) : Fill D := by
  induction h with
  | @single D t hb =>
    intro A ha
    refine ⟨0,fun x y z h => ?_⟩
    have hf := ha.2.1 x y z (by simpa [incidence] using h)
    obtain ⟨s,hs,hc,hz⟩ := hf.2.2.2
    refine ⟨hf,s,⟨hs,hc,hz⟩,?_⟩
    rintro w ⟨hw,_⟩
    rw [hb,mem_singleton] at hs hw
    exact hw.trans hs.symm
  | cap _ ho fresh hb hr ih => exact (Step.cap ho fresh hb hr).fill ih
  | hinge _ hc hd fresh hb hr hs ih => exact (Step.hinge hc hd fresh hb hr hs).fill ih

theorem exact_of_fill (hq : Qualified D) (h : Fill D) : Exact D := by
  intro A ha hs hc
  obtain ⟨f,hf⟩ := h A ⟨ha,hs,hc⟩
  refine ⟨f,?_⟩
  intro t ht w hw x y z h₁ h₂
  have hne : t ≠ w := fun e => no_reverse (D.simple _ ht) h₁ (e.symm ▸ h₂)
  have hn : (A - incidence D f) x y z = 0 := by
    by_contra hn
    have ho := hf x y z hn
    obtain ⟨⟨hy,hx⟩,hz⟩ := orient_triple h₂
    exact hne (ho.2.unique ⟨ht,orient_triple h₁⟩ ⟨hw,⟨hx,hy⟩,hz⟩)
  simp only [Pi.sub_apply,incidence,incidence_value hq ht h₁,incidence_value hq hw h₂,
    sub_eq_zero] at hn
  exact hn

theorem exact_shellable (hq : Qualified D) (h : Shellable D) : Exact D :=
  exact_of_fill hq (fill_shellable h)

end CFMP7.Winding.Relative
