import Lean_Code.Foundations.Flow.WaveOptions

namespace CFMP7.Flow.Wave
open Ball Curvature Combinatorics Finset Spokes
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y : V}
  {a : Fin 7 → V} {d : I → Fin 4 → V} {i j : I} {k l : Fin 4}

def root (x y : V) (b : Fin 2) := if b = 0 then x else y

def activeSpokes (D : Ball.Complex V) (x y : V) (a : Fin 7 → V) :=
  univ.filter (fun i : I => inner D (left x a i) (right y a i))

def Arms (D : Ball.Complex V) (x y : V) (a : Fin 7 → V) (d : I → Fin 4 → V) :=
  ∀ i ∈ activeSpokes D x y a,
    Options D (root x y i.2) (root y x i.2) (a i.1) (d i)

omit [Fintype V] in
theorem arm_face (fa : ∀ i, face D x y (a i)) (i : I) :
    face D (root x y i.2) (root y x i.2) (a i.1) := by
  unfold root; split
  · exact fa _
  exact swap (fa _)

omit [Fintype V] in
theorem arm_edge (fa : ∀ i, face D x y (a i)) (i : I) :
    Edge D (left x a i) (right y a i) := by
  unfold left right; split
  · exact front (edge_symm (fa _))
  exact (front (turn (fa _))).flip

omit [Fintype V] in
theorem inner_swap (h : inner D x y) : inner D y x := by
  obtain ⟨ne,⟨t,ht,hx,hy⟩,hn⟩ := h
  refine ⟨ne.symm,⟨t,ht,hy,hx⟩,?_⟩
  rintro ⟨z,hz⟩
  apply hn
  refine ⟨z,?_⟩
  simp only [outer,face,contains,and_assoc,and_comm,and_left_comm,ne_comm] at hz ⊢
  exact hz

theorem arms (hl : LongConstruction D) (q : Qualified D)
    (fa : ∀ i, face D x y (a i)) : ∃ d, Arms D x y a d := by
  have H (i : I) : ∃ s, i ∈ activeSpokes D x y a →
      Options D (root x y i.2) (root y x i.2) (a i.1) s := by
    by_cases h : i ∈ activeSpokes D x y a
    · have h1 := (mem_filter.mp h).2
      have h2 : inner D (root x y i.2) (a i.1) := by
        unfold root; unfold left right at h1
        split_ifs at h1 ⊢
        · exact h1
        exact inner_swap h1
      obtain ⟨s,hs⟩ := options hl q (arm_face fa i) h2
      exact ⟨s,fun _ => hs⟩
    exact ⟨fun _ => x,fun hi => (h hi).elim⟩
  choose d hd using H
  exact ⟨d,hd⟩

theorem Arms.same (hd : Arms D x y a d) (hi : i ∈ activeSpokes D x y a)
    (hj : j ∈ activeSpokes D x y a) (he : d i k = d j l) : i.2 = j.2 := by
  have h1 := ((hd i hi).2 k).1
  have h2 := ((hd j hj).2 l).1
  rw [← he] at h2
  by_contra hn
  have h3 : root x y j.2 = root y x i.2 ∧ root y x j.2 = root x y i.2 := by
    unfold root; split_ifs <;> first | exact ⟨rfl,rfl⟩ | omega
  rw [h3.1,h3.2] at h2
  exact separate h1 h2

theorem Arms.layout (hd : Arms D x y a d) (hl : LongConstruction D)
    (inj : Function.Injective a) (fa : ∀ i, face D x y (a i)) :
    Layout D x y a (activeSpokes D x y a) d := by
  constructor
  · intro i hi
    have e := arm_edge fa i
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,e.1,e.2,hn⟩)
  · intro i hi
    refine ⟨(mem_filter.mp hi).2,?_⟩
    intro k
    have hh := (outside_mem ((hd i hi).2 k).1).1
    unfold left right; unfold root at hh
    split_ifs at hh ⊢
    · exact hh
    exact swap hh
  · intro i hi k j he
    have hh := (outside_mem ((hd i hi).2 k).1).2.2
    rw [he] at hh
    unfold root at hh
    split at hh
    · exact hh (front (turn (fa _)))
    exact hh (front (edge_symm (fa _)))
  intro i hi j hj k l ne he
  have eq := hd.same hi hj he
  have hne : a i.1 ≠ a j.1 := by
    intro ha
    have e := Prod.ext (inj ha) eq
    subst j
    exact ne (Prod.ext rfl ((hd i hi).1 he))
  have h1 := ((hd i hi).2 k).1
  have h2 := ((hd j hj).2 l).1
  have fj := arm_face fa j
  rw [← he,← eq] at h2
  rw [← eq] at fj
  refine ⟨((hd i hi).2 k).2 (competitor hl (arm_face fa i) fj h1 h2 hne).2,?_⟩
  intro u hu m hm
  have eu := hd.same hu hi hm
  have h3 := ((hd u hu).2 m).1
  have fu := arm_face fa u
  rw [hm,eu] at h3
  rw [eu] at fu
  rcases at_most_two hl (arm_face fa i) fj fu h1 h2 h3 hne with e|e
  · have eq' := Prod.ext (inj e) eu
    subst u
    exact .inl (Prod.ext rfl ((hd i hi).1 hm))
  have eq' := Prod.ext (inj e) (eu.trans eq)
  subst u
  exact .inr (Prod.ext rfl ((hd j hj).1 (hm.trans he)))

theorem first_layout (hl : LongConstruction D) (q : Qualified D)
    (h : inner D x y) :
    ∃ (a : Fin 7 → V) (d : I → Fin 4 → V), Function.Injective a ∧
      (∀ j, face D x y (a j)) ∧ Layout D x y a (activeSpokes D x y a) d := by
  obtain ⟨a,inj,fa⟩ := inner_seven q h
  obtain ⟨d,hd⟩ := arms hl q fa
  exact ⟨a,d,inj,fa,hd.layout hl inj fa⟩

end
end CFMP7.Flow.Wave
