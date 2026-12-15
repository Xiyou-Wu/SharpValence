import Lean_Code.Foundations.Flow.LinkFlat

/-! A one-face move on a two-dimensional link is just the leaf
    and long-triangle operations. -/
namespace CFMP7.Flow.Curvature
open Ball
variable {V : Type} {R S : V → V → Prop} {T U : V → V → V → Prop}
  {a b z x : V} {D E : Ball.Complex V}

theorem Flat.cap (h : Flat R T)
    (edges : ∀ i j, S i j → Join (Join R a z) a b i j)
    (keep : ∀ i j k, T i j k → U i j k)
    (tip : ∀ f, (∀ i j k, U i j k → f i j k ≤ (1:ℤ)) → Tip f a b z)
    (az : a ≠ z) (zb : z ≠ b) (ab : a ≠ b)
    (h2 : R z b) (h3 : R b z)
    (fresh : ∀ i, ¬ R a i ∧ ¬ R i a)
    (clean : ∀ i j, T z i j → i ≠ a ∧ j ≠ a) : Flat S U := by
  classical
  refine (h.leaf az fresh).triangle edges keep tip az zb ab
    (.inr (.inl ⟨rfl,rfl⟩)) (.inl h2) (.inl h3) (.inr (.inr ⟨rfl,rfl⟩))
    (fun i => if i = a then 5 else 0) ?_ ?_
  · intro i j ht
    simp [(clean _ _ ht).1,(clean _ _ ht).2]
  norm_num [ab.symm]

theorem Flat.simplex (edges : ∀ i j, S i j → i ≠ j ∧
    (i = a ∨ i = b ∨ i = z) ∧ (j = a ∨ j = b ∨ j = z))
    (tip : ∀ f, (∀ i j k, U i j k → f i j k ≤ (1:ℤ)) → Tip f a b z)
    (az : a ≠ z) (zb : z ≠ b) (ab : a ≠ b) : Flat S U := by
  let R : V → V → Prop := fun _ _ => False
  let T : V → V → V → Prop := fun _ _ _ => False
  have hh : Flat R T := Flat.empty (by simp [R])
  refine (hh.leaf zb (by simp [R])).cap ?_ (by simp [T]) tip az zb ab ?_ ?_ ?_ (by simp [T])
  · intro i j h
    obtain ⟨hne,hi,hj⟩ := edges _ _ h
    unfold Join
    grind
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  simp [Join,R,az,ab]

def sectors (D : Ball.Complex V) (x i j k : V) : Prop :=
  x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ t ∈ D.blocks, x ∈ Set.range t ∧ i ∈ Set.range t ∧ j ∈ Set.range t ∧ k ∈ Set.range t

def Good (D : Ball.Complex V) (x : V) := Flat (face D x) (sectors D x)

theorem sectors.mono (h : D.blocks ⊆ E.blocks) (x i j k : V)
    (ht : sectors D x i j k) : sectors E x i j k := by
  obtain ⟨u,v,w,a,b,c,t,ht,H⟩ := ht
  exact ⟨u,v,w,a,b,c,t,h ht,H⟩

theorem sectors.tip (h : sectors E x a b z)
    (f : V → V → V → ℤ) (hf : ∀ i j k, sectors E x i j k → f i j k ≤ (1:ℤ)) :
    Tip f a b z := by
  unfold Tip
  refine ⟨hf _ _ _ h,hf _ _ _ ?_,hf _ _ _ ?_,hf _ _ _ ?_,hf _ _ _ ?_,hf _ _ _ ?_⟩
  all_goals
    simp only [sectors,and_assoc,and_comm,and_left_comm,ne_comm] at h ⊢
    exact h

theorem sectors.symm (h : sectors D x a b z) : sectors D a x b z := by
  simp only [sectors,and_assoc,and_comm,and_left_comm,ne_comm] at h ⊢
  exact h

theorem sectors.edge (h : sectors D x a b z) : face D x a b := by
  obtain ⟨u,v,_,w,_,_,t,ht,hx,ha,hb,_⟩ := h
  exact ⟨u,v,w,t,ht,⟨hx,ha⟩,hb⟩

theorem edge_symm (h : face D x a b) : face D x b a := by
  simp only [face,contains,and_assoc,and_comm,and_left_comm,ne_comm] at h ⊢
  exact h

theorem Good.simplex (h : sectors E x a b z)
    (only : ∀ i j, face E x i j → (i = a ∨ i = b ∨ i = z) ∧ (j = a ∨ j = b ∨ j = z)) :
    Good E x :=
  Flat.simplex (fun i j he => ⟨he.2.2.1,only i j he⟩) h.tip
    h.2.2.2.2.1 h.2.2.2.2.2.1.symm h.2.2.2.1

theorem Good.cap (h : Good D x) (sub : D.blocks ⊆ E.blocks)
    (t : sectors E x a b z)
    (new : ∀ i j, face E x i j → face D x i j ∨
      (i = a ∨ i = b ∨ i = z) ∧ (j = a ∨ j = b ∨ j = z))
    (old : face D x b z) (fresh : ¬∃ s ∈ D.blocks, contains s x a) : Good E x := by
  refine Flat.cap h ?_ (sectors.mono sub x) t.tip t.2.2.2.2.1 t.2.2.2.2.2.1.symm
    t.2.2.2.1 (edge_symm old) old ?_ ?_
  · intro i j he
    have ne := he.2.2.1
    have rev := edge_symm old
    have hn := new i j he
    unfold Join
    grind
  · intro i
    have hh : ¬ face D x a i := by
      rintro ⟨_,_,_,s,hs,hc,_⟩
      exact fresh ⟨s,hs,hc⟩
    exact ⟨hh,fun h => hh (edge_symm h)⟩
  intro i j hs
  obtain ⟨_,_,_,_,_,_,s,hs,hx,_,hi,hj⟩ := hs
  constructor
  · rintro rfl
    exact fresh ⟨s,hs,hx,hi⟩
  rintro rfl
  exact fresh ⟨s,hs,hx,hj⟩

end CFMP7.Flow.Curvature
