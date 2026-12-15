import Lean_Code.Foundations.Shared.Ball

/-! Discrete turning costs on simple cycles in vertex links.
    A nonempty closed track lists each corner once, with its initial
    and final directed edges literally the same. -/
namespace CFMP7.Flow.Curvature
variable {V : Type} {R S : V → V → Prop} {f g : V → V → V → ℤ}
  {a b c d e j : V} {l k : List V} {u w : ℤ}

inductive Track (R : V → V → Prop) (f : V → V → V → ℤ) :
    V → V → List V → V → V → ℤ → Prop
  | nil {a b} (h : R a b) : Track R f a b [] a b 0
  | cons {a b c l d e u} (h : R a b) (t : Track R f b c l d e u) :
      Track R f a b (b::l) d e (f b a c + u)

theorem Track.first (t : Track R f a b l c d u) : R a b := by cases t <;> assumption

theorem Track.last (t : Track R f a b l c d u) : R c d := by
  induction t with
  | nil h => exact h
  | cons _ _ ih => exact ih

theorem Track.empty (t : Track R f a b [] c d u) : a = c ∧ b = d ∧ u = 0 := by
  cases t
  exact ⟨rfl,rfl,rfl⟩

theorem Track.ends (t : Track R f a b l c d u) (ne : l ≠ []) : b ∈ l ∧ c ∈ l := by
  induction t with
  | nil => contradiction
  | @cons a b c l d e u h t ih =>
    refine ⟨List.mem_cons_self,?_⟩
    by_cases hn : l = []
    · subst l
      rw [← t.empty.1]
      exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih hn).2

theorem Track.append (t : Track R f a b l c d u) (s : Track R f c d k e j w) :
    Track R f a b (l++k) e j (u+w) := by
  induction t with
  | nil => simpa
  | cons h t ih => rw [List.cons_append,add_assoc]; exact .cons h (ih s)

theorem Track.peel (t : Track R f a b l c d u) (ne : l ≠ []) :
    ∃ z m v, l = b::m ∧ Track R f b z m c d v ∧ u = f b a z + v := by
  cases t with
  | nil => contradiction
  | cons _ s => exact ⟨_,_,_,rfl,s,rfl⟩

theorem Track.pop (t : Track R f a b l c d u) (ne : l ≠ []) :
    ∃ z m v, l = m++[c] ∧ Track R f a b m z c v ∧ u = v + f c z d := by
  induction t with
  | nil => contradiction
  | @cons a b c l d e u h t ih =>
    by_cases hn : l = []
    · subst l
      obtain ⟨rfl,rfl,rfl⟩ := t.empty
      exact ⟨a,[],0,rfl,.nil h,by simp⟩
    obtain ⟨z,m,v,rfl,s,rfl⟩ := ih hn
    exact ⟨z,b::m,_,rfl,.cons h s,by rw [add_assoc]⟩

theorem Track.cut (t : Track R f a b l c d u) (hj : j ∈ l) :
    ∃ p q m n v w, l = m ++ j::n ∧ Track R f a b m p j v ∧
      Track R f j q n c d w ∧ u = v + f j p q + w := by
  induction t with
  | nil => contradiction
  | @cons a b c l d e u h t ih =>
    rcases List.mem_cons.mp hj with rfl|hj
    · exact ⟨a,c,[],l,0,u,rfl,.nil h,t,by simp⟩
    obtain ⟨p,q,m,n,v,w,rfl,s,r,rfl⟩ := ih hj
    exact ⟨p,q,b::m,n,_,w,rfl,.cons h s,r,by ring⟩

def SimpleBound (R : V → V → Prop) (f : V → V → V → ℤ) : Prop :=
  ∀ ⦃a b l u⦄, Track R f a b l a b u → l.Nodup → l ≠ [] → u ≤ 3*(l.length : ℤ)-6

theorem Track.change (t : Track R f a b l c d u) (ne : l ≠ [])
    (inside : ∀ i ∈ l, ∀ j, (R i j → S i j) ∧ (R j i → S j i))
    (hf : ∀ i ∈ l, ∀ x y, f i x y ≤ g i x y) :
    ∃ w, Track S g a b l c d w ∧ u ≤ w := by
  induction t with
  | nil => contradiction
  | @cons a b c l d e u h t ih =>
    have h' := (inside b List.mem_cons_self a).2 h
    have hh := hf b List.mem_cons_self a c
    by_cases hn : l = []
    · subst l
      obtain ⟨rfl,rfl,rfl⟩ := t.empty
      exact ⟨_,.cons h' (.nil ((inside b List.mem_cons_self c).1 t.first)),add_le_add_left hh _⟩
    obtain ⟨w,s,hw⟩ := ih hn (fun i hi => inside i (List.mem_cons_of_mem _ hi))
      (fun i hi => hf i (List.mem_cons_of_mem _ hi))
    exact ⟨_,.cons h' s,add_le_add hh hw⟩

end CFMP7.Flow.Curvature
