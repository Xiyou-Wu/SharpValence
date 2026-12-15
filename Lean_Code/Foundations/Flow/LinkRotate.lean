import Lean_Code.Foundations.Flow.LinkTracks

namespace CFMP7.Flow.Curvature
variable {V : Type} {R S : V → V → Prop} {f g : V → V → V → ℤ}
  {a b c d e j : V} {l k : List V} {u w : ℤ}

theorem Track.locate (t : Track S f a b l c d u) (R : V → V → Prop) :
    Track R f a b l c d u ∨ ∃ x y m n v w, l = m++n ∧ u = v+w ∧
      Track S f a b m x y v ∧ Track S f x y n c d w ∧ ¬R x y := by
  induction t with
  | @nil a b h =>
    by_cases hn : R a b
    · exact .inl (.nil hn)
    exact .inr ⟨a,b,[],[],0,0,rfl,by simp,.nil h,.nil h,hn⟩
  | @cons a b c l d e u h t ih =>
    by_cases hn : R a b
    · rcases ih with hold|⟨x,y,m,n,v,w,rfl,rfl,s,r,ne⟩
      · exact .inl (.cons hn hold)
      exact .inr ⟨x,y,b::m,n,_,w,rfl,by rw [add_assoc],.cons h s,r,ne⟩
    exact .inr ⟨a,b,[],_,0,_,rfl,by simp,.nil h,.cons h t,hn⟩

theorem SimpleBound.extend (h : SimpleBound R f)
    (fresh : ∀ ⦃a b l u⦄, Track S f a b l a b u → l.Nodup → l ≠ [] → ¬R a b →
      u ≤ 3*(l.length : ℤ)-6) : SimpleBound S f := by
  intro a b l u t nd ne
  rcases t.locate R with hold|⟨x,y,m,n,v,w,rfl,rfl,s,r,hn⟩
  · exact h hold nd ne
  have hn' : n++m ≠ [] := by simpa [List.append_eq_nil_iff,and_comm] using ne
  have hnd : (n++m).Nodup := by
    obtain ⟨hm,hn,hd⟩ := List.nodup_append.mp nd
    exact List.nodup_append.mpr ⟨hn,hm,fun i hi j hj => (hd j hj i hi).symm⟩
  simpa [add_comm] using fresh (r.append s) hnd hn' hn

theorem Track.strip (t : Track S f a b l a b u) (nd : l.Nodup) (ne : l ≠ []) (ab : a ≠ b) :
    ∃ p q m w, l = b::(m++[a]) ∧ Track S f b q m p a w ∧
      u = f b a q + w + f a p b ∧ m.Nodup ∧ a ∉ m ∧ b ∉ m := by
  obtain ⟨q,k,v,rfl,s,he⟩ := t.peel ne
  have hk : k ≠ [] := by
    rintro rfl
    exact ab s.empty.1.symm
  obtain ⟨p,m,w,rfl,r,hv⟩ := s.pop hk
  simp only [List.nodup_cons,List.mem_append,List.mem_singleton,not_or,List.nodup_append] at nd
  exact ⟨p,q,m,w,rfl,r,by omega,nd.2.1,fun h => nd.2.2.2 a h a rfl rfl,nd.1.1⟩

structure Gauge (f : V → V → V → ℤ) : Prop where
  zero : ∀ i j, f i j j = 0
  tri : ∀ i j k l, f i j l ≤ f i j k + f i k l

def Tip (f : V → V → V → ℤ) (x y z : V) : Prop :=
  f x y z ≤ 1 ∧ f x z y ≤ 1 ∧ f y x z ≤ 1 ∧ f y z x ≤ 1 ∧ f z x y ≤ 1 ∧ f z y x ≤ 1

theorem Tip.swap (h : Tip f a b c) : Tip f b a c := by unfold Tip at *; tauto

theorem spoke (h : SimpleBound R f) (s : Track R f b e l d a w)
    (hz : R a b) (nd : l.Nodup) (ha : a ∉ l) (hb : b ∉ l) (hne : a ≠ b) :
    f b a e + w + f a d b ≤ 3*((l.length : ℤ)+2)-6 := by
  have ht := (Track.cons hz s).append (.cons s.last (.nil hz))
  have hs : (b::l++[a]).Nodup := by
    simp [List.nodup_append,nd,hb,hne.symm]
    rintro _ h rfl
    exact ha h
  have hh := h ht hs (by simp)
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_add,Nat.cast_one,
    Nat.cast_zero] at hh
  omega

end CFMP7.Flow.Curvature
