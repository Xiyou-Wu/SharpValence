import Lean_Code.Foundations.Flow.LinkRotate

/-! Gluing a triangle over a chain of at least five segments
    preserves the boundary turning inequality. -/
namespace CFMP7.Flow.Curvature
variable {V : Type} {R S : V → V → Prop} {f g : V → V → V → ℤ}
  {a b z p q : V} {l : List V} {u : ℤ}

private theorem split (hf : Gauge f) (h : SimpleBound R f) (t : Track R f b q l p a u)
    (nd : l.Nodup) (ha : a ∉ l) (hb : b ∉ l)
    (az : a ≠ z) (zb : z ≠ b) (h1 : R a z) (h2 : R z b) (tip : Tip f a b z)
    (hz : z ∈ l) :
    f b a q + u + f a p b ≤ 3*((l.length : ℤ)+2)-6 := by
  obtain ⟨i,j,m,n,v,w,rfl,r,s,rfl⟩ := t.cut hz
  obtain ⟨dm,dn,dis⟩ := List.nodup_append.mp nd
  obtain ⟨hn,dn⟩ := List.nodup_cons.mp dn
  have hm : z ∉ m := fun e => dis z e _ List.mem_cons_self rfl
  simp only [List.mem_append,List.mem_cons,not_or] at ha hb
  have hr := spoke h r h2 dm hm hb.1 zb
  have hs := spoke h s h1 dn ha.2.2 hn az
  have h3 := hf.tri a p z b
  have h4 := hf.tri b a z q
  have h5 := hf.tri z i b j
  have h6 := hf.tri z b a j
  obtain ⟨_,u1,u2,_,_,u3⟩ := tip
  simp only [List.length_append,List.length_cons,Nat.cast_add,Nat.cast_one]
  omega

private theorem detour (hf : Gauge f) (h : SimpleBound R g) (t : Track R f b q l p a u)
    (nd : l.Nodup) (ha : a ∉ l) (hb : b ∉ l)
    (az : a ≠ z) (zb : z ≠ b) (ab : a ≠ b) (h1 : R a z) (h2 : R z b)
    (tip : Tip f a b z) (hz : z ∉ l) (ne : l ≠ [])
    (hg : ∀ i j k, f i j k ≤ g i j k) (big : 5 ≤ g z a b) :
    f b a q + u + f a p b ≤ 3*((l.length : ℤ)+2)-6 := by
  obtain ⟨w,r,hw⟩ := t.change ne (S:=R) (fun _ _ _ => ⟨id,id⟩) (fun i _ => hg i)
  have hc := spoke h (.cons h2 r) h1 (List.nodup_cons.mpr ⟨hb,nd⟩)
    (by simp [ab,ha]) (by simp [zb,hz]) az
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hc
  obtain ⟨_,u1,u2,_⟩ := tip
  linarith only [hc,hw,big,u1,u2,hf.tri a p z b,hf.tri b a z q,hg b z q,hg a p z]

theorem triangle (hf : Gauge f) (h : SimpleBound R f)
    (t : Track S f a b l a b u) (nd : l.Nodup) (ne : l ≠ [])
    (old : ∀ i j, S i j → R i j ∨ i = a ∧ j = b ∨ i = b ∧ j = a)
    (az : a ≠ z) (zb : z ≠ b) (ab : a ≠ b) (h1 : R a z) (h2 : R z b)
    (tip : Tip f a b z) (hg : ∀ i j k, f i j k ≤ g i j k)
    (big : 5 ≤ g z a b) (h' : SimpleBound R g) :
    u ≤ 3*(l.length : ℤ)-6 := by
  obtain ⟨p,q,m,w,rfl,s,rfl,dm,ha,hb⟩ := t.strip nd ne ab
  by_cases hn : m = []
  · subst m
    obtain ⟨rfl,rfl,rfl⟩ := s.empty
    simp [hf.zero]
  have aux (i : V) (hi : i ∈ m) : i ≠ a ∧ i ≠ b :=
    ⟨fun he => ha (he ▸ hi),fun he => hb (he ▸ hi)⟩
  have red (i : V) (hi : i ∈ m) (j : V) : (S i j → R i j) ∧ (S j i → R j i) := by
    obtain ⟨ia,ib⟩ := aux i hi
    constructor
    · intro he
      simpa [ia,ib] using old _ _ he
    · intro he
      simpa [ia,ib] using old _ _ he
  obtain ⟨v,r,hw⟩ := s.change hn red (g:=f) (fun _ _ _ _ => le_rfl)
  have hh : f b a q + v + f a p b ≤ 3*((m.length : ℤ)+2)-6 := by
    by_cases hz : z ∈ m
    · exact split hf h r dm ha hb az zb h1 h2 tip hz
    exact detour hf h' r dm ha hb az zb ab h1 h2 tip hz hn hg big
  simp only [List.length_cons,List.length_append,List.length_nil,Nat.cast_add,Nat.cast_one,
    Nat.cast_zero]
  omega

end CFMP7.Flow.Curvature
