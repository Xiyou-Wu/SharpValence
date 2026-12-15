import Lean_Code.Proofs.Quant.Share

/-! R2 ch:real. The relation of representing a single virtual position
is an equivalence relation, and either neighbor is unique up to it. -/
noncomputable section
namespace CFMPA.Quant.Physical
namespace Program
variable {Y : Type} {q : Program Y}

structure Stable (q : Program Y) : Prop where
  lower : ∀ i, 2 ≤ q.last i
  trans : ∀ {i j k}, q.same i j → q.same j k → q.same i k
  symm : ∀ {i j}, q.same i j → q.same j i
  agree : ∀ {i j}, q.same i j → q.last i = q.last j ∧ q.flow i = q.flow j ∧ q.dir i = q.dir j
  swap : ∀ {i j u}, q.near i j u → q.near j i (!u)
  move : ∀ {i j k u}, q.same i j → q.near j k u → q.near i k u
  unique : ∀ {i j k u}, q.near i j u → q.near i k u → q.same j k

namespace Stable
variable (h : q.Stable) {x y z : q.Ticket}

include h
theorem move' {i j k u} (ha : q.near i j u) (hb : q.same j k) : q.near i k u := by
  simpa using h.swap (h.move (h.symm hb) (h.swap ha))

theorem reverse (a : q.equivalent x y) : q.equivalent y x := by
  rcases a with ⟨e,b,c⟩|⟨b,c,u,v,ha,hb,rfl,hf,hd,hn⟩
  · exact Or.inl ⟨h.symm e,b.symm,c.symm⟩
  exact Or.inr ⟨c,b,!u,u,hb,ha,(Bool.not_not _).symm,hf.symm,hd.symm,h.swap hn⟩

theorem along (a : q.equivalent x y) (b : q.equivalent y z) : q.equivalent x z := by
  rcases a with ⟨e,f,g⟩|⟨l,r,u,v,hu,hv,rfl,ha,hb,hc⟩
  · obtain ⟨he,hf,hg⟩ := h.agree e
    rcases b with ⟨i,j,k⟩|⟨l,r,u,v,hu,hv,hd,ha,hb,hc⟩
    · exact Or.inl ⟨h.trans e i,f.trans j,g.trans k⟩
    exact Or.inr ⟨f.trans l,r,u,v,by rw [g,he,hu],hv,hd,hf.trans ha,hg.trans hb,h.move e hc⟩
  rcases b with ⟨i,j,k⟩|⟨_,m,w,t,hw,ht,rfl,h₁,h₂,h₃⟩
  · obtain ⟨he,hf,hg⟩ := h.agree i
    exact Or.inr ⟨l,j.symm.trans r,u,!u,hu,by rw [← k,hv,he],rfl,ha.trans hf,hb.trans hg,h.move' hc i⟩
  have hw' : w = !u := by
    have := h.lower y.parent
    cases u <;> cases w <;> simp [tip] at * <;> omega
  subst w
  have hh := h.unique (h.swap hc) h₃
  exact Or.inl ⟨hh,l.trans m.symm,by rw [hu,ht,Bool.not_not,(h.agree hh).1]⟩

theorem compatible (a : q.equivalent x y) :
    q.next.last x = q.next.last y ∧ q.next.flow x = q.next.flow y ∧
    q.next.dir x = q.next.dir y := by
  rcases a with ⟨e,f,g⟩|⟨l,r,u,v,hu,hv,rfl,ha,hb,hc⟩
  · obtain ⟨he,hf,hg⟩ := h.agree e
    simp [next,f,g,he,hf,hg]
  cases u <;> simp [next,l,r,hu,hv,tip,ha,hb]

theorem single {u} (a : q.neighbors x y u) (b : q.neighbors x z u) :
    q.equivalent y z := by
  obtain ⟨e,f,hx,hy,⟨ef,_⟩,hef,he⟩ := a
  obtain ⟨i,j,hi,hz,⟨ij,_⟩,hij,hj⟩ := b
  have hf := (h.agree ef).1
  have hk := (h.agree ij).1
  have h₁ := f.le
  have h₂ := j.le
  apply h.along hy
  refine h.along ?_ (h.reverse hz)
  rcases h.along (h.reverse hx) hi with ⟨h₃,h₄,h₅⟩|⟨_,_,a,b,ea,ib,rfl,_⟩
  · rw [h₅] at he
    exact Or.inl ⟨h.trans (h.symm ef) (h.trans h₃ ij),hef.symm.trans (h₄.trans hij),he.unique hj⟩
  cases u <;> cases a <;> simp [tip,StepTo] at he hj ea ib <;> omega

theorem advance : q.next.Stable := by
  refine ⟨fun i => ?_,fun a b => h.along a b,h.reverse,h.compatible,?_,?_,h.single⟩
  · unfold next; dsimp; split <;> decide
  · rintro x y u ⟨e,f,hx,hy,hs,hb,ht⟩
    exact ⟨f,e,hy,hx,hs.symm,hb.symm,ht.flip⟩
  · rintro x y z u he ⟨a,b,ha,hb,hn,hc,hd⟩
    exact ⟨a,b,h.along he ha,hb,hn,hc,hd⟩

end Stable
end Program

theorem stable (n : ℕ) : (p n).Stable := by
  induction n with
  | succ n ih => exact ih.advance
  | zero =>
    change root.Stable
    refine ⟨fun i => ?_,fun h e => Eq.trans h e,fun h => Eq.symm h,?_,?_,?_,?_⟩
    · cases i <;> simp [root]
    · rintro i j (e : i = j)
      subst j; exact ⟨rfl,rfl,rfl⟩
    · rintro (_|⟨b,i⟩) (_|⟨c,j⟩) u h <;> simp [root] at *
      exact ⟨h.1.symm,h.2.flip⟩
    · rintro i j k u (e : i = j) h
      subst j; exact h
    · rintro (_|⟨b,i⟩) (_|⟨c,j⟩) (_|⟨d,k⟩) u h e <;> simp [root] at *
      exact ⟨h.1.symm.trans e.1,Fin.ext (h.2.unique e.2)⟩

end CFMPA.Quant.Physical
