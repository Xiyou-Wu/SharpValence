import Lean_Code.Foundations.Flow.WaveFan

/-! Edges in the development, and surjectivity on each link. -/
namespace CFMP7.Flow.Wave
open Ball Curvature
variable {V : Type} {D : Ball.Complex V} {n : ℕ} {a o : V}

abbrev Point (V : Type) := Σ n, Node V n

def label (u : Point V) : V := val u.2
def Alive (D : Ball.Complex V) (o : V) (u : Point V) : Prop := u.2 ∈ Live D o u.1
def origin (o : V) : Point V := ⟨0,o⟩

theorem origin_alive (D : Ball.Complex V) (o : V) : Alive D o (origin o) := by
  change (show Node V 0 from o) ∈ Live D o 0
  rw [Live]
  exact rfl

inductive Hop (D : Ball.Complex V) (o : V) : Point V → Point V → Prop
  | up {n : ℕ} {x : Node V n} {y : Node V (n+1)}
      (hx : x ∈ Live D o n) (hy : y ∈ Live D o (n+1)) (h : x ∈ prev y) :
      Hop D o ⟨n,x⟩ ⟨n+1,y⟩
  | down {n : ℕ} {x : Node V n} {y : Node V (n+1)}
      (hx : x ∈ Live D o n) (hy : y ∈ Live D o (n+1)) (h : x ∈ prev y) :
      Hop D o ⟨n+1,y⟩ ⟨n,x⟩
  | across {n : ℕ} {x y : Node V n} (hx : x ∈ Live D o n) (hy : y ∈ Live D o n)
      (h : Peer D x y) : Hop D o ⟨n,x⟩ ⟨n,y⟩

variable {u v w : Point V}

theorem Hop.flip (h : Hop D o u v) : Hop D o v u := by
  cases h with
  | up hx hy hp => exact .down hx hy hp
  | down hx hy hp => exact .up hx hy hp
  | across hx hy hp => exact .across hy hx hp.flip

theorem Hop.alive (h : Hop D o u v) : Alive D o v := by
  cases h <;> assumption

theorem Hop.edge (h : Hop D o u v) (hl : Local D) : Edge D (label u) (label v) := by
  cases h with
  | up _ hy hp => exact (hl.coherent _ _ hy hp).2.1.1
  | down _ hy hp => exact (hl.coherent _ _ hy hp).2.1.1.flip
  | across _ _ hp => exact hp.edge

theorem climb {x : Node V n} (hx : x ∈ Live D o n) (h : Next D x a) :
    ∃ v, Hop D o ⟨n,x⟩ v ∧ label v = a :=
  ⟨_,.up hx (child_live hx h) (child_prev.mpr (.inl rfl)),rfl⟩

theorem Local.covers (hl : Local D) {x : Node V n} (hx : x ∈ Live D o n)
    (h : Edge D (val x) a) : ∃ v, Hop D o ⟨n,x⟩ v ∧ label v = a := by
  induction n with
  | zero => exact climb hx ⟨h,by simp [Clear]⟩
  | succ n ih =>
    by_cases hc : Clear D x a
    · exact climb hx ⟨h,hc⟩
    rw [Clear] at hc
    push Not at hc
    obtain ⟨p,hp,ha⟩ := hc
    obtain ⟨hpl,hpx,he⟩ := hl.coherent o n hx hp
    by_cases hn : val p = a
    · exact ⟨_,.down hpl hx hp,hn⟩
    have hf := ha hn
    obtain ⟨v,hv,eq⟩ := ih hpl (front (turn hf))
    cases hv with
    | @up _ _ y _ hy hp' =>
      refine ⟨_,.across hx hy ?_,eq⟩
      change val y = a at eq
      rw [Peer]
      exact ⟨p,hp,hp',by rw [eq]; exact swap hf⟩
    | @down m y _ hy _ hp' =>
      change val y = a at eq
      have hh := hpx.2
      rw [Clear] at hh
      exact ((hh y hp').2 (by rw [eq]; exact turn hf)).elim
    | @across _ _ y _ hy hpy =>
      change val y = a at eq
      have hh : y ∈ prev x := by
        rw [he]
        exact child_prev.mpr (.inr ⟨hy,hpy,by rw [eq]; exact turn hf⟩)
      exact ⟨_,.down hy hx hh,eq⟩

end CFMP7.Flow.Wave
