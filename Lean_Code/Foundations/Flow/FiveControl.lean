import Lean_Code.Foundations.Flow.FiveAngle

/-! The two budgets can be bypassed independently wherever five
    common neighbours exist on the rim. Only the remaining edges
    need the dynamic splitting process. -/
namespace CFMP7.Flow
open Ball Annulus Real Winding
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v t : Tet V}
  {p : V → V3} {R : Frames} {n : V → Spec.V4}

/-- This condition includes a path across the opposite axis. No
    disjointness between the five contacts and this path is required. -/
def Direct (D : Ball.Complex V) (v : Tet V) : Prop :=
  Five D (v 0) (v 1) ∧ Bridge D v

theorem Direct.bound (ht : t ∈ D.blocks) (hp : Representative D p)
    (hc : Concentric D t p R) (a : Pair) (hi : Inside D t a.1)
    (C : Chart D (axes t a) (transformed p R a))
    (hx : cosh C.H = X p (axes t a 0) (axes t a 1))
    (hr : Direct D (axes t a)) :
    angleAt p (axes t a) < π-1/200 ∧ Brief D (axes t a) (transformed p R a) := by
  have inj := Ball.axes_inj (D.simple _ ht) a
  have hh := hx.trans_lt (hr.1.bound (axes_lower a hi) hp)
  obtain ⟨z,hz,hf,hx',hy,hs⟩ := hr.2.five_short inj C hh
  have ha : away (axes t a) ((axes t a) 2) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
  have hb : away (axes t a) ((axes t a) 3) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
  have hgood : ∀ w ∈ arc (axes t a) z, away (axes t a) w := by simp [arc,ha,hb,hz]
  constructor
  · rw [← turn_eq hp hc a hi (axis_lower hp (axes_lower a hi))]
    exact principal_short _ _ _ [z]
      (fun w hw => aligned_ne_zero hp hc a hi (hgood w hw).1 (hgood w hw).2) hs
  intro S r
  obtain ⟨hn,he⟩ := r.cocycle.refine_walk r.built (by simp [ha,hb])
  rw [← r.marked.eq_lift,← r.cocycle.frozen r.frozen hn,he]
  have hpath : (arc (axes t a) z).IsChain (rim D) := by simp [arc,hx',hy]
  rw [← r.cocycle.frozen hpath hgood] at hs
  simp [arc,walk, r.cocycle.onFace _ _ _ ha hb hz hf] at hs ⊢
  exact hs

theorem control_with_exceptions (hp : Representative D p)
    (one : ∀ v : Tet V, inner D (v 0) (v 1) →
      ∃ (n : V → Spec.V4) (C : Chart D v n), cosh C.H = X p (v 0) (v 1))
    (single : ∀ x y, inner D x y → ¬ Five D x y → SingleRoutes D x y)
    (double : ∀ t ∈ D.blocks, ∀ a : Pair, Inside D t a.1 →
      ¬ Direct D (axes t a) → Run D (axes t a))
    (inputs : ∀ t ∈ D.blocks, ∃ R : Frames, Concentric D t p R ∧
      (A p t ≤ 0 → Nonempty (BallMovie D t p R)) ∧
      ∀ a : Pair, Inside D t a.1 → ∃ C : Chart D (axes t a) (transformed p R a),
          cosh C.H = X p (axes t a 0) (axes t a 1)) :
    Ball.Controlled D p := by
  have lengths (x y : V) (hi : inner D x y) :
      ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4 := by
    let v : Tet V := ![x,y,x,y]
    obtain ⟨_,C,hx⟩ := one v hi
    by_cases h : Five D x y
    · exact Five.length (v := v) h hp hi C hx
    exact upper_of_single (SingleRoutes.project (v := v) (single x y hi h) hi.1 C hx)
  refine ⟨hp,?_,lengths⟩
  intro t ht
  obtain ⟨R,hc,hm,hr⟩ := inputs t ht
  have H (a : Pair) (hi : Inside D t a.1) :
      angleAt p (axes t a) < π-1/200 ∧ Brief D (axes t a) (transformed p R a) := by
    obtain ⟨C,hx⟩ := hr a hi
    by_cases h : Direct D (axes t a)
    · exact Direct.bound ht hp hc a hi C hx h
    exact ShortOrRun.bound ht hp hc a hi C hx (.inr (double t ht a hi h))
  refine ⟨positive_of_brief hm (fun i hi => (H (i,false) hi).2),
    bound_of_angle hp ht ?_ (fun a hi => (H a hi).1.le)⟩
  intro x y hi
  obtain ⟨l,h0,hx,_,h4⟩ := lengths x y hi
  rw [← hx]
  exact (Gram.cosh_upper h0 h4.le).le

def FiveFaces (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ a : Fin 5 → V, Function.Injective a ∧
    ∀ j, face D x y (a j) ∧ rim D x (a j) ∧ rim D (a j) y

omit [DecidableEq V] in
theorem FiveFaces.five {x y : V} (h : FiveFaces D x y) : Five D x y := by
  obtain ⟨a,ha,hf⟩ := h
  exact ⟨a,ha,fun j => (hf j).2⟩

theorem FiveFaces.bridge (h : FiveFaces D (v 2) (v 3)) : Bridge D v := by
  obtain ⟨a,ha,hf⟩ := h
  have hh : ∃ j, away v (a j) := by
    by_contra! hn
    have hs : Finset.univ.image a ⊆ ({v 0,v 1} : Finset V) := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      by_contra he
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at he
      exact hn j he
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ ha,Finset.card_univ,Fintype.card_fin] at hc
    have hb := Finset.card_insert_le (v 0) ({v 1} : Finset V)
    rw [Finset.card_singleton] at hb
    omega
  obtain ⟨j,hj⟩ := hh
  exact ⟨a j,hj,hf j⟩

theorem five_controlled (hp : Representative D p)
    (five : ∀ x y, inner D x y → FiveFaces D x y)
    (one : ∀ v : Tet V, inner D (v 0) (v 1) →
      ∃ (n : V → Spec.V4) (C : Chart D v n), cosh C.H = X p (v 0) (v 1))
    (inputs : ∀ t ∈ D.blocks, ∃ R : Frames, Concentric D t p R ∧
      (A p t ≤ 0 → Nonempty (BallMovie D t p R)) ∧
      ∀ a : Pair, Inside D t a.1 → ∃ C : Chart D (axes t a) (transformed p R a),
          cosh C.H = X p (axes t a 0) (axes t a 1)) :
    Ball.Controlled D p := by
  refine control_with_exceptions hp one (fun x y hi h => (h (five x y hi).five).elim)
    ?_ inputs
  intro t ht a hi h
  have h' : inner D (axes t a 2) (axes t a 3) := by
    obtain ⟨j,b⟩ := a
    cases b
    · exact hi.2
    · exact hi.1
  exact (h ⟨(five _ _ (axes_lower a hi)).five, (five _ _ h').bridge⟩).elim

end
end CFMP7.Flow
