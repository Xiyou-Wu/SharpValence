import Lean_Code.Foundations.Flow.ShortSpokes
import Lean_Code.Foundations.Annulus.Handoff

/-! A mixed proof may switch to a two-step angular path independently
    for each ordering of each inside pair. This avoids disjoint mark
    selection when one of the two axes has six across-disks. -/
namespace CFMP7.Flow
open Ball Annulus Real Winding
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V}
  {t v : Tet V} {n : V → Spec.V4} {p : V → V3} {R : Frames}

def ShortOrRun (D : Ball.Complex V) (v : Tet V) : Prop :=
  (Six D (v 0) (v 1) ∧ Bridge D v) ∨ Run D v

def Brief (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) : Prop :=
  ∀ S : Shrink, Reference D v n S → |S.lift 0| < π-1/200

theorem ShortOrRun.bound (ht : t ∈ D.blocks) (hp : Representative D p)
    (hc : Concentric D t p R) (a : Pair) (hi : Inside D t a.1)
    (C : Chart D (axes t a) (transformed p R a))
    (hx : cosh C.H = X p (axes t a 0) (axes t a 1))
    (hr : ShortOrRun D (axes t a)) :
    angleAt p (axes t a) < π-1/200 ∧ Brief D (axes t a) (transformed p R a) := by
  let v := axes t a
  have inj := Ball.axes_inj (D.simple _ ht) a
  rcases hr with ⟨hs,hb⟩|hr
  · have hh := hs.narrow (inj.ne (by decide)) C
    refine ⟨?_,fun _ r => hb.lift inj C hh r⟩
    obtain ⟨z,hz,_,_,_,hs⟩ := hb.short inj C hh
    rw [← turn_eq hp hc a hi (axis_lower hp (axes_lower a hi))]
    refine principal_short _ _ _ [z] ?_ hs
    intro w hw
    have ha : away v (v 2) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
    have hb' : away v (v 3) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
    have hw' : away v w := by
      change w ∈ [v 2,z,v 3] at hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl|rfl <;> assumption
    exact aligned_ne_zero hp hc a hi hw'.1 hw'.2
  obtain ⟨_,_,hseed,hprocess,hz,_,_,_,hn,he,htrace⟩ := hr
  obtain ⟨f,hv,_,hb⟩ := routed_of_process hseed hprocess hz hn he htrace
  have hm : Measured D t p R a f := by
    obtain ⟨H,gap,m,hH,hx,hc',hg,hz,hpk⟩ := C.contactData ht hx
    exact ⟨H,gap,hH,hx,hg,hz,hpk f hv,fun k _ => per_branch hv inj hc' k⟩
  obtain ⟨k,hf,hs⟩ := short_of_measured hv hb hm
  refine ⟨final_turn hp ht hc a hi ⟨f,k⟩ hf hs,fun S r => ?_⟩
  have h := (r.all inj hv k hf.2.2).eq_lift
  rw [← h]
  exact hs

theorem positive_of_brief (movie : A p t ≤ 0 → Nonempty (BallMovie D t p R))
    (brief : ∀ i, Inside D t i →
      Brief D (axes t (i,false)) (transformed p R (i,false))) : 0 < A p t := by
  by_contra! h
  obtain ⟨M⟩ := movie h
  obtain ⟨N,hs,hn⟩ := M.ideal.winding
  have he (i : Fin 3) (b : Bool) :
      (M.chart i b).lift 0 = (M.chart i b).phi 0 + 2 * π * N i := by
    have hr : (M.ideal.ratio i 1).arg ∈ Set.Icc 0 π :=
      ⟨Complex.arg_nonneg_iff.mpr (M.ideal.upper i), Complex.arg_le_pi _⟩
    exact (M.chart i b).propagate hr (by rw [M.matchIdeal]; exact hn i b) 0
  have hz (i : Fin 3) (hi : ¬Inside D t i) : N i = 0 := by
    obtain ⟨b,hb⟩ := M.boundary i hi
    exact (M.chart i b).collapse_zero hb (he i b)
  obtain ⟨i,hi,hneg⟩ := neg_axis (Inside D t) N hs hz
  have hb := brief i hi _ (M.reference i hi false)
  linarith only [hb,neg_lift hneg (he i false),((M.chart i false).phi_range 0).2,
    neg_le_abs ((M.chart i false).lift 0)]

theorem mixed_control (hp : Representative D p)
    (lengths : ∀ x y, inner D x y →
      ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4)
    (inputs : ∀ t ∈ D.blocks, ∃ R : Frames, Concentric D t p R ∧
      (A p t ≤ 0 → Nonempty (BallMovie D t p R)) ∧
      ∀ a : Pair, Inside D t a.1 → ShortOrRun D (axes t a) ∧
        ∃ C : Chart D (axes t a) (transformed p R a),
          cosh C.H = X p (axes t a 0) (axes t a 1)) :
    Ball.Controlled D p := by
  refine ⟨hp,?_,lengths⟩
  intro t ht
  obtain ⟨R,hc,hm,hr⟩ := inputs t ht
  have H (a : Pair) (hi : Inside D t a.1) :
      angleAt p (axes t a) < π-1/200 ∧ Brief D (axes t a) (transformed p R a) := by
    obtain ⟨h,C,hx⟩ := hr a hi
    exact ShortOrRun.bound ht hp hc a hi C hx h
  refine ⟨positive_of_brief hm (fun i hi => (H (i,false) hi).2),
    bound_of_angle hp ht ?_ (fun a hi => (H a hi).1.le)⟩
  intro x y hi
  obtain ⟨l,h0,hx,_,h4⟩ := lengths x y hi
  rw [← hx]
  exact (Gram.cosh_upper h0 h4.le).le

theorem mixed_length (hne : v 0 ≠ v 1) (C : Chart D v n)
    (hx : cosh C.H = X p (v 0) (v 1))
    (h : Six D (v 0) (v 1) ∨ SingleRoutes D (v 0) (v 1)) :
    ∃ H, 0 ≤ H ∧ cosh H = X p (v 0) (v 1) ∧ H ≤ 532/135 ∧ H < 4 := by
  rcases h with h | h
  · have hh := h.narrow hne C
    exact ⟨C.H,C.pos.le,hx,by linarith,by linarith⟩
  exact upper_of_single (h.project hne C hx)

/-- A direct incidence criterion, stronger than having many common
    rim neighbours only in that each neighbour also spans a face. -/
def SixFaces (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ a : Fin 6 → V, Function.Injective a ∧
    ∀ j, face D x y (a j) ∧ rim D x (a j) ∧ rim D (a j) y

omit [DecidableEq V] in
theorem SixFaces.six (h : SixFaces D x y) : Six D x y := by
  obtain ⟨a,ha,hf⟩ := h
  exact ⟨a,ha,fun j => (hf j).2⟩

theorem SixFaces.bridge (h : SixFaces D (v 2) (v 3)) : Bridge D v := by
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

theorem six_controlled (hp : Representative D p)
    (six : ∀ x y, inner D x y → SixFaces D x y)
    (one : ∀ v : Tet V, inner D (v 0) (v 1) →
      ∃ (n : V → Spec.V4) (C : Chart D v n), cosh C.H = X p (v 0) (v 1))
    (inputs : ∀ t ∈ D.blocks, ∃ R : Frames, Concentric D t p R ∧
      (A p t ≤ 0 → Nonempty (BallMovie D t p R)) ∧
      ∀ a : Pair, Inside D t a.1 → ∃ C : Chart D (axes t a) (transformed p R a),
          cosh C.H = X p (axes t a 0) (axes t a 1)) :
    Ball.Controlled D p := by
  refine mixed_control hp ?_ ?_
  · intro x y hi
    let v : Tet V := ![x,y,x,y]
    obtain ⟨n,C,hx⟩ := one v hi
    exact mixed_length (v := v) hi.1 C hx (.inl (six x y hi).six)
  intro t ht
  obtain ⟨R,hc,hm,hr⟩ := inputs t ht
  refine ⟨R,hc,hm,?_⟩
  intro a hi
  have h' : inner D (axes t a 2) (axes t a 3) := by
    obtain ⟨j,b⟩ := a
    cases b
    · exact hi.2
    · exact hi.1
  exact ⟨.inl ⟨(six _ _ (axes_lower a hi)).six, (six _ _ h').bridge⟩,hr a hi⟩

end
end CFMP7.Flow
