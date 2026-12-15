import Lean_Code.Foundations.Flow.HallSeeds

/-! A direct annular shortcut. Seven disks touching both walls force
    a narrow annulus. Every two-segment boundary path in that annulus
    is short, even if it visits one of the same seven disks. -/
namespace CFMP7.Flow
open Ball Annulus Real Finset Winding
noncomputable section

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {x y : V}
  {v : Tet V} {n : V → Spec.V4} {p : V → V3}

def Across (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ a : Fin 7 → V, Function.Injective a ∧ ∀ j, rim D x (a j) ∧ rim D (a j) y

def Bridge (D : Ball.Complex V) (v : Tet V) : Prop :=
  ∃ z, away v z ∧ face D (v 2) (v 3) z ∧ rim D (v 2) z ∧ rim D z (v 3)

theorem Across.routes (h : Across D x y) : SingleRoutes D x y := by
  obtain ⟨_,ha,hr⟩ := h
  exact single_of_frozen ha hr

theorem width_le_H (C : Chart D v n) (i : V) : rayWidth n i ≤ C.H := by
  by_cases h : i = v 0
  · rw [h,C.left_width]
    exact C.pos.le
  by_cases h' : i = v 1
  · rw [h',C.right_width]
    exact C.pos.le
  have ⟨hl,hu⟩ := C.contained ((C.members _).mpr ⟨h,h'⟩)
  linarith

def Six (D : Ball.Complex V) (x y : V) : Prop :=
  ∃ a : Fin 6 → V, Function.Injective a ∧ ∀ j, rim D x (a j) ∧ rim D (a j) y

theorem wall_charge {m : ℕ} (a : Fin m → V) (ha : Function.Injective a)
    (hr : ∀ j, rim D (v 0) (a j) ∧ rim D (a j) (v 1))
    (hne : v 0 ≠ v 1) (C : Chart D v n) : (m:ℝ) * Annulus.B C.H ≤ C.H := by
  have hd (j : Fin m) : rayWidth n (a j) = C.H := by
    have hu := C.radial _ _ (hr j).1
    have hv := C.radial _ _ (hr j).2
    have hl := abs_sub_le (C.middle (v 0)) (C.middle (a j)) (C.middle (v 1))
    have h0 : C.middle (v 0) = 0 := by simp [Chart.middle]
    have h1 : C.middle (v 1) = C.H := by simp [Chart.middle,hne.symm]
    have hw := hl.trans (add_le_add hu hv)
    rw [C.left_width,C.right_width,h0,h1,zero_sub,abs_neg,abs_of_pos C.pos] at hw
    exact (width_le_H C _).antisymm (by linarith)
  have he := chart_charge C (univ.image a)
  rw [sum_image ha.injOn] at he
  simpa [hd] using he

theorem Six.narrow (h : Six D (v 0) (v 1)) (hne : v 0 ≠ v 1)
    (C : Chart D v n) : C.H ≤ 189/128 := by
  obtain ⟨a,ha,hr⟩ := h
  have he := wall_charge a ha hr hne C
  have h1 := radial (t := 2*(3/5)) (by norm_num) (by norm_num) C.H
  change _ ≤ 4 * Annulus.f (2*(3/5)/2) at h1
  rw [show (2:ℝ)*(3/5)/2 = 3/5 by norm_num] at h1
  have h2 := f_upper (x := 3/5) (by norm_num) (by norm_num)
  norm_num at he h1 h2
  linarith only [he,h1,h2]

theorem Across.narrow (h : Across D (v 0) (v 1)) (hne : v 0 ≠ v 1)
    (C : Chart D v n) : C.H ≤ 133/108 := by
  obtain ⟨a,ha,hr⟩ := h
  have he := wall_charge a ha hr hne C
  norm_num at he
  linarith only [he,radial_single (x := 1/2) (by norm_num) le_rfl C.H]

def arc (v : Tet V) (z : V) := [v 2,z,v 3]

theorem Bridge.short (h : Bridge D v) (hi : Function.Injective v)
    (C : Chart D v n) (hh : C.H ≤ 189/128) :
    ∃ z, away v z ∧ face D (v 2) (v 3) z ∧ rim D (v 2) z ∧ rim D z (v 3) ∧
      |traceAngle n (arc v z)| < π-1/200 := by
  obtain ⟨z,hz,hf,hx,hy⟩ := h
  have ha : away v (v 2) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hb : away v (v 3) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have htu := C.angular _ _ hx ha hz
  have htv := C.angular _ _ hy hz hb
  have hw (i : V) : 2*alpha (rayWidth n i) ≤ C.H :=
    (alpha_le_half (C.nonneg i)).trans (width_le_H C _)
  refine ⟨z,hz,hf,hx,hy,?_⟩
  simp only [arc,traceAngle,List.tail_cons,List.zip_cons_cons,List.zip_nil_right,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  linarith only [abs_add_le (turn (n (v 2)) (n z)) (turn (n z) (n (v 3))),
    htu,htv,hw z,hw (v 2),hw (v 3),hh,Real.pi_gt_three]

theorem Bridge.lift (h : Bridge D v) (hi : Function.Injective v)
    (C : Chart D v n) (hh : C.H ≤ 189/128)
    {S : Shrink} (r : Reference D v n S) : |S.lift 0| < π-1/200 := by
  obtain ⟨z,hz,hf,hx,hy,ht⟩ := h.short hi C hh
  have ha : away v (v 2) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hb : away v (v 3) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  obtain ⟨hn,he⟩ := r.cocycle.refine_walk r.built (by simp [ha,hb])
  rw [← r.marked.eq_lift,← r.cocycle.frozen r.frozen hn,he]
  have hc : (arc v z).IsChain (rim D) := by simp [arc,hx,hy]
  rw [← r.cocycle.frozen hc (by simp [arc,ha,hb,hz])] at ht
  simp [arc,walk, r.cocycle.onFace _ _ _ ha hb hz hf] at ht ⊢
  exact ht

end
end CFMP7.Flow
