import Lean_Code.Foundations.Assembly.Original

/-! R2 Theorem 1.3, first sentence. Propagate the quantitative part of
the finite CFMP7 estimate, which is not stored in Ball.Controlled. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Assembly CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Ball CFMP7.Flow CFMP7.Winding Real
open scoped Classical
attribute [local instance] Stage.finite Stage.live

variable {V T : Type} {D : Ball.Complex V} {p : V → V3}

def Capped (D : Ball.Complex V) (p : V → V3) : Prop :=
  ∀ t ∈ D.blocks, ∀ σ : Fin 4 → Fin 4, Function.Injective σ →
    angleAt p (t ∘ σ) ≤ π - 1/200

private theorem axes_cap [Fintype V] (q : Qualified D)
    (hp : Ball.Controlled D p) (hr : ∀ t ∈ D.blocks, ∀ a : Pair,
      Inside D t a.1 → Ball.Run D (axes t a))
    (t : Tet V) (ht : t ∈ D.blocks) (a : Pair) :
    angleAt p (axes t a) ≤ π-1/200 := by
  let s := axes t a
  have hin : Function.Injective s := Ball.axes_inj (D.simple t ht) _
  have hg (j k : Fin 4) (ne : j ≠ k) := X_ge hp.1 (hin.ne ne)
  have hi (j k : Fin 4) (ne : j ≠ k) (hn : ¬rim D (s j) (s k)) :
      inner D (s j) (s k) :=
    ⟨hin.ne ne,⟨t,ht,axes_mem t _ j,axes_mem t _ k⟩,hn⟩
  change angleAt p s ≤ _
  by_cases h01 : rim D (s 0) (s 1)
  · have h1 := hp.1.2.1 _ _ (hin.ne (show (0:Fin 4) ≠ 1 by decide))
    rw [if_pos h01] at h1
    rw [angleAt,h1,Gram.angle_zero _ _ _ _ _ (hg _ _ (by decide)) (hg _ _ (by decide))
      (hg _ _ (by decide)) (hg _ _ (by decide))]
    linarith only [Real.pi_gt_three]
  have h0 := hi 0 1 (by decide) h01
  by_cases h23 : rim D (s 2) (s 3)
  · have h1 := hp.1.2.1 _ _ (hin.ne (show (2:Fin 4) ≠ 3 by decide))
    rw [if_pos h23] at h1
    have hh := delta_eq_sq hp.1 s
    rw [h1] at hh
    rw [angleAt,h1]
    obtain ⟨l,hlo,hx,_,hu⟩ := hp.2.2 _ _ h0
    have hx' : X p (s 0) (s 1) ≤ 32 := hx.symm.trans_le (Gram.cosh_upper hlo hu.le).le
    exact Gram.rim_angle (hg _ _ (by decide)) (hg _ _ (by decide)) (hg _ _ (by decide))
      (hg _ _ (by decide)) (hg _ _ (by decide)) hx' (hh.symm ▸ sq_nonneg _)
  have h2 := hi 2 3 (by decide) h23
  have inside : Inside D t a.1 := by
    rcases a with ⟨i,b⟩
    cases b
    · exact ⟨h0,h2⟩
    · exact ⟨h2,h0⟩
  obtain ⟨R,hc⟩ := frames_exist V D q p hp.1 t ht
  obtain ⟨C,hx⟩ := diskCharts V D q p hp.1 t ht R hc a inside
  exact (ShortOrRun.bound ht hp.1 hc a inside C hx (.inr (hr t ht a inside))).1.le

set_option maxHeartbeats 800000 in
private theorem choose_axes : ∀ i j k l : Fin 4,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ∃ x : Fin 3, ∃ y : Bool, Slot.unordered (i,j) (axes id (x,y) 0,axes id (x,y) 1) ∧
      Slot.unordered (k,l) (axes id (x,y) 2,axes id (x,y) 3) := by
  decide +kernel

theorem capped_of_run [Fintype V] (q : Qualified D) (hp : Ball.Controlled D p)
    (hr : ∀ t ∈ D.blocks, ∀ a : Pair, Inside D t a.1 → Ball.Run D (axes t a)) :
    Capped D p := by
  intro t ht σ hσ
  obtain ⟨x,y,h01,h23⟩ := choose_axes (σ 0) (σ 1) (σ 2) (σ 3)
    (hσ.ne (by decide)) (hσ.ne (by decide)) (hσ.ne (by decide))
    (hσ.ne (by decide)) (hσ.ne (by decide)) (hσ.ne (by decide))
  let a : Pair := (x,y)
  have hb := axes_cap q hp hr t ht a
  rw [axes_comp] at hb
  simp only [Slot.unordered,Prod.swap_prod_mk,Prod.mk.injEq] at h01 h23
  unfold angleAt at hb ⊢
  simp only [Function.comp_apply] at hb ⊢
  rcases h01 with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rcases h23 with ⟨h2,h3⟩|⟨h2,h3⟩ <;>
    rw [h0,h1,h2,h3]
  · exact hb
  · rw [X_eq p (t (axes id a 3)) (t (axes id a 2)),Gram.angle_swap_opp]
    exact hb
  · rw [X_eq p (t (axes id a 1)) (t (axes id a 0)),Gram.angle_swap_root]
    exact hb
  · rw [X_eq p (t (axes id a 3)) (t (axes id a 2)),
      X_eq p (t (axes id a 1)) (t (axes id a 0)),Gram.angle_swap_root,Gram.angle_swap_opp]
    exact hb

theorem capped_copy (order : StepTower.EvenOrder V) (hp : Capped D p) :
    Capped (order.copy D) p := by
  intro t ht σ hσ
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
  exact hp u hu (order.perm u ∘ σ) ((order.perm u).injective.comp hσ)

variable [Fintype T] {P : Realization.Pairing T} {Q : Flags.Pairing T}

theorem actual_capped (seven : Spec.Seven P) (rel : Relabel P (Glue.pairing Q))
    (n : ℕ) (b : T) : ∃ p : ((Actual.tower seven rel).w n b).l.Rep,
      Ball.Controlled ((Actual.tower seven rel).w n b).l.ball p.val ∧
      Capped ((Actual.tower seven rel).w n b).l.ball p.val := by
  let src := Actual.raw seven rel n b
  have hc := Actual.controlled src seven rel
  have hr : Capped src.ball (Actual.points src) :=
    capped_of_run src.ok hc (fun t ht a h => Actual.double_run src seven rel ⟨t,ht⟩ a h)
  have ho := (src.layout rel).controlled hc
  exact ⟨⟨Actual.points src,ho.1⟩,ho,capped_copy (src.layout rel) hr⟩

end CFMPA.Quant
