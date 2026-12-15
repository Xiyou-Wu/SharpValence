import Lean_Code.Proofs.Cover.RadialLinear

/-! R2 §6. Marginal mass at the first generation, and disintegration of
later visits over the incoming and outgoing legs of that generation. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


theorem later (s) (v : Support a) :
    ∑ u, ∑ j, coeff u j * ((F a).incoming s u v + (F a).outgoing s u j v) =
      tail a v.val (side s 1) := by
  obtain ⟨c,hc,e⟩ := tail_apply a v.val (side s 1)
  have both (b : Bool) := routes_test s b c
  rw [e]
  calc
    _ = ∑ u, ∑ j, (coeff u j * c (ticket s false u j) + coeff u j * c (ticket s true u j)) := by
      refine sum_congr rfl fun u _ => ?_
      simp only [mul_add,sum_add_distrib,←sum_mul]
      congr 1
      · change _ * tail a _ (seed s (inlet s u)) = _
        rw [←in_mass s,tail_test a s _ _ c hc,inlet_test]
      refine sum_congr rfl fun j _ => ?_
      change _ * tail a _ (seed s (outlet s u j)) = _
      rw [←out_mass s,tail_test a s _ _ c hc,outlet_test,out_mass]
    _ = _ := by
      simp only [sum_add_distrib]
      rw [←both false,←both true,←sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      cases (show root.Ticket from x).role <;> simp

theorem initial_visit (s) (v : Support a) :
    ∑ u, ∑ j, coeff u j * (F a).indicator s u v = a.flow.atLayer (side s) 0 v.val := by
  let f (x : X 1) := if a.site 0 x = v.val then (1:ℝ) else 0
  calc
    _ = ∑ u, ∑ j, coeff u j * f (ticket s false u j) := by
      refine sum_congr rfl fun u _ => sum_congr rfl fun j _ => ?_
      rcases (coeff_nonneg u j).eq_or_lt with he|he
      · rw [←he,zero_mul,zero_mul]
      have h : (F a).indicator s u v = f (ticket s false u j) := by
        unfold Annulus.Flow.indicator f
        rw [ticket_loc a s false he]
        simp only [F,Subtype.val_inj];congr 1
      rw [h]
    _ = _ := by
      rw [←routes_test,side,a.center]
      exact sum_congr rfl fun x _ => by
        unfold f Tower.Address.site
        cases (show root.Ticket from x).role <;> simp

theorem after_side (s) (n) : side s (n+1) = afterOne (side s 1) (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    change (p (n+1)).Ticket at y
    rw [afterOne_step _ (Nat.succ_pos n) y]
    change side s (n+1) y.parent * share (n+1) y = _
    rw [ih]

theorem total_visit (s) (v : Support a) :
    a.flow.atLayer (side s) 0 v.val + tail a v.val (side s 1) = a.flow.b (side s) v.val := by
  have eq : a.flow.seen 1 = a.G 0 := by
    simp [Flow.seen,range_one]
    rfl
  unfold tail Flow.after
  rw [eq]
  split
  next h => rw [add_zero,a.flow.layer_eq _ h]
  next h =>
    have zero : a.flow.atLayer (side s) 0 v.val = 0 := by
      refine sum_eq_zero fun y hy => ?_
      split
      next he => exact (h (he ▸ a.flow.new _ y (mem_filter.mp hy).2)).elim
      rfl
    rw [zero,zero_add]
    unfold Flow.b
    split
    · unfold Flow.atLayer
      exact sum_congr rfl fun y _ => by rw [← after_side s]
    rfl

theorem split_visit (s) (v : Support a) :
    ∑ u, ∑ j, coeff u j * ((F a).enter s u v + (F a).leave s u j v) =
      a.flow.b (side s) v.val := by
  rw [← total_visit,←later,← initial_visit,←sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [←sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold Annulus.Flow.enter Annulus.Flow.leave;ring

theorem perturb (f : U → Fin 7 → ℝ) :
    ∑ u, ∑ j, coeff u j * f u j =
      (∑ u, ∑ j, plain u j * f u j) +
      ∑ i, ∑ k, (0.028:ℝ) * f (apex i) (endpt i k) := by
  simp only [coeff_eq,add_mul,sum_mul,sum_add_distrib]
  congr 1
  simp only [ite_mul,zero_mul]
  simp_rw [sum_comm (s := (univ : Finset (Fin 7))) (t := (univ : Finset (Fin 4))),
    sum_comm (s := (univ : Finset (Fin 7))) (t := (univ : Finset Bool))]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset U)) (t := (univ : Finset Bool))]
  simp [ite_and]

end CFMPA.Radial
