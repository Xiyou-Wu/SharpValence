import Lean_Code.Proofs.Cover.RadialFirst

/-! R2 ch:real. Propagated throughputs are linear functions of the
starting ticket masses, including the original eight colors. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


def tail (v : V) (f : X 1 → ℝ) := a.flow.after 1 (afterOne f) v

theorem tail_apply (v : V) (f : X 1 → ℝ) :
    ∃ c : X 1 → ℝ, (∀ g : X 1 → ℝ, tail a v g = ∑ x, g x * c x) ∧
      tail a v f = ∑ x, f x * c x := by
  have P (n : ℕ) (y : X (n+1)) :
      ∃ c : X 1 → ℝ, ∀ g, afterOne g (n+1) y = ∑ x, g x*c x := by
    induction n with
    | zero =>
      refine ⟨fun x => if x = y then 1 else 0,fun g => ?_⟩
      simp [mul_ite]
      rfl
    | succ n ih =>
      change (p (n+1)).Ticket at y
      obtain ⟨c,hc⟩ := ih y.parent
      exact ⟨fun x => c x * share (n+1) y,fun g => by
        rw [afterOne_step g (Nat.succ_pos n) y,hc,sum_mul]
        simp [mul_assoc]⟩
  suffices H : ∃ c : X 1 → ℝ, ∀ g : X 1 → ℝ, tail a v g = ∑ x, g x * c x by
    obtain ⟨c,hc⟩ := H;exact ⟨c,hc,hc f⟩
  unfold tail Flow.after Flow.b
  split
  · exact ⟨fun _ => 0,fun g => by simp⟩
  split
  next h =>
    let n := h.choose
    choose c hc using P n
    refine ⟨fun x => ∑ y ∈ a.flow.fronts n,
      if a.flow.dst (n+1) y = v then c y x else 0,fun g => ?_⟩
    simp only [Flow.atLayer,mul_sum]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun y _ => ?_
    dsimp only [n] at *
    by_cases e : a.flow.dst (h.choose+1) y = v
    · simpa only [e,if_true] using hc y g
    simp [e]
  exact ⟨fun _ => 0,fun g => by simp⟩

theorem tail_test (s) (S : Finset (X 1)) (v : V) (c : X 1 → ℝ)
    (hc : ∀ g : X 1 → ℝ, tail a v g = ∑ x, g x * c x) :
    mass s S * tail a v (seed s S) = ∑ x ∈ S, side s 1 x * c x := by
  rw [hc,mul_sum]
  have pos : 0 ≤ mass s S := sum_nonneg fun _ _ => weight_nonneg _ _ _
  conv_rhs => rw [←filter_mem_eq_inter (s := univ) (t := S) |>.trans (univ_inter S),sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold seed
  split
  next hx =>
    rcases pos.eq_or_lt with he|he
    · have h := single_le_sum (f := side s 1) (fun _ _ => weight_nonneg _ _ _) hx
      have hz := le_antisymm (h.trans he.ge) (weight_nonneg _ _ _)
      rw [hz];ring
    field_simp
  ring

theorem inlet_test (s u) (f : X 1 → ℝ) :
    ∑ x ∈ inlet s u, side s 1 x * f x =
      ∑ j, coeff u j * f (ticket s false u j) := by
  have inj : Function.Injective (fun j => (ticket s false u j : X 1)) := by
    intro i j h
    simpa [parent] using congrArg Program.Ticket.parent h
  let L := univ.filter (fun j => 0 < coeff u j)
  calc
    _ = ∑ j ∈ L, side s 1 (ticket s false u j) * f (ticket s false u j) :=
      sum_image (f := fun x => side s 1 x * f x) (s := L) inj.injOn
    _ = ∑ j ∈ L, coeff u j * f (ticket s false u j) := sum_congr rfl fun j hj => by
      rw [charge s false (mem_filter.mp hj).2]
    _ = _ := sum_subset (filter_subset _ _) fun j hj hn => by
      rw [le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hj,h⟩))
        (coeff_nonneg u j),zero_mul]

theorem outlet_test (s u j) (f : X 1 → ℝ) :
    ∑ x ∈ outlet s u j, side s 1 x * f x = coeff u j * f (ticket s true u j) := by
  unfold outlet
  split
  next h => rw [sum_singleton,charge s true h]
  next h => rw [sum_empty,le_antisymm (le_of_not_gt h) (coeff_nonneg _ _),zero_mul]

theorem routes_test (s b) (f : X 1 → ℝ) :
    (∑ x : X 1, if (show root.Ticket from x).role = b then side s 1 x * f x else 0) =
      ∑ u, ∑ j, coeff u j * f (ticket s b u j) := by
  have single (x : root.Ticket) :
      (if x.role = b then side s 1 x * f x else 0) =
      ∑ u, ∑ j, if ticket s b u j = x then coeff u j * f x else 0 := by
    by_cases hz : side s 1 x = 0
    · rw [hz,zero_mul,ite_self]
      symm
      refine sum_eq_zero fun u _ => sum_eq_zero fun j _ => ?_
      split
      next he =>
        rw [← he] at hz
        rcases (coeff_nonneg u j).eq_or_lt with h|h
        · rw [←h,zero_mul]
        exact (h.ne' ((charge s b h).symm.trans hz)).elim
      rfl
    obtain ⟨j,hj,hc,he⟩ := recover s x hz
    by_cases hb : x.role = b
    · rw [hb] at he
      rw [if_pos hb,sum_eq_single (tag j x.slot),sum_eq_single j,if_pos he,← charge s b hc,he]
      · intro l _ hl
        split
        next e =>
          rcases (coeff_nonneg (tag j x.slot) l).eq_or_lt with h|h
          · rw [←h,zero_mul]
          exact (hl (id_u h hc (e.trans he.symm)).2).elim
        rfl
      · simp
      · intro u _ hu
        refine sum_eq_zero fun l _ => ?_
        split
        next e =>
          rcases (coeff_nonneg u l).eq_or_lt with h|h
          · rw [←h,zero_mul]
          exact (hu (id_u h hc (e.trans he.symm)).1).elim
        rfl
      simp
    rw [if_neg hb]
    exact (sum_eq_zero fun u _ => sum_eq_zero fun l _ =>
      if_neg (fun (e : ticket s b u l = x) => hb ((congrArg Program.Ticket.role e).symm.trans (role ..)))).symm
  simp_rw [single]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by
    change (∑ x : X 1, if (ticket s b u j : X 1) = x then coeff u j * f x else 0) = _
    simp

end CFMPA.Radial
