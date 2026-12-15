import Lean_Code.Proofs.Cover.RadialLeg

/-! R2 §6. The endpoints and the two normalized subflows for each
active first detour, including one whose entire outgoing mass is colored. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


theorem unique_leg (s S) (c : a.flow.Mass) (h : a.flow.Good c 1)
    (e : ∀ z, c 1 z = seed s S z) : leg s S = c := by
  funext n
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact funext fun x => ((leg_good a s S).2.1 0 (by decide) x).trans (h.2.1 0 (by decide) x).symm
  induction n, hn using Nat.le_induction with
  | base => exact (funext e).symm
  | succ n hn ih =>
    funext x
    rw [(leg_good a s S).2.2 n hn,h.2.2 n hn,ih]

theorem route (s S) {x y : V} (hp : 0 < mass s S)
    (he : ∀ z ∈ S, a.flow.src 1 z = x ∧ a.flow.dst 1 z = y) :
    Route a s x y (density a s S) := by
  refine ⟨S,hp,he,fun c h e v => ?_⟩
  rw [density,unique_leg a s S c h e]

theorem start_end (s) {u j} (h : 0 < coeff u j) :
    a.flow.src 1 (ticket s false u j) = a.code 0 (w.start.ang.side s) ∧
    a.flow.dst 1 (ticket s false u j) = (loc a s u).val ∧
    a.flow.src 1 (ticket s true u j) = (loc a s u).val ∧
    a.flow.dst 1 (ticket s true u j) = a.code 0 (w.start.radial s j).d := by
  have hc (b) : a.code 1 (w.r 1 (ticket s b u j)).c =
      a.code 0 ((w.start.radial s j).endAt b) := by
    have H := a.c 0 (ticket s b u j)
    change _ = a.code 0 ((w.start.rays (ticket s b u j).parent).endAt (ticket s b u j).role) at H
    rw [parent,role] at H
    exact H
  have hd (b) : (p 1).dir (ticket s b u j) = b := by
    change (false ^^ (ticket s b u j).role) = b
    rw [role];simp
  change a.src _ _ = _ ∧ a.dst _ _ = _ ∧ a.src _ _ = _ ∧ a.dst _ _ = _
  unfold Tower.Address.src Tower.Address.dst
  rw [hd,hd]
  exact ⟨(hc false).trans (congrArg _ (w.start.center s j)),ticket_loc a s false h,
    ticket_loc a s true h,hc true⟩

theorem charged_live (i k) : 0 < coeff (apex i) (endpt i k) := by
  rw [positive]
  revert i k
  decide +kernel

theorem moves (s u j) (h : 0 < (F a).plain s u j ∨
    ∃ i k, (F a).apex s i = u ∧ (F a).endpt i k = j) :
    let v := ((F a).loc s u).val
    Route a s (a.code 0 (w.start.ang.side s)) v ((F a).incoming s u) ∧
    Route a s v (a.code 0 (w.start.radial s j).d) ((F a).outgoing s u j) := by
  have hp : 0 < coeff u j := by
    rcases h with h|⟨i,k,rfl,rfl⟩
    · change 0 < plain u j at h
      rw [coeff_eq]
      exact add_pos_of_pos_of_nonneg h (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
        split <;> norm_num)
    exact charged_live _ _
  refine ⟨route a s (inlet s u) (by rw [in_mass];exact coeff_live u) ?_,
    route a s (outlet s u j) (by rw [out_mass];exact hp) ?_⟩
  · intro x hx
    obtain ⟨k,he,rfl⟩ := mem_inlet.mp hx
    have e := start_end a s he
    exact ⟨e.1,e.2.1⟩
  intro x hx
  obtain ⟨_,rfl⟩ := mem_outlet.mp hx
  exact (start_end a s hp).2.2

end CFMPA.Radial
