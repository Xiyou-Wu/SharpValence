import Lean_Code.Proofs.Cover.RadialSupport

/-! R2 ch:first. Agreement of the two tickets at a used tip is a
geometric consequence of the collar, even when some other tips have
no matching neighbor. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


def point (s : Bool) (u : U) (j : Fin 7) :=
  a.code 1 ((w.track 0).pt (w.start.radial s j) (slot u j))

theorem site_ticket (s b) {u j} (h : 0 < coeff u j) :
    a.site 0 (ticket s b u j) = point a s u j := by
  let x := ticket s b u j
  have he : x.parent = some (s,j) := parent ..
  have hs : x.slot = slot u j := where_at s b h
  change a.code 1 (w.r 1 x).d = _
  rw [Tower.Address.d 0 x]
  change a.code 1 ((w.track 0).pt (w.start.rays x.parent) x.slot) = _
  rw [he,hs]
  rfl

theorem point_eq (s) (i : Fin 4) :
    point a s (apex i) (endpt i false) = point a s (apex i) (endpt i true) := by
  let j := endpt i false
  let k := endpt i true
  let r := w.start.radial s j
  let t := w.start.radial s k
  have he : r.tri true = t.tri false := w.start.colored s i
  have left : slot (apex i) j = r.apex true := by
    simp [slot,apex,j,endpt,r,Ray.apex,Ray.last,w.start.rad_price]
  have right : slot (apex i) k = t.apex false := by
    simp [slot,apex,k,endpt,Ray.apex]
  change a.code 1 ((w.track 0).pt r (slot (apex i) j)) =
    a.code 1 ((w.track 0).pt t (slot (apex i) k))
  rw [left,right]
  apply congrArg
  change Lane.pt (w.step 0) r (Lane.pick (w.step 0) r (r.apex true)) =
    Lane.pt (w.step 0) t (Lane.pick (w.step 0) t (t.apex false))
  rw [Lane.pick_end,Lane.pick_end,Lane.end_pt,Lane.end_pt,(Lane.tri_eq _).mp he]

def rep : U → Fin 7
  | .inl (j,_) => j
  | .inr i => ⟨max 1 i.val,by omega⟩

theorem rep_live (u : U) : 0 < coeff u (rep u) := by
  rw [positive]
  revert u
  decide +kernel

theorem possible : ∀ u j, 0 < units u j → j = rep u ∨
    ∃ i, u = apex i ∧ j = endpt i true ∧ rep u = endpt i false := by
  decide +kernel

theorem point_rep (s) {u j} (h : 0 < coeff u j) :
    point a s u j = point a s u (rep u) := by
  rcases possible _ _ ((positive _ _).mp h) with rfl|⟨i,rfl,rfl,he⟩
  · rfl
  rw [he,point_eq]

theorem point_positive (s) (u) : 0 < a.flow.b (side s) (point a s u (rep u)) := by
  let x := ticket s false u (rep u)
  have he : a.site 0 x = point a s u (rep u) := site_ticket a s false (rep_live u)
  have hx : a.site 0 x ∈ a.flow.G 0 := a.leaf 0 x
  rw [←he,a.flow.layer_eq _ hx,side,a.center]
  letI : Fintype (p 0).Ticket := finiteX 1
  let f (z : (p 0).Ticket) := if z.role = false ∧ a.site 0 z = a.site 0 x
    then side s 1 z else 0
  have hp : f x = coeff u (rep u) := by
    rw [show f x = side s 1 x from if_pos ⟨role ..,rfl⟩]
    exact charge s false (rep_live u)
  exact lt_of_lt_of_le ((rep_live u).trans_eq hp.symm) (single_le_sum (f := f)
    (fun z _ => by unfold f;split;exact weight_nonneg _ _ _;exact le_rfl) (mem_univ (α := (p 0).Ticket) x))

def loc (s : Bool) (u : U) : Support a := ⟨point a s u (rep u),s,(point_positive a s u).ne'⟩

theorem ticket_loc (s b) {u j} (h : 0 < coeff u j) :
    a.site 0 (ticket s b u j) = (loc a s u).val :=
  (site_ticket a s b h).trans (point_rep a s h)

end CFMPA.Radial
