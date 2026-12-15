import Lean_Code.Proofs.Cover.RadialFlow
import Lean_Code.Proofs.Volume.Grouping

/-! R2 §6. The first active region is exactly the first generation
inside the radial support. Distinct perturbation tips are distinct disks. -/
noncomputable section
namespace CFMPA.Radial
open CFMPA.Quant.Physical CFMPA.Cover Finset
open scoped Classical
variable {T V : Type} [Fintype T] {Q : CFMP7.Flags.Pairing T} {w : Tower Q} (a : w.Address V)


theorem first_iff (v : Support a) : v ∈ (F a).level ↔ v.val ∈ a.G 0 := by
  constructor
  · intro h
    obtain ⟨⟨s,u⟩,_,rfl⟩ := mem_image.mp h
    change (loc a s u).val ∈ a.G 0
    rw [← ticket_loc a s false (rep_live u)]
    exact a.leaf _ _
  intro hv
  obtain ⟨s,hs⟩ := v.property
  obtain ⟨n,hn,x,hx,he,_⟩ := a.served hs
  have en : n = 0 := by_contra (fun e => disjoint_left.mp (a.apart _ _ e) hn hv)
  subst n
  have hh : ∃ y : root.Ticket, y.role = false ∧ a.site 0 y = v.val ∧ side s 1 y ≠ 0 := by
    rw [a.flow.layer_eq _ hv,a.center] at hs
    obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero hs
    split at hy
    next h => exact ⟨y,h.1,h.2,hy⟩
    exact (hy rfl).elim
  obtain ⟨y,hy,he,hp⟩ := hh
  obtain ⟨j,_,hj,eq⟩ := recover s y hp
  rw [hy] at eq
  refine mem_image.mpr ⟨(s,tag j y.slot),mem_univ _,Subtype.ext ?_⟩
  exact (ticket_loc a s false hj).symm.trans ((congrArg (a.site 0) eq).trans he)

theorem enter_zero (s u v) (hv : v ∈ (F a).level) : (F a).incoming s u v = 0 :=
  a.old_zero (l := 1) _ (mem_sdiff.mp ((first_iff a v).mp hv)).1

theorem leave_zero (s u j v) (hv : v ∈ (F a).level) : (F a).outgoing s u j v = 0 :=
  a.old_zero (l := 1) _ (mem_sdiff.mp ((first_iff a v).mp hv)).1

def marked (s : Bool) (i : Fin 4) := ticket s false (apex i) (endpt i false)

theorem mark_slot (s i) : (marked s i).slot = 3 := by
  rw [marked,where_at s false (charged_live i false)]
  simp [slot,apex,endpt]

theorem tip_inj : Function.Injective (F a).tip := by
  rintro ⟨s,i⟩ ⟨t,j⟩ h
  have e : a.site 0 (marked s i) = a.site 0 (marked t j) :=
    (ticket_loc a s false (charged_live i false)).trans
      ((congrArg Subtype.val h).trans (ticket_loc a t false (charged_live j false)).symm)
  have he := (position_eq _ _ _).mp (a.same_site 0 _ _ (role ..) (role ..) e)
  change root.equivalent (marked s i) (marked t j) at he
  rcases he with ⟨he,_,_⟩|⟨_,_,u,v,hu,hv,hh⟩
  · change (marked s i).parent = (marked t j).parent at he
    simp [marked,parent] at he
    obtain ⟨rfl,ej⟩ := he
    have heq : i = j := by
      have H := congrArg Fin.val ej
      simp [endpt] at H
      exact Fin.ext H
    rw [heq]
  rw [mark_slot] at hu hv
  rw [hh.1] at hv
  cases u <;> simp [tip] at hu hv

end CFMPA.Radial
