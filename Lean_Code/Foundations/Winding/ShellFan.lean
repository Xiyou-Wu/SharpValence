import Lean_Code.Foundations.Winding.ShellBoundary
import Lean_Code.Foundations.Winding.SurfaceLinks

/-! A forward-closed part of a finite link is also backward-closed.
This converts undirected connectivity into explicit oriented steps. -/
noncomputable section
namespace CFMP7.Winding.Radii
open Ball Finset Combinatorics Relative
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x y z a b : V}

private theorem reachable_iff (hq : Qualified D) (hr : RegularRim D)
    (h : Facet D x y z) : (∃ n, Steps D x a y n) ↔ (∃ n, Steps D x a z n) := by
  constructor
  · rintro ⟨n,k⟩
    exact ⟨n+1,k.next h⟩
  intro hz
  let R := {w : V // rim D x w ∧ ∃ n, Steps D x a w n}
  have next (w : R) : ∃ v : R, Facet D x w.val v.val := by
    obtain ⟨n,hs⟩ := w.property.2
    obtain ⟨v,hv⟩ := ((show Balanced D from Ball.balanced hq) _ _ w.property.1).1
    exact ⟨⟨v,hv.right,_,hs.next hv⟩,hv⟩
  choose f hf using next
  have inj : Function.Injective f := by
    intro w v hw
    have hh := hf w
    rw [hw] at hh
    exact Subtype.ext (hr _ _ _ _ hh.rotate.rotate (hf v).rotate.rotate)
  obtain ⟨w,hw⟩ := (Finite.surjective_of_injective inj) (⟨z,h.right,hz⟩ : R)
  have hh := hf w
  rw [hw] at hh
  exact hr _ _ _ _ hh.rotate.rotate h.rotate.rotate ▸ w.property.2

theorem fan_of_shell (hs : Shellable D) (hq : Qualified D) (hr : RegularRim D) :
    FanConnected D := by
  intro x a b ha hb
  let L := fun y => ∃ n, Steps D x a y n
  have hh (y z) (ho : outer D x y z) : L y ↔ L z := by
    obtain ⟨xy,xz,yz,t,ht,hc,hz⟩ := ho.1
    rcases face_order xy xz yz hc hz with u|u
    · exact reachable_iff hq hr ⟨ho,t,ht,u⟩
    have h' : outer D x z y := by
      unfold outer face contains at ho ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
      exact ho
    exact (reachable_iff hq hr ⟨h',t,ht,rotate u⟩).symm
  exact (LinkConstant.of_shell hs x L hh _ _ ha hb).mp ⟨0,.start⟩

end CFMP7.Winding.Radii

