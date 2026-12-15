import Lean_Code.Interfaces.Transit
import Lean_Code.Proofs.Global.Minimal

/-! R2 vol:min. Pull any competing finite ideal triangulation back to the
orientation double cover. The transported pairing need not be the canonical
orientation pairing of the competitor. No degree or orientability hypothesis
on this competitor is used. -/
noncomputable section
namespace CFMPA.Review
open CFMP7 CFMP7.Realization CFMP7.Kernel Topology Equiv Set
open CFMPA.Cover CFMPA.Review.Branch
open scoped Classical
variable {U T : Type} {R : Pairing U} {Y : Type} [TopologicalSpace Y] {p : Y → FixedCore R}

namespace Sheets
variable (S : Sheets R p)

theorem project_surj : Function.Surjective S.project := by
  intro y
  obtain ⟨⟨t,x⟩,eq⟩ := Quot.exists_rep (p y)
  obtain ⟨b,hb⟩ := S.all t x y eq.symm
  exact ⟨pt S.pairing (t,b) x,hb⟩

theorem project_inj : Function.Injective S.project := by
  intro z w he
  obtain ⟨⟨⟨s,a⟩,x⟩,rfl⟩ := Quot.exists_rep z
  obtain ⟨⟨⟨t,b⟩,y⟩,rfl⟩ := Quot.exists_rep w
  have ep : pt R s x = pt R t y :=
    (S.proj s a x).symm.trans ((congrArg p he).trans (S.proj t b y))
  have H : ∃ k, pt S.pairing (s,a) x = pt S.pairing (t,k) y := by
    refine seam_property (standard_compatible R)
      (fun r => ∃ k, pt S.pairing (s,a) x = pt S.pairing (r.1,k) r.2)
      ?_ ep ⟨a,rfl⟩
    rintro _ _ ⟨u,i,v⟩ ⟨k,hk⟩
    exact ⟨S.transit u k i,hk.trans (glued_pair (standard_compatible S.pairing) (u,k) i v)⟩
  obtain ⟨k,hk⟩ := H
  have eq : k = b := S.inj t y ((congrArg S.project hk.symm).trans he)
  subst k
  exact hk

def homeo [Fintype U] [T2Space Y] : FixedCore S.pairing ≃ₜ Y := by
  letI : CompactSpace (FixedCore S.pairing) := glued_compact _
  let f := Equiv.ofBijective S.project ⟨S.project_inj,S.project_surj⟩
  exact (show Continuous f from S.project_cont).homeoOfEquivCompactToT2

end Sheets

variable (P : Pairing T) (R : Pairing U) [Fintype T] [Fintype U]

theorem pullback (hr : NoReturn P) (h : FixedCore P ≃ₜ FixedCore R)
    (bd : ∀ x, h x ∈ Spec.boundary (standard_compatible R) ↔
      x ∈ Spec.boundary (standard_compatible P)) :
    ∃ (R' : Pairing (U × Bool)) (g : FixedCore R' ≃ₜ FixedCore (Q P)),
      ∀ z, g z ∈ Spec.boundary (standard_compatible (Q P)) ↔
        z ∈ Spec.boundary (standard_compatible R') := by
  letI : T2Space (FixedCore (Q P)) := glued_t2 _
  obtain ⟨S⟩ := hasSheets R P hr h
  refine ⟨S.pairing,S.homeo,fun z => ?_⟩
  exact (erase_boundary P (S.project z)).symm.trans
    ((bd (erase P (S.project z))).symm.trans (S.project_cover z))

theorem pullback_same (hr : NoReturn P) (s : Complexity.Same P R) :
    ∃ R' : Pairing (U × Bool), Complexity.Same (Q P) R' := by
  obtain ⟨h,bd⟩ := s
  exact pullback P R hr h.symm (fun x => by simpa using (bd (h.symm x)).symm)

theorem complexity_lift (hr : NoReturn P) :
    Complexity.complexity (Q P) ≤ 2 * Complexity.complexity P := by
  obtain ⟨V,inst,A,s,h⟩ := Complexity.attained P
  obtain ⟨A',hs⟩ := pullback_same P A hr s
  apply Nat.sInf_le
  exact ⟨V × Bool,inferInstance,A',hs,by simp [Fintype.card_prod,h,mul_comm]⟩

end CFMPA.Review
#print axioms CFMPA.Review.pullback
#print axioms CFMPA.Review.pullback_same
#print axioms CFMPA.Review.complexity_lift
