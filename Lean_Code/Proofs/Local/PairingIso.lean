import Lean_Code.Proofs.Local.General
import Lean_Code.Proofs.Cover.Near

/-! R2 §12 after cor:canonical. The full pairing isomorphism
includes a separate permutation of vertices for each tetrahedron.
No orientability or degree bound is needed for the forward map. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel
open CFMPA.Cover.Charts (base base_move moved)
variable {T U : Type} {P : Pairing T} {Q : Pairing U}

structure PairingIso (P : Pairing T) (Q : Pairing U) where
  a : T ≃ U
  σ : T → Equiv.Perm Idx
  mate : ∀ t i, a (P.mate t i) = Q.mate (a t) (σ t i)
  label : ∀ t i j, σ (P.mate t i) (P.label t i j) = Q.label (a t) (σ t i) (σ t j)

namespace PairingIso
variable (F : PairingIso P Q)

def symm : PairingIso Q P where
  a := F.a.symm
  σ t := (F.σ (F.a.symm t)).symm
  mate u i := by
    obtain ⟨t,rfl⟩ := F.a.surjective u
    obtain ⟨j,rfl⟩ := (F.σ t).surjective i
    rw [← F.mate,F.a.symm_apply_apply,F.a.symm_apply_apply,Equiv.symm_apply_apply]
  label u i j := by
    obtain ⟨t,rfl⟩ := F.a.surjective u
    obtain ⟨k,rfl⟩ := (F.σ t).surjective i
    obtain ⟨l,rfl⟩ := (F.σ t).surjective j
    rw [← F.label,← F.mate,F.a.symm_apply_apply,F.a.symm_apply_apply,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]

def raw (x : Pieces (fun _ : T => standard)) :=
  base Q (F.a x.1) (moved (F.σ x.1) x.2)

theorem respects : ∀ a b, Seam (standard_compatible P) a b → F.raw a = F.raw b := by
  intro a b h
  cases h with
  | face t i x =>
    let u : Piece standard := ⟨x.val,x.property.1⟩
    change base Q (F.a t) (moved (F.σ t) u) = base Q (F.a (P.mate t i))
      (moved (F.σ (P.mate t i)) (moved (P.label t i) u))
    have hz : (moved (F.σ t) u).val (F.σ t i) = 0 := (move_at _ _ _).trans x.property.2
    rw [base_move _ _ _ _ hz,F.mate]
    apply congrArg (base Q _)
    apply Subtype.ext
    funext j
    obtain ⟨l,rfl⟩ := (F.σ (P.mate t i)).surjective j
    obtain ⟨k,rfl⟩ := (P.label t i).surjective l
    change move _ (move _ _) _ = move _ (move _ _) _
    rw [move_at (F.σ (P.mate t i)),move_at (P.label t i),F.label,move_at,move_at]

def map : FixedCore P → FixedCore Q := Quot.lift F.raw F.respects

theorem continuous_map : Continuous F.map := by
  apply continuous_quot_lift
  apply continuous_sigma_iff.mpr
  intro t
  have hc : Continuous (fun x : Piece standard => move (F.σ t) x.val) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  have hm : Continuous (moved (F.σ t)) := hc.subtype_mk _
  exact (show Continuous (base Q (F.a t)) from continuous_quot_mk.comp continuous_sigmaMk).comp hm

theorem map_left (x : FixedCore P) : F.symm.map (F.map x) = x := by
  obtain ⟨⟨t,u⟩,rfl⟩ := Quot.exists_rep x
  change base P (F.a.symm (F.a t))
    (moved (F.σ (F.a.symm (F.a t))).symm (moved (F.σ t) u)) = base P t u
  rw [F.a.symm_apply_apply]
  exact congrArg (base P t) (Subtype.ext (by ext i; simp [moved,move]))

theorem map_right (x : FixedCore Q) : F.map (F.symm.map x) = x := by
  obtain ⟨⟨u,v⟩,rfl⟩ := Quot.exists_rep x
  change base Q (F.a (F.a.symm u))
    (moved (F.σ (F.a.symm u)) (moved (F.σ (F.a.symm u)).symm v)) = base Q u v
  rw [F.a.apply_symm_apply]
  exact congrArg (base Q u) (Subtype.ext (by ext i; simp [moved,move]))

def homeo : FixedCore P ≃ₜ FixedCore Q :=
  ⟨⟨F.map,F.symm.map,F.map_left,F.map_right⟩,F.continuous_map,F.symm.continuous_map⟩

end PairingIso

theorem models_iff [Fintype T] [Nonempty T] [Fintype U] [Nonempty U]
    {A : T → Realization.Gram} {B : U → Realization.Gram}
    {c : Compatible P A} {e : Compatible Q B}
    {d : MetricSpace (Glued c)} {d' : MetricSpace (Glued e)}
    (M : Model c d) (N : Model e d') :
    Nonempty (FixedCore P ≃ₜ FixedCore Q) ↔ Nonempty (PairingIso P Q) := by
  refine ⟨?_,fun ⟨F⟩ => ⟨F.homeo⟩⟩
  rintro ⟨u⟩
  let v := ((fixedCoreHomeomorph c).trans u).trans (fixedCoreHomeomorph e).symm
  obtain ⟨f,a,σ,h,_⟩ := homeo_cellular M N v
  have hh := h.inj f.injective
  let b := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr
    ⟨hh,card_eq M N v⟩)
  exact ⟨b,σ,fun t i => (h.pair f.injective t i).1,fun t i => (h.pair f.injective t i).2⟩

end CFMPA.Kojima
