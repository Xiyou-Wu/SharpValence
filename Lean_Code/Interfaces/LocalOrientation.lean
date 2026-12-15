import Lean_Code.Interfaces.SeamSign
import Lean_Code.Interfaces.Ends
import Lean_Code.Proofs.Cover.Converse

/-! R2 lines 212 and 303, via local topological orientations. We need an
oriented open neighbourhood only at each edge midpoint. It may be arbitrarily
small, and distinct neighbourhoods need not agree. -/
noncomputable section
namespace CFMPA.Review.Germs
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Set Topology Equiv
open scoped Classical
variable {T : Type} (P : Pairing T)

def midVec (j k : Idx) : Vec :=
  fun l => (if l = j then 1/2 else 0) + (if l = k then 1/2 else 0)

def mid (j k : Idx) : Model :=
  ⟨midVec j k,by simp [mass,midVec,Finset.sum_add_distrib]; norm_num⟩

theorem mid_symm (j k : Idx) : mid j k = mid k j := by
  apply Subtype.ext
  funext l
  exact add_comm _ _

theorem mid_bounds {j k : Idx} (jk : j ≠ k) (l : Idx) :
    0 ≤ (mid j k).val l ∧ (mid j k).val l < 2/3 := by
  simp only [mid,midVec]
  split_ifs <;> first | norm_num; done | grind

theorem mid_block {j k : Idx} (jk : j ≠ k) : Block standard (mid j k).val :=
  (standard_block _).mpr ⟨fun i => (mid_bounds jk i).1, (mid j k).property,
    fun i => (mid_bounds jk i).2.le⟩

theorem mid_zero {i j k : Idx} (ji : j ≠ i) (ki : k ≠ i) : (mid j k).val i = 0 := by
  simp [mid,midVec,ji.symm,ki.symm]

theorem mid_move (g : Perm Idx) (j k : Idx) :
    move g (mid j k).val = (mid (g j) (g k)).val := by
  funext l
  simp [mid,midVec,move,Equiv.symm_apply_eq]

theorem mid_across {i j k : Idx} (g : Perm Idx) (ji : j ≠ i) (ki : k ≠ i) :
    across i g (mid j k) = mid (g j) (g k) := by
  apply Subtype.ext
  rw [across_val,Spec.Orientation.transition_face _ _ (mid_zero ji ki),mid_move]

def middle (s : Fin 6) : Model := mid (Slot.endpoints s).1 (Slot.endpoints s).2

theorem middle_index {j k : Idx} (jk : j ≠ k) : middle (Glue.index j k) = mid j k := by
  have H : ∀ a b : Idx, a ≠ b →
      Slot.endpoints (Glue.index a b) = (a,b) ∨
      Slot.endpoints (Glue.index a b) = (b,a) := by decide
  unfold middle
  rcases H j k jk with e | e
  · rw [e]
  · rw [e]
    exact mid_symm _ _

theorem mid_seam (t : T) (i j k : Idx) (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k) :
    proj P t (mid j k) = proj P (P.mate t i) (mid (P.label t i j) (P.label t i k)) := by
  let x : Face standard i := ⟨(mid j k).val, mid_block jk,mid_zero ji ki⟩
  let y := (standard_compatible P t i).faceEquiv x
  have H : asPiece (mid j k) = ⟨x.val,x.property.1⟩ := Subtype.ext (asPiece_val (mid_block jk))
  have J : asPiece (mid (P.label t i j) (P.label t i k)) = ⟨y.val,y.property.1⟩ :=
    Subtype.ext ((asPiece_val (mid_block ((P.label t i).injective.ne jk))).trans
      (mid_move (P.label t i) j k).symm)
  unfold proj
  rw [H,J]
  exact glued_pair (standard_compatible P) t i x

def centerOf : Spec.Edge P → FixedCore P :=
  Quot.lift (fun s => proj P s.1 (middle s.2)) (by
    rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
    dsimp only
    rw [middle_index jk,middle_index ((P.label t i).injective.ne jk)]
    exact mid_seam P t i j k ji ki jk)

def LocalOrientability : Prop :=
  ∀ e : Spec.Edge P, ∃ U : Set (FixedCore P), IsOpen U ∧ centerOf P e ∈ U ∧
    Nonempty (Orientation U)

theorem slot_signs (h : LocalOrientability P) :
    ∃ ε : Spec.SlotAt T → ℤˣ, ∀ t i j k, j ≠ i → k ≠ i → j ≠ k →
      ε (P.mate t i, Glue.index (P.label t i j) (P.label t i k)) * Perm.sign (P.label t i) =
        -ε (t,Glue.index j k) := by
  choose U op mem inst using h
  let O (e : Spec.Edge P) := Classical.choice (inst e)
  let z (e : Spec.Edge P) : U e := ⟨centerOf P e,mem e⟩
  have H (s : Spec.SlotAt T) : ∃ u,
      LocalSign P (z (Spec.read P s)) (O (Spec.read P s)) s.1 (middle s.2) u :=
    pick_sign P _ _ (op _) _ _ (mid_block
      ((by decide : ∀ q : Fin 6, (Slot.endpoints q).1 ≠ (Slot.endpoints q).2) s.2)) (mem _)
  choose ε signs using H
  refine ⟨ε,fun t i j k ji ki jk => ?_⟩
  have edgeEq : Spec.read P (P.mate t i, Glue.index (P.label t i j) (P.label t i k)) =
      Spec.read P (t,Glue.index j k) :=
    (Quot.sound (Spec.Across.face (P := P) t i j k ji ki jk)).symm
  have h₁ := signs (t,Glue.index j k)
  have h₂ := signs (P.mate t i, Glue.index (P.label t i j) (P.label t i k))
  dsimp only at h₁ h₂
  rw [middle_index jk] at h₁
  rw [edgeEq,middle_index ((P.label t i).injective.ne jk),← mid_across (P.label t i) ji ki] at h₂
  exact seam_sign P _ _ t i (mid_block jk) (fun l => (mid_bounds jk l).2) (mid_zero ji ki) h₁ h₂

theorem noFlip (h : LocalOrientability P) : Cover.NoFlip P := by
  obtain ⟨ε,sign⟩ := slot_signs P h
  let c : Spec.Edge (Cover.Q P) → ℤˣ :=
    Quot.lift (fun u => u.1.2 * (ε (Cover.down u))⁻¹) (by
      rintro _ _ ⟨⟨t,z⟩,i,j,k,ji,ki,jk⟩
      change z * (ε (t,Glue.index j k))⁻¹ = -z * (Perm.sign (P.label t i))⁻¹ *
        (ε (P.mate t i, Glue.index (P.label t i j) (P.label t i k)))⁻¹
      rw [mul_assoc, ← mul_inv_rev, sign t i j k ji ki jk]
      simp)
  intro u hu
  have H : u.1.2 * (ε (Cover.down u))⁻¹ = -u.1.2 * (ε (Cover.down u))⁻¹ := congrArg c hu
  exact Int.units_ne_iff_eq_neg.mpr (mul_right_cancel H) rfl

theorem noReturn [Fintype T] (h : LocalOrientability P) : NoReturn P :=
  (noReturn_iff_coherent P).mpr ((Cover.noFlip_iff_coherent P).mp (noFlip P h))

end CFMPA.Review.Germs
#print axioms CFMPA.Review.Germs.mid_seam
#print axioms CFMPA.Review.Germs.slot_signs
#print axioms CFMPA.Review.Germs.noReturn
