import Lean_Code.Proofs.Family.Homeo
import Lean_Code.Proofs.Descent.Euler

/-! R2 §11. The actual compact connected boundary, together with the
Euler count on its triangles and the binary cohomology size of the
boundary itself. For a closed orientable connected surface we use the
cohomological definition of genus, half the binary first Betti number. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Kernel
open CFMPA.Descent CFMPA.Kojima

def genus (X : Type) [TopologicalSpace X] := Nat.log 2 (Nat.card (Germ.Class X)) / 2

variable {n : ℕ} [NeZero n] {w : Word n} (M : WordSpace w)

def boundaryEquiv : ↥M.bd ≃ₜ Link.Rim (pairing w) :=
  (M.identify.trans (fixedCoreHomeomorph M.c)).subtype
    (fun z => (Marking.boundary_iff M.c (standard_compatible (pairing w)) (M.identify z)).symm)

theorem boundary_connected : ConnectedSpace ↥M.bd := by
  let E := (boundaryEquiv M).symm
  haveI := Link.conn_to_rim (pairing w) (Link.family_conn w)
  haveI : Nonempty (Link.Rim (pairing w)) :=
    ⟨Link.q (pairing w) ((0,0),0) (Link.polePoint (by decide : (1:Idx) ≠ 0))⟩
  haveI := E.surjective.denseRange.preconnectedSpace E.continuous
  exact ⟨Nonempty.map E inferInstance⟩

theorem boundary_compact : CompactSpace ↥M.bd := by
  haveI := Link.compact_rim (pairing w)
  exact (boundaryEquiv M).symm.compactSpace

theorem boundary_count : Nat.card (Germ.Class ↥M.bd) = 2^(2*(3*n-1)) := by
  rw [Nat.card_congr (Germ.invariant (boundaryEquiv M))]
  have e := Link.rim_count (pairing w) (noReturn w) (Link.family_conn w)
  rw [tet_card,Nat.card_congr (twoEdges w),Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (4 * (3*n)+2*2) by positivity)
  rw [← e,← pow_add]
  have h := NeZero.pos n
  congr 1
  omega

theorem boundary_genus : genus ↥M.bd = 3*n-1 := by
  rw [genus,boundary_count,Nat.log_pow (by decide : 1 < 2)]
  omega

theorem space_connected : ConnectedSpace M.Space := by
  haveI := PathMetric.preconnected_of_face M.c (face_connected w)
  haveI : Nonempty (Glued M.c) := ⟨point M.c (0,0) (PathMetric.sample _)⟩
  haveI := M.identify.symm.surjective.denseRange.preconnectedSpace M.identify.symm.continuous
  exact ⟨Nonempty.map M.identify.symm inferInstance⟩

theorem space_compact : CompactSpace M.Space := by
  haveI := glued_compact M.c
  exact M.identify.symm.compactSpace

theorem geometric_word (w : Word n) (hn : 2 ≤ n) :
    ∃ M : WordSpace w, CompleteSpace M.Space ∧ FiniteVolume M.Space ∧
      ∀ x : M.Space, LocalChart M.bd x := by
  obtain ⟨L,geo⟩ := realization w hn
  obtain ⟨s,_,atlas⟩ := geo.2
  let c := gramOf_compatible (edgeMap (pairing w)) (Real.cosh ∘ L) s.pos
  haveI := PathMetric.preconnected_of_face c (face_connected w)
  obtain ⟨d,ht,hd,hc,hv,hk,hi⟩ := PathMetric.upgrade c atlas
  exact ⟨⟨L,geo,s.pos,d,ht,hd,hi⟩,hc,hv,hk⟩

end CFMPA.Family
