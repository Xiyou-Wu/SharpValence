import Lean_Code.Proofs.Global.Angle

/-! R2, proposition 2.1. Reindexing always uses occurrences. The pairings
need not be orientable and none of the six readings is required to be distinct. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Spec CFMP7.Realization
open scoped Classical

variable {T : Type} (P : Pairing T)

def pull (L : Edge P → ℝ) (t : T) (i : Fin 6) := L (read P (t, i))

theorem local_angle (L : Edge P → ℝ) (t : T) (i : Fin 6) :
    angle (pull P L t) i = dihedral P (Real.cosh ∘ L) (t,i) := rfl

variable [Fintype T]

/-- Pullback and summing over the fibres are adjoint. -/
theorem sum_slots [Fintype (Edge P)] (L : Edge P → ℝ) (w : SlotAt T → ℝ) :
    (∑ t, ∑ i, pull P L t i * w (t, i)) =
    ∑ e, L e * ∑ s ∈ slots P e, w s := by
  let f := fun s : SlotAt T => L (read P s) * w s
  change (∑ t, ∑ i, f (t, i)) = _
  rw [← Fintype.sum_prod_type f]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := read P) (by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have h : read P s = e := (Finset.mem_filter.mp hs).2
  simp only [f,h]

theorem cancellation (L K : Edge P → ℝ)
    (heq : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) =
      ∑ s ∈ slots P e, dihedral P (Real.cosh ∘ K) s) :
    (∑ t, ∑ i, (pull P L t i - pull P K t i) *
      (angle (pull P L t) i - angle (pull P K t) i)) = 0 := by
  letI : Fintype (Edge P) := Fintype.ofSurjective _ (onto P)
  let w := fun s => dihedral P (Real.cosh ∘ L) s - dihedral P (Real.cosh ∘ K) s
  change (∑ t, ∑ i, pull P (L - K) t i * w (t,i)) = 0
  rw [sum_slots P (L - K) w]
  exact Finset.sum_eq_zero fun e _ => by
    simp only [w,Finset.sum_sub_distrib,heq e,sub_self,mul_zero]

theorem unique_of_strict (hs : LocalStrict) {L K : Edge P → ℝ}
    (hL : ∀ i, 0 < L i) (hK : ∀ i, 0 < K i)
    (ha : ∀ s, dihedral P (Real.cosh ∘ L) s ∈ Set.Ioo 0 Real.pi)
    (heq : ∀ e, (∑ s ∈ slots P e, dihedral P (Real.cosh ∘ L) s) =
      ∑ s ∈ slots P e, dihedral P (Real.cosh ∘ K) s) :
    L = K := by
  let gap (t : T) := ∑ i, (pull P L t i - pull P K t i) *
    (angle (pull P L t) i - angle (pull P K t) i)
  have pos (t : T) (ht : pull P L t ≠ pull P K t) : 0 < gap t :=
    hs _ _ (fun i => hL _) (fun i => hK _) (fun i => ha (t,i)) ht
  have nn (t : T) : 0 ≤ gap t := by
    by_cases h : pull P L t = pull P K t
    · simp [gap, h]
    exact (pos t h).le
  funext e
  obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
  suffices hh : pull P L t = pull P K t from congrFun hh i
  by_contra ht
  have hp := (pos t ht).trans_le
    (Finset.single_le_sum (f := gap) (fun u _ => nn u) (Finset.mem_univ t))
  exact hp.ne (cancellation P L K heq).symm

end CFMPA.Global
