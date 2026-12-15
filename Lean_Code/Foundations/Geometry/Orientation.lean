import Lean_Code.Foundations.Shared.Edges

/-! Face orientation in the original numbering. An odd transported
four-label permutation reverses the induced circular orders, even for
two faces of the same block. -/
noncomputable section
namespace CFMP7.Spec
open Flags Equiv
open Realization (Idx)

variable {T : Type}

def FaceSigns (P : Realization.Pairing T) : Prop :=
  ∃ ε : T → ℤˣ, ∀ t i, ε (P.mate t i) * Perm.sign (P.label t i) = -ε t

namespace Orientation

private def frame (q : Local) : Perm Idx := Equiv.ofBijective _ (Slot.order_bijective q)

set_option maxHeartbeats 1500000 in
private theorem even_frame (q : Local) : Perm.sign (frame q) = 1 := by
  have two : ∀ q : Local, ∃ a b c d : Idx, a ≠ b ∧ c ≠ d ∧
      ∀ i, Slot.order q i = swap a b (swap c d i) := by decide
  obtain ⟨a,b,c,d,hab,hcd,h⟩ := two q
  rw [show frame q = swap a b * swap c d from Equiv.ext h, map_mul, Perm.sign_swap hab,
    Perm.sign_swap hcd, neg_mul_neg, one_mul]

private theorem vertex_inj (i : Idx) : Function.Injective fun k => vertex (i,k) := by
  have h : ∀ i k l, vertex (i,k) = vertex (i,l) → k = l := by decide
  exact fun _ _ => h i _ _

private theorem fixed03 (g : Perm Idx) (h0 : g 0 = 0) (h3 : g 3 = 3) :
    g = 1 ∨ g = swap 1 2 := by
  have h12 := g.injective.ne (by decide : (1:Idx) ≠ 2)
  have h (x : Idx) (h0' : x ≠ 0) (h3' : x ≠ 3) : g x = 1 ∨ g x = 2 := by
    have a := g.injective.ne h0'
    have b := g.injective.ne h3'
    rw [h0] at a
    rw [h3] at b
    exact (by decide : ∀ i : Idx, i ≠ 0 → i ≠ 3 → i = 1 ∨ i = 2) (g x) a b
  have a := h 1 (by decide) (by decide)
  have b := h 2 (by decide) (by decide)
  rcases a with a | a
  · have c : g 2 = 2 := b.resolve_left (fun e => h12 (a.trans e.symm))
    left
    apply Equiv.ext
    intro x
    fin_cases x <;> first | exact h0 | exact h3 | exact a | exact c
  · have c : g 2 = 1 := b.resolve_right (fun e => h12 (a.trans e.symm))
    right
    apply Equiv.ext
    intro x
    fin_cases x <;> first | exact h0 | exact h3 | exact a | exact c

private theorem reverse_iff (g : Perm Idx) (i : Idx) (k l : Fin 3)
    (h : g (vertex (i,k)) = vertex (g i,l)) :
    Perm.sign g = -1 ↔ g (vertex (i,next k)) = vertex (g i,prev l) := by
  let a := frame (i,k)
  let b := frame (g i,l)
  have ea : Perm.sign a = 1 := even_frame _
  have eb : Perm.sign b = 1 := even_frame _
  have h0 : (b⁻¹ * (g * a)) 0 = 0 :=
    (b.symm_apply_eq).mpr h
  have h3 : (b⁻¹ * (g * a)) 3 = 3 :=
    (b.symm_apply_eq).mpr rfl
  change _ ↔ g (a 1) = b 2
  rw [← b.symm_apply_eq]
  change _ ↔ (b⁻¹ * (g * a)) 1 = 2
  have hs : Perm.sign (b⁻¹ * (g * a)) = Perm.sign g := by
    rw [map_mul,map_inv,map_mul,ea,eb,inv_one,one_mul,mul_one]
  rw [← hs]
  rcases fixed03 _ h0 h3 with e | e
  · rw [e,map_one]
    decide
  · rw [e, Perm.sign_swap (by decide)]
    exact iff_of_true rfl (swap_apply_left _ _)

private theorem face_perm (g : Perm Idx) (i : Idx) :
    ∃ π : Perm (Fin 3), ∀ k, g (vertex (i,k)) = vertex (g i,π k) := by
  have miss : ∀ j k, vertex (j,k) ≠ j := by decide
  have cover : ∀ i j : Idx, j ≠ i → ∃ k, j = vertex (i,k) := by decide
  choose p hp using fun k => cover (g i) _ (g.injective.ne (miss i k))
  have hi : Function.Injective p := fun k l he =>
    vertex_inj i (g.injective ((hp k).trans (by rw [he, ← hp l])))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi),hp⟩

private theorem oriented_of_odd (P : Realization.Pairing T)
    (h : ∀ t i, Perm.sign (P.label t i) = -1) :
    ∃ Q : Flags.Pairing T, ∀ t i,
      (Glue.pairing Q).mate t i = P.mate t i ∧ (Glue.pairing Q).label t i = P.label t i := by
  choose π hπ using fun t i => face_perm (P.label t i) i
  let m := fun f : Flags.Face T => (P.mate f.1 f.2, P.label f.1 f.2 f.2)
  have ht : Function.Involutive m := by
    rintro ⟨t,i⟩
    simp [m,P.reverse,P.invLabel]
  have hf (f) : m f ≠ f := by
    rintro e
    exact (P.free f.1 f.2).elim (fun h => h (congrArg Prod.fst e))
      (fun h => h (congrArg Prod.snd e))
  have hi (f : Flags.Face T) (k) : π (m f).1 (m f).2 (π f.1 f.2 k) = k := by
    obtain ⟨t,i⟩ := f
    dsimp [m]
    apply vertex_inj i
    have hh := hπ (P.mate t i) (P.label t i i) (π t i k)
    rw [P.invLabel,Equiv.symm_apply_apply,← hπ,Equiv.symm_apply_apply] at hh
    exact hh.symm
  have hr (f : Flags.Face T) (k) : π f.1 f.2 (next k) = prev (π f.1 f.2 k) := by
    obtain ⟨t,i⟩ := f
    apply vertex_inj (P.label t i i)
    exact (hπ t i (next k)).symm.trans ((reverse_iff _ _ _ _ (hπ t i k)).mp (h t i))
  let Q : Flags.Pairing T := ⟨m,ht,hf,fun f => π f.1 f.2,hi,hr⟩
  refine ⟨Q, fun t i => ⟨rfl,?_⟩⟩
  change Glue.transport Q (t,i) = P.label t i
  apply Equiv.ext
  intro j
  obtain ⟨k,rfl⟩ := (Glue.chartEquiv i).surjective j
  cases k with
  | none => exact Glue.transport_missed Q (t,i)
  | some k => exact (Glue.transport_vertex Q (t,i) k).trans (hπ t i k).symm

private def renumber (P : Realization.Pairing T) (σ : T → Perm Idx) : Realization.Pairing T where
  mate t i := P.mate t ((σ t).symm i)
  label t i := σ (P.mate t ((σ t).symm i)) * P.label t ((σ t).symm i) * (σ t)⁻¹
  reverse t i := by
    simp [P.reverse]
  invLabel t i := by
    apply Equiv.ext
    intro j
    rw [Equiv.eq_symm_apply]
    simp [P.reverse,P.invLabel]
  free t i := by
    by_cases hm : P.mate t ((σ t).symm i) = t
    · right
      intro e
      apply (P.free t ((σ t).symm i)).resolve_left (not_not.mpr hm)
      simpa [hm] using congrArg (σ t).symm e
    · exact Or.inl hm

private theorem odd_glue (Q : Flags.Pairing T) (f : Flags.Face T) :
    Perm.sign (Glue.transport Q f) = -1 := by
  have ht (k : Fin 3) : Glue.transport Q f (vertex (f.2,k)) =
      vertex (Glue.transport Q f f.2,Q.perm f k) := by
    rw [Glue.transport_missed,Glue.transport_vertex]
  apply (reverse_iff _ _ _ _ (ht 0)).mpr
  rw [ht,Q.reverses]

end Orientation

open Orientation

theorem orientable_iff_faceSigns (P : Realization.Pairing T) : Orientable P ↔ FaceSigns P := by
  constructor
  · rintro ⟨Q,σ,h⟩
    refine ⟨fun t => Perm.sign (σ t),fun t i => ?_⟩
    have e : σ (P.mate t i) * P.label t i = Glue.transport Q (t,σ t i) * σ t :=
      Equiv.ext fun j => ((h t i).2 j).symm
    rw [← map_mul,e,map_mul,odd_glue,neg_one_mul]
  · rintro ⟨ε,h⟩
    have exists_perm (t) : ∃ g : Perm Idx, Perm.sign g = ε t := by
      rcases Int.units_eq_one_or (ε t) with e|e
      · exact ⟨1,by rw [map_one,e]⟩
      · exact ⟨swap 0 1,by rw [Perm.sign_swap (by decide),e]⟩
    choose σ hσ using exists_perm
    have odd (t i) : Perm.sign ((renumber P σ).label t i) = -1 := by
      dsimp only [renumber]
      rw [map_mul,map_mul,map_inv,hσ,hσ,h,neg_mul,mul_inv_cancel]
    obtain ⟨Q,hQ⟩ := oriented_of_odd _ odd
    refine ⟨Q,σ,fun t i => ⟨?_,fun j => ?_⟩⟩
    · rw [(hQ t (σ t i)).1]
      simp [renumber]
    · rw [(hQ t (σ t i)).2]
      simp [renumber]

end CFMP7.Spec
