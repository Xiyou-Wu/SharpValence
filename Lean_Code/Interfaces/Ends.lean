import Lean_Code.Interfaces.Input

/-! R2 lines 212 and 303. The two germs of an edge about its midpoint are
obtained by taking ordered vertex pairs modulo the prescribed face maps.
Even when several slots of a single tetrahedron represent one quotient edge,
the set of poles can be computed in any of its slots. -/
noncomputable section
namespace CFMPA.Review
open CFMP7 CFMP7.Spec CFMP7.Realization
open scoped Classical
variable {T : Type} (P : Pairing T)

def pole (t : T) (j k : Idx) : Quot (Cross P) := Quot.mk _ (t,j,k)

theorem noReturn_iff_poles : NoReturn P ↔
    ∀ t j k, j ≠ k → pole P t j k ≠ pole P t k j := by
  simp only [NoReturn, pole, ne_eq, Quot.eq]

theorem noReturn_iff_coherent : NoReturn P ↔ Coherent P := by
  classical
  constructor
  · intro h
    letI := linearOrderOfSTO (@WellOrderingRel (Quot (Cross P)))
    refine ⟨fun t j k => decide (pole P t j k < pole P t k j), ?_, ?_⟩
    · intro t j k ne
      rcases lt_or_gt_of_ne ((noReturn_iff_poles P).mp h t j k ne) with hlt | hgt
      · simp [hlt, not_lt_of_ge hlt.le]
      · simp [hgt, not_lt_of_ge hgt.le]
    · intro t i j k ji ki jk
      dsimp only [pole]
      rw [Quot.sound (Cross.face (P := P) t i j k ji ki jk),
          Quot.sound (Cross.face (P := P) t i k j ki ji jk.symm)]
  · rintro ⟨f,anti,compat⟩
    let g : Quot (Cross P) → Bool :=
      Quot.lift (fun s => f s.1 s.2.1 s.2.2) (by
        rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
        exact compat t i j k ji ki jk)
    intro t j k jk path
    exact anti t j k jk (congrArg g (Quot.eq.mpr path))

def polePair (t : T) (j k : Idx) : Finset (Quot (Cross P)) :=
  {pole P t j k, pole P t k j}

def slotPoles (s : SlotAt T) : Finset (Quot (Cross P)) :=
  polePair P s.1 (Slot.endpoints s.2).1 (Slot.endpoints s.2).2

theorem slotPoles_index (t : T) (j k : Idx) (ne : j ≠ k) :
    slotPoles P (t, Glue.index j k) = polePair P t j k := by
  have H : ∀ a b : Idx, a ≠ b →
      Slot.endpoints (Glue.index a b) = (a,b) ∨
      Slot.endpoints (Glue.index a b) = (b,a) := by decide
  dsimp only [slotPoles]
  rcases H j k ne with e | e
  · rw [e]
  · rw [e]
    exact Finset.pair_comm _ _

def poles : Spec.Edge P → Finset (Quot (Cross P)) :=
  Quot.lift (slotPoles P) (by
    rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
    rw [slotPoles_index P t j k jk,
        slotPoles_index P _ _ _ ((P.label t i).injective.ne jk)]
    unfold polePair pole
    rw [Quot.sound (Cross.face (P := P) t i j k ji ki jk),
        Quot.sound (Cross.face (P := P) t i k j ki ji jk.symm)])

theorem poles_read (t : T) (j k : Idx) (ne : j ≠ k) :
    poles P (read P (t, Glue.index j k)) = polePair P t j k :=
  slotPoles_index P t j k ne

theorem noReturn_iff_two_poles : NoReturn P ↔ ∀ e, (poles P e).card = 2 := by
  rw [noReturn_iff_poles]
  constructor
  · intro h e
    obtain ⟨⟨t,s⟩,rfl⟩ := onto P e
    have H : ∀ s : Fin 6, (Slot.endpoints s).1 ≠ (Slot.endpoints s).2 := by decide
    exact Finset.card_pair (h t _ _ (H s))
  · intro h t j k ne eq
    have hh := h (read P (t,Glue.index j k))
    rw [poles_read P t j k ne, polePair, eq] at hh
    simp at hh

end CFMPA.Review

#print axioms CFMPA.Review.noReturn_iff_coherent
#print axioms CFMPA.Review.noReturn_iff_two_poles
