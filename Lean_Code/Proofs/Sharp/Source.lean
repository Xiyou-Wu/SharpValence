import Lean_Code.Proofs.Sharp.Lemma72

/-! R2 Lemma 7.2. The Euler characteristic of the source triangulation:
vertices minus paired abstract sides plus faces, including all loops. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped Classical
variable {X F V : Type} {t : F → Triangle} {β : F → Plane → X}
  (a : SideAtlas t β)

def sideRelation : Setoid (Dart F) where
  r x y := x = y ∨ x = a.mate y
  iseqv := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro x y (rfl|rfl)
      · exact .inl rfl
      exact .inr (a.invol y).symm
    rintro x y z (rfl|rfl) (rfl|rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    exact .inl (a.invol z)

abbrev SurfaceEdges := Quotient (sideRelation a)

def sourceEuler (_v : Dart F → V) : ℤ :=
  (Nat.card V : ℤ) - Nat.card (SurfaceEdges a) + Nat.card F

theorem source_side_count [Fintype F] :
    2 * Nat.card (SurfaceEdges a) = Nat.card F * 3 := by
  let q := Quotient.mk (sideRelation a)
  letI : Fintype (SurfaceEdges a) := Fintype.ofFinite _
  have hf (x : SurfaceEdges a) : Nat.card {d // q d = x} = 2 := by
    induction x using Quotient.inductionOn with
    | _ d =>
      apply (Nat.card_eq_two_iff' (⟨d,rfl⟩ : {e // q e = q d})).mpr
      refine ⟨⟨a.mate d,Quotient.sound (.inr rfl)⟩,
        fun he => a.free d (congrArg Subtype.val he),?_⟩
      rintro ⟨e,he⟩ hn
      have hh : e = d ∨ e = a.mate d := Quotient.exact he
      exact Subtype.ext (hh.resolve_left (fun h => hn (Subtype.ext h)))
  have he := Nat.card_congr (Equiv.sigmaFiberEquiv q)
  rw [Nat.card_sigma] at he
  simp only [hf,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [Nat.card_eq_fintype_card,Nat.mul_comm]
  exact he.trans (by simp [Dart])

theorem source_twice [Fintype F] [Fintype V] (v : Dart F → V) :
    2*sourceEuler a v = 2*(Fintype.card V : ℤ) - Fintype.card F := by
  have he := source_side_count a
  unfold sourceEuler
  rw [Nat.card_eq_fintype_card (α := F)] at he
  rw [Nat.card_eq_fintype_card (α := V),Nat.card_eq_fintype_card (α := F)]
  omega

end CFMPA.Sharp
