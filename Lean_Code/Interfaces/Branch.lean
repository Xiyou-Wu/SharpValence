import Lean_Code.Interfaces.External
import Lean_Code.Foundations.Geometry.ClosedSeam
import Mathlib.Topology.Covering.Quotient

/-! The double cover as a continuous map of the actual truncated spaces,
with no hypothesis on edge return or global orientation. -/
noncomputable section
namespace CFMPA.Review.Branch
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Topology Equiv Set CFMPA.Cover
open scoped Classical
variable {T : Type} (P : Pairing T)

def erase : FixedCore (Q P) → FixedCore P :=
  Quot.lift (fun r => Spec.point (standard_compatible P) r.1.1 r.2) (by
    rintro _ _ ⟨⟨t,z⟩,i,x⟩
    exact glued_pair (standard_compatible P) t i x)

def turn : FixedCore (Q P) → FixedCore (Q P) :=
  Quot.lift (fun r => Spec.point (standard_compatible (Q P)) (r.1.1,-r.1.2) r.2) (by
    rintro _ _ ⟨⟨t,z⟩,i,x⟩
    have H := glued_pair (standard_compatible (Q P)) (t,-z) i x
    simpa only [Q, sidePoint, Spec.point, neg_mul, neg_neg] using H)

theorem erase_cont : Continuous (erase P) := by
  refine continuous_quot_lift _ (continuous_sigma_iff.mpr fun t => ?_)
  exact continuous_quot_mk.comp (@continuous_sigmaMk T (fun _ => Piece standard) _ t.1)

theorem turn_cont : Continuous (turn P) := by
  refine continuous_quot_lift _ (continuous_sigma_iff.mpr fun t => ?_)
  exact continuous_quot_mk.comp
    (@continuous_sigmaMk (T × ℤˣ) (fun _ => Piece standard) _ (t.1,-t.2))

theorem erase_surj : Function.Surjective (erase P) := by
  intro x
  obtain ⟨⟨t,u⟩,rfl⟩ := Quot.exists_rep x
  exact ⟨Spec.point (standard_compatible (Q P)) (t,1) u,rfl⟩

theorem turn_turn (y : FixedCore (Q P)) : turn P (turn P y) = y := by
  obtain ⟨⟨⟨t,z⟩,u⟩,rfl⟩ := Quot.exists_rep y
  change Spec.point (standard_compatible (Q P)) (t,- -z) u = _
  rw [neg_neg]
  rfl

theorem erase_turn (y : FixedCore (Q P)) : erase P (turn P y) = erase P y := by
  obtain ⟨⟨⟨t,z⟩,u⟩,rfl⟩ := Quot.exists_rep y
  rfl

theorem fiber_iff (y w : FixedCore (Q P)) :
    erase P y = erase P w ↔ w = y ∨ w = turn P y := by
  refine ⟨fun h => ?_,by rintro (rfl|rfl); exact rfl; exact (erase_turn P _).symm⟩
  let c := standard_compatible (Q P)
  obtain ⟨⟨⟨t,z⟩,u⟩,rfl⟩ := Quot.exists_rep y
  obtain ⟨⟨⟨s,r⟩,v⟩,rfl⟩ := Quot.exists_rep w
  have H : ∃ k, Spec.point c (t,z) u = Spec.point c (s,k) v := by
    refine seam_property (standard_compatible P)
      (fun p => ∃ k, Spec.point c (t,z) u = Spec.point c (p.1,k) p.2)
      ?_ (show Spec.point (standard_compatible P) t u =
        Spec.point (standard_compatible P) s v from h) ⟨z,rfl⟩
    rintro _ _ ⟨b,i,x⟩ ⟨k,hk⟩
    exact ⟨-k * (Perm.sign (P.label b i))⁻¹, hk.trans (glued_pair c (b,k) i x)⟩
  obtain ⟨k,hk⟩ := H
  by_cases e : r = k
  · subst r
    exact .inl hk.symm
  · have eq := Int.units_ne_iff_eq_neg.mp e
    subst r
    exact .inr (congrArg (turn P) hk.symm)

theorem quotient [Fintype T] : IsQuotientMap (erase P) := by
  letI : CompactSpace (FixedCore (Q P)) := glued_compact _
  letI : T2Space (FixedCore P) := glued_t2 _
  exact (erase_cont P).isClosedMap.isQuotientMap (erase_cont P) (erase_surj P)

theorem cover_free [Fintype T] {A : Set (FixedCore P)}
    (free : ∀ y, erase P y ∈ A → turn P y ≠ y) : IsCoveringMapOn (erase P) A := by
  letI : T2Space (FixedCore (Q P)) := glued_t2 _
  letI : MulAction ℤˣ (FixedCore (Q P)) := {
    smul := fun g y => if g = 1 then y else turn P y
    one_smul := fun _ => if_pos rfl
    mul_smul := by
      intro g h y
      change (if g*h = 1 then y else turn P y) = (if g = 1 then (if h = 1 then y else turn P y) else turn P (if h = 1 then y else turn P y))
      rcases Int.units_eq_one_or g with rfl|rfl <;> rcases Int.units_eq_one_or h with rfl|rfl
        <;> simp [turn_turn] }
  have one (y : FixedCore (Q P)) : (1:ℤˣ) • y = y := one_smul _ _
  have minus (y : FixedCore (Q P)) : (-1:ℤˣ) • y = turn P y :=
    if_neg (by decide : (-1:ℤˣ) ≠ 1)
  letI : ContinuousConstSMul ℤˣ (FixedCore (Q P)) := ⟨by
    intro g
    rcases Int.units_eq_one_or g with rfl|rfl
    · exact continuous_id.congr fun y => (one y).symm
    · exact (turn_cont P).congr fun y => (minus y).symm⟩
  refine ((quotient P).isCoveringMapOn_of_smul_disjoint (G := ℤˣ) ?_ ?_).mono ?_
  · intro y w
    rw [eq_comm,fiber_iff,MulAction.mem_orbit_iff]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨1,one _⟩
      · exact ⟨-1,minus _⟩
    · rintro ⟨g,rfl⟩
      rcases Int.units_eq_one_or g with rfl|rfl
      · exact .inl (one _)
      · exact .inr (minus _)
  · intro y
    by_cases h : turn P y = y
    · refine ⟨univ,Filter.univ_mem,fun g _ => ?_⟩
      rcases Int.units_eq_one_or g with rfl|rfl
      · exact one y
      · exact (minus y).trans h
    obtain ⟨U,V,uo,vo,hu,hv,dis⟩ := t2_separation h
    refine ⟨V ∩ turn P ⁻¹' U, (vo.inter (uo.preimage (turn_cont P))).mem_nhds ⟨hv,hu⟩,
      fun g hh => ?_⟩
    rcases Int.units_eq_one_or g with rfl|rfl
    · exact one y
    obtain ⟨_,⟨w,hw,rfl⟩,hm⟩ := hh
    exact (Set.disjoint_left.mp dis hw.2 ((minus w) ▸ hm.1)).elim
  · intro x hx
    obtain ⟨y,rfl⟩ := erase_surj P x
    refine ⟨y,?_,rfl⟩
    apply eq_bot_iff.mpr
    intro g hg
    rcases Int.units_eq_one_or g with rfl|rfl
    · exact Subgroup.one_mem _
    · exact (free y hx ((minus y).symm.trans hg)).elim

end CFMPA.Review.Branch
#print axioms CFMPA.Review.Branch.cover_free
