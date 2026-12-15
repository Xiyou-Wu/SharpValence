import Lean_Code.Proofs.Global.Packing
import Lean_Code.Proofs.Physical

/-! R2, vol:min and qua:min. Complexity uses all finite ideal
triangulations of the same topological pair. Straightenability is an
explicit geometric hypothesis, independent of the volume inequality. -/
noncomputable section
namespace CFMPA.Complexity
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Kernel CFMPA.Density CFMPA.Oct CFMPA.Volume
open CFMPA.Local
open scoped Classical

variable {T U : Type} (P : Pairing T) (Q : Pairing U)

def Same : Prop :=
  ∃ e : FixedCore Q ≃ₜ FixedCore P,
    ∀ x, e x ∈ boundary (standard_compatible P) ↔ x ∈ boundary (standard_compatible Q)

def sizes := {m : ℕ | ∃ (U : Type) (_ : Fintype U) (Q : Pairing U),
  Same P Q ∧ Fintype.card U = m}

def complexity := sInf (sizes P)

variable [Fintype T]

theorem present : Fintype.card T ∈ sizes P :=
  ⟨T,_,P,⟨Homeomorph.refl _,fun _ => Iff.rfl⟩,rfl⟩

theorem upper : complexity P ≤ Fintype.card T :=
  Nat.sInf_le (present P)

theorem attained : complexity P ∈ sizes P :=
  Nat.sInf_mem ⟨_,present P⟩

theorem minimal_iff : complexity P = Fintype.card T ↔
    ∀ (U : Type) [Fintype U] (Q : Pairing U), Same P Q → Fintype.card T ≤ Fintype.card U := by
  constructor
  · intro hm U _ Q hQ
    rw [← hm]
    exact Nat.sInf_le (show Fintype.card U ∈ sizes P from ⟨U,_,Q,hQ,rfl⟩)
  intro h
  obtain ⟨U,u,Q,s,he⟩ := attained P
  exact le_antisymm (upper P) ((h U Q s).trans_eq he)

def Straightenable (L : Edge P → ℝ) : Prop :=
  ∀ (U : Type) [Fintype U] (Q : Pairing U), Same P Q →
    ∃ (hp : ∀ i, 1 < (Real.cosh ∘ L) i) (A : U → Realization.Gram)
      (J : Type) (_ : Fintype J), Nonempty (Transport.Cover A
        (gramOf (edgeMap P) (Real.cosh ∘ L) hp) J)

theorem complexity_bound {L : Edge P → ℝ} (g : Geometry P L) (hs : Straightenable P L) :
    physical P L ≤ complexity P * v8 := by
  obtain ⟨U,u,Q,s,he⟩ := attained P
  obtain ⟨hp,A,J,j,⟨C⟩⟩ := hs U Q s
  rw [physical_eq P g hp,← he]
  exact Transport.bound C

theorem minimal_of_gap {L : Edge P → ℝ} (g : Geometry P L) (hs : Straightenable P L)
    (h : Fintype.card T * v8 - physical P L < v8) : complexity P = Fintype.card T :=
  Volume.minimal_of_gap oct_pos (upper P) (complexity_bound P g hs) h

variable [Fintype (Edge P)]

theorem volume_min [Nonempty T] (sev : Seven P) {L : Edge P → ℝ} (g : Geometry P L)
    (hs : Straightenable P L) {e : Edge P} (he : ∀ k, degree P e ≤ degree P k)
    (h : Fintype.card T * (v8 - R (ell P e)) < v8) : complexity P = Fintype.card T := by
  apply minimal_of_gap P g hs
  rw [mul_sub] at h
  exact lt_of_le_of_lt (sub_le_sub_left (sandwich P sev g he).1.1 _) h

theorem qua_min (conn : FaceConnected P) (sev : Seven P) {L : Edge P → ℝ} (g : Geometry P L)
    (hs : Straightenable P L)
    (h : (∑ e, (degree P e : ℝ) * (v8 - R (ell P e)))/6 -
      (∑ t, D (square P t))/300 < v8) : complexity P = Fintype.card T := by
  apply minimal_of_gap P g hs
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,degree_sum] at h
  have hh := (quantitative_volume P conn sev g).1
  linarith

theorem family_min {n : ℕ} [NeZero n] (w : Family.Word n) (hn : 2 ≤ n)
    {K : Edge (Family.pairing w) → ℝ} (g : Geometry (Family.pairing w) K)
    (hs : Straightenable (Family.pairing w) K) : complexity (Family.pairing w) = 3*n := by
  letI : Fintype (Edge (Family.pairing w)) := Fintype.ofEquiv Bool (Family.twoEdges w).symm
  apply Family.V_minimal hn (Family.weight_le w)
  · simpa only [Family.tet_card] using upper (Family.pairing w)
  rw [← family_volume w g]
  exact complexity_bound _ g hs

end CFMPA.Complexity
