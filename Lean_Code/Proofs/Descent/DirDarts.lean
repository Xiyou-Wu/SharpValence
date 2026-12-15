import Lean_Code.Proofs.Descent.DirCounts
import Lean_Code.Proofs.Sharp.Paving

/-! R2 Lemma 7.2. The quotient of the Dirichlet star. Dart 0 is
the outside edge, and darts 1 and 2 join the centre to a and b. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set
open scoped Classical
variable {Y : Type}

abbrev QuotVertex (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) (p : XY → Y) :=
  {y : Y // ∃ z : H, (z = o ∨ vertex Γ o z) ∧ p z.val = y}

def euler (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) (p : XY → Y) : ℤ :=
  (Nat.card (QuotVertex Γ o p) : ℤ) - Nat.card (Edge Γ o) / 2

variable {Γ : Type} [Group Γ] [MulAction Γ H]

theorem Action.twice (h : Action Γ) (o : H) (p : XY → Y) :
    2*euler Γ o p = 2*(Nat.card (QuotVertex Γ o p) : ℤ) - Nat.card (Edge Γ o) := by
  obtain ⟨k,hk⟩ := h.even o
  change Nat.card (Edge Γ o) = k+k at hk
  unfold euler
  omega

theorem Action.quot_finite (h : Action Γ) (o : H) (p : XY → Y) : Finite (QuotVertex Γ o p) := by
  haveI := (h.counts o).2.1
  let f : Option (CornerIndex Γ o) → QuotVertex Γ o p
    | none => ⟨p o.val,o,.inl rfl,rfl⟩
    | some z => ⟨p z.val.val,z.val,.inr z.property,rfl⟩
  apply Finite.of_surjective f
  rintro ⟨_,z,hz,rfl⟩
  rcases hz with rfl|hz
  · exact ⟨none,rfl⟩
  exact ⟨some ⟨z,hz⟩,rfl⟩

namespace Paving
variable {o : H} (s : Paving Γ o)

abbrev Dart (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) := Edge Γ o × Fin 3

def tip (d : Dart Γ o) := if d.2 = 1 then s.a d.1 else s.b d.1

def paired (d e : Dart Γ o) : Prop :=
  (d.2 = 0 ∧ e.2 = 0 ∧ e.1.val = d.1.val⁻¹) ∨
    (d.2 ≠ 0 ∧ e.2 ≠ 0 ∧ e.1 ≠ d.1 ∧ s.tip d = s.tip e)

theorem symm {d e : Dart Γ o} (h : s.paired d e) : s.paired e d := by
  rcases h with ⟨x,y,z⟩|⟨x,y,z,w⟩
  · exact .inl ⟨y,x,by rw [z,inv_inv]⟩
  exact .inr ⟨y,x,z.symm,w.symm⟩

theorem tip_mem (d : Dart Γ o) :
    vertex Γ o (s.tip d) ∧ s.tip d ∈ face Γ o d.1.val := by
  obtain ⟨_,x,y,a,b⟩ := s.endpoint d.1
  unfold tip
  split
  · exact ⟨a,x⟩
  exact ⟨b,y⟩

theorem tip_unique (i : Edge Γ o) (z : H) (hz : vertex Γ o z)
    (hi : z ∈ face Γ o i.val) : ∃! k : Fin 3, k ≠ 0 ∧ s.tip (i,k) = z := by
  have ne := (s.endpoint i).1
  rcases s.corners i z hi hz with rfl|rfl
  · exact ⟨1,⟨by decide,rfl⟩,by intro k;fin_cases k <;> simp [tip,ne.symm]⟩
  exact ⟨2,⟨by decide,rfl⟩,by intro k;fin_cases k <;> simp [tip,ne]⟩

theorem pair_unique (h : Action Γ) (d : Dart Γ o) : ∃! e, s.paired d e := by
  by_cases hd : d.2 = 0
  · let i : Edge Γ o := ⟨_,inv_ne_one.mpr d.1.property.1,(h.face_nontrivial o _).mp d.1.property.2⟩
    refine ⟨(i,0),.inl ⟨hd,rfl,rfl⟩,?_⟩
    rintro e (⟨_,a,b⟩|⟨bad,_⟩)
    · exact Prod.ext (Subtype.ext b) a
    exact (bad hd).elim
  obtain ⟨hv,hf⟩ := s.tip_mem d
  let A := {i : Edge Γ o // s.tip d ∈ face Γ o i.val}
  let a : A := ⟨d.1,hf⟩
  have hc : Nat.card A = 2 := (h.incidence o).2.2 ⟨s.tip d,hv⟩
  obtain ⟨i,ne,uniq⟩ := (Nat.card_eq_two_iff' a).mp hc
  obtain ⟨k,⟨hk,eq⟩,un⟩ := s.tip_unique i.val (s.tip d) hv i.property
  refine ⟨(i.val,k),.inr ⟨hd,hk,fun he => ne (Subtype.ext he),eq.symm⟩,?_⟩
  rintro ⟨j,l⟩ (⟨bad,_⟩|⟨_,hl,ne',he⟩)
  · exact (hd bad).elim
  have hj : s.tip d ∈ face Γ o j.val := he.symm ▸ (s.tip_mem (j,l)).2
  have hu := uniq ⟨j,hj⟩ (fun e => ne' (congrArg Subtype.val e))
  have hj' : j = i.val := congrArg Subtype.val hu
  subst j
  exact Prod.ext rfl (un _ ⟨hl,he.symm⟩)

def mate (h : Action Γ) (d : Dart Γ o) := (s.pair_unique h d).choose

theorem mate_spec (h : Action Γ) (d : Dart Γ o) : s.paired d (s.mate h d) :=
  (s.pair_unique h d).choose_spec.1

theorem mate_invol (h : Action Γ) : Function.Involutive (s.mate h) :=
  fun d => ((s.pair_unique h _).choose_spec.2 d (s.symm (s.mate_spec h d))).symm

theorem mate_free (h : Action Γ) (d : Dart Γ o) : s.mate h d ≠ d := by
  intro e
  have hp := s.mate_spec h d
  rw [e] at hp
  rcases hp with ⟨_,_,he⟩|⟨_,_,ne,_⟩
  · exact h.inv_ne_self d.1.property.1 he.symm
  exact ne rfl

end Paving
end CFMPA.Dir
