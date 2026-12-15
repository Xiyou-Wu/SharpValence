import Lean_Code.Proofs.Descent.DirIncidence

/-! R2 Lemma 7.2. Counting edge-vertex incidences twice in the
Dirichlet polygon, before any identifications downstairs. -/
noncomputable section
namespace CFMPA.Dir
open scoped Classical

private theorem double_count {A B : Type} [Finite A] (R : A → B → Prop)
    (pa : ∀ a, Nat.card {b // R a b} = 2) (pb : ∀ b, Nat.card {a // R a b} = 2) :
    Finite B ∧ Nat.card A = Nat.card B := by
  let X := Σ a : A, {b // R a b}
  let Y := Σ b : B, {a // R a b}
  let e : X ≃ Y := ⟨fun x => ⟨x.2.val,x.1,x.2.property⟩,
    fun y => ⟨y.2.val,y.1,y.2.property⟩,fun _ => rfl,fun _ => rfl⟩
  haveI hf (a : A) : Finite {b // R a b} := Nat.finite_of_card_ne_zero (by rw [pa];decide)
  haveI : Finite B := Finite.of_surjective (fun x : X => x.2.val) fun b => by
    obtain ⟨a,ha⟩ := (Nat.card_pos_iff.mp (show 0 < Nat.card {a // R a b} by rw [pb]; decide)).1.some
    exact ⟨⟨a,b,ha⟩,rfl⟩
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  refine ⟨inferInstance,?_⟩
  have h := Nat.card_congr e
  unfold X Y at h
  rw [Nat.card_sigma,Nat.card_sigma] at h
  simp only [pa,pb,Finset.sum_const,Finset.card_univ,smul_eq_mul] at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  omega

variable {Γ : Type} [Group Γ] [MulAction Γ H]
theorem Action.counts (h : Action Γ) (o : H) :
    Finite (SideIndex Γ o) ∧ Finite (CornerIndex Γ o) ∧
    Nat.card (SideIndex Γ o) = Nat.card (CornerIndex Γ o) := by
  obtain ⟨hf,ends,degree⟩ := h.incidence o
  refine ⟨hf,double_count (fun i : SideIndex Γ o => fun z : CornerIndex Γ o =>
    z.val ∈ face Γ o i.val) ?_ degree⟩
  intro i
  obtain ⟨x,y,ne,k⟩ := ends i
  let A := {z : CornerIndex Γ o // z.val ∈ face Γ o i.val}
  have hx := (k x).mpr (.inl rfl)
  have hy := (k y).mpr (.inr rfl)
  let a : A := ⟨⟨x,hx.1⟩,hx.2⟩
  let b : A := ⟨⟨y,hy.1⟩,hy.2⟩
  have ab : a ≠ b := fun e => ne (congrArg (fun z : A => z.val.val) e)
  let f : Bool → A := fun u => if u then a else b
  have e : Function.Bijective f := by
    constructor
    · intro u v
      cases u <;> cases v <;> simp [f,ab,ab.symm]
    intro z
    rcases (k _).mp ⟨z.val.property,z.property⟩ with e|e
    · exact ⟨true,Subtype.ext (Subtype.ext e.symm)⟩
    exact ⟨false,Subtype.ext (Subtype.ext e.symm)⟩
  exact (Nat.card_congr (Equiv.ofBijective f e).symm).trans (by simp)

end CFMPA.Dir
