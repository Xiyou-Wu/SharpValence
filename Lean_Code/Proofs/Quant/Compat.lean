import Lean_Code.Proofs.Quant.Kernel

/-! R2 ch:real, preservation of spoke types. -/
noncomputable section
namespace CFMPA.Quant.Physical
open scoped Classical
namespace Style

theorem lower (a : Style) : 2 ≤ a.last := by
  cases a <;> first | exact Nat.le_refl _ | simp [last]
  split <;> decide

theorem spawned (a : Style) (r i) : (a.spawn r i).ordinary := by
  simp only [spawn]; split_ifs <;> trivial

theorem joined {a : Style} {u : Bool} (h : a.openEnd u = true) :
    a.spawn false (tip a.last u) = middle true := by
  have hh : 0 ≠ a.last := by have := a.lower; omega
  cases u <;> simp [spawn,tip,hh,h]

def usable (a : Style) (i : ℕ) :=
  i ≤ a.last ∧ ∀ u, i = tip a.last u → ∀ b, ¬a.mark u b

set_option maxHeartbeats 2000000 in
theorem adjacent {a : Style} {i j u} (hi : a.usable i) (hj : a.usable j)
    (ht : StepTo i j u) (b : Bool) : Compatible (a.spawn b i) (a.spawn b j) u := by
  refine ⟨spawned _ _ _,spawned _ _ _,?_⟩
  have hx := hi.1
  have hy := hj.1
  have h₁ := hi.2
  have h₂ := hj.2
  cases a with
  | angle =>
    cases u <;> simp [spawn,mark,last,StepTo] at * <;>
      split_ifs <;> simp [openEnd] <;> omega
  | radial k =>
    have h₃ : k = 0 → i ≠ 0 ∧ j ≠ 0 :=
      fun he => ⟨fun hz => h₁ false hz true ⟨Or.inl ⟨he,rfl⟩,rfl⟩,
        fun hz => h₂ false hz true ⟨Or.inl ⟨he,rfl⟩,rfl⟩⟩
    have h₄ : k = 6 → i ≠ 3 ∧ j ≠ 3 :=
      fun he => ⟨fun hz => h₁ true hz true ⟨Or.inr ⟨he,rfl⟩,rfl⟩,
        fun hz => h₂ true hz true ⟨Or.inr ⟨he,rfl⟩,rfl⟩⟩
    by_cases h : k = 0
    · have := h₃ h
      subst k
      cases u <;> cases b <;> simp [spawn,last,StepTo,mark,Omit] at hx hy ht ⊢ <;>
        split_ifs <;> simp [openEnd] <;> omega
    by_cases g : k = 6
    · have := h₄ g
      subst k
      cases u <;> cases b <;> simp [spawn,last,StepTo,mark,Omit] at hx hy ht ⊢ <;>
        split_ifs <;> simp [openEnd] <;> omega
    cases u <;> simp [spawn,last,StepTo,mark,Omit,h,g] at hx hy ht ⊢ <;>
      split_ifs <;> simp [openEnd] <;> omega
  | cut v =>
    have h₃ : i ≠ tip (cut v).last v := fun hz => h₁ v hz false ⟨rfl,rfl⟩
    have h₄ : j ≠ tip (cut v).last v := fun hz => h₂ v hz false ⟨rfl,rfl⟩
    cases v <;> cases u <;> cases b <;> simp [spawn,last,StepTo,mark,tip] at hx hy h₃ h₄ ht ⊢ <;>
      split_ifs <;> simp [openEnd] <;> omega
  | middle v | outside v | free v =>
    cases v <;> cases u <;> simp [spawn,last,StepTo,mark] at hx hy ht ⊢ <;>
      split_ifs <;> simp [openEnd] <;> omega

end Style
end CFMPA.Quant.Physical
