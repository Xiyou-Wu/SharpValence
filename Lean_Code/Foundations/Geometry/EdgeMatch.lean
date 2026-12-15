import Lean_Code.Foundations.Geometry.EdgeFrame

noncomputable section
namespace CFMP7.Frame.Edge
open Realization Hyperbolic Spec Real
variable {A B : Realization.Gram}

theorem radial_match (h : Ordinary A) (g : Ordinary B)
    {τ σ ρ : Equiv.Perm Idx}
    (m : Matches A B (τ 2) σ)
    (e0 : ρ 0 = σ (τ 0)) (e1 : ρ 1 = σ (τ 1))
    (e2 : ρ 2 = σ (τ 3)) (e3 : ρ 3 = σ (τ 2))
    (α β : ℝ) (hc : cos β = cos (α + width A τ))
    (hs : sin β = sin (α + width A τ))
    (x : Vec) (hx : x (τ 2) = 0) :
    radial g ρ β (move σ x) = radial h τ α x := by
  let a := slots (reorder A τ)
  let b := slots (reorder B ρ)
  have he (k l j n : Idx) (hk : k ≠ 2) (hl : l ≠ 2)
      (hj : ρ j = σ (τ k)) (hn : ρ n = σ (τ l)) :
      edge (reorder B ρ) j n = edge (reorder A τ) k l := by
    change -B.g (ρ j) (ρ n) = _
    rw [hj,hn]
    exact congrArg Neg.neg (m _ _ (τ.injective.ne hk) (τ.injective.ne hl))
  have h0 : b 0 = a 0 := he 0 1 0 1 (by decide) (by decide) e0 e1
  have h1 : b 1 = a 2 := he 0 3 0 2 (by decide) (by decide) e0 e2
  have h3 : b 3 = a 4 := he 1 3 1 2 (by decide) (by decide) e1 e2
  have hS : S b = S a := by rw [S,S,h0]
  have X := transverse h τ α x
  have Y := transverse g ρ β (move σ x)
  dsimp only at X Y
  funext k
  fin_cases k
  · change (S b * move σ x (ρ 1) + (b 0 * b 1 + b 3) * move σ x (ρ 2) +
      (b 0 * b 2 + b 4) * move σ x (ρ 3)) / √(S b) =
      (S a * x (τ 1) + (a 0 * a 1 + a 3) * x (τ 2) +
      (a 0 * a 2 + a 4) * x (τ 3)) / √(S a)
    rw [hS,h0,h1,h3]
    simp only [e1,e2,e3,move_at,hx,mul_zero,add_zero]
  · change radial g ρ β _ 1 = radial h τ α _ 1
    rw [X.1,Y.1]
    dsimp only [a,b] at h0 h1 h3
    simp only [e2,e3,move_at,hx,h0,h1,h3,mul_zero,zero_mul,add_zero,zero_add,hc]
  · change radial g ρ β _ 2 = radial h τ α _ 2
    rw [X.2,Y.2]
    dsimp only [a,b] at h0 h1 h3
    simp only [e2,e3,move_at,hx,h0,h1,h3,mul_zero,zero_mul,add_zero,zero_add,hs]
  · change move σ x (ρ 0) - b 0 * move σ x (ρ 1) - b 1 * move σ x (ρ 2) -
      b 2 * move σ x (ρ 3) = x (τ 0) - a 0 * x (τ 1) - a 1 * x (τ 2) - a 2 * x (τ 3)
    rw [h0,h1]
    simp only [e0,e1,e2,e3,move_at,hx,mul_zero,sub_zero]

def cross (α : ℝ) (z : V4) := cos α * z 2 - sin α * z 1
def wedge (α β : ℝ) : Set V4 := {z | 0 ≤ cross α z ∧ cross β z ≤ 0}

theorem walls (h : Ordinary A) (τ : Equiv.Perm Idx) (α : ℝ) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : Vec,
      cross α (radial h τ α x) = b * x (τ 3) ∧
      cross (α + width A τ) (radial h τ α x) = -(a * x (τ 2)) := by
  let q := slots (reorder A τ)
  have hp := slots_pos (reorder A τ)
  have hs := sin_pos_of_pos_of_lt_pi (width_mem h τ).1 (width_mem h τ).2
  refine ⟨_,_, mul_pos hs (leg_pos (hp 0) (hp 1) (hp 3)),
    mul_pos hs (leg_pos (hp 0) (hp 2) (hp 4)),?_⟩
  intro x
  obtain ⟨X,Y⟩ := transverse h τ α x
  have H := sin_sub (α + width A τ) α
  rw [add_sub_cancel_left] at H
  unfold cross
  rw [X,Y,H]
  constructor <;> ring

end CFMP7.Frame.Edge
