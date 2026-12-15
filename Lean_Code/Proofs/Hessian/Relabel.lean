import Lean_Code.Proofs.Hessian.Dual

/-! R2 §10: actual edge relabelings, with a choice of adjacent or opposite
coordinates for every ordered mixed derivative. -/
noncomputable section
namespace CFMPA.Hessian
open Filter Set Real Topology CFMP7 CFMP7.Cell CFMPA.Global CFMP7.Gram
open CFMPA.Volume (cof detC)
abbrev Id := Fin 6
def row (i : Id) : Id → Id := Slot.perm (Flags.pick i)
def rot (i : Id) (s : Fin 4) : Id → Id :=
  let v := row i
  ![v, ![i,v 2,v 1,v 4,v 3,v 5], ![i,v 3,v 4,v 1,v 2,v 5],
    ![i,v 4,v 3,v 2,v 1,v 5]] s

def Side (i j k l m n : Id) : Prop :=
  ∃ s : Fin 4, rot i s 1 = j ∧ rot i s 2 = k ∧ rot i s 3 = l ∧
    rot i s 4 = m ∧ rot i s 5 = n

instance (i j k l m n : Id) : Decidable (Side i j k l m n) := by
  unfold Side
  infer_instance

private theorem flip₁ (x y u v p q : ℝ) :
    dual x y u v p q = dual x u y p v q := by
  unfold dual
  rw [show face x y u = face x u y by unfold face; ring,
    show face x v p = face x p v by unfold face; ring]
  unfold num
  ring

private theorem flip₂ (x y u v p q : ℝ) :
    dual x y u v p q = dual x v p y u q := by
  unfold dual
  rw [mul_comm (face x y u)]
  unfold num
  ring

theorem dual_side {β : Six} (h : β ∈ cube) {i j k l m n : Id} (hs : Side i j k l m n) :
    recover β i = dual (cos (β i)) (cos (β j)) (cos (β k))
      (cos (β l)) (cos (β m)) (cos (β n)) := by
  obtain ⟨s,rfl,rfl,rfl,rfl,rfl⟩ := hs
  rw [dual_recover h i]
  dsimp only
  rw [base_zero]
  fin_cases s
  · rfl
  · exact flip₁ _ _ _ _ _ _
  · exact flip₂ _ _ _ _ _ _
  · exact (flip₂ _ _ _ _ _ _).trans (flip₁ _ _ _ _ _ _)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem valid : ∀ (i : Id) (s : Fin 4), let r := rot i s
    (∀ a b, r a = r b → a = b) ∧ (∀ a b, (r a).val + (r b).val = 5 ↔ a.val + b.val = 5)
    ∧ r 0 = i := by decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem choices : ∀ i j : Id, i ≠ j → ∃ s : Fin 4, let p := rot j s
    if i.val + j.val = 5 then p 5 = i ∧ Side i (p 1) (p 3) (p 2) (p 4) j
    else p 1 = i ∧ Side i j (p 2) (p 3) (p 5) (p 4) := by decide

theorem relabel (i j : Id) (h : i ≠ j) :
    ∃ r : Equiv.Perm Id, (∀ a b, (r a).val + (r b).val = 5 ↔ a.val + b.val = 5) ∧
      r 0 = j ∧
      if i.val + j.val = 5 then r 5 = i ∧ Side i (r 1) (r 3) (r 2) (r 4) j
      else r 1 = i ∧ Side i j (r 2) (r 3) (r 5) (r 4) := by
  obtain ⟨s,hs⟩ := choices i j h
  obtain ⟨hinj,hopp,h0⟩ := valid j s
  let r : Equiv.Perm Id := Equiv.ofBijective (rot j s)
    (Finite.injective_iff_bijective.mp fun a b => hinj a b)
  exact ⟨r,hopp,h0,hs⟩

theorem swap_adj_det (x y u v p q : ℝ) : detC y x u v q p = detC x y u v p q := by
  unfold detC delta
  ring

theorem swap_opp_det (x y u v p q : ℝ) : detC q y v u p x = detC x y u v p q := by
  unfold detC delta
  ring

theorem swap_adj_cof (x y u v p q : ℝ) : cof y x u v q p = cof x y u v p q := by
  unfold cof face
  ring

end CFMPA.Hessian
