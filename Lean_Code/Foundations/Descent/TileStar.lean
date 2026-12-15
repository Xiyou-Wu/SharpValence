import Lean_Code.Foundations.Descent.ConeUnion
import Lean_Code.Foundations.Descent.TileAcross

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization Filter Topology
noncomputable section

variable {I J : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

theorem coord_side {a b : Tile n} {h : Ordinary a.A} {g : Ordinary b.A}
    {i : Idx} {σ : Equiv.Perm Idx}
    (shared : ∀ l, l ≠ i → b.label (σ l) = a.label l)
    (op : a.coord h (n (b.label (σ i))) i < 0) :
    (∀ x, a.coord h x i = 0 → ∀ l, b.coord g x (σ l) = a.coord h x l) ∧
    ∀ x, a.coord h x i ≤ 0 → 0 ≤ b.coord g x (σ i) := by
  constructor
  · intro x hx l
    have e := coord_across h g shared x i
    rw [hx,if_pos rfl,zero_add] at e
    have eq := (mul_eq_zero.mp e.symm).resolve_right op.ne
    by_cases ne : l = i
    · subst l;exact eq.trans hx.symm
    rw [coord_across h g shared,if_neg ne,eq,zero_mul,add_zero]
  · intro x hx
    rw [coord_across h g shared,if_pos rfl,zero_add] at hx
    exact le_of_not_gt fun h' => hx.not_gt (mul_pos_of_neg_of_neg h' op)

/-- At a point z, choose any nonempty collection of incident tiles
stable under transitions through faces containing z. Its tangent
cones fill a neighborhood of z in all ambient coordinates. -/
theorem fill_star (ac : Across t ha) (z : V4) (C : Set J)
    (fin : C.Finite) (ne : C.Nonempty)
    (mem : ∀ j ∈ C, ∀ i, 0 ≤ (t j).coord (ha j) z i)
    (step : ∀ j ∈ C, ∀ i, (t j).coord (ha j) z i = 0 →
      ∀ (k : J) (σ : Equiv.Perm Idx), (∀ l, l ≠ i → (t k).label (σ l) = (t j).label l) → k ∈ C) :
    ∀ᶠ u in 𝓝 z, ∃ j ∈ C, ∀ i, 0 ≤ (t j).coord (ha j) u i := by
  letI : Finite C := fin.to_subtype
  letI : Nonempty C := ne.to_subtype
  let F (k : C) := (t k.val).coord (ha k.val)
  let A (k : C) := {i | F k z i = 0}
  have pair (k : C) (i : Idx) (hi : i ∈ A k) : ∃ (j : C) (σ : Equiv.Perm Idx),
      (∀ l, l ∈ A k ↔ σ l ∈ A j) ∧ (∀ x, F k x i = 0 → ∀ l, F j x (σ l) = F k x l) ∧
        ∀ x, F k x i ≤ 0 → 0 ≤ F j x (σ i) := by
    obtain ⟨j,σ,hf,hs⟩ := ac k.val i
    have hj := step k.val k.property i hi j σ hf
    obtain ⟨h0,h1⟩ := coord_side (g := ha j) hf hs
    exact ⟨⟨j,hj⟩,σ,fun l => by change F k z l = 0 ↔ (t j).coord (ha j) z (σ l) = 0; rw [h0 z hi l],h0,h1⟩
  have H : ∀ᶠ u in 𝓝 z, ∀ k i, i ∉ A k → 0 < F k u i := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    by_cases h : i ∈ A k
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have pos : 0 < F k z i := (mem _ k.property i).lt_of_ne (Ne.symm h)
    have co : Continuous (fun x => F k x i) :=
      (continuous_apply i).comp (F k).toLinearMap.continuous_of_finiteDimensional
    exact ((co.tendsto z).eventually (eventually_gt_nhds pos)).mono fun _ e _ => e
  filter_upwards [H] with u hu
  obtain ⟨k,hk⟩ := cone_union F A pair u
  refine ⟨k.val,k.property,fun i => ?_⟩
  by_cases h : i ∈ A k
  · exact hk i h
  exact (hu k i h).le

end
end CFMP7.Descent.Rigidity
