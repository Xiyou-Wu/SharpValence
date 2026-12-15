import Lean_Code.Proofs.Sharp.Lifted
import Lean_Code.Foundations.Geometry.DevelopTiles

/-! R2 Proposition 7.1, the local geometry conclusion. The ordinary
hypothesis is deduced from the strict half-turn bound. Neither a packing
nor the global existence theorem is needed for this implication. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Real

private theorem cofactor_nonneg {a b c d e f : ℝ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e)
    (h : Gram.angle a b c d e f < π) (hz : Gram.delta a b c d e f = 0) :
    0 ≤ Gram.num a b c d e f := by
  let r := √(Gram.face a b d * Gram.face a c e)
  have hp : 0 < r := sqrt_pos.mpr (mul_pos (Gram.face_pos ha hb hd) (Gram.face_pos ha hc he))
  have hr : r^2 = Gram.face a b d * Gram.face a c e :=
    Real.sq_sqrt (mul_pos (Gram.face_pos ha hb hd) (Gram.face_pos ha hc he)).le
  have hh := Gram.gram a b c d e f
  rw [hz,mul_zero,sub_eq_zero,← hr] at hh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with g|g
  · exact g ▸ hp.le
  · have H : -1 < Gram.num a b c d e f / r := arccos_lt_pi.mp h
    rw [lt_div_iff₀ hp] at H
    linarith

theorem short_ordinary {a b c d e f : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hf : 1 ≤ f) (hn : 0 ≤ Gram.delta a b c d e f)
    (h23 : Gram.angle f b d c e a < π)
    (h13 : Gram.angle e a d c f b < π)
    (h12 : Gram.angle d a e b f c < π) : 0 < Gram.delta a b c d e f := by
  by_contra! h
  have hz := le_antisymm h hn
  have p := cofactor_nonneg hf hb hd hc he h23
    (by rw [← hz]; unfold Gram.delta; ring)
  have q := cofactor_nonneg he ha hd hc hf h13
    (by rw [← hz]; unfold Gram.delta; ring)
  have s := cofactor_nonneg hd ha he hb hf h12
    (by rw [← hz]; unfold Gram.delta; ring)
  rw [Gram.cofactor_sum] at h
  linarith only [h,Gram.face_pos hd he hf,mul_nonneg (zero_le_one.trans ha) p,
    mul_nonneg (zero_le_one.trans hb) q,mul_nonneg (zero_le_one.trans hc) s]

theorem four_planes (n : Idx → V4) (hn : WallNormals n)
    (gap : ∀ i j, i ≠ j → lorentz (n i) (n j) < -1)
    (short : ∀ a : Equiv.Perm Idx, ∃ ω : ℝ,
      BranchLift (n (a 0)) (n (a 1)) (n (a 2)) (n (a 3)) ω ∧ |ω| < π) :
    ∃ q : Tile n, q.label = id ∧ Ordinary q.A ∧ IsCompact {x | Block q.A x} ∧
      IsCompact (Set.range (q.point hn)) ∧
      (∀ i j, edge q.A i j = -lorentz (n i) (n j)) ∧
      ∀ a : Equiv.Perm Idx, tileDet q a < 0 → ∀ ω : ℝ,
        BranchLift (n (a 0)) (n (a 1)) (n (a 2)) (n (a 3)) ω → |ω| < π →
        ω ∈ Set.Ioo 0 π ∧ ω = Frame.Edge.width q.A a := by
  let A : Realization.Gram :=
    ⟨fun i j => lorentz (n i) (n j),hn.1,fun i j => lorentz_swap _ _,gap⟩
  let q := Frame.Develop.tile (fun _ : Unit => id) (fun _ => A) n (fun _ _ _ => rfl) ()
  have bound (i j k l : Idx) (h : Function.Bijective ![i,j,k,l]) :
      Gram.angle (edge A i j) (edge A i k) (edge A i l)
        (edge A j k) (edge A j l) (edge A k l) < π := by
    let a := Equiv.ofBijective _ h
    obtain ⟨ω,hb,hω⟩ := short a
    have H : cornerTurn q a ω := hb
    exact (tile_signed H hω).1.symm.trans_lt hω
  have bij (a : Idx → Idx) (h : ∀ i j, a i = a j → i = j) : Function.Bijective a :=
    Finite.injective_iff_bijective.mp fun _ _ e => h _ _ e
  have pos : Ordinary A := by
    unfold Ordinary
    apply short_ordinary (edge_gt_one _ (by decide)).le (edge_gt_one _ (by decide)).le
      (edge_gt_one _ (by decide)).le (edge_gt_one _ (by decide)).le
      (edge_gt_one _ (by decide)).le (edge_gt_one _ (by decide)).le
    · exact (Ball.det_pair _ _ _ _ (hn.1 0) (hn.1 1) (hn.1 2) (hn.1 3)).symm ▸
        sq_nonneg (Ball.det4 (n 0) (n 1) (n 2) (n 3))
    · simpa only [edge_swap A 0 2,edge_swap A 1 2,edge_swap A 0 3,edge_swap A 1 3]
        using bound 2 3 0 1 (bij _ (by decide))
    · simpa only [edge_swap A 0 1,edge_swap A 0 3,edge_swap A 2 3]
        using bound 1 3 0 2 (bij _ (by decide))
    · simpa only [edge_swap A 0 1,edge_swap A 0 2]
        using bound 1 2 0 3 (bij _ (by decide))
  exact ⟨q,rfl,pos,compact_block A,isCompact_range (Descent.Development.continuous_tile (t:=fun _ : Unit => q) hn ()),
    fun _ _ => rfl,fun _ hs _ h hω => tile_positive h hω pos hs⟩

end CFMPA.Sharp
