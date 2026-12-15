import Lean_Code.Proofs.Hessian.DirCell
import Lean_Code.Proofs.Sharp.Parabolic
import Lean_Code.Proofs.Local.SegmentSide

/-! R2 Lemma 7.2. The full affine intersection defined by a finite
list of bisectors lies in the projective image. The continuous barrier
below detects the boundary of the hyperbolic disk, and is strictly
positive everywhere outside the parabolic chart. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Topology Filter
open scoped Classical

variable {Γ : Type} [Group Γ] [MulAction Γ H]

theorem center_inCell (h : Action Γ) (o : H) : inCell Γ o o := by
  intro γ hγ
  rw [D_self]
  exact D_gt fun he => hγ (h.free γ o he.symm)

theorem inCell.cell_mem {o x : H} (hx : inCell Γ o x) : x ∈ cell Γ o := by
  intro γ
  by_cases h : γ = 1
  · simp [h]
  exact (hx γ h).le

theorem Action.strict_open (h : Action Γ) (o : H) : IsOpen {z | inCell Γ o z} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  let r := max (D x o) 0 + 1
  obtain ⟨S,hs,hh⟩ := h.local_test o (r:=r) (by unfold r; linarith [le_max_right (D x o) 0])
  have he : ∀ᶠ z in 𝓝 x, D z o < r := (D_cont o).continuousAt.eventually_lt continuousAt_const
    (by unfold r; linarith [le_max_left (D x o) 0])
  have hall : ∀ᶠ z in 𝓝 x, ∀ γ ∈ (S : Set Γ), D z o < D z (γ • o) := by
    refine S.finite_toSet.eventually_all.mpr fun γ hγ => ?_
    exact (D_cont o).continuousAt.eventually_lt (D_cont _).continuousAt
      (hx γ (by rintro rfl; exact hs hγ))
  filter_upwards [he,hall] with z hz ha γ hγ
  by_contra! hf
  exact hf.not_gt (ha γ (hh z hz.le γ hγ hf))

theorem Action.interior (h : Action Γ) (o : H) : o ∈ interior (cell Γ o) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset ((h.strict_open o).mem_nhds
    (center_inCell h o)) (fun _ hx => inCell.cell_mem hx))

private def barrier (o : H) (r : ℝ) (p : XY) :=
  let v := √(p.2-p.1^2)
  (p.1-o.val.1)^2 + v^2 + o.val.2^2 - 2*r*v*o.val.2

private theorem barrier_lift (o x : H) (r : ℝ) :
    barrier o r (liftK x) = 2*x.val.2*o.val.2*(D x o-r) := by
  have hx := x.property
  have ho := o.property
  simp only [barrier,liftK,K,add_sub_cancel_left,Real.sqrt_sq hx.le,D]
  field_simp

private theorem barrier_mem (o : H) (r : ℝ) {p : XY} (hp : barrier o r p ≤ 0) :
    ∃ z : H, liftK z = p ∧ D z o ≤ r := by
  have hk : p ∈ parabolic := by
    by_contra hn
    have hu := Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hn))
    simp only [barrier,hu,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,add_zero,sub_zero] at hp
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos o.property)).not_ge hp
  obtain ⟨z,rfl⟩ := liftK_surj hk
  rw [barrier_lift] at hp
  have hz : 0 < 2*z.val.2*o.val.2 := mul_pos (mul_pos (by norm_num) z.property) o.property
  exact ⟨z,rfl,sub_nonpos.mp (nonpos_of_mul_nonpos_right hp hz)⟩

theorem Action.polytope (h : Action Γ) (o : H) :
    ∃ S : Finset Γ, 1 ∉ S ∧ (∀ γ, γ ≠ 1 → (face Γ o γ).Nonempty → γ ∈ S) ∧
      (let L (i : ↥S) := bisect o (i.val • o)
       poly L = liftK '' cell Γ o ∧ IsCompact (poly L)) := by
  obtain ⟨r,hr,hb⟩ := h.uniform o
  obtain ⟨S,hs,hh⟩ := h.local_test o (zero_lt_one.trans hr)
  let L (i : ↥S) := bisect o (i.val • o)
  refine ⟨S,hs,?_,?_⟩
  · rintro γ hγ ⟨x,hx,he⟩
    exact hh x (hb x hx).le γ hγ he.ge
  have ha : liftK '' cell Γ o ⊆ poly L := by
    rintro _ ⟨x,hx,rfl⟩ i
    exact (bisect_le _ _ _).mpr (hx i.val)
  have hc : liftK o ∈ poly L := ha ⟨o,(center_inCell h o).cell_mem,rfl⟩
  have hd {x : H} (ht : D x o ≤ r) (hx : liftK x ∈ poly L) : x ∈ cell Γ o := by
    intro γ
    by_contra! hn
    have hγ : γ ≠ 1 := by rintro rfl; simp at hn
    exact hn.not_ge ((bisect_le _ _ _).mp (hx ⟨γ,hh x ht γ hγ hn.le⟩))
  have he : poly L = liftK '' cell Γ o := by
    refine Set.Subset.antisymm ?_ ha
    intro p hp
    suffices hl : barrier o r p ≤ 0 by
      obtain ⟨z,rfl,hz⟩ := barrier_mem o r hl
      exact ⟨z,hd hz hp,rfl⟩
    by_contra! hn
    have hf : Continuous (barrier o r) := by unfold barrier; fun_prop
    have ho : barrier o r (liftK o) < 0 := by
      rw [barrier_lift,D_self]
      exact mul_neg_of_pos_of_neg (by have := o.property; positivity) (sub_neg.mpr hr)
    obtain ⟨q,hq,hq'⟩ := (poly_convex L).isPreconnected.intermediate_value
      hc hp hf.continuousOn (show 0 ∈ Icc _ _ from ⟨ho.le,hn.le⟩)
    obtain ⟨z,rfl,hz⟩ := barrier_mem o r hq'.le
    rw [barrier_lift] at hq'
    exact (mul_neg_of_pos_of_neg (by have := z.property; have := o.property; positivity :
      0 < 2*z.val.2*o.val.2) (sub_neg.mpr (hb _ (hd hz hq)))).ne hq'
  exact ⟨he, he.symm ▸ (h.cell_compact o).image liftK_continuous⟩

end CFMPA.Dir
