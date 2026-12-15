import Lean_Code.Foundations.Descent.ModelPatch
import Lean_Code.Foundations.Descent.WallGeodesic

noncomputable section
namespace CFMP7.Descent.Patch
open Set Filter Spec Real Rigidity
open scoped Topology
variable {X : Type} [TopologicalSpace X] {bd : Set X} {p q : Patch X}

theorem Models.geodesic (hm : p.Models bd) {x y : X} (hx : x ∈ p.U) (hy : y ∈ p.U) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (p.d x y) = y ∧
      (∀ t ∈ Icc 0 (p.d x y), γ t ∈ p.U) ∧
      ∀ t ∈ Icc 0 (p.d x y), ∀ s ∈ Icc 0 (p.d x y), p.d (γ t) (γ s) = |t-s| := by
  obtain ⟨r,φ,hr,hφ,hb,_,hd⟩ := hm
  let f (z) (hz : z ∈ p.U) : Model :=
    ⟨φ z,(hb.1 hz).1,(hb.1 hz).2.1⟩
  have iso (z hz w hw) : p.d z w = dist (f z hz) (f w hw) := by
    have hh := hd z hz w hw
    have he : cosh (p.d z w) = cosh (dist (f z hz) (f w hw)) :=
      hh.trans (hyp_distance (f z hz).pt (f w hw).pt).2.symm
    have h := p.nonneg z hz w hw
    exact le_antisymm (le_of_not_gt fun l => ((cosh_lt dist_nonneg h).mpr l).ne he.symm)
      (le_of_not_gt fun l => ((cosh_lt h dist_nonneg).mpr l).ne he)
  obtain ⟨g,g0,g1,hg,gs⟩ := model_geodesic (f x hx) (f y hy)
  rw [← iso x hx y hy] at g1 hg gs
  have hit (t : ℝ) (ht : t ∈ Icc 0 (p.d x y)) : ∃ z ∈ p.U, φ z = (g t).pt.val := by
    obtain ⟨a,b,ha,hb',hs,he⟩ := hg t ht
    change (g t).pt.val = a • φ x + b • φ y at he
    apply hb.2.2
    refine ⟨(g t).pt.property.1,(g t).pt.property.2,?_,?_⟩
    · rw [he]
      let m := max (φ x 0) (φ y 0)
      have hm : 0 ≤ m := (hb.1 hx).2.1.le.trans (le_max_left _ _)
      calc
        a * φ x 0 + b * φ y 0 ≤ a*m + b*m :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb')
        _ = (a+b)*m := (add_mul _ _ _).symm
        _ ≤ m := mul_le_of_le_one_left hm hs
        _ < cosh r := max_lt (hb.1 hx).2.2.1 (hb.1 hy).2.2.1
    · intro h
      rw [he]
      exact add_nonneg (mul_nonneg ha ((hb.1 hx).2.2.2 h))
        (mul_nonneg hb' ((hb.1 hy).2.2.2 h))
  classical
  let γ (t) := if h : t ∈ Icc 0 (p.d x y) then (hit t h).choose else x
  have E (t) (ht : t ∈ Icc 0 (p.d x y)) : γ t ∈ p.U ∧ φ (γ t) = (g t).pt.val := by
    unfold γ
    rw [dif_pos ht]
    exact (hit _ ht).choose_spec
  have h0 := left_mem_Icc.mpr (p.nonneg _ hx _ hy)
  have h1 := right_mem_Icc.mpr (p.nonneg _ hx _ hy)
  refine ⟨γ,hb.2.1 (E _ h0).1 hx ?_,hb.2.1 (E _ h1).1 hy ?_,fun t ht => (E t ht).1,?_⟩
  · rw [(E _ h0).2,g0]
  · rw [(E _ h1).2,g1]
  intro t ht s hs
  have eq (u) (hu : u ∈ Icc 0 (p.d x y)) : f (γ u) (E u hu).1 = g u := by
    have H : (f (γ u) (E u hu).1).pt = (g u).pt := Subtype.ext (E u hu).2
    exact congrArg Model.mk H
  rw [iso _ (E t ht).1 _ (E s hs).1,eq t ht,eq s hs,gs t ht s hs]

end CFMP7.Descent.Patch
