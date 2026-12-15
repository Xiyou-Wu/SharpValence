import Lean_Code.Interfaces.NoPush
import Lean_Code.Interfaces.Marked
import Lean_Code.Proofs.Global.Minimal

/-! The boundary designation in local half-space charts is intrinsic.
A small half-ball admits a deformation missing its center at every
positive time. Via a second chart this would contradict Brouwer. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.Brouwer Set Metric Topology Filter
open scoped unitInterval

private theorem half_no_open {b : Prop} {r : ℝ} (hb : b) (hr : 0 < r)
    (x : region b r) (hx : x.val = 0)
    (U : Set (region b r)) (hu : U ∈ 𝓝 x) (f : U → R3) (hf : IsOpenEmbedding f) : False := by
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
  let ε := min δ (r/2)
  have he : 0 < ε := lt_min hδ (by positivity)
  have her : ε ≤ r/2 := min_le_right _ _
  let W := (Subtype.val : region b r → R3) ⁻¹' ball 0 ε
  have hw : IsOpen W := isOpen_ball.preimage continuous_subtype_val
  have hxw : x ∈ W := by change x.val ∈ ball _ _; rw [hx]; exact mem_ball_self he
  have sub : W ⊆ U := by
    intro y hy
    apply hd
    change dist y.val x.val < δ
    rw [hx]
    exact lt_of_lt_of_le (mem_ball.mp hy) (min_le_left _ _)
  let a : R3 := fun _ => ε/2
  have ha : a ∈ ball 0 ε := by
    rw [mem_ball,dist_pi_lt_iff he]
    intro i
    change dist (ε/2) (0:ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]; linarith
  let v (t : I) (y : W) : R3 := (1-t.val) • y.val.val + t.val • a
  have hv (t : I) (y : W) : v t y ∈ ball 0 ε :=
    convex_ball _ _ y.property ha (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  have hs (t : I) (y : W) : 0 ≤ (v t y) 2 := by
    change 0 ≤ (1-t.val) * y.val.val 2 + t.val * (ε/2)
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (y.val.property.2 hb))
      (mul_nonneg t.property.1 (by positivity))
  have hr' (t : I) (y : W) : v t y ∈ region b r := by
    have h (i) : (v t y i)^2 < ε^2 := by
      have h' := (dist_pi_lt_iff he).mp (mem_ball.mp (hv t y)) i
      rw [Pi.zero_apply,Real.dist_eq,sub_zero] at h'
      exact sq_lt_sq.mpr (by rw [abs_of_pos he]; exact h')
    exact ⟨by nlinarith [h 0,h 1,h 2],fun _ => hs t y⟩
  let F (t : I) (y : W) : W := ⟨⟨v t y,hr' t y⟩,hv t y⟩
  have cF : Continuous (Function.uncurry F) := by
    have hv' : Continuous (Function.uncurry v) := by unfold Function.uncurry v; fun_prop
    exact (hv'.subtype_mk _).subtype_mk _
  let g : W → R3 := f ∘ Set.inclusion sub
  have hg : IsOpenEmbedding g := hf.comp (IsOpenEmbedding.id.restrict sub hw)
  let q := hg.isEmbedding.toHomeomorph
  let e : R3 ≃ₜ E := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph
  apply Review.Walls.no_outpush e (q ⟨x,hxw⟩)
    (hg.isOpen_range.interior_eq.symm ▸ (q ⟨x,hxw⟩).property)
    (fun t z => q (F t (q.symm z)))
    (q.continuous.comp (cF.comp (continuous_fst.prodMk (q.symm.continuous.comp continuous_snd))))
  · intro z
    have h0 (y : W) : F 0 y = y := Subtype.ext (Subtype.ext (by simp [F,v]))
    rw [h0,q.apply_symm_apply]
  intro t ht z eq
  have eq' : v t (q.symm z) = 0 :=
    (congrArg (fun y : W => y.val.val) (q.injective eq)).trans hx
  have pos : 0 < v t (q.symm z) 2 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) ((q.symm z).val.property.2 hb))
      (mul_pos ht (by positivity : 0 < ε/2))
  rw [eq',Pi.zero_apply] at pos
  exact lt_irrefl _ pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B C : Set X} {D : Set Y} {x : X}

theorem LocalHalfSpace.unique (s : LocalHalfSpace B x) (t : LocalHalfSpace C x) (h : x ∈ B) :
    x ∈ C := by
  by_contra hc
  obtain ⟨V,r,op,hx,hr,v,h0,_⟩ := s
  obtain ⟨U,R,openU,hx',_,u,_,_⟩ := t
  have hopen : IsOpen (region (x ∈ C) R) := by
    have H : region (x ∈ C) R = {z : R3 | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < R^2} := by
      ext z; simp [region,hc]
    rw [H]
    exact isOpen_lt (by fun_prop) continuous_const
  let g : region (x ∈ B) r → X := Subtype.val ∘ v.symm
  have hg : IsOpenEmbedding g := op.isOpenEmbedding_subtypeVal.comp v.symm.isOpenEmbedding
  let W := g ⁻¹' U
  have hw : IsOpen W := by
    exact openU.preimage hg.continuous
  have hmap : MapsTo g W U := fun _ hz => hz
  have hz : v ⟨x,hx⟩ ∈ W := by change (v.symm (v ⟨x,hx⟩)).val ∈ U; rw [v.symm_apply_apply]; exact hx'
  exact half_no_open h hr _ h0 W (hw.mem_nhds hz) _ (hopen.isOpenEmbedding_subtypeVal.comp
    (u.isOpenEmbedding.comp (hg.restrict hmap hw)))

theorem boundary_homeomorph (e : X ≃ₜ Y) (s : ∀ a, LocalHalfSpace B a)
    (t : ∀ b, LocalHalfSpace D b) (a : X) : e a ∈ D ↔ a ∈ B := by
  have u : LocalHalfSpace (e ⁻¹' D) a :=
    Review.chart_pull e (fun _ => Iff.rfl) a (t _)
  exact ⟨u.unique (s a),(s a).unique u⟩

end CFMPA.Sharp

namespace CFMPA.Complexity
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Kernel
variable {T U : Type} {P : Pairing T} {Q : Pairing U}

theorem same_iff_homeomorphism
    (hp : ∀ x, Sharp.LocalHalfSpace (boundary (standard_compatible P)) x)
    (hq : ∀ x, Sharp.LocalHalfSpace (boundary (standard_compatible Q)) x) :
    Same P Q ↔ Nonempty (FixedCore Q ≃ₜ FixedCore P) :=
  ⟨fun h => ⟨h.choose⟩,fun ⟨e⟩ => ⟨e,Sharp.boundary_homeomorph e hq hp⟩⟩

end CFMPA.Complexity
