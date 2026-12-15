import Lean_Code.Proofs.Family.ConeCoords
import Lean_Code.Proofs.Sharp.FanFacts
import Lean_Code.Proofs.Sharp.Tangent

/-! R2 Lemma 7.2. At an interior point of a geodesic edge, membership
away from the frontier is decided by one oriented area determinant. -/
noncomputable section
namespace CFMPA.Dir.Sector
open CFMPA.HalfPlane Real Set Filter Topology

def orient (x y z : H) := det (liftK y-liftK x) (liftK z-liftK x)

theorem det_scale (a b : ℝ) (u v : XY) :
    det (a • u) (b • v) = a*b*det u v := by simp [det]; ring

theorem orient_radial (x y z : H) :
    orient x y z = (2*x.val.2*y.val.2*z.val.2)*det (radial x y) (radial x z) := by
  rw [orient,← raw_delta x,← raw_delta x,raw_radial,raw_radial]
  simp [dK,det]
  ring

theorem det_frame (A : XY →ₗ[ℝ] XY) (u v : XY) :
    det (A u) (A v) = LinearMap.det A * det u v := by
  have he (x : XY) : x = x.1 • ((1,0) : XY) + x.2 • ((0,1) : XY) := by ext <;> simp
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  conv_lhs => rw [he u,he v,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp [LinearMap.toMatrix_apply,Module.Basis.coe_finTwoProd_repr,det]
  ring

theorem orient_move {Γ : Type} [Group Γ] [MulAction Γ H] (act : Action Γ)
    (γ : Γ) (x y z : H) (h : 0 < (frame γ x).det) (r : ℝ) :
    0 < r * orient (γ • x) (γ • y) (γ • z) ↔ 0 < r * orient x y z := by
  rw [orient_radial,orient_radial,← frame_radial act,← frame_radial act,det_frame]
  have hm (x y z : H) : 0 < 2*x.val.2*y.val.2*z.val.2 := by
    have := x.property; have := y.property; have := z.property; positivity
  rw [← mul_assoc, mul_right_comm, mul_pos_iff_of_pos_right (hm _ _ _),
      mul_left_comm, mul_pos_iff_of_pos_left h,
      ← mul_assoc, mul_right_comm, mul_pos_iff_of_pos_right (hm _ _ _)]

private theorem side_strict (o x y z : XY) (r : ℝ) (hd : 0 < r * det (x-o) (y-o))
    (hz : z ∈ interior (fan o x y)) : 0 < r * det (x-o) (z-o) := by
  let l : Form := ⟨r*(x-o).2,-r*(x-o).1, r*det (x-o) o⟩
  have he (w : XY) : l w = -(r*det (x-o) (w-o)) := by
    simp [l,Form.eval,det]
    ring
  have sub : fan o x y ⊆ {w | l w ≤ 0} := by
    intro w hw
    obtain ⟨a,b,ha,hb,hab,heq⟩ := (fan_mem _ _ _ _).mp hw
    rw [mem_setOf_eq,he,heq,neg_nonpos]
    convert mul_nonneg hb hd.le using 1
    simp [det];ring
  have H := interior_strict (l:=l) (o:=y) (by rw [he]; exact neg_neg_of_pos hd)
    (interior_mono sub hz)
  rwa [he,neg_neg_iff_pos] at H

private theorem fan_near (o x y z : XY) (r : ℝ) (hd : 0 < r * det (x-o) (y-o))
    (hz : z ∈ openSegment ℝ o x) :
    ∀ᶠ w in 𝓝 z, 0 ≤ r * det (x-o) (w-o) → w ∈ fan o x y := by
  have hn : det (x-o) (y-o) ≠ 0 := right_ne_zero_of_mul hd.ne'
  let a (w : XY) := det (w-o) (y-o) / det (x-o) (y-o)
  let b (w : XY) := det (x-o) (w-o) / det (x-o) (y-o)
  have he (w : XY) : w-o = a w • (x-o) + b w • (y-o) := by
    simp only [a,b,det] at hn ⊢
    ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff hn] <;> ring
  obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
  have hz : s • o + t • x - o = t • (x-o) := by
    rw [show s = 1-t by linarith]; module
  have ha : a (s • o + t • x) = t := by
    unfold a
    rw [hz,div_eq_iff hn]
    simp [det];ring
  have hb : b (s • o + t • x) = 0 := by
    unfold b
    rw [hz,div_eq_iff hn]
    simp [det];ring
  have ca : Continuous a := by unfold a det; fun_prop
  have cb : Continuous b := by unfold b det; fun_prop
  filter_upwards [ca.continuousAt.eventually (lt_mem_nhds (ha.symm ▸ ht)),
    (ca.add cb).continuousAt.eventually (gt_mem_nhds
      (show a (s • o + t • x) + b (s • o + t • x) < 1 by linarith))] with w hw hw'
  intro hp
  refine (fan_mem _ _ _ _).mpr ⟨a w,b w,le_of_lt hw,?_,le_of_lt hw',he w⟩
  unfold b
  rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul hd.ne')]
  exact div_nonneg hp hd.le

theorem side_germ (t : Triangle) (x y z w : H) (r : ℝ)
    (h : t.points = {q | 0 < q.2 ∧ K q ∈ fan (liftK x) (liftK y) (liftK z)})
    (hd : 0 < r * orient x y z) (hw : liftK w ∈ openSegment ℝ (liftK x) (liftK y)) :
    ∀ᶠ u in 𝓝 w, u.val ∉ frontier t.points →
      (u.val ∈ t.points ↔ 0 < r * orient x y u) ∧ r * orient x y u ≠ 0 := by
  filter_upwards [(liftK_continuous.tendsto w).eventually (fan_near _ _ _ _ r hd hw)] with u hu
  intro hn
  have H (hm : u.val ∈ t.points) : 0 < r * orient x y u := by
    have hi : u.val ∈ interior t.points := by
      by_contra he
      exact hn ⟨subset_closure hm,he⟩
    rw [h] at hi
    exact side_strict _ _ _ _ r hd (K_interior u.property _ hi)
  have G (hp : 0 ≤ r * orient x y u) : u.val ∈ t.points := by
    rw [h]
    exact ⟨u.property,hu hp⟩
  exact ⟨⟨H,fun hp => G hp.le⟩,fun e => (H (G e.ge)).ne' e⟩

end CFMPA.Dir.Sector
