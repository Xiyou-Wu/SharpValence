import Lean_Code.Proofs.Sharp.Bisectors
import Lean_Code.Proofs.Hessian.DirPoly
import Lean_Code.Proofs.Descent.DirPair

/-! R2 Lemma 7.2. Incidences in the star cut of the Dirichlet region. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology
open scoped Classical

theorem affine_eval (L : Form) (x y : XY) (a b : ℝ) (he : a + b = 1) :
    L (a • x + b • y) = a * L x + b * L y := by
  simp only [Form.eval,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination -L.c * he

theorem fan_tie {o x y z : XY} {l m : Form} (ho : m o < 0)
    (hx : m x ≤ 0) (hy : m y ≤ 0) (hl : l x = 0) (hr : l y = 0)
    (hz : z ∈ fan o x y) (hm : m z = 0) : l z = 0 := by
  let S := {u | m u ≤ 0 ∧ (m u = 0 → l u = 0)}
  have hc : Convex ℝ S := by
    rintro u ⟨hu,heu⟩ v ⟨hv,hev⟩ a b ha hb he
    change m _ ≤ 0 ∧ (m _ = 0 → l _ = 0)
    rw [affine_eval _ _ _ a b he,affine_eval _ _ _ a b he]
    have h1 := mul_nonpos_of_nonneg_of_nonpos ha hu
    have h2 := mul_nonpos_of_nonneg_of_nonpos hb hv
    refine ⟨add_nonpos h1 h2,fun e => ?_⟩
    have h3 : a * l u = 0 := mul_eq_zero.mpr ((mul_eq_zero.mp
      (show a*m u = 0 by linarith)).imp id heu)
    have h4 : b * l v = 0 := mul_eq_zero.mpr ((mul_eq_zero.mp
      (show b*m v = 0 by linarith)).imp id hev)
    rw [h3,h4,add_zero]
  have hs : ({o,x,y} : Set XY) ⊆ S := by
    rintro u (rfl|rfl|h)
    · exact ⟨ho.le,fun h => (ho.ne h).elim⟩
    · exact ⟨hx,fun _ => hl⟩
    · exact (show u = y from h).symm ▸ (show y ∈ S from ⟨hy,fun _ => hr⟩)
  exact (show z ∈ S from convexHull_min hs hc hz).2 hm

theorem interior_strict {o z : XY} {l : Form} (ho : l o < 0)
    (hz : z ∈ interior {x | l x ≤ 0}) : l z < 0 := by
  refine lt_of_le_of_ne (show z ∈ {x | l x ≤ 0} from interior_subset hz) ?_
  intro eq
  have H : Continuous (fun t : ℝ => (1+t) • z + (-t) • o) := by fun_prop
  have he := H.continuousAt (x := 0)
    (show {x | l x ≤ 0} ∈ 𝓝 ((1+(0:ℝ)) • z + (-(0:ℝ)) • o) by
      simpa using mem_interior_iff_mem_nhds.mp hz)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), l ((1+t) • z + (-t) • o) ≤ 0 :=
    mem_nhdsWithin_of_mem_nhds he
  obtain ⟨t,ht,hp⟩ := (hh.and self_mem_nhdsWithin).exists
  change l ((1+t) • z + (-t) • o) ≤ 0 at ht
  rw [affine_eval _ _ _ _ _ (by ring),eq,mul_zero,zero_add] at ht
  exact (mul_pos_of_neg_of_neg (neg_neg_of_pos (show 0 < t from hp)) ho).not_ge ht

theorem K_interior {z : XY} (hz : 0 < z.2) (S : Set XY)
    (h : z ∈ interior {x | 0 < x.2 ∧ K x ∈ S}) : K z ∈ interior S := by
  let R (x : XY) : XY := (x.1,√(x.2-x.1^2))
  have hr : Continuous R := by unfold R; fun_prop
  have he : R (K z) = z := by simp [K,R,sqrt_sq hz.le]
  have H : R ⁻¹' {x | 0 < x.2 ∧ K x ∈ S} ∈ 𝓝 (K z) :=
    hr.continuousAt (by rw [he]; exact mem_interior_iff_mem_nhds.mp h)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [H, parabolic_open.mem_nhds (liftK_mem ⟨z,hz⟩)] with x hx h'
  have he' : K (R x) = x := by
    have hp : x.1^2 < x.2 := h'
    simp [K,R,sq_sqrt (sub_nonneg.mpr hp.le)]
  exact he' ▸ hx.2

end CFMPA.Dir
