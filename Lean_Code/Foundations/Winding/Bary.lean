import Lean_Code.Foundations.Winding.Sweep
import Lean_Code.Foundations.Winding.SectorCone
import Lean_Code.Foundations.Winding.Support

namespace CFMP7.Winding.Sweep
open Ball Spec Matrix Finset
open scoped Topology Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {p : V → V3} {t : Tet V}

def rows (p : V → V3) (t : Tet V) : Mat4 := Matrix.of fun i => normal (p (t i))

theorem rows_det (p : V → V3) (t : Tet V) : (rows p t).det = A p t := by
  have he : rows p t = Matrix.of ![normal (p (t 0)), normal (p (t 1)),
      normal (p (t 2)), normal (p (t 3))] := by
    ext i j
    fin_cases i <;> rfl
  rw [he]; rfl

def bary (p : V → V3) (t : Tet V) : V4 →ₗ[ℝ] V4 where
  toFun w := w ᵥ* (rows p t)⁻¹
  map_add' _ _ := add_vecMul _ _ _
  map_smul' _ _ := smul_vecMul _ _ _

theorem bary_cont (p : V → V3) (t : Tet V) (i : Fin 4) :
    Continuous (fun w => bary p t w i) := by
  change Continuous (fun w : V4 => ∑ j, w j * (rows p t)⁻¹ j i)
  fun_prop

theorem bary_row (h : 0 < A p t) (i : Fin 4) :
    bary p t (normal (p (t i))) = Pi.single i 1 := by
  have he : normal (p (t i)) = Pi.single i 1 ᵥ* rows p t := by
    rw [single_vecMul,one_smul]; rfl
  rw [he]
  change Pi.single i 1 ᵥ* rows p t ᵥ* (rows p t)⁻¹ = _
  rw [vecMul_vecMul, mul_nonsing_inv _ (by rw [rows_det]; exact isUnit_iff_ne_zero.mpr h.ne'),
    vecMul_one]

theorem reconstruct (h : 0 < A p t) (w : V4) :
    ∑ i, bary p t w i • normal (p (t i)) = w := by
  change (∑ i, bary p t w i • rows p t i) = _
  rw [← vecMul_eq_sum]
  change w ᵥ* (rows p t)⁻¹ ᵥ* rows p t = _
  rw [vecMul_vecMul, nonsing_inv_mul _ (by rw [rows_det]; exact isUnit_iff_ne_zero.mpr h.ne'),
    vecMul_one]

theorem bary_positive (h : 0 < A p t) {w : V4} (hw : w ∈ OpenCone p t) :
    ∀ i, 0 < bary p t w i := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩ := hw
  intro i
  simp only [map_add,map_smul,bary_row h]
  fin_cases i <;> simp [ha,hb,hc,hd]

abbrev Blocks (D : Ball.Complex V) := ↥D.blocks
def co (p : V → V3) (D : Ball.Complex V) (w : V4) (t : Blocks D) := bary p t.val w

theorem generic_point (ha : ∀ t ∈ D.blocks, 0 < A p t)
    (d : Blocks D → Fin 4 → ℝ) (s t : Blocks D) {w : V4}
    (hs : w ∈ OpenCone p s.val) (ht : w ∈ OpenCone p t.val) :
    ∃ v, inside (co p D v) d 0 s ∧ inside (co p D v) d 0 t ∧ Good (co p D v) d := by
  let I := {e : Blocks D × Fin 4 × Fin 4 // d e.1 e.2.1 < 0 ∧ e.2.2 ≠ e.2.1}
  let F (e : I) (v : V4) :=
    co p D v e.val.1 e.val.2.2 * d e.val.1 e.val.2.1 -
      co p D v e.val.1 e.val.2.1 * d e.val.1 e.val.2.2
  have hf (e : I) : Continuous (F e) :=
    ((bary_cont _ _ _).mul continuous_const).sub ((bary_cont _ _ _).mul continuous_const)
  have hopen (u : Blocks D) : IsOpen {v | ∀ i, 0 < co p D v u i} := by
    simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (bary_cont _ _ _)
  let U := {v | ∀ i, 0 < co p D v s i} ∩ {v | ∀ i, 0 < co p D v t i}
  have aux (S : Finset I) : ∃ v ∈ U, ∀ e ∈ S, F e v ≠ 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨w,⟨bary_positive (ha _ s.property) hs,bary_positive (ha _ t.property) ht⟩,
        by simp⟩
    | @insert e S _ ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      by_cases h : F e v ≠ 0
      · exact ⟨v,hv,by simpa [h] using hv'⟩
      push Not at h
      let g (r : ℝ) := v + r • normal (p (e.val.1.val e.val.2.2))
      have cg : Continuous g := by unfold g; fun_prop
      have g0 : g 0 = v := by simp [g]
      have hU : ∀ᶠ r in 𝓝[>] (0:ℝ), g r ∈ U :=
        cg.continuousWithinAt (((hopen s).inter (hopen t)).mem_nhds (g0.symm ▸ hv))
      have hS : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b ∈ S, F b (g r) ≠ 0 := by
        have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ b : ↥S, F b.val (g r) ≠ 0 := by
          apply Filter.eventually_all.mpr
          intro b
          exact ((hf b.val).comp cg).continuousWithinAt
            (isOpen_compl_singleton.mem_nhds (show F b.val (g 0) ≠ 0 by rw [g0]; exact hv' _ b.2))
        exact hh.mono fun r hr b hb => hr ⟨b,hb⟩
      obtain ⟨r,hr,hrU,hrS⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from
        self_mem_nhdsWithin).and (hU.and hS)).exists
      refine ⟨g r,hrU,?_⟩
      rw [Finset.forall_mem_insert]
      refine ⟨?_,hrS⟩
      have he := e.property
      simp only [F,co,g,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
        bary_row (ha _ e.val.1.property),Pi.single_apply,ite_true,if_neg he.2.symm,
        smul_eq_mul] at h ⊢
      linarith only [h,mul_neg_of_pos_of_neg hr he.1]
  obtain ⟨v,hv,hc⟩ := aux Finset.univ
  refine ⟨v,fun i => by simpa [val] using hv.1 i,fun i => by simpa [val] using hv.2 i,?_⟩
  intro u i hi j hj
  exact sub_ne_zero.mp (hc ⟨(u,i,j),hi,hj⟩ (mem_univ _))

theorem terminal_face (hp : Representative D p) (ha : ∀ t ∈ D.blocks, 0 < A p t)
    {x y z : V} (hf : outer D x y z) :
    Terminal (co p D (normal (p x) + normal (p y) + normal (p z))) := by
  let n (u) := normal (p u)
  let q := n x + n y + n z
  obtain ⟨L,hx,hy,hz,hpos⟩ := outer_support hp hf (M:=1) Matrix.det_one
  simp only [Matrix.one_mulVec] at hx hy hz hpos
  have hL (w) : 0 ≤ L (n w) := by
    by_cases h : w = x
    · subst w; exact hx.ge
    by_cases h' : w = y
    · subst w; exact hy.ge
    by_cases h'' : w = z
    · subst w; exact hz.ge
    exact (hpos _ h h' h'').le
  obtain ⟨t,⟨ht,⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨k,hk⟩⟩,uniq⟩ := hf.2
  have aux (s : Blocks D) (hs : ∀ l, 0 ≤ bary p s.val q l) : s.val = t := by
    have hc := reconstruct (ha _ s.property) q
    have he := congrArg L hc
    simp only [map_sum,map_smul,smul_eq_mul] at he
    rw [show L q = 0 by unfold q n; rw [map_add,map_add,hx,hy,hz]; ring] at he
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l (_ : l ∈ univ) => mul_nonneg (hs l) (hL (s.val l)))).mp he
    have subset (l) (hl : bary p s.val q l ≠ 0) : s.val l ∈ Set.range t := by
      by_contra hn
      have hh := (mul_eq_zero.mp (hz' l (mem_univ _))).resolve_left hl
      exact (hpos _ (fun h => hn ⟨i,hi.trans h.symm⟩) (fun h => hn ⟨j,hj.trans h.symm⟩)
        (fun h => hn ⟨k,hk.trans h.symm⟩)).ne' hh
    have mem (a : Fin 4) (ha' : 0 < bary p t q a) : t a ∈ Set.range s.val := by
      by_contra hn
      have hzero : bary p t q a = 0 := by
        have hbc := congrArg (bary p t) hc
        rw [← hbc,map_sum,Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro l _
        rw [map_smul,Pi.smul_apply,smul_eq_mul]
        by_cases hl : bary p s.val q l = 0
        · rw [hl,zero_mul]
        obtain ⟨b,hb⟩ := subset l hl
        have hab : a ≠ b := fun h => hn ⟨l,hb.symm.trans (congrArg t h.symm)⟩
        rw [← hb,bary_row (ha t ht),Pi.single_eq_of_ne hab,mul_zero]
      exact ha'.ne' hzero
    have hq : bary p t q = Pi.single i 1 + Pi.single j 1 + Pi.single k 1 := by
      unfold q n
      rw [← hi,← hj,← hk,map_add,map_add,bary_row (ha _ ht),bary_row (ha _ ht),bary_row (ha _ ht)]
    apply uniq
    refine ⟨s.property,⟨hi ▸ mem i ?_,hj ▸ mem j ?_⟩,hk ▸ mem k ?_⟩ <;>
      rw [hq] <;> simp [Pi.single_apply] <;> split_ifs <;> norm_num
  intro u s hu hs
  exact Subtype.ext ((aux u hu).trans (aux s hs).symm)

theorem reconstruct_perm (h : 0 < A p t) (w : V4) (σ : Equiv.Perm (Fin 4)) :
    w = bary p t w (σ 0) • normal (p (t (σ 0))) +
      (bary p t w (σ 1) • normal (p (t (σ 1))) +
      (bary p t w (σ 2) • normal (p (t (σ 2))) +
        bary p t w (σ 3) • normal (p (t (σ 3))))) := by
  have he := (Equiv.sum_comp σ (fun i => bary p t w i • normal (p (t i)))).trans
    (reconstruct h w)
  simpa [Fin.sum_univ_succ] using he.symm

theorem scalar_face (h : 0 < A p t) (w : V4) (σ : Equiv.Perm (Fin 4))
    (L : V4 →ₗ[ℝ] ℝ) (hx : L (normal (p (t (σ 0)))) = 0)
    (hy : L (normal (p (t (σ 1)))) = 0) (hz : L (normal (p (t (σ 2)))) = 0) :
    L w = bary p t w (σ 3) * L (normal (p (t (σ 3)))) := by
  have he := congrArg L (reconstruct_perm h w σ)
  simpa [map_add,map_smul,hx,hy,hz] using he

theorem signed_det (p : V → V3) (t : Tet V) (σ : Equiv.Perm (Fin 4)) :
    det4 (normal (p (t (σ 0)))) (normal (p (t (σ 1))))
      (normal (p (t (σ 2)))) (normal (p (t (σ 3)))) =
      Equiv.Perm.sign σ * A p t := by
  have he := Matrix.det_permute σ (rows p t)
  rw [rows_det] at he
  have hm : (rows p t).submatrix σ id = Matrix.of ![normal (p (t (σ 0))),
      normal (p (t (σ 1))),normal (p (t (σ 2))),normal (p (t (σ 3)))] := by
    ext i j
    fin_cases i <;> rfl
  rw [hm] at he
  exact he

end
end CFMP7.Winding.Sweep

