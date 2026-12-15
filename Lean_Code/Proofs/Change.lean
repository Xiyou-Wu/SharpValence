import Lean_Code.Proofs.Global.Potential
import Lean_Code.Proofs.Sharp.Opposite

/-! R2 §11. Vary both distinguished edges together, so only the endpoint
case a = b of the comparison of the two clipped angles is needed. -/
noncomputable section
namespace CFMPA.Change
open CFMP7 CFMP7.Cell CFMPA.Global Real Set

def gap (b s v : ℝ) :=
  cov b ![s,v,v,v,v,s] - cov b ![s,s,v,v,v,v]

private theorem pos_a {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    ∀ i, 0 < (![s,s,v,v,v,v] : Six) i := by
  intro i
  fin_cases i <;> first | exact hs | exact hv
private theorem pos_o {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    ∀ i, 0 < (![s,v,v,v,v,s] : Six) i := by
  intro i
  fin_cases i <;> first | exact hs | exact hv

theorem derivative (b : ℝ) {s v : ℝ} (hs : 0 < s) (hv : 0 < v) :
    HasDerivAt (fun t => gap b t v)
      (2*(Gram.angle (cosh s) (cosh v) (cosh v) (cosh v) (cosh v) (cosh s) -
          Gram.angle (cosh s) (cosh s) (cosh v) (cosh v) (cosh v) (cosh v))) s := by
  have ha : HasDerivAt (fun t : ℝ => (![t,t,v,v,v,v] : Six)) ![1,1,0,0,0,0] s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> first | exact hasDerivAt_id' s | exact hasDerivAt_const s v
  have ho : HasDerivAt (fun t : ℝ => (![t,v,v,v,v,t] : Six)) ![1,0,0,0,0,1] s := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i <;> first | exact hasDerivAt_id' s | exact hasDerivAt_const s v
  have hd := ((cov_deriv b _ (pos_o hs hv)).comp_hasDerivAt s ho).fun_sub
    ((cov_deriv b _ (pos_a hs hv)).comp_hasDerivAt s ha)
  convert hd using 1
  rw [angleForm_apply,angleForm_apply]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Matrix.cons_val_zero,Matrix.cons_val_succ,one_mul,zero_mul,add_zero,zero_add]
  let a := cosh s
  let u := cosh v
  change _ = (Gram.angle a u u u u a + Gram.angle a u u u u a) -
    (Gram.angle a a u u u u + Gram.angle a u a u u u)
  rw [Gram.angle_swap_opp a a u u u u]
  dsimp [a,u]
  ring

theorem slope_pos (b : ℝ) {s v : ℝ} (hv : 0 < v) (hs : v < s) :
    0 < deriv (fun t => gap b t v) s := by
  rw [(derivative b (hv.trans hs) hv).deriv]
  exact mul_pos two_pos (sub_pos.mpr (Sharp.opposite_angle
    (one_lt_cosh.mpr (hv.trans hs).ne') (one_lt_cosh.mpr hv.ne')
    (cosh_strictMonoOn hv.le (hv.trans hs).le hs) le_rfl))

theorem positive (b : ℝ) {s v : ℝ} (hv : 0 < v) (hs : v < s) :
    0 < gap b s v := by
  have h : StrictMonoOn (fun t => gap b t v) (Ici v) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · intro t ht
      exact (derivative b (hv.trans_le ht) hv).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun _ ht => slope_pos b hv ht
  have hh := h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs
  simpa only [gap,sub_self] using hh

def objective (base : ℝ → ℝ → ℝ) (b j s v : ℝ) := base s v + j * gap b s v
def optimum (base : ℝ → ℝ → ℝ) (b j V : ℝ) : Prop :=
  ∃ s v, 0 < v ∧ v < s ∧ objective base b j s v = 2*V ∧
    ∀ x y, 0 < y → y < x → 2*V ≤ objective base b j x y

variable {base : ℝ → ℝ → ℝ} {b j k x y z : ℝ}

theorem increasing (hj : optimum base b j x) (hk : optimum base b k y)
    (hlt : j < k) : x < y := by
  obtain ⟨_,_,_,_,_,hm⟩ := hj
  obtain ⟨s,v,hv,hs,eq,_⟩ := hk
  have h := hm s v hv hs
  unfold objective at eq h
  linarith only [h,eq,mul_lt_mul_of_pos_right hlt (positive b hv hs)]

theorem concave (hj : optimum base b (j-k) x) (hm : optimum base b j y)
    (hn : optimum base b (j+k) z) (hk : 0 < k)
    (hdiff : ∀ s v, 0 < v → v < s → DifferentiableAt ℝ (fun t => base t v) s) : z-y < y-x := by
  obtain ⟨s,v,hv,hs,eq,h0⟩ := hm
  obtain ⟨_,_,_,_,_,h1⟩ := hj
  obtain ⟨_,_,_,_,_,h2⟩ := hn
  have hp := h1 s v hv hs
  have hq := h2 s v hv hs
  have hlt : 2*z < objective base b (j+k) s v := by
    refine hq.lt_of_ne ?_
    intro he
    have m1 : IsMinOn (fun t => objective base b j t v) (Ioi v) s :=
      fun t ht => eq.le.trans (h0 t v hv ht)
    have m2 : IsMinOn (fun t => objective base b (j+k) t v) (Ioi v) s :=
      fun t ht => he.ge.trans (h2 t v hv ht)
    have hd := (derivative b (hv.trans hs) hv).differentiableAt.hasDerivAt
    have hg := (hdiff s v hv hs).hasDerivAt
    have e1 := (m1.isLocalMin (Ioi_mem_nhds hs)).hasDerivAt_eq_zero (hg.add (hd.const_mul j))
    have e2 := (m2.isLocalMin (Ioi_mem_nhds hs)).hasDerivAt_eq_zero (hg.add (hd.const_mul (j+k)))
    linarith only [e1,e2,mul_pos hk (slope_pos b hv hs)]
  unfold objective at hp eq hlt
  linarith

end CFMPA.Change
