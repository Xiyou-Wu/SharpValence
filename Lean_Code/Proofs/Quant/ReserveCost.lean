import Lean_Code.Proofs.Quant.Reserve

/-! The two skipped disks together consume at most 1.23 units of
logarithmic area, independently of the size of the opposite edge. -/
noncomputable section
namespace CFMPA.Quant
open CFMP7 CFMP7.Flow CFMP7.Ball CFMP7.Annulus Finset Real
open scoped Classical
variable {V : Type} [DecidableEq V] {D : Ball.Complex V}

theorem reserve_cost {μ : V → ℝ} {vs : List V} {start : Finset V} {H : ℝ}
    (hs : start.card = 5) (hw : ∀ i ∈ start, μ i = 1/5)
    (tr : Trace μ (Star.seedList 5) vs)
    (hn : vs.Nodup) (hj : Disjoint start vs.toFinset) (w : V → ℝ)
    (hr : H ≤ ∑ i ∈ start ∪ vs.toFinset, μ i * w i) :
    H ≤ (∑ i ∈ start ∪ vs.toFinset, Annulus.B (w i)) + 1.23 := by
  obtain ⟨hcost,hbound⟩ := trace_cost (d:=5) le_rfl tr
  norm_num at hcost hbound
  have one (t : ℝ) (ht : t < 1) (s : Finset V) (hc : ∀ i ∈ s, 0 ≤ μ i ∧ 2 * μ i ≤ t) :
      (∑ i ∈ s, μ i * w i) ≤ (∑ i ∈ s, Annulus.B (w i)) + 2*LengthBudget.C t*(∑ i ∈ s, μ i^2) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := LengthBudget.radial_one (q:=μ i/2) (w i/2)
      (div_nonneg (hc i hi).1 (by norm_num)) (by linarith only [(hc i hi).2]) ht
    change _ ≤ charge (w i/2) + _
    linarith only [h]
  have h1 := one 0.4 (by norm_num) start (by
    intro i hi
    rw [hw i hi]
    norm_num)
  have h2 := one 0.136 (by norm_num) vs.toFinset (by
    intro i hi
    obtain ⟨hl,hu⟩ := hbound i (List.mem_toFinset.mp hi)
    exact ⟨hl.le, by linarith only [hu]⟩)
  have he : ∑ i ∈ start, μ i ^ 2 = 1/5 := by
    calc
      _ = ∑ _i ∈ start, (1/5:ℝ)^2 := Finset.sum_congr rfl fun i hi => by rw [hw i hi]
      _ = _ := by norm_num [hs]
  rw [sum_union hj] at hr ⊢
  rw [he] at h1
  rw [List.sum_toFinset (fun i => μ i ^ 2) hn] at h2
  norm_num [LengthBudget.C] at h1 h2
  linarith only [h1,h2,hr,hcost]

theorem reserved_total {v : Tet V} {a : V → Spec.V4}
    (h : Star.Reserved D (v 0) (v 1) (v 2) (v 3)) (inj : Function.Injective v)
    (C : Annulus.Chart D v a) :
    Annulus.B (rayWidth a (v 2)) + Annulus.B (rayWidth a (v 3)) ≤ 1.23 := by
  obtain ⟨F,start,vs,hw,hm,hs,hi,tr,nodup,hd,he,hf,h2,h3⟩ := h
  have ha := chart_charge C (insert (v 2) (insert (v 3) (start ∪ vs.toFinset)))
  rw [sum_insert (by simp [inj.ne (show (2:Fin 4) ≠ 3 by decide),h2]),sum_insert h3] at ha
  have hr : C.H ≤ ∑ i ∈ start ∪ vs.toFinset, through F.mid F.w i * rayWidth a i := by
    refine single_projection hw hm ?_
    intro k hk
    have hs' := radial_chain _ _ C.radial (hf k hk)
    rw [C.left_width,C.right_width] at hs'
    have h0 : C.middle (v 0) = 0 := by simp [Annulus.Chart.middle]
    have h1 : C.middle (v 1) = C.H := by simp [Annulus.Chart.middle,inj.ne (show (1:Fin 4) ≠ 0 by decide)]
    rw [h0,h1,zero_sub,abs_neg,abs_of_pos C.pos, cost_on_support _ _ (start ∪ vs.toFinset)
      (fun i hi => by rw [he]; exact (mem_support _ _ _).mpr ⟨k,hk,hi⟩)] at hs'
    simpa using hs'
  linarith only [ha,reserve_cost hs hi tr nodup hd _ hr]

end CFMPA.Quant
