import Lean_Code.Proofs.Local.SegmentSide

/-! R2 Lemma 7.2. Radial projection to an active edge. Among the
constraints first met by a ray, choose one of largest transverse derivative.
This same constraint is first on a nearby ray and hence has a nontrivial face. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set Filter Topology
open scoped Classical

variable {I : Type} (L : I → Form) (o : XY) (ho : ∀ i, L i o < 0)
  (hc : IsCompact (poly L))

def rayScore (i : I) (v : XY) : ℝ := ((L i).a*v.1 + (L i).b*v.2) / (-L i o)

theorem score_mix (i : I) (u v : XY) (a b : ℝ) :
    rayScore L o i (a • u + b • v) = a * rayScore L o i u + b * rayScore L o i v := by
  simp [rayScore]; ring

theorem score_add (i : I) (u v : XY) (t : ℝ) :
    rayScore L o i (u + t • v) = rayScore L o i u + t * rayScore L o i v := by
  simpa using score_mix L o i u v 1 t

theorem score_mul (i : I) (v : XY) (t : ℝ) :
    rayScore L o i (t • v) = t * rayScore L o i v := by
  simpa using score_mix L o i v v t 0

include ho in
theorem score_le (i : I) (x : XY) : rayScore L o i (x-o) ≤ 1 ↔ L i x ≤ 0 := by
  rw [rayScore, div_le_iff₀ (neg_pos.mpr (ho i))]
  simp only [Form.eval,Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro H <;> linarith

include ho in
theorem score_eq (i : I) (x : XY) : rayScore L o i (x-o) = 1 ↔ L i x = 0 := by
  rw [rayScore, div_eq_iff (neg_pos.mpr (ho i)).ne']
  simp only [Form.eval,Prod.fst_sub,Prod.snd_sub]
  constructor <;> intro H <;> linarith

include ho hc in
private theorem score_pos (v : XY) (hv : v ≠ 0) : ∃ i, 0 < rayScore L o i v := by
  by_contra! h
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (f := fun x => x-o) (by fun_prop)
  have hc' : 0 ≤ C := (norm_nonneg _).trans (hC o fun i => (ho i).le)
  have hp := norm_pos_iff.mpr hv
  let t := (C+1) / ‖v‖
  have ht : 0 < t := by unfold t; positivity
  have H := hC (o + t • v) fun i => by
    rw [← score_le L o ho, add_sub_cancel_left, score_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (h i)).trans zero_le_one
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,
    show t * ‖v‖ = C+1 from div_mul_cancel₀ _ hp.ne'] at H
  linarith

include ho in
theorem project_side (i : I) (v : XY) (hp : 0 < rayScore L o i v)
    (hm : ∀ j, rayScore L o j v ≤ rayScore L o i v) :
    o + (rayScore L o i v)⁻¹ • v ∈ side L i := by
  constructor
  · intro j
    rw [← score_le L o ho, add_sub_cancel_left, score_mul]
    exact (mul_le_mul_of_nonneg_left (hm j) (inv_pos.mpr hp).le).trans_eq (inv_mul_cancel₀ hp.ne')
  rw [← score_eq L o ho, add_sub_cancel_left, score_mul, inv_mul_cancel₀ hp.ne']

private theorem rotated_ne (v : XY) (hv : v ≠ 0) (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    o + a • v ≠ o + b • (v + t • (-v.2,v.1)) := by
  intro he
  have H := add_left_cancel he
  have X := congrArg Prod.fst H
  have Y := congrArg Prod.snd H
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at X Y
  have hz : v.1^2 + v.2^2 ≠ 0 := by
    intro h
    exact hv (Prod.ext (by change v.1 = 0; nlinarith [sq_nonneg v.2])
      (by change v.2 = 0; nlinarith [sq_nonneg v.1]))
  apply mul_ne_zero (mul_pos hb ht).ne' hz
  linear_combination v.2 * X - v.1 * Y

variable [Fintype I]

include ho hc in
theorem active_max (v : XY) (hv : v ≠ 0) :
    ∃ i, active L i ∧ 0 < rayScore L o i v ∧ ∀ j, rayScore L o j v ≤ rayScore L o i v := by
  obtain ⟨k,hk⟩ := score_pos L o ho hc v hv
  let w : XY := (-v.2,v.1)
  let r (i : I) := rayScore L o i v
  let s (i : I) := rayScore L o i w
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image r ⟨k,Finset.mem_univ _⟩
  let S := Finset.univ.filter (fun j => r j = r a)
  obtain ⟨i,hi,hm⟩ := S.exists_max_image s ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hi' : r i = r a := (Finset.mem_filter.mp hi).2
  have hm' (j : I) : r j ≤ r i := (ha j (Finset.mem_univ j)).trans_eq hi'.symm
  have hp : 0 < r i := hk.trans_le (hm' k)
  refine ⟨i,?_,hp,hm'⟩
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < r i + t * s i :=
    (continuousAt_const.eventually_lt (show ContinuousAt (fun t : ℝ => r i + t * s i) 0 by fun_prop)
      (by simpa using hp)).filter_mono nhdsWithin_le_nhds
  have hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j, r j + t * s j ≤ r i + t * s i := by
    rw [eventually_all]
    intro j
    rcases (hm' j).eq_or_lt with h | h
    · have hsj := hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans hi'⟩)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_le_add h.le (mul_le_mul_of_nonneg_left hsj (le_of_lt (show 0 < t from ht)))
    have hh := (show ContinuousAt (fun t : ℝ => r j + t * s j) 0 by fun_prop).eventually_lt
      (show ContinuousAt (fun t : ℝ => r i + t * s i) 0 by fun_prop) (by simpa using h)
    exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ ht => ht.le
  obtain ⟨t,ht,htp,htm⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin) (hpos.and hmax)).exists
  have hp' : 0 < rayScore L o i (v+t • w) := by rwa [score_add]
  have hm'' (j : I) : rayScore L o j (v+t • w) ≤ rayScore L o i (v+t • w) := by
    rw [score_add,score_add]; exact htm j
  exact ⟨_,project_side L o ho i v hp hm',_,project_side L o ho i (v+t • w) hp' hm'',
    rotated_ne o v hv _ _ t (inv_pos.mpr hp') ht⟩

end CFMPA.Dir
