import Lean_Code.Proofs.Local.Lifting

/-! Compactification and inward directions of the developed chamber. -/
noncomputable section
namespace CFMPA.Chamber
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Real
open scoped Classical
variable {I : Type} {n : I → V4}

def K (n : I → V4) := closure (klein '' wallRegion n)
def flat (x : Space) : V4 := Fin.cons 1 x
def form (v : V4) (x : Space) := lorentz (flat x) v
def delta (x : Space) := √(1 - sqNorm x)
def raw (x : Space) := (delta x)⁻¹ • flat x

theorem klein_cont : Continuous klein := continuous_pi fun _ =>
  ((continuous_apply _).comp continuous_subtype_val).div
    ((continuous_apply _).comp continuous_subtype_val) fun x => x.property.2.ne'

theorem sq_cont : Continuous sqNorm := by unfold sqNorm; fun_prop
theorem delta_cont : Continuous delta := (continuous_const.sub sq_cont).sqrt

theorem flat_cont : Continuous flat := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero => simp [flat]; exact continuous_const
  | succ i => simp [flat]; exact continuous_apply _

theorem form_cont (v : V4) : Continuous (form v) := by
  have hc : Continuous (fun x => lorentz x v) := by unfold lorentz;fun_prop
  exact hc.comp flat_cont

theorem compact_K (n : I → V4) : IsCompact (K n) := by
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (-1 : Space)) (b := 1)) isClosed_closure
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨x,_,rfl⟩
  exact ⟨fun i => (abs_le.mp (klein_coord x i)).1,fun i => (abs_le.mp (klein_coord x i)).2⟩

theorem convex_K (n : I → V4) : Convex ℝ (K n) := (wall_convex n).closure

theorem flat_klein (x : H) : flat (klein x) = (x.val 0)⁻¹ • x.val := by
  ext i
  induction i using Fin.cases with
  | zero => simp [flat, x.property.2.ne']
  | succ i => simp [flat,klein,div_eq_inv_mul]

theorem form_klein (x : H) (v : V4) : form v (klein x) = (x.val 0)⁻¹ * lorentz x.val v := by
  rw [form,flat_klein,lorentz_scale]

theorem constraints {x : Space} (h : x ∈ K n) (i : I) : form (n i) x ≤ 0 := by
  refine closure_minimal (s := klein '' wallRegion n)
    (t := {x | form (n i) x ≤ 0}) ?_ (isClosed_le (form_cont _) continuous_const) h
  rintro _ ⟨p,hp,rfl⟩
  change form _ _ ≤ 0
  rw [form_klein]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr p.property.2).le (hp i)

theorem delta_pos {x : Space} (h : sqNorm x < 1) : 0 < delta x := sqrt_pos.mpr (sub_pos.mpr h)

theorem raw_cont {x : Space} (h : sqNorm x < 1) : ContinuousAt raw x :=
  (delta_cont.continuousAt.inv₀ (delta_pos h).ne').smul flat_cont.continuousAt

theorem raw_mem {x : Space} (h : sqNorm x < 1) :
    lorentz (raw x) (raw x) = -1 ∧ 0 < raw x 0 := by
  have heq (z : Space) : flat z = ![1,z 0,z 1,z 2] := by ext i; fin_cases i <;> rfl
  have he : lorentz (flat x) (flat x) = -(1 - sqNorm x) := by
    simp [lorentz,heq,sqNorm,Fin.sum_univ_succ];ring
  have hs : delta x ^ 2 = 1 - sqNorm x := sq_sqrt (sub_pos.mpr h).le
  have hd := delta_pos h
  constructor
  · rw [raw,lorentz_scale,lorentz_swap,lorentz_scale,he,← hs]
    field_simp
  · simpa [raw,flat] using (inv_pos.mpr hd)

def ray (x : Space) (h : sqNorm x < 1) : H := ⟨raw x,raw_mem h⟩

theorem klein_ray (x : Space) (h : sqNorm x < 1) : klein (ray x h) = x := by
  have hd := delta_pos h
  ext i
  simp [ray,raw,klein,flat]
  field_simp

theorem ray_mem {x : Space} (h : sqNorm x < 1)
    (hc : ∀ i, form (n i) x ≤ 0) : ray x h ∈ wallRegion n := by
  intro i
  change lorentz ((delta x)⁻¹ • flat x) (n i) ≤ 0
  rw [lorentz_scale]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (delta_pos h)).le (hc i)

theorem image_mem {x : Space} (h : x ∈ K n) (hs : sqNorm x < 1) :
    x ∈ klein '' wallRegion n := ⟨_,ray_mem hs (constraints h),klein_ray x hs⟩

theorem inactive (hn : WallNormals n) (x : wallRegion n) :
    ∀ᶠ y in 𝓝 (klein x.val), ∀ i, lorentz x.val.val (n i) < 0 → form (n i) y ≤ 0 := by
  let B := {i : I // lorentz x.val.val (n i) < 0}
  let m := fun i : B => n i.val
  have hi : x.val ∈ interior (wallRegion m) := wall_interior (n := m)
    (fun i => hn.1 i.val) (fun i j h => (hn.2 _ _ (Subtype.val_injective.ne h)).1)
    (fun i => i.property)
  obtain ⟨s,ho,hs⟩ := isOpen_induced_iff.mp
    (isOpen_interior : IsOpen (interior (wallRegion m)))
  have hx : raw (klein x.val) ∈ s := by
    have eq := klein_inj (klein_ray (klein x.val) (norm_less x.val))
    change (ray _ (norm_less x.val)).val ∈ s
    rw [eq]
    rwa [← hs] at hi
  filter_upwards [(raw_cont (norm_less x.val)).eventually (ho.eventually_mem hx),
    (sq_cont.tendsto _).eventually (gt_mem_nhds (norm_less x.val))] with y hy hy'
  have hu : ray y hy' ∈ interior (wallRegion m) := by rw [← hs];exact hy
  intro i h
  have he := interior_subset hu (⟨i,h⟩ : B)
  change lorentz ((delta y)⁻¹ • flat y) (n i) ≤ 0 at he
  rw [lorentz_scale] at he
  exact nonpos_of_mul_nonpos_right he (inv_pos.mpr (delta_pos hy'))

theorem forward (hn : WallNormals n) (x z : wallRegion n) {y : Space} (hy : y ∈ K n)
    (hf : ∀ i, lorentz x.val.val (n i) = 0 → lorentz z.val.val (n i) = 0) :
    ∃ t : ℝ, 0 < t ∧ klein x.val + t • (y - klein z.val) ∈ K n := by
  have ht : Tendsto (fun t : ℝ => klein x.val + t • (y - klein z.val)) (𝓝[>] 0) (𝓝 (klein x.val)) := by
    simpa using ((show Continuous (fun t : ℝ => klein x.val + t • (y - klein z.val)) by
      fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨t,hp,hs,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((ht.eventually ((sq_cont.tendsto _).eventually (gt_mem_nhds (norm_less x.val)))).and
      (ht.eventually (inactive hn x)))).exists
  refine ⟨t,hp,subset_closure ⟨_,ray_mem hs ?_,klein_ray _ hs⟩⟩
  intro i
  rcases (x.property i).lt_or_eq with hl|he
  · exact h i hl
  have ha (a b c : Space) :
      form (n i) (a + t • (b - c)) = form (n i) a + t * (form (n i) b - form (n i) c) := by
    have heq (z : Space) : flat z = ![1,z 0,z 1,z 2] := by ext i; fin_cases i <;> rfl
    simp [form,heq,lorentz];ring
  rw [ha,form_klein,form_klein,he,hf i he,mul_zero,mul_zero,zero_add,sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le (constraints hy i)

end CFMPA.Chamber
