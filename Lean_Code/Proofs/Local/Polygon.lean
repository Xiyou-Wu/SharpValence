import Lean_Code.Proofs.Local.Star

/-! R2 Lemma 7.2. Star decomposition of an affine polygon with respect to a
strictly interior point. Redundant inequalities and vertex-only contacts are
permitted, but coincident nontrivial sides are excluded. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set Filter Topology

variable {I : Type} [Fintype I]

theorem endpoint_tie {L : I → Form} (i : I) {x y : XY}
    (hne : x ≠ y) (h : side L i = segment ℝ x y) : ∃ j, j ≠ i ∧ x ∈ side L j := by
  by_contra! hno
  have hx : x ∈ side L i := h.symm ▸ left_mem_segment ℝ x y
  have hy : y ∈ side L i := h.symm ▸ right_mem_segment ℝ x y
  have he : ∀ᶠ t : ℝ in 𝓝 0, (1-t) • x + t • y ∈ side L i := by
    have H : ∀ᶠ t : ℝ in 𝓝 0, ∀ j, L j ((1-t) • x + t • y) ≤ 0 := by
      rw [eventually_all]
      intro j
      by_cases hj : j = i
      · subst j
        exact Eventually.of_forall fun t => by
          rw [Form.mix_eval _ _ _ (sub_add_cancel _ _),hx.2,hy.2];simp
      have hh := lt_of_le_of_ne (hx.1 j) (fun he => hno j hj ⟨hx.1,he⟩)
      have hh' : ContinuousAt (fun t : ℝ => L j ((1-t) • x + t • y)) 0 := by
        unfold Form.eval; fun_prop
      exact (hh'.eventually_lt continuousAt_const (by simpa using hh)).mono fun _ ht => ht.le
    filter_upwards [H] with t ht
    exact ⟨ht,by rw [Form.mix_eval _ _ _ (sub_add_cancel _ _),hx.2,hy.2];ring⟩
  obtain ⟨t,ht,htx⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[<] 0, t < 0 from self_mem_nhdsWithin)
    (he.filter_mono nhdsWithin_le_nhds)).exists
  rw [h, segment_eq_image'] at htx
  obtain ⟨s,hs,hsx⟩ := htx
  apply smul_ne_zero (show s-t ≠ 0 from (sub_pos.mpr (ht.trans_le hs.1)).ne')
    (sub_ne_zero.mpr hne.symm)
  dsimp only at hsx
  rw [sub_smul,sub_eq_zero,← add_right_inj x,hsx]
  rw [sub_smul,one_smul,smul_sub]
  abel

variable (L : I → Form) (o : XY) (ho : ∀ i, L i o < 0)
  (hc : IsCompact (poly L))
  (hne : ∀ i j, i ≠ j → ∀ x ∈ side L i, ∀ y ∈ side L i, x ≠ y →
    x ∈ side L j → y ∉ side L j)

omit [Fintype I] in
theorem fan_subset {x y : XY} (ho' : o ∈ poly L) (hx : x ∈ poly L) (hy : y ∈ poly L) :
    fan o x y ⊆ poly L := by
  exact convexHull_min (by rintro z (rfl|rfl|rfl) <;> assumption) (poly_convex L)

omit [Fintype I] in
include ho in
theorem fan_score (i j : I) {x y : XY} (h : side L i = segment ℝ x y) {z : XY}
    (hz : z ∈ fan o x y) : rayScore L o j (z-o) ≤ rayScore L o i (z-o) := by
  let S := {u | rayScore L o j (u-o) ≤ rayScore L o i (u-o)}
  have hm {u : XY} (hu : u ∈ side L i) : u ∈ S :=
    ((score_le L o ho j u).mpr (hu.1 j)).trans_eq ((score_eq L o ho i u).mpr hu.2).symm
  have hs : ({o,x,y} : Set XY) ⊆ S := by
    have hx : x ∈ S := hm (h.symm ▸ left_mem_segment ℝ x y)
    have hy : y ∈ S := hm (h.symm ▸ right_mem_segment ℝ x y)
    have hn : o ∈ S := by simp [S,rayScore]
    rintro z (rfl|rfl|rfl) <;> assumption
  have hv : Convex ℝ S := by
    intro u hu v hv a b ha hb he
    change rayScore L o j (_-o) ≤ rayScore L o i (_-o)
    have H : a • u + b • v - o = a • (u-o) + b • (v-o) := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,he,one_smul]
    rw [H,score_mix,score_mix]
    exact add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
  exact convexHull_min hs hv hz

omit [Fintype I] in
include ho hne in
theorem fan_disjoint {i j : I} (hij : i ≠ j)
    {x y x' y' : XY} (hxy : x ≠ y) (h : side L i = segment ℝ x y)
    (h' : side L j = segment ℝ x' y') :
    Disjoint (interior (fan o x y)) (interior (fan o x' y')) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have he : ∀ᶠ w in 𝓝 z, rayScore L o i (w-o) = rayScore L o j (w-o) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hz,mem_interior_iff_mem_nhds.mp hz'] with w hw hw'
    exact le_antisymm (fan_score L o ho j i h' hw') (fan_score L o ho i j h hw)
  have hh (u : XY) (hu : u ∈ side L i) : u ∈ side L j := by
    refine ⟨hu.1, (score_eq L o ho j u).mp ?_⟩
    have H : Tendsto (fun t : ℝ => z + t • (u-o)) (𝓝[>] 0) (𝓝 z) := by
      simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => z + t • (u-o)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)
    obtain ⟨t,ht,ht'⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)
      (H.eventually he)).exists
    rw [add_sub_right_comm,score_add,score_add,he.self_of_nhds,(score_eq L o ho i u).mpr hu.2] at ht'
    exact (mul_left_cancel₀ ht.ne' (add_left_cancel ht')).symm
  have hx : x ∈ side L i := h.symm ▸ left_mem_segment ℝ x y
  have hy : y ∈ side L i := h.symm ▸ right_mem_segment ℝ x y
  exact hne i j hij x hx y hy hxy (hh x hx) (hh y hy)

omit [Fintype I] in
theorem fan_contains_segment {x y w : XY} (hw : w ∈ segment ℝ x y) :
    segment ℝ o w ⊆ fan o x y := by
  have hs : ({x,y} : Set XY) ⊆ {o,x,y} := subset_insert _ _
  rw [← convexHull_pair] at hw
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
    (convexHull_mono hs hw)

include ho hc in
theorem polygon_cover (a b : {i // active L i} → XY)
    (he : ∀ i, side L i.val = segment ℝ (a i) (b i)) :
    poly L = ⋃ i, fan o (a i) (b i) := by
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · intro x hx
    by_cases h : x = o
    · obtain ⟨i,hi,_⟩ := active_max L o ho hc (1,0) (by simp)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,subset_convexHull ℝ _ (by simp [h])⟩
    obtain ⟨i,hi,hp,hm⟩ := active_max L o ho hc (x-o) (sub_ne_zero.mpr h)
    have hw := project_side L o ho i (x-o) hp hm
    rw [he ⟨i,hi⟩] at hw
    refine mem_iUnion.mpr ⟨⟨i,hi⟩,fan_contains_segment o hw ?_⟩
    rw [segment_eq_image']
    refine ⟨rayScore L o i (x-o),⟨hp.le,(score_le L o ho i x).mpr (hx i)⟩,?_⟩
    dsimp only
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,add_sub_cancel]
  have ha : a i ∈ side L i.val := (he i).symm ▸ left_mem_segment ℝ _ _
  have hb : b i ∈ side L i.val := (he i).symm ▸ right_mem_segment ℝ _ _
  exact fan_subset L o (fun j => (ho j).le) ha.1 hb.1

include ho hc hne in
theorem polygon :
    ∃ a b : {i // active L i} → XY,
      (∀ i, a i ≠ b i ∧ side L i.val = segment ℝ (a i) (b i)) ∧
      (∀ i j, j ≠ i.val → ∀ z ∈ side L i.val, z ∈ side L j → z = a i ∨ z = b i) ∧
      (∀ i j, i ≠ j → Disjoint (interior (fan o (a i) (b i))) (interior (fan o (a j) (b j)))) ∧
      (poly L = ⋃ i, fan o (a i) (b i)) := by
  choose a b hab using fun i : {i // active L i} => side_segment L o ho hc i.val i.property
  exact ⟨a,b,hab,fun i _ h => side_endpoint L hne h (hab i).1 (hab i).2,
    fun i j h => fan_disjoint L o ho hne (mt Subtype.ext h) (hab i).1 (hab i).2 (hab j).2,
    polygon_cover L o ho hc a b (fun i => (hab i).2)⟩

end CFMPA.Dir
