import Lean_Code.Proofs.Volume.DirMetric

/-! Any two injective measurable representatives of the same quotient
subset have equal hyperbolic area. Split both by the unique displacement
of each representative in the fiber. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Set Topology Filter MeasureTheory

variable {Γ Y : Type} [Group Γ] [MulAction Γ H]

theorem Action.countable (h : Action Γ) : Countable Γ := by
  let z : H := ⟨(0,1),zero_lt_one⟩
  apply countable_univ_iff.mp
  refine (countable_iUnion (fun n : ℕ => (h.discrete z n).countable)).mono ?_
  intro γ _
  obtain ⟨n,hn⟩ := exists_nat_gt (D z (γ • z))
  exact mem_iUnion.mpr ⟨n,hn.le⟩

theorem area_match (h : Action Γ) (p : XY → Y)
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)
    {u v : Set XY} (hu : MeasurableSet u) (hv : MeasurableSet v)
    (up : ∀ z ∈ u, 0 < z.2) (vp : ∀ z ∈ v, 0 < z.2)
    (iu : InjOn p u) (iv : InjOn p v) (he : p '' u = p '' v) : hyperbolic u = hyperbolic v := by
  letI := h.countable
  choose g hg ge using fun γ : Γ =>
    isometric (fun z : H => γ • z) (h.iso γ) (MulAction.bijective γ).surjective
  let A (γ : Γ) := u ∩ g γ ⁻¹' v
  let B (γ : Γ) := g γ '' A γ
  have hc (γ) : ContinuousOn (g γ) u := fun z hz =>
    (hg γ z (up z hz)).2.2.1.continuousAt.continuousWithinAt
  have hi (γ) : InjOn (g γ) u := by
    intro x hx y hy e
    rw [ge γ ⟨x,up x hx⟩,ge γ ⟨y,up y hy⟩] at e
    exact congrArg Subtype.val ((MulAction.bijective γ).injective (Subtype.ext e))
  have hm (γ) : MeasurableSet (A γ) := by
    have H := (continuousOn_iff_continuous_restrict.mp (hc γ)).measurable hv
    have K := (MeasurableEmbedding.subtype_coe hu).measurableSet_image.mpr H
    change MeasurableSet ((Subtype.val : u → XY) '' (Subtype.val ⁻¹' (g γ ⁻¹' v))) at K
    simpa [A,Set.image_preimage_eq_inter_range,inter_comm] using K
  have hn (γ) : MeasurableSet (B γ) := (hm γ).image_of_continuousOn_injOn
    ((hc γ).mono inter_subset_left) ((hi γ).mono inter_subset_left)
  have ha (x) (hx : x ∈ u) (y) (hy : y ∈ v) (he : p x = p y) : ∃ γ, g γ x = y := by
    obtain ⟨γ,hγ⟩ := (group ⟨x,up _ hx⟩ ⟨y,vp _ hy⟩).mp he
    exact ⟨γ,(ge γ ⟨x,up _ hx⟩).trans (congrArg Subtype.val hγ)⟩
  have hb (γ) (x) (hx : x ∈ u) : p x = p (g γ x) := by
    rw [ge γ ⟨x,up _ hx⟩]
    exact (group ⟨x,up _ hx⟩ _).mpr ⟨γ,rfl⟩
  have da : Pairwise (Function.onFun Disjoint A) := by
    intro γ δ ne
    refine disjoint_left.mpr fun x hx hy => ne ?_
    have e := iv (show g γ x ∈ v from hx.2) hy.2 ((hb γ x hx.1).symm.trans (hb δ x hx.1))
    let z : H := ⟨x,up _ hx.1⟩
    rw [ge γ z,ge δ z] at e
    have eq : γ • z = δ • z := Subtype.ext e
    exact (inv_mul_eq_one.mp (h.free (δ⁻¹*γ) z (by rw [mul_smul,eq,inv_smul_smul]))).symm
  have db : Pairwise (Function.onFun Disjoint B) := by
    intro γ δ ne
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    have eq := iu hx.1 hy.1 ((hb γ x hx.1).trans ((congrArg p e.symm).trans (hb δ y hy.1).symm))
    subst y
    exact disjoint_left.mp (da ne) hx hy
  have ea : u = ⋃ γ, A γ := by
    refine Subset.antisymm ?_ (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨y,hy,ey⟩ := (show p x ∈ p '' v by rw [← he]; exact ⟨x,hx,rfl⟩)
    obtain ⟨γ,rfl⟩ := ha x hx y hy ey.symm
    exact mem_iUnion.mpr ⟨γ,hx,hy⟩
  have eb : v = ⋃ γ, B γ := by
    refine Subset.antisymm ?_ (iUnion_subset fun γ => image_subset_iff.mpr inter_subset_right)
    intro y hy
    obtain ⟨x,hx,ex⟩ := (show p y ∈ p '' u by rw [he]; exact ⟨y,hy,rfl⟩)
    obtain ⟨γ,rfl⟩ := ha x hx y hy ex
    exact mem_iUnion.mpr ⟨γ,x,⟨hx,hy⟩,rfl⟩
  rw [ea,eb,measure_iUnion da hm,measure_iUnion db hn]
  exact tsum_congr fun γ => (isometry_area (hm γ) (fun z hz => hg γ z (up z hz.1))
    ((hi γ).mono inter_subset_left)).symm

end CFMPA.Dir
