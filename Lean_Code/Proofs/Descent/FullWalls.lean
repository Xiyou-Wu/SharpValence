import Lean_Code.Interfaces.Walls
import Lean_Code.Foundations.Descent.Linear

/-! R2 §3. A closed union locally equal to one totally geodesic
hyperplane is a disjoint union of full hyperplanes. The proof uses
the uniqueness of the ambient linear equation from a local patch. -/
noncomputable section
namespace CFMPA.Descent.FullWalls
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set
open scoped Classical

def LocalPlanes (B : Set H) := ∀ z ∈ B, ∃ n : V4, lorentz n n = 1 ∧
  ∀ᶠ w in 𝓝 z, w ∈ B ↔ w ∈ plane n

variable {B : Set H} {z : H} {n m : V4}

private theorem tangent (hz : z ∈ plane n)
    (he : ∀ᶠ w in 𝓝 z, w ∈ plane n → w ∈ plane m)
    (v : V4) (hv : lorentz v n = 0) : lorentz v m = 0 := by
  have hm : lorentz z.val m = 0 := he.self_of_nhds hz
  change lorentz z.val n = 0 at hz
  let f (t : ℝ) := z.val + t • v
  have h0 : f 0 = z.val := by simp [f]
  have hf : Continuous f := by unfold f;fun_prop
  have hc : Continuous (fun t => -lorentz (f t) (f t)) := by unfold lorentz;fun_prop
  have he0 : -lorentz (f 0) (f 0) = 1 := by rw [h0,z.property.1,neg_neg]
  let r (t) := (Real.sqrt (-lorentz (f t) (f t)))⁻¹
  have hr : ContinuousAt r 0 := hc.sqrt.continuousAt.inv₀ (by simp [he0])
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), 0 < f t 0 :=
    ((continuous_apply _).comp hf).continuousAt.eventually (eventually_gt_nhds
      (by rw [Function.comp_apply,h0];exact z.property.2))
  have hp := (hc.tendsto 0).eventually (eventually_gt_nhds (by rw [he0];exact zero_lt_one))
  obtain ⟨U,hu,hU⟩ := (mem_nhds_induced _ z _).mp
    (show {w : H | w ∈ plane n → w ∈ plane m} ∈ 𝓝 z from he)
  have he' : r 0 • f 0 = z.val := by simp [r,h0,z.property.1]
  have hq : ∀ᶠ t in 𝓝 (0:ℝ), r t • f t ∈ U :=
    (hr.smul hf.continuousAt).eventually (show U ∈ 𝓝 (r 0 • f 0) by rw [he'];exact hu)
  obtain ⟨t,tpos,ht',hpos,hq'⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and ((ht.and (hp.and hq)).filter_mono nhdsWithin_le_nhds)).exists
  have hrt : 0 < r t := inv_pos.mpr (Real.sqrt_pos.mpr hpos)
  have hunit : lorentz (r t • f t) (r t • f t) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold r
    rw [inv_pow,Real.sq_sqrt hpos.le]
    field_simp [(neg_pos.mp hpos).ne]
  let y : H := ⟨_,hunit,mul_pos hrt ht'⟩
  have hy : y ∈ plane n := by
    change lorentz (r t • f t) n = 0
    rw [lorentz_scale,show f t = z.val + t • v from rfl,lorentz_add,lorentz_scale,hz,hv];ring
  have h : lorentz (r t • f t) m = 0 := hU (show y ∈ Subtype.val ⁻¹' U from hq') hy
  rw [lorentz_scale,show f t = z.val + t • v from rfl,lorentz_add,lorentz_scale,hm,zero_add] at h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hrt.ne')).resolve_left tpos.ne'

theorem equal (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (hz : z ∈ plane n) (he : ∀ᶠ w in 𝓝 z, w ∈ plane n → w ∈ plane m) : plane n = plane m := by
  have ht (x : V4) : lorentz x m = lorentz x n * lorentz n m := by
    have hu := tangent hz he (x + (-lorentz x n) • n) (by
      rw [lorentz_add,lorentz_scale,hn];ring)
    rw [lorentz_add,lorentz_scale] at hu
    linarith
  have hne : lorentz n m ≠ 0 := by
    intro h
    have e := ht m
    rw [hm,h,mul_zero] at e
    exact one_ne_zero e
  ext x
  change lorentz x.val n = 0 ↔ lorentz x.val m = 0
  rw [ht,mul_eq_zero_iff_right hne]

theorem extend (hc : IsClosed B) (hl : LocalPlanes B)
    (hn : lorentz n n = 1) (hz : z ∈ plane n)
    (he : ∀ᶠ w in 𝓝 z, w ∈ B ↔ w ∈ plane n) : plane n ⊆ B := by
  let U := interior {w | w ∈ B ↔ w ∈ plane n}
  have hu : IsOpen U := isOpen_interior
  have hU (x : H) : x ∈ U ↔ ∀ᶠ w in 𝓝 x, w ∈ B ↔ w ∈ plane n := mem_interior_iff_mem_nhds
  have hs : plane n ∩ U ⊆ B := fun x hx => ((hU _).mp hx.2).self_of_nhds.mpr hx.1
  have good (x : H) (hx : x ∈ closure (plane n ∩ U)) : x ∈ U := by
    obtain ⟨m,hm,hm'⟩ := hl x (closure_minimal hs hc hx)
    obtain ⟨y,hy,hy',hyU⟩ := mem_closure_iff_nhds.mp hx _
      (show {y : H | ∀ᶠ w in 𝓝 y, w ∈ B ↔ w ∈ plane m} ∈ 𝓝 x from hm'.eventually_nhds)
    have hnm : plane n = plane m := equal hn hm hy' (by
      filter_upwards [(hU y).mp hyU,hy] with w hw hw' using hw'.mp ∘ hw.mpr)
    rw [hU,hnm];exact hm'
  intro x hx
  by_contra hb
  have hnot : x ∈ Uᶜ := fun h => hb (hs ⟨hx,h⟩)
  have cov : plane n ⊆ closure (plane n ∩ U) ∪ Uᶜ := by
    intro y hy
    by_cases h : y ∈ U
    · exact .inl (subset_closure ⟨hy,h⟩)
    exact .inr h
  obtain ⟨y,_,hy,hy'⟩ := isPreconnected_closed_iff.mp (Review.Walls.connected hn) _ _
    isClosed_closure hu.isClosed_compl cov ⟨z,hz,subset_closure ⟨hz,(hU z).mpr he⟩⟩ ⟨x,hx,hnot⟩
  exact hy' (good _ hy)

theorem disjoint (hl : LocalPlanes B) (hn : lorentz n n = 1) (hm : lorentz m m = 1)
    (inN : plane n ⊆ B) (inM : plane m ⊆ B) (ne : plane n ≠ plane m) :
    Disjoint (plane n) (plane m) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  obtain ⟨q,hq,hq'⟩ := hl z (inN hz)
  exact ne ((equal hn hq hz (hq'.mono fun _ he h => he.mp (inN h))).trans
    (equal hm hq hw (hq'.mono fun _ he h => he.mp (inM h))).symm)

end CFMPA.Descent.FullWalls
