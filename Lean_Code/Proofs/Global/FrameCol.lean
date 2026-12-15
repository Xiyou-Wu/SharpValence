import Lean_Code.Proofs.Local.WallIso
import Lean_Code.Proofs.Descent.Connected

/-! A developed frame of an ordinary block has the prescribed outward
unit wall normals as its columns. A positive average of the corners
detects a single supporting wall for the entire truncation triangle. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open scoped Classical

private def score (F : Vec →ₗ[ℝ] V4) (v : V4) : Vec →ₗ[ℝ] ℝ where
  toFun x := lorentz (F x) v
  map_add' x y := by rw [map_add,lorentz_add]
  map_smul' t x := by rw [map_smul,lorentz_scale];rfl

theorem frame_onto {A : Realization.Gram} (ha : Ordinary A) (F : Vec →ₗ[ℝ] V4)
    (hF : ∀ x y, lorentz (F x) (F y) = form A x y) : Function.Surjective F := by
  let L := Frame.linear (Frame.slots A)
  have he : Function.Injective L := Frame.coords_injective (Frame.slots_pos _) ha
  have sur : Function.Surjective L := LinearMap.injective_iff_surjective.mp he
  apply LinearMap.injective_iff_surjective.mp
  intro x y h
  apply he
  apply lorentz_ext
  intro z
  obtain ⟨w,hw⟩ := sur z.val
  rw [← hw]
  change lorentz (Frame.coords _ _) (Frame.coords _ _) = lorentz (Frame.coords _ _) (Frame.coords _ _)
  rw [Frame.coords_form ha,Frame.coords_form ha,← hF,← hF,h]

theorem frame_col {I : Type} {n : I → V4} (hn : WallNormals n) {A : Realization.Gram}
    (ha : Ordinary A) (f : Piece A → wallRegion n)
    (bd : ∀ x, (f x).val ∈ frontier (wallRegion n) ↔ ∃ i, row A x.val i = 0)
    (F : Vec →ₗ[ℝ] V4) (hF : ∀ x y, lorentz (F x) (F y) = form A x y)
    (hf : ∀ x, F (Realization.normalize A x.val) = vec (f x)) (i : Idx) :
    ∃ k, n k = F (Pi.single i 1) := by
  obtain ⟨l,hl⟩ := (by decide : ∀ i : Fin 4, ∃ l : Fin 4, i ≠ l) i
  let z := fun j : Idx => corner A i (if j = i then l else j)
  have hz (j : Idx) : Block A (z j) ∧ row A (z j) i = 0 :=
    corner_mem A (by split_ifs with h;exact hl;exact Ne.symm h)
  let p : Vec := ∑ j : Idx, (1/4:ℝ) • z j
  have hp : Block A p := (Descent.PathMetric.block_convex A).sum_mem
    (w := fun _ => 1/4) (z := z) (t := Finset.univ)
    (fun _ _ => by norm_num) (by norm_num [Idx]) (fun j _ => (hz j).1)
  have hr : row A p i = 0 := by
    have hr : row A p i = ∑ j : Idx, 1/4 * row A (z j) i := by
      simp only [p,row,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    rw [hr]
    exact Finset.sum_eq_zero (fun j _ => by rw [(hz j).2,mul_zero])
  have hb := (bd ⟨p,hp⟩).mpr ⟨i,hr⟩
  rw [hn.frontier] at hb
  obtain ⟨k,hk⟩ := mem_iUnion.mp hb
  have hnorm (x : Piece A) :
      lorentz (vec (f x)) (n k) = (Real.sqrt (-form A x.val x.val))⁻¹ * score F (n k) x.val := by
    rw [← hf]
    change lorentz (F ((Real.sqrt (-form A x.val x.val))⁻¹ • x.val)) (n k) = _
    rw [map_smul,lorentz_scale]; rfl
  have hu {x : Vec} (hx : Block A x) : score F (n k) x ≤ 0 := by
    have hh := (f ⟨x,hx⟩).property k
    rw [show lorentz (f ⟨x,hx⟩).val.val (n k) = _ from hnorm ⟨x,hx⟩] at hh
    exact nonpos_of_mul_nonpos_right hh (Frame.scale_pos hx)
  change lorentz (vec (f ⟨p,hp⟩)) (n k) = 0 at hk
  rw [hnorm] at hk
  have h0 : score F (n k) p = 0 := (mul_eq_zero.mp hk).resolve_left (Frame.scale_pos hp).ne'
  simp only [p,map_sum,map_smul,smul_eq_mul] at h0
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ =>
    mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 1/4) (hu (hz j).1))).mp h0
  let c := score F (n k) (Pi.single i 1)
  have hc : score F (n k) = score F (c • F (Pi.single i 1)) := by
    apply (Pi.basisFun ℝ Idx).ext
    intro j
    rw [Pi.basisFun_apply]
    have he : score F (c • F (Pi.single i 1)) (Pi.single j 1) = c * A.g i j := by
      change lorentz _ _ = _
      rw [lorentz_swap,lorentz_scale,hF]
      simp [form,row,Pi.single_apply,ite_mul]
    rw [he]
    by_cases hj : j = i
    · subst j;rw [A.diag,mul_one]
    have hr : z j = (edge A i j + 1)⁻¹ • (edge A i j • (Pi.single i 1 : Vec) + Pi.single j 1) := by
      ext r
      simp [z,hj,corner,scale,Realization.ray,Pi.single_apply,mul_ite]
    have h1 := (mul_eq_zero.mp (hzero j (Finset.mem_univ _))).resolve_left (by norm_num)
    rw [hr,map_smul,smul_eq_mul] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_left
      (inv_pos.mpr (by linarith [edge_gt_one A (Ne.symm hj)] : 0 < edge A i j + 1)).ne'
    rw [map_add,map_smul,smul_eq_mul,edge] at h2
    unfold c
    linarith
  have eq : n k = c • F (Pi.single i 1) := by
    apply lorentz_ext
    intro w
    obtain ⟨x,hx⟩ := frame_onto ha F hF w.val
    rw [← hx,lorentz_swap,lorentz_swap _ (F x)]
    exact DFunLike.congr_fun hc x
  have hsq := hn.1 k
  rw [eq,lorentz_scale,lorentz_swap,lorentz_scale,hF] at hsq
  have he : form A (Pi.single i 1) (Pi.single i 1) = 1 := by
    simp [form,row,Pi.single_apply,ite_mul,A.diag]
  rw [he,mul_one] at hsq
  obtain ⟨hb,hr⟩ := corner_mem A hl.symm
  have hlt : row A (corner A l i) i < 0 :=
    (hb.cut i).lt_of_ne (fun h => disjoint_cuts hb hl h hr)
  have hh := hu hb
  rw [hc] at hh
  change lorentz _ _ ≤ 0 at hh
  rw [lorentz_swap,lorentz_scale,hF] at hh
  simp [form,Pi.single_apply,ite_mul] at hh
  have hc1 : c = 1 := by nlinarith [nonneg_of_mul_nonpos_left hh hlt]
  exact ⟨k,by rw [eq,hc1,one_smul]⟩

end CFMPA.Kojima
