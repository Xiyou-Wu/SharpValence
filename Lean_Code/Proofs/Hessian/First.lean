import Lean_Code.Proofs.Hessian.Series
import Lean_Code.Proofs.Volume.Recursion

/-! R2 end of vol:all. The first coefficient in the full expansion agrees
with the explicit quartic correction. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global CFMPA.Hessian
open scoped Classical

private def first : Ix := (0,⟨1,fun _ => (0,0)⟩)

private theorem bucket_first : bucket 1 = {first} := by
  ext i
  rw [mem_bucket, Finset.mem_singleton]
  constructor
  · intro h
    have hm := mem_box.mp (grade_box h.1 h.2.le)
    obtain ⟨a,j,t⟩ := i
    dsimp only at hm
    have ha : a = 0 := by omega
    have hj : j = 1 := by omega
    subst a j
    have ht : t = fun _ => (0,0) := by
      ext k <;> have he := hm.2.2 k <;> simp only <;> omega
    rw [ht]
    rfl
  · rintro rfl
    simp [first,grade]

theorem ψ_first (i : Fin 6) (v : Six) : ψ i 1 (fun _ => v) = -linear (reorder i v) := by
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have he := (ψ_at i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)
  exact he.unique ((ratio_deriv (reorder i v)).const_sub 1)

variable {T : Type} [Fintype T] (P : Pairing T)

theorem w_first (L : Edge P → ℝ) (e : Edge P) :
    w P ψ (fun a => (L a)^2) 1 e = correction P L e := by
  rw [w_succ, bucket_first,Finset.sum_singleton]
  simp only [term,first,w_zero,mul_one,one_mul,ψ_first,mean,correction_eq]
  have hw (s : SlotAt T) (hs : s ∈ slots P e) :
      -linear (reorder s.2 (pull P (fun a => L a ^ 2) s.1)) =
      (L e)^2 / 24 + adjacentDiff P L s / 8 := by
    have hi : read P s = e := (Finset.mem_filter.mp hs).2
    simp only [linear,adjacentDiff,localSix,reorder,pull,base_zero,Prod.mk.eta,hi]
    ring
  rw [Finset.sum_congr rfl hw,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.sum_div]
  change ((degree P e : ℝ) * _ + _) / _ = _
  have hp := deg_pos P e
  field_simp

theorem w_first_total [Fintype (Edge P)] (L : Edge P → ℝ) :
    -(1/8)*(∑ e, (degree P e : ℝ) * (L e)^2 * w P ψ (fun a => (L a)^2) 1 e) =
      ∑ t, Q (pull P L t) := by
  simp_rw [w_first]
  exact first_coefficient P L

end CFMPA.Volume.Series
