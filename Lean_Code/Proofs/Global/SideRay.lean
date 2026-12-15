import Lean_Code.Proofs.Global.OrientedSides
import Lean_Code.Proofs.Family.ConeLift

/-! R2 Lemma 7.2. The signed orientation of a lifted face determines
which of its two vertex rays follows the given abstract side. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped unitInterval Classical

private theorem scale_radial (x y : H) (u : XY) (a : ℝ)
    (hu : dK x u = a • (liftK y-liftK x)) : u = (a*y.val.2) • radial x y := by
  apply delta_inj x
  rw [hu,← raw_delta x,raw_radial]
  ext <;> simp [dK] <;> ring

private theorem positive_ray (t : Triangle) (i j k : Fin 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) :
    (0 < orient (t.vertex i) (t.vertex j) (t.vertex k) ∧
      ∃ s : ℝ, 0 < s ∧ t.firstRay i = s • radial (t.vertex i) (t.vertex j)) ∨
    (orient (t.vertex i) (t.vertex j) (t.vertex k) < 0 ∧
      ∃ s : ℝ, 0 < s ∧ t.lastRay i = s • radial (t.vertex i) (t.vertex j)) := by
  obtain ⟨l,m,hil,hlm,hmi,a,b,ha,hb,hf,hl⟩ := t.rays i
  have P := det_pos_of_angle (t.firstRay_ne i) (t.lastRay_ne i) (t.interior_angle i) (t.direction i)
  have f := scale_radial _ _ _ a hf
  have l' := scale_radial _ _ _ b hl
  have H (j) := (t.vertex j).property
  have ho : 0 < orient (t.vertex i) (t.vertex l) (t.vertex m) := by
    rw [f,l',det_scale] at P
    rw [orient_radial]
    exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (H i)) (H l)) (H m))
      (pos_of_mul_pos_right P (mul_nonneg (mul_pos ha (H l)).le (mul_pos hb (H m)).le))
  have D : ∀ i j k l m : Fin 3, i ≠ j → j ≠ k → k ≠ i → i ≠ l → l ≠ m → m ≠ i →
      (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by decide
  rcases D _ _ _ _ _ hij hjk hki hil hlm hmi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨ho,_,mul_pos ha (H _),f⟩
  exact .inr ⟨by unfold orient det at *; linarith,_,mul_pos hb (H _),l'⟩

variable {X F : Type} {t : F → Triangle} {β : F → Plane → X}
    {a : SideAtlas t β} {η : F → ℝ} (hs : ∀ i, η i = 1 ∨ η i = -1)
    (o : OrientedSides a η)

private theorem side_sign (t : F → Triangle) (j : Dart F) (r : ℝ) (i k : Fin 3)
    (hi : j.2 ≠ i) (hk : i ≠ k) (hj : k ≠ j.2) (he : η j.1 = 1 ∨ η j.1 = -1)
    (hd : 0 < r * η j.1 * orient ((t j.1).vertex j.2) ((t j.1).vertex i) ((t j.1).vertex k)) :
    (r < 0 → ∃ s : ℝ, 0 < s ∧ outward t η j = s • radial ((t j.1).vertex j.2) ((t j.1).vertex i)) ∧
    (0 < r → ∃ s : ℝ, 0 < s ∧ inward t η j = s • radial ((t j.1).vertex j.2) ((t j.1).vertex i)) := by
  rcases positive_ray (t j.1) j.2 i k hi hk hj with ⟨h,h'⟩|⟨h,h'⟩ <;>
    rcases he with he|he <;> norm_num [inward,outward,he] at hd ⊢ <;>
    constructor <;> intro H <;> first | exact h' | nlinarith

include hs in
theorem OrientedSides.start_at (j b : Dart F) (hb : b.1 = j.1)
    (hv : (t j.1).vertex j.2 = a.atH b 0) :
    (o.sign b < 0 → ∃ s : ℝ, 0 < s ∧ outward t η j = s • radial ((t j.1).vertex j.2) (a.atH b 1)) ∧
    (0 < o.sign b → ∃ s : ℝ, 0 < s ∧ inward t η j = s • radial ((t j.1).vertex j.2) (a.atH b 1)) := by
  obtain ⟨i,k,l,e1,e2,e3,hi,hk,hd⟩ := o.orientation b
  rw [hb] at hi hk hd
  have he := vertex_inj _ (hi.trans hv.symm)
  subst i
  rw [← hi,← hk] at hd
  rw [← hk]
  exact side_sign t j _ _ _ e1 e2 e3 (hs _) hd

include hs in
theorem OrientedSides.finish_at (j b : Dart F) (hb : b.1 = j.1)
    (hv : (t j.1).vertex j.2 = a.atH b 1) :
    (0 < o.sign b → ∃ s : ℝ, 0 < s ∧ outward t η j = s • radial ((t j.1).vertex j.2) (a.atH b 0)) ∧
    (o.sign b < 0 → ∃ s : ℝ, 0 < s ∧ inward t η j = s • radial ((t j.1).vertex j.2) (a.atH b 0)) := by
  obtain ⟨i,k,l,e1,e2,e3,hi,hk,hd⟩ := o.orientation b
  rw [hb] at hi hk hd
  have he := vertex_inj _ (hk.trans hv.symm)
  subst k
  rw [← hi,← hk] at hd
  rw [← hi]
  have hr := side_sign t j (-o.sign b) i l e1.symm e3.symm e2.symm (hs _) (by
    unfold orient det at *
    simp only [Prod.fst_sub,Prod.snd_sub] at hd ⊢
    convert hd using 1;ring)
  simpa only [neg_lt_zero,neg_pos] using hr

end CFMPA.Sharp
