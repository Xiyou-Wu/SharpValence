import Lean_Code.Proofs.Quant.Walk

/-! A non-vacuous projected walk. In projective coordinates on the line
through the two normals the endpoints (h,1),(1,h), h = -⟨u,v⟩,
are precisely the two truncation points. The midpoint visual image of the
intervening segment exists and is completed by two straight chords. -/
noncomputable section
namespace CFMPA.Quant.Axis
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open scoped unitInterval Classical
variable {W J : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

namespace Poles
variable (p : Poles n a b)

theorem at_wall (hn : WallNormals n) (hc : Off a b c) (hd : Off a b d)
    {r : ℝ} (hr : 0 < r) (he : lorentz (p.vec d) (p.vec c) = -r) :
    p.Wall c (p.screen (r • p.vec c + (1:ℝ) • p.vec d)) := by
  obtain ⟨hl,hu⟩ := p.off_sep hn hc
  obtain ⟨hl',hu'⟩ := p.off_sep hn hd
  refine ⟨_,?_,?_,rfl⟩
  · rw [abs_lt]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
    constructor <;> linarith [mul_pos hr hl,mul_pos hr hu]
  · have hu : lorentz (p.vec c) (p.vec c) = 1 := (p.iso _ _).trans (hn.1 _)
    rw [one_smul,lorentz_add,lorentz_scale,he,hu]
    ring

theorem projected (g : Tiled t a b) (f : FaceAt t a b c d d)
    (hcd : c ≠ d) : ∃ γ : Path (p.z c) (p.z d), p.Walk t c d γ := by
  let h := -lorentz (p.vec c) (p.vec d)
  have he : lorentz (p.vec c) (p.vec d) = -h := by simp [h]
  have hf : lorentz (p.vec d) (p.vec c) = -h := (lorentz_swap _ _).trans he
  have hp : 0 < h := by
    have hu := (p.iso (n c) (n d)).trans_le (g.hn.2 _ _ hcd).1
    unfold h vec
    linarith only [hu]
  let r (i : I) := (1-(i:ℝ))*h+i
  let s (i : I) := (1-(i:ℝ))+(i:ℝ)*h
  have hr (i : I) : 0 ≤ r i := add_nonneg
    (mul_nonneg (sub_nonneg.mpr i.2.2) hp.le) i.2.1
  have hs (i : I) : 0 ≤ s i := add_nonneg
    (sub_nonneg.mpr i.2.2) (mul_nonneg i.2.1 hp.le)
  have ht (i : I) : 0 < r i + s i := by unfold r s; linarith
  let q (i : I) := r i • p.vec c + s i • p.vec d
  have hq (i) : rayOf (q i) ≠ 0 := by
    have eq : rayOf (q i) = (r i:ℂ)*p.ray c + (s i:ℂ)*p.ray d := by
      apply Complex.ext <;> simp [q,ray,rayOf]
    rw [eq]
    simpa using no_pole g p f (hr i) (hs i) le_rfl (show 0 < r i+s i+0 by simpa using ht i)
  have hc : Continuous q := by unfold q r s; fun_prop
  have ray : Continuous (fun i => rayOf (q i)) := by
    unfold rayOf
    have e : (fun i => (⟨q i 1,q i 2⟩ : ℂ)) = fun i => (q i 1 : ℂ) + (q i 2 : ℂ)*Complex.I := by
      funext i; apply Complex.ext <;> simp
    rw [e]; fun_prop
  have cs : Continuous (p.screen ∘ q) := by
    have hne (i) : √(q i 1 ^ 2 + q i 2 ^ 2 + q i 3 ^ 2) + q i 3 ≠ 0 := by
      intro ez
      have hh := p.screen_pos (hq i)
      simp [ez] at hh
    exact Continuous.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (by fun_prop) hne)) ray
  let u := p.screen (q 0)
  let v := p.screen (q 1)
  have hu : p.Wall c u := by
    simpa [u,q,r,s] using p.at_wall g.hn f.1 f.2.1 hp hf
  have hv : p.Wall d v := by
    simpa [v,q,r,s,add_comm] using p.at_wall g.hn f.2.1 f.1 hp he
  let m : Path u v := ⟨⟨_,cs⟩,rfl,rfl⟩
  refine ⟨_,Walk.start (l := chord (p.z c) u) (m := m) (r := (chord (p.z d) v).symm)
    f (fun i => ⟨_,hu,i,rfl⟩) (fun i => ⟨r i,s i,hr i,hs i,ht i,rfl⟩) ?_⟩
  exact fun i => ⟨_,hv,unitInterval.symm i,rfl⟩

end Poles
end CFMPA.Quant.Axis
