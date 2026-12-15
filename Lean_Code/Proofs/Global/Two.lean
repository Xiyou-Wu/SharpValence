import Lean_Code.Proofs.Global.Gradient
import Lean_Code.Proofs.Bridge

/-! R2, proposition ex:main (lines 2552–2566). Use the degree-weighted mean
instead of inverting the regular tetrahedron angle. The terms involving the
common angle then cancel exactly in the supporting inequality. -/
noncomputable section
namespace CFMPA.Global
open CFMP7 CFMP7.Spec CFMP7.Realization Set Real

variable {T : Type} (P : Pairing T) [Fintype T]

def regularAngle (w : ℝ) :=
  Gram.angle (cosh w) (cosh w) (cosh w) (cosh w) (cosh w) (cosh w)

theorem theta_const (w : ℝ) (e : Edge P) :
    theta P (fun _ => w) e = degree P e * regularAngle w := by
  change (∑ _s ∈ slots P e, regularAngle w) = _
  rw [Finset.sum_const,nsmul_eq_mul]
  rfl

theorem two_minimum [Fintype (Edge P)] (f : Edge P ≃ Bool) (L : Edge P → ℝ)
    (hL : Equations P L) (b : ℝ) (K : ℝ → ℝ → Edge P → ℝ)
    (hK : ∀ s v, 0 ≤ s → 0 ≤ v → 0 ≤ K s v)
    (hread : K (L (f.symm true)) (L (f.symm false)) = L) :
    ∀ s v : ℝ, 0 ≤ s → 0 ≤ v →
      energy P (cov b) (K (L (f.symm true)) (L (f.symm false))) ≤
      energy P (cov b) (K s v) := by
  rw [hread]
  exact fun s v hs hv => energy_minimum P b L hL.1 hL.2 (hK s v hs hv)

private theorem compare_mean {d e s v p a : ℝ}
    (hd : 0 < d) (he : d < e) (hp : 0 < p)
    (h : let w := (d*s + e*v)/(d+e)
         (d*a-p)*(s-w) + (e*a-p)*(v-w) ≤ 0) : v ≤ s := by
  have he' := hd.trans he
  dsimp only at h
  have hde : 0 < d+e := by positivity
  field_simp at h
  by_contra! hvs
  have hq := mul_pos (mul_pos hp (sub_pos.mpr he)) (sub_pos.mpr hvs)
  linarith only [h,hq]

theorem two_lengths_order (f : Edge P ≃ Bool) (L : Edge P → ℝ)
    (hL : Equations P L) (hd : degree P (f.symm true) < degree P (f.symm false)) :
    L (f.symm false) < L (f.symm true) := by
  letI : Fintype (Edge P) := Fintype.ofEquiv Bool f.symm
  let d : ℝ := degree P (f.symm true)
  let e : ℝ := degree P (f.symm false)
  let s := L (f.symm true)
  let v := L (f.symm false)
  have he : d < e := by unfold d e; exact_mod_cast hd
  have hd' : 0 < d := by unfold d; exact_mod_cast degree_pos P (f.symm true)
  have he' := hd'.trans he
  have hs : 0 < s := hL.1 _
  have hv : 0 < v := hL.1 _
  let w := (d*s + e*v)/(d+e)
  have hw : 0 ≤ w := by unfold w; positivity
  have h := (energy_support P 0 (L := fun _ => w) (K := L) (fun _ => hw)
    (fun i => (hL.1 i).le)).trans (sub_nonpos.mpr
      (energy_minimum P 0 L hL.1 hL.2 (a := fun _ => w) (fun _ => hw)))
  rw [force_apply, ← Equiv.sum_comp f.symm, Fintype.sum_bool] at h
  simp only [theta_const, Pi.sub_apply] at h
  have hle : v ≤ s := compare_mean (a := regularAngle w) hd' he
    (show 0 < 2*π by positivity) (by exact h)
  refine hle.lt_of_ne ?_
  intro hvs
  have heq : L = (fun _ => s) := by
    funext j
    obtain ⟨b,rfl⟩ := f.symm.surjective j
    cases b
    · exact hvs
    · rfl
  have htheta : ∀ i, theta P L i = 2*π := hL.2
  rw [heq] at htheta
  have h1 := htheta (f.symm true)
  have h2 := htheta (f.symm false)
  rw [theta_const] at h1 h2
  have hpos : 0 < regularAngle s :=
    pos_of_mul_pos_right (h1.symm ▸ (show 0 < 2*π by positivity)) hd'.le
  exact (mul_lt_mul_of_pos_right he hpos).ne (h1.trans h2.symm)

end CFMPA.Global
