import Lean_Code.Interfaces.PoleStep
import Lean_Code.Proofs.Cover.ActualFlow

/-! R2 Lemma displace. Every finite-energy flow on actual lifted edges
satisfies both estimates, independently of the splitting schedule. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMPA.Cover
open scoped Classical
attribute [local instance] Flow.finite
variable {W : Type} {n : W → V4} {a b i j : W} (p : Poles n a b)
  (hn : WallNormals n)
include hn

theorem charges : Summable (fun i => (p.h i)^2) ∧ Summable (fun i => (p.ψ i)^2) := by
  let S := {i | Off a b i}
  have hh := disk_widths (ι := ↥S) (z := fun i => p.z i.val) (r := fun i => p.radius i.val)
    p.height.1 (fun i => p.radius_pos hn _) (fun i => p.band hn i.property)
    (fun i j ne => p.apart_disks hn i.property j.property (fun e => ne (Subtype.ext e)))
  let f (i) := halfWidth p.z p.radius i
  have hh' : Summable (fun i : S => (f i.val)^2) := hh.1
  have hh'' : Summable (fun i : S => (spread (f i.val))^2) := hh.2
  constructor
  · have he : Summable (S.indicator (fun i => (f i)^2)) := summable_subtype_iff_indicator.mp hh'
    refine he.congr fun i => ?_
    by_cases hi : Off a b i <;> simp [h,f,S,Set.indicator,hi]
  have he : Summable (S.indicator (fun i => (spread (f i))^2)) := summable_subtype_iff_indicator.mp hh''
  refine he.congr fun i => ?_
  by_cases hi : Off a b i <;> simp [ψ,h,f,S,Set.indicator,hi,spread]

theorem r_le_h (hi : Off a b i) : p.radius i ≤ exp p.H * p.h i := by
  have hr := p.radius_pos hn i
  obtain ⟨hl,hu⟩ := p.band hn hi
  have h1 : 0 < ‖p.z i‖ + p.radius i := by positivity
  have h2 : 0 < ‖p.z i‖ - p.radius i := by linarith
  have h3 := log_le_sub_one_of_pos (div_pos h2 h1)
  rw [log_div h2.ne' h1.ne',le_sub_iff_add_le,le_div_iff₀ h1] at h3
  have h4 := mul_le_mul_of_nonneg_right hu (p.h_nonneg hn i)
  apply le_trans _ h4
  rw [h,if_pos hi,halfWidth,CFMP7.Annulus.width_eq hr.le (sub_pos.mp h2)]
  linarith only [h3]

theorem radius_sum (s : Finset W) (hs : ∀ i ∈ s, Off a b i) :
    ∑ i ∈ s, (p.ρ i)^2 ≤ exp p.H ^ 2 * ∑' i, (p.h i)^2 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((p.charges hn).1.sum_le_tsum s (fun i _ => sq_nonneg _)) (sq_nonneg _))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_pow,ρ,if_pos (hs i hi)]
  exact pow_le_pow_left₀ (p.radius_pos hn _).le (p.r_le_h hn (hs i hi)) _

variable {F : Flow W} {w : F.Mass} {k : ℕ} {S C : ℝ} (ne : a ≠ b)
  (hc : 1 ≤ C) (layers : ∀ m z, z ∈ F.G m → Off a b z)
  (links : ∀ m x, -lorentz (n (F.src m x)) (n (F.dst m x)) ≤ C)
  (good : F.Good w k) (mass : ∀ s : Finset W, ∑ v ∈ s, (F.b w v)^2 ≤ S)
include ne hc layers links good mass

theorem angular (init : ∀ x, 0 < w k x → F.src k x = i ∧ F.dst k x = j)
    (one : ∑ x, w k x = 1) :
    |(p.z j / p.z i).arg| ≤ p.ψ i + p.ψ j + 2 * ∑' v, F.b w v * p.ψ v :=
  good.radial (D := p.turn) (r := p.ρ) init one (p.coeff_pos hc)
    (fun m _ hz => p.turn_tri hn (layers m _ hz))
    (fun m x => (p.both hn hc ne (links m x)).1)
    (fun i => (p.rho_pos hn i).le) (p.psi_nonneg hn) mass (p.charges hn).2 (fun m => p.radius_sum hn _ (layers m))

theorem radial_flow (init : ∀ x, 0 < w k x → F.src k x = i ∧ F.dst k x = j)
    (one : ∑ x, w k x = 1) :
    p.radial i j ≤ p.h i + p.h j + 2 * ∑' v, F.b w v * p.h v :=
  good.radial (D := p.radial) (r := p.ρ) init one (p.coeff_pos hc)
    (fun m _ hz => p.radial_tri hn (layers m _ hz))
    (fun m x => (p.both hn hc ne (links m x)).2)
    (fun i => (p.rho_pos hn i).le) (p.h_nonneg hn) mass (p.charges hn).1 (fun m => p.radius_sum hn _ (layers m))

theorem radial_edge {l : ℕ} (hl : k ≤ l) (s : Finset (F.X l)) (q : 0 < ∑ x ∈ s, w l x)
    (ends : ∀ x ∈ s, F.src l x = i ∧ F.dst l x = j) :
    ∃ c : F.Mass, F.Good c l ∧ (∑ x, c l x = 1) ∧
      (∀ x, c l x = if x ∈ s then w l x / (∑ y ∈ s, w l y) else 0) ∧
      (∀ v, (∑ x ∈ s, w l x) * F.after l c v ≤ F.b w v) ∧
      p.radial i j ≤ p.h i + p.h j + 2 * ∑' v, F.after l c v * p.h v :=
  good.edge (D := p.radial) (r := p.ρ) hl s q ends (p.coeff_pos hc)
    (fun m _ hz => p.radial_tri hn (layers m _ hz))
    (fun m x => (p.both hn hc ne (links m x)).2)
    (fun i => (p.rho_pos hn i).le) (p.h_nonneg hn) mass (p.charges hn).1 (fun m => p.radius_sum hn _ (layers m))

end CFMPA.Quant.Axis.Poles
