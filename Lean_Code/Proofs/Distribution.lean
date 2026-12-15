import Lean_Code.Proofs.Physical
import Lean_Code.Proofs.Descent.Connected
import Lean_Code.Interfaces.Manifold

/-! R2 §§9–11. The geometric volume of any ordinary block with angles in
the closed upper seven-valence range (all angles strictly positive). -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Realization CFMP7.Spec CFMP7.Cell
open Density Global Volume Oct Local Real

def angleVolume (b : Cell.Six) := blockVolume (Hessian.invLength b)
def regularVolume (t : ℝ) := if t = 0 then v8 else R t

@[simp] theorem regular_zero : regularVolume 0 = v8 := if_pos rfl

theorem volume_at {b : Cell.Six} (hb : Pos7 b) :
    Hessian.invLength b ∈ Hessian.domain ∧ angle (Hessian.invLength b) = b ∧
    vol (F v8) b = angleVolume b := by
  obtain ⟨hl,ha,ho⟩ := legendre_value v8 b hb
  have hm : Hessian.invLength b ∈ Hessian.domain := by
    refine ⟨hl,?_⟩
    rw [ha]
    exact fun i => ⟨(hb i).1,by change b i < π; linarith [(hb i).2,pi_pos]⟩
  refine ⟨hm,ha,?_⟩
  rw [← ho,angleVolume,normalized_unique v8 blockVolume blockVolume_deriv regular_limit hm]
  simp only [dualValue,evalAngle,ha,obj]

variable {T : Type} [Fintype T] (P : Pairing T)

theorem regular_at (s : Seven P) (e : Edge P) :
    regular (F v8) (ell P e) = R (ell P e) := by
  apply regular_normalized v8 blockVolume blockVolume_deriv regular_limit (ell_pos P e)
  obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
  exact (beta_pos7 P s t i).2

variable [Fintype (Edge P)]

def average := (∑ e, (degree P e : ℝ)*R (ell P e))/6

theorem average_eq (s : Seven P) : avgReg P (F v8) = average P := by
  simp only [average,avgReg,regular_at P s]

theorem volume_variance :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (S : Pairing U) [Fintype (Edge S)],
      (∀ e, M ≤ (degree S e : ℝ)) → ∀ L, Geometry S L →
        |physical S L - average S - (∑ t, D (square S t))/64| ≤
          C * ∑ t, ‖square S t‖ * D (square S t) := by
  obtain ⟨M,C,hM,hC,h⟩ := Variance.variance_bound
  refine ⟨max 7 M,C,lt_of_lt_of_le hM (le_max_right _ _),hC,?_⟩
  intro U inst S inst' hs L g
  have sev : Seven S := fun e => by exact_mod_cast (max_le_iff.mp (hs e)).1
  have hu := (h S (fun e => (max_le_iff.mp (hs e)).2) L (geometry_equations S g) v8).2
  rwa [normalized S g,average_eq S sev] at hu

theorem variance_connected [PreconnectedSpace (Kernel.FixedCore P)] (s : Seven P)
    {L : Edge P → ℝ} (g : Geometry P L) :
    average P ≤ physical P L ∧
    (physical P L = average P ↔ ∀ e k, degree P e = degree P k) := by
  have ⟨h,hh⟩ := quantitative_volume P
    ((Descent.PathMetric.core_preconnected_iff P).mp inferInstance) s g
  change (∑ t, D (square P t))/300 ≤ physical P L - average P at h
  have hn := Finset.sum_nonneg (s := Finset.univ) fun t _ => D_nonneg (square P t)
  refine ⟨by linarith,fun eq => hh.mp (by change physical P L - average P = _; linarith),?_⟩
  intro he
  have hz : ∀ t, D (square P t) = 0 := by
    intro t
    apply (D_zero_iff _).mpr
    intro i j
    simp only [square,beta,pull,ell,he (read P (t,i)) (read P (t,j))]
  have e := hh.mpr he
  change physical P L - average P = (∑ t, D (square P t))/300 at e
  simpa [hz,sub_eq_zero] using e

theorem loss_eq (s : Seven P) {L : Edge P → ℝ} (g : Geometry P L) :
    loss P v8 L = physical P L - ∑ t, angleVolume (beta P t) := by
  rw [loss,normalized P g]
  exact congrArg (physical P L - ·) (Finset.sum_congr rfl fun t _ =>
    (volume_at (beta_pos7 P s t)).2.2)

namespace Family.Two
variable {U : Type} [Fintype U] {Q : Pairing U} [Fintype (Edge Q)]
theorem ex_main (f : Edge P ≃ Bool) (g : Edge Q ≃ Bool)
    (hf : atMostTwo f) (hg : atMostTwo g) (ho : ordered f) (ho' : ordered g)
    (same : N f = N g) (more : q f < q g)
    {L : Edge P → ℝ} {M : Edge Q → ℝ} (hL : Geometry P L) (hM : Geometry Q M) :
    physical P L < physical Q M :=
  ex_main_normalized f g hf hg ho ho' same more v8 blockVolume blockVolume_deriv
    regular_limit hL hM
end Family.Two
end CFMPA
