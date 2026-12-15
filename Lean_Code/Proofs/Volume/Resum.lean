import Lean_Code.Proofs.Volume.Coefficient
import Lean_Code.Proofs.Hessian.Series

/-! R2 2258–2262: sum the absolutely convergent recurrence by degree. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

variable {T : Type} [Fintype T] {P : Pairing T} {Y : Edge P → ℝ}
  {ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ}

theorem productSum {A B : Type} {f : A → ℝ} {g : B → ℝ} {a b : ℝ} (hf : HasSum f a)
    (hg : HasSum g b) : HasSum (fun p : A × B => f p.1 * g p.2) (a*b) :=
  hf.mul hg (hf.summable.norm.mul_norm hg.summable.norm).of_norm

theorem meanSum {A : Type} {f : SlotAt T → A → ℝ} {v : SlotAt T → ℝ}
    (h : ∀ s, HasSum (f s) (v s)) (e : Edge P) :
    HasSum (fun n => mean P (fun s => f s n) e) (mean P v e) :=
  (hasSum_sum (s:=slots P e) (fun s _ => h s)).div_const _

theorem collect {f : Ix → ℝ} {a : ℝ} (hf : HasSum f a) (hz : ∀ i : Ix, i.2.1 = 0 → f i = 0) :
    HasSum (fun n => ∑ i ∈ bucket n, f i) a := by
  refine (hf.tsum_fiberwise grade).congr_fun fun n => ?_
  rw [tsum_subtype]
  rw [tsum_eq_sum (s:=bucket n)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    symm
    exact Set.indicator_of_mem (show i ∈ grade ⁻¹' {n} from (mem_bucket.mp hi).2) f
  · intro i hi
    by_cases h : i ∈ grade ⁻¹' ({n}:Set ℕ)
    · rw [Set.indicator_of_mem h]
      exact hz i (Nat.eq_zero_of_not_pos fun hpos => hi (mem_bucket.mpr ⟨hpos,h⟩))
    exact Set.indicator_of_notMem h _

def W (P : Pairing T) (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (Y : Edge P → ℝ)
    (e : Edge P) := ∑' k, w P ψ Y k e

def rows (P : Pairing T) (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (Y : Edge P → ℝ)
    (t : T) (n : ℕ × ℕ) : Six :=
  pull P (fun e => Y e * (w P ψ Y n.1 e * w P ψ Y n.2 e)) t

abbrev Words := Σ j : ℕ, Fin j → ℕ × ℕ

theorem fixed_point (hz : ∀ i, ψ i 0 = 0) (hw : ∀ e, Summable (fun k => w P ψ Y k e))
    {R : SlotAt T → ℝ}
    (hh : ∀ s : SlotAt T, HasSum (fun p : Words => ψ s.2 p.1
      (fun a => rows P ψ Y s.1 (p.2 a))) (1 - R s)) (e : Edge P) :
    W P ψ Y e * mean P R e = 1 := by
  have H : HasSum (fun i => term P ψ Y (w P ψ Y) i e)
      (W P ψ Y e * mean P (fun s => 1 - R s) e) :=
    productSum (hw e).hasSum (meanSum hh e)
  have hc := collect H (by
    rintro ⟨n,j,u⟩ h
    change j = 0 at h
    subst j
    simp [term,hz,mean])
  have hs : HasSum (fun k => w P ψ Y k e) (1 + W P ψ Y e * mean P (fun s => 1 - R s) e) := by
    refine ((hasSum_ite_eq (0:ℕ) (1:ℝ)).add hc).congr_fun fun n => ?_
    cases n with
    | zero =>
      have h0 : bucket 0 = ∅ := by
        ext i
        simp [bucket,box]
      simp [h0]
    | succ k => simp [w_succ]
  have he : W P ψ Y e = 1 + W P ψ Y e * mean P (fun s => 1 - R s) e := hs.tsum_eq
  rw [mean_sub P (fun _ => 1) R,mean_const] at he
  linarith only [he]

end CFMPA.Volume.Series
