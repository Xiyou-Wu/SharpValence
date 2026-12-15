import Lean_Code.Proofs.Volume.Dominance

/-! R2 2207–2222. The formal fixed point. Each index picks the degree
of the exterior W and the degrees of the two copies of W in each of
the j inputs to the j-linear term of 1-H. -/
noncomputable section
namespace CFMPA.Volume.Series
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global
open scoped Classical

abbrev Ix := ℕ × Σ j : ℕ, Fin j → ℕ × ℕ

def grade (i : Ix) := i.1 + ∑ t, (1 + ((i.2.2 t).1 + (i.2.2 t).2))

def box (n : ℕ) : Finset Ix :=
  Finset.range n ×ˢ ((Finset.Icc 1 n).sigma fun j =>
    Fintype.piFinset (fun _ : Fin j => Finset.range n ×ˢ Finset.range n))

def bucket (n : ℕ) := (box n).filter (fun i => grade i = n)

theorem mem_box {i : Ix} {n : ℕ} : i ∈ box n ↔
    i.1 < n ∧ (1 ≤ i.2.1 ∧ i.2.1 ≤ n) ∧ ∀ t, (i.2.2 t).1 < n ∧ (i.2.2 t).2 < n := by
  simp [box,Fintype.mem_piFinset]

theorem grade_box {i : Ix} {n : ℕ} (hj : 0 < i.2.1) (hg : grade i ≤ n) : i ∈ box n := by
  rw [mem_box]
  simp only [grade,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at hg
  refine ⟨by omega,⟨hj,by omega⟩,fun t => ?_⟩
  have ha := Finset.single_le_sum (f:=fun a => (i.2.2 a).1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)
  have hb := Finset.single_le_sum (f:=fun a => (i.2.2 a).2) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ t)
  dsimp only at ha hb
  omega

theorem mem_bucket {i : Ix} {n : ℕ} : i ∈ bucket n ↔ 0 < i.2.1 ∧ grade i = n := by
  rw [bucket, Finset.mem_filter]
  exact ⟨fun h => ⟨(mem_box.mp h.1).2.1.1,h.2⟩,fun h => ⟨grade_box h.1 h.2.le,h.2⟩⟩

theorem bucket_lt {i : Ix} {n : ℕ} (hi : i ∈ bucket n) :
    i.1 < n ∧ ∀ t, (i.2.2 t).1 < n ∧ (i.2.2 t).2 < n := by
  have h := mem_box.mp (Finset.mem_filter.mp hi).1
  exact ⟨h.1,h.2.2⟩

variable {T : Type} [Fintype T] (P : Pairing T)
  (ψ : Fin 6 → FormalMultilinearSeries ℝ Six ℝ) (Y : Edge P → ℝ)

def term (u : ℕ → Edge P → ℝ) (i : Ix) (e : Edge P) :=
  u i.1 e * mean P (fun s => ψ s.2 i.2.1 (fun t =>
    pull P (fun a => Y a * (u (i.2.2 t).1 a * u (i.2.2 t).2 a)) s.1)) e

def w : ℕ → Edge P → ℝ
  | 0 => fun _ => 1
  | k+1 => fun e => ∑ i ∈ bucket (k+1),
      term P ψ Y (fun n => if _h : n < k+1 then w n else 0) i e
termination_by n => n

@[simp] theorem w_zero (e : Edge P) : w P ψ Y 0 e = 1 := by rw [w]

theorem w_succ (k : ℕ) (e : Edge P) :
    w P ψ Y (k+1) e = ∑ i ∈ bucket (k+1), term P ψ Y (w P ψ Y) i e := by
  rw [w]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h := bucket_lt hi
  simp only [term,dif_pos h.1,dif_pos (h.2 _).1,dif_pos (h.2 _).2]

end CFMPA.Volume.Series
