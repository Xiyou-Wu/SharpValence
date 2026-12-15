import Lean_Code.Foundations.Assembly.Regular
import Lean_Code.Proofs.Local.Segment

/-! A compatible ordinary metric with a complete angle turn at one chosen edge.
Every other edge may have a cone singularity. For degree six we elongate the
chosen edge, which must occur at most once in any given tetrahedron. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Realization CFMP7.Spec Real
open scoped Classical
variable {T : Type} [Fintype T] {P : Pairing T}

def SeparateSix (P : Pairing T) : Prop :=
  ∀ t i j, degree P (read P (t,i)) = 6 → read P (t,j) = read P (t,i) → j = i

def TurnsAt (P : Pairing T) (e : Spec.Edge P) (X : Spec.Edge P → ℝ)
    (hp : ∀ i, 1 < X i) : Prop :=
  (∀ t, Ordinary (gramOf (edgeMap P) X hp t)) ∧
  ∑ s ∈ slots P e, dihedral P X s = 2 * π

omit [Fintype T] in
private theorem ordinary_criterion {X : Spec.Edge P → ℝ} (pos : ∀ i, 1 < X i)
    (t : T) (hd : 0 < Local.disc (fun i => X (read P (t,i)))) :
    Ordinary (gramOf (edgeMap P) X pos t) := by
  unfold Ordinary
  simp only [edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 1),
    edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 2),
    edge_gramOf _ _ _ _ (by decide : (0:Fin 4) ≠ 3),
    edge_gramOf _ _ _ _ (by decide : (1:Fin 4) ≠ 2),
    edge_gramOf _ _ _ _ (by decide : (1:Fin 4) ≠ 3),
    edge_gramOf _ _ _ _ (by decide : (2:Fin 4) ≠ 3)]
  exact hd

private theorem turns_six (hs : SeparateSix P) (e : Spec.Edge P) (hd : degree P e = 6) :
    ∃ (X : Spec.Edge P → ℝ) (hp : ∀ i, 1 < X i), TurnsAt P e X hp := by
  let X (i : Spec.Edge P) : ℝ := if i = e then 17/8 else 3/2
  have hp (i) : 1 < X i := by unfold X; split <;> norm_num
  have ha (t i) (h : read P (t,i) = e) :
      localSix P X (t,i) = ![17/8,3/2,3/2,3/2,3/2,3/2] := by
    have H (j) : read P (t,Slot.perm (Flags.pick i) j) = e ↔ j = 0 := by
      have he : Slot.perm (Flags.pick i) 0 = i :=
        (show ∀ k, Slot.perm (Flags.pick k) 0 = k by decide) i
      constructor
      · intro hh
        apply (Slot.perm_bijective _).1
        rw [he]
        exact hs t i _ (h.symm ▸ hd) (hh.trans h.symm)
      · rintro rfl
        rwa [he]
    funext j
    change (if read P (t,Slot.perm (Flags.pick i) j) = e then _ else _) = _
    rw [if_congr (H j) rfl rfl]
    fin_cases j <;> rfl
  refine ⟨X,hp,?_,?_⟩
  · intro t
    apply ordinary_criterion
    by_cases h : ∃ i, read P (t,i) = e
    · obtain ⟨i,hi⟩ := h
      rw [← Local.disc_perm _ i]
      change 0 < Local.disc (localSix P X (t,i))
      rw [ha t i hi]
      change 0 < Gram.delta (17/8) (3/2) (3/2) (3/2) (3/2) (3/2)
      norm_num [Gram.delta]
    · push Not at h
      simp only [X,if_neg (h _)]
      norm_num [Local.disc,Gram.delta]
  · have H (s : SlotAt T) (h : s ∈ slots P e) : dihedral P X s = π / 3 := by
      rcases s with ⟨t,i⟩
      unfold dihedral
      rw [ha _ _ (Finset.mem_filter.mp h).2]
      change Gram.angle (17/8) (3/2) (3/2) (3/2) (3/2) (3/2) = π/3
      rw [Gram.angle,← sq,Real.sqrt_sq (by norm_num [Gram.face])]
      norm_num [Gram.num,Gram.face]
      rw [← Real.cos_pi_div_three,Real.arccos_cos (by positivity) (by linarith [pi_pos])]
    rw [Finset.sum_congr rfl H, Finset.sum_const, nsmul_eq_mul, show (slots P e).card = 6 from hd]
    norm_num
    ring

theorem single_turn (hs : SeparateSix P) (e : Spec.Edge P) (hd : 6 ≤ degree P e) :
    ∃ (X : Spec.Edge P → ℝ) (hp : ∀ i, 1 < X i), TurnsAt P e X hp := by
  rcases hd.eq_or_lt with he|he
  · exact turns_six hs e he.symm
  have hd7 : (7 : ℝ) ≤ degree P e := by exact_mod_cast (show 7 ≤ degree P e by omega)
  have hd0 : (0 : ℝ) < degree P e := by linarith
  let x := 2 * π / degree P e
  have hx : 0 < x := by unfold x; positivity
  have hx' : x < π/3 := by
    unfold x
    rw [div_lt_iff₀ hd0]
    nlinarith [pi_pos]
  let a := cos x / (2*cos x - 1)
  obtain ⟨ha,hdel,hθ⟩ := Regular.regular_angle hx hx'
  let X : Spec.Edge P → ℝ := fun _ => a
  have hp : ∀ i, 1 < X i := fun _ => ha
  have H (s : SlotAt T) : dihedral P X s = x := hθ
  refine ⟨X,hp,fun t => ordinary_criterion hp t hdel,?_⟩
  simp only [H,Finset.sum_const,nsmul_eq_mul,show (slots P e).card = degree P e from rfl]
  unfold x
  field_simp

end CFMPA.Sharp
