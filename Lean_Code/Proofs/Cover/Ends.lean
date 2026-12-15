import Lean_Code.Proofs.Cover.Spur

/-! Side consistency, including the two different edges that feed the
same face tip at a common old corner. -/
noncomputable section
namespace CFMPA.Cover.Lane
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Physical
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
  (s : Stage.Rise prev aux) (r : Ray prev.ball)


def endPos (m : ℕ) (u : Bool) := if u then m else 0
def near (m : ℕ) (u : Bool) := if u then m-1 else 1

theorem end_le (m : ℕ) (u : Bool) : endPos m u ≤ m := by cases u <;> simp [endPos]
theorem end_pt (u : Bool) : pt s r (endPos (top s r) u) = s.layer.r.d (tip s r u) := by
  cases u
  · exact first s r
  exact last s r

theorem end_mem (u : Bool) :
    s.layer.a (axis s r) ∈ s.layer.r.base (tip s r u) ∧
    s.layer.b (axis s r) ∈ s.layer.r.base (tip s r u) := by
  rw [base]
  rcases pair s r with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b]

theorem inward (b u : Bool) :
    (spur s r b (endPos (top s r) u)).side (!u) = pt s r (near (top s r) u) := by
  have := gap r
  have := enough s r
  cases u
  · exact (spur_spec s r b (Nat.zero_le _)).2.2.2 (by omega)
  exact (spur_spec s r b le_rfl).2.2.1 (by omega)

theorem inward_private (b u : Bool) :
    (spur s r b (endPos (top s r) u)).side (!u) ∈ s.layer.L (axis s r) := by
  rw [inward]
  have := gap r
  have := enough s r
  apply private_at <;> cases u <;> simp only [near] <;> split_ifs <;> omega

theorem outward (b u : Bool) {j : ℕ} (hj : j ≤ top s r) :
    (spur s r b (endPos (top s r) u)).side u ≠ pt s r j := by
  let t := spur s r b (endPos (top s r) u)
  have f (v : Bool) (h : t.side v ∈ s.layer.portChain (axis s r)) :
      PortAdj (s.layer.portChain (axis s r)) (s.layer.r.d (tip s r u)) (t.side v) := by
    obtain ⟨k,e⟩ := side_port s r b v (end_le (top s r) u)
    rw [end_pt] at e
    rwa [← s.layer.port_index (s.layer.port_tip_private e) h]
  obtain ⟨z,_,uniq⟩ := s.layer.port_by_side (end_mem s r u).1 (end_mem s r u).2
  intro he
  have h1 := uniq _ (f u (he.symm ▸ point s r hj))
  have h2 := uniq _ (f (!u) (s.layer.port_mem.mpr (.inr (.inr (inward_private s r b u)))))
  exact (by simp : u ≠ !u) (t.inj (h1.trans h2.symm))

theorem face_to (b u : Bool) {i j : ℕ} (hi : i ≤ top s r) (hj : j ≤ top s r)
    (h : StepTo i j u) : (spur s r b i).side u = pt s r j := by
  cases u <;> simp [StepTo] at h
  · rw [(spur_spec s r b hi).2.2.1 (by omega),show i-1=j by omega]
  rw [(spur_spec s r b hi).2.2.2 (by omega),h]

theorem face_from (b u : Bool) {i j : ℕ} (hi : i ≤ top s r) (hj : j ≤ top s r)
    (h : (spur s r b i).side u = pt s r j) : StepTo i j u := by
  have ne : i ≠ endPos (top s r) u := by
    intro he
    rw [he] at h
    exact outward s r b u hj h
  cases u
  · change i ≠ 0 at ne
    rw [(spur_spec s r b hi).2.2.1 (by omega)] at h
    have := inj s r (show i-1 ≤ top s r by omega) hj h
    simp [StepTo];omega
  change i ≠ top s r at ne
  rw [(spur_spec s r b hi).2.2.2 (by omega)] at h
  exact inj s r (show i+1 ≤ top s r by omega) hj h

theorem one_private (b u : Bool) {i : ℕ} (hi : i ≤ top s r)
    (h : ¬ (0 < i ∧ i < top s r)) :
    ∃ k, (spur s r b i).side u ∈ s.layer.L k := by
  obtain ⟨k,e⟩ := side_port s r b u hi
  refine ⟨k,?_⟩
  rcases (show i = 0 ∨ i = top s r by omega) with rfl|rfl
  · rw [first] at e
    exact s.layer.port_tip_private e
  rw [last] at e
  exact s.layer.port_tip_private e

theorem other_side {r t : Ray prev.ball} {b c u v : Bool} (ne : r.edge ≠ t.edge)
    (eq : r.tri u = t.tri v) (hc : r.endAt b = t.endAt c) :
    (spur s r b (endPos (top s r) u)).side (!u) =
      (spur s t c (endPos (top s t) v)).side v := by
  let a := spur s r b (endPos (top s r) u)
  let d := spur s t c (endPos (top s t) v)
  have ho : outer aux.ball d.c d.d (a.side (!u)) := by
    change outer aux.ball (spur s t c _).c (spur s t c _).d _
    rw [(spur_spec s t c (end_le _ v)).1,(spur_spec s t c (end_le _ v)).2.1,
      end_pt,← hc,←(tri_eq s).mp eq,← end_pt]
    exact third s r b (!u) (end_le _ u)
  obtain ⟨w,hw⟩ := d.all _ ho
  by_cases h : w = v
  · rw [h] at hw;exact hw.symm
  have hv : w = !v := by cases w <;> cases v <;> simp_all
  rw [hv] at hw
  have hp : a.side (!u) ∈ s.layer.L (axis s t) := hw ▸ inward_private s t c v
  exact (ne (same s (s.layer.separate _ _ _ (inward_private s r b u) hp))).elim

end CFMPA.Cover.Lane
