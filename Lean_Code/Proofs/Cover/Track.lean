import Lean_Code.Proofs.Cover.Ends

/-! R2 §5. Retain the first 4 - valence private vertices. If the
actual target exceeds 7 this leaves an unused interval at the right,
whose adjacency must not be used by the propagation rule. -/
noncomputable section
namespace CFMPA.Cover.Lane
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Physical
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
  (s : Stage.Rise prev aux) (r : Ray prev.ball)


def pick (i : ℕ) := if i = r.last then top s r else i

theorem pick_le {i : ℕ} (hi : i ≤ r.last) : pick s r i ≤ top s r := by
  unfold pick
  have := enough s r
  split <;> omega

theorem pick_inj {i j : ℕ} (hi : i ≤ r.last) (hj : j ≤ r.last) :
    pick s r i = pick s r j ↔ i = j := by
  have := enough s r
  unfold pick
  split_ifs <;> omega

theorem pick_inner {i : ℕ} (hi : i ≤ r.last) :
    (0 < pick s r i ∧ pick s r i < top s r) ↔ r.inner i := by
  unfold pick Ray.inner
  have := enough s r
  split <;> omega

theorem pick_step {i j : ℕ} (hi : i ≤ r.last) (hj : j ≤ r.last) (u : Bool)
    (h : StepTo (pick s r i) (pick s r j) u) : StepTo i j u := by
  have := enough s r
  cases u <;> simp only [StepTo,pick,Bool.false_eq_true,if_false,if_true] at h ⊢ <;>
    split_ifs at h <;> omega

theorem pick_end (u : Bool) : pick s r (r.apex u) = endPos (top s r) u := by
  have := gap r
  cases u <;> simp [pick,Ray.apex,endPos,show 0 ≠ r.last by omega]

theorem pick_cost (b : Bool) {i : ℕ} (hi : i ≤ r.last) :
    valence aux.ball (s.inc (r.endAt b)) (pt s r (pick s r i)) =
      if i = 0 ∨ i = r.last then 3 else 2 := by
  rw [price_at s r b (pick_le s r hi)]
  have := enough s r
  have := gap r
  unfold pick
  split_ifs <;> omega

theorem end_of_not_inner {i : ℕ} (hi : i ≤ r.last) (h : ¬r.inner i) :
    ∃ b, i = r.apex b := by
  unfold Ray.inner at h
  rcases (show i = 0 ∨ i = r.last by omega) with h|h
  · exact ⟨false,h⟩
  exact ⟨true,h⟩

theorem pick_private {i : ℕ} (hi : r.inner i) :
    pt s r (pick s r i) ∈ s.layer.L (axis s r) := by
  obtain ⟨a,b⟩ := (pick_inner s r hi.2.le).mpr hi
  exact private_at s r a b

theorem collide {r t : Ray prev.ball} {i j : ℕ} (hi : i ≤ r.last) (hj : j ≤ t.last)
    (he : pt s r (pick s r i) = pt s t (pick s t j)) :
    r.edge = t.edge ∨ ∃ b e, i = r.apex b ∧ j = t.apex e ∧ r.tri b = t.tri e := by
  by_cases a : r.inner i
  · exact .inl (same s (s.layer.port_index (pick_private s r a)
      (he.symm ▸ point s t (pick_le s t hj))))
  by_cases b : t.inner j
  · exact .inl (same s (s.layer.port_index (pick_private s t b)
      (he ▸ point s r (pick_le s r hi))).symm)
  obtain ⟨u,rfl⟩ := end_of_not_inner r hi a
  obtain ⟨v,rfl⟩ := end_of_not_inner t hj b
  rw [pick_end,pick_end,end_pt,end_pt] at he
  exact .inr ⟨_,_,rfl,rfl,(tri_eq s).mpr (s.layer.r.injective he)⟩

theorem mixed {r t : Ray prev.ball} (b u : Bool) {i j : ℕ}
    (hi : i ≤ r.last) (hj : j ≤ t.last)
    (he : (spur s r b (pick s r i)).side u = pt s t (pick s t j)) :
    r.inner i ∨ t.inner j := by
  by_contra! h
  obtain ⟨k,hk⟩ := one_private s r b u (pick_le s r hi)
    (mt (pick_inner s r hi).mp h.1)
  obtain ⟨v,rfl⟩ := end_of_not_inner t hj h.2
  rw [he,pick_end,end_pt] at hk
  exact s.layer.apart _ _ hk _ rfl

theorem touch {r t : Ray prev.ball} (b u : Bool) {i j : ℕ}
    (hi : r.inner i) (hj : j ≤ t.last)
    (he : (spur s r b (pick s r i)).side u = pt s t (pick s t j)) :
    r.edge = t.edge ∨ ∃ v, t.apex v = j ∧ pt s t (pick s t j) = pt s r (pick s r (r.apex u)) := by
  have p := pick_private s r hi
  have H := pick_le s r hi.2.le
  have q := (s.layer.private_port_iff s.full s.done p (corner s r b)).mp (third s r b u H)
  rw [he] at q
  by_cases a : t.inner j
  · exact .inl (same s (s.layer.port_index (pick_private s t a) q.right).symm)
  obtain ⟨v,rfl⟩ := end_of_not_inner t hj a
  right
  refine ⟨v,rfl,?_⟩
  obtain ⟨h0,h1⟩ := (pick_inner s r hi.2.le).mpr hi
  have endpoint : ∀ k, k ≤ top s r → pt s t (pick s t (t.apex v)) = pt s r k →
      k = 0 ∨ k = top s r := by
    intro k hk heq
    by_contra! bad
    have Hk := private_at s r (i := k) (by omega) (by omega)
    rw [← heq,pick_end,end_pt] at Hk
    exact s.layer.apart _ _ Hk _ rfl
  rw [pick_end s r]
  cases u
  · rw [(spur_spec s r b H).2.2.1 h0] at he
    have := endpoint _ (by omega) he.symm
    rw [←he,show pick s r i - 1 = 0 by omega]
    rfl
  rw [(spur_spec s r b H).2.2.2 h1] at he
  have := endpoint _ (by omega) he.symm
  rw [←he,show pick s r i + 1 = top s r by omega]
  rfl

def build : Track prev.ball aux.ball s.inc where
  pt r i := pt s r (pick s r i)
  child r b i := spur s r b (pick s r i)
  fresh r i hi h := s.layer.port_new (point s r (pick_le s r hi)) (s.old.mpr h)
  face r i hi := face_at s r (pick_le s r hi)
  first r b i hi := (spur_spec s r b (pick_le s r hi)).1
  second r b i hi := (spur_spec s r b (pick_le s r hi)).2.1
  price r b i hi := pick_cost s r b hi
  distinct r i j hi hj h := (pick_inj s r hi hj).mp (inj s r (pick_le s r hi) (pick_le s r hj) h)
  collision _ _ _ _ hi hj h := collide s hi hj h
  one_inner _ _ b _ _ u hi hj he := mixed s b u hi hj he
  adjacent _ _ b _ _ u hi hj he := touch s b u hi hj he
  order r b i j u hi hj he := by
    have h := face_from s r b u (pick_le s r hi) (pick_le s r hj) he
    refine ⟨pick_step s r hi hj u h,face_to s r b (!u) (pick_le s r hj) (pick_le s r hi) ?_⟩
    cases u <;> exact h
  opposite r t b c u v ne eq hc := by
    rw [pick_end,pick_end]
    exact ⟨other_side s ne eq hc,(other_side s ne.symm eq.symm hc.symm).symm⟩
  other r b i u hi := side_new s r b u (pick_le s r hi)

end CFMPA.Cover.Lane

namespace CFMPA.Cover
open CFMP7 CFMP7.Combinatorics.StepTower CFMPA.Quant.Physical
theorem track {T : Type} [Fintype T] {Q : Flags.Pairing T} {prev aux : Stage Q}
    (s : Stage.Rise prev aux) : Nonempty (Track prev.ball aux.ball s.inc) := ⟨Lane.build s⟩
end CFMPA.Cover
