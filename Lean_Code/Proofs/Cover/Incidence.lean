import Lean_Code.Proofs.Cover.Tiles

/-! R2 §3 lines 378–385. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec
open Set Function Truncated Layers

attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) {src : Stage A} (s : Series A)

theorem code_missing {b c : src.Cell} (hne : b ≠ c) :
    ∃ i, code r b i ∉ range (code r c) := by
  by_contra! h
  have he : range (code r b) = range (code r c) := eq_of_subset_of_ncard_le
    (by rintro _ ⟨i,rfl⟩;exact h i)
    (by rw [ncard_range_of_injective (code r c).injective,ncard_range_of_injective (code r b).injective])
  rw [code_range,code_range,Truncated.support,Truncated.support,range_comp,range_comp] at he
  exact hne (Subtype.ext (src.ball.once _ b.property _ c.property (image_injective.mpr src.code.injective he)))

theorem across_face {b c : src.Cell} (hne : b ≠ c) (i : Idx)
    (hit : ∀ j, j ≠ i → code r b j ∈ range (code r c)) :
    (tet c).1 = P.mate (tet b).1 i ∧
      ∀ j, j ≠ i → code r b j = code r c (P.label (tet b).1 i j) := by
  have near : src.Neighbors b c (r.σ (tet b) i) := by
    refine ⟨hne,fun k hk => ?_⟩
    obtain ⟨j,rfl⟩ := (r.σ (tet b)).surjective k
    obtain ⟨l,hl⟩ := hit j (fun e => hk (congrArg _ e))
    rw [← vert_range r c]
    exact ⟨l,src.code.injective hl⟩
  obtain ⟨eq,pts⟩ := src.across near
  have he : tet c = (Q P).mate (tet b) i :=
    (congrArg (Component.mark A).label eq.symm).trans (r.same (tet b) i).1
  refine ⟨congrArg Prod.fst he,fun j ji => congrArg src.code ?_⟩
  have H := pts _ ((r.σ (tet b)).injective.ne ji)
  rw [(Component.mark A).transport] at H
  refine H.trans (congrArg (src.verts c) ?_)
  rw [he]
  exact (r.same (tet b) i).2 j

def pos (b : src.Cell) (i j : Idx) : SlotAt (Sheet A) :=
  (src.tag b,Glue.index (r.σ (tet b) i) (r.σ (tet b) j))

theorem below_pos (b : src.Cell) {i j : Idx} (hne : i ≠ j) :
    slotBelow r (Component.mark A) (pos r b i j) = ((tet b).1,Glue.index i j) := by
  change down (r.symm.slot (tet b,Glue.index (r.σ (tet b) i) (r.σ (tet b) j))) = _
  rw [← r.slot_index (tet b) i j hne,r.slot_left]
  rfl

theorem same_pair (hf : NoFlip P) {n : ℕ} (b c : (s.stage n).Cell)
    (he : (tet b).1 = (tet c).1) {i j k l : Idx} (ne : i ≠ j) (ne' : k ≠ l)
    (hi : code r b i = code r c k) (hj : code r b j = code r c l)
    (eq : Glue.index i j = Glue.index k l) : b = c := by
  let src := s.stage n
  have h : edgeAt (restricted A) (pos r b i j) = edgeAt (restricted A) (pos r c k l) :=
    src.sameEdge b c _ _ _ _ ((r.σ (tet b)).injective.ne ne)
      (src.code.injective hi) (src.code.injective hj)
  have heq := lift_inj r (Component.mark A) hf (Component.unbranched A) h
    (by rw [below_pos r b ne,below_pos r c ne',he,eq])
  exact s.tag_injective n (congrArg Prod.fst heq)

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 1500000 in
theorem agree_pair (hf : NoFlip P) {n : ℕ} (b c : (s.stage n).Cell)
    (he : (tet b).1 = (tet c).1) (x : Model)
    (hx : extend (code r b) x = extend (code r c) x)
    {i j : Idx} (ne : i ≠ j) (hi : x.val i = 0) (hj : x.val j = 0) : b = c := by
  obtain ⟨a,d,ne',ha,hd⟩ := two_positive (extend_mem (code r b) x).1
  have hd' := hd
  have ha' := ha
  rw [hx] at ha' hd'
  obtain ⟨p,hp⟩ := (extend_mem (code r b) x).2 a ha.ne'
  obtain ⟨q,hq⟩ := (extend_mem (code r b) x).2 d hd.ne'
  obtain ⟨k,hk⟩ := (extend_mem (code r c) x).2 a ha'.ne'
  obtain ⟨l,hl⟩ := (extend_mem (code r c) x).2 d hd'.ne'
  have npq : p ≠ q := by rintro rfl;exact ne' (hp.symm.trans hq)
  have nkl : k ≠ l := by rintro rfl;exact ne' (hk.symm.trans hl)
  have bit : ∀ i j p q k l : Fin 4, i ≠ j → p ≠ q → k ≠ l →
      p ≠ i → p ≠ j → q ≠ i → q ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
      Glue.index p q = Glue.index k l := by decide +kernel
  apply same_pair r s hf b c he npq nkl (hp.trans hk.symm) (hq.trans hl.symm)
  rw [← hp,eval] at ha
  rw [← hq,eval] at hd
  rw [← hk,eval] at ha'
  rw [← hl,eval] at hd'
  apply bit _ _ _ _ _ _ ne npq nkl <;> rintro rfl <;> linarith

end CFMPA.Cover.Charts
