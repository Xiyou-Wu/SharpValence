import Lean_Code.Foundations.Combinatorics.PrivateDegree

/-! R1 §1. A face tip meets at most three blocks along a fixed old
    incident vertex. There is one cap and at most one block from each
    of the two gap fans along that face corner. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball AxisPath Finset
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V} {a b x y v : V} {L : List V} {T : Set V}

theorem AxisPath.separate (ne : x ≠ y) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (hx : x ∉ L) (hy : y ∉ L) (hl : L ≠ []) (h : T ∈ pieces a b x y L) (ht : x ∈ T) :
    y ∉ T := by
  cases L with
  | nil => contradiction
  | cons z L =>
    simp only [List.mem_cons,not_or] at hx hy
    rw [pieces,Set.mem_insert_iff] at h
    rcases h with rfl|h
    · simp [xa,xb,ne,hx.1] at ht
    · intro hm
      have := piece_member h hm
      tauto

namespace Collar
variable (s : Collar D F I) {i : I} {j f : F}

theorem tip_neq (i : I) (j : F) :
    s.r.d j ≠ s.a i ∧ s.r.d j ≠ s.b i ∧ s.r.d j ∉ s.L i :=
  ⟨fun e => s.r.fresh _ (e.symm ▸ (s.p i).existing.1),
    fun e => s.r.fresh _ (e.symm ▸ (s.p i).existing.2.1),
    fun h => s.apart i _ h _ rfl⟩

theorem tip_end (h : T ∈ s.cells i) (ht : s.r.d j ∈ T) : j = s.f i ∨ j = s.g i := by
  obtain ⟨ha,hb,hc⟩ := s.tip_neq i j
  have H := (((piece_member h ht).resolve_left ha).resolve_left hb)
  exact H.imp (fun e => s.r.injective e) fun h => s.r.injective (h.resolve_right hc)

theorem one_tip (i : I) (j : F) :
    ∃ S : Set V, ∀ T ∈ s.cells i, s.r.d j ∈ T → T = S := by
  obtain ⟨a,b,c⟩ := s.tip_neq i j
  have ne := s.r.injective.ne (s.r.distinct (s.p i) (s.left i) (s.right i))
  by_cases hj : j = s.f i
  · subst j
    exact at_end a b ne c
  by_cases hk : j = s.g i
  · subst j
    exact at_head a b ne.symm c
  exact ⟨∅,fun _ h ht => ((s.tip_end h ht).elim hj hk).elim⟩

theorem unique_tip (hE : s.Done E) {t : Tet V} (ht : t ∈ E.blocks)
    (hj : s.r.d j ∈ Set.range t) (hf : s.r.d f ∈ Set.range t) : j = f := by
  rcases hE.blocks _ ht with ho|⟨k,hk⟩|⟨i,hi⟩
  · exact (s.r.fresh _ ⟨_,ho,hj⟩).elim
  · rw [hk,s.r.mem_cap] at hj hf
    exact s.r.injective ((hj.resolve_left (fun h => s.r.fresh _ (s.r.used h))).trans
      (hf.resolve_left (fun h => s.r.fresh _ (s.r.used h))).symm)
  obtain ⟨ha,hb,hc⟩ := s.tip_neq i (s.f i)
  obtain ⟨hd,he,hg⟩ := s.tip_neq i (s.g i)
  have hn := s.r.injective.ne (s.r.distinct (s.p i) (s.left i) (s.right i))
  have hs := AxisPath.separate hn ha hb hd he hc hg (s.positive i) hi
  rcases s.tip_end hi hj with rfl|rfl <;> rcases s.tip_end hi hf with rfl|rfl
  · rfl
  · exact (hs hj hf).elim
  · exact (hs hf hj).elim
  rfl

def PairAt (x y : V) (i : I) := (x = s.a i ∧ y = s.b i) ∨ (x = s.b i ∧ y = s.a i)

theorem one_axis (x y : V) (j : F) :
    ∃ S : Set V, ∀ i, s.PairAt x y i → ∀ T ∈ s.cells i, s.r.d j ∈ T → T = S := by
  by_cases h : ∃ i, s.PairAt x y i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨S,hS⟩ := s.one_tip i j
    refine ⟨S,fun k hk => ?_⟩
    have e : k = i := by
      unfold PairAt at hi hk
      apply s.once
      grind
    exact e.symm ▸ hS
  exact ⟨∅,fun i hi => (h ⟨i,hi⟩).elim⟩

theorem corner {i : I} (h : T ∈ s.cells i) (ht : s.r.d j ∈ T) :
    s.a i ∈ s.r.base j ∧ s.b i ∈ s.r.base j := by
  rcases s.tip_end h ht with rfl|rfl
  · rw [s.left];simp
  · rw [s.right];simp

theorem adjacent (hE : s.Done E) {t : Tet V} (ht : t ∈ E.blocks)
    (hj : s.r.d j ∈ Set.range t) (hx : Used D x) (hm : x ∈ Set.range t) :
    x ∈ s.r.base j := by
  rcases hE.blocks _ ht with ho|⟨k,hk⟩|⟨i,hi⟩
  · exact (s.r.fresh _ ⟨_,ho,hj⟩).elim
  · rw [hk,s.r.mem_cap] at hj
    have e := s.r.injective (hj.resolve_left (fun h => s.r.fresh _ (s.r.used h)))
    rw [e]
    exact s.r.old_in_cap hx (hk ▸ hm)
  · obtain ⟨ha,hb⟩ := s.corner hi hj
    rcases s.old_in_cell hi hx hm with rfl|rfl <;> assumption

theorem tip_short (hE : s.Done E) (j : F) (hx : Used D x) : valence E (s.r.d j) x ≤ 3 := by
  by_cases hv : x ∈ s.r.base j
  case neg =>
    exact valence_bound (A := ∅) (B := ∅) (C := ∅) (fun _ ht hc =>
      (hv (s.adjacent hE ht hc.1 hx hc.2)).elim)
  obtain ⟨y,z,hz⟩ : ∃ y z, s.r.base j = {x,y,z} := by
    rcases hv with rfl|rfl|rfl
    · exact ⟨s.r.b j,s.r.c j,rfl⟩
    · exact ⟨s.r.a j,s.r.c j,by ext; simp only [Roof.base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
    · exact ⟨s.r.a j,s.r.b j,by ext; simp only [Roof.base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  obtain ⟨A,hA⟩ := s.one_axis x y j
  obtain ⟨B,hB⟩ := s.one_axis x z j
  apply valence_bound (A := s.r.cap j) (B := A) (C := B)
  rintro t ht ⟨hj,hm⟩
  rcases hE.blocks _ ht with ho|⟨k,hk⟩|⟨i,hi⟩
  · exact (s.r.fresh _ ⟨_,ho,hj⟩).elim
  · rw [hk,s.r.mem_cap] at hj
    have e := s.r.injective (hj.resolve_left (fun h => s.r.fresh _ (s.r.used h)))
    exact Or.inl (e.symm ▸ hk)
  · have H := s.corner hi hj
    rw [hz] at H
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H
    have h := s.old_in_cell hi hx hm
    have hn := (s.p i).left.1.1
    have hxy : s.PairAt x y i ∨ s.PairAt x z i := by unfold PairAt;grind
    exact Or.inr (hxy.imp (fun g => hA i g _ hi hj) (fun g => hB i g _ hi hj))

end Collar
end CFMP7.Combinatorics
