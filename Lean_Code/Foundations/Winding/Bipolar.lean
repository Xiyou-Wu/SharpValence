import Lean_Code.Foundations.Winding.DiskData

/-! R2. Derive both face counts and closed cochain exactness using a
combinatorial ordering. An interior vertex is the middle vertex of two
triangles, and it has a triangle with both other vertices earlier. -/
namespace CFMP7.Winding.Radii
open scoped Classical
noncomputable section

variable {V : Type} {F : Finset (Tri V)} {E : V → V → Prop} {I S : Finset V}

structure Bipolar (F : Finset (Tri V)) (I : Finset V) where
  rank : V → ℕ
  middle : Tri V → V
  mem : ∀ t ∈ F, t.has (middle t)
  before : ∀ t ∈ F, ∃ i, t.has i ∧ rank i < rank (middle t)
  twice : ∀ i ∈ I, (F.filter fun t => middle t = i).card = 2
  lower : ∀ i ∈ I, ∃ t ∈ F, t.has i ∧ rank (middle t) < rank i

theorem Tri.has_meets {t : Tri V} {i : V} (h : t.has i) (hi : i ∈ S) : t.meets S := by
  unfold Tri.has at h
  unfold Tri.meets
  grind

theorem Tri.has_inside {t : Tri V} {i : V} (h : t.has i) (hi : t.inside S) : i ∈ S := by
  unfold Tri.has at h
  unfold Tri.inside at hi
  grind

def Bipolar.owned (b : Bipolar F I) (S : Finset V) := F.filter fun t => b.middle t ∈ S

theorem Bipolar.owned_card (b : Bipolar F I) (hi : S ⊆ I) : (b.owned S).card = 2*S.card := by
  let f (i : V) := F.filter fun t => b.middle t = i
  have he : b.owned S = S.biUnion f := by
    ext t
    simp [Bipolar.owned,f]
    grind
  have hd : Set.PairwiseDisjoint S f := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro t ht hj
    exact hij ((Finset.mem_filter.mp ht).2.symm.trans (Finset.mem_filter.mp hj).2)
  rw [he,Finset.card_biUnion hd,Finset.sum_congr rfl
    (show ∀ i ∈ S, (f i).card = 2 from fun i h => b.twice i (hi h))]
  simp [mul_comm]

theorem Bipolar.counts (b : Bipolar F I) : Counts F I := by
  constructor
  · intro S hi hn
    obtain ⟨i,hi',hmin⟩ := S.exists_min_image b.rank hn
    have hc : (F.filter fun t => b.middle t = i).Nonempty :=
      Finset.card_pos.mp (by rw [b.twice i (hi hi')]; decide)
    obtain ⟨t,ht⟩ := hc
    obtain ⟨ht,he⟩ := Finset.mem_filter.mp ht
    obtain ⟨j,hj,hlt⟩ := b.before t ht
    rw [he] at hlt
    rw [← b.owned_card hi]
    apply Finset.card_lt_card
    constructor
    · intro u hu
      obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hm,Tri.has_inside (b.mem u hm) hs⟩
    intro hsub
    have hm : t ∈ b.owned S := Finset.mem_filter.mpr ⟨ht,he.symm ▸ hi'⟩
    exact hlt.not_ge (hmin _ (Tri.has_inside hj (Finset.mem_filter.mp (hsub hm)).2))
  intro S hi hn
  obtain ⟨i,hi',hmin⟩ := S.exists_min_image b.rank hn
  obtain ⟨t,ht,hx,hlt⟩ := b.lower i (hi hi')
  rw [← b.owned_card hi]
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨hm,Tri.has_meets (b.mem u hm) hs⟩
  intro hsub
  have hm : t ∈ F.filter (fun t => t.meets S) := Finset.mem_filter.mpr ⟨ht,Tri.has_meets hx hi'⟩
  exact hlt.not_ge (hmin _ (Finset.mem_filter.mp (hsub hm)).2)

/-- The subgraph on earlier neighbors, with edges given by incident
triangles, is connected whenever it is nonempty. -/
structure LowerConnected (F : Finset (Tri V)) (E : V → V → Prop) (r : V → ℕ) : Prop where
  edge : ∀ x y z, Wedge F x y z → E x y
  reverse : ∀ x y, E x y → E y x
  distinct : ∀ x y, E x y → r x ≠ r y
  chain : ∀ x (P : V → Prop), (∃ i, E x i ∧ r i < r x ∧ P i) →
    (∀ i j, r i < r x → r j < r x → (Wedge F x i j ∨ Wedge F x j i) → P i → P j) →
    ∀ j, E x j → r j < r x → P j

variable {r : V → ℕ} {G : Type} [AddCommGroup G] {ω : V → V → G}

theorem LowerConnected.primitive (h : LowerConnected F E r)
    (hs : ∀ x y, E x y → ω y x = -ω x y)
    (ht : ∀ x y z, Wedge F x y z → ω x y + ω y z = ω x z) (n : ℕ) :
    ∃ p : V → G, ∀ x y, E x y → r x < r y → r y < n → p y - p x = ω x y := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ _ _ hn => (Nat.not_lt_zero _ hn).elim⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    have low (x y : V) (he : E x y) (hx : r x < n) (hy : r y < n) :
        p y - p x = ω x y := by
      rcases (h.distinct x y he).lt_or_gt with hxy|hyx
      · exact hp x y he hxy hy
      rw [← neg_sub, hp y x (h.reverse x y he) hyx hx,hs x y he,neg_neg]
    have step (x : V) : ∃ q : G, r x = n → ∀ i, E x i → r i < r x → p i - q = ω x i := by
      by_cases hx : ∃ i, E x i ∧ r i < r x
      · obtain ⟨a,ha,ha'⟩ := hx
        refine ⟨p a - ω x a,fun he => ?_⟩
        apply h.chain x (fun i => p i - (p a - ω x a) = ω x i)
          ⟨a,ha,ha',by abel⟩
        intro i j hi hj hw hpi
        have hh : ω x i + (p j - p i) = ω x j := by
          rcases hw with hw|hw
          · rw [low i j (h.edge _ _ _ hw.rotate) (hi.trans_eq he) (hj.trans_eq he)]
            exact ht _ _ _ hw
          rw [← neg_sub,low j i (h.edge _ _ _ hw.rotate) (hj.trans_eq he) (hi.trans_eq he),
            ← ht _ _ _ hw]
          abel
        rw [← hh,← hpi]
        abel
      exact ⟨0,fun _ i hi hlt => (hx ⟨i,hi,hlt⟩).elim⟩
    choose q hq using step
    refine ⟨fun x => if r x = n then q x else p x,?_⟩
    intro x y he hxy hy
    dsimp only
    rw [if_neg (show r x ≠ n by omega)]
    split
    · rename_i hye
      rw [← neg_sub,hq y hye x (h.reverse x y he) hxy,hs x y he,neg_neg]
    exact hp x y he hxy (by omega)

theorem LowerConnected.graph [Fintype V] (h : LowerConnected F E r) : DiskGraph F E := by
  refine ⟨h.edge,h.reverse,?_⟩
  intro G _ ω hs ht
  obtain ⟨p,hp⟩ := h.primitive hs ht (Finset.univ.sup r + 1)
  have hn (i : V) : r i < Finset.univ.sup r + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (f := r) (Finset.mem_univ i))
  refine ⟨p,fun x y he => ?_⟩
  rcases (h.distinct x y he).lt_or_gt with hxy|hyx
  · exact hp x y he hxy (hn _)
  rw [← neg_sub,hp y x (h.reverse x y he) hyx (hn _),hs x y he,neg_neg]

end
end CFMP7.Winding.Radii
