import Lean_Code.Foundations.Shared.Chart

/-! A finite ray sweep. A nondegenerate crossing leaves a tetrahedron
and enters its unique neighbour. Distinct trajectories cannot merge.
A single terminal cell therefore excludes double coverage. -/
namespace CFMP7.Winding.Sweep
open Finset Filter
open scoped Topology Classical
noncomputable section

variable {T : Type} {c d : T → Fin 4 → ℝ}

def val (c d : T → Fin 4 → ℝ) (r : ℝ) (t : T) (i : Fin 4) := c t i + r * d t i
def inside (c d : T → Fin 4 → ℝ) (r : ℝ) (t : T) := ∀ i, 0 < val c d r t i
def facet (c d : T → Fin 4 → ℝ) (r : ℝ) (t : T) (i : Fin 4) :=
  val c d r t i = 0 ∧ ∀ j, j ≠ i → 0 < val c d r t j


def Crossing (c d : T → Fin 4 → ℝ) (adj : T → Fin 4 → T → Fin 4 → Prop) : Prop :=
  ∀ r t i, facet c d r t i → d t i < 0 →
    ∃ s j, facet c d r s j ∧ 0 < d s j ∧ adj t i s j

def Good (c d : T → Fin 4 → ℝ) : Prop :=
  ∀ t i, d t i < 0 → ∀ j, j ≠ i → c t j * d t i ≠ c t i * d t j

def Terminal (d : T → Fin 4 → ℝ) : Prop :=
  ∀ t s, (∀ i, 0 ≤ d t i) → (∀ i, 0 ≤ d s i) → t = s

def Unique (adj : T → Fin 4 → T → Fin 4 → Prop) : Prop :=
  ∀ t i u k s j, adj t i s j → adj u k s j → t = u

variable {adj : T → Fin 4 → T → Fin 4 → Prop} {r a : ℝ} {t s : T}

def EndAt (c d : T → Fin 4 → ℝ) (r : ℝ) (t : T) :=
  (∀ i, 0 ≤ val c d r t i) ∧ (∀ i, val c d r t i = 0 → d t i < 0)

def Moves (c d : T → Fin 4 → ℝ) (adj : T → Fin 4 → T → Fin 4 → Prop)
    (r : ℝ) (t s : T) := (t = s ∧ inside c d r t) ∨ ∃ i j,
      facet c d r t i ∧ d t i < 0 ∧ facet c d r s j ∧ 0 < d s j ∧ adj t i s j

theorem transfer (hg : Good c d) (hc : Crossing c d adj) (he : EndAt c d r t) :
    ∃ u, Moves c d adj r t u := by
  by_cases h : inside c d r t
  · exact ⟨t,Or.inl ⟨rfl,h⟩⟩
  unfold inside at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have hz := hi.antisymm (he.1 i)
  have hn := he.2 i hz
  have hf : facet c d r t i := by
    refine ⟨hz,fun j hj => (he.1 j).lt_of_ne (fun hj' => ?_)⟩
    apply hg t i hn j hj
    unfold val at hz hj'
    linear_combination -(d t i) * hj' - (d t j) * hz
  obtain ⟨u,j,hu,hd,hj⟩ := hc r t i hf hn
  exact ⟨u,Or.inr ⟨i,j,hf,hn,hu,hd,hj⟩⟩

theorem transfer_inj {u : T} (hu : Unique adj)
    (ht : Moves c d adj r t u) (hs : Moves c d adj r s u) : t = s := by
  rcases ht with ⟨rfl,ht⟩|⟨i,j,_,_,hu₁,_,h1⟩ <;>
    rcases hs with ⟨rfl,hs⟩|⟨k,l,_,_,hu₂,_,h2⟩
  · rfl
  · exact ((ht l).ne' hu₂.1).elim
  · exact ((hs j).ne' hu₁.1).elim
  · have he : l = j := by by_contra h; exact (hu₁.2 _ h).ne' hu₂.1
    subst l
    exact hu _ _ _ _ _ _ h1 h2

theorem transfer_inside (h : Moves c d adj r t s) :
    ∀ᶠ b in 𝓝[>] r, inside c d b s := by
  have hpos (i) (hi : 0 < val c d r s i) : ∀ᶠ b in 𝓝[>] r, 0 < val c d b s i :=
    (show Continuous (fun b => val c d b s i) by unfold val; fun_prop).continuousWithinAt
      (Ioi_mem_nhds hi)
  apply eventually_all.mpr
  intro i
  rcases h with ⟨rfl,h⟩|⟨k,j,_,_,hs,hj,_⟩
  · exact hpos i (h i)
  by_cases he : i = j
  · subst i
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hh := hs.1
    unfold val at hh ⊢
    nlinarith only [hh,mul_lt_mul_of_pos_right (show r < b from hb) hj]
  · exact hpos i (hs.2 _ he)

private theorem end_at (ht : inside c d a t) (ha : a < r)
    (hm : ∀ i, d t i < 0 → r ≤ -c t i / d t i) : EndAt c d r t := by
  have aux (i) (hi : 0 ≤ d t i) : 0 < val c d r t i := by
    have hp := ht i
    unfold val at hp ⊢
    linarith only [hp,mul_le_mul_of_nonneg_right ha.le hi]
  constructor
  · intro i
    rcases lt_or_ge (d t i) 0 with h|h
    · unfold val
      linarith only [(le_div_iff_of_neg h).mp (hm i h)]
    · exact (aux i h).le
  · intro i hi
    exact lt_of_not_ge (fun h => (aux i h).ne' hi)

variable [Fintype T]

private def future (c d : T → Fin 4 → ℝ) (a : ℝ) :=
  Finset.univ.filter fun p : T × Fin 4 => d p.1 p.2 < 0 ∧ 0 < val c d a p.1 p.2

private theorem next (hg : Good c d) (hc : Crossing c d adj) (hu : Unique adj)
    (hf : Terminal d) (ht : inside c d a t) (hs : inside c d a s) (hne : t ≠ s) :
    ∃ b u v, inside c d b u ∧ inside c d b v ∧ u ≠ v ∧
      (future c d b).card < (future c d a).card := by
  let S := (future c d a).filter (fun p => p.1 = t ∨ p.1 = s)
  have ex : S.Nonempty := by
    by_contra h
    apply hne
    apply hf
    · intro i
      exact le_of_not_gt (fun hn => h ⟨(t,i), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hn,ht i⟩,Or.inl rfl⟩⟩)
    · intro i
      exact le_of_not_gt (fun hn => h ⟨(s,i), mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,hn,hs i⟩,Or.inr rfl⟩⟩)
  let hit (p : T × Fin 4) := -c p.1 p.2 / d p.1 p.2
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image S hit ex
  have hp' := (mem_filter.mp hp).1
  obtain ⟨hn,h0⟩ := (mem_filter.mp hp').2
  have hr : a < hit p := by
    apply (lt_div_iff_of_neg hn).mpr
    unfold val at h0
    linarith
  obtain ⟨u,hu'⟩ := transfer hg hc (end_at ht hr (fun i hi =>
    hm (t,i) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi,ht i⟩,Or.inl rfl⟩)))
  obtain ⟨v,hv'⟩ := transfer hg hc (end_at hs hr (fun i hi =>
    hm (s,i) (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi,hs i⟩,Or.inr rfl⟩)))
  obtain ⟨b,hb,hbu,hbv⟩ := ((show ∀ᶠ b in 𝓝[>] hit p, hit p < b from
    self_mem_nhdsWithin).and ((transfer_inside hu').and (transfer_inside hv'))).exists
  refine ⟨b,u,v,hbu,hbv,fun e => hne (transfer_inj hu hu' (e.symm ▸ hv')),
    Finset.card_lt_card ⟨?_,?_⟩⟩
  · intro q hq
    obtain ⟨hq1,hq2⟩ := (mem_filter.mp hq).2
    refine mem_filter.mpr ⟨mem_univ _,hq1,?_⟩
    unfold val at hq2 ⊢
    linarith only [hq2,mul_lt_mul_of_neg_right (hr.trans hb) hq1]
  · intro h
    have hh := (mem_filter.mp (h hp')).2.2
    unfold val at hh
    linarith only [hh,(div_lt_iff_of_neg hn).mp hb]

theorem single (hg : Good c d) (hc : Crossing c d adj) (hu : Unique adj)
    (hf : Terminal d) (ht : inside c d a t) (hs : inside c d a s) : t = s := by
  by_contra hn
  let P (n : ℕ) := ∃ b u v, inside c d b u ∧ inside c d b v ∧ u ≠ v ∧ (future c d b).card = n
  have he : ∃ n, P n := ⟨_, a,t,s,ht,hs,hn,rfl⟩
  obtain ⟨b,u,v,hbu,hbv,hne,hb⟩ := Nat.find_spec he
  obtain ⟨l,x,y,hx,hy,hxy,hl⟩ := next hg hc hu hf hbu hbv hne
  exact Nat.find_min he (hl.trans_eq hb) ⟨l,x,y,hx,hy,hxy,rfl⟩

end
end CFMP7.Winding.Sweep

