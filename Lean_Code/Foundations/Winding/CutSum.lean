import Lean_Code.Foundations.Winding.CutFrame
import Lean_Code.Foundations.Combinatorics.OrientedLink

/-! Count each block exactly once, at the median height among its three
vertices other than the marked vertex u. -/
noncomputable section
namespace CFMP7.Winding.Cut
open Ball Ball.StarBlock Equiv Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {u v : V} {h : V → ℝ} {p : V → V3}

def neighbors (D : Ball.Complex V) (u : V) :=
  Finset.univ.filter fun v => u ≠ v ∧ ∃ t ∈ D.blocks, contains t u v

theorem ne (e : ↥(neighbors D u)) : u ≠ e.val := (mem_filter.mp e.property).2.1

def marked (D : Ball.Complex V) (u : V) :=
  D.blocks.filter fun t => u ∈ Set.range t

def middle (t : Tet V) (h : V → ℝ) (u v : V) : Prop :=
  ∃ a ∈ Set.range t, ∃ b ∈ Set.range t, a ≠ u ∧ b ≠ u ∧ (h a-h v)*(h b-h v) < 0

def test (p : V → V3) (h : V → ℝ) (u v : V) (t : Tet V) : ℝ :=
  if u ≠ v ∧ contains t u v ∧ middle t h u v then index (A p t) else 0

omit [Fintype V] in
private theorem middle_iff {a b : V} {t : Tet V}
    (ha : a ∈ Set.range t) (hb : b ∈ Set.range t) (na : a ≠ u) (nb : b ≠ u)
    (hc : ∀ i ∈ Set.range t, i = u ∨ i = v ∨ i = a ∨ i = b) :
    middle t h u v ↔ (h a-h v)*(h b-h v) < 0 := by
  refine ⟨?_,fun e => ⟨a,ha,b,hb,na,nb,e⟩⟩
  rintro ⟨i,hi,j,hj,ni,nj,lt⟩
  have iv : i ≠ v := by rintro rfl; simp at lt
  have jv : j ≠ v := by rintro rfl; simp at lt
  have ij : i ≠ j := by rintro rfl; exact (mul_self_nonneg _).not_gt lt
  rcases ((hc i hi).resolve_left ni).resolve_left iv with rfl|rfl <;>
    rcases ((hc j hj).resolve_left nj).resolve_left jv with rfl|rfl <;>
    first | contradiction | exact lt | rwa [mul_comm]

theorem cut_test (p : V → V3) (h : V → ℝ) (n : u ≠ v) (s : StarBlock D u v) :
    cut p h u v (plus n s).val (minus n s).val = test p h u v s.val := by
  let a := (plus n s).val
  let b := (minus n s).val
  have e : A p ![u,v,a,b] = A p s.val := by
    have H := Sweep.signed_det p s.val (perm n s)
    rw [(s.ends n).1,(s.ends n).2.1,(s.ends n).2.2] at H
    simpa using H
  have hm : middle s.val h u v ↔ (h a-h v)*(h b-h v) < 0 := by
    apply middle_iff (a := a) (b := b) ⟨_,rfl⟩ ⟨_,rfl⟩
      (mem_link.mp (plus n s).property).2.1.symm (mem_link.mp (minus n s).property).2.1.symm
    rintro _ ⟨i,rfl⟩
    obtain ⟨k,rfl⟩ := (perm n s).surjective i
    fin_cases k
    · exact .inl (s.ends n).2.1
    · exact .inr (.inl (s.ends n).2.2)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  change cut p h u v a b = _
  unfold test cut
  simp [n,s.inc,hm,e]

def row (p : V → V3) (h : V → ℝ) (e : ↥(neighbors D u)) : ℝ :=
  ∑ t : StarBlock D u e.val, cut p h u e.val (plus (ne e) t).val (minus (ne e) t).val

theorem row_eq (p : V → V3) (h : V → ℝ) (e : ↥(neighbors D u)) :
    row p h e = ∑ t ∈ D.blocks, test p h u e.val t := by
  unfold row
  simp_rw [cut_test]
  rw [show (∑ t : StarBlock D u e.val, test p h u e.val t.val) =
      ∑ t ∈ D.blocks.filter (fun t => contains t u e.val), test p h u e.val t from sum_attach _ _]
  apply sum_subset (filter_subset _ _)
  intro t ht hn
  simp [test,show ¬contains t u e.val from fun he => hn (mem_filter.mpr ⟨ht,he⟩)]

private theorem median {x y z : ℝ} (n₁ : x ≠ y) (n₂ : y ≠ z) (n₃ : x ≠ z) (d : ℝ) :
    (if (y-x)*(z-x) < 0 then d else 0) +
      ((if (z-y)*(x-y) < 0 then d else 0) + (if (x-z)*(y-z) < 0 then d else 0)) = d := by
  simp only [mul_neg_iff,sub_pos,sub_neg]
  split_ifs <;> first | simp; done | grind

private theorem count_one (p : V → V3) (hh : Set.InjOn h {i | i ≠ u})
    {t : Tet V} (ht : Function.Injective t) (hu : u ∈ Set.range t) :
    ∑ v, test p h u v t = index (A p t) := by
  obtain ⟨i,hi⟩ := hu
  let σ := swap 0 i
  let a := t (σ 1)
  let b := t (σ 2)
  let c := t (σ 3)
  have he : t (σ 0) = u := by simp [σ,hi]
  have hi' := ht.comp σ.injective
  have ha : a ∈ Set.range t := ⟨_,rfl⟩
  have hb : b ∈ Set.range t := ⟨_,rfl⟩
  have hc : c ∈ Set.range t := ⟨_,rfl⟩
  have na : a ≠ u := he ▸ hi'.ne (show (1:Fin 4) ≠ 0 by decide)
  have nb : b ≠ u := he ▸ hi'.ne (show (2:Fin 4) ≠ 0 by decide)
  have nc : c ≠ u := he ▸ hi'.ne (show (3:Fin 4) ≠ 0 by decide)
  have ab : a ≠ b := hi'.ne (by decide)
  have ac : a ≠ c := hi'.ne (by decide)
  have bc : b ≠ c := hi'.ne (by decide)
  have all (x) (hx : x ∈ Set.range t) : x = u ∨ x = a ∨ x = b ∨ x = c := by
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨k,rfl⟩ := σ.surjective j
    fin_cases k
    · exact .inl he
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr rfl))
  have ma := middle_iff (h := h) (v := a) hb hc nb nc all
  have mb := middle_iff (h := h) (v := b) hc ha nc na (fun x hx => by specialize all x hx; tauto)
  have mc := middle_iff (h := h) (v := c) ha hb na nb (fun x hx => by specialize all x hx; tauto)
  rw [← sum_subset (subset_univ ({a,b,c} : Finset V))]
  · rw [sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton]
    simp [test,contains,na.symm,nb.symm,nc.symm,ha,hb,hc,ma,mb,mc,
      show u ∈ Set.range t from ⟨_,he⟩]
    exact median (mt (@hh a na b nb) ab) (mt (@hh b nb c nc) bc) (mt (@hh a na c nc) ac) _
  · intro j _ hj
    unfold test
    apply if_neg
    rintro ⟨n,⟨_,hr⟩,_⟩
    simp only [mem_insert,mem_singleton] at hj
    exact hj ((all j hr).resolve_left n.symm)

theorem row_sum (D : Ball.Complex V) (p : V → V3) (hh : Set.InjOn h {i | i ≠ u}) :
    (∑ e : ↥(neighbors D u), row p h e) = ∑ t ∈ marked D u, index (A p t) := by
  simp_rw [row_eq]
  rw [sum_comm]
  unfold marked
  rw [sum_filter]
  apply sum_congr rfl
  intro t ht
  rw [show (∑ e : ↥(neighbors D u), test p h u e.val t) =
      ∑ v ∈ neighbors D u, test p h u v t from sum_attach (neighbors D u) (fun v => test p h u v t)]
  rw [sum_subset (subset_univ (neighbors D u))]
  · split
    · exact count_one p hh (D.simple _ ht) (by assumption)
    · apply sum_eq_zero
      intro v _
      simp [test,contains,show u ∉ Set.range t by assumption]
  · intro v _ hv
    unfold test
    exact if_neg (fun h => hv (mem_filter.mpr ⟨mem_univ _,h.1,t,ht,h.2.1⟩))

theorem positive_of_row_sum (hh : Set.InjOn h {i | i ≠ u})
    (hl : ((marked D u).card : ℝ) ≤ ∑ e : ↥(neighbors D u), row p h e)
    {t : Tet V} (ht : t ∈ D.blocks) (hu : u ∈ Set.range t) : 0 < A p t := by
  rw [row_sum D p hh] at hl
  by_contra! hn
  have he : (∑ s ∈ marked D u, index (A p s)) < ∑ _s ∈ marked D u, (1:ℝ) := by
    apply sum_lt_sum
    · intro s _
      unfold index
      split_ifs <;> norm_num
    · refine ⟨t,mem_filter.mpr ⟨ht,hu⟩,?_⟩
      rw [index,if_neg hn.not_gt]
      split <;> norm_num
  simp at he
  exact he.not_ge hl

end CFMP7.Winding.Cut
