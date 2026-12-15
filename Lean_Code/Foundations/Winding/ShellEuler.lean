import Lean_Code.Foundations.Combinatorics.Shellable
import Lean_Code.Foundations.Winding.CutEuler
import Lean_Code.Foundations.Winding.CutRow

/-! Local Euler inequality by combinatorial shelling. The weight
at an old vertex cannot decrease. Every incident new block contributes
a fresh neighbour or converts an old boundary edge into an inner edge. -/
namespace CFMP7.Winding.Cut
open Ball Finset Combinatorics
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {D E : Ball.Complex V} {t : Tet V} {u v : V}

def cost (D : Ball.Complex V) (u v : V) : ℕ :=
  if v ∈ neighbors D u then if rim D u v then 1 else 2 else 0

def Bound (D : Ball.Complex V) := ∀ u, (marked D u).Nonempty →
  (marked D u).card + 2 ≤ ∑ v, cost D u v

theorem Bound.disk (h : Bound D) (hq : Qualified D) (u : V) : DiskEuler D u := by
  obtain ⟨v,z,ho⟩ := hq.2.1 u
  obtain ⟨_,_,_,s,hs,hh,_⟩ := ho.1
  have H := h u ⟨s,mem_filter.mpr ⟨hs,hh.1⟩⟩
  have eq : ∑ v, cost D u v =
      ∑ v ∈ neighbors D u, if rim D u v then 1 else 2 := by
    rw [← sum_subset (subset_univ (neighbors D u)) (f:=cost D u)
      (fun i _ hi => if_neg hi)]
    exact sum_congr rfl fun v hv => if_pos hv
  rw [eq,← sum_attach] at H
  exact H

private theorem first (ht : t ∈ E.blocks) (hu : u ∈ Set.range t)
    (hs : (marked E u).card ≤ 1) : (marked E u).card + 2 ≤ ∑ v, cost E u v := by
  let S := (Finset.univ.image t).erase u
  have he : S.card = 3 := by
    unfold S
    rw [card_erase_of_mem (by simpa using hu),
      card_image_of_injective _ (E.simple _ ht)]
    simp
  have hn : ∀ i ∈ S, 1 ≤ cost E u i := by
    intro i hi
    have hm : i ≠ u ∧ i ∈ Set.range t := by simpa [S] using hi
    have hh : i ∈ neighbors E u :=
      mem_filter.mpr ⟨mem_univ _,hm.1.symm,t,ht,hu,hm.2⟩
    rw [cost,if_pos hh]; split <;> decide
  have hh := (sum_le_sum hn).trans (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _))
  simp [he] at hh
  omega

private theorem old (hb : E.blocks = insert t D.blocks)
    (ho : ∀ a b, contains t a b → ¬inner D a b) (x y : V) :
    cost D x y ≤ cost E x y := by
  by_cases hn : y ∈ neighbors D x
  · obtain ⟨n,s,hs,hxy⟩ := (mem_filter.mp hn).2
    have hh : y ∈ neighbors E x :=
      mem_filter.mpr ⟨mem_univ _,n,s,by rw [hb]; exact mem_insert_of_mem hs,hxy⟩
    rw [cost,cost,if_pos hn,if_pos hh]
    by_cases hr : rim D x y
    · rw [if_pos hr]; split <;> decide
    have hne : ¬contains t x y := fun h => ho _ _ h ⟨n,⟨s,hs,hxy⟩,hr⟩
    have he : ¬rim E x y := by
      rintro ⟨z,⟨_,hx,hy,_⟩,r,⟨hm,hc,hz⟩,uniq⟩
      have hh : r ∈ D.blocks := (mem_insert.mp (show r ∈ insert t D.blocks from hb ▸ hm)).resolve_left (fun h => hne (h ▸ hc))
      apply hr
      refine ⟨z,⟨n,hx,hy,r,hh,hc,hz⟩,r,⟨hh,hc,hz⟩,?_⟩
      rintro a ⟨ha,h1,h2⟩
      exact uniq a ⟨by rw [hb]; exact mem_insert_of_mem ha,h1,h2⟩
    rw [if_neg hr,if_neg he]
  · rw [cost,if_neg hn]
    exact Nat.zero_le _

private theorem grow (h : Bound D) (hb : E.blocks = insert t D.blocks)
    (ho : ∀ a b, contains t a b → ¬inner D a b)
    (hg : ∀ a ∈ Set.range t, ∃ b, cost D a b < cost E a b) : Bound E := by
  intro u hu
  have hm := Finset.sum_le_sum (s:=Finset.univ) (fun v _ => old hb ho u v)
  have he : t ∈ E.blocks := by rw [hb]; simp
  by_cases hn : u ∈ Set.range t
  · have eq : marked E u = insert t (marked D u) := by
      simp only [marked,hb,filter_insert,if_pos hn]
    by_cases hu' : (marked D u).Nonempty
    · obtain ⟨v,hv⟩ := hg u hn
      have hh := Finset.sum_lt_sum (s:=Finset.univ) (fun v _ => old hb ho u v)
        ⟨v,mem_univ _,hv⟩
      have hi := h u hu'
      rw [eq]
      have := Finset.card_insert_le t (marked D u)
      omega
    · rw [not_nonempty_iff_eq_empty.mp hu'] at eq
      exact first he hn (by simp [eq])
  · have eq : marked E u = marked D u := by simp only [marked,hb,filter_insert,if_neg hn]
    rw [eq] at hu ⊢
    exact (h u hu).trans hm

private theorem fresh_edge {a b : V} (ht : t ∈ E.blocks)
    (hr : contains t a b) (hne : a ≠ b) (hf : ∀ s ∈ D.blocks, ¬contains s a b) :
    cost D a b < cost E a b := by
  have hn : b ∉ neighbors D a := by
    intro hh
    obtain ⟨_,s,hs,h⟩ := (mem_filter.mp hh).2
    exact hf _ hs h
  have hm : b ∈ neighbors E a := mem_filter.mpr ⟨mem_univ _,hne,t,ht,hr⟩
  rw [cost,cost,if_neg hn,if_pos hm]; split <;> decide

private theorem close_edge {a b : V} (hr : rim D a b) (hi : inner E a b) :
    cost D a b < cost E a b := by
  have hm : b ∈ neighbors E a := mem_filter.mpr ⟨mem_univ _,hi.1,hi.2.1⟩
  rw [cost,cost,if_pos hm,if_neg hi.2.2]
  split <;> simp

omit [Fintype V] in
private theorem face_forbids {a b c : V} (ho : outer D a b c) (x y : V)
    (hx : x ∈ ({a,b,c} : Set V)) (hy : y ∈ ({a,b,c} : Set V)) : ¬inner D x y := by
  intro hi
  obtain ⟨hne,_,hr⟩ := hi
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> subst x <;> subst y <;> try contradiction
  all_goals
    apply hr
    first | exact ⟨_,ho⟩ | skip
  all_goals
    unfold rim
    unfold outer face contains at ho ⊢
    try simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho
    first | exact ⟨a, by simp only [and_assoc,and_left_comm,and_comm,ne_comm]; exact ho⟩
          | exact ⟨b, by simp only [and_assoc,and_left_comm,and_comm,ne_comm]; exact ho⟩
          | exact ⟨c, by simp only [and_assoc,and_left_comm,and_comm,ne_comm]; exact ho⟩

private theorem cap_bound {a b c d : V} (h : Bound D) (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) : Bound E := by
  have ht : t ∈ E.blocks := by rw [hb]; simp
  have hdn : d ∉ ({a,b,c} : Set V) := by
    obtain ⟨s,hs,⟨ha,hb⟩,hc⟩ := hf.1.2.2.2
    intro hd
    apply fresh s hs
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hd
    rcases hd with rfl|rfl|rfl <;> assumption
  have hmem {x} (hx : x ∈ Set.range t) : x ∈ ({a,b,c} : Set V) ∨ x = d := by
    rw [hr] at hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx ⊢
    tauto
  apply grow h hb
  · rintro x y ⟨hx,hy⟩ ⟨hn,⟨s,hs,hxy⟩,hh⟩
    exact face_forbids hf x y ((hmem hx).resolve_right (fun h => fresh s hs (h ▸ hxy.1)))
      ((hmem hy).resolve_right (fun h => fresh s hs (h ▸ hxy.2))) ⟨hn,⟨s,hs,hxy⟩,hh⟩
  · intro x hx
    rcases hmem hx with h|rfl
    · exact ⟨d,fresh_edge ht ⟨hx,by rw [hr];simp⟩ (fun e => hdn (e ▸ h))
        (fun s hs h => fresh _ hs h.2)⟩
    · exact ⟨a,fresh_edge ht ⟨hx,by rw [hr];simp⟩
        (by intro e; apply hdn; rw [e];simp) (fun s hs h => fresh _ hs h.1)⟩

set_option maxHeartbeats 600000 in
private theorem hinge_bound {a b c d : V} (h : Bound D)
    (hc : outer D a b c) (hd : outer D a b d)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s c d)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d})
    (hs : inner E a b) : Bound E := by
  have ht : t ∈ E.blocks := by rw [hb]; simp
  have hcd : c ≠ d := by
    obtain ⟨s,hs,_,h⟩ := hc.1.2.2.2
    exact fun e => fresh s hs ⟨h,e ▸ h⟩
  apply grow h hb
  · rintro x y ⟨hx,hy⟩ hin
    rw [hr] at hx hy
    have h1 := face_forbids hc x y
    have h2 := face_forbids hd x y
    obtain ⟨s,hm,hxy⟩ := hin.2.1
    have h3 : ¬(x = c ∧ y = d) := fun hh => fresh _ hm ⟨hh.1 ▸ hxy.1,hh.2 ▸ hxy.2⟩
    have h4 : ¬(x = d ∧ y = c) := fun hh => fresh _ hm ⟨hh.2 ▸ hxy.2,hh.1 ▸ hxy.1⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy h1 h2
    tauto
  · intro x hx
    rw [hr] at hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with hx|hx|hx|hx <;> subst x
    · exact ⟨b,close_edge ⟨c,hc⟩ hs⟩
    · have h' : outer D b a c ∧ inner E b a := by
        refine ⟨?_,rev_inner hs⟩
        unfold outer face contains at hc ⊢
        simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hc ⊢
        exact hc
      exact ⟨a,close_edge ⟨c,h'.1⟩ h'.2⟩
    · exact ⟨d,fresh_edge ht (by simp [contains,hr]) hcd fresh⟩
    · exact ⟨c,fresh_edge ht (by simp [contains,hr]) hcd.symm
        (fun s h hdc => fresh s h ⟨hdc.2,hdc.1⟩)⟩

theorem shell_bound (hs : Shellable D) : Bound D := by
  induction hs with
  | @single D t hb =>
    intro u hu
    obtain ⟨s,hs⟩ := hu
    obtain ⟨ht,h⟩ := mem_filter.mp hs
    apply first ht h
    exact (card_filter_le _ _).trans (by rw [hb,card_singleton])
  | cap _ hf fresh hb hr ih => exact cap_bound ih hf fresh hb hr
  | hinge _ hc hd fresh hb hr sealed ih => exact hinge_bound ih hc hd fresh hb hr sealed

theorem disk_of_shell (hs : Shellable D) (hq : Qualified D) (u : V) :
    DiskEuler D u := (shell_bound hs).disk hq u

end
end CFMP7.Winding.Cut

