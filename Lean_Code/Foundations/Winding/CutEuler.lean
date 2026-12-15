import Lean_Code.Foundations.Winding.CutRim

/-! At most two boundary rows may fail to cross, namely the
minimum and maximum heights of the link. -/
noncomputable section
namespace CFMP7.Winding.Cut
open Ball Finset
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {u : V} {p : V → V3} {h : V → ℝ}

/-- The vertex-link Euler inequality. A triangulated disk has equality. -/
def DiskEuler (D : Ball.Complex V) (u : V) : Prop :=
  (marked D u).card + 2 ≤ ∑ e : ↥(neighbors D u), if rim D u e.val then 1 else 2

def rimFan (D : Ball.Complex V) (p : V → V3) (h : V → ℝ) (u v : V) :=
  ∑ a, ∑ b, if outer D v b a ∧ ∃ t ∈ D.blocks, oriented t v b a then cut p h u v a b else 0

theorem Flag.total (f : Flag p u h) (hq : Qualified D) (hp : Representative D p)
    (he : DiskEuler D u)
    (hi : ∀ e : ↥(neighbors D u), Ball.inner D u e.val → 2 ≤ row p h e) :
    ((marked D u).card : ℝ) ≤ ∑ e : ↥(neighbors D u), row p h e := by
  let E := ↥(neighbors D u)
  have ex : Nonempty E := by
    obtain ⟨v,z,ho⟩ := hq.2.1 u
    obtain ⟨n,_,_,t,ht,hu,_⟩ := ho.1
    exact ⟨⟨v,mem_filter.mpr ⟨mem_univ _,n,_,ht,hu⟩⟩⟩
  let g (e : E) := h e.val
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset E) g univ_nonempty
  obtain ⟨b,_,hb⟩ := exists_max_image (univ : Finset E) g univ_nonempty
  have inj : Function.Injective g := fun i j eq =>
    Subtype.ext (f.inj (ne i).symm (ne j).symm eq)
  have bound (e : E) : (if rim D u e.val then (1:ℝ) else 2) ≤
      row p h e + (if e = a then 1 else 0) + (if e = b then 1 else 0) := by
    by_cases hr : rim D u e.val
    · have h0 := f.rim_nonneg hq hp e hr
      rw [if_pos hr]
      by_cases ea : e = a
      · rw [if_pos ea]
        split <;> linarith
      by_cases eb : e = b
      · rw [if_pos eb,if_neg ea]; linarith
      have lo := lt_of_le_of_ne (ha e (mem_univ _)) (inj.ne (Ne.symm ea))
      have up := lt_of_le_of_ne (hb e (mem_univ _)) (inj.ne eb)
      rw [if_neg ea,if_neg eb,f.rim_one hq hp e hr ⟨a,lo⟩ ⟨b,up⟩,add_zero,add_zero]
    · have hu := hi e ⟨ne e,(mem_filter.mp e.property).2.2,hr⟩
      rw [if_neg hr]
      split_ifs <;> linarith
  have hy : ((marked D u).card : ℝ) + 2 ≤
      ∑ e : E, if rim D u e.val then (1 : ℝ) else 2 := by
    unfold DiskEuler at he
    exact_mod_cast he
  have hs := hy.trans (sum_le_sum (fun e _ => bound e))
  have delta (c : E) : (∑ e : E, if e = c then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem c (mem_univ _) (fun j _ hj => if_neg hj),if_pos rfl]
  rw [sum_add_distrib,sum_add_distrib,delta a,delta b] at hs
  linarith only [hs]

theorem Flag.positive (f : Flag p u h) (hq : Qualified D) (hp : Representative D p)
    (he : DiskEuler D u)
    (hi : ∀ e : ↥(neighbors D u), Ball.inner D u e.val → 2 ≤ row p h e)
    {t : Tet V} (ht : t ∈ D.blocks) (hu : u ∈ Set.range t) : 0 < A p t :=
  positive_of_row_sum f.inj (f.total hq hp he hi) ht hu

end CFMP7.Winding.Cut
