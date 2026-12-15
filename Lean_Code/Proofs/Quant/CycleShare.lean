import Lean_Code.Proofs.Quant.CycleRoot

noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable (D : Size)

theorem aligned (n : ℕ) (x : X D n) :
    (p D n).last x = (style D n x).last ∧ (p D n).mark x = (style D n x).mark := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    change (p D n).Ticket at x
    obtain ⟨hl,hm⟩ := ih x.parent
    change (p D n).next.last x = ((style D n x.parent).spawn x.role x.slot).last ∧
      (p D n).next.mark x = ((style D n x.parent).spawn x.role x.slot).mark
    constructor
    · simp [Program.next,hl,Style.spawn_last]
    funext u v
    exact propext (by rw [Style.spawn_mark _ _ _ _ _ (hl ▸ x.le)]; simp [Program.next,hm,hl])

def share (n : ℕ) (x : (p D n).Ticket) := (style D n x.parent).rate x.slot

theorem share_nonneg (n : ℕ) (x : (p D n).Ticket) : 0 ≤ share D n x := Style.rate_nonneg _ _
theorem share_flip (n : ℕ) (x : (p D n).Ticket) : share D n x.flip = share D n x := rfl


theorem share_sum (n : ℕ) (x : X D n) (b : Bool) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    ∑ y : (p D n).Ticket, (if y.parent = x ∧ y.role = b then share D n y else 0) = 1 := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  let A := univ.filter (fun y : (p D n).Ticket => y.parent = x ∧ y.role = b)
  have incl : A.image Program.Ticket.slot ⊆ range ((style D n x).last+1) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨_,rfl,_⟩ := mem_filter.mp hy
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((aligned D n y.parent).1 ▸ y.le))
  have miss (i) (hi : i ∈ range ((style D n x).last+1)) (h : i ∉ A.image Program.Ticket.slot) :
      (style D n x).rate i = 0 := by
    by_contra hn
    have le : i ≤ (p D n).last x := by rw [(aligned D n x).1]; exact Nat.lt_succ_iff.mp (mem_range.mp hi)
    have ok : ∀ u, i = tip ((p D n).last x) u → ¬(p D n).ban x u := by
      rintro u he ⟨v,hv⟩
      rw [(aligned D n x).1] at he
      rw [(aligned D n x).2] at hv
      exact hn (he.symm ▸ Style.zero_on_mark hv)
    exact h (mem_image.mpr ⟨⟨x,b,i,le,ok⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩)
  have inj : Set.InjOn Program.Ticket.slot (↑A : Set (p D n).Ticket) := by
    rintro ⟨j,c,i,hi,hu⟩ h₁ ⟨k,d,l,hl,hv⟩ h₂ e
    simp [A] at h₁ h₂
    dsimp at e
    obtain ⟨rfl,rfl⟩ := h₁
    obtain ⟨rfl,rfl⟩ := h₂
    subst l
    rfl
  rw [← sum_filter,← (style D n x).normalized,← sum_subset incl miss,sum_image inj]
  refine sum_congr rfl fun y hy => ?_
  rw [share,(mem_filter.mp hy).2.1]

theorem share_first (n : ℕ) (x : X D n) :
    letI : Fintype (p D n).Ticket := finiteX D (n+1)
    ∑ y : (p D n).Ticket, (if y.role = (p D n).dir y.parent ∧ y.parent = x then share D n y else 0) = 1 := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  rw [← share_sum D n x ((p D n).dir x)]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : y.parent = x <;> simp [he]

def weight (k : Option ℕ) : ∀ n : ℕ, X D n → ℝ :=
  Nat.rec (fun x : Root D => if (root D).flow x = k then 1/(D.val:ℝ) else 0)
    (fun n old (x : (p D n).Ticket) => old x.parent * share D n x)

theorem weight_nonneg (k : Option ℕ) (n) (x : X D n) : 0 ≤ weight D k n x := by
  induction n with
  | zero =>
    change 0 ≤ if (root D).flow x = k then 1/(D.val:ℝ) else 0
    split <;> positivity
  | succ n ih =>
    change (p D n).Ticket at x
    exact mul_nonneg (ih x.parent) (share_nonneg D n x)

theorem weight_only (k : Option ℕ) (n) (x : X D n) (h : weight D k n x ≠ 0) :
    (p D n).flow x = k := by
  induction n with
  | zero =>
    change (if (root D).flow x = k then 1/(D.val:ℝ) else 0) ≠ 0 at h
    exact of_not_not fun he => h (if_neg he)
  | succ n ih =>
    change (p D n).Ticket at x
    change weight D k n x.parent * share D n x ≠ 0 at h
    exact ih x.parent (left_ne_zero_of_mul h)

end CFMPA.Quant.Physical.Cycle
