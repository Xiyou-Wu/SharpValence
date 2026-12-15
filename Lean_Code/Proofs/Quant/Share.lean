import Lean_Code.Proofs.Quant.Style

/-! R2 ch:first and hc:split. The physical choice kernel is stochastic
at every ticket and sends equal mass to both halves. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Finset
open scoped Classical

theorem share_sum (n : ℕ) (x : X n) (b : Bool) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    ∑ y : (p n).Ticket, (if y.parent = x ∧ y.role = b then share n y else 0) = 1 := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  let A := univ.filter (fun y : (p n).Ticket => y.parent = x ∧ y.role = b)
  have incl : A.image Program.Ticket.slot ⊆ range ((style n x).last+1) := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨_,rfl,_⟩ := mem_filter.mp hy
    exact mem_range.mpr (Nat.lt_succ_iff.mpr ((aligned n y.parent).1 ▸ y.le))
  have miss (i) (hi : i ∈ range ((style n x).last+1)) (h : i ∉ A.image Program.Ticket.slot) :
      (style n x).rate i = 0 := by
    by_contra hn
    have le : i ≤ (p n).last x := by rw [(aligned n x).1]; exact Nat.lt_succ_iff.mp (mem_range.mp hi)
    have ok : ∀ u, i = tip ((p n).last x) u → ¬(p n).ban x u := by
      rintro u he ⟨v,hv⟩
      rw [(aligned n x).1] at he
      rw [(aligned n x).2] at hv
      exact hn (he.symm ▸ Style.zero_on_mark hv)
    exact h (mem_image.mpr ⟨⟨x,b,i,le,ok⟩,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩,rfl⟩)
  have inj : Set.InjOn Program.Ticket.slot (↑A : Set (p n).Ticket) := by
    rintro ⟨j,c,i,hi,hu⟩ h₁ ⟨k,d,l,hl,hv⟩ h₂ e
    simp [A] at h₁ h₂
    dsimp at e
    obtain ⟨rfl,rfl⟩ := h₁
    obtain ⟨rfl,rfl⟩ := h₂
    subst l
    rfl
  rw [← sum_filter,← (style n x).normalized,← sum_subset incl miss,sum_image inj]
  refine sum_congr rfl fun y hy => ?_
  rw [share,(mem_filter.mp hy).2.1]

theorem share_first (n : ℕ) (x : X n) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    ∑ y : (p n).Ticket, (if y.role = (p n).dir y.parent ∧ y.parent = x then share n y else 0) = 1 := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  rw [← share_sum n x ((p n).dir x)]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : y.parent = x <;> simp [he]

def initial : Root → ℝ
  | none => 1
  | some (_,j) => if j = 0 ∨ j = 6 then 0.05 else 0.18

def weight (k : Option ℕ) : ∀ n : ℕ, X n → ℝ :=
  Nat.rec (fun x : Root => if root.flow x = k then initial x else 0)
    (fun n old (x : (p n).Ticket) => old x.parent * share n x)

theorem weight_nonneg (k : Option ℕ) (n) (x : X n) : 0 ≤ weight k n x := by
  induction n with
  | zero =>
    change Root at x
    change 0 ≤ if root.flow x = k then initial x else 0
    rcases x with _|⟨b,i⟩ <;> simp only [initial] <;> split_ifs <;> norm_num
  | succ n ih =>
    change (p n).Ticket at x
    exact mul_nonneg (ih x.parent) (share_nonneg n x)

theorem weight_only (k : Option ℕ) (n) (x : X n) (h : weight k n x ≠ 0) :
    (p n).flow x = k := by
  induction n with
  | zero =>
    change Root at x
    change (if root.flow x = k then initial x else 0) ≠ 0 at h
    exact of_not_not fun he => h (if_neg he)
  | succ n ih =>
    change (p n).Ticket at x
    change weight k n x.parent * share n x ≠ 0 at h
    exact ih x.parent (left_ne_zero_of_mul h)

end CFMPA.Quant.Physical
