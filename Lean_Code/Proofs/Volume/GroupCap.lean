import Lean_Code.Proofs.Hessian.Caps
import Lean_Code.Proofs.Quant.Kind
import Lean_Code.Proofs.Cover.Positions

/-! R2 ch:products. We bound all positions, including leaf positions
which do not contribute to the throughput in the present generation. -/
noncomputable section
namespace CFMPA.Quant.Physical
open Finset Style
open scoped Classical

theorem ordinary_cap {a : Style} (ha : a.ordinary) {i : ℕ} (hi : i ≤ a.last) :
    a.rate i ≤ 0.46 := by
  cases a with
  | angle | radial _ => contradiction
  | _ b =>
    cases b <;> simp [Style.last] at hi <;> interval_cases i <;>
      norm_num [Style.rate,Style.value,shares]

theorem ordinary_tip {a : Style} (ha : a.ordinary) {u : Bool} (hu : a.openEnd u = true) :
    a.rate (tip a.last u) ≤ 0.27 := by
  cases a with
  | angle | radial _ => contradiction
  | _ b =>
    cases b <;> cases u <;> simp [Style.openEnd] at hu <;>
      norm_num [Style.rate,Style.value,shares,tip,Style.last]

theorem ordinary_joint {a b : Style} {u : Bool} (h : Style.Compatible a b u) :
    a.rate (tip a.last u) + b.rate (tip b.last (!u)) ≤ 0.46 := by
  have he (v : Bool) : (middle false).rate (tip (middle false).last v) = 0.16 := by
    cases v <;> norm_num [Style.rate,Style.value,shares,tip,Style.last]
  obtain ⟨ha,hb,hu,hv,hh⟩ := h
  rcases hh with rfl|rfl
  · rw [he]; linarith [ordinary_tip hb hv]
  rw [he]; linarith [ordinary_tip ha hu]

variable {n : ℕ}

def matchMass (k : Option ℕ) (n) (x : X n) :=
  ∑ y : X n, if (p n).same x y then weight k n y else 0

def matchRow (x y : (p n).Ticket) : Prop :=
  (p n).same x.parent y.parent ∧ x.role = y.role ∧ x.slot = y.slot

def rowMass (k : Option ℕ) (n) (x : (p n).Ticket) :=
  letI : Fintype (p n).Ticket := finiteX (n+1)
  ∑ y : (p n).Ticket, if matchRow x y then weight k (n+1) y else 0

theorem row_le (k : Option ℕ) (x : (p n).Ticket) :
    rowMass k n x ≤ matchMass k n x.parent * share n x := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  let A := univ.filter (matchRow x)
  let B := univ.filter ((p n).same x.parent)
  have incl : A.image Program.Ticket.parent ⊆ B := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  have inj : Set.InjOn Program.Ticket.parent (↑A : Set (p n).Ticket) := by
    rintro ⟨i,r,j,h,g⟩ hi ⟨l,s,m,e,f⟩ hl he
    obtain ⟨_,hr,hs⟩ := (mem_filter.mp hi).2
    obtain ⟨_,ht,hu⟩ := (mem_filter.mp hl).2
    have e₁ : i = l := he
    have e₂ : r = s := hr.symm.trans ht
    have e₃ : j = m := hs.symm.trans hu
    subst l s m
    rfl
  unfold rowMass matchMass
  rw [← sum_filter,← sum_filter]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => weight_nonneg k n i)) (share_nonneg n x))
  rw [sum_image inj,sum_mul]
  refine le_of_eq (sum_congr rfl fun y hy => ?_)
  obtain ⟨e,_,hs⟩ := (mem_filter.mp hy).2
  change weight k n y.parent * share n y = _
  rw [share,share,(labeled n).equal e,hs]

theorem alter (x y : (p n).Ticket) (he : (p n).equivalent x y) (hh : ¬ matchRow x y) :
    y.role = false ∧ ∃ u, x.slot = tip ((p n).last x.parent) u ∧
      y.slot = tip ((p n).last y.parent) (!u) ∧ (p n).near x.parent y.parent u := by
  obtain ⟨_,hy,u,v,hx,ht,rfl,_,_,hn⟩ := he.resolve_left hh
  exact ⟨hy,u,hx,ht,hn⟩

theorem two_rows (x y z : (p n).Ticket) (hy : (p n).equivalent x y)
    (hz : (p n).equivalent x z) (h₁ : ¬ matchRow x y) (h₂ : ¬ matchRow x z) :
    matchRow y z := by
  obtain ⟨hr,u,hu,ht,hn⟩ := alter x y hy h₁
  obtain ⟨hs,v,hv,hw,hm⟩ := alter x z hz h₂
  have huv : u = v := by
    have := (stable n).lower x.parent
    cases u <;> cases v <;> simp [tip] at hu hv ⊢ <;> omega
  subst v
  have he := (stable n).unique hn hm
  refine ⟨he,hr.trans hs.symm,?_⟩
  rw [ht,hw,((stable n).agree he).1]

theorem share_pair (hn : 0 < n) (x y : (p n).Ticket) (hy : (p n).equivalent x y)
    (hh : ¬ matchRow x y) : share n x + share n y ≤ 0.46 := by
  obtain ⟨_,u,hx,ht,he⟩ := alter x y hy hh
  rw [share,share,hx,ht,(aligned _ _).1,(aligned n y.parent).1]
  exact ordinary_joint (compatible hn he)

theorem matchMass_step (k : Option ℕ) (hn : 0 < n) (x : (p n).Ticket)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, matchMass k n i ≤ C) : matchMass k (n+1) x ≤ C * 0.46 := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  have hrow (y : (p n).Ticket) : rowMass k n y ≤ C * share n y :=
    (row_le k y).trans (mul_le_mul_of_nonneg_right (h y.parent) (share_nonneg n y))
  change (∑ y : (p n).Ticket, if (p n).equivalent x y then weight k (n+1) y else 0) ≤ _
  by_cases g : ∃ y, (p n).equivalent x y ∧ ¬ matchRow x y
  · obtain ⟨y,hy,hh⟩ := g
    calc
      _ ≤ rowMass k n x + rowMass k n y := by
        unfold rowMass
        rw [← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        have hw := weight_nonneg k (n+1) z
        by_cases he : (p n).equivalent x z
        · rw [if_pos he]
          by_cases hj : matchRow x z
          · rw [if_pos hj]; split <;> linarith
          rw [if_neg hj,if_pos (two_rows x y z hy he hh hj),zero_add]
        rw [if_neg he]
        split_ifs <;> linarith
      _ ≤ C * share n x + C * share n y := add_le_add (hrow _) (hrow _)
      _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (share_pair hn x y hy hh) hc
  have eq (y : (p n).Ticket) : (p n).equivalent x y ↔ matchRow x y :=
    ⟨fun e => Classical.byContradiction fun a => g ⟨y,e,a⟩,Or.inl⟩
  simp_rw [eq]
  exact (hrow x).trans (mul_le_mul_of_nonneg_left (ordinary_cap (ordinary hn _) (usable x).1) hc)

theorem matchMass_cap (k : Option ℕ) (n : ℕ) (x : X (n+1)) :
    matchMass k (n+1) x ≤ (if k = none then 0.212 else 0.060)*0.46^n := by
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    simpa only [show (0.06 : ℝ) = 0.060 by norm_num] using initial_cap k x
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact matchMass_step k (Nat.succ_pos n) x (by split <;> positivity) ih

theorem group_cap (k : Option ℕ) (n) (c : Position n) :
    group n (weight k (n+1)) c ≤ (if k = none then 0.212 else 0.060)*0.46^n := by
  obtain ⟨x,rfl⟩ := position_surjective n c
  refine le_trans ?_ (matchMass_cap k n x)
  letI : Fintype (p n).Ticket := finiteX (n+1)
  unfold group matchMass
  refine sum_le_sum fun y _ => ?_
  by_cases e : y.role = false ∧ position n y = position n x
  · rw [if_pos e,if_pos ((position_eq _ _ _).mp e.2.symm)]
  rw [if_neg e]
  split
  · exact weight_nonneg _ _ _
  exact le_rfl

end CFMPA.Quant.Physical

