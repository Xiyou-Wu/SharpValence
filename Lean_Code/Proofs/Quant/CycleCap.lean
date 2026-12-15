import Lean_Code.Proofs.Quant.CycleCost

noncomputable section
namespace CFMPA.Quant.Physical.Cycle
open scoped Classical
open Finset Style
variable {D : Size}

variable {n : ℕ}

def matchMass (k : Option ℕ) (n) (x : X D n) :=
  ∑ y : X D n, if (p D n).same x y then weight D k n y else 0

def matchRow (x y : (p D n).Ticket) : Prop :=
  (p D n).same x.parent y.parent ∧ x.role = y.role ∧ x.slot = y.slot

def rowMass (k : Option ℕ) (n) (x : (p D n).Ticket) :=
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  ∑ y : (p D n).Ticket, if matchRow x y then weight D k (n+1) y else 0

theorem row_le (k : Option ℕ) (x : (p D n).Ticket) :
    rowMass k n x ≤ matchMass k n x.parent * share D n x := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  let A := univ.filter (matchRow x)
  let B := univ.filter ((p D n).same x.parent)
  have incl : A.image Program.Ticket.parent ⊆ B := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩
  have inj : Set.InjOn Program.Ticket.parent (↑A : Set (p D n).Ticket) := by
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
    (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => weight_nonneg D k n i)) (share_nonneg D n x))
  rw [sum_image inj,sum_mul]
  refine le_of_eq (sum_congr rfl fun y hy => ?_)
  obtain ⟨e,_,hs⟩ := (mem_filter.mp hy).2
  change weight D k n y.parent * share D n y = _
  rw [share,share,(labeled D n).equal e,hs]

theorem alter (x y : (p D n).Ticket) (he : (p D n).equivalent x y) (hh : ¬ matchRow x y) :
    y.role = false ∧ ∃ u, x.slot = tip ((p D n).last x.parent) u ∧
      y.slot = tip ((p D n).last y.parent) (!u) ∧ (p D n).near x.parent y.parent u := by
  obtain ⟨_,hy,u,v,hx,ht,rfl,_,_,hn⟩ := he.resolve_left hh
  exact ⟨hy,u,hx,ht,hn⟩

theorem two_rows (x y z : (p D n).Ticket) (hy : (p D n).equivalent x y)
    (hz : (p D n).equivalent x z) (h₁ : ¬ matchRow x y) (h₂ : ¬ matchRow x z) :
    matchRow y z := by
  obtain ⟨hr,u,hu,ht,hn⟩ := alter x y hy h₁
  obtain ⟨hs,v,hv,hw,hm⟩ := alter x z hz h₂
  have huv : u = v := by
    have := (stable D n).lower x.parent
    cases u <;> cases v <;> simp [tip] at hu hv ⊢ <;> omega
  subst v
  have he := (stable D n).unique hn hm
  refine ⟨he,hr.trans hs.symm,?_⟩
  rw [ht,hw,((stable D n).agree he).1]


def decay (n : ℕ) : ℝ := if n = 0 then 0.34 else 0.46

theorem single_share (x : (p D n).Ticket) : share D n x ≤ decay n := by
  cases n with
  | zero =>
    have h : x.slot ≤ 3 := x.le
    change (Style.middle false).rate x.slot ≤ 0.34
    generalize x.slot = i at *
    interval_cases i <;> norm_num [Style.rate,Style.value,shares]
  | succ n => exact ordinary_cap (ordinary x.parent) (usable x).1

theorem share_pair (x y : (p D n).Ticket) (hy : (p D n).equivalent x y)
    (hh : ¬ matchRow x y) : share D n x + share D n y ≤ decay n := by
  obtain ⟨_,u,hx,ht,he⟩ := alter x y hy hh
  rw [share,share,hx,ht,(aligned D n _).1,(aligned D n y.parent).1]
  cases n with
  | zero =>
    cases u <;> change (Style.middle false).rate _ + (Style.middle false).rate _ ≤ 0.34 <;>
      norm_num [Style.rate,style,Style.value,Style.last,shares,tip]
  | succ n => exact ordinary_joint (compatible he)

theorem matchMass_step (k : Option ℕ) (x : (p D n).Ticket)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i : X D n, matchMass k n i ≤ C) : matchMass k (n+1) x ≤ C * decay n := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  have hrow (y : (p D n).Ticket) : rowMass k n y ≤ C * share D n y :=
    (row_le k y).trans (mul_le_mul_of_nonneg_right (h y.parent) (share_nonneg D n y))
  change (∑ y : (p D n).Ticket, if (p D n).equivalent x y then weight D k (n+1) y else 0) ≤ _
  by_cases g : ∃ y, (p D n).equivalent x y ∧ ¬ matchRow x y
  · obtain ⟨y,hy,hh⟩ := g
    calc
      _ ≤ rowMass k n x + rowMass k n y := by
        unfold rowMass
        rw [← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        have hw := weight_nonneg D k (n+1) z
        by_cases he : (p D n).equivalent x z
        · rw [if_pos he]
          by_cases hj : matchRow x z
          · rw [if_pos hj]; split <;> linarith
          rw [if_neg hj,if_pos (two_rows x y z hy he hh hj),zero_add]
        rw [if_neg he]
        split_ifs <;> linarith
      _ ≤ C * share D n x + C * share D n y := add_le_add (hrow _) (hrow _)
      _ ≤ _ := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (share_pair x y hy hh) hc
  have eq (y : (p D n).Ticket) : (p D n).equivalent x y ↔ matchRow x y :=
    ⟨fun e => Classical.byContradiction fun a => g ⟨y,e,a⟩,Or.inl⟩
  simp_rw [eq]
  exact (hrow x).trans (mul_le_mul_of_nonneg_left (single_share x) hc)


theorem matchMass_cap (k : Option ℕ) (n : ℕ) (x : X D (n+1)) :
    matchMass k (n+1) x ≤ 0.34/(D.val:ℝ)*0.46^n := by
  induction n with
  | zero =>
    have hh (i : X D 0) : matchMass k 0 i ≤ 1/(D.val:ℝ) := by
      unfold matchMass
      rw [sum_eq_single i (fun j _ hj => if_neg (show ¬(p D 0).same i j from Ne.symm hj))
        (by simp),if_pos ((p D 0).refl i)]
      change (if (root D).flow i = k then 1/(D.val:ℝ) else 0) ≤ _
      split <;> first | exact le_rfl | positivity
    refine le_trans (matchMass_step k (n := 0) x (by positivity) hh) ?_
    unfold decay
    norm_num
    exact le_of_eq (by ring)
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact matchMass_step (D := D) (n := n+1) k x (by positivity) ih

theorem group_cap (k : Option ℕ) (n) (c : Position D n) :
    group D n (weight D k (n+1)) c ≤ 0.34/(D.val:ℝ)*0.46^n := by
  obtain ⟨x,rfl⟩ := position_surjective n c
  refine le_trans ?_ (matchMass_cap k n x)
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  unfold group matchMass
  refine sum_le_sum fun y _ => ?_
  by_cases e : y.role = false ∧ position D n y = position D n x
  · rw [if_pos e,if_pos ((position_eq _ _ _).mp e.2.symm)]
  rw [if_neg e]
  split
  · exact weight_nonneg D _ _ _
  exact le_rfl

end CFMPA.Quant.Physical.Cycle
