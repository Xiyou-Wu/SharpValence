import Lean_Code.Proofs.Quant.ExampleData
import Lean_Code.Proofs.Cover.Separated
import Lean_Code.Proofs.Hessian.GapStart

/-! R2 L721–733. The gap in valence eight is real. At generation
two, 166.9 units are carried by two distinct directed edges. -/
noncomputable section
namespace CFMPA.Quant.Physical.Example
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset Tower.Address
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T₀ V : Type} [Fintype T₀] {Q : Flags.Pairing T₀} {w : Tower Q}
variable (a : w.Address V) (s : Bool)

def Gap (w : Tower Q) := ∀ side,
  Apart (w.start.radial side 5) (w.start.radial side 6)

theorem gap_exists {i j : (w.stage 0).V} (star : SeedStar.Single (w.stage 0).ball i j)
    (r : Belt (w.stage 0).ball i j 8) :
    ∃ f, Gap (w.reseed f) ∧ f.ang.side false = i ∧ f.ang.side true = j ∧
      f.ang.c = r.p 1 ∧ f.ang.d = r.p 0 := by
  obtain ⟨f,ha,hb,hc,hd,he⟩ := r.build_gap (w.stage 0).ok (w.stage 0).long star (by decide)
  refine ⟨f,fun b => ⟨?_,he b⟩,ha,hb,hc,hd⟩
  intro eq
  exact (show (5:Fin 7) ≠ 6 by decide) (f.distinct b 5 b 6 eq).2

theorem gap_one (h : Gap w) :
    Apart (w.r 1 (W s)) (w.r 1 (Z s)) ∧ Apart (w.r 1 (W s)) (w.r 1 (W' s)) :=
  ⟨(h s).child (w.track 0) false false
      (Program.limit (w.realizes 0) (W s)) (Program.limit (w.realizes 0) (Z s)),
   (h s).child (w.track 0) false false
      (Program.limit (w.realizes 0) (W s)) (Program.limit (w.realizes 0) (W' s))⟩

theorem gap_two (h : Gap w) :
    a.site 1 (plus s false) ≠ a.site 1 (minus s false) := by
  intro eq
  have he := (a.code 2).injective eq
  rw [Tower.Address.d,Tower.Address.d] at he
  exact (gap_one s h).1.point_ne (w.track 1) (Program.limit (w.realizes 1) (plus s false))
    (Program.limit (w.realizes 1) (minus s false)) he

include a in
theorem later_leaf (h : Gap w) :
    ∃ x y : (p 2).Ticket, x.parent = plus s false ∧ y.parent = minus s false ∧
      (p 2).equivalent x y ∧ (w.r 3 x).c ≠ (w.r 3 y).c := by
  let make (z : (p 1).Ticket) : (p 2).Ticket :=
    ⟨z,true,1,le_trans (by decide : 1 ≤ 2) ((stable 2).lower z),by
      intro b he
      have hh := (stable 2).lower z
      cases b <;> simp [tip] at he; omega⟩
  let x := make (plus s false)
  let y := make (minus s false)
  refine ⟨x,y,rfl,rfl,Or.inl ⟨paired s,rfl,rfl⟩,?_⟩
  intro e
  have hh := congrArg (a.code 3) e
  rw [a.c 2 x,a.c 2 y] at hh
  exact gap_two a s h hh

theorem value_one :
    spokeMass 1 (radial s 1) (W s) = 0.047 ∧
    spokeMass 1 (radial s 1) (Z s) = 0.025 := by
  rw [initial_pair (W s) (W' s) (near s) (by exact Nat.succ_ne_zero _),
    initial_single (Z s) (.inr ⟨Nat.zero_lt_succ _,by exact (show 1 < 3 by decide)⟩)]
  unfold W W' Z
  rw [(first_shares s false).1,(first_shares s false).2.1,(first_shares s false).2.2.1,add_zero]
  exact ⟨rfl,rfl⟩

include a in
theorem value_two : spokeMass 2 (radial s 2) (plus s false) = 0.01669 := by
  have hh := a.merger (a.good (some s.toNat)) (n := 1) (by decide) _ _ (paired s)
    (show (2:ℕ) ≠ 0 by decide)
  change spokeMass 2 (radial s 2) (plus s false) =
    spokeMass 1 (radial s 1) (W s) * share 1 (plus s false) +
    spokeMass 1 (radial s 1) (Z s) * share 1 (minus s false) at hh
  rw [hh,(value_one s).1,(value_one s).2,(rates s).1,(rates s).2]
  norm_num

theorem separate_mass (n) (x y : X n) (h : (p n).same x y)
    (ne : a.arrow n x ≠ a.arrow n y) (f : X n → ℝ) (hf : ∀ i, 0 ≤ f i)
    (ht : spokeMass n f x = f x + f y) :
    a.edgeMass n f (a.arrow n x) = f x ∧ a.edgeMass n f (a.arrow n y) = f y := by
  have pos (e : V × V) : 0 ≤ a.edgeMass n f e :=
    sum_nonneg fun z _ => by split;exact hf _;exact le_rfl
  have low (i : X n) : f i ≤ a.edgeMass n f (a.arrow n i) := by
    let g (j : X n) := if a.arrow n j = a.arrow n i then f j else 0
    exact le_trans (le_of_eq (show f i = g i by simp [g]))
      (single_le_sum (f := g) (fun j _ => by unfold g;split;exact hf _;exact le_rfl) (mem_univ i))
  have sub : ({a.arrow n x,a.arrow n y} : Finset (V × V)) ⊆ a.represents n x :=
    insert_subset ((a.belongs ..).mpr ((p n).refl x)) (singleton_subset_iff.mpr ((a.belongs ..).mpr h))
  have bound := sum_le_sum_of_subset_of_nonneg (f := a.edgeMass n f) sub (fun e _ _ => pos e)
  rw [a.sum_rule,ht,sum_insert (by simpa using ne),sum_singleton] at bound
  constructor <;> linarith only [low x,low y,bound]

theorem actual_first (h : Gap w) :
    a.edgeMass 1 (radial s 1) (a.arrow 1 (W s)) = 0.047 ∧
    a.edgeMass 1 (radial s 1) (a.arrow 1 (W' s)) = 0 := by
  have ne : a.arrow 1 (W s) ≠ a.arrow 1 (W' s) := by
    intro he
    have hc : (w.r 1 (W s)).c = (w.r 1 (W' s)).c := (a.code 1).injective (congrArg Prod.fst he)
    have hd : (w.r 1 (W s)).d = (w.r 1 (W' s)).d := (a.code 1).injective (congrArg Prod.snd he)
    exact (gap_one s h).2.1 (by rw [Ray.edge,Ray.edge,hc,hd])
  have hh := separate_mass a 1 _ _ (near s) ne (radial s 1) (weight_nonneg _ _)
    (initial_pair _ _ (near s) (show (3:ℕ) ≠ 0 by decide) _)
  rw [hh.1,hh.2]
  exact ⟨(first_shares s false).1,(first_shares s false).2.1⟩

theorem actual_second (h : Gap w) :
    a.arrow 2 (plus s false) ≠ a.arrow 2 (minus s false) ∧
    a.edgeMass 2 (radial s 2) (a.arrow 2 (plus s false)) = 0.01269 ∧
    a.edgeMass 2 (radial s 2) (a.arrow 2 (minus s false)) = 0.004 ∧
    (∑ e ∈ a.represents 2 (plus s false), a.edgeMass 2 (radial s 2) e) = 0.01669 := by
  have ne : a.arrow 2 (plus s false) ≠ a.arrow 2 (minus s false) :=
    fun e => gap_two a s h (congrArg Prod.snd e)
  have he : spokeMass 2 (radial s 2) (plus s false) =
      radial s 2 (plus s false) + radial s 2 (minus s false) := by
    rw [value_two a s,(second_shares s).1,(second_shares s).2]
    norm_num
  have hh := separate_mass a 2 _ _ (paired s) ne (radial s 2) (weight_nonneg _ _) he
  rw [hh.1,hh.2,a.sum_rule,value_two a s]
  exact ⟨ne,(second_shares s).1,(second_shares s).2,rfl⟩

end CFMPA.Quant.Physical.Example
