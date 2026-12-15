import Lean_Code.Proofs.Quant.SplittingStrong

/-! R2 ch:real, L704–711 and 813–830. A representative is an actual
directed edge. Its mass is the sum over all tickets using that edge.
The resulting virtual sums commute with each slot of each split. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}
variable (a : Address w V)

def represents (n) (x : X n) :=
  (univ.filter ((p n).same x)).image (a.arrow n)

def edgeMass (n) (f : X n → ℝ) (e : V × V) :=
  ∑ y, if a.arrow n y = e then f y else 0

def spokeMass (n) (f : X n → ℝ) (x : X n) :=
  ∑ y, if (p n).same x y then f y else 0

theorem arrow_same (n) {x y : X n} (e : a.arrow n x = a.arrow n y) :
    (p n).same x y := by
  have hl := (a.code n).injective (congrArg Prod.fst e)
  have hr := (a.code n).injective (congrArg Prod.snd e)
  have he : (w.r n x).edge = (w.r n y).edge := by
    change (w.r n x).endAt ((p n).dir x) = (w.r n y).endAt ((p n).dir y) at hl
    change (w.r n x).endAt (!(p n).dir x) = (w.r n y).endAt (!(p n).dir y) at hr
    cases ex : (p n).dir x <;> cases ey : (p n).dir y <;>
      simp only [ex,ey,Ray.endAt,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_true,if_false] at hl hr <;> simp only [Ray.edge,hl,hr] <;> exact Set.pair_comm ..
  exact ((w.realizes n).edge x y he).2.1

theorem belongs (n) (x y : X n) :
    a.arrow n y ∈ a.represents n x ↔ (p n).same x y := by
  constructor
  · intro h
    obtain ⟨z,hz,he⟩ := mem_image.mp h
    exact (stable n).trans (mem_filter.mp hz).2 (a.arrow_same n he)
  exact fun h => mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem specified (n) (x y : X n) (h : a.arrow n y ∈ a.represents n x) :
    valence (w.stage n).ball (w.r n y).c (w.r n y).d = 5 - (style n x).last ∧
    (p n).dir y = (p n).dir x ∧ (p n).mark y = (p n).mark x ∧
    (p n).flow y = (p n).flow x := by
  have he := (a.belongs n x y).mp h
  have hs := (labeled n).equal he
  have hv := (w.realizes n).length y
  have hu := (w.r n y).short
  rw [hs,← (aligned n y).1,← hv,(aligned n x).2,(aligned n y).2,hs]
  exact ⟨by unfold Ray.last; omega,(same_direction n he).2.symm,rfl,(same_direction n he).1.symm⟩

theorem sum_rule (n) (x : X n) (f : X n → ℝ) :
    ∑ e ∈ a.represents n x, a.edgeMass n f e = spokeMass n f x := by
  unfold edgeMass spokeMass
  rw [sum_comm]
  exact sum_congr rfl fun y _ => by simp only [sum_ite_eq, a.belongs]

theorem distribute {n k} {f : a.flow.Mass} (h : a.flow.Good f k) (hn : k ≤ n)
    (x : X n) (b : Bool) (j) (hj : j ≤ (style n x).last) :
    letI : Fintype (p n).Ticket := finiteX (n+1)
    (∑ y : (p n).Ticket, if (p n).same x y.parent ∧ y.role = b ∧ y.slot = j
      then f (n+1) y else 0) = spokeMass n (f n) x * (style n x).rate j := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  let F (i : X n) (r : Bool) (l : ℕ) :=
    if (p n).same x i ∧ r = b ∧ l = j then f n i else 0
  calc
    _ = ∑ y : (p n).Ticket, share n y * F y.parent y.role y.slot := by
      exact sum_congr rfl fun y _ => by
        have eq : f (n+1) y = f n y.parent * share n y := h.2.2 _ hn y
        simp [eq,F,mul_ite,mul_comm]
    _ = _ := by
      rw [weighted_sum,spokeMass,sum_mul]
      refine sum_congr rfl fun y _ => ?_
      by_cases he : (p n).same x y
      · have hy := (labeled n).equal he
        rw [hy] at hj ⊢
        simp [F,he,ite_and,hj,mul_comm]
      simp [F,he]

def uncolored (s : Bool) (n) (x : X n) :=
  if 1 ≤ n then radial s n x - tint s n x else 0

theorem uncolored_good (s) : a.flow.Good (uncolored s) 1 := by
  refine ⟨fun n x => ?_,fun n hn x => if_neg (not_le.mpr hn),fun n hn x => ?_⟩
  · unfold uncolored
    split
    · exact sub_nonneg.mpr (tint_le _ _ _)
    exact le_rfl
  simp only [uncolored,if_pos hn,sub_mul]
  exact congrArg₂ (· - ·) ((a.good _).2.2 _ (Nat.zero_le n) x) ((a.good_tint s).2.2 n hn x)

theorem position_product {n k l} {f g : a.flow.Mass}
    (hf : a.flow.Good f k) (hg : a.flow.Good g l) (hk : k ≤ n) (hl : l ≤ n)
    (c : Position n) :
    (∑ v ∈ a.pieces n c, a.flow.b f v * a.flow.b g v) ≤
      group n (f (n+1)) c * group n (g (n+1)) c := by
  rw [←a.partition hf hk,←a.partition hg hl,sum_mul]
  exact sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (single_le_sum (fun x _ => hg.nonneg x) hv) (hf.nonneg _)

end CFMPA.Quant.Physical.Tower.Address
