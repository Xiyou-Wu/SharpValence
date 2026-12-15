import Lean_Code.Proofs.Quant.Visits
import Lean_Code.Proofs.Quant.Sums

/-! R2 §5. The conditional law really depends only on the directed
edge. It is the same at different occurrences and across all colors. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q}
variable (a : Address w V)

def kernel (n) (x : X n) (f : V → ℝ) :=
  ∑ y ∈ Law.choices a.flow n x, a.flow.share n y * f (a.flow.dst (n+1) y)

theorem kernel_formula (n) (x : X n) (f : V → ℝ) :
    a.kernel n x f = ∑ j ∈ range ((style n x).last+1),
      (style n x).rate j * f (a.code (n+1) ((w.track n).pt (w.r n x) j)) := by
  letI : Fintype (p n).Ticket := finiteX (n+1)
  let F (i : X n) (b : Bool) (j : ℕ) :=
    if i = x then if b = (p n).dir i then
      (style n i).rate j * f (a.code (n+1) ((w.track n).pt (w.r n i) j)) else 0 else 0
  have zero (i b j) (hj : j ≤ (style n i).last) (hn : ¬(style n i).usable j) :
      F i b j = 0 := by
    simp only [Style.usable,hj,true_and] at hn
    push Not at hn
    obtain ⟨u,rfl,c,hc⟩ := hn
    simp [F,Style.zero_on_mark hc]
  calc
    _ = ∑ y : (p n).Ticket, F y.parent y.role y.slot := by
      rw [kernel,Law.choices,Flow.fronts,filter_filter,sum_filter]
      refine sum_congr rfl fun y _ => ?_
      change (p n).Ticket at y
      simp only [show a.flow.first n y ↔ y.role = (p n).dir y.parent from Iff.rfl,
        show a.flow.parent n y = y.parent from rfl,show a.flow.share n y = share n y from rfl,
        show a.flow.dst (n+1) y = a.dst (n+1) y from rfl]
      by_cases hy : y.role = (p n).dir y.parent
      · rw [(a.segment n y hy).2.2.2,d n y]
        simp [F,share,hy]
      simp [F,hy]
    _ = _ := by
      rw [ticket_sum n F zero]
      simp only [F,← ite_sum_zero,sum_ite_eq',mem_univ,if_true]

theorem fixed_rule (n) {x y : X n} (hs : a.src n x = a.src n y) (hd : a.dst n x = a.dst n y) :
    a.kernel n x = a.kernel n y := by
  have hl := (a.code n).injective hs
  have hr := (a.code n).injective hd
  have he : (w.r n x).edge = (w.r n y).edge := by
    cases ex : (p n).dir x <;> cases ey : (p n).dir y <;>
      simp only [ex,ey,Ray.endAt,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_true,if_false] at hl hr <;> simp only [Ray.edge,hl,hr] <;> exact Set.pair_comm ..
  obtain ⟨he,h⟩ := (w.realizes n).edge x y he
  funext f
  rw [a.kernel_formula,a.kernel_formula,he,(labeled n).equal h.1]

theorem kernel_unit (n) (x : X n) : a.kernel n x (fun _ => 1) = 1 := by
  simp only [kernel,mul_one,Law.norm]

theorem detour_face (n) (x : X n) (y) (hy : y ∈ Law.choices a.flow n x) :
    ∃ i j z, face (w.stage (n+1)).ball i j z ∧
      a.code (n+1) i = a.src n x ∧ a.code (n+1) j = a.dst n x ∧
      a.code (n+1) z = a.dst (n+1) y := by
  obtain ⟨he,rfl⟩ := mem_filter.mp hy
  have hfro := (mem_filter.mp he).2
  change (p n).Ticket at y
  change y.role = (p n).dir y.parent at hfro
  have hf := (w.track n).face (w.r n y.parent) y.slot (Program.limit (w.realizes n) y)
  rw [(a.segment n y hfro).2.2.2,d n y]
  refine ⟨(w.step n).inc ((w.r n y.parent).endAt ((p n).dir y.parent)),
    (w.step n).inc ((w.r n y.parent).endAt (!(p n).dir y.parent)),_,?_,
    a.keep n _,a.keep n _,rfl⟩
  cases (p n).dir y.parent
  · exact hf
  obtain ⟨ne,ac,bc,t,ht,⟨a,b⟩,c⟩ := hf
  exact ⟨ne.symm,bc,ac,t,ht,⟨b,a⟩,c⟩

end CFMPA.Quant.Physical.Tower.Address
