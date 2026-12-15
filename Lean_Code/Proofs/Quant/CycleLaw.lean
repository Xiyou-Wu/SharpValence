import Lean_Code.Proofs.Quant.CycleBounds 
import Lean_Code.Proofs.Hessian.CycleStart

/-! R2 §8. The cyclic pair of radial lists on the actual tower. -/
noncomputable section
namespace CFMPA.Quant.Physical.Cycle.Frame
open CFMPA.Cover CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} {D : Size}

namespace Placement
variable {fr : Frame w D} (a : Placement fr V)



def kernel (n) (x : X D n) (f : V → ℝ) :=
  ∑ y ∈ Law.choices a.flow n x, a.flow.share n y * f (a.flow.dst (n+1) y)

theorem kernel_formula (n) (x : X D n) (f : V → ℝ) :
    a.kernel n x f = ∑ j ∈ range ((style D n x).last+1),
      (style D n x).rate j * f (a.code (n+1) ((w.track n).pt (fr.r n x) j)) := by
  letI : Fintype (p D n).Ticket := finiteX D (n+1)
  let F (i : X D n) (b : Bool) (j : ℕ) :=
    if i = x then if b = (p D n).dir i then
      (style D n i).rate j * f (a.code (n+1) ((w.track n).pt (fr.r n i) j)) else 0 else 0
  have zero (i b j) (hj : j ≤ (style D n i).last) (hn : ¬(style D n i).usable j) :
      F i b j = 0 := by
    simp only [Style.usable,hj,true_and] at hn
    push Not at hn
    obtain ⟨u,rfl,c,hc⟩ := hn
    simp [F,Style.zero_on_mark hc]
  calc
    _ = ∑ y : (p D n).Ticket, F y.parent y.role y.slot := by
      rw [kernel,Law.choices,Flow.fronts,filter_filter,sum_filter]
      refine sum_congr rfl fun y _ => ?_
      change (p D n).Ticket at y
      simp only [show a.flow.first n y ↔ y.role = (p D n).dir y.parent from Iff.rfl,
        show a.flow.parent n y = y.parent from rfl,show a.flow.share n y = share D n y from rfl,
        show a.flow.dst (n+1) y = a.dst (n+1) y from rfl]
      by_cases hy : y.role = (p D n).dir y.parent
      · rw [(a.segment n y hy).2.2.2,d n y]
        simp [F,share,hy]
      simp [F,hy]
    _ = _ := by
      rw [ticket_sum n F zero]
      simp only [F,← ite_sum_zero,sum_ite_eq',mem_univ,if_true]

theorem fixed_rule (n) {x y : X D n} (hs : a.src n x = a.src n y) (hd : a.dst n x = a.dst n y) :
    a.kernel n x = a.kernel n y := by
  have hl := (a.code n).injective hs
  have hr := (a.code n).injective hd
  have he : (fr.r n x).edge = (fr.r n y).edge := by
    cases ex : (p D n).dir x <;> cases ey : (p D n).dir y <;>
      simp only [ex,ey,Ray.endAt,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_true,if_false] at hl hr <;> simp only [Ray.edge,hl,hr] <;> exact Set.pair_comm ..
  obtain ⟨he,h⟩ := (fr.realizes n).edge x y he
  funext f
  rw [a.kernel_formula,a.kernel_formula,he,(labeled D n).equal h.1]

theorem kernel_unit (n) (x : X D n) : a.kernel n x (fun _ => 1) = 1 := by
  simp only [kernel,mul_one,Law.norm]

theorem detour_face (n) (x : X D n) (y) (hy : y ∈ Law.choices a.flow n x) :
    ∃ i j z, face (w.stage (n+1)).ball i j z ∧
      a.code (n+1) i = a.src n x ∧ a.code (n+1) j = a.dst n x ∧
      a.code (n+1) z = a.dst (n+1) y := by
  obtain ⟨he,rfl⟩ := mem_filter.mp hy
  have hfro := (mem_filter.mp he).2
  change (p D n).Ticket at y
  change y.role = (p D n).dir y.parent at hfro
  have hf := (w.track n).face (fr.r n y.parent) y.slot (Program.limit (fr.realizes n) y)
  rw [(a.segment n y hfro).2.2.2,d n y]
  refine ⟨(w.step n).inc ((fr.r n y.parent).endAt ((p D n).dir y.parent)),
    (w.step n).inc ((fr.r n y.parent).endAt (!(p D n).dir y.parent)),_,?_,
    a.keep n _,a.keep n _,rfl⟩
  cases (p D n).dir y.parent
  · exact hf
  obtain ⟨ne,ac,bc,t,ht,⟨a,b⟩,c⟩ := hf
  exact ⟨ne.symm,bc,ac,t,ht,⟨b,a⟩,c⟩


open Law

def pathLaw (s : Bool) (n) := law a.flow (mass D s) n
def branchLaw (s : Bool) (n) (j : Fin D.val) :=
  fromEdge a.flow ((s,j) : Root D) n
def pairedLaw (n) := couple (fun _ => 1/(D.val:ℝ)) (a.branchLaw true n) (a.branchLaw false n)

theorem side_mixture (s : Bool) (n) (f : List (X D n) → ℝ) :
    avg (a.pathLaw s n) f =
      ∑ j, (1/(D.val:ℝ)) * avg (a.branchLaw s n j) f := by
  rw [pathLaw,mixture _ _ (a.good _)]
  change (∑ x : Root D, mass D s 0 x * _) = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mass_start,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
  rfl

theorem unit_side (s : Bool) (n) : avg (a.pathLaw s n) (fun _ => 1) = 1 :=
  (total a.flow (mass D s) (a.good _) n).trans (unit_mass D s)

theorem marginals (n) (f : List (X D n) → ℝ) :
    test (a.pairedLaw n) (fun xs _ => f xs) = avg (a.pathLaw true n) f ∧
    test (a.pairedLaw n) (fun _ ys => f ys) = avg (a.pathLaw false n) f := by
  rw [pairedLaw,test_couple,test_couple]
  have h (s n j c) : avg (a.branchLaw s n j) (fun _ => c) = c :=
    unit_const _ (unit_from _ _ _) c
  simp only [h]
  exact ⟨(a.side_mixture true n f).symm,(a.side_mixture false n f).symm⟩

theorem unit_pair (n) : test (a.pairedLaw n) (fun _ _ => 1) = 1 :=
  ((a.marginals n (fun _ => 1)).1).trans (a.unit_side true n)

theorem branch_end (s n j) {p} (hp : p ∈ a.branchLaw s n j) :
    0 ≤ p.1 ∧ connects a.flow n (a.pole s) p.2 (a.terminal j) := by
  have hc := conditional a.flow ((s,j) : Root D) n hp
  rw [(a.origin _).1,(a.origin _).2] at hc
  exact hc

theorem paired_paths (n) {p} (hp : p ∈ a.pairedLaw n) :
    0 ≤ p.1 ∧ ∃ j, connects a.flow n (a.pole true) p.2.1 (a.terminal j) ∧
      connects a.flow n (a.pole false) p.2.2 (a.terminal j) := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  obtain ⟨s,hs,hh⟩ := List.mem_flatMap.mp hj
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hh
  obtain ⟨h₁,h₂⟩ := a.branch_end true n j hs
  obtain ⟨h₃,h₄⟩ := a.branch_end false n j ht
  exact ⟨mul_nonneg (mul_nonneg (by positivity) h₁) h₃,j,h₂,h₄⟩

theorem vertex_expectation (s) (n m) (v) (hv : v ∈ a.G n) (hm : n < m) :
    avg (a.pathLaw s m) (fun xs => ((xs.map (a.dst m)).count v : ℝ)) =
      a.flow.b (mass D s) v := by
  apply visits a.flow (mass D s) (a.good _) hv _ hm
  intro x hx
  exact (mem_sdiff.mp hv).2 (a.mem.mpr ⟨_,hx⟩)

theorem branch_mean (s) (n m) (v) (hv : v ∈ a.G n) (hm : n < m) :
    1/(D.val:ℝ) * (∑ j, avg (a.branchLaw s m j)
      (fun xs => ((xs.map (a.dst m)).count v : ℝ))) = a.flow.b (mass D s) v := by
  rw [←a.vertex_expectation s n m v hv hm,a.side_mixture,mul_sum]

end Placement
end CFMPA.Quant.Physical.Cycle.Frame
