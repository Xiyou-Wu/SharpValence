import Lean_Code.Proofs.Cover.Compatible
import Lean_Code.Proofs.Cover.Shell

/-! R2 §3 lines 378–385. -/
noncomputable section
namespace CFMPA.Cover.Charts
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec
open Set Function Truncated Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A)) {src : Stage A} (s : Series A)

open CFMP7.Kernel

def atlas (hf : NoFlip P) : System P (Tile s) ↥(K s) where
  label := label s
  chart := chart r s
  surj := chart_surj r s
  open_iff := chart_open r s
  compatible := chart_compatible r s
  transfer b c x y z R he h := by
    obtain ⟨x',he',hn⟩ := transfer (code r b.2) (code r c.2) x y z R
      (congrArg Subtype.val he) h
    exact ⟨x',Subtype.ext he',hn⟩
  mate := chart_mate r s
  unique := chart_unique r s hf

omit [Fintype T] in
theorem point_marked (t : T) (x : Model) :
    base P t x ∈ Spec.boundary (standard_compatible P) ↔ ∃ i, x.val i = 2/3 := by
  rw [base,point_boundary]
  apply exists_congr
  intro i
  rw [standard_row,show mass x.val = 1 from x.property.total]
  constructor <;> intro h <;> linarith

theorem marked (hf : NoFlip P) (w : ↥(K s)) :
    (atlas r s hf).p w ∈ Spec.boundary (standard_compatible P) ↔
      w.val ∈ Truncated.boundary s := by
  obtain ⟨b,x,rfl⟩ := (atlas r s hf).surj w
  rw [System.project,point_marked]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨Subtype.property _,code r b.2 i,(eval _ _ _).trans hi⟩
  · rintro ⟨_,u,hu⟩
    change extend (code r b.2) x u = 2/3 at hu
    obtain ⟨i,rfl⟩ := (extend_mem (code r b.2) x).2 u (by rw [hu];norm_num)
    exact ⟨i,(eval _ _ _).symm.trans hu⟩

def center : Model := ⟨fun _ => 1/4,(standard_block _).mpr (by norm_num [Idx])⟩

theorem all_models [PreconnectedSpace (FixedCore P)] (hf : NoFlip P) :
    Surjective (atlas r s hf).label := by
  let S := atlas r s hf
  letI := simply_connected s
  have hc : IsClopen (range S.p) := by
    refine ⟨isOpen_compl_iff.mp (base_open _ _ fun t => ?_),S.map_open.isOpen_range⟩
    by_cases h : ∃ b, S.label b = t
    · obtain ⟨b,rfl⟩ := h
      have e : base P (S.label b) ⁻¹' (range S.p)ᶜ = ∅ :=
        eq_empty_of_forall_notMem fun y hn => hn ⟨_,S.project b y⟩
      rw [e];exact isOpen_empty
    have e : base P t ⁻¹' (range S.p)ᶜ = univ := eq_univ_of_forall fun y => by
      rintro ⟨w,hw⟩
      obtain ⟨b,hb,_⟩ := S.lift_rep _ _ hw
      exact h ⟨b,hb⟩
    rw [e];exact isOpen_univ
  intro t
  obtain ⟨w,hw⟩ := (show base P t center ∈ range S.p by rw [hc.eq_univ (range_nonempty S.p)];trivial)
  obtain ⟨b,hb,_⟩ := S.lift_rep _ _ hw
  exact ⟨b,hb⟩

theorem universal [PreconnectedSpace (FixedCore P)] (hf : NoFlip P) :
    SimplyConnectedSpace ↥(K s) ∧ IsCoveringMap (atlas r s hf).p ∧
    Surjective (atlas r s hf).p ∧
    (∀ w, (atlas r s hf).p w ∈ Spec.boundary (standard_compatible P) ↔
      w.val ∈ Truncated.boundary s) ∧
    ∀ b x, (atlas r s hf).p (chart r s b x) = base P (label s b) x :=
  ⟨simply_connected s,System.covering _ (all_models r s hf),System.onto _ (all_models r s hf),
    marked r s hf,System.project _⟩

end CFMPA.Cover.Charts
