import Lean_Code.Foundations.Geometry.OrientationLine

noncomputable section
namespace CFMP7.TopOrient
open Realization Kernel Set Equiv Topology

abbrev Model := {vec : Vec // mass vec = 1}

def euclidean : Model ≃ₜ (Fin 3 → ℝ) where
  toFun pt := fun idx => pt.val idx.succ
  invFun coord := ⟨Fin.cons (1 - ∑ idx, coord idx) coord, by
    simp [mass, Fin.sum_univ_succ]⟩
  left_inv pt := by
    apply Subtype.ext
    funext idx
    cases idx using Fin.cases with
    | zero =>
      have total := pt.property
      rw [mass, Fin.sum_univ_succ] at total
      simp only [Fin.cons_zero]
      linarith
    | succ idx => simp
  right_inv coord := by ext; simp
  continuous_toFun := continuous_pi fun idx => (continuous_apply idx.succ).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro idx
    cases idx using Fin.cases <;> simp <;> fun_prop

def relabel (perm : Perm Idx) : Model ≃ₜ Model where
  toFun pt := ⟨move perm pt.val, (mass_move _ _).trans pt.property⟩
  invFun pt := ⟨move perm.symm pt.val, (mass_move _ _).trans pt.property⟩
  left_inv pt := by ext; simp [move]
  right_inv pt := by ext; simp [move]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun idx => (continuous_apply (perm.symm idx)).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun idx => (continuous_apply (perm.symm.symm idx)).comp continuous_subtype_val

variable {Space Other : Type} [TopologicalSpace Space] [TopologicalSpace Other]

structure Chart (func : Model → Space) (domain : Set Model) : Prop where
  opened : IsOpen domain
  cont : ContinuousOn func domain
  inj : InjOn func domain
  maps_open : ∀ region, IsOpen region → region ⊆ domain → IsOpen (func '' region)

variable {func : Model → Space} {domain region : Set Model}

theorem Chart.embedding (valid : Chart func domain) : IsOpenEmbedding (domain.restrict func) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_restrict.mp valid.cont)
    (fun left right same => Subtype.ext (valid.inj left.property right.property same)) ?_
  intro part opened
  rw [show domain.restrict func = func ∘ Subtype.val from rfl, image_comp]
  exact valid.maps_open _ (valid.opened.isOpenMap_subtype_val _ opened)
    (by rintro _ ⟨pt, _, rfl⟩; exact pt.property)

theorem Chart.restrict (valid : Chart func domain) (opened : IsOpen region)
    (sub : region ⊆ domain) : Chart func region :=
  ⟨opened, valid.cont.mono sub, valid.inj.mono sub,
    fun part op incl => valid.maps_open part op (incl.trans sub)⟩

theorem Chart.reparam (valid : Chart func domain) (iso : Model ≃ₜ Model) :
    Chart (func ∘ iso) (iso ⁻¹' domain) := by
  refine ⟨valid.opened.preimage iso.continuous, valid.cont.comp iso.continuous.continuousOn
    (fun _ mem => mem), fun _ first _ second same => iso.injective (valid.inj first second same), ?_⟩
  intro part op incl
  rw [image_comp]
  exact valid.maps_open _ (iso.isOpenMap _ op) (image_subset_iff.mpr incl)

theorem Chart.post (valid : Chart func domain) {into : Space → Other}
    (embedding : IsOpenEmbedding into) : Chart (into ∘ func) domain := by
  refine ⟨valid.opened, embedding.continuous.comp_continuousOn valid.cont,
    fun _ first _ second same => valid.inj first second (embedding.injective same), ?_⟩
  intro part op incl
  rw [image_comp]
  exact embedding.isOpenMap _ (valid.maps_open _ op incl)

def mirror := relabel (swap 1 2)

theorem euclidean_mirror (pt : Model) (idx : Fin 3) :
    euclidean (mirror pt) idx = euclidean pt (swap 0 1 idx) := by
  change pt.val ((swap (1 : Idx) 2).symm idx.succ) = pt.val (swap 0 1 idx).succ
  apply congrArg pt.val
  fin_cases idx <;> decide

structure Orientation (Space : Type) [TopologicalSpace Space] where
  sign : (Model → Space) → Model → ℤˣ
  family : ∀ (maps : ℝ → Model → Space) (window : Set (ℝ × Model)), IsOpen window →
    ContinuousOn (Function.uncurry maps) window →
    (∀ time, Chart (maps time) {pt | (time, pt) ∈ window}) →
    ContinuousOn (Function.uncurry (fun time => sign (maps time))) window
  reverse : ∀ {param : Model → Space} {source : Set Model}, Chart param source →
    ∀ pt ∈ source, sign (param ∘ mirror) (mirror pt) = -sign param pt

namespace Orientation

def pull (orient : Orientation Other) {into : Space → Other} (embedding : IsOpenEmbedding into) :
    Orientation Space where
  sign param := orient.sign (into ∘ param)
  family maps window op cont valid :=
    orient.family (fun time => into ∘ maps time) window op
      (embedding.continuous.comp_continuousOn cont) (fun time => (valid time).post embedding)
  reverse valid := orient.reverse (valid.post embedding)

variable (orient : Orientation Space)

theorem continuous (valid : Chart func domain) : ContinuousOn (orient.sign func) domain := by
  have family := orient.family (fun _ => func) (Prod.snd ⁻¹' domain)
    (valid.opened.preimage continuous_snd)
    (valid.cont.comp continuous_snd.continuousOn (fun _ mem => mem)) (fun _ => valid)
  exact family.comp (f := fun pt => ((0 : ℝ), pt)) (by fun_prop) (fun _ mem => mem)

theorem component (valid : Chart func domain) (sub : region ⊆ domain)
    (conn : IsPreconnected region) {left right : Model} (first : left ∈ region)
    (second : right ∈ region) : orient.sign func left = orient.sign func right :=
  conn.constant ((orient.continuous valid).mono sub) first second

theorem germ (valid : Chart func domain) {other : Model → Space} (same : EqOn func other domain)
    {pt : Model} (mem : pt ∈ domain) : orient.sign func pt = orient.sign other pt := by
  let maps := fun time : ℝ => if time = 0 then func else other
  have agree (time : ℝ) : EqOn func (maps time) domain := by
    unfold maps
    split
    · exact fun _ _ => rfl
    · exact same
  have family := orient.family maps (Prod.snd ⁻¹' domain) (valid.opened.preimage continuous_snd)
    ((valid.cont.comp continuous_snd.continuousOn (fun _ mem => mem)).congr
      (fun pair hp => (agree pair.1 hp).symm)) (by
        intro time
        refine ⟨valid.opened, valid.cont.congr (agree time).symm, ?_, ?_⟩
        · intro left hl right hr eq
          exact valid.inj hl hr (((agree time hl).trans eq).trans (agree time hr).symm)
        · intro part op incl
          rw [← ((agree time).mono incl).image_eq]
          exact valid.maps_open _ op incl)
  have path : Continuous (fun time => orient.sign (maps time) pt) :=
    family.comp_continuous (f := fun time => (time, pt)) (by fun_prop) (fun _ => mem)
  simpa [maps] using isPreconnected_univ.constant path.continuousOn
    (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))

theorem deform (valid : Chart func domain) {pt : Model} (mem : pt ∈ domain)
    (action : ℝ → Model → Model) (joint : Continuous (Function.uncurry action))
    (inv : ∀ time, Function.Involutive (action time)) :
    orient.sign (func ∘ action 0) (action 0 pt) = orient.sign (func ∘ action 1) (action 1 pt) := by
  have family := orient.family (fun time => func ∘ action time) (Function.uncurry action ⁻¹' domain)
    (valid.opened.preimage joint) (valid.cont.comp joint.continuousOn (fun _ hp => hp)) (by
      intro time
      have cont : Continuous (action time) := joint.comp (f := fun arg => (time, arg)) (by fun_prop)
      let iso : Model ≃ₜ Model := ⟨⟨action time, action time, inv time, inv time⟩, cont, cont⟩
      exact valid.reparam iso)
  have path : Continuous (fun time => orient.sign (func ∘ action time) (action time pt)) := by
    refine family.comp_continuous (f := fun time => (time, action time pt))
      (continuous_id.prodMk (joint.comp (f := fun time => (time, pt)) (by fun_prop))) ?_
    intro time
    change action time (action time pt) ∈ domain
    rwa [inv time pt]
  exact isPreconnected_univ.constant path.continuousOn (mem_univ _) (mem_univ _)

end Orientation
end CFMP7.TopOrient
