import Lean_Code.Interfaces.TowerStart
import Lean_Code.Proofs.Cover.RadialTicket

/-! R2 Lemma displace and Proposition annulus. Index the actual planar
disks by the seven marked terminals and the two disjoint supports. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Axis CFMPA.Radial
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} (A : w.Address V)

abbrev Angular := {v : V // A.flow.b (weight none) v ≠ 0}
abbrev Later := {v : V // ∃ s : Bool, A.flow.b (side s) v ≠ 0}
abbrev Index := Fin 7 ⊕ A.Angular ⊕ A.Later
def pole (s : Bool) := A.code 0 (w.start.ang.side s)
def terminal (j : Fin 7) := A.code 0 (w.start.radial false j).d
def mark : A.Index → V := Sum.elim A.terminal (Sum.elim Subtype.val Subtype.val)

theorem term_eq (s : Bool) (j : Fin 7) :
    A.terminal j = A.code 0 (w.start.radial s j).d := by
  cases s
  · rfl
  exact congrArg _ (w.start.matched j)

theorem first_term : A.terminal 0 = A.code 0 w.start.ang.c := by rw [terminal,w.start.first]
theorem last_term : A.terminal 6 = A.code 0 w.start.ang.d := by rw [terminal,w.start.last]

theorem term_inj : Function.Injective A.terminal := by
  intro i j h
  have he := (A.code 0).injective h
  exact (w.start.distinct false i false j (by
    simp only [Ray.edge,w.start.center,he])).2

theorem term_off (j : Fin 7) : Off (A.pole true) (A.pole false) (A.terminal j) := by
  have neq (s : Bool) : A.terminal j ≠ A.pole s := by
    rw [A.term_eq s,pole,← w.start.center s j]
    exact (A.code 0).injective.ne ((w.start.radial s j).faces false).1.1.symm
  exact ⟨neq _,neq _⟩

theorem not_old {k : Option ℕ} {v} (h : A.flow.b (weight k) v ≠ 0) (u : (w.stage 0).V) :
    v ≠ A.code 0 u := by
  obtain ⟨n,hv,_⟩ := A.served h
  exact A.fresh w n hv u

theorem mark_off (i : A.Index) : Off (A.pole true) (A.pole false) (A.mark i) := by
  rcases i with j|x|x
  · exact A.term_off j
  · exact ⟨A.not_old x.property _,A.not_old x.property _⟩
  obtain ⟨s,h⟩ := x.property
  exact ⟨A.not_old h _,A.not_old h _⟩

theorem mark_inj : Function.Injective A.mark := by
  have h1 (j : Fin 7) (x : A.Angular) : A.terminal j ≠ x.val :=
    (A.not_old x.property _).symm
  have h2 (j : Fin 7) (x : A.Later) : A.terminal j ≠ x.val := by
    obtain ⟨s,h⟩ := x.property
    exact (A.not_old h _).symm
  have h3 (x : A.Angular) (y : A.Later) : x.val ≠ y.val := by
    obtain ⟨s,h⟩ := y.property
    intro he
    have hh : A.flow.b (weight none) y.val ≠ 0 := he ▸ x.property
    exact (by cases A.unique hh h)
  rintro (j|x|x) (i|y|y) h
  · exact congrArg Sum.inl (A.term_inj h)
  · exact (h1 j y h).elim
  · exact (h2 j y h).elim
  · exact (h1 i x h.symm).elim
  · exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext h)
  · exact (h3 x y h).elim
  · exact (h2 i x h.symm).elim
  · exact (h3 y x h.symm).elim
  exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext h)

variable {n : V → V4} (p : Poles n (A.pole true) (A.pole false))
def Z (i : A.Index) := p.z (A.mark i)
def R (i : A.Index) := p.radius (A.mark i)
def angularMass (x : A.Angular) := A.flow.b (weight none) x.val

theorem disk_data (hn : WallNormals n) :
    0 < p.H ∧ (∀ i, 0 < A.R p i) ∧
    (∀ i, 1 ≤ ‖A.Z p i‖ - A.R p i ∧ ‖A.Z p i‖ + A.R p i ≤ Real.exp p.H) ∧
    ∀ i j, i ≠ j → Disjoint (Metric.ball (A.Z p i) (A.R p i)) (Metric.ball (A.Z p j) (A.R p j)) :=
  ⟨p.height.1,fun i => p.radius_pos hn (A.mark i),fun i => p.band hn (A.mark_off i),
    fun i j h => p.apart_disks hn (A.mark_off i) (A.mark_off j) (A.mark_inj.ne h)⟩

theorem angular_nonneg (x : A.Angular) : 0 ≤ A.angularMass x := (A.good _).nonneg _

theorem angular_square {S : ℝ} (h : ∀ s : Finset V, ∑ v ∈ s, (A.flow.b (weight none) v)^2 ≤ S)
    (s : Finset A.Angular) : ∑ v ∈ s, (A.angularMass v)^2 ≤ S := by
  have he := h (s.image Subtype.val)
  rw [Finset.sum_image Subtype.val_injective.injOn] at he
  exact he

theorem h_mark (i : A.Index) : halfWidth (A.Z p) (A.R p) i = p.h (A.mark i) := by
  rw [Poles.h,if_pos (A.mark_off i)]
  rfl

theorem t_mark (i : A.Index) : tau (A.Z p i) (A.R p i) = p.timeAt (A.mark i) := by
  rw [Poles.timeAt,if_pos (A.mark_off i)]
  rfl
end CFMPA.Quant.Physical.Tower.Address
