import Lean_Code.Interfaces.DiskIndex
import Lean_Code.Proofs.Cover.RadialSupport
import Lean_Code.Proofs.RadialMass

/-! R2 Lemma displace. Restrict exact displacements to the supports
which actually enter the seven-terminal annulus inequality. -/
noncomputable section
namespace CFMPA.Quant.Physical.Tower.Address
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Combinatorics
open CFMP7.Combinatorics.StepTower CFMPA.Quant.Axis CFMPA.Radial CFMP7.Winding
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T V J : Type} [Fintype T] {Q : Flags.Pairing T} {w : Tower Q} (A : w.Address V)
  {n : V → V4} {t : J → Tile n} (p : Poles n (A.pole true) (A.pole false))

def spokeWidth (j : Fin 7) := halfWidth (A.Z p) (A.R p) (.inl j)
def smallWidth (v : A.Angular) := halfWidth (A.Z p) (A.R p) (.inr (.inl v))
def laterWidth (v : Support A) := halfWidth (A.Z p) (A.R p) (.inr (.inr v))
def laterTime (v : Support A) := tau (A.Z p (.inr (.inr v))) (A.R p (.inr (.inr v)))
def laterPoint (v : Support A) := A.Z p (.inr (.inr v))
def spokeTime (j : Fin 7) := tau (A.Z p (.inl j)) (A.R p (.inl j))
def spokePoint (j : Fin 7) := A.Z p (.inl j)

def massLimit (k : Option ℕ) (S : ℝ) :=
  ∀ s : Finset V, ∑ v ∈ s, (A.flow.b (weight k) v)^2 ≤ S

theorem finite_energy {S : ℝ} {k : Option ℕ} (h : A.massLimit k S) :
    Summable (fun m => ∑ v ∈ A.flow.G m, (A.flow.b (weight k) v)^2) :=
  layer_sums h A.flow.G A.flow.apart

variable (lift : OnLift t (A.pole true) (A.pole false) A.flow)
  (d : Displacement t (A.pole true) (A.pole false) (A.terminal 0) (A.terminal 6) p)
include lift d

theorem angle_route {S : ℝ} (h : A.massLimit none S)
    {γ : Path (p.z (A.terminal 0)) (p.z (A.terminal 6))}
    (hg : p.Walk t (A.terminal 0) (A.terminal 6) γ) :
    |variation γ| ≤ spread (A.spokeWidth p 0) + spread (A.spokeWidth p 6) +
      2 * ∑' i, A.angularMass i * spread (A.smallWidth p i) := by
  have he := d.angular lift (A.good none) (A.finite_energy h)
    (by rw [A.first_term,A.last_term]; exact A.angle_src w) angle_unit γ hg
  rw [spokeWidth,spokeWidth,h_mark,h_mark]
  apply he.trans
  apply le_of_eq
  change _ + 2 * _ = _ + 2 * _
  have hs : ∑' v, A.flow.b (weight none) v * p.ψ v =
      ∑' i, A.angularMass i * spread (A.smallWidth p i) := by
    let f (v) := A.flow.b (weight none) v * p.ψ v
    let I := {v | A.flow.b (weight none) v ≠ 0}
    have hsub : Function.support f ⊆ I := fun v hv => left_ne_zero_of_mul hv
    rw [← show ∑' i : I, f i = ∑' v, A.flow.b (weight none) v * p.ψ v from
      tsum_subtype_eq_of_support_subset hsub]
    apply tsum_congr
    intro i
    rw [smallWidth,h_mark]
    rfl
  rw [hs]
  rfl

theorem route {S : ℝ} {s : Bool} (h : A.massLimit (some s.toNat) S)
    {x y : V} {b : Support A → ℝ} (hr : Route A s x y b) :
    p.radial x y ≤ p.h x + p.h y + 2 * ∑' v, b v * A.laterWidth p v := by
  obtain ⟨U,hq,ends,read⟩ := hr
  obtain ⟨c,hc,_,ic,dom,est⟩ := d.radial lift (A.good (some s.toNat))
    (A.finite_energy h) 1 x y U hq ends
  apply est.trans_eq
  congr 2
  let f (v) := A.flow.after 1 c v * p.h v
  let I := {v | ∃ s : Bool, A.flow.b (side s) v ≠ 0}
  have sub : Function.support f ⊆ I := by
    intro v hv
    have e : 0 < A.flow.after 1 c v :=
      lt_of_le_of_ne (hc.after_nonneg _) (left_ne_zero_of_mul hv).symm
    exact ⟨s,((mul_pos hq e).trans_le (dom v)).ne'⟩
  rw [← show ∑' i : I, f i = ∑' v, A.flow.after 1 c v * p.h v from
    tsum_subtype_eq_of_support_subset sub]
  apply tsum_congr
  intro i
  rw [laterWidth,h_mark,read c hc ic]
  rfl

variable (hn : WallNormals n)
include hn

omit hn in
theorem incoming {S : ℝ} {s : Bool} (h : A.massLimit (some s.toNat) S)
    {v : Support A} {b : Support A → ℝ} (hr : Route A s (A.pole s) v.val b) :
    Annulus.Flow.along p.H s (A.laterTime p v) ≤
      A.laterWidth p v + 2 * ∑' i, b i * A.laterWidth p i := by
  have hi : Off (A.pole true) (A.pole false) v.val := A.mark_off (.inr (.inr v))
  have he := A.route p lift d h hr
  have his : ¬ Off (A.pole true) (A.pole false) (A.pole s) := by
    cases s
    · exact fun a => a.2 rfl
    exact fun a => a.1 rfl
  rw [Poles.h,if_neg his,zero_add] at he
  rw [laterWidth,h_mark,laterTime,t_mark]
  apply le_trans _ he
  rw [Poles.radial,if_neg (fun e => his e.1)]
  have hne : A.pole false ≠ A.pole true :=
    (A.code 0).injective.ne (w.start.ang.inj.ne (by decide))
  change Annulus.Flow.along p.H s (p.timeAt v.val) ≤ _
  rw [Poles.timeAt,if_pos hi,Poles.timeAt,if_neg his]
  cases s
  · rw [if_neg hne]
    exact le_abs_self _
  rw [if_pos rfl,zero_sub,abs_neg]
  exact le_abs_self _

theorem outgoing {S : ℝ} {s : Bool} (h : A.massLimit (some s.toNat) S)
    {v : Support A} {j : Fin 7} {b : Support A → ℝ}
    (hr : Route A s v.val (A.code 0 (w.start.radial s j).d) b) :
    Annulus.cylinder (A.spokeTime p j) (A.spokePoint p j) (A.laterTime p v) (A.laterPoint p v) ≤
      A.laterWidth p v + A.spokeWidth p j + 2 * ∑' i, b i * A.laterWidth p i := by
  rw [← A.term_eq] at hr
  have hi : Off (A.pole true) (A.pole false) v.val := A.mark_off (.inr (.inr v))
  have he := A.route p lift d h hr
  rw [p.radial_symm hn,Poles.radial,if_pos ⟨A.term_off _,hi⟩] at he
  rw [spokeTime,t_mark,laterTime,t_mark,laterWidth,h_mark,spokeWidth,h_mark]
  exact he
end CFMPA.Quant.Physical.Tower.Address
