import Lean_Code.Proofs.Sharp.Feet
import Lean_Code.Proofs.Quant.Omega

/-! R2 Proposition 4.1 and §7, for the marked development. Every branch
is a genuinely drawn path in the transverse plane. Marking.order is a
bijection of the lifted flag circuit with the base fiber. Orientation
of the ordered branch is fixed by the sign of the time-first determinant. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual CFMPA.Quant.Axis
open scoped Classical

variable {W J T : Type} {n : W → V4} {t : J → Tile n}

/-- Real turn values over all positively ordered drawings of the slot.
The complex paths include arbitrary finite nested detours, arbitrary
positive center scales and any proper transverse Lorentz frame. -/
def DrawnTurn (t : J → Tile n) (j : J) (i : Fin 6) (ω : ℝ) : Prop :=
  ∃ a : Equiv.Perm Idx, Glue.index (a 0) (a 1) = i ∧ tileDet (t j) a < 0 ∧
    ∃ (p : Poles n ((t j).label (a 0)) ((t j).label (a 1))) (s : W → ℝ),
      (∀ w, 0 < s w) ∧ ∃ γ,
        Drawn t ((t j).label (a 0)) ((t j).label (a 1)) (center p s)
          ((t j).label (a 2)) ((t j).label (a 3)) γ ∧ variation γ = ω

theorem drawn_iff (j : J) (d : Fin 6 → ℝ)
    (h : ∀ a : Equiv.Perm Idx, BoundAt t j a (d (Glue.index (a 0) (a 1))))
    (i : Fin 6) (ω : ℝ) : DrawnTurn t j i ω ↔ ω = d i := by
  constructor
  · rintro ⟨a,rfl,ha,p,s,hs,γ,hγ,rfl⟩
    have H := (((h a).2.2 p s hs).2 γ hγ).2.2.2.2.2
    rwa [if_neg ha.not_gt] at H
  · rintro rfl
    obtain ⟨a,hi,ha⟩ := positive_order (t j) ((h (Equiv.refl _)).1.ha j) i
    obtain ⟨p⟩ := (h a).2.1
    have K := (h a).2.2 p (fun _ => 1) (fun _ => zero_lt_one)
    obtain ⟨γ,hγ⟩ := K.1
    refine ⟨a,hi,ha,p,fun _ => 1,fun _ => zero_lt_one,γ,hγ,?_⟩
    have H := (K.2 γ hγ).2.2.2.2.2
    rwa [if_neg ha.not_gt,hi] at H

variable [Fintype T] {P : Pairing T} {Q : Flags.Pairing T}

def visit (r : Relabel P (Glue.pairing Q)) (e : E Q)
    (i : Fin (degree P ((Component.mark Q).down r e))) : Members Q (component e) :=
  ⟨(Marking.upper e i).1.1,(idx_edge (Marking.upper e i)).symm.trans
    (congrArg component (Marking.upper_edge e i))⟩

theorem visit_axis (r : Relabel P (Glue.pairing Q)) (e : E Q)
    (i : Fin (degree P ((Component.mark Q).down r e))) :
    (Component.mark Q).slot r (visit r e i).val ((Component.mark Q).order r e i).val.2 = e :=
  ((Component.mark Q).slot_pos r (Marking.upper e i)).trans (Marking.upper_edge e i)

variable [Nonempty T]

theorem actual_positive_turns (P : Pairing T) (h : Review.NoReturn P) (seven : Seven P) :
    ∃ (L : Spec.Edge P → ℝ) (Q : Flags.Pairing (T × ℤˣ))
      (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    Geometry P L ∧ ∀ e : E Q,
      let m := Component.mark Q
      let k := degree (Cover.Q P) (m.down r e)
      ∃ (n : ↥(Labels r (component e)) → V4) (t : Members Q (component e) → Tile n)
        (ω : Fin k → ℝ),
        (∀ j, (t j).label = label r j) ∧
        (∀ i, m.slot r (visit r e i).val (m.order r e i).val.2 = e) ∧
        (∀ i θ, DrawnTurn t (visit r e i) (m.order r e i).val.2 θ ↔ θ = ω i) ∧
        (∀ i, 0 < ω i ∧ ω i < 21331/6800 ∧
          ω i = dihedral P (cosh ∘ L) ((base (visit r e i)).1,(m.order r e i).val.2)) ∧
        ∑ i, ω i = 2*π := by
  obtain ⟨L,g,_⟩ := CFMPA.main P h seven
  obtain ⟨Q,r,dev⟩ := actual_omega P h seven g
  let f := Descent.projection P (Cover.noFlip_of_coherent P
    ((Review.noReturn_iff_coherent P).mp h))
  refine ⟨L,Q,r,g,fun e => ?_⟩
  let m := Component.mark Q
  let k := degree (Cover.Q P) (m.down r e)
  obtain ⟨n,t,hl,hr,hb⟩ := dev (component e) ⟨⟨(Marking.start e).1.1,rfl⟩⟩
  let D := dihedral P (cosh ∘ L)
  let ω (i : Fin k) := D (f.slot (m.order r e i).val)
  refine ⟨n,t,ω,hl,visit_axis r e,fun i θ => ?_,fun i => ?_,?_⟩
  · exact drawn_iff (visit r e i) (fun s => D ((base (visit r e i)).1,s))
      (hb (visit r e i)) _ θ
  · exact ⟨(g.2.1.angles _).1,Quant.dihedral_lt P h seven g _,rfl⟩
  · calc
      _ = ∑ s ∈ slots (Cover.Q P) (m.down r e), D (f.slot s) := by
        conv_rhs => rw [← Finset.sum_attach]
        exact Equiv.sum_comp (m.order r e) (fun s => D (f.slot s.val))
      _ = _ := (f.sum _ D).trans (g.2.1.turns _)

end CFMPA.Sharp
