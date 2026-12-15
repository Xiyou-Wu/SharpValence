import Lean_Code.Proofs.Family.ObserverLayer
import Lean_Code.Proofs.Sharp.Loop

/-! R2 Proposition turn:lift. Actual cyclic order and actual lifted
edges. An arbitrary observer, a single cutoff for the whole ring and all
choices of detours, and a real winding number calculation. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual CFMPA.Sharp Filter Topology
open scoped unitInterval Classical
variable {W J T : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

def TurnRing (t : J → Tile n) (a b : W) (C : ℕ → W) {k : ℕ} (ω : Fin k → ℝ) : Prop :=
  Tiled t a b ∧ Nonempty (Poles n a b) ∧ C k = C 0 ∧ ∑ i, ω i = 2*π ∧
  (∀ i : Fin k, FaceAt t a b (C i) (C (i.val+1)) (C (i.val+1))) ∧
  ∀ p : Poles n a b, ∀ i : Fin k, (p.z (C (i.val+1)) / p.z (C i)).arg = ω i

variable {C : ℕ → W} {k : ℕ} {ω : Fin k → ℝ}

theorem viewed_winding (R : TurnRing t a b C ω) (p : Poles n a b)
    {o : H} (ho : p.Inside o) (D : ℕ → Set J) (seen : ∀ j, ∀ᶠ l in atTop, j ∈ D l) :
    ∀ᶠ l in atTop, let O := p.outer t R.1.hn (D l)
      let z := p.z ∘ C
      (∀ i : Fin k, OuterTree t a b (D l) (C i) (C (i.val+1)) →
        ∃ γ : Path (z i) (z (i.val+1)), p.Viewed t O o (C i) (C (i.val+1)) γ) ∧
      (∀ (i : Fin k) (γ : Path (z i) (z (i.val+1))),
        p.Viewed t O o (C i) (C (i.val+1)) γ →
        (∀ u, γ u ≠ 0) ∧ variation γ = (z (i.val+1) / z i).arg ∧
          variation γ = ω i ∧ |variation γ| < π) ∧
      (∀ γ : (i : Fin k) → Path (z i) (z (i.val+1)),
        (∀ i : Fin k, p.Viewed t O o (C i) (C (i.val+1)) (γ i)) →
        (∀ u, joinPath z k γ u ≠ 0) ∧ joinPath z k γ 0 = joinPath z k γ 1 ∧
        variation (joinPath z k γ) = 2*π) := by
  obtain ⟨g,_,hC,hs,faces,arg⟩ := R
  filter_upwards [p.clear_outer g ho D seen] with l hl
  have H (i : Fin k) {γ : Path (p.z (C i)) (p.z (C (i.val+1)))}
      (h : p.Viewed t (p.outer t g.hn (D l)) o (C i) (C (i.val+1)) γ) :=
    p.complete_viewed g ho hl (faces i) h
  refine ⟨fun _ => p.viewed_exists g.hn ho hl,fun i γ h =>
    ⟨(H i h).1,(H i h).2.1,(H i h).2.1.trans (arg p i),(H i h).2.2⟩,?_⟩
  intro γ h
  have hk : 0 < k := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp at hs
  let i₀ : Fin k := ⟨0,hk⟩
  have hz : (p.z ∘ C) 0 ≠ 0 := by
    have H' := (H i₀ (h i₀)).1 0
    rw [Path.source] at H'
    exact H'
  obtain ⟨hne,he⟩ := joinPath_sum _ _ γ hz (fun i => (H i (h i)).1)
  exact ⟨hne,by rw [Path.source,Path.target,Function.comp_apply,Function.comp_apply,hC],
    he.trans ((Finset.sum_congr rfl fun i _ => (H i (h i)).2.1.trans (arg p i)).trans hs)⟩

theorem actual_ring [Fintype T] [Nonempty T] (P : Pairing T)
    (h : Review.NoReturn P) (seven : Seven P) :
    ∃ (L : Spec.Edge P → ℝ) (Q : Flags.Pairing (T × ℤˣ))
      (r : Relabel (Cover.Q P) (Glue.pairing Q)),
    Geometry P L ∧ ∀ e : E Q,
      let m := Component.mark Q
      let k := degree (Cover.Q P) (m.down r e)
      ∃ (n : ↥(Labels r (component e)) → V4) (t : Members Q (component e) → Tile n)
        (A B : ↥(Labels r (component e))) (C : ℕ → ↥(Labels r (component e)))
        (ω : Fin k → ℝ),
        (∀ j, (t j).label = label r j) ∧
        (∀ i, m.slot r (visit r e i).val (m.order r e i).val.2 = e) ∧
        (∀ i : Fin k, ∃ a : Equiv.Perm Idx,
          Glue.index (a 0) (a 1) = (m.order r e i).val.2 ∧
          tileDet (t (visit r e i)) a < 0 ∧
          (t (visit r e i)).label (a 0) = A ∧
          (t (visit r e i)).label (a 1) = B ∧
          (t (visit r e i)).label (a 2) = C i ∧
          (t (visit r e i)).label (a 3) = C (i.val+1)) ∧
        (∀ i, 0 < ω i ∧ ω i < 21331/6800 ∧
          ω i = dihedral P (cosh ∘ L) ((base (visit r e i)).1,(m.order r e i).val.2)) ∧
        TurnRing t A B C ω := by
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
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 7) (Cover.seven P seven _)
  have gt := (hb (ringCell e 0) (Equiv.refl _)).1
  obtain ⟨A,B,C,hc,cycle⟩ := ring_cycle r e hl gt.ha gt.sep
  have hw : ∑ i, ω i = 2*π := by
    calc
      _ = ∑ s ∈ slots (Cover.Q P) (m.down r e), D (f.slot s) := by
        conv_rhs => rw [← Finset.sum_attach]
        exact Equiv.sum_comp (m.order r e) (fun s => D (f.slot s.val))
      _ = _ := (f.sum _ D).trans (g.2.1.turns _)
  have aux (i : Fin k) : Tiled t A B ∧ FaceAt t A B (C i) (C (i.val+1)) (C (i.val+1)) ∧
      ProjectedLeg t A B (C i) (C (i.val+1)) (ω i) := by
    obtain ⟨a,hs,hn,hA,hB,hC,hD⟩ := cycle i
    have H := projected_leg (hb (visit r e i) a).projected_turn hn
    have H' := initial_face t (visit r e i) a
    have H'' := (hb (visit r e i) a).1
    rw [hA,hB,hC,hD,hs] at H
    rw [hA,hB,hC,hD] at H'
    rw [hA,hB] at H''
    exact ⟨H'',H',H⟩
  let i₀ : Fin k := ⟨0,hk⟩
  refine ⟨n,t,A,B,C,ω,hl,visit_axis r e,cycle,
    fun i => ⟨(g.2.1.angles _).1,Quant.dihedral_lt P h seven g _,rfl⟩,
    (aux i₀).1,(aux i₀).2.2.1,hc,hw,fun i => (aux i).2.1,?_⟩
  intro p i
  obtain ⟨h₁,h₂⟩ := (aux i).2.2.2 p
  obtain ⟨γ,hγ⟩ := h₁
  exact (p.complete (aux i).1 (aux i).2.1 hγ).2.1.symm.trans (h₂ γ hγ).2

end CFMPA.Quant.Axis.Poles
#print axioms CFMPA.Quant.Axis.Poles.actual_ring
#print axioms CFMPA.Quant.Axis.Poles.viewed_winding
