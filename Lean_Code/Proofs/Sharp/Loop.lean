import Lean_Code.Proofs.Sharp.Cycle
import Lean_Code.Proofs.Quant.ProjectedTurn

/-! Actual closed paths in one transverse plane for each lifted edge.
Variation of the concatenation is computed as a real number. -/
noncomputable section
namespace CFMPA.Sharp
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity CFMP7.Winding Real
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMP7.Assembly CFMPA.Descent.Actual CFMPA.Quant.Axis
open scoped Classical

def joinPath (z : ℕ → ℂ) : (k : ℕ) →
    ((i : Fin k) → Path (z i) (z (i.val+1))) → Path (z 0) (z k)
  | 0, _ => Path.refl _
  | k+1, γ => (joinPath z k (fun i => γ i.castSucc)).trans (γ (Fin.last k))

theorem joinPath_sum (z : ℕ → ℂ) (k : ℕ)
    (γ : (i : Fin k) → Path (z i) (z (i.val+1)))
    (hz : z 0 ≠ 0) (hne : ∀ i u, γ i u ≠ 0) :
    (∀ u, joinPath z k γ u ≠ 0) ∧ variation (joinPath z k γ) = ∑ i, variation (γ i) := by
  induction k with
  | zero =>
    rw [joinPath,Finset.univ_eq_empty,Finset.sum_empty]
    refine ⟨fun _ => hz,?_⟩
    change variation (fun _ => z 0) = 0
    rw [variation_eq_of_lift (continuous_const (y := (z 0).arg)) (fun _ => rfl),sub_self]
  | succ k ih =>
    obtain ⟨hl,he⟩ := ih (fun i => γ i.castSucc) (fun i => hne i.castSucc)
    rw [joinPath,variation_trans _ _ hl (hne _),he,Fin.sum_univ_castSucc]
    exact ⟨trans_ne _ _ hl (hne _),rfl⟩

variable {W J T : Type} {n : W → V4} {t : J → Tile n} {a b c d : W}

def ProjectedLeg (t : J → Tile n) (a b c d : W) (w : ℝ) : Prop :=
  Nonempty (Poles n a b) ∧
  ∀ p : Poles n a b,
    (∃ γ : Path (p.z c) (p.z d), p.Walk t c d γ) ∧
    ∀ γ : Path (p.z c) (p.z d), p.Walk t c d γ →
      (∀ u, γ u ≠ 0) ∧ variation γ = w

theorem projected_leg {j : J} {perm : Equiv.Perm Idx} {w : ℝ}
    (h : ProjectedTurn t j perm w) (hs : tileDet (t j) perm < 0) :
    ProjectedLeg t ((t j).label (perm 0)) ((t j).label (perm 1))
      ((t j).label (perm 2)) ((t j).label (perm 3)) w := by
  refine ⟨h.1,fun p => ⟨(h.2 p).1,fun γ hγ => ?_⟩⟩
  have H := (h.2 p).2 γ hγ
  exact ⟨H.1,by simpa only [if_neg hs.not_gt] using H.2.2.2.2.2⟩

def WindingOnce (t : J → Tile n) (a b : W) (C : ℕ → W) (k : ℕ) : Prop :=
  Nonempty (Poles n a b) ∧ C k = C 0 ∧
  ∀ p : Poles n a b, let z := p.z ∘ C
    (∃ γ : (i : Fin k) → Path (z i) (z (i.val+1)),
      ∀ i : Fin k, p.Walk t (C i) (C (i.val+1)) (γ i)) ∧
    ∀ γ : (i : Fin k) → Path (z i) (z (i.val+1)),
      (∀ i : Fin k, p.Walk t (C i) (C (i.val+1)) (γ i)) →
      (∀ u, joinPath z k γ u ≠ 0) ∧
      joinPath z k γ 0 = joinPath z k γ 1 ∧ variation (joinPath z k γ) = 2*π

theorem winding_once {k : ℕ} (hk : 0 < k) {C : ℕ → W} {w : Fin k → ℝ}
    (hc : C k = C 0) (h : ∀ i : Fin k, ProjectedLeg t a b (C i) (C (i.val+1)) (w i))
    (hw : ∑ i, w i = 2*π) : WindingOnce t a b C k := by
  let i₀ : Fin k := ⟨0,hk⟩
  refine ⟨(h i₀).1,hc,fun p => ⟨Classical.skolem.mp (fun i => ((h i).2 p).1),
    fun γ hγ => ?_⟩⟩
  have H (i) := ((h i).2 p).2 _ (hγ i)
  have hz : (p.z ∘ C) 0 ≠ 0 := by
    have H' := (H i₀).1 0
    rw [Path.source] at H'
    exact H'
  obtain ⟨hne,he⟩ := joinPath_sum _ _ γ hz (fun i => (H i).1)
  exact ⟨hne,by rw [Path.source,Path.target,Function.comp_apply,Function.comp_apply,hc],
    he.trans ((Finset.sum_congr rfl fun i _ => (H i).2).trans hw)⟩

theorem actual_winding [Fintype T] [Nonempty T] (P : Pairing T)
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
        WindingOnce t A B C k ∧
        (∀ i : Fin k, ∃ a : Equiv.Perm Idx,
          Glue.index (a 0) (a 1) = (m.order r e i).val.2 ∧
          tileDet (t (visit r e i)) a < 0 ∧
          (t (visit r e i)).label (a 0) = A ∧
          (t (visit r e i)).label (a 1) = B ∧
          (t (visit r e i)).label (a 2) = C i ∧
          (t (visit r e i)).label (a 3) = C (i.val+1) ∧
          ProjectedLeg t A B (C i) (C (i.val+1)) (ω i)) ∧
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
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 7) (Cover.seven P seven _)
  have gt := (hb (ringCell e 0) (Equiv.refl _)).1
  obtain ⟨A,B,C,hc,cycle⟩ := ring_cycle r e hl gt.ha gt.sep
  have hw : ∑ i, ω i = 2*π := by
    calc
      _ = ∑ s ∈ slots (Cover.Q P) (m.down r e), D (f.slot s) := by
        conv_rhs => rw [← Finset.sum_attach]
        exact Equiv.sum_comp (m.order r e) (fun s => D (f.slot s.val))
      _ = _ := (f.sum _ D).trans (g.2.1.turns _)
  have leg (i : Fin k) : ProjectedLeg t A B (C i) (C (i.val+1)) (ω i) := by
    obtain ⟨a,hs,hn,hA,hB,hC,hD⟩ := cycle i
    have H := projected_leg (hb (visit r e i) a).projected_turn hn
    rw [hA,hB,hC,hD,hs] at H
    exact H
  refine ⟨n,t,A,B,C,ω,hl,visit_axis r e,winding_once hk hc leg hw,fun i => ?_,
    fun i => ⟨(g.2.1.angles _).1,Quant.dihedral_lt P h seven g _,rfl⟩,hw⟩
  obtain ⟨a,hs,hn,hA,hB,hC,hD⟩ := cycle i
  exact ⟨a,hs,hn,hA,hB,hC,hD,leg i⟩

end CFMPA.Sharp
