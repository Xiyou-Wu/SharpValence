import Lean_Code.Proofs.Global.SidePositions

/-! R2 Lemma 7.2. The oriented corner permutation is obtained from
the side involution. No tangent chart and no corner order are inputs. -/
noncomputable section
namespace CFMPA.Sharp.OrientedSides
open CFMPA.HalfPlane CFMPA.Dir CFMPA.Dir.Sector Real Set Filter Topology
open scoped unitInterval Classical

variable {X F : Type} {t : F → Triangle} {β : F → Plane → X}
    {a : SideAtlas t β} {η : F → ℝ} (o : OrientedSides a η)

private theorem same_order {i j k l m : Fin 3} {u : Triangle} {r : ℝ}
    (a : i ≠ j) (b : j ≠ k) (c : k ≠ i)
    (d : i ≠ l) (e : l ≠ m) (f : m ≠ i)
    (h : 0 < r * orient (u.vertex i) (u.vertex j) (u.vertex k))
    (h' : 0 < r * orient (u.vertex i) (u.vertex l) (u.vertex m)) : j = l := by
  have H : ∀ i j k l m : Fin 3, i ≠ j → j ≠ k → k ≠ i → i ≠ l → l ≠ m → m ≠ i →
      (l = j ∧ m = k) ∨ (l = k ∧ m = j) := by decide
  rcases H _ _ _ _ _ a b c d e f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  unfold orient det at *
  linarith

include o in
private theorem inj_pair (i j k : Dart F → Fin 3) (r : F → ℝ)
    (hi : ∀ b, i b ≠ j b ∧ j b ≠ k b ∧ k b ≠ i b ∧
      0 < r b.1 * orient ((t b.1).vertex (i b)) ((t b.1).vertex (j b)) ((t b.1).vertex (k b)))
    (hs : ∀ b, liftK (a.atH b 0) + liftK (a.atH b 1) =
      liftK ((t b.1).vertex (i b)) + liftK ((t b.1).vertex (j b))) :
    Function.Injective (fun b => (b.1,i b)) := by
  intro b c he
  obtain ⟨h,hh⟩ := Prod.mk.inj he
  have hb := hi b
  rw [h,hh] at hb
  have hc := hi c
  have hk := same_order hb.1 hb.2.1 hb.2.2.1 hc.1 hc.2.1 hc.2.2.1 hb.2.2.2 hc.2.2.2
  exact o.same_edge h (by rw [hs,hs,h,hh,hk])

theorem next_exists [Finite F] : ∃ next, o.Next next := by
  choose i j k h using o.ordered
  have hs (b) : liftK (a.atH b 0) + liftK (a.atH b 1) =
      liftK ((t b.1).vertex (i b)) + liftK ((t b.1).vertex (j b)) := by
    rcases (h b).2.2.2.2 with ⟨_,hi,hj⟩|⟨_,hi,hj⟩
    · rw [hi,hj]
    rw [hi,hj,add_comm]
  have hi := o.inj_pair i j k η (fun b =>
    ⟨(h b).1,(h b).2.1,(h b).2.2.1,(h b).2.2.2.1⟩) hs
  have hj := o.inj_pair j i k (fun f => -η f) (by
    intro b
    obtain ⟨e1,e2,e3,hp,_⟩ := h b
    refine ⟨e1.symm,e3.symm,e2.symm,?_⟩
    unfold orient det at hp ⊢
    simp only [Prod.fst_sub,Prod.snd_sub] at hp ⊢
    convert hp using 1;ring) (fun b => (hs b).trans (add_comm _ _))
  let I₀ : Equiv.Perm (Dart F) := Equiv.ofBijective _ ⟨hi,Finite.surjective_of_injective hi⟩
  let I₁ : Equiv.Perm (Dart F) := Equiv.ofBijective _ ⟨hj,Finite.surjective_of_injective hj⟩
  let N := I₁.symm.trans (a.mate.trans I₀)
  refine ⟨N,?_⟩
  intro u
  obtain ⟨b,rfl⟩ := I₁.surjective u
  rw [show N (I₁ b) = I₀ (a.mate b) by simp [N]]
  refine ⟨b,rfl,rfl,?_⟩
  change (o.sign b < 0 ∧ (t b.1).vertex (j b) = a.atH b 0 ∧
    (t (a.mate b).1).vertex (i (a.mate b)) = a.atH (a.mate b) 0) ∨
    (0 < o.sign b ∧ (t b.1).vertex (j b) = a.atH b 1 ∧
    (t (a.mate b).1).vertex (i (a.mate b)) = a.atH (a.mate b) 1)
  have he := o.reverse b
  rcases (h b).2.2.2.2 with ⟨h1,_,hv⟩|⟨h1,_,hv⟩ <;>
    rcases (h (a.mate b)).2.2.2.2 with ⟨h2,hu,_⟩|⟨h2,hu,_⟩
  · linarith
  · exact .inr ⟨h1,hv,hu⟩
  · exact .inl ⟨h1,hv,hu⟩
  linarith

end CFMPA.Sharp.OrientedSides
