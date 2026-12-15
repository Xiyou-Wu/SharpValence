import Lean_Code.Foundations.Assembly.LiftCompact
import Lean_Code.Foundations.Assembly.Rigid
import Lean_Code.Foundations.Descent.WallSeparation

/-! R1 §7. Passage from the actual lifted length bounds to
the null-set hypothesis for the marked-deck theorem. -/

namespace CFMP7.Assembly.Lifts
open Spec Descent.Rigidity Realization
noncomputable section

private theorem slot_read (A : Realization.Gram) (i j : Idx) (h : i ≠ j) :
    ∃ k, Frame.slots A k = edge A i j := by
  have increasing (a b : Idx) (hab : a < b) : ∃ k, Frame.slots A k = edge A a b := by
    fin_cases a <;> fin_cases b <;> first | exfalso; revert hab; decide | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩
  rcases lt_or_gt_of_ne h with h|h
  · exact increasing i j h
  · rw [edge_swap A j i]
    exact increasing j i h

variable {T U E Γ I : Type} [Fintype T] [Nonempty T] {P : Realization.Pairing T}
  {m : Lifts P U E Γ} {l : E → ℝ} {K : Set H} {n : I → V4}

def Covers (m : Lifts P U E Γ) (l : E → ℝ) (K : Set H) (n : I → V4) : Prop :=
  ∀ y ∈ K, ∃ (u : U) (A : Realization.Gram) (x : Piece A) (F : Vec →ₗ[ℝ] V4)
      (a : Idx → I), Frame.slots A = Limits.X l ∘ m.slot u ∧
    (∀ v w, lorentz (F v) (F w) = form A v w) ∧
    (∀ i, n (a i) = F (Pi.single i 1)) ∧ y.val = F (Realization.normalize A x.val)

theorem null_of_lifted (h7 : Seven P) (hl : m.LimitData l)
    (hk : Convex ℝ (klein '' K)) (hn : ∀ i, lorentz (n i) (n i) = 1)
    (inc : ∀ i, plane (n i) ⊆ K) (out : ∀ i, ∀ x ∈ K, lorentz x.val (n i) ≤ 0)
    (dis : Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))))
    (blocks : m.Covers l K n) : NullAtInfinity K := by
  obtain ⟨b,hb,_,hB⟩ := compact_lift_shapes h7 hl
  refine null_of_blocks hk hn ?_ (sub_pos.mpr hb) ?_
  · intro i j hij
    exact separated_normals (hn i) (hn j) (dis hij)
      (fun x hx => out j x (inc i hx)) (fun x hx => out i x (inc j hx))
  · intro y hy
    obtain ⟨u,A,x,F,a,he,hF,ha,hx⟩ := blocks y hy
    refine ⟨A,x,F,a,?_,hF,ha,hx⟩
    intro i j hij
    obtain ⟨k,hk⟩ := slot_read A i j hij
    have hu := (hB u).1.1
    rw [← he] at hu
    have lo := hu.1 k
    have hi := hu.2 k
    rw [hk,edge] at lo hi
    constructor <;> linarith

theorem deck_of_lifted {W : Type} [MetricSpace W] {g : W ≃ₜ W} (h7 : Seven P)
    (hl : m.LimitData l) (d : H → H → ℝ) (dev : W → H) (f : H → H) (L : ℝ)
    (p : I → V4) (hd : Distance d) (hk : Domain (Set.range dev))
    (hi : ∀ x y, d (dev x) (dev y) = dist x y) (hf : ∀ z, f (dev z) = dev (g z))
    (hL : 1 ≤ L) (hb : ∀ x y, dist x y ≤ L * dist (g x) (g y) ∧ dist (g x) (g y) ≤ L * dist x y)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (p i) (p i) = 1)
    (hp : ∀ i, plane (n i) ⊆ Set.range dev) (hq : ∀ i, f '' plane (n i) = plane (p i))
    (flags : ∀ z, MatchedFlags n p (dev z) (dev (g z)))
    (out : ∀ i, ∀ x ∈ Set.range dev, lorentz x.val (n i) ≤ 0)
    (dis : Pairwise (fun i j => Disjoint (plane (n i)) (plane (n j))))
    (blocks : m.Covers l (Set.range dev) n) : DeckData g :=
  ⟨d,dev,f,L,I,n,p,hd,hk,null_of_lifted h7 hl hk.convex hn hp out dis blocks,
    hi,hf,hL,hb,hn,hm,hp,hq,flags⟩

end
end CFMP7.Assembly.Lifts
