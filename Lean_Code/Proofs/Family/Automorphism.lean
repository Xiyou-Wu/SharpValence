import Lean_Code.Proofs.Family.Stabilizer
import Lean_Code.Proofs.Family.Match

/-! R2 §12. Actual composition of labelled pairing maps and the
automorphism group. These maps preserve the labelled geometric cells. -/
noncomputable section
namespace CFMPA.Family.Iso
open CFMP7 Spec Realization
variable {n : ℕ} {w v u : Word n}

def refl (w : Word n) : Iso w w where
  f := Equiv.refl _
  σ _ := Equiv.refl _
  mate _ _ := rfl
  label _ _ _ := rfl

def comp (F : Iso v u) (G : Iso w v) : Iso w u where
  f := G.f.trans F.f
  σ t := (G.σ t).trans (F.σ (G.f t))
  mate t i := by
    simp only [Equiv.trans_apply,G.mate,F.mate]
  label t i j := by
    simp only [Equiv.trans_apply,G.mate,G.label,F.label]

instance : Group (Iso w w) where
  one := refl w
  mul := comp
  inv := symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel F := by
    change F.symm.comp F = refl w
    apply Iso.ext
    · apply Equiv.ext; intro t; exact F.f.symm_apply_apply t
    · funext t
      simp only [comp,symm,refl,Equiv.symm_apply_apply]
      apply Equiv.ext; intro i
      exact (F.σ t).symm_apply_apply i

variable [NeZero n]

def autEquiv (hn : 2 ≤ n) {j : ℕ} (a : Weighted n j) :
    Iso a.1 a.1 ≃* Multiplicative ↥(AddAction.stabilizer (ZMod n) a) where
  toEquiv := (rotationEquiv hn a.1 a.1).trans
    ((Equiv.subtypeEquiv (Equiv.refl _) (by
      intro k
      exact ((AddAction.mem_stabilizer_iff).trans (shift_iff a a k)).symm)).trans
        (Multiplicative.ofAdd : _ ≃ _))
  map_mul' F G := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (F.f (G.f (0,0))).1 = F.dest 0 + G.dest 0
    rw [G.imageX,F.imageX]
    exact (F.dest_add hn _).trans (add_comm _ _)

theorem weight_eq (F : Iso w v) (hn : 2 ≤ n) : weight w = weight v := by
  convert shift_weight v (F.dest 0) using 2
  exact (funext (F.shift hn)).symm

theorem project_eq (F : Iso w v) (hn : 2 ≤ n) : F.project = reedge w v := by
  funext e
  obtain ⟨⟨t,j⟩,rfl⟩ := onto _ e
  rw [project_read, reedge_read (σ := Equiv.addRight (F.dest 0)) (F.shift hn)]
  unfold slot
  rw [(F.image hn t.1 t.2).1,(F.image hn t.1 t.2).2,F.dest_add hn]
  have K : ∀ i, permSlot (Equiv.refl _) i = i := by decide
  rw [K]
  rfl

theorem length_eq (F : Iso w v) (hn : 2 ≤ n) {L : Edge (pairing w) → ℝ}
    {K : Edge (pairing v) → ℝ} (g : Geometry (pairing w) L) (g' : Geometry (pairing v) K) :
    K ∘ F.project = L := by
  rw [F.project_eq hn]
  exact same_lengths (F.weight_eq hn) g g'

theorem gram_eq (F : Iso w v) (hn : 2 ≤ n) {L : Edge (pairing w) → ℝ}
    {K : Edge (pairing v) → ℝ} (g : Geometry (pairing w) L) (g' : Geometry (pairing v) K)
    (a : ∀ e, 1 < (Real.cosh ∘ L) e) (b : ∀ e, 1 < (Real.cosh ∘ K) e) (t : Tet n) :
    gramOf (edgeMap (pairing w)) (Real.cosh ∘ L) a t =
    gramOf (edgeMap (pairing v)) (Real.cosh ∘ K) b (F.f t) := by
  have E := same_lengths (F.weight_eq hn) g g'
  subst L
  rw [(F.image hn t.1 t.2).1,F.dest_add hn]
  unfold gramOf
  congr 1
  funext i j
  simp only [Function.comp_apply,edgeMap,reedge_read (σ := Equiv.addRight (F.dest 0)) (F.shift hn)]
  rfl

end CFMPA.Family.Iso
