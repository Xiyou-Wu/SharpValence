import Lean_Code.Proofs.Local.Tiling

/-! R2 Proposition prop:canonical and Corollary cor:canonical in the
CFMP7 actual development. For each choice of oriented numbering and
component the canonical cells are exactly the given lifted tetrahedra. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open CFMP7.Combinatorics CFMP7.Combinatorics.Growing
open CFMPA.Descent
variable {T : Type} (P : Pairing T) {L : Edge P → ℝ}

theorem positive_lengths (h : ∀ e, 1 < Real.cosh (L e))
    (hc : ∀ (t : T) (j k : Fin 6), 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k))))
    (t : T) : Tilt.Positive (gramOf (edgeMap P) (Real.cosh ∘ L) h t) := by
  let z (j : Fin 6) := Real.cosh (L (read P (t,j)))
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) z Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6)) z Finset.univ_nonempty
  apply Tilt.supporting _ (show 1 ≤ z k from (h _).le) (hj k (Finset.mem_univ _)) (hc t j k)
  · intro l m hlm
    change -z j ≤ if l = m then 1 else -z (Glue.index l m)
    rw [if_neg hlm]
    exact neg_le_neg (hj _ (Finset.mem_univ _))
  · intro l m hlm
    change (if l = m then 1 else -z (Glue.index l m)) ≤ -z k
    rw [if_neg hlm]
    exact neg_le_neg (hk _ (Finset.mem_univ _))

/-- The numerical criterion on any developed geometric triangulation.
The hypotheses concern only labelled wall normals, ordinary tetrahedra,
face identifications, disjoint interiors, and readings from the finite base. -/
theorem of_lengths [Finite T] {I J : Type} [Nonempty J] {n : I → V4} {t : J → Tile n}
    (h : ∀ e, 1 < Real.cosh (L e))
    (hc : ∀ (t : T) (j k : Fin 6), 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k))))
    (hn : WallNormals n) (ha : ∀ j, Ordinary (t j).A)
    {Q : Pairing J} (sp : Development.Shares Q t) (sep : SeparateTiles t)
    (base : J → T) (reads : ∀ j i, Frame.slots (t j).A i = Real.cosh (L (read P (base j,i)))) :
    Decomposes n hn t :=
  tiles P h (positive_lengths P h hc) hn (ha := ha)
    (fun j i => ⟨_,_,sp j i,Development.opposite sp ha sep j i⟩) sep base reads

def Canonical (L : Edge P → ℝ) : Prop :=
  Orientable P ∧ ∀ {Q : Flags.Pairing T} (r : Relabel P (Glue.pairing Q)) (b : T),
    Nonempty (Members Q b) →
    ∃ (n : ↥(Labels r b) → V4) (t : Members Q b → Tile n)
      (hn : WallNormals n) (sp : Development.Shares (Actual.lifted r b) t),
      (∀ j, (t j).label = label r j) ∧
      (∀ j i, Frame.slots (t j).A i = Real.cosh (L (read P (Actual.base j,i)))) ∧
      (∀ j, Ordinary (t j).A) ∧ SeparateTiles t ∧
      (∀ move first last, lorentz (n (permLabels r move b first))
        (n (permLabels r move b last)) = lorentz (n first) (n last)) ∧
      Decomposes n hn t ∧
      ∃ h : Realization.Glued (Development.compatible sp) ≃ₜ wallRegion n,
        (∀ j x, (h (point (Development.compatible sp) j x)).val = (t j).point hn x) ∧
        ∀ z, (h z).val ∈ frontier (wallRegion n) ↔ z ∈ boundary (Development.compatible sp)

variable [Fintype T] [Nonempty T]

theorem canonical (o : Orientable P) (d : Seven P) (g : Geometry P L)
    (h : ∀ e, 1 < Real.cosh (L e))
    (pos : ∀ k, Tilt.Positive (gramOf (edgeMap P) (Real.cosh ∘ L) h k)) :
    Canonical P L := by
  refine ⟨o,?_⟩
  intro Q r b live
  obtain ⟨K,hK,dev⟩ := Actual.actual r d
  have eq := rigidity P g (geometry_equations P hK)
  subst K
  obtain ⟨n,t,hn,sp,labels,reads,ha,sep,move,homeo⟩ := dev b live
  refine ⟨n,t,hn,sp,labels,reads,ha,sep,move,?_,homeo⟩
  exact tiles P h pos hn (ha := ha) (fun j i =>
    ⟨_,_,sp j i,Development.opposite sp ha sep j i⟩) sep Actual.base reads

theorem lengths (o : Orientable P) (d : Seven P) (g : Geometry P L)
    (hc : ∀ (t : T) (j k : Fin 6), 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k)))) : Canonical P L :=
  canonical P o d g (fun e => Local.cosh_gt (g.1 e)) (positive_lengths P _ hc)

theorem nine (o : Orientable P) (hn : Review.NoReturn P) (hd : ∀ e, 9 ≤ degree P e)
    (g : Geometry P L) : Canonical P L :=
  canonical P o (fun e => le_trans (by decide : 7 ≤ 9) (hd e)) g
    (fun e => Local.cosh_gt (g.1 e)) (Nine.supporting_of_nine P hn hd g)

theorem two (o : Orientable P) (f : Edge P ≃ Bool) (hs : Two.Sparse P f)
    (h7 : 7 ≤ degree P (f.symm true))
    (hd : degree P (f.symm true) < degree P (f.symm false))
    (g : Geometry P L) : Canonical P L := by
  have d : Seven P := by
    intro e
    obtain ⟨b,rfl⟩ := f.symm.surjective e
    cases b
    · exact h7.trans hd.le
    · exact h7
  exact canonical P o d g (fun e => Local.cosh_gt (g.1 e))
    (Two.supporting P f hs h7 hd (geometry_equations P g))

theorem word {n : ℕ} [NeZero n] (w : Family.Word n) (hn : 2 ≤ n)
    {K : Edge (Family.pairing w) → ℝ} (g : Geometry (Family.pairing w) K) :
    Canonical (Family.pairing w) K :=
  canonical _ (Family.orientable w) (Family.seven w hn) g (fun e => Local.cosh_gt (g.1 e))
    (Two.word_supporting w hn (geometry_equations _ g))

end CFMPA.Kojima
