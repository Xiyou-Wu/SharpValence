import Lean_Code.Proofs.Family.SourceLemma

/-! R2 Lemma 7.2. The abstract paired darts correspond exactly to
actual open edge subsets of X. A loop and two parallel edges are counted
by these subsets, independently of their endpoints. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set Filter Topology
open scoped unitInterval Classical
variable {X F : Type} {t : F → Triangle} {β : F → Plane → X} {a : SideAtlas t β}

def sidePoint (a : SideAtlas t β) (j : Dart F) (s : I) := β j.1 (a.edge j s)
def openSide (a : SideAtlas t β) (j : Dart F) :=
  {x : X | ∃ s : I, s ≠ 0 ∧ s ≠ 1 ∧ sidePoint a j s = x}

private theorem unique_param (a : SideAtlas t β) {j k : Dart F} {s u : I}
    (hs : s ≠ 0) (hs' : s ≠ 1) (h : sideAt a j s = sideAt a k u) : j = k ∧ s = u := by
  rcases j with ⟨i,l⟩
  rcases k with ⟨m,r⟩
  obtain ⟨rfl,e⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (a.unique i l s hs hs' r u e.symm)
  exact ⟨rfl,rfl⟩

private theorem fixed_side (a : SideAtlas t β) (j : Dart F) (s : I) (hs : s ≠ 0) (hs' : s ≠ 1)
    {x y : F × Plane} (e : Relation.EqvGen (SideStep a) x y) :
    (x = sideAt a j s ∨ x = sideAt a (a.mate j) s) ↔
    (y = sideAt a j s ∨ y = sideAt a (a.mate j) s) := by
  have H (b : Dart F) (u : I) :
      sideAt a b u = sideAt a j s ∨ sideAt a b u = sideAt a (a.mate j) s →
      sideAt a (a.mate b) u = sideAt a j s ∨ sideAt a (a.mate b) u = sideAt a (a.mate j) s := by
    rintro (he|he)
    · obtain ⟨rfl,rfl⟩ := unique_param a hs hs' he.symm
      exact .inr rfl
    obtain ⟨e,eu⟩ := unique_param a hs hs' he.symm
    rw [← e,← eu,a.invol]
    exact .inl rfl
  induction e with
  | rel _ _ h =>
    obtain ⟨b,u,rfl,rfl⟩ := h
    exact ⟨H b u,by simpa only [a.invol b] using H (a.mate b) u⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem side_point_eq (h : GluedSides a) (j k : Dart F) {s u : I} (hs : s ≠ 0) (hs' : s ≠ 1) :
    sidePoint a j s = sidePoint a k u ↔ (k = j ∨ k = a.mate j) ∧ s = u := by
  constructor
  · intro he
    have mem (i : Dart F) (v) : a.edge i v ∈ (t i.1).points :=
      (t i.1).compact.isClosed.frontier_subset ((a.sides _ _).mpr ⟨i.2,v,rfl⟩)
    have E : Relation.EqvGen (SideStep a) (sideAt a j s) (sideAt a k u) :=
      h _ _ _ _ (mem _ _) (mem _ _) he
    rcases (fixed_side a j s hs hs' E).mp (.inl rfl) with e|e
    · obtain ⟨eq,rfl⟩ := unique_param a hs hs' e.symm
      exact ⟨.inl eq.symm,rfl⟩
    obtain ⟨eq,rfl⟩ := unique_param a hs hs' e.symm
    exact ⟨.inr eq.symm,rfl⟩
  rintro ⟨rfl|rfl,rfl⟩
  · rfl
  exact (a.glue j _).symm

theorem open_side_eq (h : GluedSides a) (j k : Dart F) :
    openSide a j = openSide a k ↔ (sideRelation a).r j k := by
  constructor
  · intro he
    let s : I := ⟨1/2,by constructor <;> norm_num⟩
    have h0 : s ≠ 0 := fun h => by have e : (1:ℝ)/2 = 0 := congrArg Subtype.val h;norm_num at e
    have h1 : s ≠ 1 := fun h => by have e : (1:ℝ)/2 = 1 := congrArg Subtype.val h;norm_num at e
    have m : sidePoint a j s ∈ openSide a k := he ▸
      (show sidePoint a j s ∈ openSide a j from ⟨s,h0,h1,rfl⟩)
    obtain ⟨u,_,_,hu⟩ := m
    rcases ((side_point_eq h j k h0 h1).mp hu.symm).1 with e|e
    · exact .inl e.symm
    exact .inr (by rw [e,a.invol])
  rintro (rfl|rfl)
  · rfl
  ext x
  simp only [openSide,sidePoint,a.glue]

def sideEquiv (h : GluedSides a) : SurfaceEdges a ≃ ↥(range (openSide a)) :=
  let f : SurfaceEdges a → ↥(range (openSide a)) :=
    Quotient.lift (fun j => ⟨_,j,rfl⟩) (fun j k h' => Subtype.ext ((open_side_eq h j k).mpr h'))
  Equiv.ofBijective f ⟨by
    intro u v
    induction u using Quotient.inductionOn with
    | _ j =>
      induction v using Quotient.inductionOn with
      | _ k => exact fun e => Quotient.sound ((open_side_eq h j k).mp (congrArg Subtype.val e)),
    by
      rintro ⟨_,j,rfl⟩
      exact ⟨Quotient.mk _ j,rfl⟩⟩

theorem actualEuler_cells [Fintype F] (h : GluedSides a) :
    actualEuler a = ((range (projectedCorner t β)).ncard : ℤ)
      - (range (openSide a)).ncard + Fintype.card F := by
  rw [actualEuler,Nat.card_congr (sideEquiv h),Nat.card_coe_set_eq]

end CFMPA.Sharp
