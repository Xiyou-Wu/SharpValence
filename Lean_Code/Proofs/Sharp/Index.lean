import Lean_Code.Proofs.Sharp.Balance

/-! Locally constant signed counts on regular values off the projected
vertex images. Coincident or crossing projected edges are all counted
with multiplicity. -/
noncomputable section
namespace CFMPA.Sharp
open CFMPA.HalfPlane Real Set MeasureTheory Filter Topology
open scoped unitInterval Classical
variable {X Y F : Type} [TopologicalSpace Y] [T2Space Y] [Fintype F]
    {p : Plane → Y} {t : F → Triangle}
    {f : X → Y} {label : X → F} {β : F → Plane → X}

def score (p : Plane → Y) (t : F → Triangle) (η : F → ℝ) (b : Y) :=
  ∑ i, η i * count p (t i).points b

theorem local_score (hp : IsLocalHomeomorphOn p {z | 0 < z.2})
    (s : Branches p) (η : F → ℝ) (h : FaceCharts p t f label β)
    (a : SideAtlas t β) (hs : ∀ i, η i = 1 ∨ η i = -1) (hd : Sided p a η)
    (y : Y) (hy : y ∉ vertexImages p a)
    [∀ i, Fintype (fiber p (t i).points y)] :
    ∀ᶠ b in 𝓝 y, RegularValue p t b → score p t η b =
      ∑ z : SheetAt t p y, central η z := by
  letI : Fintype (Incidence p a y) := Fintype.ofInjective _ (atInc_inj a hy)
  have he : ∀ᶠ b in 𝓝 y, score p t η b = ∑ z : SheetAt t p y, crossing s η b z := by
    filter_upwards [eventually_all.mpr fun i => fiber_sum hp s (t i) y] with b hb
    rw [score,Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hb i,Finset.mul_sum]
    rfl
  have hc : ∀ᶠ b in 𝓝 y, ∀ z : SheetAt t p y, z.2.val ∉ frontier (t z.1).points →
      crossing s η b z = central η z := by
    refine eventually_all.mpr fun z => ?_
    by_cases hz : z.2.val ∈ frontier (t z.1).points
    · exact Eventually.of_forall fun _ h => (h hz).elim
    exact (interior_crossing s η z hz).mono fun _ he _ => he
  filter_upwards [he,hc,eventually_all.mpr (crossing_pair s η h a hs hd hy)] with b he hc hh
  intro hb
  let D (z : SheetAt t p y) := crossing s η b z - central η z
  let g (j : Incidence p a y) := D (atInc a j)
  have hj (j) : g (incSwap h a y j) = -g j := by
    unfold g D
    linarith only [hh j hb]
  have hg := Equiv.sum_comp (incSwap h a y) g
  simp only [hj,Finset.sum_neg_distrib] at hg
  have hz : ∑ j, g j = 0 := by linarith
  have he' : ∑ z, D z = ∑ j, g j := by
    let r : Incidence p a y → SheetAt t p y := atInc a
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image r)) (f := D),
      Finset.sum_image (atInc_inj a hy).injOn]
    intro z _ hne
    refine sub_eq_zero.mpr (hc z ?_)
    intro hz
    obtain ⟨j,rfl⟩ := atInc_onto a z hz
    exact hne (Finset.mem_image_of_mem r (Finset.mem_univ _))
  rw [he]
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  exact he'.trans hz

end CFMPA.Sharp
