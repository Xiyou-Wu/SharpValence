import Lean_Code.Foundations.Geometry.DevelopCone
import Lean_Code.Foundations.Descent.Tile

noncomputable section
namespace CFMP7.Frame.Develop
open Realization Spec Real Filter Descent.Rigidity
open scoped Topology

variable {I J : Type} {a : J → Idx → I} {A : J → Realization.Gram} {s : ℕ → I → V4}

theorem walls {n : I → V4} (hu : ∀ i, lorentz (n i) (n i) = 1)
    (hp : ∀ i, 0 ≤ n i 0) (hg : ∀ i l, i ≠ l → lorentz (n i) (n l) ≤ -1)
    (h : ∀ i, ∃ l, lorentz (n i) (n l) < -1) : WallNormals n := by
  refine ⟨hu,fun i j ne => ⟨hg i j ne,?_⟩⟩
  let v := n i + n j
  have H : lorentz v v ≤ 0 := by
    unfold v
    rw [lorentz_add,lorentz_swap _ (_+_),lorentz_add,lorentz_swap (n _) (_+_),
      lorentz_add,hu,hu,lorentz_swap (n j) (n i)]
    linarith [hg i j ne]
  by_contra! hle
  have h0 : v 0 = 0 := le_antisymm hle (add_nonneg (hp i) (hp j))
  have hz : v = 0 := by
    unfold lorentz at H
    rw [h0] at H
    funext l
    fin_cases l <;> norm_num <;>
      nlinarith! only [H,h0,sq_nonneg (v 1),sq_nonneg (v 2),sq_nonneg (v 3)]
  obtain ⟨l,hl⟩ := h i
  have he : lorentz (n i) (n l) + lorentz (n j) (n l) = 0 := by
    rw [← lorentz_add,show n i + n j = 0 from hz]
    simp [lorentz]
  by_cases e : j = l
  · subst l
    linarith [hu j]
  · linarith [hg j l e]

def basisSum (q : Idx → V4) : Vec →ₗ[ℝ] V4 where
  toFun := PositiveSum q
  map_add' x y := by simp [expand,Matrix.add_vecMul]
  map_smul' t x := by simp [expand,Matrix.smul_vecMul]

theorem basisGram (q : Idx → V4) (x y : Vec) :
    lorentz (basisSum q x) (basisSum q y) =
      ∑ i, x i * ∑ j, y j * lorentz (q i) (q j) := by
  let L (w : V4) : V4 →ₗ[ℝ] ℝ := {
    toFun := fun v => lorentz v w
    map_add' := fun _ _ => lorentz_add _ _ _
    map_smul' := fun _ _ => lorentz_scale _ _ _ }
  have H (w : V4) (x : Vec) : lorentz (basisSum q x) w = ∑ i, x i * lorentz (q i) w := by
    change L w (∑ i, x i • q i) = _
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    rfl
  rw [H]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun t => x i * t) ?_
  rw [lorentz_swap,H]
  exact Finset.sum_congr rfl fun j _ => by rw [lorentz_swap]

def tile (a : J → Idx → I) (A : J → Realization.Gram) (n : I → V4)
    (h : ∀ j i l, lorentz (n (a j i)) (n (a j l)) = (A j).g i l)
    (j : J) : Tile n where
  A := A j
  F := basisSum (n ∘ a j)
  label := a j
  col i := by
    change n (a j i) = ∑ k, (Pi.single i (1:ℝ) : Vec) k • n (a j k)
    simp [Pi.single_apply,ite_smul]
  gram x y := by simp only [basisGram,Function.comp_apply,h,form,row]

theorem Layout.develop [Countable I] (h : Layout a A s) (ha : ∀ j, Ordinary (A j))
    (root : J) (h0 : Small s (a root 0)) (h1 : Small s (a root 1)) :
    ∃ (n : I → V4) (t : J → Tile n), WallNormals n ∧
      (∀ j, (t j).A = A j) ∧ (∀ j, (t j).label = a j) ∧
      ∀ j k, j ≠ k → ∀ v w : Vec, (∀ i, 0 < v i) → (∀ i, 0 < w i) →
        (t j).F v ≠ (t k).F w := by
  obtain ⟨n,φ,hφ,hs⟩ := h.subseq root h0 h1
  obtain ⟨hu,hp,hg,H⟩ := h.limits hφ hs
  refine ⟨n,tile a A n H,walls hu hp hg ?_,fun _ => rfl,fun _ => rfl,
    h.sep_limit ha hφ hs⟩
  intro i
  obtain ⟨j,l,rfl⟩ := h.onto i
  have he : ∀ i : Fin 4, ∃ k, i ≠ k := by decide
  obtain ⟨k,ne⟩ := he l
  exact ⟨a j k,(H j l k).trans_lt ((A j).off _ _ ne)⟩

end CFMP7.Frame.Develop
