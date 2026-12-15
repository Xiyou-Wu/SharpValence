import Lean_Code.Foundations.Geometry.DevelopLayout
import Lean_Code.Foundations.Assembly.Exhaust
import Lean_Code.Foundations.Winding.ConeDisjoint

noncomputable section
namespace CFMP7.Frame.Develop
open Realization Spec Real Filter Assembly Winding
open scoped Topology

variable {I J : Type} {a : J → Idx → I} {A : J → Realization.Gram}

structure Stages (a : J → Idx → I) (A : J → Realization.Gram) where
  l : ℕ → Level
  p : ∀ n, (l n).Rep
  positive : ∀ n t, t ∈ (l n).ball.blocks → 0 < Ball.A (p n).val t
  v : ∀ n, I → (l n).V
  onto : ∀ i, ∃ j k, a j k = i
  connected : ∀ root : J, ∀ P : J → Prop, P root →
    (∀ j k, P j → Adjacent a j k → P k) → ∀ j, P j
  distinct : ∀ i k, i ≠ k → ∀ᶠ n in atTop, v n i ≠ v n k
  block : ∀ n, J → Ball.Tet (l n).V
  proper : ∀ j, ∀ᶠ n in atTop, block n j ∈ (l n).ball.blocks ∧
    ∃ σ : Equiv.Perm Idx, v n ∘ a j = block n j ∘ σ
  unique : ∀ j k, j ≠ k → ∀ᶠ n in atTop, block n j ≠ block n k
  lengths : ∀ j i k, i ≠ k → Tendsto
    (fun n => Ball.X (p n).val (v n (a j i)) (v n (a j k))) atTop (𝓝 (edge (A j) i k))

namespace Stages
variable (d : Stages a A)

def raw (n : ℕ) (i : I) := Ball.normal ((d.p n).val (d.v n i))

def rebased (j : J) (n : ℕ) (i : I) :=
  shift (d.raw n (a j 0)) (d.raw n (a j 1)) (d.raw n i)

theorem inside {n : ℕ} {j : J} {σ : Equiv.Perm Idx}
    (h : d.v n ∘ a j = d.block n j ∘ σ)
    (x : Vec) (hx : ∀ i, 0 < x i) :
    PositiveSum (d.raw n ∘ a j) x ∈ OpenCone (d.p n).val (d.block n j) := by
  let y := x ∘ σ.symm
  let q := fun i => Ball.normal ((d.p n).val (d.block n j i))
  have he : d.raw n ∘ a j = q ∘ σ := by
    funext i
    exact congrArg (fun w => Ball.normal ((d.p n).val w)) (congrFun h i)
  have he' : PositiveSum (d.raw n ∘ a j) x = PositiveSum q y := by
    rw [he,PositiveSum,PositiveSum]
    conv_rhs => rw [← Equiv.sum_comp σ]
    simp [y]
  rw [he']
  refine ⟨_,_,_,_,hx (σ.symm 0),hx (σ.symm 1),hx (σ.symm 2),hx (σ.symm 3),?_⟩
  simp [PositiveSum,Idx,Fin.sum_univ_succ,y,q,add_assoc]

theorem separated (root j k : J) (ne : j ≠ k) :
    ∀ᶠ n in atTop, Separated a (d.rebased root n) j k := by
  filter_upwards [d.proper j,d.proper k,d.unique j k ne] with n hj hk hne
  obtain ⟨hj,σ,he⟩ := hj
  obtain ⟨hk,ρ,hf⟩ := hk
  letI := (d.l n).finite
  have H := cones_disjoint _ _ (d.l n).ok _ (d.p n).property (d.positive n) _ hj _ hk hne
  let F := shift (d.raw n (a root 0)) (d.raw n (a root 1))
  have hF (i : J) (x : Vec) : PositiveSum (d.rebased root n ∘ a i) x =
      F (PositiveSum (d.raw n ∘ a i) x) := by
    rw [PositiveSum,PositiveSum,map_sum]
    simp only [map_smul]
    rfl
  intro x y hx hy e
  rw [hF,hF] at e
  have eq := shift_inj _ _ e
  exact Set.disjoint_left.mp H (d.inside he x hx) (eq.symm ▸ d.inside hf y hy)

theorem boost_bounds (root : J) :
    (∀ i, ∀ᶠ n in atTop, 0 ≤ d.rebased root n i 0) ∧
    Layout.Small (d.rebased root) (a root 0) ∧ Layout.Small (d.rebased root) (a root 1) := by
  let B := edge (A root) 0 1 + 1
  have ha := edge_gt_one (A root) (by decide : (0:Idx) ≠ 1)
  have hB : 0 < 2*B := by unfold B; linarith
  have ht := d.lengths root 0 1 (by decide)
  have E : ∀ᶠ n in atTop, (∀ i, 0 ≤ d.rebased root n i 0) ∧
      d.rebased root n (a root 0) 0 ≤ 2*B ∧ d.rebased root n (a root 1) 0 ≤ 2*B := by
    filter_upwards [ht.eventually (eventually_gt_nhds ha),
      ht.eventually (eventually_lt_nhds (show edge (A root) 0 1 < B from
        lt_add_of_pos_right _ one_pos))] with n hl hu
    obtain ⟨H,h0,h1⟩ := shift_bounds (d.p n).property hl hu.le
    exact ⟨fun i => H (d.v n i),h0,h1⟩
  exact ⟨fun i => E.mono fun _ h => h.1 i,⟨_,hB,E.mono fun _ h => h.2.1⟩,
    ⟨_,hB,E.mono fun _ h => h.2.2⟩⟩

theorem unit (root : J) (n : ℕ) (i : I) : lorentz (d.rebased root n i) (d.rebased root n i) = 1 :=
  (shift_iso _ _ _ _).trans (Ball.normal_unit ((d.p n).property.1 _))

theorem layout (root : J) : Layout a A (d.rebased root) := by
  refine ⟨d.onto,d.connected,fun i => Eventually.of_forall fun n => d.unit root n i,
    (d.boost_bounds root).1,?_,?_,d.separated root⟩
  · intro i k ne
    filter_upwards [d.distinct i k ne] with n hn
    unfold rebased
    rw [shift_iso]
    exact (le_neg.mpr (Ball.X_ge (d.p n).property hn))
  · intro j i k
    by_cases ne : i = k
    · subst k
      simp only [d.unit,Realization.Gram.diag]
      exact tendsto_const_nhds
    have H := (d.lengths j i k ne).neg
    simp only [edge,neg_neg,Ball.X] at H
    simpa only [rebased,shift_iso,raw] using H

end Stages
end CFMP7.Frame.Develop
