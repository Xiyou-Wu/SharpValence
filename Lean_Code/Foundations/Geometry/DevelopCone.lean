import Lean_Code.Foundations.Geometry.DevelopLayout
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace CFMP7.Frame.Develop
open Realization Spec Real Filter Matrix
open scoped Topology

theorem nonsingular {A : Realization.Gram} {q : Idx → V4} (ha : Ordinary A)
    (h : ∀ i j, lorentz (q i) (q j) = A.g i j) : IsUnit (Matrix.of q).det := by
  have he : Matrix.of q = Matrix.of ![q 0,q 1,q 2,q 3] := by
    ext i j
    fin_cases i <;> rfl
  have hu (i : Idx) : lorentz (q i) (q i) = 1 := (h i i).trans (A.diag i)
  have hh := Ball.det_pair _ _ _ _ (hu 0) (hu 1) (hu 2) (hu 3)
  simp only [h] at hh
  have hp : 0 < (Matrix.of q).det ^ 2 := by
    rw [he]
    change 0 < Ball.det4 (q 0) (q 1) (q 2) (q 3) ^ 2
    rw [← hh]
    exact ha
  exact isUnit_iff_ne_zero.mpr (fun e => by rw [e] at hp; norm_num at hp)

theorem expand (q : Idx → V4) (x : Vec) : PositiveSum q x = x ᵥ* Matrix.of q :=
  (vecMul_eq_sum _ _).symm

theorem reaches {q : Idx → V4} {f : ℕ → Idx → V4}
    (hu : IsUnit (Matrix.of q).det) (h : Tendsto f atTop (𝓝 q)) {x : Vec}
    (hx : ∀ i, 0 < x i) :
    ∀ᶠ n in atTop, ∃ y : Vec, (∀ i, 0 < y i) ∧ PositiveSum (f n) y = PositiveSum q x := by
  let M := Matrix.of q
  let m n := Matrix.of (f n)
  let v := PositiveSum q x
  have ht : Tendsto m atTop (𝓝 M) := h
  have hc : Continuous (fun p : Matrix Idx Idx ℝ => v ᵥ* p) := by fun_prop
  have hi : ContinuousAt Ring.inverse M.det := by
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hu.ne_zero
  have hlim : Tendsto (fun n => v ᵥ* (m n)⁻¹) atTop (𝓝 (v ᵥ* M⁻¹)) :=
    (hc.tendsto _).comp ((continuousAt_matrix_inv M hi).tendsto.comp ht)
  have he : v ᵥ* M⁻¹ = x := by
    unfold v
    rw [expand,vecMul_vecMul,mul_nonsing_inv _ hu,vecMul_one]
  rw [he] at hlim
  have hp := eventually_all.mpr fun i => (tendsto_pi_nhds.mp hlim i).eventually
    (eventually_gt_nhds (hx i))
  have hd : Tendsto (fun n => (m n).det) atTop (𝓝 M.det) :=
    (continuous_id.matrix_det.tendsto _).comp ht
  filter_upwards [hp,hd.eventually (isOpen_compl_singleton.mem_nhds hu.ne_zero)] with n hn hu'
  refine ⟨_,hn,?_⟩
  rw [expand,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu'),vecMul_one]

variable {I J : Type} {a : J → Idx → I} {A : J → Realization.Gram} {s : ℕ → I → V4}

theorem Layout.sep_limit (h : Layout a A s) (ha : ∀ j, Ordinary (A j))
    {n : I → V4} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hs : ∀ i, Tendsto (fun k => s (φ k) i) atTop (𝓝 (n i)))
    (j k : J) (ne : j ≠ k) : Separated a n j k := by
  have H := (h.limits hφ hs).2.2.2
  have ht (j : J) : Tendsto (fun m => s (φ m) ∘ a j) atTop (𝓝 (n ∘ a j)) :=
    tendsto_pi_nhds.mpr fun i => hs _
  have hu (j : J) : IsUnit (Matrix.of (n ∘ a j)).det := nonsingular (ha _) (H _)
  intro x y hx hy he
  obtain ⟨m,hm,⟨u,hup,hue⟩,v,hvp,hve⟩ :=
    ((hφ.tendsto_atTop.eventually (h.separated j k ne)).and
      ((reaches (hu j) (ht j) hx).and (reaches (hu k) (ht k) hy))).exists
  exact hm u v hup hvp (hue.trans (he.trans hve.symm))

end CFMP7.Frame.Develop
