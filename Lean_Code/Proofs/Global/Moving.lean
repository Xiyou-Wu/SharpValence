import Lean_Code.Proofs.Global.Regularized
import Lean_Code.Proofs.Global.Wall
import Lean_Code.Proofs.Descent.Combine
import Lean_Code.Proofs.SchlafliSum
import Lean_Code.Proofs.Cover.Direction

/-! First variation of hyperbolic volume for ordinary truncated blocks.
No differentiability is assumed of the block integral. -/
noncomputable section
namespace CFMPA.Density
open CFMP7 CFMP7.Realization CFMP7.Cell CFMPA.Hessian CFMPA.Global Filter Topology MeasureTheory
open scoped Classical

namespace Flux

theorem moving_variation (x : Six) (hx : x ∈ domain) (v : Six) :
    let A := shape x hx.1
    let D := gramD x v
    HasDerivAt (fun t : ℝ => blockVolume (x + t • v))
      (∑ w : Wall, integral A (normal A w) (pivot w)
        (fun p => density A p * form A (u A D w) (point p))) 0 := by
  let A := shape x hx.1
  obtain ⟨c,hc,hb⟩ := tube_bound x hx.1
  let f (t : ℝ) (p : Param) := clipped c (x + t • v) p
  have hf := (clipped_cont hc).comp (show Continuous (fun z : ℝ × Param => (x + z.1 • v,z.2)) by fun_prop)
  change Continuous (Function.uncurry f) at hf
  have h0 (p : Param) (hp : p ∈ region A) : f 0 p = density A p := by
    rw [show f 0 p = clipped c x p by simp [f],clipped_eq ((mem_of_mem_nhds hb).1 p hp),
      lengthGram_shape x hx.1,raw_eq]
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => shell_deriv x hx v k f hf h0
  have hm := fixed_flux A (ordinary_shape hx) (fun z => lengthGram (x + z • v)) (gramD x v) 0
    (gram_start x v hx.1) (Hessian.gram_deriv x v)
    (fun i j => (gram_smooth x v i j).contDiffAt) pivot (pivot_ok A)
  dsimp only
  rw [← combine_flux x hx v]
  apply (hm.add hs).congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) by fun_prop).tendsto 0
  filter_upwards [ht.eventually hb,ht.eventually (open_domain.eventually_mem hx)] with t h hy
  have hp : ∀ i, 0 < (x + t • v) i := hy.1
  rw [volume_diff hx.1 hp hc h.1 (h.2 hp)]
  simp only [Pi.add_apply, shell,moveH,high,zero_smul,add_zero,lengthGram_shape x hx.1,
    lengthGram_shape (x+t•v) hp]
  rfl

theorem block_directional (x : Six) (hx : x ∈ domain) (v : Six) :
    HasDerivAt (fun t : ℝ => blockVolume (x + t • v)) (schlafli x v) 0 := by
  rw [← variation_eq x hx v]
  exact moving_variation x hx v

end Flux

/-- Schläfli's formula for the integral of the induced Riemannian volume density. -/
theorem blockVolume_deriv (x : Six) (hx : x ∈ domain) :
    HasFDerivAt blockVolume (schlafli x) x :=
  directional_deriv 0 blockVolume Flux.block_directional x hx

end CFMPA.Density
