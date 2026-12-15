import Lean_Code.Proofs.Global.GoodChart

/-! R2 §3. Transfer the defining half-space of an actual boundary chart
to the developed hyperboloid by its unique ambient transition. -/
noncomputable section
namespace CFMPA.Development
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

variable {Z : Type} [MetricSpace Z]

theorem local_transition {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {p f : Model → Z}
    (z : H) (x : Model) (hp : Good r (identifyH z) p) (hf : Good s x f)
    (he : f x = p (identifyH z)) :
    ∃ G : V4 ≃ₗ[ℝ] V4, (∀ a b, lorentz (G a) (G b) = lorentz a b) ∧
      ∀ᶠ u in 𝓝 z, ∃ v ∈ ball x s, G u.val = v.pt.val ∧ p (identifyH u) = f v := by
  let S := identifyH ⁻¹' ball (identifyH z) (min r s)
  have hz : S ∈ 𝓝 z := identifyH_continuous.continuousAt
    (ball_mem_nhds _ (lt_min hr hs))
  have hr' (w : H) (hw : w ∈ S) : identifyH w ∈ ball (identifyH z) r :=
    (lt_min_iff.mp (mem_ball.mp hw)).1
  have hm (w : H) (hw : w ∈ S) : p (identifyH w) ∈ ball (f x) s := by
    rw [mem_ball,he,hp.2 _ (hr' w hw) _ (mem_ball_self hr)]
    exact (lt_min_iff.mp (mem_ball.mp hw)).2
  letI : Nonempty Model := ⟨x⟩
  let ψ := Function.invFunOn f (ball x s) ∘ p ∘ identifyH
  have hv (w : H) (hw : w ∈ S) : ψ w ∈ ball x s :=
    hf.1.surjOn.mapsTo_invFunOn (hm w hw)
  have hψ (w : H) (hw : w ∈ S) : f (ψ w) = p (identifyH w) :=
    hf.1.invOn_invFunOn.2 (hm w hw)
  have hd (w : H) (hw : w ∈ S) (u : H) (hu : u ∈ S) :
      hypDist (ψ w).pt (ψ u).pt = hypDist w u := by
    change dist (ψ w) (ψ u) = dist (identifyH w) (identifyH u)
    rw [← hf.2 _ (hv w hw) _ (hv u hu),hψ _ hw,hψ _ hu,hp.2 _ (hr' w hw) _ (hr' u hu)]
  obtain ⟨G,hG,eG⟩ := extend_subset S ⟨z,mem_interior_iff_mem_nhds.mpr hz⟩
    (fun u => (ψ u).pt) hd
  refine ⟨G,hG,?_⟩
  filter_upwards [hz] with u hu
  exact ⟨_,hv _ hu,eG u hu,(hψ u hu).symm⟩

theorem transport_wall {Y : Type} [MetricSpace Y] {bd : Set Y} {i : Y → Z}
    (hd : Double bd i) {r : ℝ} (hr : 0 < r) (p : Model → Z) (hp : ∀ x, Good r x p)
    (z : H) (hz : p (identifyH z) ∈ i '' bd) :
    ∃ n : V4, lorentz n n = 1 ∧ ∀ᶠ w in 𝓝 z,
      (p (identifyH w) ∈ Set.range i ↔ lorentz w.val n ≤ 0) ∧
      (p (identifyH w) ∈ i '' bd ↔ w ∈ plane n) := by
  obtain ⟨y,hy,ey⟩ := hz
  obtain ⟨s,x,f,hs,hf,ex,wall⟩ := hd.wall y hy
  obtain ⟨G,hG,H⟩ := local_transition hr hs z x (hp _) hf (ex.trans ey)
  let m : V4 := Pi.single 3 (-1)
  have h (u : V4) : lorentz u m = -u 3 := by
    simp [lorentz,m,show (2 : Fin 4) ≠ 3 by decide]
  refine ⟨G.symm m,?_,?_⟩
  · rw [← hG,G.apply_symm_apply,h]
    simp [m]
  filter_upwards [H] with w hw
  obtain ⟨v,hv,ew,ep⟩ := hw
  change (_ ↔ lorentz w.val _ ≤ 0) ∧ (_ ↔ lorentz w.val _ = 0)
  rw [← hG,G.apply_symm_apply,ew,h,ep,(wall v hv).1,(wall v hv).2,neg_nonpos,neg_eq_zero]
  exact ⟨Iff.rfl,Iff.rfl⟩

end CFMPA.Development
