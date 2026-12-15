import Lean_Code.Proofs.Cover.SlitLift

/-! A section on an actual punctured interior chart near a member of
a finite exceptional set. Only the complement is required to carry
a covering map. No local topological assumption on the source. -/
noncomputable section
namespace CFMPA.Cover
open CFMPA.Sharp Set Metric Topology
open scoped Classical

theorem punctured_section {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {B bd : Set X} {x : X} {f : Y → X}
    (hf : Function.Surjective f) (cov : IsCoveringMapOn f Bᶜ)
    (hB : B.Finite) (h : x ∈ B) (chart : LocalHalfSpace bd x) (interior : x ∉ bd) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U \ {x} ⊆ Bᶜ ∧
      ∃ s : X → Y, ContinuousOn s (U \ {x}) ∧ ∀ z ∈ U \ {x}, f (s z) = z := by
  obtain ⟨U,r,ho,hx,_,e,e0,_⟩ := chart
  let V := region (x ∈ bd) r
  have hv : IsOpen V := by
    have H : V = {v : R3 | (v 0)^2 + (v 1)^2 + (v 2)^2 < r^2} := by
      ext v
      exact ⟨fun h => h.1,fun h => ⟨h,fun h' => (interior h').elim⟩⟩
    rw [H]
    exact isOpen_lt (by fun_prop) continuous_const
  let u : X → R3 := fun z => if hz : z ∈ U then (e ⟨z,hz⟩).val else 0
  let v : R3 → X := fun w => if hw : w ∈ V then (e.symm ⟨w,hw⟩).val else x
  have hu (z) (hz : z ∈ U) : u z = (e ⟨z,hz⟩).val := dif_pos hz
  have hw (w) (hm : w ∈ V) : v w = (e.symm ⟨w,hm⟩).val := dif_pos hm
  have cu : ContinuousOn u U := by
    rw [continuousOn_iff_continuous_restrict,show U.restrict u = Subtype.val ∘ e from
      funext (fun z => hu _ z.property)]
    exact continuous_subtype_val.comp e.continuous
  have cv : ContinuousOn v V := by
    rw [continuousOn_iff_continuous_restrict,show V.restrict v = Subtype.val ∘ e.symm from
      funext (fun z => hw _ z.property)]
    exact continuous_subtype_val.comp e.symm.continuous
  have left (z) (hz : z ∈ U) : v (u z) = z := by
    rw [hu z hz,hw _ (e ⟨z,hz⟩).property]
    exact congrArg Subtype.val (e.symm_apply_apply _)
  have right (w) (hm : w ∈ V) : u (v w) = w := by
    rw [hw w hm,hu _ (e.symm ⟨w,hm⟩).property]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have ux : u x = 0 := (hu x hx).trans e0
  have vx : v 0 = x := ux ▸ left x hx
  have h0 : (0 : R3) ∈ V := e0 ▸ (e ⟨x,hx⟩).property
  have hO : IsOpen (V ∩ v ⁻¹' (B \ {x})ᶜ) :=
    cv.isOpen_inter_preimage hv (hB.diff.isClosed.isOpen_compl)
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp hO 0 ⟨h0,by
    simp [vx,h]⟩
  have outside : MapsTo v (ball 0 δ \ {0}) Bᶜ := by
    rintro w ⟨hb,hn⟩ hmem
    exact (sub hb).2 ⟨hmem,fun he => hn ((right w (sub hb).1).symm.trans
      ((congrArg u (show v w = x from he)).trans ux))⟩
  obtain ⟨s,hs,hh⟩ := Slits.punctured_lift hf cov hδ
    (cv.mono (fun _ hw' => (sub hw'.1).1)) outside
  let W := U ∩ u ⁻¹' ball 0 δ
  have H : MapsTo u (W \ {x}) (ball 0 δ \ {0}) := by
    rintro z ⟨⟨hz,hb⟩,hne⟩
    exact ⟨hb,fun he => hne ((left z hz).symm.trans ((congrArg v
      (show u z = 0 from he)).trans vx))⟩
  refine ⟨W,cu.isOpen_inter_preimage ho isOpen_ball,⟨hx,by
    change u x ∈ ball 0 δ
    rw [ux]
    exact mem_ball_self hδ⟩,?_,s ∘ u,hs.comp (cu.mono (fun _ h => h.1.1)) H,?_⟩
  · intro z hz
    exact left z hz.1.1 ▸ outside (H hz)
  exact fun z hz => (hh _ (H hz)).trans (left z hz.1.1)

end CFMPA.Cover
