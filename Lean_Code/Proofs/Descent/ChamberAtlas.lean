import Lean_Code.Proofs.Descent.ChamberLength

/-! R2 §3, §7. The assumed lifted metric on the target gives precisely
the full and half-ball charts downstairs, on the stated topological rim.
The descended isometry respects that rim in both directions. -/
noncomputable section
namespace CFMPA.Descent.Marking
open CFMP7 CFMP7.Kernel CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima

private theorem carry_chart {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ Y) (hd : ∀ x y, dist (e x) (e y) = dist x y)
    (B : Set X) (C : Set Y) (hb : ∀ x, e x ∈ C ↔ x ∈ B) (h : ∀ x, LocalChart B x) :
    ∀ y, LocalChart C y := by
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  obtain ⟨r,φ,hr,h0,hφ,hB,hD⟩ := h x
  have he (z) : e.symm z ∈ Metric.ball x r ↔ z ∈ Metric.ball (e x) r := by
    rw [Metric.mem_ball,Metric.mem_ball,← hd (e.symm z) x,e.apply_symm_apply]
  refine ⟨r,φ ∘ e.symm,hr,by simpa using h0,?_,?_,?_⟩
  · rw [hb]
    apply hφ.comp
    refine ⟨fun z hz => (he z).mpr hz,e.symm.injective.injOn,?_⟩
    exact fun z hz => ⟨e z,(he (e z)).mp (by rwa [e.symm_apply_apply]),e.symm_apply_apply z⟩
  · intro z hz
    rw [hb,Function.comp_apply,← hB _ ((he z).mpr hz),← hb,e.apply_symm_apply]
  · intro u hu v hv
    have H := hD _ ((he u).mpr hu) _ ((he v).mpr hv)
    rw [← hd,e.apply_symm_apply,e.apply_symm_apply] at H
    exact H

variable {V : Type} {P : Pairing V} {A : V → Realization.Gram}

namespace MetricTarget
variable (M : MetricTarget P) [Fintype V] [Nonempty V]
    (conn : Volume.FaceConnected P) (o : Review.NoReturn P) (sev : Seven P)

include conn o sev in
theorem exact_rim {c : Compatible P A} (F : Glued c → M.Y) (f : Glued c → M.Y)
    (images : ∀ t, StraightImages M.hn M.π (A t) (f ∘ point c t) (F ∘ point c t)) :
    ∀ x, F x ∈ M.rim ↔ x ∈ boundary c := by
  intro x
  obtain ⟨⟨t,z⟩,rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨k,ck,hk⟩,hs⟩ := images t
  obtain ⟨b,hb,_,hF⟩ := hs k ck hk
  let y : Piece b.A := ⟨z.val,by rw [hb]; exact z.property⟩
  change (F ∘ point c t) z ∈ M.rim ↔ point c t z ∈ _
  rw [hF z y rfl,M.boundary_iff conn o sev,point_boundary]
  have eq (i) : row b.A y.val i = row (A t) z.val i := by
    exact congrArg (fun G => row G z.val i) hb
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨j,_,hj⟩ := (b.mem_plane M.hn y i).mp hi
    exact ⟨j,(eq j).symm.trans hj⟩
  · rintro ⟨i,hi⟩
    exact ⟨_,(b.mem_plane M.hn y (b.label i)).mpr ⟨i,rfl,(eq i).trans hi⟩⟩

include conn o sev in
theorem geometry :
    letI := M.metric
    CompactSpace M.Y ∧ CompleteSpace M.Y ∧ FiniteVolume M.Y ∧ ∀ x, LocalChart M.rim x := by
  letI := M.metric
  letI := glued_compact (standard_compatible P)
  letI := M.homeo.compactSpace
  obtain ⟨L,geo,hL,s,d,ht,lp,⟨_,_,ch,_⟩,_,targets⟩ := turn_marking P conn o sev
  obtain ⟨F,hF,_,images⟩ := targets M
  have hb := M.exact_rim conn o sev F _ images
  have hc := @carry_chart _ _ d M.metric F.toEquiv hF _ M.rim hb ch
  exact ⟨inferInstance,inferInstance,CFMP7.Descent.finite_volume hc,hc⟩

end MetricTarget
end CFMPA.Descent.Marking
