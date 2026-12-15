import Lean_Code.Interfaces.Seams

/-! R2, §§9–10. On any compact subset of a block, including one meeting
identified faces, quotient volume agrees with the integral of the metric
Jacobian. The coordinate map is the same one as in the marked local
distance formula. -/
noncomputable section
namespace CFMPA.Review.Volume
open CFMPA.Density CFMP7 CFMP7.Realization Set MeasureTheory Topology
open scoped Classical ENNReal
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

theorem point_inj : Function.Injective Density.point := by
  intro p q eq
  funext i
  fin_cases i
  · exact congrFun eq 1
  · exact congrFun eq 2
  · exact congrFun eq 3

theorem away_ae (A : Realization.Gram) :
    ∀ᵐ p ∂measure A, p ∈ region A ∧ representative A p ∉ wall A := by
  have h : ∀ᵐ p ∂measure A, p ∈ region A :=
    (ae_restrict_mem (region_compact A).measurableSet).filter_mono (measure_ac A).ae_le
  refine h.and ?_
  rw [ae_iff]
  simpa only [not_not] using wall_null A

variable (c : Compatible P G)

theorem project_unique {t u : T} {p q : Param} (hp : p ∈ region (G t))
    (hoff : representative (G t) p ∉ wall (G t)) (hq : q ∈ region (G u))
    (he : project c t p = project c u q) : t = u ∧ p = q := by
  have hr : regular (G := G) ⟨t,representative (G t) p⟩ :=
    fun i _ hi _ => (hoff ⟨i,.inl hi⟩).elim
  rcases (regular_fiber c hr).mp he with eq|step
  · refine ⟨congrArg Sigma.fst eq,point_inj ?_⟩
    exact (representative_val _ hp).symm.trans
      ((congrArg (fun r : Pieces G => r.2.val) eq).trans (representative_val _ hq))
  · exact (hoff ((mem_skeleton c t _).mp (seams_subset c step))).elim

variable [Fintype T]

theorem image_mass (t : T) {U : Set Param} (hu : IsCompact U) (sub : U ⊆ region (G t)) :
    markedMeasure c (project c t '' U) = measure (G t) U := by
  letI : T2Space (Glued c) := glued_t2 _
  letI : MeasurableSpace (Glued c) := borel (Glued c)
  letI : BorelSpace (Glued c) := ⟨rfl⟩
  have hm := (hu.image_of_continuousOn ((project_cont c t).mono sub)).measurableSet
  change gluedMeasure c (project c t '' U) = _
  rw [glued_apply c hm,Finset.sum_eq_single t]
  · apply measure_congr
    filter_upwards [away_ae (G t)] with p hp
    apply propext
    constructor
    · rintro ⟨q,hq,e⟩
      exact (project_unique c hp.1 hp.2 (sub hq) e.symm).2.symm ▸ hq
    · exact fun h => ⟨p,h,rfl⟩
  · intro u _ ne
    rw [← measure_empty (μ := measure (G u))]
    apply measure_congr
    filter_upwards [away_ae (G u)] with p hp
    apply propext
    constructor
    · rintro ⟨q,hq,e⟩
      exact (ne (project_unique c hp.1 hp.2 (sub hq) e.symm).1).elim
    · exact fun h => h.elim
  exact fun h => (h (Finset.mem_univ _)).elim

theorem image_metric (t : T) {U : Set Param} (hu : IsCompact U) (sub : U ⊆ region (G t)) :
    markedMeasure c (project c t '' U) =
      ∫⁻ p in U, ENNReal.ofReal (Real.sqrt (metric (G t) p).det) := by
  rw [image_mass c t hu sub,measure_metric _ _ hu.measurableSet,inter_eq_self_of_subset_left sub]

omit [Fintype T] in
theorem local_distance {m : MetricSpace (Glued c)} (h : Spec.LocalPieces c m)
    (t : T) (p : Param) (hp : p ∈ region (G t)) :
    ∃ U ∈ 𝓝[region (G t)] p, U ⊆ region (G t) ∧
      ∀ a ∈ U, ∀ b ∈ U,
        Real.cosh (@dist _ m.toDist (project c t a) (project c t b)) =
          distCosh (G t) (point a) (point b) := by
  obtain ⟨V,op,mem,he⟩ := h t (representative (G t) p)
  have hV := representative_cont (G t) p hp
  refine ⟨(representative (G t) ⁻¹' V) ∩ region (G t),
    Filter.inter_mem (hV.preimage_mem_nhdsWithin (op.mem_nhds mem)) self_mem_nhdsWithin,
    inter_subset_right,fun a ha b hb => ?_⟩
  exact (he _ ha.1 _ hb.1).trans (by rw [representative_val _ ha.2,representative_val _ hb.2])

end CFMPA.Review.Volume
#print axioms CFMPA.Review.Volume.image_metric
#print axioms CFMPA.Review.Volume.local_distance
