import Lean_Code.Interfaces.Expected
import Lean_Code.Foundations.Geometry.Normals
import Lean_Code.Foundations.Geometry.SlotWidth
import Lean_Code.Foundations.Geometry.Seam

/-! Independent semantic checks for R2 lines 64–66, 214, 1820–1839.
The body is exactly the intersection of eight specified half-spaces with
the future hyperboloid. The truncating normals are independent spacelike
unit vectors. The lateral normals compute the actual dihedral angle, and
the side maps are isometries of the metric bodies. -/
noncomputable section
namespace CFMPA.Review.Hyperboloid
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Hyperbolic

variable {A : Realization.Gram}

theorem change_form (A : Realization.Gram) (τ : Equiv.Perm Idx) (x y : Vec) :
    form A (move τ x) (move τ y) = form (Frame.reorder A τ) x y := by
  have E (z : Vec) : move τ z ∘ τ = z := by funext i; simp
  rw [← Frame.reorder_form A τ, E, E]

theorem change_outward {τ : Equiv.Perm Idx} {n : Vec} {i : Idx}
    (hn : Outward (Frame.reorder A τ) i n) : Outward A (τ i) (move τ n) := by
  obtain ⟨pos,c,hc,h⟩ := hn
  refine ⟨by rw [change_form]; exact pos, c,hc,fun x => ?_⟩
  have E : move τ n ∘ τ = n := by funext j; simp
  rw [← Frame.reorder_form A τ,E,h]
  rfl

theorem outward_exists (h : Ordinary A) (i : Idx) : ∃ n, Outward A i n := by
  let τ : Equiv.Perm Idx := Equiv.swap 2 i
  obtain ⟨n,_,hn,_⟩ := normal_angle (Frame.reordered h τ)
  have E : τ 2 = i := Equiv.swap_apply_left _ _
  exact ⟨move τ n, E ▸ change_outward hn⟩

theorem width_outward (h : Ordinary A) (τ : Equiv.Perm Idx) :
    ∃ n p, Outward A (τ 2) n ∧ Outward A (τ 3) p ∧
      interiorAngle A n p = Frame.Edge.width A τ := by
  obtain ⟨n,p,hn,hp,ha⟩ := normal_angle (Frame.reordered h τ)
  refine ⟨move τ n,move τ p,change_outward hn,change_outward hp,?_⟩
  rw [interiorAngle,change_form,change_form,change_form]
  exact ha

def coords (A : Realization.Gram) : Vec →ₗ[ℝ] V4 := Frame.linear (Frame.slots A)
def poles (A : Realization.Gram) := Frame.columns (Frame.slots A)

theorem isometry (h : Ordinary A) (x y : Vec) :
    lorentz (coords A x) (coords A y) = form A x y :=
  Frame.coords_form h x y

theorem coordinates_onto (h : Ordinary A) : Function.Surjective (coords A) :=
  LinearMap.injective_iff_surjective.mp (Frame.coords_injective (Frame.slots_pos A) h)

theorem polar (h : Ordinary A) :
    LinearIndependent ℝ (poles A) ∧ (∀ i, lorentz (poles A i) (poles A i) = 1) ∧
    ∀ i j, i ≠ j → lorentz (poles A i) (poles A j) < -1 :=
  ⟨Frame.columns_independent (Frame.slots_pos A) h,
    fun i => (Frame.columns_gram h i i).trans (A.diag i),
    fun i j ne => (Frame.columns_gram h i j).trans_lt (A.off i j ne)⟩

theorem column (h : Ordinary A) (i : Idx) (x : Vec) :
    lorentz (poles A i) (coords A x) = row A x i := by
  change lorentz (coords A (Pi.single i 1)) (coords A x) = _
  rw [isometry h]
  simp [form, Pi.single_apply,ite_mul]

theorem right_angles (h : Ordinary A) {i j : Idx} {n : Vec} (hn : Outward A i n)
    (ne : j ≠ i) : lorentz (poles A j) (coords A n) = 0 :=
  (column h j n).trans (polar_orthogonal hn ne)

theorem lateral (h : Ordinary A) {i : Idx} {n : Vec} (hn : Outward A i n) (x : Vec) :
    lorentz (coords A x) (coords A n) ≤ 0 ↔ 0 ≤ x i := by
  obtain ⟨_,c,hc,eq⟩ := hn
  rw [isometry h,eq,neg_mul,neg_nonpos,mul_nonneg_iff_of_pos_left hc]

def solid (A : Realization.Gram) (N : Idx → Vec) : Set V4 :=
  {z | lorentz z z = -1 ∧ 0 < z 0 ∧
    ∀ i, lorentz (poles A i) z ≤ 0 ∧ lorentz z (coords A (N i)) ≤ 0}

theorem range_eq_solid (h : Ordinary A) (N : Idx → Vec) (hn : ∀ i, Outward A i (N i)) :
    Set.range (Frame.embed A) = solid A N := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(Frame.hyperboloid h x).1,(Frame.hyperboloid h x).2,fun i => ?_⟩
    refine ⟨?_,(lateral h (hn i) (Realization.normalize A x.val)).mpr ?_⟩
    · rw [show poles A i = Frame.columns (Frame.slots A) i from rfl,Frame.cut_eq h]
      exact mul_nonpos_of_nonneg_of_nonpos (Frame.scale_pos x.property).le (x.property.cut i)
    · exact mul_nonneg (Frame.scale_pos x.property).le (x.property.nonneg i)
  · obtain ⟨x,rfl⟩ := coordinates_onto h z
    rintro ⟨hu,_,hx⟩
    rw [isometry h] at hu
    obtain ⟨y,hy⟩ := Frame.unproject x hu (fun i => (lateral h (hn i) x).mp (hx i).2)
      (fun i => (column h i x).symm.trans_le (hx i).1)
    exact ⟨y,congrArg (coords A) hy⟩

theorem compact_solid (h : Ordinary A) :
    ∃ N : Idx → Vec, (∀ i, Outward A i (N i)) ∧
      (∀ i, 0 < lorentz (coords A (N i)) (coords A (N i))) ∧
      (∀ i j, j ≠ i → lorentz (poles A j) (coords A (N i)) = 0) ∧
      Set.range (Frame.embed A) = solid A N ∧ IsCompact (solid A N) ∧
      Function.Injective (Frame.embed A) := by
  choose N hn using outward_exists h
  have he := range_eq_solid h N hn
  refine ⟨N,hn,fun i => (isometry h _ _).symm ▸ (hn i).1,
    fun i _ ne => right_angles h (hn i) ne,he,?_,Frame.embedded_injective h⟩
  rw [← he]
  exact isCompact_range ((coords A).continuous_of_finiteDimensional.comp (continuous_normalize A))

variable {T : Type} [Fintype T] {P : Pairing T} {L : Spec.Edge P → ℝ}

theorem metric_checks (m : Measured P L) :
    ∃ h : Closed P (Real.cosh ∘ L),
      let G := gramOf (edgeMap P) (Real.cosh ∘ L) h.pos
      (∀ t (i j : Idx) (ne : i ≠ j),
        dist (vertexPoint (G t) (h.ordinary t) ne) (vertexPoint (G t) (h.ordinary t) ne.symm) =
          L (read P (t,Glue.index i j))) ∧
      (∀ t i, ∃ f : IsometryEquiv (Side (G t) (h.ordinary t) i)
          (Side (G (P.mate t i)) (h.ordinary (P.mate t i)) (P.label t i i)),
          ∀ x, (f x).val.pt.val = move (P.label t i) x.val.pt.val) ∧
      (∀ t (τ : Equiv.Perm Idx), ∃ n p, Outward (G t) (τ 2) n ∧ Outward (G t) (τ 3) p ∧
        let F := coords (G t)
        Real.arccos (-lorentz (F n) (F p) /
          Real.sqrt (lorentz (F n) (F n) * lorentz (F p) (F p))) =
        dihedral P (Real.cosh ∘ L) (t,Glue.index (τ 0) (τ 1))) := by
  obtain ⟨hl,h,_⟩ := (measured_iff P L).mp m
  refine ⟨h, fun t _ _ ne =>
    common_distance (edgeMap P) _ h.pos h.ordinary L (fun i => (hl i).le) (fun _ => rfl) t ne,
    fun t i => ⟨paired_isometry (edgeMap P) _ h.pos h.ordinary t i,fun _ => rfl⟩, ?_⟩
  intro t τ
  obtain ⟨n,p,hn,hp,ha⟩ := width_outward (h.ordinary t) τ
  refine ⟨n,p,hn,hp,?_⟩
  dsimp only
  rw [isometry (h.ordinary t),isometry (h.ordinary t),isometry (h.ordinary t)]
  exact ha.trans (Frame.Orbit.width_dihedral h.pos t τ)

end CFMPA.Review.Hyperboloid

#print axioms CFMPA.Review.Hyperboloid.polar
#print axioms CFMPA.Review.Hyperboloid.compact_solid
#print axioms CFMPA.Review.Hyperboloid.metric_checks
