import Mathlib.Topology.MetricSpace.Gluing
import Lean_Code.Foundations.Shared.Chart

/-! R2 §3. Metric doubling along the boundary, with small balls at
interior points unchanged and the two copies meeting exactly on the rim. -/
noncomputable section
namespace CFMPA.Development.Twins
open Metric CFMP7.Spec Set Filter Topology
variable {Y : Type} [MetricSpace Y] (bd : Set Y) [Nonempty bd]

abbrev Z := GlueSpace (isometry_subtype_coe (s := bd)) (isometry_subtype_coe (s := bd))

def sheet : Bool → Y → Z bd
  | true => toGlueL _ _
  | false => toGlueR _ _

theorem iso (b : Bool) : Isometry (sheet bd b) := by
  cases b
  · exact toGlueR_isometry _ _
  exact toGlueL_isometry _ _

theorem covered (p : Z bd) : ∃ b y, sheet bd b y = p := by
  obtain ⟨x,rfl⟩ := Quotient.exists_rep p
  cases x with
  | inl x => exact ⟨true,x,rfl⟩
  | inr x => exact ⟨false,x,rfl⟩

theorem compact [CompactSpace Y] : CompactSpace (Z bd) := by
  have he : (univ : Set (Z bd)) = ⋃ b, range (sheet bd b) := by
    exact (eq_univ_of_forall (fun p => mem_iUnion.mpr (covered bd p))).symm
  apply isCompact_univ_iff.mp
  rw [he]
  exact isCompact_iUnion fun b => isCompact_range (iso bd b).continuous

theorem together {x : Y} (hx : x ∈ bd) (a b : Bool) : sheet bd a x = sheet bd b x := by
  have h : sheet bd true x = sheet bd false x := congrFun
    (toGlue_commute (isometry_subtype_coe (s:=bd)) (isometry_subtype_coe (s:=bd))) ⟨x,hx⟩
  cases a <;> cases b <;> first | rfl | exact h | exact h.symm

theorem across {a b : Bool} (hne : a ≠ b) (x y : Y) :
    dist (sheet bd a x) (sheet bd b y) = ⨅ p : bd, dist x p.val + dist y p.val := by
  cases a <;> cases b
  · contradiction
  · rw [dist_comm]
    change (⨅ p : bd, dist y p.val + dist x p.val) + 0 = _
    simp only [zero_add,add_comm]
  · change (⨅ p : bd, dist x p.val + dist y p.val) + 0 = _
    exact add_zero _
  contradiction

theorem lower {a b : Bool} (hne : a ≠ b) (x y : Y) {d : ℝ}
    (h : ∀ p ∈ bd, d ≤ dist x p + dist y p) :
    d ≤ dist (sheet bd a x) (sheet bd b y) := by
  rw [across bd hne]
  exact le_ciInf (fun p => h p.val p.property)

theorem inside_ball {x : Y} {r : ℝ} (h : ∀ z ∈ ball x r, z ∉ bd) (a : Bool)
    (p : Z bd) (hp : p ∈ ball (sheet bd a x) r) :
    ∃ z ∈ ball x r, sheet bd a z = p := by
  obtain ⟨b,y,rfl⟩ := covered bd p
  rw [mem_ball] at hp
  by_cases he : b = a
  · subst b; rw [(iso bd a).dist_eq] at hp; exact ⟨y,hp,rfl⟩
  refine (hp.not_ge (lower bd he y x (fun p hp => ?_))).elim
  have H := le_of_not_gt (fun hl => h _ (mem_ball.mpr hl) hp)
  rw [dist_comm p x] at H
  exact H.trans (le_add_of_nonneg_left dist_nonneg)

theorem open_sheet {x : Y} (h : LocalChart bd x) (hx : x ∉ bd) (a : Bool) :
    range (sheet bd a) ∈ 𝓝 (sheet bd a x) := by
  obtain ⟨r,φ,hr,_,_,hp,_⟩ := h
  refine Metric.mem_nhds_iff.mpr ⟨r,hr,fun p h' => ?_⟩
  obtain ⟨z,_,he⟩ := inside_ball bd (r:=r) (x:=x)
    (fun z hz e => hx ((hp z hz).mp e).1) a p h'
  exact ⟨z,he⟩

theorem same {x y : Y} {a b : Bool} (he : sheet bd a x = sheet bd b y) : x = y := by
  by_cases hab : a = b
  · subst b; exact (iso bd a).injective he
  apply dist_le_zero.mp
  exact (lower bd hab x y (fun p _ => dist_triangle_right _ _ _)).trans_eq (dist_eq_zero.mpr he)

theorem distinct (h : ∀ y, LocalChart bd y) {x : Y} (hx : x ∉ bd)
    {a b : Bool} (hne : a ≠ b) : sheet bd a x ≠ sheet bd b x := by
  intro he
  obtain ⟨r,φ,hr,_,_,hp,_⟩ := h x
  have H : r ≤ dist (sheet bd a x) (sheet bd b x) := by
    apply lower bd hne
    intro z hz
    refine le_add_of_le_of_nonneg ?_ dist_nonneg
    rw [dist_comm]
    exact le_of_not_gt fun ht => hx ((hp _ (mem_ball.mpr ht)).mp hz).1
  rw [he,dist_self] at H
  exact hr.not_ge H

end CFMPA.Development.Twins
