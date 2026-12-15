import Lean_Code.Proofs.Descent.Marking
import Lean_Code.Foundations.Descent.WallGeodesic
import Lean_Code.Foundations.Descent.Volume

/-! Intrinsic metric associated to a connected space with a CFMP7 local
atlas. The input distance need only agree with the hyperbolic model on
small balls. The output distance is an infimum of travel times at unit
speed. -/
noncomputable section
namespace CFMPA.Descent.PathMetric
open CFMP7 CFMP7.Spec CFMP7.Descent.Rigidity Metric
open scoped unitInterval
variable {X : Type} [MetricSpace X] {x y z : X} {a b : ℝ}

def travel (x y : X) : Set ℝ :=
  {L | 0 ≤ L ∧ ∃ γ : ℝ → X, γ 0 = x ∧ γ L = y ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → dist (γ s) (γ t) ≤ t - s}

theorem lower (h : a ∈ travel x y) : dist x y ≤ a := by
  obtain ⟨ha,γ,hx,hy,h⟩ := h
  simpa only [hx,hy,sub_zero] using h 0 a le_rfl ha le_rfl

theorem bounded (x y : X) : BddBelow (travel x y) := ⟨dist x y,fun _ h => lower h⟩

theorem stay (x : X) : 0 ∈ travel x x :=
  ⟨le_rfl,fun _ => x,rfl,rfl,fun s t _ h _ => by rw [dist_self];exact sub_nonneg.mpr h⟩

theorem reverse (h : a ∈ travel x y) : a ∈ travel y x := by
  obtain ⟨ha,γ,hx,hy,h⟩ := h
  refine ⟨ha,fun t => γ (a-t),by simpa using hy,by simpa using hx,?_⟩
  intro s t hs hst ht
  rw [dist_comm]
  exact (h (a-t) (a-s) (by linarith) (by linarith) (by linarith)).trans_eq (by ring)

theorem join (h : a ∈ travel x y) (k : b ∈ travel y z) : a + b ∈ travel x z := by
  obtain ⟨ha,γ,hx,hy,h⟩ := h
  obtain ⟨hb,δ,ky,kz,k⟩ := k
  let f (t : ℝ) := if t ≤ a then γ t else δ (t-a)
  have left (t : ℝ) (ht : t ≤ a) : f t = γ t := if_pos ht
  have right (t : ℝ) (ht : a ≤ t) : f t = δ (t-a) := by
    rcases ht.eq_or_lt with rfl|lt
    · rw [left _ le_rfl,sub_self,hy,ky]
    · exact if_neg lt.not_ge
  refine ⟨add_nonneg ha hb,f,(left _ ha).trans hx,?_,?_⟩
  · rw [right _ (by linarith),add_sub_cancel_left,kz]
  intro s t hs hst ht
  rcases le_total t a with te|te
  · rw [left _ (hst.trans te),left _ te]
    exact h _ _ hs hst te
  rcases le_total a s with se|se
  · rw [right _ se,right _ te]
    exact (k _ _ (by linarith) (by linarith) (by linarith)).trans_eq (by ring)
  rw [left _ se,right _ te]
  apply (dist_triangle _ y _).trans
  have H := h s a hs se le_rfl
  have K := k 0 (t-a) le_rfl (by linarith) (by linarith)
  rw [hy] at H
  rw [ky] at K
  linarith

theorem subpath {L : ℝ} {γ : ℝ → X}
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L → dist (γ s) (γ t) ≤ t - s)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    b - a ∈ travel (γ a) (γ b) := by
  refine ⟨sub_nonneg.mpr hab,fun s => γ (s+a),by simp,by simp,?_⟩
  intro s t hs hst ht
  exact (h _ _ (by linarith) (by linarith) (by linarith)).trans_eq (by ring)

/-- The hyperbolic balls and half-balls in the original local charts
are geodesically convex. -/
theorem chart {D : Set X} (c : LocalChart D x) :
    ∃ r : ℝ, 0 < r ∧ ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist u v ∈ travel u v := by
  obtain ⟨r,φ,hr,_,bij,_,eq⟩ := c
  refine ⟨r,hr,?_⟩
  intro u hu v hv
  have pu := bij.mapsTo hu
  have pv := bij.mapsTo hv
  let U : Model := ⟨⟨φ u,pu.1,pu.2.1⟩⟩
  let V : Model := ⟨⟨φ v,pv.1,pv.2.1⟩⟩
  have huv : dist U V = dist u v := by
    change Hyperbolic.invCosh (-lorentz (φ u) (φ v)) = _
    rw [← eq u hu v hv, Hyperbolic.invCosh_cosh dist_nonneg]
  obtain ⟨γ,h0,h1,lin,hyp⟩ := model_geodesic U V
  have hit (s : ℝ) (hs : s ∈ Set.Icc 0 (dist U V)) :
      (γ s).pt.val ∈ modelBall (x ∈ D) r := by
    obtain ⟨a,b,ha,hb,hab,e⟩ := lin s hs
    refine ⟨(γ s).pt.property.1,(γ s).pt.property.2,?_,?_⟩
    · rw [e,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      have hU : U.pt.val 0 < Real.cosh r := pu.2.2.1
      have hV : V.pt.val 0 < Real.cosh r := pv.2.2.1
      let m := max (U.pt.val 0) (V.pt.val 0)
      have hm : 0 < m := U.pt.property.2.trans_le (le_max_left _ _)
      calc
        _ ≤ a * m + b * m := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
        _ ≤ m := by rw [← add_mul]; exact mul_le_of_le_one_left hm.le hab
        _ < _ := max_lt hU hV
    · intro hd
      rw [e,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (pu.2.2.2 hd)) (mul_nonneg hb (pv.2.2.2 hd))
  have lift (s : ℝ) : ∃ w ∈ ball x r, s ∈ Set.Icc 0 (dist U V) → φ w = (γ s).pt.val := by
    by_cases h : s ∈ Set.Icc 0 (dist U V)
    · obtain ⟨w,hw,he⟩ := bij.surjOn (hit s h)
      exact ⟨w,hw,fun _ => he⟩
    · exact ⟨u,hu,fun e => (h e).elim⟩
  choose f hf he using lift
  rw [← huv]
  refine ⟨dist_nonneg,f,bij.injOn (hf _) hu ?_,bij.injOn (hf _) hv ?_,?_⟩
  · rw [he _ (Set.left_mem_Icc.mpr dist_nonneg),h0]
  · rw [he _ (Set.right_mem_Icc.mpr dist_nonneg),h1]
  intro s t hs hst ht
  have hS : s ∈ Set.Icc 0 (dist U V) := ⟨hs,hst.trans ht⟩
  have hT : t ∈ Set.Icc 0 (dist U V) := ⟨hs.trans hst,ht⟩
  have e : dist (γ s) (γ t) = dist (f s) (f t) := by
    change Hyperbolic.invCosh (-lorentz (γ s).pt.val (γ t).pt.val) = _
    rw [← he s hS,← he t hT,← eq _ (hf _) _ (hf _),Hyperbolic.invCosh_cosh dist_nonneg]
  rw [← e,hyp s hS t hT,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]

def LocallyGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x : X, ∃ r : ℝ, 0 < r ∧ ∀ u ∈ ball x r, ∀ v ∈ ball x r, dist u v ∈ travel u v

variable [PreconnectedSpace X] (g : LocallyGeodesic X)

include g in
theorem reach (x y : X) : (travel x y).Nonempty := by
  let S := {z | (travel x z).Nonempty}
  have cl : IsClopen S := by
    constructor
    swap
    · apply Metric.isOpen_iff.mpr
      rintro u ⟨a,ha⟩
      obtain ⟨r,hr,h⟩ := g u
      exact ⟨r,hr,fun v hv => ⟨_,join ha (h u (mem_ball_self hr) v hv)⟩⟩
    · apply isOpen_compl_iff.mp
      apply Metric.isOpen_iff.mpr
      intro u hu
      obtain ⟨r,hr,h⟩ := g u
      refine ⟨r,hr,?_⟩
      rintro v hv ⟨a,ha⟩
      exact hu ⟨_,join ha (h v hv u (mem_ball_self hr))⟩
  have e : S = Set.univ := cl.eq_univ ⟨x,0,stay x⟩
  exact show y ∈ S from e.symm ▸ Set.mem_univ _

def d (x y : X) := sInf (travel x y)

include g in
theorem le_d (x y : X) : dist x y ≤ d x y := le_csInf (reach g x y) fun _ h => lower h

omit [PreconnectedSpace X] in
theorem d_le (h : a ∈ travel x y) : d x y ≤ a := csInf_le (bounded x y) h

include g in
theorem near (x : X) : ∃ r : ℝ, 0 < r ∧
    ∀ u ∈ ball x r, ∀ v ∈ ball x r, d u v = dist u v := by
  obtain ⟨r,hr,h⟩ := g x
  exact ⟨r,hr,fun u hu v hv => le_antisymm (d_le (h u hu v hv)) (le_d g u v)⟩

include g in
theorem tri (x y z : X) : d x z ≤ d x y + d y z := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (reach g x y)
  intro a ha
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  apply le_csInf (reach g y z)
  intro b hb
  exact sub_le_iff_le_add.mpr ((d_le (join ha hb)).trans_eq (add_comm a b))

include g in
theorem topology (U : Set X) :
    IsOpen U ↔ ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ y, d x y < r → y ∈ U := by
  constructor
  · intro hu x hx
    obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp hu x hx
    exact ⟨r,hr,fun y hy => h (mem_ball.mpr (by rw [dist_comm]; exact (le_d g x y).trans_lt hy))⟩
  · intro hu
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨r,hr,h⟩ := hu x hx
    obtain ⟨s,hs,k⟩ := near g x
    refine ⟨min r s,lt_min hr hs,fun y hy => h y ?_⟩
    obtain ⟨h1,h2⟩ := lt_min_iff.mp (mem_ball.mp hy)
    rw [k _ (mem_ball_self hs) _ (mem_ball.mpr h2),dist_comm]
    exact h1

def metric : MetricSpace X :=
  MetricSpace.ofDistTopology d
    (fun x => le_antisymm (d_le (stay x)) (dist_self x ▸ le_d g x x))
    (fun _ _ => congrArg sInf (Set.ext fun _ => ⟨reverse,reverse⟩))
    (tri g) (topology g)
    (fun x y h => dist_eq_zero.mp (le_antisymm ((le_d g x y).trans_eq h) dist_nonneg))

end CFMPA.Descent.PathMetric
