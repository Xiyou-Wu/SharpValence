import Lean_Code.Proofs.Family.ConeCoords

/-! The cone of an actual closed triangle, including an interior implication
valid in a whole neighbourhood of its vertex. -/
noncomputable section
namespace CFMPA.Dir.Sector
open CFMPA.HalfPlane Real Set Filter Topology

def cone (r : ℝ → Prop) (u v x : XY) :=
  ∃ s t : ℝ, r s ∧ r t ∧ x = s • u + t • v

variable {u v x : XY} {r : ℝ → Prop}
theorem cone.symm (h : cone r u v x) : cone r v u x := by
  obtain ⟨s,t,hs,ht,eq⟩ := h
  exact ⟨t,s,ht,hs,eq.trans (add_comm _ _)⟩

theorem cone.map (h : cone r u v x) (A : XY →ₗ[ℝ] XY) : cone r (A u) (A v) (A x) := by
  obtain ⟨s,t,hs,ht,eq⟩ := h
  exact ⟨s,t,hs,ht,by rw [eq,map_add,map_smul,map_smul]⟩

theorem cone.unmap {A : XY →ₗ[ℝ] XY} (h : cone r (A u) (A v) (A x)) (hA : Function.Injective A) :
    cone r u v x := by
  obtain ⟨s,t,hs,ht,eq⟩ := h
  exact ⟨s,t,hs,ht,hA (by rw [map_add,map_smul,map_smul,eq])⟩

theorem cone.scale_zero (h : cone (0 ≤ ·) u v x) {k : ℝ} (hk : 0 < k) :
    cone (0 ≤ ·) u v (k • x) := by
  obtain ⟨s,t,hs,ht,eq⟩ := h
  exact ⟨k*s,k*t,by positivity,by positivity, by rw [eq,smul_add,smul_smul,smul_smul]⟩

theorem cone.scale_pos (h : cone (0 < ·) u v x) {k : ℝ} (hk : 0 < k) :
    cone (0 < ·) u v (k • x) := by
  obtain ⟨s,t,hs,ht,eq⟩ := h
  exact ⟨k*s,k*t,by positivity,by positivity, by rw [eq,smul_add,smul_smul,smul_smul]⟩

structure Germ (t : Triangle) (z : H) (u v : XY) : Prop where
  closed : ∀ w : H, w.val ∈ t.points → cone (0 ≤ ·) u v (radial z w)
  opens : ∀ᶠ w in 𝓝 z, cone (0 < ·) u v (radial z w) → w.val ∈ interior t.points

theorem germ (t : Triangle) (z : H) {a b : ℝ} (hd : 0 < det u v)
    (h : ∀ q : XY, q ∈ t.points ↔ 0 < q.2 ∧
      ∃ s r : ℝ, 0 ≤ s ∧ 0 ≤ r ∧ s*a+r*b ≤ 1 ∧ raw z (K q) = s • u + r • v) :
    Germ t z u v := by
  constructor
  · intro w hw
    obtain ⟨_,s,r,hs,hr,_,he⟩ := (h w.val).mp hw
    have H : cone (0 ≤ ·) u v (raw z (liftK w)) := ⟨s,r,hs,hr,he⟩
    rw [raw_radial] at H
    simpa [inv_smul_smul₀ w.property.ne'] using H.scale_zero (inv_pos.mpr w.property)
  let l := fun q : XY => det (raw z (K q)) v / det u v
  let m := fun q : XY => det u (raw z (K q)) / det u v
  have hc : Continuous (fun q => raw z (K q)) := (raw_cont z).comp K_continuous
  have hl : Continuous l := by unfold l det; fun_prop
  have hm : Continuous m := by unfold m det; fun_prop
  have hc' : Continuous (fun q => l q*a+m q*b) := by fun_prop
  have hh : l z.val*a+m z.val*b < 1 := by
    change (det (raw z (liftK z)) v / _)*a+(det u (raw z (liftK z)) / _)*b < _
    simp [raw_self,det]
  filter_upwards [continuous_subtype_val.continuousAt.eventually (hc'.continuousAt.eventually
    (gt_mem_nhds hh))] with w hw
  change l w.val*a+m w.val*b < 1 at hw
  intro hp
  have H := hp.scale_pos w.property
  rw [← raw_radial] at H
  obtain ⟨s,r,hs,hr,he⟩ := H
  have h1 : 0 < l w.val := by
    change 0 < det (raw z (liftK w)) v / _
    rw [he,show det (s • u + r • v) v = s*det u v by simp [det]; ring]
    exact div_pos (mul_pos hs hd) hd
  have h2 : 0 < m w.val := by
    change 0 < det u (raw z (liftK w)) / _
    rw [he,show det u (s • u + r • v) = r*det u v by simp [det]; ring]
    exact div_pos (mul_pos hr hd) hd
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds w.property),
    hl.continuousAt.eventually (lt_mem_nhds h1), hm.continuousAt.eventually (lt_mem_nhds h2),
    hc'.continuousAt.eventually (gt_mem_nhds hw)] with q hq h1 h2 h3
  exact (h q).mpr ⟨hq,l q,m q,le_of_lt h1,le_of_lt h2,le_of_lt h3,cone_coords hd _⟩

theorem vertex_inj (t : Triangle) : Function.Injective t.vertex := by
  intro i j h
  have h1 := congrArg (fun w : H => w.val.1) h
  have h2 := congrArg (fun w : H => w.val.2) h
  cases t <;> fin_cases i <;> fin_cases j <;> first | rfl |
    (simp [Triangle.vertex,Vertex.toH] at h1 h2; linarith)

end CFMPA.Dir.Sector
