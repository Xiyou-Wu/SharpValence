import Lean_Code.Proofs.Family.ConeGerm
import Lean_Code.Proofs.Volume.FanRay
import Mathlib.Topology.Covering.Basic

/-! Lift all corners incident to a quotient vertex into the same local
sheet. Compactness removes every other part of every closed face. -/
noncomputable section
namespace CFMPA.Dir.Sector
open CFMPA.HalfPlane Real Set Filter Topology

theorem triangle_germ (t : Triangle) (i : Fin 3) :
    Germ t (t.vertex i) (t.firstRay i) (t.lastRay i) := by
  obtain ⟨j,k,hij,hjk,hki,a,b,ha,hb,hu,hv⟩ := t.rays i
  apply germ (a:=a) (b:=b) t _ (det_pos_of_angle (t.firstRay_ne i) (t.lastRay_ne i)
    (t.interior_angle i) (t.direction i))
  intro q
  rw [t.fan_eq hij hjk hki,mem_setOf_eq,coords _ _ _ _ _ _ _ _ ha hb hu hv]

variable {Γ : Type} [Group Γ] [MulAction Γ H] (act : Action Γ)

include act in
theorem transport (t : Triangle) (i : Fin 3) (z : H) (γ : Γ)
    (he : γ • t.vertex i = z) :
    ∃ u v : XY, u ≠ 0 ∧ v ≠ 0 ∧ (t.angle i : Angle) = direction v - direction u ∧
      (∀ w : H, (γ⁻¹ • w).val ∈ t.points → cone (0 ≤ ·) u v (radial z w)) ∧
      (∀ᶠ w in 𝓝 z, cone (0 < ·) u v (radial z w) → (γ⁻¹ • w).val ∈ interior t.points) := by
  let A := frame γ (t.vertex i)
  have he' : γ⁻¹ • z = t.vertex i := by rw [← he,inv_smul_smul]
  have hv (w : H) : A (radial (t.vertex i) (γ⁻¹ • w)) = radial z w := by
    rw [frame_radial act,smul_inv_smul,he]
  have h := triangle_germ t i
  have hc (w : H) (hw : (γ⁻¹ • w).val ∈ t.points) :
      cone (0 ≤ ·) (A (t.firstRay i)) (A (t.lastRay i)) (radial z w) := by
    rw [← hv]
    exact (h.closed _ hw).map A
  have ho : ∀ᶠ w in 𝓝 z, cone (0 < ·) (A (t.firstRay i)) (A (t.lastRay i)) (radial z w) →
      (γ⁻¹ • w).val ∈ interior t.points := by
    have HE := h.opens
    have hs : Tendsto (fun w : H => γ⁻¹ • w) (𝓝 z) (𝓝 (t.vertex i)) := by
      rw [← he']
      exact (action_cont act _).continuousAt
    filter_upwards [hs.eventually HE] with w hw
    rw [← hv]
    exact fun h => hw (h.unmap (frame_inj act _ _))
  obtain ⟨hu,hv,hd⟩ := angle_linear (t.firstRay_ne i) (t.lastRay_ne i) A
    (show (0:ℝ) < 1 from zero_lt_one) (fun x => by
      simpa [dot,sq] using frame_dot act γ (t.vertex i) x x)
  rcases hd with hd|hd
  · exact ⟨_,_,hu,hv,(t.direction i).trans hd.symm,hc,ho⟩
  refine ⟨_,_,hv,hu,(t.direction i).trans hd.symm,fun w hw => (hc w hw).symm,?_⟩
  filter_upwards [ho] with w hw
  exact fun h => hw h.symm

variable {Y F : Type} [TopologicalSpace Y] [T2Space Y] [Fintype F]
    (p : XY → Y) (t : F → Triangle) (y : Y)

abbrev Tip := {j : F × Fin 3 // p ((t j.1).vertex j.2).val = y}
def base (j : Tip p t y) := (t j.val.1).vertex j.val.2

theorem compact_lift (t : Triangle) : IsCompact {w : H | w.val ∈ t.points} := by
  rw [IsInducing.subtypeVal.isCompact_iff]
  change IsCompact (Subtype.val '' ((Subtype.val : H → XY) ⁻¹' t.points))
  rw [image_preimage_eq_of_subset]
  · exact t.compact
  intro w hw
  exact ⟨⟨w,t.positive hw⟩,rfl⟩

include act in
theorem lift_cover (hp : IsCoveringMap (fun x : H => p x.val))
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)
    (cov : ∀ y, ∃ g, ∃ w ∈ (t g).points, p w = y)
    (vertex : ∀ g, ∀ w ∈ (t g).points, p w = y → ∃ i, ((t g).vertex i).val = w)
    (z : H) (hz : p z.val = y) (γ : Tip p t y → Γ) (he : ∀ j, γ j • base p t y j = z) :
    ∀ᶠ w in 𝓝 z, ∃ j, ((γ j)⁻¹ • w).val ∈ (t j.val.1).points := by
  obtain ⟨e,he0,ep⟩ := hp.isLocalHomeomorph z
  let U (g : F) := {w : H | ∃ j : Tip p t y, j.val.1 = g ∧ γ j • w ∈ e.source}
  have ho (g : F) : IsOpen (U g) := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨j,eq,hj⟩
    filter_upwards [(action_cont act (γ j)).continuousAt (e.open_source.mem_nhds hj)] with u hu
    exact ⟨j,eq,hu⟩
  let bad (g : F) := (fun w : H => p w.val) '' ({w : H | w.val ∈ (t g).points} \ U g)
  have h (g : F) : ∀ᶠ w in 𝓝 z, p w.val ∉ bad g := by
    have hs : IsClosed (bad g) := (((compact_lift _).diff (ho g)).image hp.continuous).isClosed
    have hn : p z.val ∉ bad g := by
      rintro ⟨w,⟨hw,hu⟩,eq⟩
      obtain ⟨i,hi⟩ := vertex g _ hw (eq.trans hz)
      let j : Tip p t y := ⟨(g,i),(congrArg p hi).trans (eq.trans hz)⟩
      have hv : base p t y j = w := Subtype.ext hi
      exact hu ⟨j,rfl,by rw [← hv,he]; exact he0⟩
    exact hp.continuous.continuousAt (hs.isOpen_compl.mem_nhds hn)
  filter_upwards [e.open_source.mem_nhds he0, eventually_all.mpr h] with w hw hb
  obtain ⟨g,u,hu,eq⟩ := cov (p w.val)
  let v : H := ⟨u,(t g).positive hu⟩
  have hv : v ∈ U g := by
    by_contra hn
    exact hb g ⟨v,⟨hu,hn⟩,eq⟩
  obtain ⟨j,rfl,hj⟩ := hv
  have hw' : γ j • v = w := e.injOn hj hw (by
    rw [← ep]
    exact ((group v (γ j • v)).mpr ⟨_,rfl⟩).symm.trans eq)
  exact ⟨j,by rw [← hw',inv_smul_smul]; exact hu⟩

include act in
omit [TopologicalSpace Y] [T2Space Y] [Fintype F] in
theorem lift_unique
    (group : ∀ z w : H, p z.val = p w.val ↔ ∃ γ : Γ, γ • z = w)
    (sep : ∀ g h z w, z ∈ interior (t g).points → w ∈ interior (t h).points →
      p z = p w → g = h ∧ z = w)
    (z : H) (γ : Tip p t y → Γ) (he : ∀ j, γ j • base p t y j = z)
    (w : H) (i j : Tip p t y)
    (hi : ((γ i)⁻¹ • w).val ∈ interior (t i.val.1).points)
    (hj : ((γ j)⁻¹ • w).val ∈ interior (t j.val.1).points) : i = j := by
  have hv (k : Tip p t y) := (group w ((γ k)⁻¹ • w)).mpr ⟨_,rfl⟩
  obtain ⟨h,E⟩ := sep _ _ _ _ hi hj ((hv i).symm.trans (hv j))
  have ee : γ i = γ j := by
    apply mul_inv_eq_one.mp
    apply act.free _ w
    rw [mul_smul,← (Subtype.ext E : (γ i)⁻¹ • w = (γ j)⁻¹ • w),smul_inv_smul]
  have e : base p t y i = base p t y j := by
    have H := (he i).trans (he j).symm
    rw [ee] at H
    exact MulAction.injective _ H
  refine Subtype.ext (Prod.ext h ((vertex_inj (t j.val.1)) ?_))
  unfold base at e
  rwa [h] at e

end CFMPA.Dir.Sector
