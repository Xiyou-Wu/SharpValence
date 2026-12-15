import Lean_Code.Proofs.Family.ConeAxis
import Lean_Code.Proofs.Volume.Fan
import Lean_Code.Proofs.Global.ConeAngle

/-! Convex coordinates and the germ of each sector. -/
noncomputable section
namespace CFMPA.Dir.Sector
open CFMPA.HalfPlane Real Set Filter Topology

theorem fan_mem (o x y q : XY) :
    q ∈ fan o x y ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧
      q - o = s • (x-o) + t • (y-o) := by
  constructor
  · let S := {q : XY | ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s+t ≤ 1 ∧
        q - o = s • (x-o) + t • (y-o)}
    have hc : Convex ℝ S := by
      rintro q ⟨s,t,hs,ht,hst,eq⟩ r ⟨u,v,hu,hv,huv,er⟩ a b ha hb he
      refine ⟨a*s+b*u,a*t+b*v,by positivity,by positivity,?_,?_⟩
      · linear_combination a*hst + b*huv + he
      calc
        _ = a • (q-o) + b • (r-o) := by
          rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,he,one_smul]
        _ = _ := by rw [eq,er]; module
    intro hq
    refine convexHull_min (t:=S) ?_ hc hq
    rintro z (rfl|rfl|h)
    · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
    · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
  rintro ⟨s,t,hs,ht,hst,eq⟩
  have ho : o ∈ fan o x y := subset_convexHull _ _ (by simp)
  have hx : x ∈ fan o x y := subset_convexHull _ _ (by simp)
  have hy : y ∈ fan o x y := subset_convexHull _ _ (by simp)
  have hc : Convex ℝ (fan o x y) := convex_convexHull _ _
  rcases (add_nonneg hs ht).eq_or_lt with h|h
  · rw [show s=0 by linarith,show t=0 by linarith,zero_smul,zero_smul,zero_add,sub_eq_zero] at eq
    exact eq.symm ▸ ho
  have hv := hc hx hy (div_nonneg hs h.le) (div_nonneg ht h.le)
    (by rw [← add_div,div_self h.ne'])
  have hw := hc hv ho h.le (sub_nonneg.mpr hst) (by ring)
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ h.ne',mul_div_cancel₀ _ h.ne'] at hw
  have e : q = s • x + t • y + (1 - (s+t)) • o := by
    calc _ = (q-o)+o := by abel
         _ = _ := by rw [eq]; module
  exact e.symm ▸ hw

def raw (z : H) (q : XY) : XY :=
  (q.1-z.val.1,(q.2-z.val.1^2-z.val.2^2-2*z.val.1*(q.1-z.val.1))/(2*z.val.2))

theorem raw_cont (z : H) : Continuous (raw z) := by unfold raw; fun_prop

theorem raw_radial (z w : H) : raw z (liftK w) = w.val.2 • radial z w := by
  have h := z.property
  have k := w.property
  ext <;> simp [raw,liftK,K,radial] <;> field_simp <;> ring

theorem raw_self (z : H) : raw z (liftK z) = 0 := by
  rw [raw_radial,radial_self,smul_zero]

theorem raw_translate (z : H) (u : XY) : raw z (liftK z + dK z u) = u := by
  have h := z.property
  ext <;> simp [raw,liftK,K,dK] <;> field_simp <;> ring

theorem raw_delta (z : H) (q : XY) : dK z (raw z q) = q - liftK z := by
  have h := z.property
  ext <;> simp [raw,liftK,K,dK] <;> field_simp <;> ring

theorem delta_inj (z : H) : Function.Injective (dK z) :=
  Function.LeftInverse.injective (g := fun w => raw z (liftK z + w)) (raw_translate z)

theorem coords (z : H) (u v x y q : XY) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hu : dK z u = a • (x-liftK z)) (hv : dK z v = b • (y-liftK z)) :
    q ∈ fan (liftK z) x y ↔ ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s*a+t*b ≤ 1 ∧
      raw z q = s • u + t • v := by
  have aux (s t : ℝ) : raw z q = s • u + t • v ↔
      q-liftK z = (s*a) • (x-liftK z) + (t*b) • (y-liftK z) := by
    rw [← (delta_inj z).eq_iff,raw_delta,
      show dK z (s • u + t • v) = s • dK z u + t • dK z v by ext <;> simp [dK] <;> ring,
      hu,hv,smul_smul,smul_smul]
  rw [fan_mem]
  constructor
  · rintro ⟨s,t,hs,ht,hl,he⟩
    refine ⟨s/a,t/b,by positivity,by positivity,?_,(aux _ _).mpr ?_⟩ <;>
      rw [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hb.ne'] <;> assumption
  rintro ⟨s,t,hs,ht,hl,he⟩
  exact ⟨s*a,t*b,by positivity,by positivity,hl,(aux _ _).mp he⟩

theorem small_ray (z : H) (x : XY) {R : H → Prop} (h : ∀ᶠ w in 𝓝 z, R w) :
    ∃ (w : H) (k : ℝ), R w ∧ 0 < k ∧ radial z w = k • x := by
  let j : XY → XY := fun q => (q.1,√(q.2-q.1^2))
  have hj : Continuous j := by unfold j; fun_prop
  have ej : j (liftK z) = z.val := by simp [j,liftK,K,sqrt_sq z.property.le]
  have e : ∀ᶠ q in 𝓝 (liftK z), ∃ w : H, R w ∧ liftK w = q := by
    change {w | R w} ∈ 𝓝 z at h
    rw [nhds_subtype] at h
    obtain ⟨U,hU,hu⟩ := h
    have H : ∀ᶠ q in 𝓝 (liftK z), j q ∈ U := hj.continuousAt (ej.symm ▸ hU)
    filter_upwards [H, parabolic_open.mem_nhds (liftK_mem z)] with q hq hq'
    obtain ⟨w,rfl⟩ := liftK_surj hq'
    refine ⟨w,hu ?_,rfl⟩
    simpa [j,liftK,K,sqrt_sq w.property.le] using hq
  have he : Tendsto (fun r : ℝ => liftK z + dK z (r • x)) (𝓝[>] 0) (𝓝 (liftK z)) := by
    have hc : Continuous (fun r : ℝ => liftK z + dK z (r • x)) := by unfold dK; fun_prop
    simpa [dK,show liftK z + (0,0) = liftK z from add_zero _] using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨r,⟨w,hw,eq⟩,hr⟩ := ((he.eventually e).and self_mem_nhdsWithin).exists
  refine ⟨w,r/w.val.2,hw,div_pos hr w.property,?_⟩
  have hh := raw_radial z w
  rw [eq,raw_translate] at hh
  rw [div_eq_inv_mul, mul_smul,hh,inv_smul_smul₀ w.property.ne']

end CFMPA.Dir.Sector
