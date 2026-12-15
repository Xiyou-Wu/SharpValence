import Lean_Code.Proofs.Global.CornerGlue
import Lean_Code.Proofs.Cover.Shell
import Lean_Code.Proofs.Cover.Panels

/-! R2 §3. Every actual finite level Kⱼ is a closed three-ball, and the
union of all truncation triangles at a fixed vertex is a disk. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMPA.Corner CFMPA.Corner.Cone Finset
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {U : Type} [Fintype U] {A : Flags.Pairing U} (src : Stage A)

def readBack (p : ↥(solid src)) (i : src.V) := p.val (src.code i)

theorem read_cont : Continuous (readBack src) := continuous_pi fun i =>
  (continuous_apply (src.code i)).comp continuous_subtype_val

theorem read_inj : Function.Injective (readBack src) := by
  intro p q he
  apply Subtype.ext
  funext n
  by_cases hn : n ∈ Set.range src.code
  · obtain ⟨i,rfl⟩ := hn
    exact congrFun he i
  have off (z : ↥(solid src)) : z.val n = 0 := by
    obtain ⟨s,_,_,hm⟩ := z.property
    by_contra h
    obtain ⟨i,hi⟩ := hm n h
    exact hn ⟨s i,hi⟩
  rw [off,off]

theorem read_mem (p) : readBack src p ∈ trimmed src.ball univ := by
  obtain ⟨s,hs,h,hm⟩ := p.property
  refine ⟨⟨fun i => (h.1 _).1,?_,s,hs,?_⟩,fun i _ => (h.1 _).2⟩
  · change ∑ i, p.val (src.code i) = _
    rw [← sum_image src.code.injective.injOn]
    apply total h
    intro i hi
    obtain ⟨j,hj⟩ := hm i hi
    exact mem_image.mpr ⟨s j,mem_univ _,hj⟩
  · intro i hi
    obtain ⟨j,hj⟩ := hm (src.code i) hi
    exact ⟨j,src.code.injective hj⟩

theorem read_surj (p) (hp : p ∈ trimmed src.ball univ) :
    ∃ z, readBack src z = p := by
  let f (n : ℕ) := ∑ i, if src.code i = n then p i else 0
  have eq (i : src.V) : f (src.code i) = p i := by simp [f,src.code.injective.eq_iff]
  have support' (n) (hn : f n ≠ 0) : ∃ i, src.code i = n := by
    by_contra! h
    exact hn (sum_eq_zero (fun i _ => if_neg (h i)))
  obtain ⟨s,hs,h⟩ := hp.1.2.2
  have hh : f ∈ solid src := by
    refine ⟨s,hs,⟨?_,univ.image src.code,?_,?_⟩,?_⟩
    · intro n
      by_cases hn : f n = 0
      · rw [hn]; norm_num
      obtain ⟨i,rfl⟩ := support' n hn
      rw [eq]
      exact ⟨hp.1.1 _,hp.2 _ (mem_univ _)⟩
    · intro n hn
      obtain ⟨i,rfl⟩ := support' n hn
      exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
    · rw [sum_image src.code.injective.injOn]
      simp only [eq,hp.1.2.1]
    · intro n hn
      obtain ⟨i,rfl⟩ := support' n hn
      rw [eq] at hn
      obtain ⟨j,hj⟩ := h i hn
      exact ⟨j,congrArg src.code hj⟩
  exact ⟨⟨f,hh⟩,funext eq⟩

def trimmedEquiv : ↥(solid src) ≃ₜ ↥(trimmed src.ball univ) where
  toFun p := ⟨readBack src p,read_mem src p⟩
  invFun v := (read_surj src v.val v.property).choose
  left_inv p := read_inj src (read_surj src _ (read_mem src p)).choose_spec
  right_inv v := Subtype.ext (read_surj src _ v.property).choose_spec
  continuous_toFun := (read_cont src).subtype_mk _
  continuous_invFun := by
    let g (v : ↥(trimmed src.ball univ)) := (read_surj src v.val v.property).choose
    change Continuous g
    apply Continuous.subtype_mk
    apply continuous_pi
    intro n
    by_cases hn : n ∈ Set.range src.code
    · obtain ⟨i,rfl⟩ := hn
      have eq : (fun v => (g v).val (src.code i)) =
          (fun v : ↥(trimmed src.ball univ) => v.val i) :=
        funext fun v => congrFun (read_surj src v.val v.property).choose_spec i
      erw [eq]
      exact (continuous_apply i).comp continuous_subtype_val
    · have eq : (fun v => (g v).val n) = fun _ => 0 := by
        funext v
        obtain ⟨s,_,_,hm⟩ := (g v).property
        by_contra h
        obtain ⟨i,hi⟩ := hm n h
        exact hn ⟨s i,hi⟩
      erw [eq]
      exact continuous_const

theorem solid_ball :
    Nonempty (↥(solid src) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) :=
  ⟨(trimmedEquiv src).trans (trim_ball src.long.built.1 src.used univ).some⟩

theorem layer_ball (s : Layers.Series A) (n : ℕ) :
    Nonempty (↥(layer s n) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) :=
  ⟨(layerEquiv s n).trans (solid_ball _).some⟩

theorem front_disk (x : src.V) : Nonempty (CFMPA.Corner.Δ ≃ₜ ↥(front src (src.code x))) := by
  let e := (disk src.long.built.1 (src.used x)).some
  let c : ↥(Set.Icc (0:ℝ) 1) := ⟨1/3,by constructor <;> norm_num⟩
  let f (z : CFMPA.Corner.Δ) := draw e (c,z)
  have hc : Continuous f := (draw_cont e).comp (continuous_const.prodMk continuous_id)
  have hx (z) : f z x = 2/3 := by
    rw [show f z = draw e (c,z) from rfl,draw_x]
    change (1 + 1/3 : ℝ) / 2 = _
    norm_num
  have hm (z) : f z ∈ trimmed src.ball univ := by
    refine ⟨draw_body e (c,z),fun i _ => ?_⟩
    by_cases h : i = x
    · exact h.symm ▸ (hx z).le
    have hu : f z i + f z x ≤ 1 := CFMPA.Corner.pair_le (draw_body e (c,z)) h
    linarith [hx z]
  let g (z) := (trimmedEquiv src).symm ⟨f z,hm z⟩
  have hg (z) : readBack src (g z) = f z :=
    congrArg Subtype.val ((trimmedEquiv src).apply_symm_apply _)
  let m (z) : ↥(front src (src.code x)) :=
    ⟨(g z).val,(g z).property,(congrFun (hg z) x).trans (hx z)⟩
  have hmc : Continuous m :=
    (continuous_subtype_val.comp ((trimmedEquiv src).symm.continuous.comp
      (hc.subtype_mk hm))).subtype_mk _
  have hmb : Function.Bijective m := by
    constructor
    · intro z w he
      have hh : g z = g w := Subtype.ext (by have hh := Subtype.ext_iff.mp he; exact hh)
      have hd := (hg z).symm.trans ((congrArg (readBack src) hh).trans (hg w))
      exact ((draw_ker e (c,z) (c,w)).mp hd).2.resolve_left (by
        change (1/3 : ℝ) ≠ 1
        norm_num)
    · intro p
      let q : ↥(solid src) := ⟨p.val,p.property.1⟩
      have hu : readBack src q x = 2/3 := p.property.2
      obtain ⟨z,hz⟩ := draw_surj e (read_mem src q).1 (by linarith)
      have hh := congrFun hz x
      rw [draw_x,hu] at hh
      have he : c = z.1 := Subtype.ext (show (1/3:ℝ) = t z by linarith)
      have hf : f z.2 = readBack src q := by unfold f; rw [he]; exact hz
      have hq := read_inj src ((hg z.2).trans hf)
      exact ⟨z.2,Subtype.ext (by have hh := Subtype.ext_iff.mp hq; exact hh)⟩
  let b := Equiv.ofBijective m hmb
  have hb : Continuous b := hmc
  exact ⟨hb.homeoOfEquivCompactToT2⟩

end CFMPA.Cover.Truncated
