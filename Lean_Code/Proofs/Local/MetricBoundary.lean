import Lean_Code.Proofs.Local.Opposition

/-! Local isometries of convex chambers recognize the rim, including
in triangulations with small valences. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open Real Metric

variable {X Y : Type} [TopologicalSpace X]

theorem opposes_image [TopologicalSpace Y] {g : X → X → ℝ} {k : Y → Y → ℝ} {x : X}
    (p : X → Y) (hp : ContinuousAt p x)
    (ho : ∀ U ∈ 𝓝 x, p '' U ∈ 𝓝 (p x))
    (hl : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, k (p y) (p z) = g y z) :
    Opposes g x ↔ Opposes k (p x) := by
  obtain ⟨U,hu,h⟩ := hl
  have hx := mem_of_mem_nhds hu
  constructor
  · intro hm V hv
    let W := U ∩ p ⁻¹' V
    have H := hm W (inter_mem hu (hp hv))
    filter_upwards [ho _ (inter_mem hu H)] with y hy
    obtain ⟨v,⟨hv,⟨z,⟨hz,hv'⟩,e₁,e₂⟩⟩,rfl⟩ := hy
    exact ⟨p z,hv',by rw [h _ hz _ hx,h _ hv _ hx,e₁],by rw [h _ hz _ hv,h _ hv _ hx,e₂]⟩
  intro hm V hv
  have H := hm _ (ho _ (inter_mem hu hv))
  filter_upwards [hu,hp.eventually H] with y hy hz
  obtain ⟨_,⟨z,⟨hz,hz'⟩,rfl⟩,e₁,e₂⟩ := hz
  rw [h _ hz _ hx,h _ hy _ hx] at e₁
  rw [h _ hz _ hy,h _ hy _ hx] at e₂
  exact ⟨z,hz',e₁,e₂⟩

variable [MetricSpace Y]

theorem chart_opposes {B : Set Y} {x : Y} (hc : LocalChart B x) :
    Opposes (fun u v : Y => -cosh (dist u v)) x ↔ x ∉ B := by
  obtain ⟨r,φ,hr,h0,hφ,_,hd⟩ := hc
  have hx := mem_ball_self (x := x) hr
  have eq (z) (hz : z ∈ ball x r) : cosh (dist z x) = φ z 0 := by
    rw [hd _ hz _ hx,h0];simp [lorentz]
  constructor
  · intro h hb
    obtain ⟨s,hs,hh⟩ := Metric.mem_nhds_iff.mp (h _ (ball_mem_nhds x hr))
    let t := min s r /2
    have ht : 0 < t := half_pos (lt_min hs hr)
    have hts : t < s := (half_lt_self (lt_min hs hr)).trans_le (min_le_left _ _)
    have htr : t < r := (half_lt_self (lt_min hs hr)).trans_le (min_le_right _ _)
    let v : V4 := ![cosh t,0,0,sinh t]
    have hv : v ∈ modelBall (x ∈ B) r := by
      refine ⟨?_,cosh_pos t,cosh_strictMonoOn ht.le hr.le htr,fun _ => (sinh_pos_iff.mpr ht).le⟩
      simp [v,lorentz]
      nlinarith [cosh_sq t]
    obtain ⟨y,hy,ey⟩ := hφ.surjOn hv
    have hdist : dist y x = t :=
      cosh_strictMonoOn.injOn dist_nonneg ht.le ((eq y hy).trans (congrFun ey 0))
    obtain ⟨z,hz,ez,e⟩ := hh (show y ∈ ball x s from mem_ball.mpr (hdist.trans_lt hts))
    let a : H := ⟨φ x,(hφ.mapsTo hx).1,(hφ.mapsTo hx).2.1⟩
    let b : H := ⟨φ y,(hφ.mapsTo hy).1,(hφ.mapsTo hy).2.1⟩
    let c : H := ⟨φ z,(hφ.mapsTo hz).1,(hφ.mapsTo hz).2.1⟩
    simp only [hd z hz x hx,hd y hy x hx,hd z hz y hy,neg_neg] at ez e
    have he := reflect_unique a b c ez e
    have hp : 0 ≤ φ z 3 := (hφ.mapsTo hz).2.2.2 hb
    change 0 ≤ c.val 3 at hp
    rw [he,reflectAt] at hp
    simp [a,b,h0,ey,v] at hp
    linarith [sinh_pos_iff.mpr ht]
  intro hb U hu
  obtain ⟨s,hs,hsu⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [ball_mem_nhds x hs,ball_mem_nhds x hr] with y hys hy
  let v : V4 := ![φ y 0,-φ y 1,-φ y 2,-φ y 3]
  have hv : v ∈ modelBall (x ∈ B) r := by
    obtain ⟨a,b,c,_⟩ := hφ.mapsTo hy
    exact ⟨by simpa [lorentz,v] using a,b,c,fun h => (hb h).elim⟩
  obtain ⟨z,hz,ez⟩ := hφ.surjOn hv
  have hdist : dist z x = dist y x := cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    ((eq z hz).trans ((congrFun ez 0).trans (eq y hy).symm))
  refine ⟨z,hsu (mem_ball.mpr (hdist.trans_lt (mem_ball.mp hys))),by rw [hdist],?_⟩
  rw [hd z hz y hy,eq y hy,ez]
  have hn := (hφ.mapsTo hy).1
  simp [lorentz,v] at hn ⊢
  nlinarith

theorem projection_boundary {W : Type} {n : W → V4} {p : wallRegion n → Y}
    (hn : WallNormals n) (hp : IsCoveringMap p) (dy : Descent.Marking.Intrinsic Y)
    (h : ∀ a, ∀ᶠ b in 𝓝 a, cosh (dist (p a) (p b)) = -lorentz (vec a) (vec b))
    {B : Set Y} (hb : ∀ y, LocalChart B y) (x : wallRegion n) :
    x.val ∈ frontier (wallRegion n) ↔ p x ∈ B := by
  have E := opposes_image (g := fun a b => lorentz (vec a) (vec b))
    (k := fun u v => -cosh (dist u v)) p (hp.continuous.continuousAt (x := x))
    (fun _ hu => hp.isOpenMap.image_mem_nhds hu)
    (by
      obtain ⟨U,hu,e⟩ := projection_metric hp dy h x
      exact ⟨U,hu,fun a ha b hb => by dsimp; rw [e a ha b hb,neg_neg]⟩)
  rw [wall_opposes hn,chart_opposes (hb _)] at E
  exact ⟨fun h => Classical.byContradiction fun ne => h.2 (E.mpr ne),
    fun h => ⟨subset_closure x.property,fun hi => E.mp hi h⟩⟩

end CFMPA.Kojima
