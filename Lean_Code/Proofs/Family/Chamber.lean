import Lean_Code.Proofs.Descent.Chamber
import Lean_Code.Interfaces.Frontier

/-! R2 §3, §7. Compact quotients of wall regions have a uniform
collar. In particular no asymptotic pair can occur. -/
noncomputable section
namespace CFMPA.Descent.Marking.Chamber
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima CFMPA.Family.Deck Real
variable {W : Type} {n : W → V4} {X : Type} [TopologicalSpace X]
    {p : wallRegion n → X} {d : X → X → ℝ}

private theorem isolated (hn : WallNormals n) (x : wallRegion n) :
    ∃ r : ℝ, 0 < r ∧ ∀ (u : wallRegion n), dist (loc u) (loc x) < 2*r →
      ∀ i, u.val ∈ plane (n i) → x.val ∈ plane (n i) := by
  let S := ⋃ i : {i // x.val ∉ plane (n i)}, plane (n i.val)
  have hc : IsClosed S :=
    ((Review.Walls.locallyFinite hn).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun _ => Review.Walls.closed _)
  have hx : x.val ∈ Sᶜ := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact i.property hi
  have H := (continuous_subtype_val.tendsto x) (hc.isOpen_compl.mem_nhds hx)
  rw [inducing.nhds_eq_comap x,mem_map,mem_comap] at H
  obtain ⟨U,hu,h⟩ := H
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨r/2,half_pos hr,?_⟩
  intro u hu i hi
  by_contra he
  exact h (show loc u ∈ U from hr' (show dist (loc u) (loc x) < r by linarith))
    (mem_iUnion.mpr ⟨⟨i,he⟩,hi⟩)

theorem collar [CompactSpace X] (hn : WallNormals n)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (radial : ∀ x, ∀ᶠ y in 𝓝 x, cosh (d (p x) (p y)) = -lorentz (vec x) (vec y)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, i ≠ j → ∀ x ∈ plane (n i), ∀ y ∈ plane (n j),
      δ ≤ hypDist x y := by
  choose r hr H using isolated hn
  let B (a : wallRegion n) := (loc (n := n)) ⁻¹' Metric.ball (loc a) (r a)
  let V (a) := p '' B a
  have ho (a) : IsOpen (V a) :=
    cover.isOpenMap _ (Metric.isOpen_ball.preimage inducing.continuous)
  have hc : univ ⊆ ⋃ a, V a := by
    intro z _
    obtain ⟨a,rfl⟩ := onto z
    exact mem_iUnion.mpr ⟨a,a,Metric.mem_ball_self (hr a),rfl⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover V ho hc
  have hd : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ D, δ ≤ r a := by
    rcases D.eq_empty_or_nonempty with h|h
    · exact ⟨1,one_pos,by simp [h]⟩
    obtain ⟨a,_,ha⟩ := D.exists_min_image r h
    exact ⟨r a,hr a,ha⟩
  obtain ⟨δ,hδ,ha⟩ := hd
  refine ⟨δ,hδ,?_⟩
  intro i j hij x hx y hy
  by_contra! h
  let z : wallRegion n := ⟨x,hn.boundary.2 i hx⟩
  let w : wallRegion n := ⟨y,hn.boundary.2 j hy⟩
  obtain ⟨a,ha',u,hu,eu⟩ := mem_iUnion₂.mp (hD (mem_univ (p z)))
  obtain ⟨g,hg,rfl⟩ := transitive cover z u eu.symm
  obtain ⟨σ,hσ⟩ := Review.Walls.permute_all hn hn g
  have he : hypDist (g z).val (g w).val ≤ hypDist x y := by
    refine distance_le g ?_ z w
    intro b
    filter_upwards [radial b,(g.continuous.tendsto b).eventually (radial (g b))] with v hv hg'
    rw [hg,hg] at hg'
    exact congrArg Hyperbolic.invCosh (hg'.symm.trans hv)
  change dist (loc (g z)) (loc a) < r a at hu
  have hv : dist (loc (g w)) (loc a) < 2*r a := by
    have hh : dist (loc (g w)) (loc (g z)) < δ :=
      (dist_comm _ _).trans_lt (he.trans_lt h)
    linarith [dist_triangle (loc (g w)) (loc (g z)) (loc a),ha a ha']
  exact hij (σ.injective (Review.Walls.unique hn
    (H a (g z) (by linarith [hr a]) (σ i) ((hσ i z).mp hx))
    (H a (g w) hv (σ j) ((hσ j w).mp hy))))

private theorem near_wall {b : V4} (hb : lorentz b b = 1) (x : H) :
    ∃ y ∈ plane b, (cosh (hypDist x y))^2 = 1 + lorentz x.val b ^ 2 := by
  let t := lorentz x.val b
  let v := x.val + (-t) • b
  have h₁ : lorentz v b = 0 := by
    unfold v t
    rw [lorentz_add,lorentz_scale,hb]
    ring
  have h₂ : lorentz v x.val = -(1+t^2) := by
    unfold v t
    rw [lorentz_add,lorentz_scale,lorentz_swap b,x.property.1]
    ring
  have h₃ : lorentz v v = -(1+t^2) := by
    conv_lhs => arg 1; unfold v
    rw [lorentz_add,lorentz_scale,lorentz_swap x.val,lorentz_swap b,h₁,h₂]
    ring
  obtain ⟨y,a,_,hy,_⟩ := timelike_lift (show lorentz v v < 0 by rw [h₃]; nlinarith)
  refine ⟨y,?_,?_⟩
  · change lorentz y.val b = 0
    rw [hy,lorentz_scale,h₁,mul_zero]
  · have ea := y.property.1
    rw [hy,lorentz_scale,lorentz_swap v (_ • _),lorentz_scale,h₃] at ea
    rw [(hyp_distance _ _).2,lorentz_swap,hy,lorentz_scale,h₂]
    change _ = 1+t^2
    linear_combination -(1+t^2) * ea

private theorem asymptotic {a b : V4} (ha : lorentz a a = 1) (hb : lorentz b b = 1)
    (hu : 0 < a 0 + b 0) (he : lorentz a b = -1) (C : ℝ) :
    ∃ x : H, x ∈ plane a ∧ -1 < C * lorentz x.val b := by
  let u := a + b
  let v := Frame.pole + a 0 • a
  let t := C^2 * u 0
  let w := v + t • u
  have hp (z : V4) : lorentz Frame.pole z = -z 0 := by simp [lorentz,Frame.pole]
  have hu' : 0 < u 0 := hu
  have hwa : lorentz w a = 0 := by
    unfold w v u
    rw [lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_add,hp,ha,
      lorentz_swap b a,he]
    ring
  have hwb : lorentz w b = -u 0 := by
    unfold w v u
    rw [lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,lorentz_add,hp,hb,he]
    simp only [Pi.add_apply]; ring
  have hw0 : w 0 = 1 + (a 0)^2 + t * u 0 := by rw [sq]; rfl
  have hw : (C * u 0)^2 < -lorentz w w := by
    conv_rhs => enter [1,1]; unfold w v
    rw [lorentz_add,lorentz_add,lorentz_scale,lorentz_scale,hp,
      lorentz_swap a,hwa,lorentz_swap u]
    have hwu : lorentz w u = -u 0 := by
      conv_lhs => rhs; unfold u
      rw [lorentz_swap,lorentz_add,lorentz_swap a,lorentz_swap b,hwa,hwb,zero_add]
    rw [hwu,hw0]
    unfold t
    nlinarith [sq_nonneg (C * u 0),sq_nonneg (a 0)]
  have hw' : 0 < -lorentz w w := lt_of_le_of_lt (sq_nonneg _) hw
  let s := (Real.sqrt (-lorentz w w))⁻¹
  have hs : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hw')
  have ht : 0 ≤ t := mul_nonneg (sq_nonneg _) hu'.le
  have htime : 0 < w 0 := by rw [hw0]; positivity
  have hh : lorentz (s • w) (s • w) = -1 := by
    rw [lorentz_scale,lorentz_swap,lorentz_scale,← mul_assoc,← pow_two]
    unfold s
    rw [inv_pow,Real.sq_sqrt hw'.le]
    field_simp [(neg_pos.mp hw').ne]
  refine ⟨⟨_,hh,mul_pos hs htime⟩,?_,?_⟩
  · change lorentz (s • w) a = 0
    rw [lorentz_scale,hwa,mul_zero]
  · change -1 < C * lorentz (s • w) b
    rw [lorentz_scale,hwb]
    have hl := lt_of_le_of_lt (le_abs_self (C * u 0))
      (show |C * u 0| < Real.sqrt (-lorentz w w) by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hw)
    have hsl := mul_lt_mul_of_pos_left hl hs
    rw [show s * Real.sqrt (-lorentz w w) = 1 from
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hw').ne'] at hsl
    linarith

theorem of_compact [CompactSpace X] (hn : WallNormals n)
    (cover : IsCoveringMap p) (onto : Function.Surjective p)
    (radial : ∀ x, ∀ᶠ y in 𝓝 x, cosh (d (p x) (p y)) = -lorentz (vec x) (vec y)) :
    Chamber n p d := by
  refine ⟨hn,?_,cover,onto,radial⟩
  intro i j hij
  refine ((hn.2 _ _ hij).1).lt_of_ne fun he => ?_
  obtain ⟨δ,hδ,h⟩ := collar hn cover onto radial
  have hc : 0 < cosh δ - 1 := sub_pos.mpr (one_lt_cosh.mpr hδ.ne')
  obtain ⟨x,hx,hb⟩ := asymptotic (hn.1 i) (hn.1 j) (hn.2 _ _ hij).2 he (cosh δ - 1)⁻¹
  obtain ⟨y,hy,hy'⟩ := near_wall (hn.1 j) x
  have hi : -(cosh δ - 1) < lorentz x.val (n j) := by
    rw [← div_eq_inv_mul,lt_div_iff₀ hc] at hb
    simpa using hb
  have hle : cosh δ ≤ cosh (hypDist x y) :=
    cosh_strictMonoOn.monotoneOn hδ.le (hδ.le.trans (h i j hij x hx y hy)) (h i j hij x hx y hy)
  nlinarith [hn.strict hij hx]

end CFMPA.Descent.Marking.Chamber
#print axioms CFMPA.Descent.Marking.Chamber.of_compact
