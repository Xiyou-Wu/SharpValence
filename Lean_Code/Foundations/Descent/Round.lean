import Lean_Code.Foundations.Descent.RoundDef
import Lean_Code.Foundations.Descent.Overlap

noncomputable section
namespace CFMP7.Descent
open Set Filter Spec Realization Real Rigidity Metric
open scoped Topology
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

section
variable {X : Type} [TopologicalSpace X] {f : X → Model} {U : Set X} {r : ℝ} {x : X}

private theorem back (hc : ContinuousOn f U) (hi : InjOn f U)
    (hx : x ∈ U) (ht : ∀ z ∈ U, dist (f z) (f x) < r)
    (hk : ∀ s : ℝ, 0 < s → s < r → ∃ K : Set X,
      IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, dist (f z) (f x) ≤ s → z ∈ K)
    (y) (hy : y ∈ U) (S : Set X) (hS : S ∈ 𝓝 y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ U, dist (f y) (f z) < ε → z ∈ S := by
  obtain ⟨s,hs,hsr⟩ := exists_between (ht y hy)
  obtain ⟨K,hK,hu,hk'⟩ := hk s (dist_nonneg.trans_lt hs) hsr
  have hsub : K ∩ (interior S)ᶜ ⊆ U := inter_subset_left.trans hu
  have H := ((hK.inter_right isOpen_interior.isClosed_compl).image_of_continuousOn
    (hc.mono hsub)).isClosed
  have hn : f y ∈ (f '' (K ∩ (interior S)ᶜ))ᶜ := by
    rintro ⟨z,⟨hz,hz'⟩,he⟩
    exact hz' ((hi (hu hz) hy he).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  obtain ⟨a,ha,ho⟩ := Metric.mem_nhds_iff.mp (H.isOpen_compl.mem_nhds hn)
  refine ⟨min a (s - dist (f y) (f x)),lt_min ha (sub_pos.mpr hs),?_⟩
  intro z hz h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  rw [dist_comm] at h1 h2
  have hz' := hk' z hz (by linarith [dist_triangle (f z) (f y) (f x)])
  by_contra he
  exact ho (mem_ball.mpr h1) ⟨z,⟨hz',fun h' => he (interior_subset h')⟩,rfl⟩
end

theorem Round.patch [Finite T] {c : Compatible P G} {x : Glued c}
    (o : ∀ t, Ordinary (G t)) (h : Round c x) :
    ∃ p : Patch (Glued c), p.center = x ∧ p.Models (boundary c) ∧ Patch.OnPieces c p := by
  classical
  letI := glued_t2 c
  obtain ⟨r,U,φ,hr,ho,hx,h0,hb,hd,hi,hk⟩ := h
  let m (y) (hy : y ∈ U) : Model := ⟨φ y,(hb.1 hy).1,(hb.1 hy).2.1⟩
  let f (y) := if hy : y ∈ U then m y hy else m x hx
  have E (y) (hy : y ∈ U) : (f y).pt.val = φ y := by simp [f,hy,m]
  have inj : InjOn f U := by
    intro a ha b hb' he
    exact hb.2.1 ha hb' (by rw [← E a ha,← E b hb',he])
  have law (a) (ha : a ∈ U) (b) (hb' : b ∈ U) :
      cosh (dist (f a) (f b)) = -lorentz (φ a) (φ b) := by
    rw [← E a ha,← E b hb']
    exact (hyp_distance _ _).2
  have radius (z) (hz : z ∈ U) : cosh (dist (f z) (f x)) = φ z 0 := by
    rw [law _ hz _ hx,h0]
    simp [lorentz]
  have pieces (t) (y : Piece (G t)) (hy : point c t y ∈ U) :
      ∃ W : Set (Piece (G t)), IsOpen W ∧ y ∈ W ∧
        ∀ a ∈ W, ∀ b ∈ W, cosh (dist (f (point c t a)) (f (point c t b))) =
          distCosh (G t) a.val b.val := by
    obtain ⟨W,hw,hy',H⟩ := hi t y hy
    have cp : Continuous (point c t) := continuous_quot_mk.comp continuous_sigmaMk
    refine ⟨W ∩ (point c t ⁻¹' U),hw.inter (ho.preimage cp),⟨hy',hy⟩,?_⟩
    intro a ha b hb'
    exact (law _ ha.2 _ hb'.2).trans (H a ha.1 b hb'.1)
  have small (y) (hy : y ∈ U) (ε : ℝ) (he : 0 < ε) :
      {z | z ∈ U ∧ dist (f y) (f z) < ε} ∈ 𝓝 y := by
    refine inter_mem (ho.mem_nhds hy) (Patch.fiber_nhds ?_)
    intro t a e
    subst y
    obtain ⟨W,hw,ha,H⟩ := pieces t a hy
    let j := Hyperbolic.chartHomeomorph (G t) (o t)
    filter_upwards [hw.mem_nhds ha,j.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds (j a) he)]
    intro b hb' hba
    change dist (f (point c t a)) (f (point c t b)) < ε
    apply (cosh_lt dist_nonneg he.le).mp
    rw [H a ha b hb']
    have h' : dist (j b) (j a) < ε := hba
    rw [dist_comm] at h'
    exact (show cosh (dist (j a) (j b)) = _ from Hyperbolic.cosh_dist _ _).symm.trans_lt
      ((cosh_lt dist_nonneg he.le).mpr h')
  have cont : ContinuousOn f U := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [small y hy ε he] with z hz
    rw [dist_comm]
    exact hz.2
  have far (z) (hz : z ∈ U) : dist (f z) (f x) < r :=
    (cosh_lt dist_nonneg hr.le).mp ((radius z hz).trans_lt (hb.1 hz).2.2.1)
  have tight (s) (hs : 0 < s) (hsr : s < r) : ∃ K : Set (Glued c),
      IsCompact K ∧ K ⊆ U ∧ ∀ z ∈ U, dist (f z) (f x) ≤ s → z ∈ K := by
    obtain ⟨K,hK,hsu,hh⟩ := hk s hs hsr
    refine ⟨K,hK,hsu,fun z hz h => hh z hz ?_⟩
    rw [← radius z hz]
    exact le_of_not_gt fun he => h.not_gt ((cosh_lt hs.le dist_nonneg).mp he)
  have shut : IsClosed {z | z ∈ U ∧ dist (f x) (f z) ≤ r/2} := by
    obtain ⟨K,hK,hu,inc⟩ := tight (r/2) (by linarith) (by linarith)
    have eq : {z | z ∈ U ∧ dist (f x) (f z) ≤ r/2} =
        K ∩ {z | dist (f x) (f z) ≤ r/2} := by
      ext z
      exact ⟨fun h => ⟨inc z h.1 (by rw [dist_comm]; exact h.2),h.2⟩,
        fun h => ⟨hu h.1,h.2⟩⟩
    rw [eq]
    have hh : ContinuousOn (fun z => dist (f x) (f z)) K := by
      have H := cont.mono hu
      fun_prop
    exact hK.isClosed.isClosed_le hh continuousOn_const
  let p : Patch (Glued c) :=
    ⟨U,fun a b => dist (f a) (f b),x,r/2,by linarith,hx,
     fun _ _ _ _ => dist_nonneg,fun a ha b hb' =>
       dist_eq_zero.trans ⟨inj ha hb',congrArg f⟩,
     fun _ _ _ _ => dist_comm _ _,fun _ _ _ _ _ _ => dist_triangle _ _ _,small,
     back cont inj hx far tight,shut⟩
  exact ⟨p,rfl,⟨r,φ,hr,h0,hb,hd,law⟩,pieces⟩

theorem atlas_of_round [Fintype T] [Nonempty T] (c : Compatible P G)
    (o : ∀ t, Ordinary (G t)) (h : ∀ x, Round c x) : Atlas c := by
  choose p hp hm hl using fun x => (h x).patch o
  exact Patch.atlas_of_pieces c p (fun x => ⟨x,hp x⟩) hm hl

end CFMP7.Descent
