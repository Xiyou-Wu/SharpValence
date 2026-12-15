import Lean_Code.Proofs.Local.Hull

/-! R2 §12. Equality of the visible facets of the closed convex hull
with the developed tetrahedra, in both directions. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Set Filter Topology
variable {I J : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

theorem cell_incidence (a : Tile n) (h : Ordinary a.A) (hn : WallNormals n)
    {x : H} (hx : x ∈ wallRegion n) :
    x.val ∈ cone (cell a) ↔ x ∈ Set.range (a.point hn) := by
  rw [a.mem_range h hn hx]
  constructor
  · rintro ⟨c,hc,v,hv,he⟩ i
    have H := congrArg (a.coord h) he
    change a.coord h (a.basis h v) = _ at H
    rw [Tile.coord,LinearEquiv.symm_apply_apply,map_smul] at H
    have hi := hv.1 i
    rw [H,Pi.smul_apply,smul_eq_mul] at hi
    exact nonneg_of_mul_nonneg_right hi hc
  · exact fun hz => cone_cell hz (fun he => by simpa [he] using x.property.2)

theorem cell_inner (a : Tile n) (h : Ordinary a.A) (hn : WallNormals n) :
    ∃ x ∈ wallRegion n, x.val ∈ interior (cone (cell a)) := by
  let z : Vec := fun _ => 1/4
  have hz : z ∈ stdSimplex ℝ Idx := by constructor <;> norm_num [z, Idx]
  have cut (i) : row a.A z i ≤ 0 := by
    have hp := Tilt.upper_row a.A (u := 1) (fun j k ne => (a.A.off j k ne).le) hz i
    unfold z at hp
    linarith
  let y : Piece a.A := ⟨z,hz.1,hz.2,cut⟩
  let x := a.point hn y
  refine ⟨x,a.mem hn y,mem_interior_iff_mem_nhds.mpr ?_⟩
  have H : ∀ᶠ u in 𝓝 x.val, ∀ i, 0 < a.coord h u i := by
    refine eventually_all.mpr fun i => ?_
    have co : Continuous (fun u => a.coord h u i) :=
      (continuous_apply i).comp (a.coord h).toLinearMap.continuous_of_finiteDimensional
    apply (co.tendsto _).eventually
    apply eventually_gt_nhds
    unfold x
    rw [Tile.coord_point]
    exact mul_pos (Frame.scale_pos y.property) (by norm_num [y,z])
  filter_upwards [H] with u hu
  exact cone_cell (fun i => (hu i).le) (fun he => by simpa [he] using hu 0)

theorem cone_le {f g : V4 →ₗ[ℝ] ℝ} (hg : Lower n g) {x : V4}
    (hx : x ∈ cone (face n f)) : f x ≤ g x := by
  obtain ⟨c,hc,hm,he⟩ := hx
  have hh := he.trans_le (hg _ hm)
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh hc

theorem same_face {f g : V4 →ₗ[ℝ] ℝ} (hf : Lower n f) (hg : Lower n g)
    {x : V4} (hx : x ∈ interior (cone (face n f))) (hy : x ∈ cone (face n g)) : f = g := by
  have eq := le_antisymm (cone_le hg (interior_subset hx)) (cone_le hf hy)
  have dir (v : V4) : f v ≤ g v := by
    have hc : Continuous (fun r : ℝ => x + r • v) := by fun_prop
    have he : ∀ᶠ r in 𝓝 (0:ℝ), x + r • v ∈ cone (face n f) := by
      apply (hc.tendsto 0).eventually
      simpa only [zero_smul,add_zero] using mem_interior_iff_mem_nhds.mp hx
    obtain ⟨r,hr,hr'⟩ := ((he.filter_mono nhdsWithin_le_nhds :
      ∀ᶠ r in 𝓝[>] (0:ℝ), x + r • v ∈ cone (face n f)).and self_mem_nhdsWithin).exists
    have hh := cone_le hg hr
    rw [map_add,map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul,eq,add_le_add_iff_left] at hh
    exact le_of_mul_le_mul_left hh hr'
  exact LinearMap.ext fun v => le_antisymm (dir v) (by simpa using dir (-v))

/-- The first point on the ray through x in the closed convex hull. -/
def First (n : I → V4) (x : H) (z : V4) : Prop :=
  z ∈ hull n ∧ ∃ c : ℝ, 0 < c ∧ z = c • x.val ∧ ∀ d : ℝ,
      0 < d → d • x.val ∈ hull n → c ≤ d

theorem first_iff {f : V4 →ₗ[ℝ] ℝ} (hf : Lower n f) {x : H}
    (hx : x.val ∈ cone (face n f)) :
    ∃! z, First n x z := by
  obtain ⟨c,hc,hm,he⟩ := hx
  have least (d : ℝ) (hd : 0 < d) (hm' : d • x.val ∈ hull n) : c ≤ d := by
    have h := hf _ hm'
    rw [map_smul,smul_eq_mul] at h he
    have pos := pos_of_mul_pos_right (zero_lt_one.trans_le h) hd.le
    exact le_of_mul_le_mul_right (he.trans_le h) pos
  refine ⟨_,⟨hm,c,hc,rfl,least⟩,?_⟩
  rintro _ ⟨hz,d,hd,rfl,hmin⟩
  rw [le_antisymm (hmin _ hc hm) (least _ hd hz)]

structure Decomposes (n : I → V4) (hn : WallNormals n) (t : J → Tile n) : Prop where
  facets : ∀ S, Facet n S ↔ ∃ j, S = cell (t j)
  projections : ∀ j, ∀ x ∈ wallRegion n,
    x.val ∈ cone (cell (t j)) ↔ x ∈ Set.range ((t j).point hn)
  cover : ∀ x ∈ wallRegion n, ∃ j y, (t j).point hn y = x
  finite : LocallyFinite (fun j => Set.range ((t j).point hn))
  first : ∀ x ∈ wallRegion n, ∃! z, First n x z
  exposed : ∀ j, ∃ p, lorentz p p < 0 ∧ Lower n (height p) ∧
    cell (t j) = face n (height p) ∧
    ∀ i, height p (n i) = 1 ↔ i ∈ Set.range (t j).label

theorem decomposition [Nonempty J] (hn : WallNormals n) (ac : Across t ha)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    (pos : ∀ j, Tilt.Positive (t j).A) : Decomposes n hn t := by
  choose p hp using fun j => exists_pole (t := t j) (ha j) (pos j)
  have hs := global_support hn ac lf hp
  have hl (j) : Lower n (height (p j)) := lower_of_support fun i => (hs j i).1
  have he := exposed hn ac hp hl
  have hc := cover_tiles ac hn lf
  have hi (j) := @cell_incidence _ n (t j) (ha j) hn
  have hit (x) (hx : x ∈ wallRegion n) : ∃ j, x.val ∈ cone (face n (height (p j))) := by
    obtain ⟨j,y,hy⟩ := hc x hx
    refine ⟨j,?_⟩
    rw [← he]
    exact (hi _ hx).mpr ⟨y,hy⟩
  refine ⟨?_,hi,hc,lf,?_,fun j => ⟨p j,(hp j).timelike,hl j,he j,fun i => (hs j i).2⟩⟩
  · intro S
    constructor
    · rintro ⟨f,hf,rfl,x,hx,hy⟩
      obtain ⟨j,hj⟩ := hit x hx
      exact ⟨j,by rw [same_face hf (hl j) hy hj,he]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,hl j,he j,cell_inner _ (ha j) hn⟩
  · intro x hx
    obtain ⟨j,hj⟩ := hit x hx
    exact first_iff (hl j) hj

end CFMPA.Kojima
