import Lean_Code.Foundations.Winding.Flag
import Lean_Code.Foundations.Winding.RelativeFill
import Lean_Code.Foundations.Winding.StarSum

namespace CFMP7.Winding.Cut
open Ball Spec
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {t : Tet V} {p : V → V3} {h : V → ℝ}
  {u v : V} {M : Mat4}

structure Extension (D : Ball.Complex V) (u v : V) (g : V → V → ℝ) (f : V → V → ℝ) : Prop where
  skew : ∀ a b, f a b = -f b a
  fixed : ∀ a b, a ≠ u → a ≠ v → b ≠ u → b ≠ v → rim D a b → f a b = g a b
  closed : ∀ a b c, a ≠ u → a ≠ v → b ≠ u → b ≠ v → c ≠ u → c ≠ v →
    face D a b c → f a b = f a c + f c b

theorem extend (hi : BoundaryInjection D t) {g : V → V → ℝ}
    (hs : ∀ x y, g x y = -g y x)
    (hc : ∀ x y z, away t x → away t y → away t z → outer D x y z →
      g x y = g x z + g z y) :
    ∃ f, Extension D (t 0) (t 1) g f := by
  let L := Finsupp.linearCombination ℝ (fun xy : V × V => g xy.1 xy.2 / 2)
  have he (x y : V) : L (directed x y) = g x y := by
    simp [directed,L]
    linarith [hs x y]
  have h : boundaries (outer D) t ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro e ⟨x,y,z,hx,hy,hz,hf,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker,triangle,map_sub,map_add,he,he,he,
      hc x y z hx hy hz hf,sub_self]
  obtain ⟨F,hF,hz⟩ := glue_linear (rimChains D t) (boundaries (face D) t) L
    (fun _ hm hn => LinearMap.mem_ker.mp (h (hi ⟨hm,hn⟩)))
  refine ⟨fun x y => F (directed x y), ?_,?_,?_⟩
  · intro x y
    simp [directed]
  · intro x y a b c d hr
    exact (hF _ (Submodule.subset_span ⟨x,y,⟨a,b⟩,⟨c,d⟩,hr,rfl⟩)).trans (he x y)
  · intro x y z a b c d e f hf
    have hh := hz (triangle x y z) (Submodule.subset_span
      ⟨x,y,z,⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,hf,rfl⟩)
    rw [triangle,map_sub,map_add] at hh
    exact sub_eq_zero.mp hh

theorem axial_direction (hp : Representative D p) (hxy : inner D (t 0) (t 1))
    (hm : Axial p (t 0) (t 1) M) {x y z : V} (hx : away t x) (hy : away t y)
    (hf : outer D x y z) :
    let n := fun i => M.mulVec (normal (p i))
    ∃ r : ℂ, r ≠ 0 ∧ 0 < (r / rayOf (n x)).re ∧ 0 < (r / rayOf (n y)).re ∧
      (away t z → 0 < (r / rayOf (n z)).re) := by
  let n := fun i => M.mulVec (normal (p i))
  let v := t
  obtain ⟨hd,iso,align,_⟩ := hm
  obtain ⟨L,ex,ey,ez,hs⟩ := outer_support hp hf hd
  have hl (i j : V) : -lorentz (n i) (n j) = X p i j := congrArg Neg.neg (iso _ _)
  have hab := hxy
  have hb : 1 < -lorentz (n (v 0)) (n (v 1)) := by rw [hl]; exact axis_lower hp hab
  have hu : 0 ≤ L (n (v 0)) := by
    by_cases h : v 0 = z
    · rw [h]; exact le_of_eq ez.symm
    · exact (hs _ hx.1.symm hy.1.symm h).le
  have hv : 0 ≤ L (n (v 1)) := by
    by_cases h : v 1 = z
    · rw [h]; exact le_of_eq ez.symm
    · exact (hs _ hx.2.symm hy.2.symm h).le
  have hpos : 0 < L (n (v 0)) ∨ 0 < L (n (v 1)) := by
    by_cases h : v 0 = z
    · exact Or.inr (hs _ hx.2.symm hy.2.symm (fun e => hab.1 (h.trans e.symm)))
    · exact Or.inl (hs _ hx.1.symm hy.1.symm h)
  have H (w : V) (hw : away v w) (h0 : L (n w) = 0) :
      0 < (transverse L / rayOf (n w)).re :=
    transverse_pos align hb (by rw [hl]; exact X_ge hp hw.1.symm)
      (by rw [hl]; exact X_ge hp hw.2.symm) L hu hv hpos h0
  have h := H _ hx ex
  exact ⟨_, by intro he; simp [he] at h, h, H _ hy ey, fun hz => H _ hz ez⟩

theorem axial_halfplanes (hp : Representative D p) (hxy : inner D (t 0) (t 1))
    (hm : Axial p (t 0) (t 1) M) :
    HalfPlanes D t (fun i => M.mulVec (normal (p i))) := by
  constructor
  · rintro x y hx hy ⟨z,hf⟩
    obtain ⟨r, hr', hu, hv, _⟩ := axial_direction hp hxy hm hx hy hf
    exact ⟨r,hr',hu,hv⟩
  · intro x y z hx hy hz hf
    obtain ⟨r, hr', hu, hv, hw⟩ := axial_direction hp hxy hm hx hy hf
    exact ⟨r,hr',hu,hv,hw hz⟩


theorem extend_cut [Fintype V] (hq : Qualified D) (hs : Relative.StarPaths D)
    (he : Relative.Exact D) (hp : Representative D p) (hxy : inner D u v)
    (hh : Flag p u h) : ∃ f, Extension D u v (cut p h u v) f := by
  let w : Tet V := ![u,v,u,v]
  obtain ⟨t,ht,huv⟩ := hxy.2.1
  have hb : BoundaryInjection D w := Relative.injection hq hs he ht huv
  obtain ⟨M,hm⟩ := axial_exists hp hxy
  have hf := axial_halfplanes (t:=w) hp hxy hm
  obtain ⟨z,hz,hc⟩ := hh.cut_eq hxy.1.symm hm
  refine extend hb (cut_skew p h u v) ?_
  intro a b c ha hb hc' ho
  rw [hc _ _ ha.1 ha.2 hb.1 hb.2,hc _ _ ha.1 ha.2 hc'.1 hc'.2,
    hc _ _ hc'.1 hc'.2 hb.1 hb.2]
  exact count_closed hf (fun i hi => hz _ hi.1 hi.2) ha hb hc' ho

end
end CFMP7.Winding.Cut

