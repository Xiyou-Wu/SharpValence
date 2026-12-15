import Lean_Code.Foundations.Descent.ModelPatch
import Lean_Code.Foundations.Geometry.ClosedSeam

noncomputable section
namespace CFMP7.Descent.Patch
open Set Filter Spec Realization Real
open scoped Topology
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram}

def OnPieces (c : Compatible P G) (p : Patch (Glued c)) : Prop :=
  ∀ t (x : Piece (G t)), point c t x ∈ p.U →
    ∃ U : Set (Piece (G t)), IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ z ∈ U, cosh (p.d (point c t y) (point c t z)) = distCosh (G t) y.val z.val

theorem fiber_nhds [Finite T] {c : Compatible P G} {z : Glued c} {W : Set (Glued c)}
    (h : ∀ t (x : Piece (G t)), point c t x = z → point c t ⁻¹' W ∈ 𝓝 x) : W ∈ 𝓝 z := by
  let f := Quot.mk (Seam c)
  let U := interior (f ⁻¹' W)
  have incl (a : Pieces G) (ha : f a = z) : a ∈ U := by
    obtain ⟨t,x⟩ := a
    obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (h t x ha)
    apply mem_interior_iff_mem_nhds.mpr
    have H : IsOpen ((@Sigma.mk T (fun j => Piece (G j)) t) '' V) := isOpenMap_sigmaMk (i := t) (σ := fun j => Piece (G j)) V ho
    filter_upwards [H.mem_nhds ⟨x,hx,rfl⟩]
    rintro _ ⟨y,hy,rfl⟩
    exact hV hy
  have hz : z ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨a,ha,e⟩
    exact ha (incl a e)
  filter_upwards [((closed_projection c _ isOpen_interior.isClosed_compl).isOpen_compl).mem_nhds hz]
  intro y hy
  obtain ⟨a,rfl⟩ := Quot.exists_rep y
  have ha : a ∈ U := Classical.byContradiction fun h => hy ⟨a,h,rfl⟩
  exact (show a ∈ f ⁻¹' W from interior_subset ha)

theorem agree_center [Finite T] {c : Compatible P G} {p q : Patch (Glued c)}
    (hp : OnPieces c p) (hq : OnPieces c q) (x : Glued c) (hx : x ∈ p.U) (hx' : x ∈ q.U) :
    ∀ᶠ y in 𝓝 x, p.d x y = q.d x y := by
  apply fiber_nhds
  intro t a he
  subst x
  obtain ⟨U,hu,ha,H⟩ := hp t a hx
  obtain ⟨V,hv,hb,K⟩ := hq t a hx'
  have cont : Continuous (point c t) := continuous_quot_mk.comp continuous_sigmaMk
  filter_upwards [hu.mem_nhds ha,hv.mem_nhds hb,
    cont.continuousAt.preimage_mem_nhds (p.small _ hx 1 zero_lt_one),
    cont.continuousAt.preimage_mem_nhds (q.small _ hx' 1 zero_lt_one)]
  intro b h1 h2 h3 h4
  have eq := (H a ha b h1).trans (K a hb b h2).symm
  have u := p.nonneg _ hx _ h3.1
  have v := q.nonneg _ hx' _ h4.1
  exact le_antisymm (le_of_not_gt fun h => ((cosh_lt v u).mpr h).ne eq.symm)
    (le_of_not_gt fun h => ((cosh_lt u v).mpr h).ne eq)

end CFMP7.Descent.Patch
