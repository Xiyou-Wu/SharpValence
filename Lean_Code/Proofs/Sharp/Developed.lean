import Lean_Code.Proofs.Sharp.Restriction
import Lean_Code.Proofs.Sharp.WallExtraction
import Lean_Code.Proofs.Global.TransportWall
import Lean_Code.Proofs.Hessian.Develop
import Lean_Code.Proofs.Local.Doubling
import Lean_Code.Proofs.Descent.SmallBall

/-! R2 §§3,7,12. Every compact connected metric space with the local
hyperbolic charts of the specification and nonempty geodesic boundary
is the quotient of a chamber by a locally isometric covering. -/
noncomputable section
namespace CFMPA.Development
open CFMP7.Spec CFMP7.Descent.Rigidity Filter Topology Set Metric

variable {Y : Type} [MetricSpace Y] [CompactSpace Y] {bd : Set Y}

theorem bd_closed (h : ∀ y, LocalChart bd y) : IsClosed bd := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨r,φ,hr,_,_,hw,_⟩ := h y
  filter_upwards [ball_mem_nhds y hr] with z hz
  exact fun H => hy ((hw _ hz).mp H).1

theorem Sheet.region {Z : Type} [MetricSpace Z] {i : Y → Z} {p : Model → Z}
    {r : ℝ} {C : Set H} (S : Sheet i p r C) (h : ∀ y, LocalChart bd y) (d : Double bd i) :
    Region C (C ∩ (p ∘ identifyH) ⁻¹' (i '' bd)) := by
  have hc := (Good.continuous S.pos S.full).comp identifyH_continuous
  have hi := ((bd_closed h).isCompact.image d.iso.continuous).isClosed
  refine ⟨S.connected,S.closed,S.closed.inter (hi.preimage hc),inter_subset_left,?_,?_⟩
  · intro x hx hb
    obtain ⟨y,hy⟩ := S.sub hx
    have hh : y ∉ bd := fun h' => hb ⟨hx,y,h',hy⟩
    have hh' : range i ∈ 𝓝 ((p ∘ identifyH) x) := hy ▸ d.inside _ hh
    filter_upwards [S.relative hx,(hc.tendsto x) hh'] with z hz hz' using hz hz'
  intro x hx
  obtain ⟨n,hn,he⟩ := transport_wall d S.pos p S.full x hx.2
  refine ⟨n,hn,?_⟩
  filter_upwards [he,S.relative hx.1] with u hu hv
  refine ⟨⟨fun h' => hu.1.mp (S.sub h'),fun h' => hv (hu.1.mpr h')⟩,
    fun h' => hu.2.mp h'.2,fun h' => ⟨hv ?_,hu.2.mpr h'⟩⟩
  exact image_subset_range _ _ (hu.2.mpr h')

theorem developed [ConnectedSpace Y] (hb : bd.Nonempty) (h : ∀ y, LocalChart bd y) :
    ∃ W : Type, ∃ n : W → V4, ∃ p : wallRegion n → Y,
      WallNormals n ∧ IsCoveringMap p ∧ Function.Surjective p ∧
      (∀ x, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
        Real.cosh (dist (p y) (p z)) = -lorentz y.val.val z.val.val) ∧
      (∀ x, p x ∈ bd ↔ ∃ w, x.val ∈ plane (n w)) := by
  obtain ⟨Z,m,c,i,d⟩ := doubling hb h
  letI : MetricSpace Z := m
  letI : CompactSpace Z := c
  obtain ⟨r,hr,atlas⟩ := d.uniform
  obtain ⟨y,_⟩ := hb
  obtain ⟨a,f,hf,he⟩ := atlas (i y)
  obtain ⟨p,hp,H⟩ := develop hr a f (hf.shrink (by positivity) (by linarith))
    (good_ext hr atlas) (good_uniq hr atlas)
  let C := connectedComponentIn ((p ∘ identifyH) ⁻¹' range i) a.pt
  have S : Sheet i p (r/4) C :=
    ⟨d.iso,by positivity,H,⟨a.pt,⟨y,(hp.trans he).symm⟩,rfl⟩,fun z => small_ball z (h z)⟩
  obtain ⟨W,n,hn,e,b⟩ := (S.region h d).extract
  rw [e] at S b
  obtain ⟨q,hq,onq,met,eq⟩ := S.restriction
  refine ⟨W,n,q,hn,hq,onq,met,?_⟩
  intro x
  rw [← b]
  constructor
  · exact fun hz => ⟨x.property,q x,hz,eq x⟩
  rintro ⟨_,u,hu,he'⟩
  have eu : u = q x := d.iso.injective (he'.trans (eq x).symm)
  exact eu ▸ hu

end CFMPA.Development
#print axioms CFMPA.Development.developed
