import Lean_Code.Foundations.Combinatorics.FlagAngle
import Lean_Code.Foundations.Combinatorics.RingOrder
import Lean_Code.Foundations.Winding.SectorCone

/-! R1 §§5–6. On every sufficiently large window the angle at every
    original slot on the lifted ring equals the angle of the corresponding
    sector in the same representative. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Flags Marking Assembly Winding Filter
open scoped Classical
variable {V : Type} {t w : Tet V} {D : Ball.Complex V} {x y : V}

theorem EvenOrder.cone (h : EvenOrder t w) (p : V → V3) :
    OpenCone p w ⊆ OpenCone p t := by
  obtain ⟨σ,_,rfl⟩ := h
  rintro v ⟨a,b,c,d,ha,hb,hc,hd,rfl⟩
  let f : Fin 4 → ℝ := ![a,b,c,d]
  have pos (i : Fin 4) : 0 < f i := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  refine ⟨_,_,_,_,pos (σ.symm 0),pos (σ.symm 1),pos (σ.symm 2),pos (σ.symm 3),?_⟩
  have he := Equiv.sum_comp σ (fun i => f (σ.symm i) • normal (p (t i)))
  simp only [Equiv.symm_apply_apply,Fin.sum_univ_four] at he
  rw [← add_assoc,← add_assoc]
  exact he

theorem rev_inner (hi : inner D x y) : inner D y x := by
  obtain ⟨ne,⟨t,ht,tx,ty⟩,hn⟩ := hi
  refine ⟨ne.symm,⟨t,ht,ty,tx⟩,?_⟩
  rintro ⟨z,⟨yx,yz,xz,_⟩,s,⟨hs,⟨sy,sx⟩,sz⟩,uniq⟩
  apply hn
  refine ⟨z,⟨ne,xz,yz,s,hs,⟨sx,sy⟩,sz⟩,s,⟨hs,⟨sx,sy⟩,sz⟩,?_⟩
  rintro u ⟨hu,⟨ux,uy⟩,uz⟩
  exact uniq u ⟨hu,⟨uy,ux⟩,uz⟩

namespace Growing
variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Pairing T}
  {r : Relabel P (Glue.pairing Q)} (g : Growing r)

theorem read_one (e : E Q) (i : Fin ((canonical Q r).up.deg e)) :
    ∀ᶠ n in atTop, ∀ p,
    let W := g.w n (component e)
    Limits.θ (g.lengths n p) ((canonical Q r).up.walk e i) =
      angleAt (p (component e)).val
        ![W.a (start e),W.b (start e),W.c (upper e i),W.c (upper e (i.val+1))] := by
  let k := upper e i
  have hh := eventually_all.mpr (fun j : Fin 6 =>
    g.read_flag (Flags.mark (k.1.1,(r.slot ((Component.mark Q).label k.1.1,j)).2)))
  filter_upwards [g.full e,hh] with n hn hr p
  let W := g.w n (component e)
  have full : ∀ z, edge (Component.restricted Q) z = e → z.1.1 ∈ W.seen :=
    fun z hz => (hn z hz).1
  have hidx : component e = idx k.1.1 :=
    (congrArg component (upper_edge e i).symm).trans (idx_edge k)
  have he := W.flag_read (p (component e)) k (g.lengths n p) (by
    intro j
    unfold W
    rw [hidx]
    exact hr j p)
  have hs : W.c (upper e (i.val+1)) = W.d (upper e i) :=
    (W.step (z := upper e i) (full _ (upper_edge e i)) (full _ (upper_edge e (i.val+1)))).2.2
  dsimp only
  rw [← (W.ordered full i).1,← (W.ordered full i).2,hs]
  exact he

theorem read_ring (e : E Q) :
    ∀ᶠ n in atTop,
    let W := g.w n (component e)
    let k := (canonical Q r).up.deg e
    ∃ (x y : W.l.V) (z : Fin (k+1) → W.l.V) (t : Fin k → Tet W.l.V),
      inner W.l.ball x y ∧ z (Fin.last k) = z 0 ∧ Function.Injective t ∧
      (∀ i, t i ∈ W.l.ball.blocks ∧ EvenOrder (t i) ![x,y,z i.castSucc,z i.succ]) ∧
      ∀ p, (fun i => Limits.θ (g.lengths n p) ((canonical Q r).up.walk e i)) =
        axialAngles (p (component e)).val x y z := by
  filter_upwards [g.full e,g.internal e,eventually_all.mpr (g.read_one e)] with n hn hi hr
  let W := g.w n (component e)
  let k := (canonical Q r).up.deg e
  let z := fun j : Fin (k+1) => W.c (upper e j)
  let t := fun i : Fin k => W.block (upper e i).1.1
  have full : ∀ h, edge (Component.restricted Q) h = e → h.1.1 ∈ W.seen :=
    fun h hh => (hn h hh).1

  have hc : z (Fin.last k) = z 0 :=
    congrArg W.c ((Component.mark Q).upper_closed r (Component.unbranched Q) e)
  have ht (i : Fin k) : t i ∈ W.l.ball.blocks := W.mem _ (full _ (upper_edge e i))
  have hinj : Function.Injective t := W.injective_blocks full
  letI := W.l.finite
  rcases consistent_ring (x := W.a (start e)) (y := W.b (start e))
      W.l.ok t ht hinj z (fun i => W.ordered_range full i) with h|h
  · exact ⟨_,_,z,t,hi,hc,hinj,fun i => ⟨ht i,h i⟩,fun p => funext fun i => hr i p⟩
  · refine ⟨_,_,z,t,rev_inner hi,hc,hinj,fun i => ⟨ht i,h i⟩,fun p => funext fun i => ?_⟩
    exact (hr i p).trans (swap_first _ _ _ _ _).symm


theorem modulo_ring (e : E Q) :
    ∀ᶠ n in atTop, ∀ p : ∀ i, (g.w n i).l.Rep,
    (∀ i, ∀ t ∈ (g.w n i).l.ball.blocks, 0 < A (p i).val t) →
    ((∑ i, Limits.θ (g.lengths n p) ((canonical Q r).up.walk e i) : ℝ) : Real.Angle) = 0 := by
  filter_upwards [g.read_ring e] with n hn p hp
  obtain ⟨x,y,z,t,hi,hc,_,ht,hr⟩ := hn
  have he := congrArg (fun f => ∑ i, f i) (hr p)
  rw [show (∑ i, Limits.θ (g.lengths n p) ((canonical Q r).up.walk e i)) = _ from he]
  exact axial_loop (p _).property hi z hc (fun i => by
    rw [((ht i).2.det _)]
    exact hp _ _ (ht i).1)

theorem sectors (hcone : ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D →
    ∀ p, Representative D p → (∀ t ∈ D.blocks, 0 < A p t) →
    ∀ t ∈ D.blocks, ∀ s ∈ D.blocks, t ≠ s → Disjoint (OpenCone p t) (OpenCone p s)) :
    (canonical Q r).up.Sectors g.exhaustion := by
  intro e
  filter_upwards [g.read_ring e] with n hn p hp
  obtain ⟨x,y,z,t,hi,hc,hinj,ht,hr⟩ := hn
  let W := g.w n (component e)
  letI := W.l.finite
  let q : W.l.Rep := p (component e)
  have hc' := hcone _ W.l.ball W.l.ok q.val q.property (hp (component e))
  have hs := axial_sectors q.property hi z hc (fun i => by
    rw [(ht i).2.det]
    exact hp (component e) _ (ht i).1)
    (fun i j h => (hc' _ (ht i).1 _ (ht j).1 (hinj.ne h)).mono
      ((ht i).2.cone _) ((ht j).2.cone _))
  rw [← hr p] at hs
  exact hs

end Growing
end CFMP7.Combinatorics

