import Lean_Code.Foundations.Assembly.Main
import Lean_Code.Foundations.Annulus.ContactsFromAxes
import Lean_Code.Foundations.Flow.SingleRoutes

namespace CFMP7.Assembly
open Ball Annulus

/-- Each caller-specified frame yields the required chart. -/
theorem diskCharts : DiskCharts := by
  intro V _ _ D _ p hp t _ R hR a ha
  obtain ⟨_,hf,hi,hz,ht,hw,he⟩ := hR a ha
  obtain ⟨S⟩ := signed_of_frame hp (axes t a) (R a) hf hi
    (hz 0).1 (hz 0).2 (hz 1).1 (hz 1).2 ht hw he
  exact S.chart hp

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {p : V → V3}

/-- There is no condition on the opposite edge or even on the last two labels. -/
theorem single_chart (hp : Representative D p) (v : Tet V) (h : inner D (v 0) (v 1)) :
    ∃ (M : Mat4) (C : Chart D v (fun i => M.mulVec (normal (p i)))),
      Real.cosh C.H = X p (v 0) (v 1) := by
  have pos (i) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  obtain ⟨M,_,hf,hi,a,b,c,d,ht,hw,he⟩ := ordered_axis (normal_unit (hp.1 _))
    (normal_unit (hp.1 _)) (axis_lower hp h) (add_pos (pos _) (pos _))
  obtain ⟨S⟩ := signed_of_frame hp v M hf hi a b c d ht hw he
  exact ⟨M,S.chart hp⟩

theorem single_of_routes (hp : Representative D p) {x y : V} (h : inner D x y)
    (hr : Flow.SingleRoutes D x y) : Single D p x y := by
  let v : Tet V := ![x,y,x,y]
  obtain ⟨_,C,hc⟩ := single_chart hp v h
  exact Flow.SingleRoutes.project (v := v) hr h.1 C hc

theorem radial_of_routes
    (routes : ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Ball.Complex V),
      Qualified D → ∀ x y, inner D x y → Flow.SingleRoutes D x y) : Radial :=
  fun V _ _ D hq _ hp x y h => single_of_routes hp h (routes V D hq x y h)

end CFMP7.Assembly

namespace CFMP7
open Assembly

theorem marked_pair_of_eight (pack : Winding.EuclideanPacking)
    (layers : Flow.AvailableLayers) (movie : Movies) (rad : Radial)
    (ex : Exhausts) (en : EndsExist) (rig : Descent.Rigidity.BKM) (glue : Gluing) :
    Spec.Full ∧ Spec.Partial :=
  marked_pair_of_canonical pack layers movie diskCharts rad ex en rig glue

end CFMP7
