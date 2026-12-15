import Lean_Code.Foundations.Geometry.ClosedAtlas
import Lean_Code.Foundations.Assembly.Regular
import Lean_Code.Foundations.Assembly.ShellRoute

namespace CFMP7
open Assembly Spec Combinatorics

theorem Spec.realized_iff_closed {T : Type} [Fintype T] [Nonempty T]
    {P : Realization.Pairing T} (o : Orientable P) :
    Realized P ↔ ∃ X : Spec.Edge P → ℝ, Closed P X := by
  constructor
  · rintro ⟨X,h,_⟩
    exact ⟨X,h⟩
  · rintro ⟨X,h⟩
    exact h.realized o

theorem Regular.uniform_realized {T : Type} [Fintype T] [Nonempty T]
    (P : Realization.Pairing T) (o : Orientable P)
    {d : ℕ} (h : 7 ≤ d) (hd : ∀ e, degree P e = d) : Realized P := by
  obtain ⟨_,s,_⟩ := Regular.uniform P h hd
  exact s.realized o

theorem marked_pair_of_seven (pack : Winding.EuclideanPacking)
    (layers : Flow.AvailableLayers) (movie : Movies) (rad : Radial)
    (ex : Exhausts) (en : EndsExist) (rig : Descent.Rigidity.BKM) :
    Spec.Full ∧ Spec.Partial := by
  suffices hh : Spec.Full from ⟨hh,partial_of_full hh⟩
  intro T _ _ P o h7
  obtain ⟨k,s,hs,he⟩ := towers_of_canonical ex en T P o h7
  obtain ⟨_,_,hc⟩ := from_tower (Winding.packing_of_euclidean pack)
    (sources rad layers Ball.frames_exist movie diskCharts) rig h7 k s hs he
  exact hc.realized o

end CFMP7
