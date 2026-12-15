import Lean_Code.Foundations.Geometry.EdgeTransport

noncomputable section
namespace CFMP7.Frame.Edge.Belt
open Realization Hyperbolic Spec Real Metric
variable {T : Type} {P : Pairing T} {G : T → Realization.Gram} {k : ℕ}
variable {c : Compatible P G} {o : ∀ t, Ordinary (G t)} {t : Fin k → T}
  {τ : Fin k → Equiv.Perm Idx} {x : ∀ i, Body (G (t i)) (o (t i))}
  {i j : Fin k} {R : V4 ≃ₗ[ℝ] V4} {r : ℝ}
open Filter
open scoped Topology

structure Good (o : ∀ t, Ordinary (G t)) (t : Fin k → T)
    (τ : Fin k → Equiv.Perm Idx) (x : ∀ i, Body (G (t i)) (o (t i)))
    (R : V4 ≃ₗ[ℝ] V4) (r : ℝ) : Prop where
  pos : 0 < r
  axial : Axial R
  piece : ∀ i, Slice (x i) (τ i) (start (angles G t τ) i) R r
  disjoint : ∀ i j, i ≠ j →
    Disjoint (rawPoint G '' ball (x i) r) (rawPoint G '' ball (x j) r)

variable (b : Belt c o t τ x)

include b in
theorem good (i : Fin k) : ∃ R r, Good o t τ x R r := by
  obtain ⟨R,H,hc⟩ := b.recenter i
  have hp : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  have hX : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, Slice (x j) (τ j) (start (angles G t τ) j) R s := by
    apply eventually_all.mpr
    intro j
    obtain ⟨d,hd,h⟩ := slice (x j) (τ j) _ H (b.axial j) (hc j).1 (hc j).2
    exact (hp.and ((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds)).mono
      fun s hs => h s hs.1 hs.2.le
  have hD : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ a d, a ≠ d →
      Disjoint (rawPoint G '' ball (x a) s) (rawPoint G '' ball (x d) s) := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun d => ?_
    by_cases h : a = d
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    obtain ⟨δ,hδ,hd⟩ := raw_disjoint (show rawPoint G (x a) ≠ rawPoint G (x d) from b.distinct.ne h)
    exact ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds).mono
      fun s hs _ => hd.mono (Set.image_mono (ball_subset_ball hs.le))
        (Set.image_mono (ball_subset_ball hs.le))
  obtain ⟨s,hp',hX',hD'⟩ := (hp.and (hX.and hD)).exists
  exact ⟨R,s,hp',H,hX',hD'⟩

variable (d : Good o t τ x R r)

include d in
theorem outgoing {u : Body (G (t i)) (o (t i))}
    (hz : cross (stop (angles G t τ) i) (place (localMap o t τ R i) u) = 0) :
    u.pt.val (τ i 2) = 0 := by
  obtain ⟨a,b,ha,hb,H⟩ := chart_walls (o (t i)) (τ i) (start (angles G t τ) i) d.axial
  have he := (H (Realization.normalize (G (t i)) u.pt.val)).2
  have hc := (mul_eq_zero.mp (neg_eq_zero.mp (he.symm.trans hz))).resolve_left ha.ne'
  exact (mul_eq_zero.mp hc).resolve_left (scale_pos u.pt.property).ne'

include b d in
theorem through_axis {z : V4} (hz : z 1 = 0 ∧ z 2 = 0)
    {u} (hu : u ∈ ball (x i) r) (he : place (localMap o t τ R i) u = z) (j : Fin k) :
    ∃ v ∈ ball (x j) r, place (localMap o t τ R j) v = z ∧
      point c (t i) u.pt = point c (t j) v.pt := by
  let Q := fun j => ∃ v ∈ ball (x j) r, place (localMap o t τ R j) v = z ∧
      point c (t i) u.pt = point c (t j) v.pt
  refine Follows.all (Q := Q) ?_ (show Q i from ⟨u,hu,he,rfl⟩) j
  rintro a l e ⟨v,hv,hv',hv''⟩
  have h0 := outgoing d (i := a) (u := v) (by rw [hv']; simp [cross,hz.1,hz.2])
  obtain ⟨w,hw,hs,hh,_⟩ := b.forward (R := R) e hv h0
  exact ⟨w,hw,hh.trans hv',hv''.trans (Quot.sound hs)⟩

include b d in
theorem through_face {u v} (hu : u ∈ ball (x i) r) (hv : v ∈ ball (x j) r)
    (he : place (localMap o t τ R i) u = place (localMap o t τ R j) v)
    (h : Follows i j ∧ cross (stop (angles G t τ) i) (place (localMap o t τ R i) u) = 0) :
    point c (t i) u.pt = point c (t j) v.pt := by
  obtain ⟨w,hw,hs,hh,_⟩ := b.forward (R := R) h.1 hu (outgoing d h.2)
  have hwv := (d.piece j).onto.2.1 hw hv (hh.trans he)
  subst w
  exact Quot.sound hs

include b d in
theorem same_point {u v} (hu : u ∈ ball (x i) r) (hv : v ∈ ball (x j) r)
    (he : place (localMap o t τ R i) u = place (localMap o t τ R j) v) :
    point c (t i) u.pt = point c (t j) v.pt := by
  by_cases hne : i = j
  · subst j
    have hh := (d.piece i).onto.2.1 hu hv he
    subst v
    rfl
  let z := place (localMap o t τ R i) u
  by_cases hz : z 1 = 0 ∧ z 2 = 0
  · obtain ⟨w,hw,hg,hp⟩ := b.through_axis d hz hu rfl j
    have hwv := (d.piece j).onto.2.1 hw hv (hg.trans he)
    subst w
    exact hp
  have hi : z ∈ wedge (start (angles G t τ) i) (stop (angles G t τ) i) :=
    ((d.piece i).onto.1 hu).2
  have hj : z ∈ wedge (start (angles G t τ) j) (stop (angles G t τ) j) := by
    unfold z
    rw [he]
    exact ((d.piece j).onto.1 hv).2
  have h : (Follows i j ∧ cross (stop (angles G t τ) i) z = 0) ∨
      (Follows j i ∧ cross (stop (angles G t τ) j) z = 0) := by
    rcases lt_or_gt_of_ne hne with l|l
    · exact b.turns.meet l hi hj hz
    · exact (b.turns.meet l hj hi hz).symm
  rcases h with h|h
  · exact b.through_face d hu hv he h
  · exact (b.through_face d hv hu he.symm ⟨h.1,by rw [← he]; exact h.2⟩).symm

end CFMP7.Frame.Edge.Belt
