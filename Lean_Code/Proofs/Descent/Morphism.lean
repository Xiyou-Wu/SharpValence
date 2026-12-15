import Lean_Code.Foundations.Geometry.ClosedAtlas

/-! Label-preserving finite covers. The crucial extra condition for descent
is injectivity on the slots of *one* lifted edge. There is no global
injectivity assumption on the edge map, or on slots inside a tetrahedron. -/
noncomputable section
namespace CFMPA.Descent
open CFMP7 CFMP7.Realization CFMP7.Spec
open scoped Classical
variable {T U : Type} [Fintype T] [Fintype U]
  {P : Pairing T} {R : Pairing U}

structure Projection (R : Pairing U) (P : Pairing T) where
  base : U → T
  surj : Function.Surjective base
  mate : ∀ t i, base (R.mate t i) = P.mate (base t) i
  label : ∀ t i, R.label t i = P.label (base t) i
  edge : Spec.Edge R → Spec.Edge P
  reads : ∀ s : SlotAt U, edge (read R s) = read P (base s.1, s.2)
  faithful : ∀ {s w : SlotAt U}, read R s = read R w →
    (base s.1, s.2) = (base w.1, w.2) → s = w
  degree : ∀ e, Spec.degree R e = Spec.degree P (edge e)

namespace Projection
variable (f : Projection R P) {X : Spec.Edge P → ℝ}

def slot (s : SlotAt U) : SlotAt T := (f.base s.1, s.2)

theorem edge_surj : Function.Surjective f.edge := by
  intro e
  obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
  obtain ⟨a,rfl⟩ := f.surj t
  exact ⟨read R (a,i),f.reads _⟩

theorem inj (e : Spec.Edge R) : Set.InjOn f.slot ↑(Spec.slots R e) := by
  intro s hs w hw he
  exact f.faithful ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hw).2.symm) he

theorem slots_image (e : Spec.Edge R) :
    (Spec.slots R e).image f.slot = Spec.slots P (f.edge e) := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (f.reads w).symm.trans (congrArg f.edge (Finset.mem_filter.mp hw).2)⟩
  · rw [Finset.card_image_of_injOn (f.inj e)]
    exact (f.degree e).symm.le

theorem sum (e : Spec.Edge R) (g : SlotAt T → ℝ) :
    ∑ s ∈ Spec.slots R e, g (f.slot s) =
      ∑ s ∈ Spec.slots P (f.edge e), g s := by
  rw [← f.slots_image e, Finset.sum_image (f.inj e)]

theorem gram (hp : ∀ e, 1 < X e) (u : U) :
    gramOf (edgeMap R) (X ∘ f.edge) (fun e => hp (f.edge e)) u =
      gramOf (edgeMap P) X hp (f.base u) := by
  unfold gramOf
  congr 1
  funext i j
  simp only [Function.comp_apply, edgeMap, f.reads]

theorem angle (X : Spec.Edge P → ℝ) (s : SlotAt U) :
    dihedral R (X ∘ f.edge) s = dihedral P X (f.slot s) := by
  simp only [dihedral, localSix, Function.comp_apply, f.reads,slot]

theorem closed_iff : Closed R (X ∘ f.edge) ↔ Closed P X := by
  constructor
  · intro h
    have hp : ∀ e, 1 < X e := by
      intro e
      obtain ⟨w,rfl⟩ := f.edge_surj e
      exact h.pos w
    refine ⟨hp,?_,?_,?_⟩
    · intro t
      obtain ⟨u,rfl⟩ := f.surj t
      rw [← f.gram hp u]
      exact h.ordinary u
    · rintro ⟨t,i⟩
      obtain ⟨u,rfl⟩ := f.surj t
      exact f.angle X (u,i) ▸ h.angles (u,i)
    · intro e
      obtain ⟨w,rfl⟩ := f.edge_surj e
      rw [← f.sum w, ← h.turns w]
      exact Finset.sum_congr rfl fun s _ => (f.angle X s).symm
  · intro h
    refine ⟨fun e => h.pos (f.edge e),?_,?_,?_⟩
    · intro u
      rw [f.gram h.pos u]
      exact h.ordinary _
    · intro s
      rw [f.angle]
      exact h.angles _
    · intro w
      rw [← h.turns (f.edge w), ← f.sum w]
      exact Finset.sum_congr rfl fun s _ => f.angle X s

end Projection
end CFMPA.Descent
