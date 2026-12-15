import Lean_Code.Foundations.Winding.PlanarFan

/-! R2. The open disk stays within the vertex star. A direct sum-of-squares
identity excludes the opposite side of every tangent triangle. -/
namespace CFMP7.Winding.Radii
open PlaneCircle
open scoped Classical
noncomputable section

def dist2 (a q : PlaneCircle) := (q.x-a.x)^2+(q.y-a.y)^2
def covers (a q : PlaneCircle) := dist2 a q < a.r^2

variable {V : Type} {p : V → PlaneCircle} {a b c q : PlaneCircle}
  {F : Finset (Tri V)} {o : Tri V}

private theorem distance_identity {u v w : ℝ}
    (h1 : w*(q.x-a.x) = u*(b.x-a.x) + v*(c.x-a.x))
    (h2 : w*(q.y-a.y) = u*(b.y-a.y) + v*(c.y-a.y)) :
    w^2*dist2 a q = (u+v)*(u*dist2 a b + v*dist2 a c)-u*v*dist2 b c := by
  unfold dist2
  rw [mul_add,← mul_pow,← mul_pow,h1,h2]
  ring

theorem dist_tangent (h : gap a b = 0) : dist2 a b = (a.r+b.r)^2 := by
  unfold gap at h
  unfold dist2
  linarith only [h]

theorem sector_disk (ha : gap a b = 0) (hb : gap b c = 0) (hc : gap c a = 0)
    (ht : 0 < area a b c) (hu : 0 < area c a q) (hv : 0 < area a b q)
    (hd : covers a q) : 0 < area b c q := by
  let u := area c a q
  let v := area a b q
  let w := area a b c
  have he := distance_identity (a := a) (b := b) (c := c) (q := q)
    (w := w) (u := u) (v := v) (by unfold u v w area; ring) (by unfold u v w area; ring)
  have hc' : gap a c = 0 := by unfold gap at hc ⊢; linarith only [hc]
  rw [dist_tangent ha,dist_tangent hb,dist_tangent hc'] at he
  by_contra! h
  have hw : w ≤ u+v := by unfold w u v area; unfold area at h; linarith only [h]
  have hw' : 0 < w := ht
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  have har := a.pos
  have hbr := b.pos
  have hcr := c.pos
  have he1 : w^2*a.r^2 ≤ (u+v)^2*a.r^2 := by gcongr
  have he2 := mul_lt_mul_of_pos_left (show dist2 a q < a.r^2 from hd) (sq_pos_of_pos hw')
  linarith only [he,he1,he2,sq_nonneg (u*b.r-v*c.r),
    show 0 < 2*(u+v)*a.r*(u*b.r+v*c.r) by positivity]

def Contacts (F : Finset (Tri V)) (p : V → PlaneCircle) :=
  ∀ i j k, Wedge F i j k → gap (p i) (p j) = 0

theorem FlatDisk.disk_in_star (h : FlatDisk F o p) (ht : Contacts F p)
    (hg : generic p q) (hq : o.strictAt p q) {x : V} (hx : covers (p x) q) :
    ∃ t ∈ F, t.has x ∧ t.strictAt p q := by
  obtain ⟨y,z,hw,hy,hz⟩ := h.sector x hg hq
  have hv := ht _ _ _ hw
  have hw' := ht _ _ _ hw.rotate
  have hu := ht _ _ _ hw.rotate.rotate
  obtain ⟨t,hi,he⟩ := hw
  refine ⟨t,hi,by unfold Tri.has; unfold Tri.wedge at he; tauto,?_⟩
  have hz' : 0 < area (p z) (p x) q := by rw [area_reverse (p x)]; exact neg_pos.mpr hz
  have hs := (h.pos t hi).trans_eq (Tri.wedge_sign he)
  exact (Tri.wedge_strict he).mpr ⟨hy,sector_disk hv hw' hu hs hz' hy hx,hz'⟩
