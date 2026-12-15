import Lean_Code.Foundations.Winding.Radii
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-! R2. Flat angle data give positions by two abelian integrations.
The first removes the rotation mismatch between local vertex frames.
The second develops lengths, with exact closure on every triangle. -/
namespace CFMP7.Winding.Radii
open Real
open scoped Classical
noncomputable section

variable {a b c : ℝ}

theorem corner_cos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    cos (corner a b c) = 1 - 2*b*c/((a+b)*(a+c)) := by
  rw [corner,cos_two_mul,cos_arctan,div_pow,sq_sqrt (by positivity),
    sq_sqrt (by positivity)]
  field_simp
  ring

theorem corner_sin_pos (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 < sin (corner a b c) := by
  apply sin_pos_of_pos_of_lt_pi (corner_pos ha hb hc)
  unfold corner
  linarith only [arctan_lt_pi_div_two (√(b*c/(a*(a+b+c))))]

theorem corner_sin (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (b+c)*sin (corner b c a) = (a+c)*sin (corner a b c) := by
  have he : ((b+c)*sin (corner b c a))^2 = ((a+c)*sin (corner a b c))^2 := by
    rw [mul_pow,mul_pow,Real.sin_sq,Real.sin_sq,corner_cos hb hc ha,corner_cos ha hb hc]
    field_simp
    ring
  exact (sq_eq_sq₀ (mul_pos (add_pos hb hc) (corner_sin_pos hb hc ha)).le
    (mul_pos (add_pos ha hc) (corner_sin_pos ha hb hc)).le).mp he

theorem corner_proj (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a+b = (b+c)*cos (corner b c a) + (a+c)*cos (corner a b c) := by
  rw [corner_cos ha hb hc,corner_cos hb hc ha]
  field_simp
  ring

abbrev XY := ℝ × ℝ

def move (a b : ℝ) (t : Angle) : XY := ((a+b)*t.cos,(a+b)*t.sin)

theorem move_reverse (a b : ℝ) (t : Angle) :
    move b a (t + π) = -move a b t := by
  ext <;> simp [move,Angle.cos_add,Angle.sin_add,Angle.cos_coe,Angle.sin_coe] <;> ring_nf <;> simp

theorem move_triangle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (t : Angle) :
    move a b t + move b c (t + π - corner b c a) =
      move a c (t + corner a b c) := by
  have hp := corner_proj ha hb hc
  have hs := corner_sin ha hb hc
  ext <;> simp [move,sub_eq_add_neg,Angle.cos_add,Angle.sin_add,Angle.cos_coe,
    Angle.sin_coe,Angle.cos_neg,Angle.sin_neg]
  · linarith only [congrArg (fun z => t.cos * z) hp,congrArg (fun z => t.sin * z) hs]
  · linarith only [congrArg (fun z => t.sin * z) hp,congrArg (fun z => t.cos * z) hs]

variable {V : Type} {F : Finset (Tri V)} {E : V → V → Prop}

def Tri.wedge (t : Tri V) (x y z : V) :=
  (x = t.a ∧ y = t.b ∧ z = t.c) ∨ (x = t.b ∧ y = t.c ∧ z = t.a) ∨
    (x = t.c ∧ y = t.a ∧ z = t.b)

def Wedge (F : Finset (Tri V)) (x y z : V) := ∃ t ∈ F, t.wedge x y z

theorem Wedge.rotate {x y z : V} (h : Wedge F x y z) : Wedge F y z x := by
  obtain ⟨t,ht,hw⟩ := h
  exact ⟨t,ht,by unfold Tri.wedge at *; tauto⟩

/-- First cohomology vanishes on the triangular disk, over arbitrary
abelian coefficients. The graph E includes both directions. -/
structure DiskGraph (F : Finset (Tri V)) (E : V → V → Prop) : Prop where
  edge : ∀ x y z, Wedge F x y z → E x y
  reverse : ∀ x y, E x y → E y x
  exactOne : ∀ (G : Type) [AddCommGroup G] (ω : V → V → G),
    (∀ x y, E x y → ω y x = -ω x y) →
    (∀ x y z, Wedge F x y z → ω x y + ω y z = ω x z) →
    ∃ p : V → G, ∀ x y, E x y → p y - p x = ω x y

def Turns (F : Finset (Tri V)) (r : V → ℝ) (φ : V → V → Angle) :=
  ∀ x y z, Wedge F x y z → φ x z = φ x y + corner (r x) (r y) (r z)

theorem pi_pi : (π : Angle) + π = 0 := by
  rw [← Angle.coe_add,← two_mul,Angle.coe_two_pi]

variable {r : V → ℝ} {φ : V → V → Angle}

theorem DiskGraph.directions (hd : DiskGraph F E) (hr : ∀ i, 0 < r i) (hφ : Turns F r φ) :
    ∃ d : V → V → Angle, Turns F r d ∧ ∀ x y, E x y → d y x = d x y + π := by
  let ω (x y : V) := (π:Angle) + φ x y - φ y x
  have hrev (x y : V) (_ : E x y) : ω y x = -ω x y := by
    apply eq_neg_iff_add_eq_zero.mpr
    calc
      _ = (π:Angle)+π := by unfold ω; abel
      _ = 0 := pi_pi
  have htri (x y z : V) (h : Wedge F x y z) : ω x y + ω y z = ω x z := by
    have hc := congrArg (fun t : ℝ => (t : Angle)) (corner_sum (hr x) (hr y) (hr z))
    simp only [Angle.coe_add] at hc
    unfold ω
    rw [hφ _ _ _ h,hφ _ _ _ h.rotate,hφ _ _ _ h.rotate.rotate]
    rw [← hc]
    abel
  obtain ⟨p,hp⟩ := hd.exactOne Angle ω hrev htri
  refine ⟨fun x y => p x + φ x y,?_,?_⟩
  · intro x y z h
    dsimp only
    rw [hφ _ _ _ h,add_assoc]
  intro x y h
  have e := sub_eq_iff_eq_add.mp (hp _ _ h)
  dsimp only
  rw [e]
  unfold ω
  abel

theorem DiskGraph.develop (hd : DiskGraph F E) (hr : ∀ i, 0 < r i) (hφ : Turns F r φ) :
    ∃ (d : V → V → Angle) (p : V → XY), Turns F r d ∧
      ∀ x y, E x y → p y - p x = move (r x) (r y) (d x y) := by
  obtain ⟨d,hd',hdrev⟩ := hd.directions hr hφ
  let ω (x y : V) := move (r x) (r y) (d x y)
  have hrev (x y : V) (h : E x y) : ω y x = -ω x y := by
    unfold ω
    rw [hdrev x y h,move_reverse]
  have htri (x y z : V) (h : Wedge F x y z) : ω x y + ω y z = ω x z := by
    have he := eq_sub_iff_add_eq.mpr ((hd' _ _ _ h.rotate).symm.trans (hdrev _ _ (hd.edge _ _ _ h)))
    unfold ω
    rw [he,hd' _ _ _ h]
    exact move_triangle (hr _) (hr _) (hr _) _
  obtain ⟨p,hp⟩ := hd.exactOne XY ω hrev htri
  exact ⟨d,p,hd',hp⟩

end
end CFMP7.Winding.Radii
