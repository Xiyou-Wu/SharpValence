import Lean_Code.Foundations.Winding.Lift
import Lean_Code.Foundations.Shared.Ball

/-! R2. Real arguments on star-shaped sets by the radial variation.
This is used for punctures after cutting along two opposite rays. -/
namespace CFMP7.Winding.Puncture
open Real Ball Set Filter
open scoped unitInterval Topology Classical
noncomputable section

def seg (x y : V3) (t : I) := (1-(t:ℝ)) • x + (t:ℝ) • y

@[simp] theorem seg_zero (x y : V3) : seg x y 0 = x := by simp [seg]
@[simp] theorem seg_one (x y : V3) : seg x y 1 = y := by simp [seg]

def LiftOn (F : V3 → ℂ) (S : Set V3) :=
  ∃ g : V3 → ℝ, ContinuousOn g S ∧ ∀ x ∈ S, (g x : Angle) = ((F x).arg : Angle)

variable {F : V3 → ℂ} {S : Set V3} {p q : V3}

theorem lift_star (hc : ContinuousOn F S) (hn : ∀ x ∈ S, F x ≠ 0)
    (hs : ∀ x ∈ S, ∀ t, seg p x t ∈ S) : LiftOn F S := by
  let H (u : S × I) := F (seg p u.1.val u.2)
  have hh : Continuous H :=
    hc.comp_continuous (f := fun u : S × I => seg p u.1.val u.2)
      (by unfold seg; fun_prop) (fun u => hs _ u.1.property _)
  let g (x : V3) := variation (fun t => F (seg p x t)) + (F p).arg
  refine ⟨g,continuousOn_iff_continuous_restrict.mpr ?_,?_⟩
  · exact (continuous_variation hh (fun u => hn _ (hs _ u.1.property _))).add continuous_const
  intro x hx
  have he := variation_angle (γ := fun t => F (seg p x t))
    (hc.comp_continuous (f := seg p x) (by unfold seg; fun_prop) (hs x hx))
    (fun t => hn _ (hs x hx t))
  simp only [g,Angle.coe_add,he,seg_one,seg_zero,sub_add_cancel]

theorem seg_eq {g h : V3 → ℝ} (hg : ContinuousOn g S) (hh : ContinuousOn h S)
    (he : ∀ x ∈ S, (g x : Angle) = (h x : Angle)) (hp : g p = h p)
    (hs : ∀ t, seg p q t ∈ S) : g q = h q := by
  have hc : Continuous (seg p q) := by unfold seg; fun_prop
  have hu := lifted_swap (hg.comp_continuous hc hs) (hh.comp_continuous hc hs)
    (fun t => he _ (hs t)) 0 (by simpa using hp)
  simpa using congrFun hu 1

def side (p : V3) (b : Bool) (x : V3) :=
  x 0 ≠ p 0 ∨ x 1 ≠ p 1 ∨ (if b then p 2 < x 2 else x 2 < p 2)

def off (p : V3) (x : V3) := x 0 ≠ p 0 ∨ x 1 ≠ p 1

theorem side_cover (p x : V3) : x ≠ p ↔ side p true x ∨ side p false x := by
  simp only [side,if_true,Bool.false_eq_true,if_false]
  constructor
  · contrapose!
    rintro ⟨⟨ha,hb,hc⟩,_,_,hd⟩
    ext i
    fin_cases i
    · exact ha
    · exact hb
    exact le_antisymm hc hd
  rintro h rfl
  simp at h

theorem side_open (p : V3) (b : Bool) : IsOpen {x | side p b x} := by
  have hn (i : Fin 3) : IsOpen {x : V3 | x i ≠ p i} :=
    isOpen_ne_fun (continuous_apply i) continuous_const
  apply (hn 0).union
  apply (hn 1).union
  cases b
  · exact isOpen_lt (continuous_apply 2) continuous_const
  exact isOpen_lt continuous_const (continuous_apply 2)

def apex (p : V3) (i : Fin 3) (a : ℝ) : V3 := p + Pi.single i a

theorem side_seg (p : V3) (b : Bool) {a : ℝ} (ha : if b then 0 < a else a < 0)
    {x : V3} (hx : side p b x) (t : I) : side p b (seg (apex p 2 a) x t) := by
  have ht := t.property.1
  have ht' := t.property.2
  by_cases e : (t:ℝ) = 0
  · have e' : t = 0 := Subtype.ext e
    rw [e',seg_zero]
    right; right
    cases b <;> simp [apex] at ha ⊢ <;> linarith
  have hp := lt_of_le_of_ne ht (Ne.symm e)
  rcases hx with hx|hx|hx
  · left
    simp [seg,apex]
    intro he
    exact hx (sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t:ℝ)*(x 0-p 0) = 0 by linarith only [he])).resolve_left e))
  · right; left
    simp [seg,apex]
    intro he
    exact hx (sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t:ℝ)*(x 1-p 1) = 0 by linarith only [he])).resolve_left e))
  right; right
  cases b <;> simp [apex,seg] at ha hx ⊢ <;> nlinarith

theorem off_seg (p : V3) (a : ℝ) (ha : 0 < a) {x : V3} {i j : Fin 3}
    (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) (hne : i ≠ j) (hx : x j ≠ p j)
    (t : I) : off p (seg (apex p i a) x t) := by
  by_cases e : (t : ℝ) = 0
  · have e' : t = 0 := Subtype.ext e
    rw [e',seg_zero]
    rcases hi with rfl|rfl <;> simp [apex,off,ha.ne']
  have he : seg (apex p i a) x t j ≠ p j := by
    simp [seg,apex,Pi.single_eq_of_ne hne.symm]
    intro he
    exact hx (sub_eq_zero.mp ((mul_eq_zero.mp
      (show (t:ℝ)*(x j-p j) = 0 by linarith only [he])).resolve_left e))
  rcases hj with rfl|rfl
  · exact Or.inl he
  exact Or.inr he

theorem off_equal (hp : ∀ x ∈ S, ∀ y ∈ S, ∀ t, seg x y t ∈ S)
    {a : ℝ} (ha : 0 < a) (h0 : apex p 0 a ∈ S) (h1 : apex p 1 a ∈ S)
    {g h : V3 → ℝ} (hg : ContinuousOn g (S ∩ {x | off p x}))
    (hh : ContinuousOn h (S ∩ {x | off p x}))
    (he : ∀ x ∈ S ∩ {x | off p x}, (g x : Angle) = (h x : Angle))
    (hbase : g (apex p 0 a) = h (apex p 0 a))
    {x : V3} (hx : x ∈ S) (hpx : off p x) : g x = h x := by
  have he1 : g (apex p 1 a) = h (apex p 1 a) :=
    seg_eq hg hh he hbase (fun t => ⟨hp _ h0 _ h1 t,off_seg p a ha (Or.inl rfl)
      (Or.inr rfl) (by decide) (by simp [apex,ha.ne']) t⟩)
  rcases hpx with hx'|hx'
  · exact seg_eq hg hh he he1 (fun t => ⟨hp _ h1 _ hx t,off_seg p a ha (Or.inr rfl)
      (Or.inl rfl) (by decide) hx' t⟩)
  exact seg_eq hg hh he hbase (fun t => ⟨hp _ h0 _ hx t,off_seg p a ha (Or.inl rfl)
    (Or.inr rfl) (by decide) hx' t⟩)

theorem lift_inside (hp : ∀ x ∈ S, ∀ y ∈ S, ∀ t, seg x y t ∈ S)
    {a : ℝ} (ha : 0 < a) (h0 : apex p 0 a ∈ S) (h1 : apex p 1 a ∈ S)
    (hu : apex p 2 a ∈ S) (hd : apex p 2 (-a) ∈ S)
    (hc : ContinuousOn F (S \ {p})) (hn : ∀ x ∈ S \ {p}, F x ≠ 0) :
    LiftOn F (S \ {p}) := by
  let U (b : Bool) := S ∩ {x | side p b x}
  have sub (b : Bool) : U b ⊆ S \ {p} := by
    intro x hx
    refine ⟨hx.1,(side_cover _ _).mpr ?_⟩
    cases b
    · exact Or.inr hx.2
    exact Or.inl hx.2
  obtain ⟨u,hcu,heu⟩ := lift_star (hc.mono (sub true)) (fun _ hx => hn _ (sub _ hx))
    (p := apex p 2 a) (fun x hx t => ⟨hp _ hu x hx.1 t,side_seg p true ha hx.2 t⟩)
  obtain ⟨v,hcv,hev⟩ := lift_star (hc.mono (sub false)) (fun _ hx => hn _ (sub _ hx))
    (p := apex p 2 (-a)) (fun x hx t =>
      ⟨hp _ hd x hx.1 t,side_seg p false (neg_neg_of_pos ha) hx.2 t⟩)
  let O := S ∩ {x | off p x}
  have ho (b : Bool) : O ⊆ U b := by
    rintro x ⟨hx,hh⟩
    exact ⟨hx,by simp only [Set.mem_setOf,off,side] at hh ⊢; tauto⟩
  let z := apex p 0 a
  have hz : z ∈ O := ⟨h0,Or.inl (by simp [z,apex,ha.ne'])⟩
  let w := fun x => v x + (u z - v z)
  have hew (x : V3) (hx : x ∈ U false) : (w x : Angle) = ((F x).arg : Angle) := by
    unfold w
    rw [Angle.coe_add,Angle.coe_sub,heu z (ho _ hz),hev z (ho _ hz),sub_self,add_zero,hev x hx]
  have hcw : ContinuousOn w (U false) := hcv.add continuousOn_const
  have heq {x : V3} (hx : x ∈ U true) (hy : x ∈ U false) : u x = w x := by
    refine off_equal hp ha h0 h1 (hcu.mono (ho _)) (hcw.mono (ho _))
      (fun x h => (heu _ (ho _ h)).trans (hew _ (ho _ h)).symm) (by unfold w; ring) hx.1 ?_
    have h := hx.2
    have k := hy.2
    change side p true x at h
    change side p false x at k
    simp [side] at h k
    unfold off
    grind
  let g (x : V3) := if side p true x then u x else w x
  have agree (b : Bool) (x : V3) (hx : x ∈ U b) :
      g x = (if b then u else w) x := by
    cases b
    · by_cases h : side p true x
      · exact (if_pos h).trans (heq ⟨hx.1,h⟩ hx)
      exact if_neg h
    exact if_pos hx.2
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨b,hb⟩ : ∃ b, x ∈ U b := by
      rcases (side_cover p x).mp hx.2 with hh|hh
      · exact ⟨true,hx.1,hh⟩
      exact ⟨false,hx.1,hh⟩
    have hv : ContinuousOn (if b then u else w) (U b) := by cases b <;> assumption
    have hn' : U b ∈ 𝓝[S \ {p}] x :=
      inter_mem (mem_of_superset self_mem_nhdsWithin Set.diff_subset)
        (mem_nhdsWithin_of_mem_nhds ((side_open p b).mem_nhds hb.2))
    exact ((hv x hb).mono_of_mem_nhdsWithin hn').congr_of_eventuallyEq
      (Filter.mem_of_superset hn' (fun y hy => agree b y hy)) (agree b x hb)
  intro x hx
  rcases (side_cover p x).mp hx.2 with hh|hh
  · rw [show g x = u x from agree true x ⟨hx.1,hh⟩]
    exact heu x ⟨hx.1,hh⟩
  rw [show g x = w x from agree false x ⟨hx.1,hh⟩]
  exact hew x ⟨hx.1,hh⟩

end
end CFMP7.Winding.Puncture
