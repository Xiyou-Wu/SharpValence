import Lean_Code.Foundations.Flow.SevenBound
import Lean_Code.Foundations.Combinatorics.InnerLink

/-! Any unresolved single-axis obstruction must survive at least two
    layers. It suffices to split a longest edge. -/
noncomputable section
namespace CFMP7.Flow
open Ball Annulus Real Winding Assembly Finset

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {p : V → V3} {x y : V}

def Bare (D : Ball.Complex V) (x y : V) := inner D x y ∧ ¬Three D x y

def Nested (D : Ball.Complex V) (x y : V) : Prop :=
  Bare D x y ∧ ∀ a : Fin 7 → V, Function.Injective a → (∀ i, face D x y (a i)) →
    ∃ i, Bare D x (a i) ∨ Bare D y (a i)

def Longest (D : Ball.Complex V) (p : V → V3) (x y : V) :=
  ∀ u v, inner D u v → X p u v ≤ X p x y

def SingleCritical (D : Ball.Complex V) (p : V → V3) : Prop :=
  ∀ x y, Nested D x y → Longest D p x y → SingleRoutes D x y

omit [DecidableEq V] in
theorem nested_of_big (hp : Representative D p) (hi : inner D x y) (h : 51/2 ≤ X p x y) :
    Nested D x y := by
  refine ⟨⟨hi,fun hh => by linarith only [h,hh.bound hp]⟩,?_⟩
  intro a inj fa
  by_contra! hn
  have bd (u z : V) (ne : u ≠ z) (t : Tet V) (ht : t ∈ D.blocks) (hz : contains t u z)
      (hs : ¬ Bare D u z) : X p u z ∈ Set.Icc (1:ℝ) 7 := by
    refine ⟨X_ge hp ne,?_⟩
    by_cases hr : rim D u z
    · have h1 := hp.2.1 u z ne
      rw [if_pos hr] at h1
      linarith
    have hc : Three D u z := by
      by_contra hh
      exact hs ⟨⟨ne,⟨t,ht,hz⟩,hr⟩,hh⟩
    exact hc.bound hp
  apply h.not_gt
  refine SevenCode.bound hp a inj ?_ ?_
  · intro i
    obtain ⟨_,ne,_,t,ht,⟨hx,_⟩,hz⟩ := fa i
    exact bd _ _ ne t ht ⟨hx,hz⟩ (hn i).1
  intro i
  obtain ⟨_,_,ne,t,ht,⟨_,hy⟩,hz⟩ := fa i
  exact bd _ _ ne t ht ⟨hy,hz⟩ (hn i).2

omit [DecidableEq V] in
theorem longest_exists [Fintype V] (hi : inner D x y) :
    ∃ u v, inner D u v ∧ Longest D p u v := by
  classical
  let S := univ.filter (fun z : V × V => inner D z.1 z.2)
  have hh : S.Nonempty := ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨z,hz,hmax⟩ := S.exists_max_image (fun z => X p z.1 z.2) hh
  exact ⟨z.1,z.2,(mem_filter.mp hz).2,fun u v huv => hmax (u,v) (mem_filter.mpr ⟨mem_univ _,huv⟩)⟩

private theorem cosh_reflect {x y : ℝ} (hy : 0 ≤ y) (h : cosh x ≤ cosh y) :
    x ≤ y := by
  by_contra! hx
  have hm := Real.exp_lt_exp.mpr hx
  have hu : 1 ≤ exp y := by simpa using Real.exp_le_exp.mpr hy
  have ht : 1 < exp x * exp y := by nlinarith
  have hh : exp x + (exp x)⁻¹ ≤ exp y + (exp y)⁻¹ := by
    rw [cosh_eq,cosh_eq,exp_neg,exp_neg] at h
    linarith
  have h1 := exp_pos x
  have h2 := exp_pos y
  field_simp at hh
  linarith only [hh,mul_pos (sub_pos.mpr hm) (sub_pos.mpr ht)]

theorem critical_length [Fintype V] (hp : Representative D p) (single : SingleCritical D p)
    (hi : inner D x y) :
    ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4 := by
  obtain ⟨u,v,hv,hm⟩ := longest_exists (p := p) hi
  let t : Tet V := ![u,v,u,v]
  obtain ⟨_,C,hx⟩ := single_chart hp t hv
  have hh : ∃ K, 0 ≤ K ∧ cosh K = X p u v ∧ K ≤ 532/135 ∧ K < 4 := by
    by_cases h : 51/2 ≤ X p u v
    · exact upper_of_single (SingleRoutes.project (v := t)
        (single u v (nested_of_big hp hv h) hm) hv.1 C hx)
    have hu := SevenCode.length (hx.trans_lt (lt_of_not_ge h))
    exact ⟨C.H,C.pos.le,hx,hu,by linarith⟩
  obtain ⟨K,hK,hx',hu,h4⟩ := hh
  obtain ⟨_,C',he⟩ := single_chart hp ![x,y,x,y] hi
  have hle := cosh_reflect hK (he.trans_le ((hm x y hi).trans_eq hx'.symm))
  exact ⟨C'.H,C'.pos.le,he,hle.trans hu,hle.trans_lt h4⟩
theorem critical_control [Fintype V] (movie : Movies) (q : Qualified D)
    (hp : Representative D p) (single : SingleCritical D p) (double : DoubleExceptions D) :
    Ball.Controlled D p := by
  have lengths (x y : V) (hi : inner D x y) :
      ∃ H, 0 ≤ H ∧ cosh H = X p x y ∧ H ≤ 532/135 ∧ H < 4 := by
    exact critical_length hp single hi
  refine ⟨hp,?_,lengths⟩
  intro t ht
  obtain ⟨R,hc⟩ := frames_exist V D q p hp t ht
  have H (a : Pair) (hi : Inside D t a.1) :
      angleAt p (axes t a) < π-1/200 ∧ Brief D (axes t a) (transformed p R a) := by
    obtain ⟨C,hx⟩ := diskCharts V D q p hp t ht R hc a hi
    by_cases h : Direct D (axes t a)
    · exact Direct.bound ht hp hc a hi C hx h
    exact ShortOrRun.bound ht hp hc a hi C hx (.inr (double t ht a hi h))
  refine ⟨positive_of_brief (movie V D q p hp t ht R hc) (fun i hi => (H (i,false) hi).2),
    bound_of_angle hp ht ?_ (fun a hi => (H a hi).1.le)⟩
  intro x y hi
  obtain ⟨l,h0,hx,_,h4⟩ := lengths x y hi
  rw [← hx]
  exact (Gram.cosh_upper h0 h4.le).le

end CFMP7.Flow

namespace CFMP7.Assembly.Lifts
open Flow Spec
open scoped Classical
variable {T U E Γ : Type} [Fintype T] {P : Realization.Pairing T} (m : Lifts P U E Γ)

theorem limit_of_critical [Countable E] (h7 : Seven P) (s : m.Exhaustion)
    (hs : m.Sectors s) (pack : Ball.Packing) (movie : Movies)
    (single : ∀ n i (p : (s.level n i).Rep), SingleCritical (s.level n i).ball p.val)
    (double : ∀ n i, DoubleExceptions (s.level n i).ball) : ∃ l, m.LimitData l := by
  refine m.limit_of_control h7 s ?_ hs
  intro n i
  letI := (s.level n i).finite
  obtain ⟨p,hp⟩ := pack _ _ (s.level n i).ok
  exact ⟨⟨p,hp⟩,critical_control movie (s.level n i).ok hp (single n i ⟨p,hp⟩) (double n i)⟩

end CFMP7.Assembly.Lifts
