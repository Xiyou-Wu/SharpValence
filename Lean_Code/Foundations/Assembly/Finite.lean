import Lean_Code.Foundations.Shared.Paths
import Lean_Code.Foundations.Winding.Cross
import Lean_Code.Foundations.Geometry.Bounds

noncomputable section
namespace CFMP7.Ball
open Real Annulus
variable {V : Type} [DecidableEq V] {D : Complex V} {t : Tet V} {p : V → V3} {R : Frames}

/-- The real lift at the ideal end and the changes from the ideal end.
The winding integers and their sum are *derived*. -/
def WindData (D : Complex V) (t : Tet V) (p : V → V3) (R : Frames) :=
  ∃ (C : Fin 3 → ℂ) (Δ Φ : Fin 3 → Bool → ℝ),
    C 0 * C 1 * C 2 = -1 ∧ C 0 * C 1 = C 0 - 1 ∧ (∀ i, 0 ≤ (C i).im) ∧
    Δ 0 false + Δ 1 false + Δ 2 false = -π ∧ (∀ i, Δ i true = Δ i false) ∧
    (∀ i, (Δ i false : Angle) = ((C i).arg : Angle)) ∧
    (∀ i, ¬Inside D t i → Δ i false = (C i).arg) ∧
    (∀ i, Inside D t i → ∀ b, Φ i b ∈ Set.Icc 0 π) ∧
    ∀ i, Inside D t i → ∀ b γ, Final D t i b γ →
      L t p R i b γ - Φ i b = Δ i b - (C i).arg

theorem long_of_wind (h : WindData D t p R) :
    ∃ i, Inside D t i ∧ ∀ b γ, Final D t i b γ → π ≤ |L t p R i b γ| := by
  obtain ⟨C,Δ,Φ,hc,h01,hi,hs,he,ha,hb,hp,hl⟩ := h
  obtain ⟨N,hn,hN⟩ := Winding.ideal_integers C Δ hc h01 hi hs he ha
  have zero : ∀ i, ¬Inside D t i → N i = 0 := by
    intro i hi'
    have hz : (2 * π) * (N i : ℝ) = 0 := by linarith only [hN i false, hb i hi']
    exact_mod_cast (mul_eq_zero.mp hz).resolve_left (by positivity)
  obtain ⟨i,hi',_,hall⟩ := Winding.long_axis (Inside D t) N Φ (Final D t)
    (L t p R) hn zero hp (fun i hh b γ hf => by linarith only [hN i b, hl i hh b γ hf])
  exact ⟨i,hi',hall⟩

def width (p : V → V3) (R : Frames) (a : Pair) (x : V) :=
  let n := transformed p R a x
  let r := √(n 1 ^ 2 + n 2 ^ 2)
  log ((r+1)/(r-1))

/-- The area and per-occurrence inequalities have to hold on the same disks. -/
def Measured (D : Complex V) (t : Tet V) (p : V → V3) (R : Frames) (a : Pair)
    (f : Split V) : Prop :=
  let v := axes t a
  let d := width p R a
  let u := d (v 2)
  let w := d (v 3)
  ∃ (H : ℝ) (gap : Fin 4 → ℝ), 0 < H ∧ cosh H = X p (v 0) (v 1) ∧
    (∑ k, gap k) = 2*H-u-w ∧ (∀ k, active D v k = false → gap k = 0) ∧
    packed (inserted f) d (d ∘ f.x) (d ∘ f.y) H u w ∧
    ∀ k, 0 < f.w k →
      required H u w gap |L t p R a.1 a.2 ⟨f,k⟩| (f.tag k) ≤
        initial (d ∘ f.x) (d ∘ f.y) (f.tag k) +
        ∑ i ∈ inserted f, ((f.mid k).count i : ℝ)*d i

theorem short_of_measured {a : Pair} {f : Split V}
    (hv : Valid D (axes t a) f) (hb : Flow.Budget (inserted f) (μ f))
    (hm : Measured D t p R a f) :
    ∃ k, Final D t a.1 a.2 ⟨f,k⟩ ∧ |L t p R a.1 a.2 ⟨f,k⟩| < π-1/200 := by
  obtain ⟨_,_,_,_,hg,hz,hp,hs⟩ := hm
  obtain ⟨k,hw,ht,hk⟩ := short_path (L := fun k => L t p R a.1 a.2 ⟨f,k⟩)
    (fun k => (hv.pos k).le) hv.mass hg hz hs hp hb
  exact ⟨k, ⟨hv,hw,ht⟩,hk⟩

def Routing (D : Complex V) (t : Tet V) : Prop :=
  ∀ a : Pair, Inside D t a.1 → ∃ f : Split V, Valid D (axes t a) f ∧ Paid f

def Projection (D : Complex V) (t : Tet V) (p : V → V3) (R : Frames) : Prop :=
  ∀ a : Pair, Inside D t a.1 → ∀ f, Valid D (axes t a) f → Measured D t p R a f

theorem short_axis (hr : Routing D t) (hd : Projection D t p R)
    (a : Pair) (hi : Inside D t a.1) :
    ∃ γ, Final D t a.1 a.2 γ ∧ |L t p R a.1 a.2 γ| < π-1/200 := by
  obtain ⟨f,hv,hb⟩ := hr a hi
  obtain ⟨k,hk,h⟩ := short_of_measured hv (paid_budget hb) (hd a hi f hv)
  exact ⟨⟨f,k⟩,hk,h⟩

theorem positive_of_wind_route_projection (hw : A p t ≤ 0 → WindData D t p R)
    (hr : Routing D t) (hd : Projection D t p R) : 0 < A p t := by
  by_contra! h
  obtain ⟨i,hi,hall⟩ := long_of_wind (hw h)
  obtain ⟨γ,hf,hs⟩ := short_axis hr hd (i,false) hi
  linarith only [hall false γ hf, hs]

def LocalInputs (D : Complex V) (p : V → V3) (t : Tet V) : Prop :=
  ∃ R : Frames, Concentric D t p R ∧
    (A p t ≤ 0 → WindData D t p R) ∧ Routing D t ∧ Projection D t p R

def FiniteInputs : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Complex V), Qualified D →
    ∀ p : V → V3, Representative D p → ∀ t ∈ D.blocks, LocalInputs D p t

theorem finite_ball_of_inputs (hpack : Packing) (h : FiniteInputs)
    [Fintype V] (D : Complex V) (hq : Qualified D) :
    ∃ p, Representative D p ∧ ∀ t ∈ D.blocks, 0 < A p t := by
  obtain ⟨p,hp⟩ := hpack V D hq
  refine ⟨p,hp,fun t ht => ?_⟩
  obtain ⟨_,_,hw,hr,hd⟩ := h V D hq p hp t ht
  exact positive_of_wind_route_projection hw hr hd

end CFMP7.Ball
