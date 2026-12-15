import Lean_Code.Foundations.Winding.Cochain
import Lean_Code.Foundations.Assembly.Finite

/-! R1 Lemma 1 in the actual finite-ball interfaces. -/
namespace CFMP7.Winding
open Ball Real

variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {t : Tet V}
    {p : V → V3} {R : Frames}

omit [DecidableEq V] in
theorem axes_inj (ht : Function.Injective t) (a : Pair) : Function.Injective (axes t a) := by
  let src : Fin 4 → Fin 4 := id
  have he (a : Pair) : axes t a = t ∘ axes src a := by
    rcases a with ⟨i,b⟩
    funext j
    fin_cases i <;> cases b <;> fin_cases j <;> rfl
  have h : ∀ a : Pair, ∀ i j : Fin 4, axes src a i = axes src a j → i = j := by
    unfold src
    decide
  rw [he]
  exact ht.comp (fun i j => h a i j)

/-- Remaining geometric witnesses. A single boundary arc per order replaces
an independent homotopy assumption for every positive-weight route. -/
structure BallMovie (D : Ball.Complex V) (t : Tet V) (p : V → V3) (R : Frames) where
  ideal : IdealMovie
  chart : Fin 3 → Bool → Shrink
  matchIdeal : ∀ i b, (fun s => (chart i b).ray (1,s)) = fun s => ideal.path i b (1,s)
  boundary : ∀ i, ¬Inside D t i → ∃ b, (chart i b).collapses
  reference : ∀ i, Inside D t i → ∀ b,
    Reference D (axes t (i,b)) (transformed p R (i,b)) (chart i b)

def BallMovie.toData (M : BallMovie D t p R) (ht : t ∈ D.blocks) :
    WindingData (Inside D t) (Final D t) (L t p R) where
  ideal := M.ideal
  chart := M.chart
  matchIdeal := M.matchIdeal
  boundary := M.boundary
  track i hi b γ hf := (M.reference i hi b).all (axes_inj (D.simple _ ht) _) hf.1 γ.2 hf.2.2

theorem toWindData (W : WindingData (Inside D t) (Final D t) (L t p R)) :
    Ball.WindData D t p R := by
  let M := W.ideal
  refine ⟨fun i => M.ratio i 1, fun i b => M.delta i b 1, fun i b => (W.chart i b).phi 0,
    M.product 1, M.adjacent, M.upper, M.sum 1, fun i => congr_fun (M.swap i) 1,
    fun i => M.angle i false 1, ?_, fun i _ b => (W.chart i b).phi_range 0, ?_⟩
  · intro i hi
    obtain ⟨N,_,hn⟩ := M.winding
    obtain ⟨b,hb⟩ := W.boundary i hi
    have hr : (M.ratio i 1).arg ∈ Set.Icc 0 π :=
      ⟨Complex.arg_nonneg_iff.mpr (M.upper i), Complex.arg_le_pi _⟩
    have e := (W.chart i b).propagate (N := N i) hr (by rw [W.matchIdeal]; exact hn i b) 0
    dsimp only
    rw [hn, (W.chart i b).collapse_zero hb e, Int.cast_zero, mul_zero, add_zero]
  · intro i hi b γ hf
    obtain ⟨N,_,hn⟩ := M.winding
    have hr : (M.ratio i 1).arg ∈ Set.Icc 0 π :=
      ⟨Complex.arg_nonneg_iff.mpr (M.upper i), Complex.arg_le_pi _⟩
    have e := (W.chart i b).propagate (N := N i) hr (by rw [W.matchIdeal]; exact hn i b) 0
    dsimp only
    rw [(W.track i hi b γ hf).eq_lift, e, hn]
    ring

theorem BallMovie.wind (M : BallMovie D t p R) (ht : t ∈ D.blocks) : Ball.WindData D t p R :=
  toWindData (M.toData ht)

theorem positive_of_movie (ht : t ∈ D.blocks)
    (movie : A p t ≤ 0 → Nonempty (BallMovie D t p R))
    (hr : Routing D t) (hd : Projection D t p R) : 0 < A p t :=
  positive_of_wind_route_projection (fun h => (movie h).some.wind ht) hr hd

end CFMP7.Winding
