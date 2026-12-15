import Lean_Code.Foundations.Winding.Trace
import Lean_Code.Foundations.Shared.Paths

/-! R1 122–155, 245–251. An additive alternative to π₁-injectivity. A real 1-cocycle
on the full subcomplex away from the first two vertices, extending the boundary turns,
suffices. The path is never required to be simple. -/
namespace CFMP7.Winding
open Ball
noncomputable section
variable {V : Type} [DecidableEq V] {D : Ball.Complex V} {v : Tet V}
    {n : V → Spec.V4} {f : Split V}

def away (v : Tet V) (x : V) := x ≠ v 0 ∧ x ≠ v 1
def walk (ω : V → V → ℝ) (l : List V) := ((l.zip l.tail).map fun e => ω e.1 e.2).sum

omit [DecidableEq V] in
theorem walk_cons (ω : V → V → ℝ) (x y : V) (ys : List V) :
    walk ω (x :: y :: ys) = ω x y + walk ω (y :: ys) := by simp [walk]

omit [DecidableEq V] in
theorem walk_insert {ω : V → V → ℝ} {x y z : V}
    (h : ω x y = ω x z + ω z y) (l r : List V) :
    walk ω (l ++ x :: z :: y :: r) = walk ω (l ++ x :: y :: r) := by
  induction l with
  | nil => simp only [List.nil_append, walk_cons, h, add_assoc]
  | cons a l ih =>
    cases l with
    | nil => simp only [List.cons_append, List.nil_append, walk_cons, h, add_assoc]
    | cons b l => simp only [List.cons_append, walk_cons] at ih ⊢; rw [ih]

/-- Every rim step between the undeleted vertices has its actual signed center turn.
The triangle identity is imposed only on the full subcomplex, not across a puncture. -/
structure Cochain (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) where
  val : V → V → ℝ
  onRim : ∀ x y, away v x → away v y → rim D x y → val x y = turn (n x) (n y)
  onFace : ∀ x y z, away v x → away v y → away v z → face D x y z →
    val x y = val x z + val z y

namespace Cochain
variable (ω : Cochain D v n)

theorem refine_walk {l r : List V} (h : Refines D v f l r) (ha : ∀ x ∈ l, away v x) :
    (∀ x ∈ r, away v x) ∧ walk ω.val r = walk ω.val l := by
  induction h with
  | refl => exact ⟨ha,rfl⟩
  | @step a b x y z _ _ tri fresh _ ih =>
    have hz : away v z :=
      ⟨fun h => fresh ⟨0,h.symm⟩, fun h => fresh ⟨1,h.symm⟩⟩
    have hc := ω.onFace x y z (ih.1 x (by simp)) (ih.1 y (by simp)) hz tri
    refine ⟨?_, (walk_insert hc a b).trans ih.2⟩
    intro w hw
    by_cases hwz : w = z
    · exact hwz.symm ▸ hz
    · exact ih.1 w (by simpa [hwz] using hw)

omit [DecidableEq V] in
theorem frozen {l : List V} (hr : l.IsChain (rim D)) (ha : ∀ x ∈ l, away v x) :
    walk ω.val l = traceAngle n l := by
  change walk _ _ = walk (fun x y => turn (n x) (n y)) _
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y ys =>
      rw [List.isChain_cons_cons] at hr
      rw [walk_cons, walk_cons, ω.onRim x y (ha x (by simp)) (ha y (by simp)) hr.1,
        ih hr.2 (fun z hz => ha z (List.mem_cons_of_mem _ hz))]

theorem angular (hv : Valid D v f) (hin : Function.Injective v) (k : Fin f.n)
    (hj : ∃ j, f.tag k = .inr (.inl j)) :
    traceAngle n (route v (f.tag k) (f.mid k)) = ω.val (v 2) (v 3) := by
  obtain ⟨j,hj⟩ := hj
  have hx : away v (v 2) := ⟨hin.ne (by decide), hin.ne (by decide)⟩
  have hy : away v (v 3) := ⟨hin.ne (by decide), hin.ne (by decide)⟩
  have hfree := hv.free (f.y j) (by simp [old])
  have hz : away v (f.y j) :=
    ⟨fun h => hfree ⟨0,h.symm⟩, fun h => hfree ⟨1,h.symm⟩⟩
  have h0 : ∀ x ∈ route v (f.tag k) (seed f (f.tag k)), away v x := by
    rw [hj]
    simp [route, seed, ends, hx, hy, hz]
  obtain ⟨ha, he⟩ := ω.refine_walk (hv.built k) h0
  rw [← ω.frozen (hv.frozen k) ha, he, hj, ω.onFace _ _ _ hx hy hz (hv.sy j)]
  simp [route, seed, ends, walk]
end Cochain

/-- Only one boundary path per order needs a homotopy to the ideal movie.
Every final branch follows from the same boundary cocycle. -/
structure Reference (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) (S : Shrink) where
  cocycle : Cochain D v n
  arc : List V
  seed : Split V
  built : Refines D v seed [v 2, v 3] arc
  frozen : arc.IsChain (rim D)
  marked : Tracks S (traceAngle n arc)

theorem Reference.all {S : Shrink} (r : Reference D v n S)
    (hin : Function.Injective v) (hv : Valid D v f) (k : Fin f.n)
    (hj : ∃ j, f.tag k = .inr (.inl j)) :
    Tracks S (traceAngle n (route v (f.tag k) (f.mid k))) := by
  have hx : away v (v 2) := ⟨hin.ne (by decide), hin.ne (by decide)⟩
  have hy : away v (v 3) := ⟨hin.ne (by decide), hin.ne (by decide)⟩
  obtain ⟨ha, he⟩ := r.cocycle.refine_walk r.built (by simp [hx, hy])
  have h := r.marked
  rw [← r.cocycle.frozen r.frozen ha, he] at h
  rw [r.cocycle.angular hv hin k hj]
  simpa [walk] using h

end
end CFMP7.Winding
