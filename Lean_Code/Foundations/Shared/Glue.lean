import Lean_Code.Foundations.Geometry.Block
import Lean_Code.Foundations.Combinatorics.Slot


/-! Port of the uncapped portion of CFMP8.Glue. From the actual oriented flags to labelled truncated blocks. -/
noncomputable section
namespace CFMP7.Glue
open Flags

variable {T E : Type} (P : Pairing T)

def chart (i : Fin 4) : Option (Fin 3) → Fin 4
  | none => i
  | some k => vertex (i,k)

def chartEquiv (i : Fin 4) : Option (Fin 3) ≃ Fin 4 :=
  Equiv.ofBijective (chart i) (by
    have inj : ∀ i j k, chart i j = chart i k → j = k := by decide
    have surj : ∀ i j, ∃ k, chart i k = j := by decide
    exact ⟨fun _ _ => inj i _ _, surj i⟩)

def transport (f : Face T) : Equiv.Perm (Fin 4) :=
  (chartEquiv f.2).symm.trans ((Equiv.optionCongr (P.perm f)).trans
    (chartEquiv (P.mate f).2))

theorem transport_chart (f : Face T) (k : Option (Fin 3)) :
    transport P f (chartEquiv f.2 k) =
      chartEquiv (P.mate f).2 (Option.map (P.perm f) k) := by
  simp [transport]

theorem transport_missed (f : Face T) : transport P f f.2 = (P.mate f).2 :=
  transport_chart P f none

theorem transport_vertex (f : Face T) (k : Fin 3) :
    transport P f (vertex (f.2,k)) = vertex ((P.mate f).2,P.perm f k) :=
  transport_chart P f (some k)

theorem transport_inv (f : Face T) : transport P (P.mate f) = (transport P f).symm := by
  apply Equiv.ext
  intro i
  apply (transport P f).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨k, rfl⟩ := (chartEquiv (P.mate f).2).surjective i
  rw [transport_chart, P.twice f, transport_chart]
  cases k with
  | none => rfl
  | some k =>
    have inv := P.inverse (P.mate f) k
    rw [P.twice f] at inv
    simp [inv]

def pairing : CFMP7.Realization.Pairing T where
  mate t i := (P.mate (t,i)).1
  label t i := transport P (t,i)
  reverse t i := by
    change (P.mate ((P.mate (t,i)).1, transport P (t,i) (t,i).2)).1 = _
    rw [transport_missed, Prod.mk.eta, P.twice]
  invLabel t i := by
    change transport P ((P.mate (t,i)).1, transport P (t,i) (t,i).2) = _
    rw [transport_missed, Prod.mk.eta, transport_inv]
  free t i := by
    change (P.mate (t,i)).1 ≠ t ∨ transport P (t,i) (t,i).2 ≠ i
    rw [transport_missed]
    by_contra! h
    exact P.different (t,i) (Prod.ext h.1 h.2)

def index (i j : Fin 4) : Fin 6 :=
  ![![0,0,1,2], ![0,0,3,4], ![1,3,0,5], ![2,4,5,0]] i j

theorem index_symm : ∀ i j, index i j = index j i := by decide
theorem index_vertex : ∀ q : Local,
    index (vertex q) (vertex (turn q)) = slot q := by decide

def lookup (e : Flag T → E) (t : T) (i j : Fin 4) : E :=
  e (mark (t,index i j))

variable {P} {e : Flag T → E} (he : Connected P e)

theorem lookup_symm (e : Flag T → E) (t : T) (i j : Fin 4) :
    lookup e t i j = lookup e t j i := by
  unfold lookup
  rw [index_symm i j]

include he in
theorem lookup_vertex (f : Face T) (k : Fin 3) :
    lookup e f.1 (vertex (f.2,k)) (vertex (f.2,next k)) = e (f,k) := by
  change e (mark (f.1, index (vertex (f.2,k)) (vertex (turn (f.2,k))))) = _
  rw [index_vertex]
  change e (mark (position (f,k))) = _
  rcases mark_position (f,k) with h|h
  · rw [h]
  · rw [h, he.b]

include he in
theorem lookup_across (f : Face T) (k : Fin 3) :
    lookup e f.1 (vertex (f.2,k)) (vertex (f.2,next k)) =
    lookup e (P.mate f).1 (transport P f (vertex (f.2,k)))
      (transport P f (vertex (f.2,next k))) := by
  rw [lookup_vertex he, transport_vertex, transport_vertex, lookup_symm]
  have eq : next (P.perm f (next k)) = P.perm f k := by
    rw [P.reverses, next_prev]
  rw [← eq, lookup_vertex he]
  exact (he.g (f,k)).symm

def edgeMap (he : Connected P e) : CFMP7.Realization.EdgeMap (pairing P) E where
  read := lookup e
  symm := lookup_symm e
  across t i j k ji ki ne := by
    have cover : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
        ∃ w, (b = vertex (a,w) ∧ c = vertex (a,next w)) ∨
          (c = vertex (a,w) ∧ b = vertex (a,next w)) := by decide
    obtain ⟨w, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := cover i j k ji ki ne
    · exact lookup_across he (t,i) w
    · rw [lookup_symm, lookup_symm e ((pairing P).mate t i)]
      exact lookup_across he (t,i) w


open CFMP7.Realization hiding Pairing Face Gram edge Block

theorem compatible (X : E → ℝ) (hp : ∀ i, 1 < X i) :
    Compatible (pairing P) (gramOf (edgeMap he) X hp) := gramOf_compatible _ _ _

theorem marked_length (X : E → ℝ) (hp : ∀ i, 1 < X i) (h : Flag T) :
    let M := gramOf (edgeMap he) X hp h.1.1
    let i := Slot.endVertex h false
    let j := Slot.endVertex h true
    distCosh M (corner M i j) (corner M j i) = X (e h) := by
  exact (common_length (edgeMap he) X hp h.1.1 (Slot.distinct_ends h)).trans
    (congrArg X (lookup_vertex he h.1 h.2))

theorem matched_geometry (X : E → ℝ) (hp : ∀ i, 1 < X i)
    (t : T) (i : Idx) (x y : Realization.Face (gramOf (edgeMap he) X hp t) i) :
    let M := gramOf (edgeMap he) X hp
    let φ := (compatible he X hp t i).faceEquiv
    distCosh (M (P.mate (t,i)).1) (φ x).val (φ y).val =
      distCosh (M t) x.val y.val := face_distCosh (compatible he X hp t i) x y

theorem compact_model [Finite T] (X : E → ℝ) (hp : ∀ i, 1 < X i) :
    CompactSpace (Glued (compatible he X hp)) := glued_compact _

end CFMP7.Glue
