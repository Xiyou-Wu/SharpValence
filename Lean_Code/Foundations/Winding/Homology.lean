import Lean_Code.Foundations.Winding.Cochain
import Lean_Code.Foundations.Winding.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! R1 139–150. Working over ℝ, extending a real angular cochain
requires only a linear statement about boundaries of triangles.
No assertion about the fundamental group of a punctured sphere is needed. -/
namespace CFMP7.Winding
open Ball
noncomputable section

theorem glue_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M N : Submodule ℝ E) (f : E →ₗ[ℝ] ℝ)
    (h : ∀ x ∈ M, x ∈ N → f x = 0) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x ∈ M, g x = f x) ∧ (∀ x ∈ N, g x = 0) := by
  let F : E →ₗ.[ℝ] ℝ := ⟨M, f.comp M.subtype⟩
  let G : E →ₗ.[ℝ] ℝ := ⟨N, 0⟩
  have he (x : F.domain) (y : G.domain) (e : (x : E) = y) : F x = G y :=
    h x x.2 (e.symm ▸ y.2)
  let L := F.sup G he
  obtain ⟨g, hg⟩ := L.toFun.exists_extend
  have hl (x : L.domain) : g x = L x := LinearMap.congr_fun hg x
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    exact (hl ⟨x, (F.left_le_sup G he).1 hx⟩).trans
      ((F.left_le_sup G he).2 (x := ⟨x,hx⟩) rfl).symm
  · intro x hx
    exact (hl ⟨x, (F.right_le_sup G he).1 hx⟩).trans
      ((F.right_le_sup G he).2 (x := ⟨x,hx⟩) rfl).symm

variable {V : Type} {D : Ball.Complex V} {v : Tet V} {n : V → Spec.V4}
abbrev Chains (V : Type) := (V × V) →₀ ℝ
/-- Antisymmetry belongs to the chain representation. A rim edge need not be
contained in a rim triangle after both punctures are deleted. -/
def directed (x y : V) : Chains V := Finsupp.single (x,y) 1 - Finsupp.single (y,x) 1
def triangle (x y z : V) : Chains V := directed x y - (directed x z + directed z y)
def rimChains (D : Ball.Complex V) (v : Tet V) : Submodule ℝ (Chains V) :=
  Submodule.span ℝ {e | ∃ x y, away v x ∧ away v y ∧ rim D x y ∧ e = directed x y}

def boundaries (faces : V → V → V → Prop) (v : Tet V) : Submodule ℝ (Chains V) :=
  Submodule.span ℝ {e | ∃ x y z,
    away v x ∧ away v y ∧ away v z ∧ faces x y z ∧ e = triangle x y z}

/-- Any chain in Y which bounds in X already bounds in Y.
X and Y are full subcomplexes off the two specified vertices. -/
def BoundaryInjection (D : Ball.Complex V) (v : Tet V) :=
  rimChains D v ⊓ boundaries (face D) v ≤ boundaries (outer D) v

def RimSkew (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) :=
  ∀ x y, away v x → away v y → rim D x y → turn (n x) (n y) = -turn (n y) (n x)

def RimClosed (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) :=
  ∀ x y z, away v x → away v y → away v z → outer D x y z →
    turn (n x) (n y) = turn (n x) (n z) + turn (n z) (n y)

theorem cochain_of_injection (hi : BoundaryInjection D v) (hs : RimSkew D v n)
    (hc : RimClosed D v n) :
    Nonempty (Cochain D v n) := by
  let f := Finsupp.linearCombination ℝ (fun xy : V × V => turn (n xy.1) (n xy.2) / 2)
  have hf (x y : V) (hx : away v x) (hy : away v y) (he : rim D x y) :
      f (directed x y) = turn (n x) (n y) := by
    simp [directed, f]
    linarith [hs x y hx hy he]
  have h : boundaries (outer D) v ≤ LinearMap.ker f := by
    refine Submodule.span_le.mpr ?_
    rintro e ⟨x,y,z,hx,hy,hz,hf',rfl⟩
    have hxz : rim D x z := by
      refine ⟨y, ?_⟩
      unfold outer face contains at hf' ⊢
      simp only [and_assoc, and_left_comm, and_comm, ne_comm] at hf' ⊢
      exact hf'
    have hzy : rim D z y := by
      refine ⟨x, ?_⟩
      unfold outer face contains at hf' ⊢
      simp only [and_assoc, and_left_comm, and_comm, ne_comm] at hf' ⊢
      exact hf'
    rw [SetLike.mem_coe, LinearMap.mem_ker, triangle, map_sub, map_add, hf x y hx hy ⟨z,hf'⟩,
      hf x z hx hz hxz, hf z y hz hy hzy, hc _ _ _ hx hy hz hf', sub_self]
  obtain ⟨g, hg, hz⟩ := glue_linear (rimChains D v) (boundaries (face D) v) f
    (fun _ hm hn => LinearMap.mem_ker.mp (h (hi ⟨hm,hn⟩)))
  refine ⟨⟨fun x y => g (directed x y), ?_, ?_⟩⟩
  · intro x y hx hy he
    exact (hg _ (Submodule.subset_span ⟨x,y,hx,hy,he,rfl⟩)).trans (hf x y hx hy he)
  · intro x y z hx hy hz' he
    have hh := hz (triangle x y z) (Submodule.subset_span ⟨x,y,z,hx,hy,hz',he,rfl⟩)
    rw [triangle, map_sub, map_add] at hh
    exact sub_eq_zero.mp hh

/-- Local half-plane tests. The common point can be chosen independently
for each rim edge and each rim triangle, without a global branch of arg. -/
def HalfPlanes (D : Ball.Complex V) (v : Tet V) (n : V → Spec.V4) :=
  (∀ x y, away v x → away v y → rim D x y →
    ∃ r : ℂ, r ≠ 0 ∧ 0 < (r / rayOf (n x)).re ∧ 0 < (r / rayOf (n y)).re) ∧
  ∀ x y z, away v x → away v y → away v z → outer D x y z →
    ∃ r : ℂ, r ≠ 0 ∧ 0 < (r / rayOf (n x)).re ∧
      0 < (r / rayOf (n y)).re ∧ 0 < (r / rayOf (n z)).re

theorem cochain_of_halfPlanes (hi : BoundaryInjection D v) (hp : HalfPlanes D v n) :
    Nonempty (Cochain D v n) := by
  apply cochain_of_injection hi
  · intro x y hx hy he
    obtain ⟨r,hr,h1,h2⟩ := hp.1 x y hx hy he
    rw [short_turn hr h1 h2, short_turn hr h2 h1, neg_sub]
  · intro x y z hx hy hz he
    obtain ⟨r,hr,h1,h2,h3⟩ := hp.2 x y z hx hy hz he
    rw [short_turn hr h1 h2, short_turn hr h1 h3, short_turn hr h3 h2]
    ring

theorem reference_of_halfPlanes [DecidableEq V] {S : Shrink} {f : Split V} {l : List V}
    (hi : BoundaryInjection D v) (hp : HalfPlanes D v n)
    (hb : Refines D v f [v 2, v 3] l) (hf : l.IsChain (rim D))
    (hm : Tracks S (traceAngle n l)) : Nonempty (Reference D v n S) := by
  obtain ⟨ω⟩ := cochain_of_halfPlanes hi hp
  exact ⟨⟨ω,l,f,hb,hf,hm⟩⟩

end
end CFMP7.Winding
