import Lean_Code.Proofs.Cover.WallPanel

/-! R2. Independent lifts of the competing decomposition. Each cut
triangle has a unique wall. The two lifts of a paired hexagon differ
by a single deck isometry, agreeing on all three marked walls. -/
noncomputable section
namespace CFMPA.Family.Weak.Model
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima
open scoped Classical
variable {T U : Type} {P : Pairing T} {A : T → Realization.Gram}
  {c : Compatible P A} {d : MetricSpace (Glued c)} (M : CFMPA.Family.Weak.Model c d)
open Kernel

def onFace {i : Idx} (x : Face standard i) : Piece standard := ⟨x.val,x.property.1⟩

local instance (i : Idx) : TopologicalSpace (Face standard i) := inferInstanceAs (TopologicalSpace ↥(side i))

theorem face_cont {i : Idx} : Continuous (onFace (i:=i)) :=
  continuous_subtype_val.subtype_mk _

variable (Q : Pairing U) (e : FixedCore Q ≃ₜ Glued c)
  (hb : MapsTo e (Spec.boundary (standard_compatible Q)) (Spec.boundary c))
  (F : U → Piece standard → wallRegion M.n)
  (hF : ∀ u, Continuous (F u))
  (hp : ∀ u x, M.π (F u x) = e (point (standard_compatible Q) u x))

include hb hF hp in
theorem wall_label (u : U) (i : Idx) :
    ∃! k, ∀ x : Piece standard, row standard x.val i = 0 →
      lorentz (vec (F u x)) (M.n k) = 0 := by
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 4, ∃ j : Fin 4, i ≠ j) i
  obtain ⟨x,hx,_⟩ := corner j i hj
  letI : ConnectedSpace ↥(panel i) :=
    isConnected_iff_connectedSpace.mp (convex_panel i |>.isConnected ⟨x,hx⟩)
  let p : ↥(panel i) → Piece standard := fun y => ⟨y.val,y.property.1⟩
  have hc : Continuous p := continuous_subtype_val.subtype_mk _
  obtain ⟨k,hk,unique⟩ := M.unique_panel (F u ∘ p) ((hF u).comp hc)
    (fun y => by rw [Function.comp_apply,hp]; exact hb ⟨u,p y,i,y.property.2,rfl⟩)
  exact ⟨k,fun y hy => hk ⟨y.val,y.property,hy⟩,
    fun k' h => unique k' (fun y => h _ y.property.2)⟩

include hF hp in
theorem across_deck (u : U) (i : Idx) :
    ∃ g : wallRegion M.n ≃ₜ wallRegion M.n, (∀ x, M.π (g x) = M.π x) ∧
      ∀ x : Face standard i, g (F u (onFace x)) =
        F (Q.mate u i) (onFace (((standard_compatible Q) u i).faceEquiv x)) := by
  let f : Face standard i → wallRegion M.n := F u ∘ onFace
  let k := onFace ∘ ((standard_compatible Q) u i).faceEquiv
  let f' := F (Q.mate u i) ∘ k
  have hc : Continuous k := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun j => (continuous_apply ((Q.label u i).symm j)).comp continuous_subtype_val
  have he (x) : M.π (f x) = M.π (f' x) := by
    unfold f f' k
    simp only [Function.comp_apply,hp]
    exact congrArg e (glued_pair (standard_compatible Q) u i x)
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i) i
  obtain ⟨x,_,hx⟩ := corner i j hj
  let z : Face standard i := ⟨x,hx⟩
  obtain ⟨g,hg,h⟩ := M.deck_homeo _ _ (he z)
  letI : PreconnectedSpace (Face standard i) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_side i).isPreconnected
  refine ⟨g,h,?_⟩
  exact congrFun (M.proj.cover.eq_of_comp_eq
    (g.continuous.comp ((hF u).comp face_cont)) ((hF _).comp hc)
    (funext fun y => (h (f y)).trans (he y)) z hg)

include hb in
theorem lifts :
    ∃ (F : U → Piece standard → wallRegion M.n) (L : U → Idx → M.I),
      (∀ u, Continuous (F u)) ∧ (∀ u x, M.π (F u x) = e (point (standard_compatible Q) u x)) ∧
      (∀ u i (x : Piece standard), row standard x.val i = 0 →
        lorentz (F u x).val.val (M.n (L u i)) = 0) ∧
      (∀ u i, ∃ d : V4 ≃ₗ[ℝ] V4, (∀ a b, lorentz (d a) (d b) = lorentz a b) ∧
        (∀ j, j ≠ i → d (M.n (L u j)) = M.n (L (Q.mate u i) (Q.label u i j))) ∧
        (∀ x : Face standard i, d (F u (onFace x)).val.val =
          (F (Q.mate u i) (onFace (((standard_compatible Q) u i).faceEquiv x))).val.val) ∧
        (∀ p q : wallRegion M.n, d p.val.val = q.val.val → M.π p = M.π q)) := by
  choose F hF hp using M.lift_block Q e
  choose L hL using fun u i => (M.wall_label Q e hb F hF hp u i).exists
  refine ⟨F,L,hF,hp,hL,fun u i => ?_⟩
  obtain ⟨g,hg,he⟩ := M.across_deck Q e F hF hp u i
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 4, ∃ j : Fin 4, j ≠ i) i
  obtain ⟨x,_,hx⟩ := corner i j hj
  obtain ⟨d,hd,hdg,hwall⟩ := M.deck_extension g hg (F u ⟨x,hx.1⟩)
  refine ⟨d,hd,?_,fun a => (hdg _).trans (congrArg vec (he a)),?_⟩
  · intro j ne
    obtain ⟨v,hv,hv'⟩ := corner i j ne
    let a : Face standard i := ⟨v,hv'⟩
    let b := ((standard_compatible Q) u i).faceEquiv a
    obtain ⟨k,hk⟩ := hwall (L u j)
    have h1 : lorentz (vec (g (F u (onFace a)))) (M.n k) = 0 := by
      rw [hk,← hdg,hd]
      exact hL _ _ _ hv.2
    rw [he a] at h1
    have h2 := hL (Q.mate u i) (Q.label u i j) (onFace b)
      ((((standard_compatible Q) u i).row_move a.property.2 ne).trans hv.2)
    have eq : k = L (Q.mate u i) (Q.label u i j) :=
      by_contra fun neq => (M.hn.strict neq h1).ne h2
    exact hk.symm.trans (congrArg M.n eq)
  intro p q eq
  have h : g p = q := Subtype.ext (Subtype.ext ((hdg p).symm.trans eq))
  exact (hg p).symm.trans (congrArg M.π h)

end CFMPA.Family.Weak.Model
