import Lean_Code.Proofs.Local.Cellular
import Lean_Code.Proofs.Family.Automorphism

/-! R2 §12. Recover the actual face partner and all four vertex
labels using a point of the face with pairwise distinct coordinates.
This also handles self-gluings and repeated edge readings. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization
variable {T U : Type} {P : Pairing T} {Q : Pairing U} {A : T → Realization.Gram}
    {B : U → Realization.Gram} {c : Compatible P A} {e : Compatible Q B}
    {f : Glued c → Glued e} {a : T → U} {σ : T → Equiv.Perm Idx}

theorem Cellular.center_map (h : Cellular c e f a σ) (t : T) :
    f (point c t (center _)) = point e (a t) (center _) := by
  obtain ⟨y,hy,he⟩ := h t (center _)
  rw [he,show y = center _ from Subtype.ext hy]

theorem Cellular.inj (h : Cellular c e f a σ) (hf : Function.Injective f) :
    Function.Injective a := by
  intro t u he
  apply center_unique c t u (center _)
  apply hf
  rw [h.center_map,h.center_map,he]

theorem face_injective (G : Realization.Gram) (i : Idx) :
    ∃ x : Face G i, Function.Injective x.val := by
  let v : Vec := ![0,1/4,1/3,5/12]
  have hv : Function.Injective v := by
    intro a b he
    fin_cases a <;> fin_cases b <;> norm_num [v] at *
  let τ : Equiv.Perm Idx := Equiv.swap i 0
  let z : Vec := v ∘ τ
  have hz : z ∈ stdSimplex ℝ Idx := by
    constructor
    · intro a
      change 0 ≤ v (τ a)
      generalize τ a = b
      fin_cases b <;> norm_num [v]
    · change ∑ k, v (τ k) = 1; rw [Equiv.sum_comp τ v]
      norm_num [Idx,v,Fin.sum_univ_succ]
  refine ⟨⟨z,⟨hz.1,hz.2,?_⟩,?_⟩,hv.comp τ.injective⟩
  · intro j
    have hu := Tilt.upper_row G (u := 1) (fun j k ne => (G.off j k ne).le) hz j
    apply hu.trans
    change (1+1) * v (τ j) - 1 ≤ 0
    generalize τ j = b
    fin_cases b <;> norm_num [v]
  · simp [z,τ,v]

theorem seam_fields {u v : Pieces A} (h : Seam c u v) (i : Idx)
    (hi : u.2.val i = 0) (inj : Function.Injective u.2.val) :
    v.1 = P.mate u.1 i ∧ ∀ j, v.2.val (P.label u.1 i j) = u.2.val j := by
  cases h with
  | face t l x =>
    have eq : i = l := inj (hi.trans x.property.2.symm)
    subst l
    exact ⟨rfl,fun _ => move_at _ _ _⟩

theorem Cellular.pair (h : Cellular c e f a σ) (hf : Function.Injective f) (t : T) (i : Idx) :
    a (P.mate t i) = Q.mate (a t) (σ t i) ∧
    ∀ j, σ (P.mate t i) (P.label t i j) = Q.label (a t) (σ t i) (σ t j) := by
  obtain ⟨x,hx⟩ := face_injective (A t) i
  let x₁ : Piece (A t) := ⟨_,x.property.1⟩
  let x₂ : Piece (A (P.mate t i)) := ⟨_,((c t i).faceEquiv x).property.1⟩
  obtain ⟨u,hu,eu⟩ := h t x₁
  obtain ⟨v,hv,ev⟩ := h (P.mate t i) x₂
  let b : Pieces B := ⟨a t,u⟩
  let d : Pieces B := ⟨a (P.mate t i),v⟩
  have iu : Function.Injective u.val := by
    rw [hu]
    exact hx.comp (σ t).symm.injective
  have iv : Function.Injective v.val := by
    rw [hv]
    exact (hx.comp (P.label t i).symm.injective).comp (σ _).symm.injective
  have ub (j) : b.2.val (σ t j) = x.val j := (congrFun hu _).trans (move_at _ _ _)
  have vd (j) : d.2.val (σ (P.mate t i) (P.label t i j)) = x.val j :=
    (congrFun hv _).trans ((move_at _ _ _).trans (move_at _ _ _))
  have eq : Quot.mk (Seam e) b = Quot.mk (Seam e) d :=
    eu.symm.trans ((congrArg f (glued_pair c t i x)).trans ev)
  have reg : regular b := fun _ _ h₁ h₂ => iu (h₁.trans h₂.symm)
  rcases (regular_fiber e reg).mp eq with rfl'|hseam
  · have ne := h.inj hf (show a (P.mate t i) = a t from congrArg Sigma.fst rfl'.symm)
    have ev' : d.2.val = b.2.val := congrArg (fun w : Pieces B => w.2.val) rfl'.symm
    have q := vd i
    rw [ev',ne] at q
    exact ((P.free t i).resolve_left (not_not.mpr ne)
      ((σ t).injective (iu (q.trans (ub i).symm)))).elim
  obtain ⟨eq',hh⟩ := seam_fields hseam _ ((ub i).trans x.property.2) iu
  refine ⟨eq',fun j => iv ?_⟩
  exact (vd j).trans (((hh (σ t j)).trans (ub j)).symm)

theorem isometry_iso {n : ℕ} [NeZero n] {w v : Family.Word n}
    {A B : Family.Tet n → Realization.Gram}
    {c : Compatible (Family.pairing w) A} {e : Compatible (Family.pairing v) B}
    {d : MetricSpace (Glued c)} {d' : MetricSpace (Glued e)}
    (M : Model c d) (N : Model e d')
    (f : Glued c ≃ₜ Glued e) (hf : MetricMatch d d' f) :
    ∃ F : Family.Iso w v, Cellular c e f F.f F.σ := by
  obtain ⟨a,σ,h⟩ := cellular M N f hf
  let g := Equiv.ofBijective a ⟨h.inj f.injective,Finite.surjective_of_injective (h.inj f.injective)⟩
  exact ⟨⟨g,σ,fun t i => (h.pair f.injective t i).1,fun t i => (h.pair f.injective t i).2⟩,h⟩

end CFMPA.Kojima
