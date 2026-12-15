import Lean_Code.Interfaces.BranchAxis

/-! Any local section over a punctured neighbourhood determines a single
sheet on the part contributed by each local edge. The domains include
relative open faces. They are preconnected by convexity. -/
noncomputable section
namespace CFMPA.Review.Branch
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.TopOrient Topology Equiv Set
open CFMPA.Cover CFMPA.Review.Germs
open scoped Classical
variable {T : Type} (P : Pairing T)

def sector (x : Model) (r : ℝ) : Set Model :=
  {p | p.val ∈ Spec.Orientation.regular} ∩ Metric.ball x r

theorem sector_preconnected (x : Model) (r : ℝ) : IsPreconnected (sector x r) := by
  have E : IsInducing (Subtype.val : Model → Vec) := ⟨rfl⟩
  apply E.isPreconnected_image.mp
  have eq : Subtype.val '' (sector x r) = Spec.Orientation.regular ∩ Metric.ball x.val r := by
    ext y
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨hp.1,hp.2⟩
    · intro hy
      exact ⟨⟨y,hy.1.1⟩,⟨hy.1,hy.2⟩,rfl⟩
  rw [eq]
  exact (Spec.Orientation.convex_regular.inter (convex_ball _ _)).isPreconnected

theorem face_regular {i : Idx} {p : Model} (g : Perm Idx)
    (hp : p.val ∈ Spec.Orientation.regular) (hz : p.val i = 0) :
    (across i g p).val ∈ Spec.Orientation.regular := by
  refine ⟨(across i g p).property,fun j => ?_,fun j k h => ?_⟩
  · obtain ⟨b,rfl⟩ := g.surjective j
    rw [across_val,Spec.Orientation.transition_face _ _ hz,move_at]
    exact hp.2.1 b
  · obtain ⟨b,rfl⟩ := g.surjective j
    obtain ⟨c,rfl⟩ := g.surjective k
    rw [across_val,Spec.Orientation.transition_face _ _ hz,move_at,move_at]
    exact hp.2.2 b c (fun e => h (congrArg g e))

theorem off (t : T) {p : Model} (hp : p.val ∈ Spec.Orientation.regular) :
    TopOrient.proj P t p ∉ centers P := by
  refine regular_away P t (asPiece p) ?_
  intro i j
  change (asPiece p).val i = 0 → (asPiece p).val j = 0 → _
  rw [asPiece_val (Spec.Orientation.in_standard hp)]
  intro a b
  by_contra n
  exact (hp.2.2 i j n).ne (by rw [a,b,add_zero])

variable (s : FixedCore P → FixedCore (Q P))

def AtCenter (c : FixedCore P) : Prop :=
  ∃ U : Set (FixedCore P), IsOpen U ∧ c ∈ U ∧ ContinuousOn s (U \ {c}) ∧
    ∀ z ∈ U \ {c}, erase P (s z) = z

def Sign (t : T) (x : Model) (u : ℤˣ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ p ∈ sector x r, s (TopOrient.proj P t p) = TopOrient.proj (Q P) (t,u) p

variable [Fintype T]

private theorem unique_lifts {D : Set Model} (hd : IsPreconnected D)
    {f g : Model → FixedCore (Q P)}
    (hf : ContinuousOn f D) (hg : ContinuousOn g D)
    (ho : MapsTo (erase P ∘ g) D (centers P)ᶜ)
    (he : EqOn (erase P ∘ f) (erase P ∘ g) D)
    {p : Model} (hp : p ∈ D) (h : f p = g p) : EqOn f g D := by
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hd
  let F : D → erase P ⁻¹' (centers P)ᶜ :=
    fun q => ⟨f q,show erase P (f q) ∈ (centers P)ᶜ from
      (show erase P (f q) = erase P (g q) from he q.property).symm ▸ ho q.property⟩
  let G : D → erase P ⁻¹' (centers P)ᶜ := fun q => ⟨g q,ho q.property⟩
  have eq : F = G := (IsCoveringMapOn.isCoveringMap_restrictPreimage _ (cover P)).eq_of_comp_eq
    (hf.restrict.subtype_mk _) (hg.restrict.subtype_mk _)
    (funext fun q => Subtype.ext (he q.property)) ⟨p,hp⟩ (Subtype.ext h)
  exact fun q hq => congrArg Subtype.val (congrFun eq ⟨q,hq⟩)

theorem pick (t : T) (x : Model) (hx : Block standard x.val)
    (hc : TopOrient.proj P t x ∈ centers P) (hs : AtCenter P s (TopOrient.proj P t x)) :
    ∃ u, Sign P s t x u := by
  obtain ⟨U,op,hu,con,eq⟩ := hs
  let d : Set Model := {y | Block standard y.val}
  have H := proj_cont P t (domain := d) (fun _ h => h)
  obtain ⟨r,hr,B⟩ := Metric.mem_nhdsWithin_iff.mp
    ((H x (show x ∈ d from hx)).preimage_mem_nhdsWithin (op.mem_nhds hu))
  have sub : MapsTo (TopOrient.proj P t) (sector x r) (U \ {TopOrient.proj P t x}) :=
    fun y h => ⟨B ⟨h.2,Spec.Orientation.in_standard h.1⟩,fun e =>
      off P t h.1 ((show TopOrient.proj P t y = TopOrient.proj P t x from e).symm ▸ hc)⟩
  by_cases ne : (sector x r).Nonempty
  · obtain ⟨p,hp⟩ := ne
    have ep := eq _ (sub hp)
    obtain ⟨u,eu⟩ : ∃ u : ℤˣ,
        s (TopOrient.proj P t p) = TopOrient.proj (Q P) (t,u) p := by
      have e : erase P (TopOrient.proj (Q P) (t,1) p) = erase P (s (TopOrient.proj P t p)) := ep.symm
      rcases (fiber_iff P _ _).mp e with e|e
      · exact ⟨1,e⟩
      · exact ⟨-1,e⟩
    refine ⟨u,r,hr,fun y hy => unique_lifts P (sector_preconnected x r)
      (con.comp (H.mono (fun _ h => Spec.Orientation.in_standard h.1)) sub)
      (proj_cont (Q P) (t,u) (fun _ h => Spec.Orientation.in_standard h.1))
      (fun _ h => off P t h.1) (fun _ h => eq _ (sub h)) hp eu hy⟩
  · exact ⟨1,r,hr,fun y hy => (ne ⟨y,hy⟩).elim⟩

theorem agree (t : T) (i : Idx) {x : Model} (hx : Block standard x.val)
    (hu : ∀ j, x.val j < 2/3) (hz : x.val i = 0)
    {u v : ℤˣ} (left : Sign P s t x u)
    (right : Sign P s (P.mate t i) (across i (P.label t i) x) v) :
    v * Perm.sign (P.label t i) = -u := by
  obtain ⟨r,hr,l⟩ := left
  obtain ⟨q,hq,b⟩ := right
  let g := P.label t i
  let A := across i g
  let d := Metric.ball x r ∩ (A ⁻¹' Metric.ball (A x) q)
  have op : IsOpen d := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage A.continuous)
  obtain ⟨p,hp,reg,zero⟩ := approach hx hu i hz op
    ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hq⟩
  have h := (zone_face g reg zero).1
  have h₁ := l p ⟨reg,hp.1⟩
  have h₂ := b (A p) ⟨face_regular g reg zero,hp.2⟩
  have eq : TopOrient.proj P t p = TopOrient.proj P (P.mate t i) (A p) :=
    Quot.sound (zero_seam P t h zero)
  have e : TopOrient.proj (Q P) (P.mate t i,v) (A p) =
      TopOrient.proj (Q P) (P.mate t i,-u * (Perm.sign g)⁻¹) (A p) :=
    h₂.symm.trans ((congrArg s eq.symm).trans
      (h₁.trans (Quot.sound (zero_seam (Q P) (t,u) h zero))))
  have ve : v = -u * (Perm.sign g)⁻¹ := by
    by_contra n
    have e' : turn P (TopOrient.proj (Q P) (P.mate t i,v) (A p)) =
        TopOrient.proj (Q P) (P.mate t i,v) (A p) := by
      rw [Int.units_ne_iff_eq_neg.mp n] at e ⊢
      rw [e]
      exact e
    exact off P (P.mate t i) (face_regular g reg zero) (fixed_center P _ e')
  exact ve ▸ inv_mul_cancel_right _ _

end CFMPA.Review.Branch
#print axioms CFMPA.Review.Branch.agree
