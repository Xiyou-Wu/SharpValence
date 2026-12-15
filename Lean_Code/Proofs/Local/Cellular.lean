import Lean_Code.Proofs.Local.Transport

/-! R2 §12. Global isometries of covered bases map labelled
tetrahedra by vertex permutations. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
variable {T U : Type} {P : Pairing T} {Q : Pairing U} {A : T → Realization.Gram}
    {B : U → Realization.Gram} {c : Compatible P A} {e : Compatible Q B}
    {d : MetricSpace (Glued c)} {d' : MetricSpace (Glued e)}

def center (G : Realization.Gram) : Piece G := by
  let z : Vec := fun _ => 1/4
  have hz : z ∈ stdSimplex ℝ Idx := by constructor <;> norm_num [z, Idx]
  refine ⟨z,hz.1,hz.2,fun i => ?_⟩
  have hp := Tilt.upper_row G (u := 1) (fun j k ne => (G.off j k ne).le) hz i
  unfold z at hp
  linarith

theorem interior_unique (c : Compatible P A) {u v : Pieces A}
    (hu : ∀ i, 0 < u.2.val i)
    (h : Quot.mk (Seam c) u = Quot.mk (Seam c) v) : u = v := by
  rcases (regular_fiber c (x := u) (y := v)
    (fun i _ hi => ((hu i).ne' hi).elim)).mp h with h | h
  · exact h
  cases h with
  | face t i x => exact ((hu i).ne' x.property.2).elim

theorem center_unique (c : Compatible P A) (u v : T) (x : Piece (A v))
    (h : point c u (center _) = point c v x) : u = v :=
  congrArg Sigma.fst (interior_unique c (u := ⟨u,center _⟩) (v := ⟨v,x⟩)
    (by intro i; change (0:ℝ) < 1/4; norm_num) h)

theorem Model.surjective (M : Model c d) : Function.Surjective M.base := by
  intro t
  obtain ⟨x,hx⟩ := M.proj.onto (point c t (center _))
  obtain ⟨j,u,hu⟩ := M.decomp.cover x.val x.property
  let v : Piece (A (M.base j)) := ⟨u.val,by rw [← M.eq]; exact u.property⟩
  refine ⟨j,(center_unique c t _ v ?_).symm⟩
  rw [← hx,← M.proj.marked j u v rfl]
  exact congrArg M.π (Subtype.ext hu.symm)

def Cellular (c : Compatible P A) (e : Compatible Q B)
    (f : Glued c → Glued e) (a : T → U) (σ : T → Equiv.Perm Idx) : Prop :=
  ∀ t (x : Piece (A t)), ∃ y : Piece (B (a t)), y.val = move (σ t) x.val ∧
    f (point c t x) = point e (a t) y

def MetricMatch (d : MetricSpace (Glued c)) (d' : MetricSpace (Glued e))
    (f : Glued c → Glued e) : Prop :=
  ∀ x y, @dist _ d'.toDist (f x) (f y) = @dist _ d.toDist x y

theorem cellular [Nonempty T] (M : Model c d) (N : Model e d')
    (f : Glued c ≃ₜ Glued e) (hf : MetricMatch d d' f) :
    ∃ (a : T → U) (σ : T → Equiv.Perm Idx), Cellular c e f a σ := by
  let u := Classical.arbitrary T
  obtain ⟨x,_⟩ := M.proj.onto (point c u (center _))
  obtain ⟨g,pg⟩ := lift_homeo M.proj.cover N.proj.cover N.proj.onto f x
  have hh (z) : ∀ᶠ w in 𝓝 z, lorentz (vec (g z)) (vec (g w)) = lorentz (vec z) (vec w) := by
    filter_upwards [M.proj.radial z,(g.continuous.tendsto z).eventually (N.proj.radial (g z))]
      with w hw hw'
    apply neg_inj.mp
    exact hw'.symm.trans ((congrArg Real.cosh (by rw [pg,pg,hf])).trans hw)
  obtain ⟨j,_,_⟩ := M.decomp.cover x.val x.property
  obtain ⟨k,_,_⟩ := N.decomp.cover _ (g x).property
  obtain ⟨L,hL,he⟩ := radial_extension M.hn N.hn (M.t j) (N.t k) (M.ord j) (N.ord k) g hh
  have H (t : T) : ∃ (s : U) (σ : Equiv.Perm Idx), ∀ v : Piece (A t),
      ∃ w : Piece (B s), w.val = move σ v.val ∧ f (point c t v) = point e s w := by
    obtain ⟨j,rfl⟩ := M.surjective t
    obtain ⟨k,σ,hσ⟩ := transport_pole M.decomp N.decomp g L hL he j
    refine ⟨N.base k,σ,fun v => ?_⟩
    let r : Piece (M.t j).A := ⟨v.val,by rw [M.eq]; exact v.property⟩
    obtain ⟨s,hs,eq⟩ := transport_point (hn := M.hn) (hm := N.hn)
      (a := M.t j) (b := N.t k) hL hσ r
    let w : Piece (B (N.base k)) := ⟨s.val,by rw [← N.eq]; exact s.property⟩
    refine ⟨w,hs,?_⟩
    rw [← M.proj.marked j r v rfl,← N.proj.marked k s w rfl,← pg]
    exact congrArg N.π (Subtype.ext (Subtype.ext ((he ⟨_,(M.t j).mem M.hn r⟩).symm.trans eq)))
  choose a σ h using H
  exact ⟨a,σ,h⟩

end CFMPA.Kojima
