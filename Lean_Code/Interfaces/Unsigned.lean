import Lean_Code.Interfaces.TargetTurn

/-! No local determinant sign, signed angle or angular size is an input.
A family of directed representative paths whose real variations wind
once about a single quotient edge has uniquely determined positive turns.
All lifted block choices can be made independently. -/
noncomputable section
namespace CFMPA.Descent.Marking.MetricTarget
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Filter Topology Set
open CFMPA.Kojima CFMPA.Quant.Axis CFMPA.Sharp CFMP7.Winding
attribute [local instance] MetricTarget.metric
variable {W J : Type} {n : W → V4}

def RealTurn (t : J → Tile n) (j : J) (a : Equiv.Perm Idx) (ω : ℝ) : Prop :=
  let v := (t j).label ∘ a
  ∃ (p : Poles n (v 0) (v 1)) (γ : Path (p.z (v 2)) (p.z (v 3))),
    p.Walk t (v 2) (v 3) γ ∧ variation γ = ω

theorem real_of_positive {t : J → Tile n} {j : J} {a : Equiv.Perm Idx} {δ : ℝ}
    (h : PositiveTurn t j a δ) : RealTurn t j a δ := by
  obtain ⟨_,_,_,_,_,_,proj,⟨p⟩,all⟩ := h
  obtain ⟨γ,hγ⟩ := (proj.2 p).1
  exact ⟨p,γ,hγ,(all p).2.1 γ hγ⟩

variable {V : Type} [Fintype V] [Nonempty V] {P : Pairing V}
    (M : MetricTarget P) {L : Edge P → ℝ} {s : Closed P (Real.cosh ∘ L)}
    {d : MetricSpace (Glued (gramOf_compatible (edgeMap P) _ s.pos))}
    {q : wallRegion M.n → Glued (gramOf_compatible (edgeMap P) _ s.pos)}
    (C : Kojima.Chamber (gramOf_compatible (edgeMap P) _ s.pos) d M.n q)

omit [Nonempty V] in
theorem unsigned {x : BlockLift (gramOf_compatible (edgeMap P) _ s.pos) q}
    {a : Equiv.Perm Idx} {ω : ℝ} (h : RealTurn C.tile x a ω) :
    |ω| = dihedral P (Real.cosh ∘ L) (x.base,Glue.index (a 0) (a 1)) ∧
    ω = if 0 < tileDet (C.tile x) a then -|ω| else |ω| := by
  obtain ⟨p,γ,hγ,rfl⟩ := h
  have ho : ∀ j, Ordinary (C.tile j).A := fun j => C.ordinary j.base
  let v := (C.tile x).label ∘ a
  have H : Tiled C.tile (v 0) (v 1) :=
    ⟨M.hn,ho,C.separate,fun j i => ⟨_,_,C.shares j i,
      Development.opposite C.shares ho C.separate j i⟩,
      finite_shapes (gramOf (edgeMap P) _ s.pos) M.hn C.separate (fun j => ⟨j.base,rfl⟩),
      (C.tile x).inj.ne (a.injective.ne (by decide)),x,⟨_,rfl⟩,⟨_,rfl⟩⟩
  obtain ⟨hn,_,hπ⟩ := p.complete H (initial_face C.tile x a) hγ
  have ht : cornerTurn (C.tile x) a (variation γ) :=
    branch_of_path p.det p.iso p.aligned p.time γ.continuous hn
      (p.radius_pos M.hn _) (p.radius_pos M.hn _) γ.source γ.target
  obtain ⟨he,hf⟩ := tile_signed ht hπ
  exact ⟨he.trans (slot_read s.pos x.base (slots_base P s.pos x.base) a),hf⟩

/-- Winding and orientation are equivalent, with no prescribed signs.
One edge at a time suffices. -/
theorem one_positive (o : Review.NoReturn P) (sev : Seven P) (geo : Geometry P L)
    (x : SlotAt V → BlockLift (gramOf_compatible (edgeMap P) _ s.pos) q)
    (a : SlotAt V → Equiv.Perm Idx) (ω : SlotAt V → ℝ)
    (e : Edge P) (hx : ∀ u ∈ slots P e, (x u).base = u.1)
    (hi : ∀ u ∈ slots P e, Glue.index (a u 0) (a u 1) = u.2)
    (ht : ∀ u ∈ slots P e, RealTurn C.tile (x u) (a u) (ω u)) :
    (∑ u ∈ slots P e, ω u = 2*Real.pi) ↔
      ∀ u ∈ slots P e, tileDet (C.tile (x u)) (a u) < 0 ∧ 0 < ω u ∧
        ω u = dihedral P (Real.cosh ∘ L) u ∧ PositiveTurn C.tile (x u) (a u) (ω u) := by
  have he (u) (hu : u ∈ slots P e) : |ω u| = dihedral P (Real.cosh ∘ L) u := by
    rw [(M.unsigned (s := s) C (ht u hu)).1,hx u hu,hi u hu]
  constructor
  · intro wind u hu
    have H := (Finset.sum_eq_sum_iff_of_le
      (s := slots P e) (f := ω) (g := dihedral P (Real.cosh ∘ L))
      (fun z hz => (le_abs_self _).trans_eq (he z hz))).mp
      (wind.trans (s.turns e).symm) u hu
    have hpos : 0 < ω u := H.symm ▸ (s.angles u).1
    have hdet : tileDet (C.tile (x u)) (a u) < 0 := by
      rcases lt_or_gt_of_ne (tile_det_nonzero (C.tile (x u)) (a u)
        (C.ordinary (x u).base)) with neg|pos
      · exact neg
      have eq := (M.unsigned (s := s) C (ht u hu)).2
      rw [if_pos pos,abs_of_pos hpos] at eq
      linarith
    refine ⟨hdet,hpos,H,?_⟩
    have K := M.turns_at (s := s) C o sev geo (x u) (a u) hdet
    rwa [hx u hu,hi u hu,Prod.mk.eta,←H] at K
  intro h
  exact (Finset.sum_congr rfl fun u hu => (h u hu).2.2.1).trans (s.turns _)

end CFMPA.Descent.Marking.MetricTarget
#print axioms CFMPA.Descent.Marking.MetricTarget.one_positive
