import Lean_Code.Proofs.Global.CornerChart

/-! R2 §3. Apply the cone map successively to every vertex. The parts
previously truncated are unchanged where the next vertex has weight <1/2. -/
noncomputable section
namespace CFMPA.Corner
open CFMP7 CFMP7.Ball CFMP7.Combinatorics Finset Cone
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x : V}

def trimmed (D : Ball.Complex V) (S : Finset V) : Set (V → ℝ) :=
  {p | p ∈ body D ∧ ∀ i ∈ S, p i ≤ 2/3}
def rest (D : Ball.Complex V) (S : Finset V) (x : V) :=
  trimmed D S ∩ {p | p x ≤ 1/2}
abbrev IsBall (P : Set (V → ℝ)) :=
  Nonempty (↥P ≃ₜ ↥(Metric.closedBall (0 : V3) 1))

theorem trim_one (e : Δ ≃ₜ ↥(link D x)) {S : Finset V} (hx : x ∉ S)
    (prev : IsBall (trimmed D S)) : IsBall (trimmed D (insert x S)) := by
  let R := rest D S x
  have hc : IsCompact (trimmed D S) := isCompact_iff_compactSpace.mpr prev.some.symm.compactSpace
  have hr : IsCompact R := hc.inter_right (isClosed_le (continuous_apply x) continuous_const)
  letI : CompactSpace R := isCompact_iff_compactSpace.mp hr
  let f : R ⊕ Z → V → ℝ := Sum.elim Subtype.val (draw e)
  let g : R ⊕ Z → V → ℝ := Sum.elim Subtype.val (draw e ∘ cut)
  have hf : Continuous f := continuous_subtype_val.sumElim (draw_cont e)
  have hg : Continuous g := continuous_subtype_val.sumElim ((draw_cont e).comp cut_cont)
  have eq (a b) : f a = f b ↔ g a = g b := by
    rcases a with r|z <;> rcases b with s|w
    · rfl
    · exact draw_cut_eq e w r.property.2
    · exact eq_comm.trans ((draw_cut_eq e z s.property.2).trans eq_comm)
    · exact draw_cut_ker e z w
  have h := CFMP7.Combinatorics.Hinge.same_kernel hf hg eq
  have htr (z) : draw e z ∈ trimmed D S := by
    refine ⟨draw_body e z,?_⟩
    intro i hi
    have hu := pair_le (draw_body e z) (show i ≠ x from fun he => hx (he ▸ hi))
    rw [draw_x] at hu
    linarith [t0 z]
  have er : Set.range f = trimmed D S := by
    ext p
    constructor
    · rintro ⟨r|z,rfl⟩
      · exact r.property.1
      · exact htr z
    · intro hp
      rcases le_total (p x) (1/2) with h|h
      · exact ⟨.inl ⟨p,hp,h⟩,rfl⟩
      obtain ⟨z,hz⟩ := draw_surj e hp.1 h
      exact ⟨.inr z,hz⟩
  have es : Set.range g = trimmed D (insert x S) := by
    ext p
    constructor
    · rintro ⟨r|z,rfl⟩
      · refine ⟨r.property.1.1,fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl|hs
        · change r.val i ≤ _
          exact (show r.val i ≤ 1/2 from r.property.2).trans (by norm_num)
        · exact r.property.1.2 i hs
      · refine ⟨(htr (cut z)).1,fun i hi => ?_⟩
        rcases mem_insert.mp hi with rfl|hs
        · change draw e (cut z) i ≤ _
          rw [draw_x]
          linarith [cut_cap z]
        · exact (htr (cut z)).2 i hs
    · intro hp
      rcases le_total (p x) (1/2) with h|h
      · exact ⟨.inl ⟨p,⟨hp.1,fun i hi => hp.2 i (mem_insert_of_mem hi)⟩,h⟩,rfl⟩
      obtain ⟨z,rfl⟩ := draw_surj e hp.1 h
      have hh := hp.2 x (mem_insert_self _ _)
      rw [draw_x] at hh
      obtain ⟨w,hw⟩ := cut_surj z (by linarith)
      exact ⟨.inr w,congrArg (draw e) hw⟩
  rw [er,es] at h
  exact ⟨h.some.symm.trans prev.some⟩

theorem trim_ball (h : Construction D) (u : ∀ x, Used D x) (S : Finset V) :
    IsBall (trimmed D S) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : trimmed D ∅ = body D := by ext; simp [trimmed]
    rw [he]
    exact h.ball
  | @insert x S hx ih => exact trim_one (disk h (u x)).some hx ih

end CFMPA.Corner
