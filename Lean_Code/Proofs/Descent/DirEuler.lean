import Lean_Code.Proofs.Descent.DirDarts

/-! R2 Lemma 7.2. The quotient edge set is the actual set of pairs
of darts in the Dirichlet star. Its Euler count is V - E + F. -/
noncomputable section
namespace CFMPA.Dir.Paving
open CFMPA.HalfPlane Set
open scoped Classical
variable {Γ : Type} [Group Γ] [MulAction Γ H] {o : H}
    (s : Paving Γ o) (h : Action Γ)

def pairedRel : Setoid (Dart Γ o) where
  r x y := x = y ∨ x = s.mate h y
  iseqv := by
    refine ⟨fun _ => .inl rfl,?_,?_⟩
    · rintro a b (rfl|rfl)
      · exact .inl rfl
      exact .inr (s.mate_invol h b).symm
    rintro a b c (rfl|rfl) (rfl|rfl)
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
    exact .inl (s.mate_invol h c)

abbrev QuotEdge := Quotient (s.pairedRel h)

theorem edge_count :
    2 * Nat.card (s.QuotEdge h) = Nat.card (Edge Γ o) * 3 := by
  letI := finite_edges h o
  let q := Quotient.mk (s.pairedRel h)
  letI : Fintype (s.QuotEdge h) := Fintype.ofFinite _
  have hf (a : s.QuotEdge h) : Nat.card {d // q d = a} = 2 := by
    induction a using Quotient.inductionOn with
    | _ d =>
      apply (Nat.card_eq_two_iff' (⟨d,rfl⟩ : {e // q e = q d})).mpr
      refine ⟨⟨s.mate h d,Quotient.sound (.inr rfl)⟩,
        fun he => s.mate_free h d (congrArg Subtype.val he),?_⟩
      rintro ⟨e,he⟩ hn
      have hh : e = d ∨ e = s.mate h d := Quotient.exact he
      exact Subtype.ext (hh.resolve_left (fun h' => hn (Subtype.ext h')))
  have he := Nat.card_congr (Equiv.sigmaFiberEquiv q)
  rw [Nat.card_sigma] at he
  simp only [hf,Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [Nat.card_eq_fintype_card,Nat.mul_comm]
  exact he.trans (by simp [Dart])

theorem euler_eq {Y : Type} (p : XY → Y) :
    euler Γ o p = (Nat.card (QuotVertex Γ o p) : ℤ)
      - Nat.card (s.QuotEdge h) + Nat.card (Edge Γ o) := by
  have he := s.edge_count h
  have ht := h.twice o p
  omega

theorem outer_mate {d : Dart Γ o} (hd : d.2 = 0) {z : H}
    (hz : z ∈ face Γ o d.1.val) (hv : vertex Γ o z) :
    let i := (s.mate h d).1
    d.1.val⁻¹ • z = s.a i ∨ d.1.val⁻¹ • z = s.b i := by
  obtain ⟨_,_,he⟩ := (s.mate_spec h d).resolve_right (fun k => k.1 hd)
  apply s.corners
  · rw [he]
    exact (h.face_pair _ _ _).mp hz
  exact (h.vertex_pair hz).mp hv

end CFMPA.Dir.Paving
