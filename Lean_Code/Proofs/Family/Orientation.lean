import Lean_Code.Proofs.Local.Classification
import Lean_Code.Foundations.Geometry.TopOrientRecovery

/-! R2 §12. Actual isometries preserve the oriented block charts.
The sign calculation uses the even frames of CFMP7.Geometry.Orientation. -/
noncomputable section
namespace CFMPA.Family.Oriented
open CFMP7 CFMP7.Realization CFMP7.Kernel Equiv CFMPA.Kojima

private def frame (q : Flags.Local) : Perm Idx := Equiv.ofBijective _ (Slot.order_bijective q)

set_option maxHeartbeats 1500000 in
private theorem even_frame (q : Flags.Local) : Perm.sign (frame q) = 1 := by
  have two : ∀ q : Flags.Local, ∃ a b c d : Idx, a ≠ b ∧ c ≠ d ∧
      ∀ i, Slot.order q i = swap a b (swap c d i) := by decide
  obtain ⟨a,b,c,d,hab,hcd,h⟩ := two q
  rw [show frame q = swap a b * swap c d from Equiv.ext h, map_mul, Perm.sign_swap hab,
    Perm.sign_swap hcd, neg_mul_neg, one_mul]

theorem odd {T : Type} (Q : Flags.Pairing T) (f : Flags.Face T) :
    Perm.sign (Glue.transport Q f) = -1 := by
  let a := frame (f.2,0)
  let b := frame ((Q.mate f).2,Q.perm f 0)
  have he : Glue.transport Q f * a = b * swap 1 2 := by
    apply Equiv.ext
    intro i
    fin_cases i
    · exact Glue.transport_vertex Q f 0
    · change Glue.transport Q f (Flags.vertex (f.2,Flags.next 0)) =
        Flags.vertex ((Q.mate f).2,Flags.prev (Q.perm f 0))
      rw [Glue.transport_vertex,Q.reverses]
    · change Glue.transport Q f (Flags.vertex (f.2,Flags.next (Flags.next 0))) =
        Flags.vertex ((Q.mate f).2,Flags.next (Q.perm f 0))
      rw [Glue.transport_vertex,Q.reverses,Q.reverses,
        show ∀ k, Flags.prev (Flags.prev k) = Flags.next k by decide]
    · exact Glue.transport_missed Q f
  have hs := congrArg Perm.sign he
  rw [map_mul,map_mul,show Perm.sign a = 1 from even_frame _,
    show Perm.sign b = 1 from even_frame _,Perm.sign_swap (by decide),mul_one,one_mul] at hs
  exact hs

variable {n : ℕ} [NeZero n] {w : Word n}

omit [NeZero n] in
theorem det (t : Tet n) (i : Idx) :
    (Spec.Orientation.transition i ((pairing w).label t i)).det = 1 := by
  rw [Spec.Orientation.transition_det,show Perm.sign ((pairing w).label t i) = -1 from
    odd (flags w) (t,i)]
  norm_num

variable (M : WordSpace w)

def base : FixedCore (pairing w) ≃ₜ M.Space :=
  (fixedCoreHomeomorph M.c).symm.trans M.identify.symm

def chart (t : Tet n) := base M ∘ TopOrient.proj (pairing w) t

theorem chart_valid (t : Tet n) : TopOrient.Chart (chart M t) TopOrient.inside :=
  (TopOrient.inside_chart _ _).post (base M).isOpenEmbedding

theorem preserved_sign (o : TopOrient.Orientation M.Space) (t u : Tet n)
    (x : TopOrient.Model) (hx : x ∈ TopOrient.inside) :
    o.sign (chart M t) x = o.sign (chart M u) x := by
  let s := o.pull (base M).isOpenEmbedding
  have h (a : Tet n) (i : Idx) :
      TopOrient.color s a = TopOrient.color s ((pairing w).mate a i) := by
    have H := TopOrient.color_law s a i
    rw [show Perm.sign ((pairing w).label a i) = -1 from odd (flags w) (a,i),
      mul_neg_one,neg_inj] at H
    exact H.symm
  exact (TopOrient.interior_sign s t hx).trans ((dual_connected w _ h t u).trans
    (TopOrient.interior_sign s u hx).symm)

theorem action (hn : 2 ≤ n) (g : M.Space ≃ᵢ M.Space) :
    ∃ σ : Equiv.Perm (Tet n), ∀ t, g ∘ chart M t = chart M (σ t) := by
  obtain ⟨F,hF⟩ := M.extract M hn g
  refine ⟨F.f,fun t => ?_⟩
  funext x
  let a := TopOrient.asPiece x
  let u := blockHomeomorph standard (M.A t) a
  obtain ⟨v,hv,he⟩ := hF t u
  change g (M.includePiece t u) = M.includePiece (F.f t)
    (blockHomeomorph standard (M.A (F.f t)) a)
  rw [he]
  apply congrArg
  apply Subtype.ext
  exact hv.trans (congrArg (fun A => changeBlock standard A a.val) (M.gram M hn F t))

theorem orientation_preserving (hn : 2 ≤ n) (g : M.Space ≃ᵢ M.Space)
    (o : TopOrient.Orientation M.Space) (t : Tet n)
    (x : TopOrient.Model) (hx : x ∈ TopOrient.inside) :
    o.sign (g ∘ chart M t) x = o.sign (chart M t) x := by
  obtain ⟨σ,hσ⟩ := action M hn g
  rw [hσ]
  exact preserved_sign M o _ _ x hx

end CFMPA.Family.Oriented
#print axioms CFMPA.Family.Oriented.orientation_preserving
