import Lean_Code.Proofs.Descent.Transport
import Lean_Code.Proofs.Descent.Extend

/-! The two-element coefficient invariant can be read entirely off the
paired triangles. Its classes are the valid corner potentials modulo
the sum of a triangle function and an end function. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMPA.Descent.Germ Set Filter Topology
open scoped Classical
variable {T : Type} (P : Pairing T)

def sample (a : Triangle T) : K a :=
  polePoint (Classical.choose_spec (exists_ne a.2))

theorem third (i l : Idx) : ∃ j : Idx, j ≠ i ∧ j ≠ l :=
  (show ∀ i l : Fin 4, ∃ j : Fin 4, j ≠ i ∧ j ≠ l by decide) i l

theorem conn_to_rim (hc : Conn P) : PreconnectedSpace (Rim P) := by
  apply preconnectedSpace_of_forall_constant
  intro f hf x y
  let val (a : Triangle T) := f (q P a (sample a))
  have same (a : Triangle T) (z : K a) : f (q P a z) = val a :=
    (inferInstance : PreconnectedSpace (K a)).constant (hf.comp (continuous_q P a))
  let bit (b : Bool) : F := if b then 1 else 0
  have inj : Function.Injective bit := by
    intro a b h
    cases a <;> cases b <;> simp [bit] at *
  have step (t : T) (i l : Idx) (li : l ≠ i) :
      bit (val (t,i)) = bit (val (P.mate t l,P.label t l i)) := by
    obtain ⟨j,ji,jl⟩ := third i l
    have e := seam_q P t (polePoint ji) l (pole_zero ji li jl.symm)
    exact congrArg bit ((same _ _).symm.trans ((congrArg f e).trans (same _ _)))
  obtain ⟨a,u,rfl⟩ := q_onto P x
  obtain ⟨b,v,rfl⟩ := q_onto P y
  exact (same _ _).trans ((inj (hc (bit ∘ val) step a b)).trans (same _ _).symm)

theorem rim_to_conn [Finite T] (hp : PreconnectedSpace (Rim P)) : Conn P := by
  haveI := t2_rim P
  intro f hf a b
  obtain ⟨g,hg⟩ := descend_value P (fun t _ => f t)
    (fun t i l x hx => hf t i l (by rintro rfl; linarith [x.property.2]))
  have h : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    apply lift_event (q P) (continuous_q P) (q_onto P)
    intro t u hu
    subst x
    exact Eventually.of_forall fun v => (hg t v).symm.trans (hg t u)
  exact (hg a (sample a)).trans
    ((h.apply_eq_of_preconnectedSpace _ _).trans (hg b (sample b)).symm)

theorem related_gauge {a b : Cocycle (Rim P)} {h k : Lift T}
    (hh : ∀ t, Potential a (q P t) (h t)) (hk : ∀ t, Potential b (q P t) (k t))
    (e : Related a b) : Gauge P (colors h) (colors k) := by
  obtain ⟨g,hg⟩ := e
  let c (t : Triangle T) := h t (sample t) - k t (sample t) - g (q P t (sample t))
  have H (t : Triangle T) (x : K t) : h t x - k t x - c t = g (q P t x) := by
    have hc := ((hh t).diff (hk t) (continuous_q P t) hg).apply_eq_of_preconnectedSpace
      x (sample t)
    dsimp only [c]
    linear_combination hc
  refine ⟨c,?_⟩
  intro t i l li j ji jl
  have he := seam_q P t (polePoint ji) l (pole_zero ji li jl.symm)
  rw [moved_pole] at he
  exact (H (t,i) (polePoint ji)).trans ((congrArg g he).trans (H _ _).symm)

theorem gauge_related [Finite T] {a b : Cocycle (Rim P)} {h k : Lift T}
    (hh : ∀ t, Potential a (q P t) (h t)) (hk : ∀ t, Potential b (q P t) (k t))
    (e : Gauge P (colors h) (colors k)) : Related a b := by
  haveI := t2_rim P
  obtain ⟨c,hc⟩ := e
  let d : Lift T := fun t x => h t x - k t x - c t
  have hm := potentials_match P a h hh
  have km := potentials_match P b k hk
  have step (t : T) (i l : Idx) (x : Cut i) (hx : x.val l = 0) :
      d (t,i) x = d (P.mate t l,P.label t l i) (movedCut (P.label t l) x) := by
    obtain ⟨j,ji,jl⟩ := third i l
    have li : l ≠ i := by rintro rfl; linarith [x.property.2]
    have he := pole_zero ji li jl.symm
    have hh' := hm t i l x (polePoint ji) hx he
    have hk' := km t i l x (polePoint ji) hx he
    rw [moved_pole] at hh' hk'
    have hc' : d (t,i) (polePoint ji) =
        d (P.mate t l,P.label t l i) (polePoint ((P.label t l).injective.ne ji)) :=
      hc t i l li j ji jl
    dsimp only [d] at hc' ⊢
    linear_combination hh' - hk' + hc'
  obtain ⟨g,hg⟩ := descend_value P d step
  apply related_of_diff (q P) (continuous_q P) (q_onto P) hh hk g c
  intro t x
  rw [← hg]
  simp [d,add_sub_cancel]

abbrev Color := {c : Occ T → F // Valid P c}

variable [Finite T]

def coc (c : Color P) : Cocycle (Rim P) := (realize P (extend_matches P c.property)).choose

theorem coc_spec (c : Color P) (t : Triangle T) :
    Potential (coc P c) (q P t) (extend P c.val t) :=
  (realize P (extend_matches P c.property)).choose_spec t

def code (c : Color P) : Germ.Class (Rim P) := Quotient.mk _ (coc P c)

theorem code_eq (c d : Color P) : code P c = code P d ↔ Gauge P c.val d.val := by
  rw [code,code,Quotient.eq]
  have e : Related (coc P c) (coc P d) ↔
      Gauge P (colors (extend P c.val)) (colors (extend P d.val)) :=
    ⟨related_gauge P (coc_spec P c) (coc_spec P d),gauge_related P (coc_spec P c) (coc_spec P d)⟩
  rw [colors_extend,colors_extend] at e
  exact e

theorem code_surjective : Function.Surjective (code P) := by
  intro z
  obtain ⟨a,rfl⟩ := Quotient.exists_rep z
  obtain ⟨h,hh⟩ := solve P a
  let c : Color P := ⟨colors h,matches_valid P (potentials_match P a h hh)⟩
  refine ⟨c,Quotient.sound (gauge_related P (coc_spec P c) hh ?_)⟩
  rw [colors_extend]
  exact ⟨fun _ => 0,fun _ _ _ _ _ _ _ => by simp [c]⟩

end CFMPA.Descent.Link
