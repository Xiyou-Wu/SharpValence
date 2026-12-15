import Lean_Code.Proofs.Descent.LinkChart

/-! Transfer along prescribed seams, including loops and coincident
boundary vertices. -/
noncomputable section
namespace CFMPA.Descent.Link
open CFMP7 CFMP7.Realization CFMP7.Kernel CFMP7.Spec
  CFMPA.Descent.Germ CFMPA.Cover.Charts Set Filter Topology
open scoped Classical

variable {T : Type} (P : Pairing T)

theorem propagate (Q : ∀ a : Triangle T, K a → Prop)
    (step : ∀ (t : T) (i l : Idx) (x : Cut i), x.val l = 0 → Q (t,i) x →
      Q (P.mate t l,P.label t l i) (movedCut (P.label t l) x))
    {a b : Triangle T} {x : K a} {y : K b} (e : q P a x = q P b y) (hx : Q a x) : Q b y := by
  let R (z : Pieces (fun _ : T => standard)) :=
    ∃ i : Idx, ∃ h : z.2.val i = 2/3, Q (z.1,i) ⟨z.2.val,z.2.property,h⟩
  have H : R ⟨b.1,model y⟩ := by
    refine seam_property (standard_compatible P) R ?_ (congrArg Subtype.val e)
      ⟨a.2,x.property.2,hx⟩
    rintro u v ⟨t,l,z⟩ ⟨i,hi,h⟩
    let x : Cut i := ⟨z.val,z.property.1,hi⟩
    exact ⟨P.label t l i,(movedCut (P.label t l) x).property.2,step t i l x z.property.2 h⟩
  obtain ⟨i,hi,hy⟩ := H
  have he : i = b.2 := by_contra fun ne =>
    disjoint_cuts y.property.1 ne ((cut_iff y.property.1 _).mpr hi)
      ((cut_iff y.property.1 _).mpr y.property.2)
  subst i
  exact hy

theorem near_jump {h : Lift T} (hh : Matches P h) (z : Rim P)
    (R : Finset ℝ) (e : ∀ a x, q P a x = z → Fits R (model x))
    {a b : Triangle T} {x y : K a} {u v : K b}
    (hx : q P a x = z) (hu : q P b u = z)
    (hy : Near R (model x) (model y)) (hv : Near R (model u) (model v))
    (eq : q P a y = q P b v) : h a y - h a x = h b v - h b u := by
  let Q : ∀ a : Triangle T, K a → Prop := fun c t =>
    ∃ s, q P c s = z ∧ Near R (model s) (model t) ∧ h a y - h a x = h c t - h c s
  have H : Q b v := by
    refine propagate P Q ?_ eq ⟨x,hx,hy,rfl⟩
    rintro t i l w hw ⟨s,hs,hn,he⟩
    have hl := near_zero hn l hw
    refine ⟨movedCut _ s,(seam_q P t s l hl).symm.trans hs,near_moved hn _,?_⟩
    rw [he]
    linear_combination hh t i l w s hw hl
  obtain ⟨s,hs,hn,he⟩ := H
  have se : s = u := Subtype.ext (congrArg (fun z : Model => z.val) (near_unique (e b _ hs) (e b _ hu) hn hv))
  exact se ▸ he

theorem model_at {h : Lift T} (hh : Matches P h) (z : Rim P) :
    ∃ g, Models (q P) h g z := by
  obtain ⟨R,hR⟩ := base_fits P z.val
  have e (a) (x) (he : q P a x = z) : Fits R (model x) := hR _ _ (congrArg Subtype.val he)
  let G (w : Rim P) (c : F) := ∃ (a : Triangle T) (x y : K a),
    q P a x = z ∧ q P a y = w ∧ Near R (model x) (model y) ∧ c = h a y - h a x
  have pick (w : Rim P) : ∃ c, ∀ b, G w b → c = b := by
    by_cases hw : ∃ c, G w c
    · obtain ⟨c,a,x,y,hx,hy,hn,rfl⟩ := hw
      refine ⟨h a y - h a x,?_⟩
      rintro _ ⟨b,u,v,hu,hv,hm,rfl⟩
      exact near_jump P hh z R e hx hu hn hm (hy.trans hv.symm)
    exact ⟨0,fun c hc => (hw ⟨c,hc⟩).elim⟩
  choose g hg using pick
  refine ⟨g,?_⟩
  intro a x hx
  have h0 := hg z 0 ⟨a,x,x,hx,hx,near_self _ _,(sub_self _).symm⟩
  have hc : Continuous (fun t : K a => model t) := continuous_subtype_val.subtype_mk _
  filter_upwards [(hc.tendsto x).eventually ((near_open R (model x)).eventually_mem
    (near_self _ _))] with y hy
  rw [h0,sub_zero]
  exact (hg _ _ ⟨a,x,y,hx,rfl,hy,rfl⟩).symm

theorem realize [Finite T] {h : Lift T} (hh : Matches P h) :
    ∃ a : Cocycle (Rim P), ∀ t, Potential a (q P t) (h t) := by
  haveI := t2_rim P
  haveI := compact_rim P
  exact Germ.descend (q P) (continuous_q P) (q_onto P) h (model_at P hh)

theorem descend_value {S : Type} (h : ∀ a : Triangle T, K a → S)
    (step : ∀ (t : T) (i l : Idx) (x : Cut i), x.val l = 0 →
      h (t,i) x = h (P.mate t l,P.label t l i) (movedCut (P.label t l) x)) :
    ∃ g : Rim P → S, ∀ a x, h a x = g (q P a x) := by
  choose b y he using q_onto P
  refine ⟨fun z => h (b z) (y z),fun a x => ?_⟩
  exact propagate P (fun c z => h a x = h c z)
    (fun t i l u hu hh => hh.trans (step t i l u hu)) (he (q P a x)).symm rfl

end CFMPA.Descent.Link
