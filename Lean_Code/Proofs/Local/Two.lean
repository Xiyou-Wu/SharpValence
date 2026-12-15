import Lean_Code.Proofs.Local.TwoAngles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Lean_Code.Proofs.Family.Edges

/-! R2 cor:canonical, two quotient edges. The conclusion here is the
strict numerical criterion and its positive supporting vector. -/
noncomputable section
namespace CFMPA.Two
open CFMP7 CFMP7.Spec CFMP7.Realization Real Set

variable {T : Type} (P : Pairing T) (f : Edge P ≃ Bool)

/-- No tetrahedron has three occurrences of the lower-valence edge. -/
def Sparse : Prop := ∀ t : T,
  ((Finset.univ : Finset (Fin 6)).filter fun i => f (read P (t,i)) = true).card ≤ 2

private theorem slot_large (hs : Sparse P f) {X : Edge P → ℝ} {a u : ℝ}
    (ha : X (f.symm true) = a) (hu : X (f.symm false) = u)
    (hu' : 1 < u) (h : 1+3*u ≤ 2*a)
    (s : SlotAt T) (he : read P s = f.symm true) :
    2*π/7 < dihedral P X s := by
  let p := Slot.perm (Flags.pick s.2)
  let E := fun i => read P (s.1,p i)
  let z := localSix P X s
  have hp := (Slot.perm_bijective (Flags.pick s.2)).1
  have e0 : E 0 = f.symm true := by
    have H : ∀ i, Slot.perm (Flags.pick i) 0 = i := by decide
    simp only [E,p,H,Prod.mk.eta,he]
  have z0 : z 0 = a := (congrArg X e0).trans ha
  have short (i) (hi : E i ≠ f.symm true) : z i = u := by
    have H : E i = f.symm false := by
      obtain ⟨b,hb⟩ := f.symm.surjective (E i)
      cases b
      · exact hb.symm
      · exact (hi hb.symm).elim
    exact (congrArg X H).trans hu
  have rest (i : Fin 6) (hi : i ≠ 0) (hE : E i = f.symm true)
      (j : Fin 6) (hj : j ≠ 0) (hji : j ≠ i) : z j = u := by
    apply short
    intro he'
    let S := (Finset.univ : Finset (Fin 6)).filter fun k => f (read P (s.1,k)) = true
    have mem (k) (hk : E k = f.symm true) : p k ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg f hk).trans (f.apply_symm_apply true)⟩
    have hsub : ({p j,p i,p 0} : Finset _) ⊆ S := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro (mem j he') (And.intro (mem i hE) (mem 0 e0))
    have hc := (Finset.card_le_card hsub).trans (hs _)
    have h1 : p j ≠ p i := hp.ne hji
    have h2 : p i ≠ p 0 := hp.ne hi
    have h3 : p j ≠ p 0 := hp.ne hj
    simp [h1,h2,h3] at hc
  change 2*π/7 < Gram.angle (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
  rw [z0]
  by_cases h1 : E 1 = f.symm true
  · have H := rest 1 (by decide) h1
    rw [(show z 1 = a from (congrArg X h1).trans ha),H 2 (by decide) (by decide),
      H 3 (by decide) (by decide),H 4 (by decide) (by decide),H 5 (by decide) (by decide)]
    exact adjacent hu' h
  rw [short 1 h1]
  by_cases h2 : E 2 = f.symm true
  · have H := rest 2 (by decide) h2
    rw [(show z 2 = a from (congrArg X h2).trans ha),
      H 3 (by decide) (by decide),H 4 (by decide) (by decide),H 5 (by decide) (by decide),
      Gram.angle_swap_opp]
    exact adjacent hu' h
  rw [short 2 h2]
  by_cases h3 : E 3 = f.symm true
  · have H := rest 3 (by decide) h3
    rw [(show z 3 = a from (congrArg X h3).trans ha),H 4 (by decide) (by decide),
      H 5 (by decide) (by decide),Gram.angle_swap_root]
    exact adjacent hu' h
  rw [short 3 h3]
  by_cases h4 : E 4 = f.symm true
  · have H := rest 4 (by decide) h4
    rw [(show z 4 = a from (congrArg X h4).trans ha),H 5 (by decide) (by decide),
      Gram.angle_swap_root,Gram.angle_swap_opp]
    exact adjacent hu' h
  rw [short 4 h4]
  apply opposite hu' _ h
  by_cases h5 : E 5 = f.symm true
  · rw [(show z 5 = a from (congrArg X h5).trans ha)]
    linarith
  · exact (short 5 h5).ge

variable [Fintype T]

theorem criterion (hs : Sparse P f) (h7 : 7 ≤ degree P (f.symm true))
    {L : Edge P → ℝ} (g : Equations P L) :
    2 * cosh (L (f.symm true)) < 1 + 3 * cosh (L (f.symm false)) := by
  classical
  by_contra! h
  let S := slots P (f.symm true)
  have hc : (7 : ℝ) ≤ S.card := by exact_mod_cast h7
  have hn : S.Nonempty := Finset.card_pos.mp (degree_pos P _)
  have hh : ∀ s ∈ S, 2*π/7 < dihedral P (cosh ∘ L) s := fun s hmem =>
    slot_large P f hs rfl rfl (Real.one_lt_cosh.mpr (g.1 _).ne') h s
      (Finset.mem_filter.mp hmem).2
  have hsum := Finset.sum_lt_sum_of_nonempty hn hh
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have ht : (∑ s ∈ S, dihedral P (cosh ∘ L) s) = 2*π := g.2 _
  linarith only [hsum,ht,mul_le_mul_of_nonneg_right hc pi_pos.le]

theorem supporting (hs : Sparse P f) (h7 : 7 ≤ degree P (f.symm true))
    (hd : degree P (f.symm true) < degree P (f.symm false))
    {L : Edge P → ℝ} (g : Equations P L) (t : T) :
    let A := gramOf (edgeMap P) (cosh ∘ L) (fun e => Real.one_lt_cosh.mpr (g.1 e).ne') t
    ∃ p : Vec, (∀ i, 0 < p i) ∧ (∀ i, row A p i = -1) := by
  have hl := Global.two_lengths_order P f L g hd
  have ha := Real.cosh_strictMonoOn (show L (f.symm false) ∈ Ici 0 from (g.1 _).le)
    (show L (f.symm true) ∈ Ici 0 from (g.1 _).le) hl
  have hb (e : Edge P) :
      cosh (L (f.symm false)) ≤ cosh (L e) ∧ cosh (L e) ≤ cosh (L (f.symm true)) := by
    obtain ⟨b,rfl⟩ := f.symm.surjective e
    cases b
    · exact ⟨le_rfl,ha.le⟩
    · exact ⟨ha.le,le_rfl⟩
  apply Tilt.supporting _ (Real.one_le_cosh _) ha.le (criterion P f hs h7 g)
  · intro i j hij
    change _ ≤ if i = j then 1 else -(Real.cosh ∘ L) _
    rw [if_neg hij]
    exact neg_le_neg (hb _).2
  · intro i j hij
    change (if i = j then 1 else -(Real.cosh ∘ L) _) ≤ _
    rw [if_neg hij]
    exact neg_le_neg (hb _).1

theorem word_sparse {n : ℕ} [NeZero n] (w : Family.Word n) :
    Sparse (Family.pairing w) (Family.twoEdges w) := by
  have h : ∀ b : Bool, ∀ t : Fin 3,
      ((Finset.univ : Finset (Fin 6)).filter fun i => Family.short b t i = true).card ≤ 2 :=
    by decide
  rintro ⟨k,t⟩
  exact h (w k) t

theorem word_supporting {n : ℕ} [NeZero n] (w : Family.Word n) (hn : 2 ≤ n)
    {L : Edge (Family.pairing w) → ℝ} (g : Equations (Family.pairing w) L)
    (t : ZMod n × Fin 3) :
    let A := gramOf (edgeMap (Family.pairing w)) (cosh ∘ L)
      (fun e => Real.one_lt_cosh.mpr (g.1 e).ne') t
    ∃ p : Vec, (∀ i, 0 < p i) ∧ (∀ i, row A p i = -1) := by
  apply supporting _ (Family.twoEdges w) (word_sparse w) (Family.seven w hn _) _ g
  change degree _ (Family.ofBool w true) < degree _ (Family.ofBool w false)
  rw [Family.degree_eq, Family.degree_eq]
  simp
  omega

end CFMPA.Two
