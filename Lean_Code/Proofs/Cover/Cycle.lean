import Lean_Code.Proofs.Cover.Converse

/-! R2 §3. The cyclic list in original labels. Both endpoints are carried
separately. The closing step occurs exactly at the occurrence-count degree. -/
noncomputable section
namespace CFMPA.Cover.Ring
open CFMP7 CFMP7.Realization CFMP7.Spec Equiv
open scoped Classical
variable {T : Type} (P : Pairing T)

def pos (w : Frame T) := down (onSheet w)
def root (w : Frame T) := read P (pos w)
def visit (w : Frame T) (n : ℕ) := pos ((step P)^[n] w)
def reaches (w : Frame T) (s : SlotAt T) : Prop :=
  ∃ v, pos v = s ∧ orbit P v = orbit P w

variable [Fintype T]

theorem reaches_across (w : Frame T) (t : T) (i j k : Idx)
    (ji : j ≠ i) (ki : k ≠ i) (jk : j ≠ k)
    (h : reaches P w (t,Glue.index j k)) :
    reaches P w (P.mate t i,Glue.index (P.label t i j) (P.label t i k)) := by
  obtain ⟨v,hv,ho⟩ := h
  have ht : v.1 = t := congrArg Prod.fst hv
  subst t
  have ab := v.2.injective.ne (by decide : (0:Idx) ≠ 1)
  have hc := same_index ab jk (congrArg Prod.snd hv)
  have a : v.2 0 ≠ i := hc.elim (fun h => h.1 ▸ ji) (fun h => h.1 ▸ ki)
  have b : v.2 1 ≠ i := hc.elim (fun h => h.2 ▸ ki) (fun h => h.2 ▸ ji)
  refine ⟨through P v i, ?_, (through_orbit P v a b).trans ho⟩
  rw [pos,through_sheet]
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · dsimp only [down]
    rw [Glue.index_symm]
    rfl

def reached (w : Frame T) : Spec.Edge P → Prop :=
  Quot.lift (reaches P w) (by
    rintro _ _ ⟨t,i,j,k,ji,ki,jk⟩
    refine propext ⟨reaches_across P w t i j k ji ki jk,?_⟩
    have H := reaches_across P w (P.mate t i) (P.label t i i)
      (P.label t i j) (P.label t i k) ((P.label t i).injective.ne ji)
      ((P.label t i).injective.ne ki) ((P.label t i).injective.ne jk)
    rw [P.reverse,P.invLabel,symm_apply_apply,symm_apply_apply] at H
    exact H)

theorem visit_image (w : Frame T) :
    (Finset.range (Function.minimalPeriod (step P) w)).image (visit P w) =
      slots P (root P w) := by
  ext s
  simp only [Finset.mem_image,Finset.mem_range,slots,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨n,_,rfl⟩
    exact congrArg (proj P) (read_iterate P w n)
  · intro hs
    have H : reached P w (read P s) := by
      rw [hs]
      exact ⟨w,rfl,rfl⟩
    obtain ⟨v,hv,ho⟩ := H
    have hmem := mem_orbit P v
    rw [ho] at hmem
    obtain ⟨n,hn⟩ := hmem
    have hp := Function.minimalPeriod_pos_of_mem_periodicPts ((step_injective P).mem_periodicPts w)
    exact ⟨n % Function.minimalPeriod (step P) w,Nat.mod_lt _ hp,
      (congrArg pos (Function.iterate_mod_minimalPeriod_eq.trans hn)).trans hv⟩

theorem visit_inj (h : NoFlip P) (w : Frame T) :
    Set.InjOn (visit P w) ↑(Finset.range (Function.minimalPeriod (step P) w)) := by
  intro i hi j hj he
  have orbit_eq (n : ℕ) : orbit P ((step P)^[n] w) = orbit P w := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',orbit_step,ih]
  have hmem := mem_orbit P ((step P)^[i] w)
  rw [orbit_eq i, ← orbit_eq j] at hmem
  exact Function.iterate_injOn_Iio_minimalPeriod
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (returned P h hmem he)

theorem degree_period (h : NoFlip P) (w : Frame T) :
    degree P (root P w) = Function.minimalPeriod (step P) w := by
  rw [degree,← visit_image,Finset.card_image_of_injOn (visit_inj P h w),Finset.card_range]

theorem cycle (h : NoFlip P) (w : Frame T) :
    (step P)^[degree P (root P w)] w = w := by
  rw [degree_period P h]
  exact Function.iterate_minimalPeriod

theorem ring_sum (h : NoFlip P) (w : Frame T) {M : Type*} [AddCommMonoid M]
    (f : SlotAt T → M) :
    (∑ s ∈ slots P (root P w), f s) =
      ∑ n ∈ Finset.range (degree P (root P w)), f (visit P w n) := by
  rw [degree_period P h,← visit_image,Finset.sum_image (visit_inj P h w)]

end CFMPA.Cover.Ring
