import Lean_Code.Proofs.Descent.OctGlue

/-! R2 line 116. The original edge classes are precisely the ideal
vertex classes under the actual isometries of opened lateral faces,
including repeated readings and self-pairings. -/
noncomputable section
namespace CFMPA.Oct.Opening
open CFMPA.Density CFMP7 CFMP7.Realization CFMP7.Spec Set Real MeasureTheory
open CFMP7.Descent.Rigidity
open scoped Classical

abbrev Ideal := {y : Param // y ∈ oct ∧ prod y y = 1}
abbrev Solid := {y : Param // y ∈ oct ∧ prod y y < 1}

def six : Fin 6 ≃ Ideal := Equiv.ofBijective
  (fun u => ⟨tip u,tip_mem u,tip_ideal u⟩) (by
    constructor
    · exact fun _ _ e => tip_injective (congrArg Subtype.val e)
    intro y
    obtain ⟨u,hu⟩ := (ideal_corners y.property.1).mp y.property.2
    exact ⟨u,Subtype.ext hu⟩)

def moveSolid (σ : Equiv.Perm Idx) (y : Solid) : Solid :=
  ⟨relabel σ y.val,(poly_iff _ _).mpr y.property.1,(prod_eq _ _ _).trans_lt y.property.2⟩

def position (y : Solid) := hyper y.val y.property.2

theorem actual_isometry (σ : Equiv.Perm Idx) (x y : Solid) :
    hypDist (position (moveSolid σ x)) (position (moveSolid σ y)) =
    hypDist (position x) (position y) := isometry σ _ _ _ _

variable {T : Type} (P : Pairing T)

/-- Each lateral dart has exactly its specified partner. -/
def mate (f : T × Idx) := (P.mate f.1 f.2,P.label f.1 f.2 f.2)

theorem mate_involution : Function.Involutive (mate P) := by
  rintro ⟨t,i⟩
  simp [mate,P.reverse,P.invLabel]

theorem mate_free (f : T × Idx) : mate P f ≠ f :=
  fun h => (P.free f.1 f.2).elim (fun ne => ne (congrArg Prod.fst h))
    (fun ne => ne (congrArg Prod.snd h))

/-- The extension is an involution after moving to the partnered dart. -/
def across (f : T × Idx) (y : Solid) := moveSolid (P.label f.1 f.2) y

theorem across_twice (f : T × Idx) (y : Solid) : across P (mate P f) (across P f y) = y := by
  apply Subtype.ext
  change relabel (P.label (P.mate _ _) (P.label _ _ _)) (relabel _ y.val) = y.val
  rw [P.invLabel,undo]

theorem across_face (f : T × Idx) (y : Solid) :
    (across P f y).val ∈ face (mate P f).2 false ↔ y.val ∈ face f.2 false :=
  side_iff _ _ _ _

inductive Fold : T × Solid → T × Solid → Prop
  | join (f : T × Idx) (y : Solid) (hy : y.val ∈ face f.2 false) :
    Fold (f.1,y) ((mate P f).1,across P f y)

abbrev Opened := Quot (Fold P)

/-- The same side isometries on the six ideal points. -/
def IdealStep (x y : T × Ideal) : Prop :=
  ∃ i, x.2.val ∈ face i false ∧ P.mate x.1 i = y.1 ∧
    relabel (P.label x.1 i) x.2.val = y.2.val

def identify (T : Type) := Equiv.prodCongr (Equiv.refl T) six

theorem step_iff (x y : SlotAt T) : IdealStep P (identify T x) (identify T y) ↔ Across P x y := by
  constructor
  · rcases x with ⟨t,u⟩
    rcases y with ⟨w,v⟩
    change (∃ i, tip u ∈ face i false ∧ P.mate t i = w ∧
        relabel (P.label t i) (tip u) = tip v) → _
    rintro ⟨i,hi,rfl,he⟩
    have hu : ∀ a, (Slot.endpoints a).1 ≠ (Slot.endpoints a).2 ∧
        Glue.index (Slot.endpoints a).1 (Slot.endpoints a).2 = a := by decide
    have ne := (hu u).1
    have h := (face_tip _ _ _).mp hi
    have a : (Slot.endpoints u).1 ≠ i := fun e => Bool.false_ne_true (h.mpr (.inl e))
    have b : (Slot.endpoints u).2 ≠ i := fun e => Bool.false_ne_true (h.mpr (.inr e))
    have h' := carries_tip (P.label t i) ne
    rw [(hu u).2] at h'
    have hh := Across.face (P := P) t i _ _ a b ne
    rwa [(hu u).2,tip_injective (h'.symm.trans he)] at hh
  intro h
  cases h with
  | face t i j k ji ki jk =>
    refine ⟨i,?_,rfl,carries_tip _ jk⟩
    change tip (Glue.index j k) ∈ face i false
    exact ⟨tip_mem _,by rw [tip_pair _ _ jk,if_neg (not_or.mpr ⟨ji,ki⟩)]; rfl⟩

def classes : Edge P ≃ Quot (IdealStep P) where
  toFun := Quot.map (identify T) (fun _ _ h => (step_iff P _ _).mpr h)
  invFun := Quot.map (identify T).symm (fun x y h => (step_iff P _ _).mp (by simpa using h))
  left_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ s => exact congrArg (Quot.mk (Across P)) ((identify T).symm_apply_apply s)
  right_inv := by
    intro x
    induction x using Quot.inductionOn with
    | _ s => exact congrArg (Quot.mk (IdealStep P)) ((identify T).apply_symm_apply s)

def openedVolume {T : Type} [Fintype T] (_P : Pairing T) :=
  ∑ _t : T, ∫ y in oct, rho y

theorem opened_volume [Fintype T] : openedVolume P = Fintype.card T * v8 := by
  simp [openedVolume,v8_eq]

end CFMPA.Oct.Opening
