import Lean_Code.Interfaces.Sheets

/-! Face transit is constant on every entire lateral face by uniqueness
of the lift. The resulting permutation on the two sheets respects
the inverse face matching. -/
noncomputable section
namespace CFMPA.Review.Sheets
open CFMP7 CFMP7.Realization CFMP7.Kernel Topology Equiv Set
open CFMPA.Descent.PathMetric
open scoped Classical
variable {U : Type} {R : Pairing U} {Y : Type} [TopologicalSpace Y] {p : Y → FixedCore R}
  (S : Sheets R p)

abbrev Side (i : Idx) := {x : Vec // Block standard x ∧ x i = 0}

theorem connected (i : Idx) : PreconnectedSpace (Side i) := by
  apply isPreconnected_iff_preconnectedSpace.mp
  suffices Convex ℝ {x : Vec | Block standard x ∧ x i = 0} from this.isPreconnected
  intro x hx y hy a b ha hb he
  refine ⟨block_convex standard hx.1 hy.1 ha hb he,?_⟩
  simp [hx.2,hy.2]

abbrev input {i : Idx} (x : Side i) : BlockPoint := ⟨x.val,x.property.1⟩

abbrev output (R : Pairing U) (t : U) {i : Idx} (x : Side i) : BlockPoint :=
  input (((standard_compatible R) t i).faceEquiv x)

theorem input_cont (i : Idx) : Continuous (@input i) := continuous_subtype_val.subtype_mk _

theorem output_cont (t : U) (i : Idx) : Continuous (@output U R t i) := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun j => (continuous_apply ((R.label t i).symm j)).comp continuous_subtype_val

theorem match_face (t : U) (b : Bool) (i : Idx) :
    ∃ a : Bool, ∀ x : Side i, S.lift t b (input x) =
      S.lift (R.mate t i) a (output R t x) := by
  letI : PreconnectedSpace (Side i) := connected i
  obtain ⟨x⟩ := face_nonempty standard i
  obtain ⟨a,ha⟩ := S.all (R.mate t i) (output R t x) (S.lift t b (input x))
    ((S.proj _ _ _).trans (glued_pair (standard_compatible R) t i x))
  have eq := S.cover.eq_of_comp_eq
    ((S.cont t b).comp (input_cont i))
    ((S.cont (R.mate t i) a).comp (output_cont (R := R) t i))
    (funext fun z => (S.proj _ _ _).trans
      ((glued_pair (standard_compatible R) t i z).trans (S.proj _ _ _).symm)) x ha.symm
  exact ⟨a,fun z => congrFun eq z⟩

def transit (t : U) (b : Bool) (i : Idx) : Bool := Classical.choose (S.match_face t b i)

theorem transit_eq (t : U) (b : Bool) (i : Idx) (x : Side i) :
    S.lift t b (input x) = S.lift (R.mate t i) (S.transit t b i) (output R t x) :=
  Classical.choose_spec (S.match_face t b i) x

theorem transit_reverse (t : U) (b : Bool) (i : Idx) :
    S.transit (R.mate t i) (S.transit t b i) (R.label t i i) = b := by
  obtain ⟨x⟩ := face_nonempty standard i
  let y := ((standard_compatible R) t i).faceEquiv x
  have H := (S.transit_eq t b i x).trans
    (S.transit_eq (R.mate t i) (S.transit t b i) (R.label t i i) y)
  have he : output R (R.mate t i) y = input x := by
    apply Subtype.ext
    change move (R.label (R.mate t i) (R.label t i i)) (move (R.label t i) x.val) = _
    rw [R.invLabel]
    funext j
    simp [move]
  rw [R.reverse,he] at H
  exact S.inj t (input x) H.symm

def pairing : Pairing (U × Bool) where
  mate u i := (R.mate u.1 i,S.transit u.1 u.2 i)
  label u i := R.label u.1 i
  reverse u i := Prod.ext (R.reverse u.1 i) (S.transit_reverse u.1 u.2 i)
  invLabel u i := R.invLabel u.1 i
  free u i := (R.free u.1 i).imp (fun h e => h (congrArg Prod.fst e)) id

def project : FixedCore S.pairing → Y :=
  Quot.lift (fun u => S.lift u.1.1 u.1.2 u.2) (by
    rintro _ _ ⟨⟨t,b⟩,i,x⟩
    exact S.transit_eq t b i x)

theorem project_cont : Continuous S.project :=
  continuous_quot_lift _ (continuous_sigma_iff.mpr (fun u => S.cont u.1 u.2))

theorem project_cover (z : FixedCore S.pairing) :
    p (S.project z) ∈ Spec.boundary (standard_compatible R) ↔
      z ∈ Spec.boundary (standard_compatible S.pairing) := by
  obtain ⟨⟨⟨t,b⟩,x⟩,rfl⟩ := Quot.exists_rep z
  change p (S.lift t b x) ∈ _ ↔ pt S.pairing (t,b) x ∈ _
  rw [S.proj]
  exact (point_boundary (standard_compatible R) t x).trans
    (point_boundary (standard_compatible S.pairing) (t,b) x).symm

end CFMPA.Review.Sheets
#print axioms CFMPA.Review.Sheets.project_cover
