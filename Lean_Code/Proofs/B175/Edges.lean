import Lean_Code.Proofs.B175.Core
import Lean_Code.Proofs.B175.Left
import Lean_Code.Proofs.B175.Right
import Lean_Code.Proofs.B175.Tree
import Lean_Code.Proofs.B175.Tag

/-! Exact quotient-edge indexing for the 175-tetrahedron pairing.
The numerical equation residual is kept separate. The sum formula is valid
for every real-valued function of a projected block and local slot. -/
noncomputable section
namespace CFMPA.B175
open CFMP7 CFMP7.Realization CFMP7.Spec
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def edgeTag : Spec.Edge P → Tag := Quot.lift tag (across_tag checkTag_ok)
def weightId (e : Spec.Edge P) : Label := (edgeTag e).1

theorem tag_read (s : Slot) : edgeTag (read P s) = tag s := rfl
theorem weight_read (t : Tet) (i : Fin 6) : weightId (read P (t,i)) = proj (drop t) i := rfl

theorem tag_valid (e : Spec.Edge P) : validTag (edgeTag e) := by
  obtain ⟨s,rfl⟩ := onto P e
  exact (left_ok checkLeft_ok s).1

theorem tag_injective : Function.Injective edgeTag := by
  intro e f eq
  obtain ⟨s,rfl⟩ := onto P e
  obtain ⟨t,rfl⟩ := onto P f
  rw [tag_read,tag_read] at eq
  rw [to_root checkLeft_ok checkTag_ok checkTree_ok s,
      to_root checkLeft_ok checkTag_ok checkTree_ok t,eq]

def lift (e : Spec.Edge P) (j : Fin (deg (weightId e))) : Slot :=
  select (edgeTag e) j.val

theorem read_lift (e : Spec.Edge P) (j : Fin (deg (weightId e))) :
    read P (lift e j) = e := by
  apply tag_injective
  exact (right_ok checkRight_ok _ (tag_valid e) _ j.isLt).1

theorem lift_base (e : Spec.Edge P) (j : Fin (deg (weightId e))) :
    (drop (lift e j).1,(lift e j).2) = pick (weightId e) j :=
  (right_ok checkRight_ok _ (tag_valid e) _ j.isLt).2.2

theorem lift_inj (e : Spec.Edge P) : Function.Injective (lift e) := by
  intro i j h
  have H (k : Fin (deg (weightId e))) : rank (lift e k) = k.val :=
    (right_ok checkRight_ok _ (tag_valid e) _ k.isLt).2.1
  exact Fin.ext ((H i).symm.trans ((congrArg rank h).trans (H j)))

theorem lift_image (e : Spec.Edge P) : Finset.univ.image (lift e) = slots P e := by
  ext s
  simp only [Finset.mem_image,slots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact read_lift e j
  · rintro rfl
    have H := (left_ok checkLeft_ok s).2
    exact ⟨⟨rank s,H.1⟩,H.2⟩

theorem degree_eq (e : Spec.Edge P) : degree P e = deg (weightId e) := by
  rw [degree,← lift_image,Finset.card_image_of_injective _ (lift_inj e),
    Finset.card_univ,Fintype.card_fin]

theorem low (e : Spec.Edge P) : 6 ≤ degree P e :=
  (deg_info (weightId e)).1.trans_eq (degree_eq e).symm

theorem high : ∃ e, 7 ≤ degree P e := by
  refine ⟨read P (174,1),?_⟩
  rw [degree_eq,weight_read]
  decide +kernel

theorem regular_drop (e : Spec.Edge P) : ∃ t i, drop t ≠ 174 ∧ read P (t,i) = e := by
  let j : Fin (deg (weightId e)) := ⟨0,lt_of_lt_of_le (by decide : 0 < 6) (deg_info _).1⟩
  refine ⟨(lift e j).1,(lift e j).2,?_,read_lift e j⟩
  have H : drop (lift e j).1 = (pickNat (weightId e) 0).1 := congrArg Prod.fst (lift_base e j)
  rw [H]
  exact fun eq => (deg_info (weightId e)).2.2 (congrArg Fin.val eq)

theorem regular (e : Spec.Edge P) : ∃ t i, t.val ≠ 174 ∧ read P (t,i) = e := by
  obtain ⟨t,i,h,he⟩ := regular_drop e
  exact ⟨t,i,fun eq => h (Fin.ext eq),he⟩

theorem sum_rule (e : Spec.Edge P) (V : Base → Fin 6 → ℝ) :
    (∑ s ∈ slots P e, V (drop s.1) s.2) =
    ∑ n : Fin (deg (weightId e)), V (pick (weightId e) n).1 (pick (weightId e) n).2 := by
  rw [← lift_image,Finset.sum_image (lift_inj e).injOn]
  exact Finset.sum_congr rfl fun n _ =>
    congrArg (fun s : Base × Fin 6 => V s.1 s.2) (lift_base e n)

end CFMPA.B175

#print axioms CFMPA.B175.weight_read
#print axioms CFMPA.B175.degree_eq
#print axioms CFMPA.B175.low
#print axioms CFMPA.B175.high
#print axioms CFMPA.B175.regular_drop
#print axioms CFMPA.B175.sum_rule
