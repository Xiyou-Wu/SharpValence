import Lean_Code.Proofs.Volume.Local
import Lean_Code.Proofs.Local.Average
import Lean_Code.Proofs.Global.Energy

/-! R2, global sums over occurrences. Face connectivity is only used for
the rigidity of the equality case. No orientability assumption. -/
noncomputable section
namespace CFMPA.Volume
open Real CFMP7 CFMP7.Realization CFMP7.Spec CFMPA.Local CFMPA.Global

variable {T : Type} (P : Pairing T)

def FaceConnected := ∀ t u : T, Relation.ReflTransGen (fun v w => ∃ i, P.mate v i = w) t u

theorem constant_of_local {α : Type} (conn : FaceConnected P) (f : Edge P → α)
    (h : ∀ t i j, f (read P (t,i)) = f (read P (t,j))) (e k : Edge P) : f e = f k := by
  obtain ⟨⟨t,i⟩,rfl⟩ := onto P e
  obtain ⟨⟨u,j⟩,rfl⟩ := onto P k
  have step (v : T) (l : Idx) : f (read P (v,0)) = f (read P (P.mate v l,0)) := by
    have hex : ∀ l : Fin 4, ∃ a b : Fin 4, a ≠ l ∧ b ≠ l ∧ a ≠ b := by decide
    obtain ⟨a,b,ha,hb,hab⟩ := hex l
    exact (h v 0 (Glue.index a b)).trans
      ((congrArg f (Quot.sound (Across.face (P:=P) v l a b ha hb hab))).trans (h _ _ 0))
  have he : f (read P (t,0)) = f (read P (u,0)) := by
    induction conn t u with
    | refl => rfl
    | tail _ hz ih =>
      obtain ⟨l,rfl⟩ := hz
      exact ih.trans (step _ l)
  exact (h t i 0).trans (he.trans (h u 0 j))

variable [Fintype T]

def beta (t : T) := pull P (ell P) t
def square (t : T) : Six := fun i => beta P t i ^ 2

theorem beta_mem (sev : Seven P) (t : T) (i : I) : beta P t i ∈ range7 := by
  refine ⟨(ell_pos P (read P (t,i))).le, ?_⟩
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
  exact_mod_cast sev (read P (t,i))

theorem ell_injective {e k : Edge P} (h : ell P e = ell P k) :
    degree P e = degree P k := by
  rw [ell,ell,div_eq_div_iff (deg_pos P e).ne' (deg_pos P k).ne'] at h
  exact_mod_cast (mul_left_cancel₀ (by positivity : 2*π ≠ 0) h).symm

theorem D_zero_global (conn : FaceConnected P) :
    (∑ t, D (square P t)) = 0 ↔ ∀ e k, degree P e = degree P k := by
  constructor
  · intro h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => D_nonneg (square P t))).mp h
    apply constant_of_local P conn
    intro t i j
    apply ell_injective
    have he := (D_zero_iff (square P t)).mp (hz t (Finset.mem_univ _)) i j
    unfold square beta pull at he
    nlinarith only [he,ell_pos P (read P (t,i)),ell_pos P (read P (t,j))]
  · intro h
    apply Finset.sum_eq_zero
    intro t _
    apply (D_zero_iff _).mpr
    intro i j
    unfold square beta pull ell
    rw [h (read P (t,i)) (read P (t,j))]

variable [Fintype (Edge P)]

theorem occurrences (f : Edge P → ℝ) :
    (∑ t, ∑ i, f (read P (t,i))) = ∑ e, (degree P e : ℝ)*f e := by
  simpa [pull,degree,mul_comm] using sum_slots P f (fun _ => 1)

theorem degree_sum : (∑ e, (degree P e : ℝ)) = 6 * Fintype.card T := by
  simpa [mul_comm] using (occurrences P (fun _ => 1)).symm

def obj (c : Six → ℝ) (β x : Six) := (c x - ∑ i, x i * β i)/2

theorem obj_total (c : Six → ℝ) (L : Edge P → ℝ) :
    (∑ t, obj c (beta P t) (pull P L t)) = energy P c L / 2 := by
  have h : (∑ t, ∑ i, pull P L t i * beta P t i) = 2*π * ∑ e, L e := by
    change (∑ t, ∑ i, (fun e => L e * ell P e) (read P (t,i))) = _
    rw [occurrences P (fun e => L e * ell P e), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hp := deg_pos P e
    unfold ell
    field_simp
  unfold obj energy
  rw [← Finset.sum_div,Finset.sum_sub_distrib,h]

theorem obj_min {c : Six → ℝ} (hc : ConvexOn ℝ orthant c)
    (hd : ∀ x : Six, (∀ i, 0 < x i) → HasFDerivAt c (angleForm x) x)
    {β x y : Six} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 ≤ y i) (hα : angle x = β) :
    obj c β x ≤ obj c β y := by
  have h := support hc (x:=x) (y:=y) (fun i => (hx i).le) hy (hd x hx)
  simp only [angleForm_apply,hα,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at h
  unfold obj
  linarith

def avgReg (F : Six → ℝ) := (∑ e, (degree P e : ℝ)*regular F (ell P e))/6

theorem avgReg_eq (F : Six → ℝ) : avgReg P F = ∑ t, (∑ i, regular F (beta P t i))/6 := by
  rw [avgReg,← Finset.sum_div,← occurrences P (fun e => regular F (ell P e))]
  rfl

theorem sum300 {F : Six → ℝ} {G : I → Six → ℝ} {H : I → I → Six → ℝ}
    (df : DAlong baseZ 2 F G) (dg : ∀ i, DAlong baseZ 2 (G i) (H i))
    (hm : GramMixed H)
    (hs : ∀ t ∈ Set.Icc baseZ 2, ∀ i j, G i (diag t) = G j (diag t))
    (sev : Seven P) :
    (∑ t, D (square P t))/300 ≤ (∑ t, vol F (beta P t)) - avgReg P F ∧
    ((∑ t, vol F (beta P t)) - avgReg P F = (∑ t, D (square P t))/300 →
      ∀ t i j, beta P t i = beta P t j) := by
  let f (t : T) := vol F (beta P t) - (∑ i, regular F (beta P t i))/6 - D (square P t)/300
  have h (t : T) := local300 df dg hm hs (beta_mem P sev t)
  have hn (t : T) (_ : t ∈ Finset.univ) : 0 ≤ f t := sub_nonneg.mpr (h t).1
  have he : (∑ t, f t) = (∑ t, vol F (beta P t)) - avgReg P F - (∑ t, D (square P t))/300 := by
    simp only [f,Finset.sum_sub_distrib,Finset.sum_div,avgReg_eq]
  constructor
  · linarith only [he, Finset.sum_nonneg hn]
  · intro h₀ t
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (by linarith only [he,h₀]) t (Finset.mem_univ _)
    exact (h t).2.mp (sub_eq_zero.mp hh)

end CFMPA.Volume
