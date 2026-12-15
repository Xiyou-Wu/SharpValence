import Lean_Code.Proofs.Family.Patterns
import Lean_Code.Proofs.Global.Two
import Lean_Code.Proofs.Global.Normalization
import Lean_Code.MainTheorem

/-! R2 Proposition 11.1 for arbitrary pairings with two edges. The
unnormalized energy comparison is unconditional on the extended solutions.
The final geometric application isolates the two volume identities. -/
noncomputable section
namespace CFMPA.Family.Two
open CFMP7 CFMP7.Cell CFMP7.Spec CFMP7.Realization CFMPA.Global Real Filter Topology
variable {T : Type} {P : Pairing T} (f : Edge P ≃ Bool)

def marks (t : T) : Finset (Fin 6) := Finset.univ.filter fun i => f (read P (t,i)) = true
def atMostTwo : Prop := ∀ t, (marks f t).card ≤ 2
def lv (s v : ℝ) (e : Edge P) := if f e then s else v

theorem lv_pull (t : T) (s v : ℝ) :
    pull P (lv f s v) t = Patterns.assign (marks f t) s v := by
  funext j
  simp [pull,lv,Patterns.assign,marks]

theorem lv_read (L : Edge P → ℝ) :
    lv f (L (f.symm true)) (L (f.symm false)) = L := by
  funext e
  obtain ⟨b,rfl⟩ := f.symm.surjective e
  cases b <;> simp [lv]

def base (N : ℕ → ℕ) (b s v : ℝ) :=
  (N 0:ℝ) * cov b ![v,v,v,v,v,v] + (N 1:ℝ) * cov b ![s,v,v,v,v,v] +
  (N 2:ℝ) * cov b ![s,s,v,v,v,v] - 2*π*(s+v)

variable [Fintype T]

def N (r : ℕ) := (Finset.univ.filter fun t => (marks f t).card = r).card
def q := (Finset.univ.filter fun t => Patterns.opp (marks f t)).card
def ordered : Prop := degree P (f.symm true) < degree P (f.symm false)

variable [Fintype (Edge P)]

theorem affine (h : atMostTwo f) (b s v : ℝ) :
    energy P (cov b) (lv f s v) = Change.objective (base (N f) b) b (q f) s v := by
  have E : (∑ e, lv f s v e) = s + v := by
    rw [← Equiv.sum_comp f.symm, Fintype.sum_bool]
    simp [lv]
  rw [energy,E]
  simp only [lv_pull,Patterns.block _ (h _) b s v,Finset.sum_add_distrib]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Change.objective,base,N,q]
  ring

theorem optimum (h : atMostTwo f) (ho : ordered f) (b : ℝ)
    {L : Edge P → ℝ} (g : Equations P L) :
    Change.optimum (base (N f) b) b (q f) (energy P (cov b) L / 2) := by
  refine ⟨L (f.symm true),L (f.symm false),g.1 _,two_lengths_order P f L g ho,?_,?_⟩
  · rw [← affine f h,lv_read,mul_div_cancel₀ _ two_ne_zero]
  · intro x y hy hx
    rw [← affine f h,mul_div_cancel₀ _ two_ne_zero]
    apply energy_minimum P b L g.1 g.2
    intro e
    change 0 ≤ lv f x y e
    unfold lv
    split
    · exact (hy.trans hx).le
    · exact hy.le

variable {U : Type} {R : Pairing U} (g : Edge R ≃ Bool) [Fintype U] [Fintype (Edge R)]

theorem increasing (hf : atMostTwo f) (hg : atMostTwo g) (of' : ordered f) (og : ordered g)
    (same : N f = N g) (more : q f < q g) (b : ℝ)
    {L : Edge P → ℝ} {M : Edge R → ℝ} (hL : Equations P L) (hM : Equations R M) :
    energy P (cov b) L / 2 < energy R (cov b) M / 2 := by
  have H := optimum f hf of' b hL
  rw [same] at H
  exact Change.increasing H (optimum g hg og b hM) (by exact_mod_cast more)

theorem ex_main_dual (hf : atMostTwo f) (hg : atMostTwo g) (of' : ordered f) (og : ordered g)
    (same : N f = N g) (more : q f < q g) (v : ℝ)
    {L : Edge P → ℝ} {M : Edge R → ℝ} (hL : Equations P L) (hM : Equations R M) :
    (∑ t, dualValue v (pull P L t)) < ∑ t, dualValue v (pull R M t) := by
  have H := increasing f g hf hg of' og same more (2*v) hL hM
  rw [energy_dual P v hL,energy_dual R v hM] at H
  linarith

theorem ex_main_normalized (hf : atMostTwo f) (hg : atMostTwo g) (of' : ordered f) (og : ordered g)
    (same : N f = N g) (more : q f < q g) (v : ℝ) (V : Six → ℝ)
    (hd : ∀ x ∈ Hessian.domain, HasFDerivAt V (schlafli x) x)
    (hl : Tendsto (fun t => V (fun _ => t)) (𝓝[>] (0:ℝ)) (𝓝 v))
    {L : Edge P → ℝ} {M : Edge R → ℝ} (hL : Geometry P L) (hM : Geometry R M) :
    (∑ t, V (pull P L t)) < ∑ t, V (pull R M t) := by
  have H := increasing f g hf hg of' og same more (2*v)
    (geometry_equations _ hL) (geometry_equations _ hM)
  rw [energy_normalized P v V hd hl hL,energy_normalized R v V hd hl hM] at H
  linarith

end CFMPA.Family.Two
