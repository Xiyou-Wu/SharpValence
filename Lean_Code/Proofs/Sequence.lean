import Lean_Code.Proofs.Orders
import Lean_Code.Proofs.Global.Minimal
import Lean_Code.Proofs.Hessian.Disagreement

/-! R2, end of §9 and Proposition 10.3. All limits and constants below
are uniform in the number of tetrahedra and the maximum valence. -/
noncomputable section
namespace CFMPA
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Volume CFMPA.Oct CFMPA.Local
open Filter Topology Real

def excess {T : Type} [Fintype T] (P : Pairing T) (L : Edge P → ℝ) :=
  physical P L - ∑ t, angleVolume (beta P t)

theorem disagreement_full : ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)],
    Review.NoReturn P → Seven P → ∀ L, Geometry P L →
      c * S P ≤ excess P L ∧ excess P L ≤ C * S P := by
  obtain ⟨c,C,hc,hC,h⟩ := disagreement_uniform
  refine ⟨c,c+C,hc,by linarith,?_⟩
  intro T inst P inst' hn hs L g
  have hn' : 0 ≤ S P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [excess,← loss_eq P hs g]
  exact ⟨(h P hn hs L g v8).1,(h P hn hs L g v8).2.trans
    (mul_le_mul_of_nonneg_right (by linarith) hn')⟩

theorem disagreement_limit : ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)] (m : ℝ),
      M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) → Seven P →
      ∀ L, Geometry P L → |excess P L - S P/4| ≤ C/m^2*S P := by
  obtain ⟨M,C,hM,hC,h⟩ := disagreement_asymptotic
  refine ⟨M,C,hM,hC,?_⟩
  intro T inst P inst' m hm hd hs L g
  rw [excess,← loss_eq P hs g]
  exact h P m hm hd hs L (geometry_equations P g) v8

namespace Complexity
def mass {T : Type} [Fintype T] (P : Pairing T) [Fintype (Edge P)] :=
  ∑ e, 1/(degree P e : ℝ)

theorem relative_deficit :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ {U : Type} [Fintype U] (P : Pairing U) [Fintype (Edge P)] (m : ℝ),
    M ≤ m → (∀ e, m ≤ (degree P e : ℝ)) → ∀ L, Geometry P L →
      |(Fintype.card U * v8 - physical P L) - π^2 * mass P| ≤ C/m^2 * mass P := by
  obtain ⟨M,C,hM,hC,h⟩ := all_orders
  refine ⟨M,C * (2*π)^4 / 3,hM,by positivity,?_⟩
  intro U inst P inst' m hm hd L g
  have hm' := hM.trans_le hm
  have a := h P (fun e => hm.trans (hd e)) L g
  have hz : Volume.Series.summand P 0 = (2*π)^2 * mass P := by
    simp only [Volume.Series.summand,a.zero,Nat.cast_zero,zero_add,div_one,mul_one,mass,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hp := deg_pos P e
    unfold ell
    field_simp
  have he := a.tail 0
  norm_num [Finset.sum_range_one,hz] at he
  rw [show (Fintype.card U * v8 - physical P L) - π^2 * mass P =
      -(physical P L - (Fintype.card U * v8 - 1/4 * ((2*π)^2 * mass P))) by ring,abs_neg]
  refine he.trans ?_
  unfold mass
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e _
  have hp := deg_pos P e
  have hu := pow_le_pow_left₀ hm'.le (hd e) 2
  field_simp
  exact hu

theorem eventual_gap {U : ℕ → Type} [∀ i, Fintype (U i)] (P : ∀ i, Pairing (U i))
    [∀ i, Fintype (Edge (P i))] (m : ℕ → ℝ)
    (L : ∀ i, Edge (P i) → ℝ) (g : ∀ i, Geometry (P i) (L i))
    (hd : ∀ i e, m i ≤ (degree (P i) e : ℝ)) (hm : Tendsto m atTop atTop)
    (hs : limsup (fun i => ENNReal.ofReal (mass (P i))) atTop <
      ENNReal.ofReal (v8 / π^2)) :
    ∀ᶠ i in atTop, Fintype.card (U i)*v8 - physical (P i) (L i) < v8 := by
  obtain ⟨M,C,hM,hC,H⟩ := relative_deficit
  obtain ⟨b,hb,hb'⟩ := exists_between hs
  have hbt : b ≠ ⊤ := (hb'.trans (ENNReal.ofReal_lt_top)).ne
  have hp : 0 < b.toReal := ENNReal.toReal_pos (bot_le.trans_lt hb).ne' hbt
  have hb₀ : b.toReal < v8 / π^2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (div_pos Density.oct_pos (by positivity)),
      ENNReal.ofReal_toReal hbt]
    exact hb'
  have hh : Tendsto (fun i => (π^2 + C/(m i)^2) * b.toReal) atTop (𝓝 (π^2*b.toReal)) := by
    simpa using (tendsto_const_nhds (x := π^2) |>.add
      (((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hm).const_div_atTop C)).mul_const b.toReal
  have hl : π^2*b.toReal < v8 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < π^2)).mp hb₀
  filter_upwards [eventually_lt_of_limsup_lt hb,hm.eventually (eventually_ge_atTop M),
    hh.eventually (gt_mem_nhds hl)] with i hi hi' hlt
  have hi₀ : mass (P i) < b.toReal := by
    rwa [← ENNReal.ofReal_lt_ofReal_iff hp, ENNReal.ofReal_toReal hbt]
  have ha := (abs_le.mp (H (P i) (m i) hi' (hd i) _ (g i))).2
  have hu := mul_le_mul_of_nonneg_left hi₀.le (show 0 ≤ π^2+C/(m i)^2 by positivity)
  linarith only [ha,hu,hlt]

end Complexity
end CFMPA
