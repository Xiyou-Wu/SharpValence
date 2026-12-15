import Lean_Code.Proofs.Global.Cone

/-! R2 §3. Coordinates on the closed half-star at a vertex. -/
noncomputable section
namespace CFMPA.Corner
open CFMP7 CFMP7.Ball Finset Cone
open scoped Classical
variable {V : Type} [Fintype V] {D : Ball.Complex V} {x : V} (e : Δ ≃ₜ ↥(link D x))

theorem pair_le {p : V → ℝ} (hp : p ∈ body D) {i j : V} (h : i ≠ j) :
    p i + p j ≤ 1 := by
  rw [← sum_pair h,← hp.2.1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp.1 i)

def draw (z : Z) (i : V) := (if i = x then (1 + t z) / 2 else 0) +
  ((1 - t z) / 2) * (e z.2).val i

theorem draw_cont : Continuous (draw e) := by
  have ht : Continuous t := continuous_subtype_val.comp continuous_fst
  apply continuous_pi
  intro i
  have h : Continuous (fun z : Z => (e z.2).val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp (e.continuous.comp continuous_snd))
  unfold draw
  split_ifs <;> apply Continuous.add _ (Continuous.mul _ h) <;> fun_prop

theorem draw_x (z : Z) : draw e z x = (1 + t z) / 2 := by
  obtain ⟨_,_,_,_,_,h,_⟩ := (e z.2).property
  simp [draw,h]

theorem draw_body (z : Z) : draw e z ∈ body D := by
  obtain ⟨s,hs,hx,h,h1,_,hm⟩ := (e z.2).property
  refine ⟨?_,?_,s,hs,?_⟩
  · intro i
    exact add_nonneg (by split <;> linarith [t0 z]) (mul_nonneg (by linarith [t1 z]) (h i))
  · simp only [draw,sum_add_distrib,← mul_sum,h1,sum_ite_eq',mem_univ,if_true]
    ring
  · intro i hi
    by_cases he : i = x
    · exact he.symm ▸ hx
    · exact hm i (by intro h0; simp [draw,he,h0] at hi)

theorem draw_ker (z w : Z) :
    draw e z = draw e w ↔ t z = t w ∧ (t z = 1 ∨ z.2 = w.2) := by
  constructor
  · intro he
    have hh := congrFun he x
    rw [draw_x,draw_x] at hh
    have ht : t z = t w := by linarith
    refine ⟨ht,or_iff_not_imp_left.mpr fun hn => e.injective (Subtype.ext (funext fun i => ?_))⟩
    have h := congrFun he i
    simp only [draw,← ht,add_right_inj] at h
    exact mul_left_cancel₀ (by intro hh'; apply hn; linarith) h
  · rintro ⟨ht,h|h⟩ <;> funext i <;> simp [draw,← ht,h]

theorem draw_cut_ker (z w : Z) :
    draw e z = draw e w ↔ draw e (cut z) = draw e (cut w) := by
  rw [draw_ker,← cut_ker]
  refine ⟨congrArg (draw e),fun h => ?_⟩
  have hh := (draw_ker e _ _).mp h
  exact Prod.ext (Subtype.ext hh.1) (hh.2.resolve_left (by linarith [cut_cap z]))

theorem draw_cut_eq (z : Z) {p : V → ℝ} (hp : p x ≤ 1/2) :
    p = draw e z ↔ p = draw e (cut z) := by
  constructor
  · intro h
    rw [h,draw_x] at hp
    rwa [cut_zero _ (by linarith [t0 z])]
  · intro h
    rw [h,draw_x] at hp
    have hz := (cut_zero_iff z).mp (by linarith [t0 (cut z)])
    rwa [cut_zero _ hz] at h

theorem draw_surj {p : V → ℝ} (hp : p ∈ body D) (hx : 1/2 ≤ p x) :
    ∃ z, draw e z = p := by
  have h1 : p x ≤ 1 := (single_le_sum (f := p) (fun i _ => hp.1 i) (mem_univ x)).trans_eq hp.2.1
  let u : ↥(Set.Icc (0:ℝ) 1) := ⟨2 * p x - 1,by constructor <;> linarith⟩
  rcases h1.eq_or_lt with he|hl
  · let z : Z := (u,⟨![1,0,0],by
      constructor
      · intro i; fin_cases i <;> simp
      · simp [Fin.sum_univ_three]⟩)
    have hz : t z = 1 := by change 2 * p x - 1 = _; linarith
    refine ⟨z,funext fun i => ?_⟩
    by_cases hi : i = x
    · rw [hi,draw_x,hz,he]; norm_num
    have hi0 : p i = 0 := by linarith [pair_le hp hi,hp.1 i]
    simp [draw,hi,hz,hi0]
  · let q (i : V) := (p i - (if i = x then p x else 0)) / (1 - p x)
    have h0 : 0 < 1 - p x := by linarith
    obtain ⟨s,hs,hm⟩ := hp.2.2
    have hq : q ∈ link D x := by
      refine ⟨s,hs,hm _ (by linarith),?_,?_,by simp [q],?_⟩
      · intro i
        apply div_nonneg _ h0.le
        split
        · subst i; simp
        · simpa using hp.1 i
      · simp only [q,← sum_div,sum_sub_distrib,hp.2.1,sum_ite_eq',mem_univ,if_true]
        exact div_self h0.ne'
      · intro i hi
        by_cases he : i = x
        · exact he.symm ▸ hm x (by linarith)
        exact hm i (by intro h; simp [q,he,h] at hi)
    let z : Z := (u,e.symm ⟨q,hq⟩)
    have hz : t z = 2 * p x - 1 := rfl
    have he : (e z.2).val = q := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨z,funext fun i => ?_⟩
    by_cases hi : i = x
    · rw [hi,draw_x,hz]; ring
    simp only [draw,if_neg hi,zero_add,hz,he,q,sub_zero]
    rw [show (1 - (2 * p x - 1)) / 2 = 1 - p x by ring,mul_div_cancel₀ _ h0.ne']

end CFMPA.Corner
