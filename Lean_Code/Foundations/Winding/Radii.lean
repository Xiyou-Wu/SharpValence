import Lean_Code.Foundations.Winding.Perron
import Lean_Code.Foundations.Winding.TangentAngles

/-! R2. Radius existence for disk triangulations under the two Euler
inequalities. No topological fixed point theorem is required. -/
namespace CFMP7.Winding.Radii
open Real
open scoped Classical
noncomputable section

structure Tri (V : Type) where
  a : V
  b : V
  c : V

variable {V : Type} {S : Finset V} {r : V → ℝ} {e : ℝ}

def Tri.inside (t : Tri V) (S : Finset V) := t.a ∈ S ∧ t.b ∈ S ∧ t.c ∈ S
def Tri.meets (t : Tri V) (S : Finset V) := t.a ∈ S ∨ t.b ∈ S ∨ t.c ∈ S

def part (S : Finset V) (r : V → ℝ) (i j k : V) :=
  if i ∈ S then corner (r i) (r j) (r k) else 0

def Tri.mass (t : Tri V) (S : Finset V) (r : V → ℝ) :=
  part S r t.a t.b t.c + part S r t.b t.c t.a + part S r t.c t.a t.b

def contrib (x i j k : V) (r : V → ℝ) :=
  if x = i then corner (r i) (r j) (r k) else 0

def Tri.ang (t : Tri V) (x : V) (r : V → ℝ) :=
  contrib x t.a t.b t.c r + contrib x t.b t.c t.a r + contrib x t.c t.a t.b r

def total (F : Finset (Tri V)) (x : V) (r : V → ℝ) :=
  ∑ t ∈ F, t.ang x r

theorem mass_sum (F : Finset (Tri V)) (S : Finset V) (r : V → ℝ) :
    ∑ i ∈ S, total F i r = ∑ t ∈ F, t.mass S r := by
  unfold total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp [Tri.mass,part,Tri.ang,contrib,Finset.sum_add_distrib]

theorem total_continuous (F : Finset (Tri V)) (x : V) (hr : ∀ i, 0 < r i) :
    ContinuousAt (total F x) r := by
  have hc (i j k : V) : ContinuousAt (contrib x i j k) r := by
    unfold contrib
    by_cases h : x = i
    · simp only [h,if_true,corner]
      have hi := hr i
      have hj := hr j
      have hk := hr k
      fun_prop (disch := positivity)
    · simp [h,continuousAt_const]
  unfold total Tri.ang
  fun_prop

theorem total_mono (F : Finset (Tri V)) (x : V) (hr : ∀ i, 0 < r i)
    {s : V → ℝ} (h : r ≤ s) (he : r x = s x) : total F x r ≤ total F x s := by
  have hc (i j k : V) : contrib x i j k r ≤ contrib x i j k s := by
    by_cases hx : x = i
    · subst i
      simp only [contrib,if_true,← he]
      exact corner_mono (hr _) (hr _) (hr _) (h _) (h _)
    · simp [contrib,hx]
  exact Finset.sum_le_sum (fun t _ => add_le_add (add_le_add (hc _ _ _) (hc _ _ _)) (hc _ _ _))

theorem part_bound (hr : ∀ i, 0 < r i) (he : 0 < e)
    (h : ∀ i ∈ S, ∀ j ∉ S, r j ≤ e*r i) (i j k : V) (ht : ¬ (i ∈ S ∧ j ∈ S ∧ k ∈ S)) :
    part S r i j k ≤ 2 * arctan (√e) := by
  by_cases hi : i ∈ S
  · rw [part,if_pos hi]
    by_cases hj : j ∈ S
    · rw [corner_swap]
      exact corner_small (hr _) (hr _) (hr _) (h i hi k (fun h => ht ⟨hi,hj,h⟩))
    exact corner_small (hr _) (hr _) (hr _) (h i hi j hj)
  rw [part,if_neg hi]
  exact (mul_pos (by norm_num) (arctan_pos.mpr (sqrt_pos.mpr he))).le

theorem Tri.mass_upper (hr : ∀ i, 0 < r i) (he : 0 < e)
    (h : ∀ i ∈ S, ∀ j ∉ S, r j ≤ e*r i) (t : Tri V) :
    t.mass S r ≤ (if t.inside S then π else 0) + 6*arctan (√e) := by
  unfold Tri.inside Tri.mass
  split
  · rename_i ht
    simp only [part,if_pos ht.1,if_pos ht.2.1,if_pos ht.2.2,corner_sum (hr _) (hr _) (hr _)]
    exact le_add_of_nonneg_right (mul_pos (by norm_num) (arctan_pos.mpr (sqrt_pos.mpr he))).le
  rename_i ht
  linarith only [part_bound hr he h t.a t.b t.c ht,
    part_bound hr he h t.b t.c t.a (by tauto),
    part_bound hr he h t.c t.a t.b (by tauto)]

variable [Fintype V]

theorem Tri.mass_lower (hr : ∀ i, 0 < r i) (he : 0 < e)
    (h : ∀ i ∈ S, ∀ j ∉ S, r i ≤ e*r j) (t : Tri V) :
    (if t.meets S then π else 0) ≤ t.mass S r + 6*arctan (√e) := by
  have hc : ∀ i ∈ Sᶜ, ∀ j ∉ Sᶜ, r j ≤ e*r i := by
    simp only [Finset.mem_compl,not_not]
    exact fun i hi j hj => h j hj i hi
  have e1 (i j k : V) : part S r i j k + part Sᶜ r i j k = corner (r i) (r j) (r k) := by
    by_cases hi : i ∈ S <;> simp [part,hi]
  have e2 : t.mass S r + t.mass Sᶜ r = π := by
    unfold Tri.mass
    linarith only [e1 t.a t.b t.c,e1 t.b t.c t.a,e1 t.c t.a t.b,
      corner_sum (hr t.a) (hr t.b) (hr t.c)]
  have heq : t.inside Sᶜ ↔ ¬t.meets S := by simp [Tri.inside,Tri.meets]
  have hu := t.mass_upper hr he hc
  by_cases hh : t.meets S <;> simp only [heq,hh,not_true_eq_false,not_false_eq_true,
    if_true,if_false] at hu ⊢ <;> linarith only [e2,hu]

def interiorCount (F : Finset (Tri V)) (S : Finset V) :=
  (F.filter fun t => t.inside S).card

def incidentCount (F : Finset (Tri V)) (S : Finset V) :=
  (F.filter fun t => t.meets S).card

structure Counts (F : Finset (Tri V)) (I : Finset V) : Prop where
  inner : ∀ S ⊆ I, S.Nonempty → interiorCount F S < 2*S.card
  incident : ∀ S ⊆ I, S.Nonempty → 2*S.card < incidentCount F S

variable {F : Finset (Tri V)} {I : Finset V}

omit [Fintype V] in
theorem Counts.no_high (hc : Counts F I) (hr : ∀ i, 0 < r i) (he : 0 < e)
    (hsmall : (F.card:ℝ)*(6*arctan (√e)) < π)
    (hi : S ⊆ I) (hn : S.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∉ S, r j ≤ e*r i)
    (ht : ∀ i ∈ S, 2*π ≤ total F i r) : False := by
  have h1 := (Finset.sum_le_sum ht).trans ((mass_sum F S r).trans_le
    (Finset.sum_le_sum (fun t _ => t.mass_upper hr he h)))
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,Finset.sum_const] at h1
  simp only [nsmul_eq_mul] at h1
  have h2 : (interiorCount F S:ℝ) + 1 ≤ 2*S.card := by
    exact_mod_cast hc.inner S hi hn
  unfold interiorCount at h2
  linarith only [h1,hsmall,mul_le_mul_of_nonneg_right h2 Real.pi_pos.le]

theorem Counts.no_low (hc : Counts F I) (hr : ∀ i, 0 < r i) (he : 0 < e)
    (hsmall : (F.card:ℝ)*(6*arctan (√e)) < π)
    (hi : S ⊆ I) (hn : S.Nonempty)
    (h : ∀ i ∈ S, ∀ j ∉ S, r i ≤ e*r j)
    (ht : ∀ i ∈ S, total F i r ≤ 2*π) : False := by
  have h1 := Finset.sum_le_sum (s := F) (fun t _ => t.mass_lower hr he h)
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,
    Finset.sum_const,← mass_sum] at h1
  have h2 := Finset.sum_le_sum ht
  rw [Finset.sum_const] at h2
  simp only [nsmul_eq_mul] at h1 h2
  have h3 : 2*(S.card:ℝ) + 1 ≤ incidentCount F S := by
    exact_mod_cast hc.incident S hi hn
  unfold incidentCount at h3
  linarith only [h1,h2,hsmall,mul_le_mul_of_nonneg_right h3 Real.pi_pos.le]

theorem Counts.radii (hc : Counts F I) :
    ∃ r : V → ℝ, (∀ i, 0 < r i) ∧ (∀ i ∉ I, r i = 1) ∧
      ∀ i ∈ I, total F i r = 2*π := by
  obtain ⟨e,he,he',hsmall⟩ := small_scale F.card
  let k := e^(Fintype.card V+2)
  have hk : 0 < k := pow_pos he _
  have hk' : k < 1 := pow_lt_one₀ he.le he' (by omega)
  have hu : 1 < k⁻¹ := (one_lt_inv₀ hk).mpr hk'
  let l := fun i => if i ∈ I then k else 1
  let u := fun i => if i ∈ I then k⁻¹ else 1
  have hl (i : V) : k ≤ l i := by unfold l; split <;> linarith
  have hl' (i : V) : l i ≤ 1 := by unfold l; split <;> linarith
  have hu' (i : V) : 1 ≤ u i := by unfold u; split <;> linarith
  have pos (s : V → ℝ) (hs : s ∈ Set.Icc l u) (i : V) : 0 < s i :=
    hk.trans_le ((hl i).trans (hs.1 i))
  obtain ⟨r,hr,ht⟩ := perron_box (show l ≤ u from fun i => (hl' i).trans (hu' i))
    (total F) (2*π) (fun i s hs => total_continuous F i (pos s hs))
    (fun i s _ hs _ => total_mono F i (pos s hs))
  have hr' := pos r hr
  have hfix (i : V) (hi : i ∉ I) : r i = 1 := le_antisymm
    (by simpa [u,hi] using hr.2 i) (by simpa [l,hi] using hr.1 i)
  refine ⟨r,hr',hfix,?_⟩
  intro i hi
  apply le_antisymm
  · apply (ht i).1
    by_contra! h
    rw [show u i = k⁻¹ from if_pos hi] at h
    have h' : (r i)⁻¹ ≤ k := by simpa using one_div_le_one_div_of_le (inv_pos.mpr hk) h
    obtain ⟨S,hn,hs,hg⟩ := cluster (r := fun j => (r j)⁻¹) he he' h'
    have h1 (j : V) (hj : j ∈ S) : 1 < r j := (inv_lt_one₀ (hr' j)).mp (hs j hj)
    refine hc.no_high hr' he hsmall (S := S) ?_ hn ?_ ?_
    · intro j hj
      by_contra hj'
      exact (h1 j hj).ne' (hfix j hj')
    · intro j hj m hm
      have hh := hg j hj m hm
      have hj' := hr' j
      have hm' := hr' m
      field_simp at hh
      linarith only [hh]
    intro j hj
    exact (ht j).2 ((hl' j).trans_lt (h1 j hj))
  apply (ht i).2
  by_contra! h
  rw [show l i = k from if_pos hi] at h
  obtain ⟨S,hn,hs,hg⟩ := cluster he he' h
  refine hc.no_low hr' he hsmall (S := S) ?_ hn hg ?_
  · intro j hj
    by_contra hj'
    exact (hs j hj).ne (hfix j hj')
  intro j hj
  exact (ht j).1 ((hs j hj).trans_le (hu' j))

end
end CFMP7.Winding.Radii
