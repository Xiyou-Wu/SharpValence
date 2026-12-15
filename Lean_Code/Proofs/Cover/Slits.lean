import Lean_Code.Proofs.Sharp.Charts
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-! A punctured 3-ball is covered by two open star-convex slits.
Their overlap is connected by a second, transverse two-slit cover. -/
noncomputable section
namespace CFMPA.Cover.Slits
open CFMPA.Sharp Set Metric
open scoped Classical

def slit (r : ℝ) (i : Fin 3) (c : ℝ) : Set R3 :=
  ball 0 r ∩ {v | (∃ j, j < i ∧ v j ≠ 0) ∨ 0 < c * v i}

theorem slit_open (r : ℝ) (i : Fin 3) (c : ℝ) : IsOpen (slit r i c) := by
  refine isOpen_ball.inter (IsOpen.union ?_ (isOpen_lt continuous_const
    (continuous_const.mul (continuous_apply i))))
  change IsOpen {v : R3 | ∃ j, j < i ∧ v j ≠ 0}
  rw [setOf_exists]
  refine isOpen_iUnion fun j => ?_
  by_cases hj : j < i
  · simp only [hj,true_and]
    exact isOpen_ne_fun (continuous_apply j) continuous_const
  simp [hj]

theorem slit_star {r c : ℝ} (i : Fin 3) (hc : c ≠ 0) (hr : |c| < r) :
    StarConvex ℝ (Pi.single i c) (slit r i c) := by
  have hm : (Pi.single i c : R3) ∈ ball 0 r := by
    simpa [mem_ball,Pi.norm_single,Real.norm_eq_abs] using hr
  intro v hv a b ha hb he
  refine ⟨convex_ball _ _ hm hv.1 ha hb he,?_⟩
  have ip : 0 < c*c := mul_self_pos.mpr hc
  by_cases h : b = 0
  · have hh : a = 1 := by linarith
    right
    simpa [h,hh]
  have bp := lt_of_le_of_ne hb (Ne.symm h)
  rcases hv.2 with ⟨j,hj,hv⟩|hv
  · left
    refine ⟨j,hj,?_⟩
    simp [Pi.single_eq_of_ne hj.ne,h,hv]
  · right
    simp only [Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul]
    nlinarith only [mul_nonneg ha ip.le,mul_pos bp hv]

theorem slit_contract {r c : ℝ} (i : Fin 3) (hc : c ≠ 0) (hr : |c| < r) :
    ContractibleSpace ↥(slit r i c) :=
  (slit_star i hc hr).contractibleSpace ⟨Pi.single i c,by
    simpa [mem_ball,Pi.norm_single,Real.norm_eq_abs] using hr,
    Or.inr (by simpa using mul_self_pos.mpr hc)⟩

theorem slit_union {r c : ℝ} (hc : 0 < c) :
    slit r 2 c ∪ slit r 2 (-c) = ball 0 r \ {0} := by
  ext v
  constructor
  · intro hm
    have H (s : ℝ) (h : v ∈ slit r 2 s) : v ∈ ball 0 r \ {0} := by
      refine ⟨h.1,fun hz => ?_⟩
      have he : v = 0 := hz
      have := h.2
      simp [he] at this
    exact hm.elim (H _) (H _)
  · rintro ⟨hb,hn⟩
    by_cases h : ∃ j : Fin 3, j < 2 ∧ v j ≠ 0
    · exact Or.inl ⟨hb,Or.inl h⟩
    have hz : v 2 ≠ 0 := by
      intro hz
      apply hn
      change v = 0
      funext j
      by_cases hj : j = 2
      · exact hj.symm ▸ hz
      exact by_contra fun he => h ⟨j,by omega,he⟩
    rcases hz.lt_or_gt with neg|pos
    · exact Or.inr ⟨hb,Or.inr (mul_pos_of_neg_of_neg (neg_neg_of_pos hc) neg)⟩
    exact Or.inl ⟨hb,Or.inr (mul_pos hc pos)⟩

theorem slit_inter {r c : ℝ} (hc : 0 < c) :
    slit r 2 c ∩ slit r 2 (-c) = slit r 1 c ∪ slit r 1 (-c) := by
  ext v
  constructor
  · rintro ⟨⟨hb,ha⟩,_,hb'⟩
    have h : ∃ j : Fin 3, j < 2 ∧ v j ≠ 0 := by
      by_contra he
      linarith [ha.resolve_left he,hb'.resolve_left he]
    obtain ⟨j,hj,ne⟩ := h
    rcases lt_or_eq_of_le (show j ≤ 1 by omega) with lt|rfl
    · exact Or.inl ⟨hb,Or.inl ⟨j,lt,ne⟩⟩
    rcases ne.lt_or_gt with neg|pos
    · exact Or.inr ⟨hb,Or.inr (mul_pos_of_neg_of_neg (neg_neg_of_pos hc) neg)⟩
    exact Or.inl ⟨hb,Or.inr (mul_pos hc pos)⟩
  · intro hm
    have H (s : ℝ) (h : v ∈ slit r 1 s) : v ∈ slit r 2 c ∩ slit r 2 (-c) := by
      have ha : ∃ j : Fin 3, j < 2 ∧ v j ≠ 0 := by
        rcases h.2 with ⟨j,hj,he⟩|hh
        · exact ⟨j,by omega,he⟩
        exact ⟨1,by decide,(mul_ne_zero_iff.mp hh.ne').2⟩
      exact ⟨⟨h.1,Or.inl ha⟩,h.1,Or.inl ha⟩
    exact hm.elim (H _) (H _)

theorem overlap {r c : ℝ} (hc : 0 < c) (hr : c < r) :
    IsConnected (slit r 2 c ∩ slit r 2 (-c)) := by
  rw [slit_inter hc]
  let a : R3 := Pi.single 0 c
  have ha (s : ℝ) : a ∈ slit r 1 s :=
    ⟨by simpa [a,mem_ball,Pi.norm_single,Real.norm_eq_abs,abs_of_pos hc] using hr,
      Or.inl ⟨0,by decide,by simp [a,hc.ne']⟩⟩
  have h (s : ℝ) (hs : s ≠ 0) (hr : |s| < r) : IsPreconnected (slit r 1 s) := by
    letI := slit_contract 1 hs hr
    exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact ⟨⟨a,Or.inl (ha c)⟩,IsPreconnected.union a (ha c) (ha _)
    (h _ hc.ne' (by rwa [abs_of_pos hc]))
    (h _ (neg_ne_zero.mpr hc.ne') (by rwa [abs_neg,abs_of_pos hc]))⟩

end CFMPA.Cover.Slits
