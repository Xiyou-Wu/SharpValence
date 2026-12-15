import Lean_Code.Proofs.Hessian.DirDisk

/-! Locally finite closed cells for a discrete cocompact orbit.
On each closed disk around the center only finitely many inequalities
can fail or become equalities. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Topology Filter
open scoped Classical

variable {Γ : Type} [Group Γ] [MulAction Γ H]

theorem cell_closed (Γ : Type) [Group Γ] [MulAction Γ H] (o : H) :
    IsClosed (cell Γ o) := by
  have he : cell Γ o = ⋂ γ : Γ, {x : H | D x o ≤ D x (γ • o)} := by ext; simp [cell]
  rw [he]
  exact isClosed_iInter fun γ => isClosed_le (D_cont _) (D_cont _)

namespace Action

theorem hits (h : Action Γ) (o z : H) : ∃ γ : Γ, γ • z ∈ cell Γ o := by
  let r := max (D z o) 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  have hz : D z o ≤ r := le_max_left _ _
  let T := {γ : Γ | D z (γ • o) ≤ D z o}
  have hf : T.Finite := (h.discrete o (8*r^2)).subset fun γ hγ =>
    D_pair hr hz (le_trans hγ hz)
  have hn : hf.toFinset.Nonempty := ⟨1,by simp [T]⟩
  obtain ⟨γ,hγ,hm⟩ := hf.toFinset.exists_min_image (fun k : Γ => D z (k • o)) hn
  have hall (k : Γ) : D z (γ • o) ≤ D z (k • o) := by
    by_cases hk : k ∈ T
    · exact hm k (hf.mem_toFinset.mpr hk)
    exact le_trans (hf.mem_toFinset.mp hγ) (le_of_not_ge hk)
  refine ⟨γ⁻¹, fun k => ?_⟩
  rw [← h.iso γ,← h.iso γ (γ⁻¹ • z) (k • o),smul_inv_smul,← mul_smul]
  exact hall _

theorem uniform (h : Action Γ) (o : H) :
    ∃ r : ℝ, 1 < r ∧ ∀ z ∈ cell Γ o, D z o < r := by
  obtain ⟨s,hc,hs⟩ := h.compact
  obtain ⟨m,hm⟩ := hc.bddAbove_image (D_cont o).continuousOn
  refine ⟨max m 1 + 1,by linarith [le_max_right m 1],?_⟩
  intro z hz
  obtain ⟨γ,hγ⟩ := hs z
  have he : D z (γ⁻¹ • o) = D (γ • z) o := by rw [← h.iso γ z,smul_inv_smul]
  have hb : D (γ • z) o ≤ m := hm ⟨_,hγ,rfl⟩
  exact (hz γ⁻¹).trans_lt (by linarith [le_max_left m 1])

theorem cell_compact (h : Action Γ) (o : H) : IsCompact (cell Γ o) := by
  obtain ⟨r,_,hr⟩ := h.uniform o
  exact (D_compact o r).of_isClosed_subset (cell_closed Γ o) (fun z hz => (hr z hz).le)

theorem local_test (h : Action Γ) (o : H) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset Γ, 1 ∉ S ∧ ∀ z : H, D z o ≤ r →
      ∀ γ : Γ, γ ≠ 1 → D z (γ • o) ≤ D z o → γ ∈ S := by
  let T := {γ : Γ | D o (γ • o) ≤ 8*r^2} \ {1}
  have hf : T.Finite := (h.discrete o (8*r^2)).diff
  exact ⟨hf.toFinset,by simp [T], fun _ hz _ hn he =>
    hf.mem_toFinset.mpr ⟨D_pair hr hz (he.trans hz),hn⟩⟩

end Action
end CFMPA.Dir
