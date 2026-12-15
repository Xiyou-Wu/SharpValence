import Lean_Code.Foundations.Descent.TileBasis

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec CFMP7.Realization
noncomputable section

variable {I J : Type} {n : I → V4}

theorem coord_across {t u : Tile n} (ha : Ordinary t.A) (hb : Ordinary u.A)
    {i : Idx} {σ : Equiv.Perm Idx}
    (h : ∀ l, l ≠ i → u.label (σ l) = t.label l) (z : V4) (l : Idx) :
    t.coord ha z l = (if l = i then 0 else u.coord hb z (σ l)) +
      u.coord hb z (σ i) * t.coord ha (n (u.label (σ i))) l := by
  conv_lhs => rw [u.coord_expansion hb z, ← Equiv.sum_comp σ,map_sum,Finset.sum_apply]
  have term (j : Idx) :
      t.coord ha (u.coord hb z (σ j) • n (u.label (σ j))) l =
      (if j = i then u.coord hb z (σ j) * t.coord ha (n (u.label (σ j))) l else 0) +
      (if j = l then (if j = i then 0 else u.coord hb z (σ j)) else 0) := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    by_cases ne : j = i
    · subst j;simp
    rw [h _ ne,t.coord_col]
    simp [Pi.single_apply,ne,eq_comm]
  simp only [term,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem across_of_paired {t : J → Tile n} (ha : ∀ j, Ordinary (t j).A)
    (pair : PairedTiles t) (sep : SeparateTiles t) : Across t ha := by
  intro j i
  obtain ⟨k,σ,ne,h⟩ := pair j i
  refine ⟨k,σ,h,?_⟩
  let w := (t j).coord (ha j) (n ((t k).label (σ i)))
  have nonzero : w i ≠ 0 := by
    intro hz
    have e := coord_across (ha j) (ha k) h (n ((t j).label i)) i
    unfold w at hz
    simp [Tile.coord_col,hz] at e
  by_contra! hle
  have pos : 0 < w i := hle.lt_of_ne (Ne.symm nonzero)
  let v : Vec := fun l => if σ.symm l = i then 1 else 1 + |w (σ.symm l)|
  have pv (l) : 0 < v l := by unfold v;split <;> positivity
  let z := (t k).F v
  have eq : (t k).coord (ha k) z = v := ((t k).basis (ha k)).symm_apply_apply _
  have pz (l) : 0 < (t j).coord (ha j) z l := by
    rw [coord_across (ha j) (ha k) h,eq]
    change 0 < (if l = i then 0 else v (σ l)) + v (σ i) * w l
    by_cases e : l = i
    · subst l;simpa [v] using pos
    simp [v,e]
    linarith [neg_le_abs (w l)]
  exact sep j k ne _ _ pz pv (((t j).basis (ha j)).apply_symm_apply _)

end
end CFMP7.Descent.Rigidity
