import Lean_Code.Proofs.Local.Ray

/-! R2 §12. Global strict support on *every* developed wall, without
generic position or a choice of gallery. An edge crossing can be
followed across any active face of negative directional coordinate. -/
noncomputable section
namespace CFMPA.Kojima
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity Set
variable {I J : Type} {n : I → V4} {t : J → Tile n} {ha : ∀ j, Ordinary (t j).A}

theorem global_support (hn : WallNormals n) (ac : Across t ha)
    (lf : LocallyFinite (fun j => Set.range ((t j).point hn)))
    {p : J → V4} (hp : ∀ j, Pole (t j) (ha j) (p j))
    (j : J) (l : I) :
    1 ≤ height (p j) (n l) ∧ (height (p j) (n l) = 1 ↔ l ∈ Set.range (t j).label) := by
  classical
  let u : Piece (t j).A := ⟨_,(corner_mem _ (by decide : (0:Idx) ≠ 1)).1⟩
  let x := (t j).point hn u
  obtain ⟨R,γ,hR,hγ,hreg,hray,hend⟩ := ray ((t j).mem hn u) hn l
  let C := {k : J | (Set.range ((t k).point hn) ∩ Set.range γ).Nonempty}
  have fin : C.Finite := lf.finite_nonempty_inter_compact (isCompact_range hγ)
  have mem (k : J) (r : Icc (0:ℝ) R) :
      γ r ∈ Set.range ((t k).point hn) ↔
      ∀ i, 0 ≤ (t k).coord (ha k) x.val i + r.val * (t k).coord (ha k) (n l) i := by
    rw [(t k).mem_range (ha k) hn (hreg r)]
    obtain ⟨c,hc,he⟩ := hray r
    simp only [x,he,map_smul,map_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      mul_nonneg_iff_of_pos_left hc]
  have present : j ∈ C := by
    let r : Icc (0:ℝ) R := ⟨0,le_rfl,hR⟩
    refine ⟨γ r,(mem _ _).mpr ?_,r,rfl⟩
    intro i
    change 0 ≤ _ + (0:ℝ) * _
    rw [zero_mul,add_zero]
    exact ((t j).mem_range (ha j) hn ((t j).mem hn u)).mp ⟨u,rfl⟩ i
  have step (k : J) (hk : k ∈ C) (hmiss : l ∉ Set.range (t k).label) :
      ∃ m ∈ C, height (p m) (n l) < height (p k) (n l) := by
    obtain ⟨_,hk,r,rfl⟩ := hk
    have hr := (mem k r).mp hk
    let e : Icc (0:ℝ) R := ⟨R,hR,le_rfl⟩
    have he : γ e ∉ Set.range ((t k).point hn) := by
      rintro ⟨y,hy⟩
      have hh := (t k).strict hn y l (fun i hi => hmiss ⟨i,hi⟩)
      rw [hy,hend e rfl] at hh
      exact lt_irrefl _ hh
    obtain ⟨s,i,hs,hi,hneg⟩ := first_exit hr (mt (mem k e).mpr he)
    obtain ⟨m,σ,hshare,hop⟩ := ac k i
    have hz : (t k).coord (ha k) (γ s).val i = 0 := by
      obtain ⟨c,_,he⟩ := hray s
      rw [he,map_smul,map_add,map_smul,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,smul_eq_mul,hi,mul_zero]
    refine ⟨m,?_,height_drop (hp k) (hp m) hshare hop _ hz hneg⟩
    refine ⟨γ s,((t m).mem_range (ha m) hn (hreg s)).mpr ?_,s,rfl⟩
    intro a
    obtain ⟨a,rfl⟩ := σ.surjective a
    rw [(coord_side hshare hop).1 _ hz]
    exact ((t k).mem_range (ha k) hn (hreg s)).mp ((mem k s).mpr hs) a
  letI : TopologicalSpace J := ⊥
  letI : DiscreteTopology J := ⟨rfl⟩
  obtain ⟨m,hm,hmin⟩ := fin.isCompact.exists_isMinOn ⟨j,present⟩
    (f := fun k => height (p k) (n l)) continuous_of_discreteTopology.continuousOn
  have ht : l ∈ Set.range (t m).label := by
    by_contra h
    obtain ⟨k,hk,hlt⟩ := step m hm h
    exact hlt.not_ge (hmin hk)
  have eq (k : J) (hk : l ∈ Set.range (t k).label) : height (p k) (n l) = 1 := by
    obtain ⟨i,hi⟩ := hk
    rw [← hi,(hp k).support]
  have hlow (k) (hk : k ∈ C) : 1 ≤ height (p k) (n l) := (eq m ht).symm.trans_le (hmin hk)
  refine ⟨hlow j present,?_,eq j⟩
  intro he
  by_contra hh
  obtain ⟨k,hk,hlt⟩ := step j present hh
  exact hlt.not_ge (he.trans_le (hlow k hk))

end CFMPA.Kojima
