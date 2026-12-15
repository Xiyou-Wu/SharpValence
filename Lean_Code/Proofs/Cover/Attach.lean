import Lean_Code.Proofs.Cover.Peel

/-! R2 §3. Preservation of contractibility under each truncated shelling move. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open scoped Classical
variable {a b c d : ℕ}

theorem retract_contractible {E D : Set Point} (sub : D ⊆ E) (old : ContractibleSpace ↥D)
    (f : Point → Point) (hc : Continuous f) (hf : Set.MapsTo f E D)
    (seg : ∀ x ∈ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t • f x + (1-t) • x ∈ E) :
    ContractibleSpace ↥E := by
  let g : C(↥E,↥D) := ⟨fun x => ⟨f x.val,hf x.property⟩,
    Continuous.subtype_mk (hc.comp continuous_subtype_val) _⟩
  let j : C(↥D,↥E) := ⟨fun x => ⟨x.val,sub x.property⟩,
    Continuous.subtype_mk continuous_subtype_val _⟩
  have H : ContinuousMap.Homotopic (ContinuousMap.id ↥E) (j.comp g) := by
    refine ⟨⟨⟨fun p => ⟨p.1.val • f p.2.val + (1 - p.1.val) • p.2.val,
      seg _ p.2.property _ p.1.property.1 p.1.property.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩,?_,?_⟩⟩
    · intro x
      apply Subtype.ext
      simp
    · intro x
      apply Subtype.ext
      simp [j,g]
  obtain ⟨y,hy⟩ := ((id_nullhomotopic ↥D).comp_left g).comp_right j
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨y,H.trans hy⟩

theorem attach {D : Set Point} (h : Bool) (old : ContractibleSpace ↥D)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (left : cell {a,b,c} ⊆ D) (right : h = true → cell {a,b,d} ⊆ D)
    (fixes : ∀ x ∈ D, Coordinates x ∧ amount h x c d = 0) :
    ContractibleSpace ↥(D ∪ cell {a,b,c,d}) := by
  apply retract_contractible Set.subset_union_left old (peel h a b c d) (peel_cont _ _ _ _ _)
  · rintro x (hx|hx)
    · rw [peel_fixed _ (fixes x hx).1 (fixes x hx).2]
      exact hx
    obtain ⟨hy,hd|⟨hh,hc⟩⟩ := peel_cell h ab ac ad bc bd cd hx
    · refine left ⟨hy.1,fun i hi => ?_⟩
      have hh := hy.2 i hi
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh ⊢
      grind
    · refine right hh ⟨hy.1,fun i hi => ?_⟩
      have hi' := hy.2 i hi
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi' ⊢
      grind
  · rintro x (hx|hx) t ht ht'
    · rw [peel_fixed _ (fixes x hx).1 (fixes x hx).2,← add_smul,add_sub_cancel,one_smul]
      exact .inl hx
    exact .inr (convex_cell _ (peel_cell h ab ac ad bc bd cd hx).1 hx ht
      (sub_nonneg.mpr ht') (add_sub_cancel _ _))

end CFMPA.Cover.Truncated
