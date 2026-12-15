import Lean_Code.Proofs.Descent.Null

/-! Exact sections of the truncated Gram tetrahedron by coordinate lines. -/
noncomputable section
namespace CFMPA.Density.Flux
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram) (i : Fin 3) (y : Slice)

def sectionSet := line i y ⁻¹' region A

theorem upper_iff {b : Vec} (h : 0 < grad b i) (z : ℝ) :
    level b (line i y z) ≤ 0 ↔ z ≤ height b i y := by
  rw [level_line,height,le_div_iff₀ h]
  constructor <;> intro H <;> linarith

theorem lower_iff {b : Vec} (h : grad b i < 0) (z : ℝ) :
    level b (line i y z) ≤ 0 ↔ height b i y ≤ z := by
  rw [level_line,height,div_le_iff_of_neg h]
  constructor <;> intro H <;> linarith

theorem endpoints (hne : (sectionSet A i y).Nonempty) :
    ∃ l u : Wall, grad (normal A l) i < 0 ∧ 0 < grad (normal A u) i ∧
      height (normal A l) i y ≤ height (normal A u) i y ∧
      sectionSet A i y = Icc (height (normal A l) i y) (height (normal A u) i y) := by
  let L := Finset.univ.filter fun w => grad (normal A w) i < 0
  let U := Finset.univ.filter fun w => 0 < grad (normal A w) i
  have hh : L.Nonempty :=
    ⟨.inl i.succ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [grad,normal]⟩⟩
  have hk : U.Nonempty :=
    ⟨.inl 0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [grad,normal]⟩⟩
  obtain ⟨l,hl,max⟩ := Finset.exists_max_image L (fun w => height (normal A w) i y) hh
  obtain ⟨u,hu,min⟩ := Finset.exists_min_image U (fun w => height (normal A w) i y) hk
  have hlo := (Finset.mem_filter.mp hl).2
  have hup := (Finset.mem_filter.mp hu).2
  have sub : sectionSet A i y ⊆ Icc (height (normal A l) i y) (height (normal A u) i y) :=
    fun z hz => ⟨(lower_iff i y hlo z).mp ((mem_iff A _).mp hz l),
      (upper_iff i y hup z).mp ((mem_iff A _).mp hz u)⟩
  obtain ⟨t,ht⟩ := hne
  refine ⟨l,u,hlo,hup,(sub ht).1.trans (sub ht).2,Set.Subset.antisymm sub ?_⟩
  intro z hz
  apply (mem_iff A _).mpr
  intro w
  rcases lt_trichotomy (grad (normal A w) i) 0 with h|h|h
  · exact (lower_iff i y h z).mpr ((max w (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩)).trans hz.1)
  · have H := (mem_iff A _).mp ht w
    simpa only [level_line,h,zero_mul] using H
  · exact (upper_iff i y h z).mpr (hz.2.trans (min w (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩)))

def term (f : Param → ℝ) (w : Wall) : ℝ :=
  (grad (normal A w) i / |grad (normal A w) i|) *
    (region A).indicator f (graph (normal A w) i y)

def Unique : Prop :=
  ∀ w v : Wall, w ≠ v → grad (normal A w) i ≠ 0 →
    level (normal A v) (graph (normal A w) i y) ≠ 0

theorem term_sum (f : Param → ℝ) (single : Unique A i y)
    (l u : Wall) (hl : grad (normal A l) i < 0) (hu : 0 < grad (normal A u) i)
    (hlu : height (normal A l) i y ≤ height (normal A u) i y)
    (S : sectionSet A i y = Icc (height (normal A l) i y) (height (normal A u) i y)) :
    ∑ w, term A i y f w = f (graph (normal A u) i y) - f (graph (normal A l) i y) := by
  have gl : graph (normal A l) i y ∈ region A :=
    show height (normal A l) i y ∈ sectionSet A i y by rw [S]; exact left_mem_Icc.mpr hlu
  have gu : graph (normal A u) i y ∈ region A :=
    show height (normal A u) i y ∈ sectionSet A i y by rw [S]; exact right_mem_Icc.mpr hlu
  have eq (w : Wall) (wl : w ≠ l) (wu : w ≠ u) : term A i y f w = 0 := by
    unfold term
    by_cases hw : graph (normal A w) i y ∈ region A
    · have h : height (normal A w) i y ∈ sectionSet A i y := hw
      rw [S] at h
      rcases lt_trichotomy (grad (normal A w) i) 0 with hn|hz|hp
      · have ge := (lower_iff i y hn _).mp ((mem_iff A _).mp gl w)
        have e : graph (normal A w) i y = graph (normal A l) i y :=
          congrArg (line i y) (le_antisymm ge h.1)
        exact (single w l wl hn.ne (by rw [e]; exact level_graph hl.ne _)).elim
      · rw [hz,zero_div,zero_mul]
      · have le := (upper_iff i y hp _).mp ((mem_iff A _).mp gu w)
        have e : graph (normal A w) i y = graph (normal A u) i y :=
          congrArg (line i y) (le_antisymm h.2 le)
        exact (single w u wu hp.ne' (by rw [e]; exact level_graph hu.ne' _)).elim
    rw [Set.indicator_of_notMem hw,mul_zero]
  have ul : u ≠ l := fun e => (hl.not_ge (e ▸ hu.le))
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ u),Finset.sum_eq_single l]
  · rw [term,term,Set.indicator_of_mem gl,Set.indicator_of_mem gu,abs_of_pos hu,
      abs_of_neg hl,div_neg,div_self hl.ne,div_self hu.ne',one_mul,neg_one_mul,sub_eq_add_neg]
  · intro w hw h
    exact eq w h fun e => (Finset.mem_sdiff.mp hw).2 (Finset.mem_singleton.mpr e)
  · intro h
    exact (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [ul.symm]⟩)).elim

theorem line_ftc {f d : Param → ℝ} (hd : ContinuousOn d (region A))
    (hf : ∀ z ∈ sectionSet A i y, HasDerivAt (fun t => f (line i y t)) (d (line i y z)) z)
    (single : Unique A i y) :
    (∫ z in sectionSet A i y, d (line i y z)) = ∑ w, term A i y f w := by
  rcases (sectionSet A i y).eq_empty_or_nonempty with h|h
  · rw [h,setIntegral_empty]
    symm
    apply Finset.sum_eq_zero
    intro w _
    have no : graph (normal A w) i y ∉ region A := by
      change height (normal A w) i y ∉ sectionSet A i y
      rw [h]; simp
    rw [term,Set.indicator_of_notMem no,mul_zero]
  obtain ⟨l,u,hl,hu,hlu,S⟩ := endpoints A i y h
  have cont : ContinuousOn (fun z => d (line i y z)) (sectionSet A i y) :=
    hd.comp (line_cont i continuous_const continuous_id).continuousOn (fun _ hx => hx)
  rw [S] at cont hf
  rw [S,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlu,
    term_sum A i y f single l u hl hu hlu S]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [Set.uIcc_of_le hlu]) (cont.intervalIntegrable_of_Icc hlu)

end CFMPA.Density.Flux
