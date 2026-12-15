import Lean_Code.Proofs.Descent.PlaneNull

/-! Plane analogues of the section and endpoint identities. -/
noncomputable section
namespace CFMPA.Density.Flux.Planar
open CFMP7 CFMP7.Realization Set MeasureTheory Filter
open scoped Classical

variable (A : Realization.Gram) (a : Wall) (i : Fin 3)
    (hi : grad (normal A a) i ≠ 0) (k : Fin 2) (r : ℝ)
local notation "B" => normal A a

def sectionSet := axis k r ⁻¹' face A B i

theorem upper_iff {d : Vec} (h : 0 < planeGrad B i d k) (z : ℝ) :
    planeLevel B i d (axis k r z) ≤ 0 ↔ z ≤ edgeHeight B i d k r := by
  rw [plane_axis,edgeHeight,le_div_iff₀ h]
  constructor <;> intro H <;> linarith

theorem lower_iff {d : Vec} (h : planeGrad B i d k < 0) (z : ℝ) :
    planeLevel B i d (axis k r z) ≤ 0 ↔ edgeHeight B i d k r ≤ z := by
  rw [plane_axis,edgeHeight,div_le_iff_of_neg h]
  constructor <;> intro H <;> linarith

theorem mem (z : ℝ) : z ∈ sectionSet A a i k r ↔
    ∀ w, planeLevel B i (normal A w) (axis k r z) ≤ 0 :=
  mem_iff A _

theorem neg_exists : ∃ w, planeGrad B i (normal A w) k < 0 := by
  refine ⟨.inl (i.succAbove k).succ,?_⟩
  have hn := Ne.symm (i.succAbove_ne k)
  simp [planeGrad,grad,normal,hn]

theorem pos_exists : ∃ w, 0 < planeGrad B i (normal A w) k := by
  have h : planeGrad B i (normal A (.inl 0)) k +
      planeGrad B i (normal A (.inl i.succ)) k = 1 := by
    simp [planeGrad,grad,normal]
    ring
  by_contra! hle
  linarith [hle (.inl 0),hle (.inl i.succ)]

theorem axis_cont {E : Type} [TopologicalSpace E] {u v : E → ℝ}
    (k : Fin 2) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => axis k (u t) (v t)) := by
  apply continuous_pi
  intro j
  refine k.succAboveCases ?_ (fun _ => ?_) j
  · simpa only [axis_k] using hv
  · simpa only [axis_other] using hu

theorem endpoints (hne : (sectionSet A a i k r).Nonempty) :
    ∃ l u : Wall, planeGrad B i (normal A l) k < 0 ∧ 0 < planeGrad B i (normal A u) k ∧
      edgeHeight B i (normal A l) k r ≤ edgeHeight B i (normal A u) k r ∧
      sectionSet A a i k r = Icc (edgeHeight B i (normal A l) k r) (edgeHeight B i (normal A u) k r) := by
  let L := Finset.univ.filter fun w => planeGrad B i (normal A w) k < 0
  let U := Finset.univ.filter fun w => 0 < planeGrad B i (normal A w) k
  obtain ⟨w,hn⟩ := neg_exists A a i k
  obtain ⟨v,hp⟩ := pos_exists A a i k
  have hh : L.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have hk : U.Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨l,hl,max⟩ := Finset.exists_max_image L (fun w => edgeHeight B i (normal A w) k r) hh
  obtain ⟨u,hu,min⟩ := Finset.exists_min_image U (fun w => edgeHeight B i (normal A w) k r) hk
  have hlo := (Finset.mem_filter.mp hl).2
  have hup := (Finset.mem_filter.mp hu).2
  have sub : sectionSet A a i k r ⊆ Icc (edgeHeight B i (normal A l) k r) (edgeHeight B i (normal A u) k r) :=
    fun z hz => ⟨(lower_iff A a i k r hlo z).mp ((mem A a i k r _).mp hz l),
      (upper_iff A a i k r hup z).mp ((mem A a i k r _).mp hz u)⟩
  obtain ⟨t,ht⟩ := hne
  refine ⟨l,u,hlo,hup,(sub ht).1.trans (sub ht).2,Set.Subset.antisymm sub ?_⟩
  intro z hz
  apply (mem A a i k r _).mpr
  intro w
  rcases lt_trichotomy (planeGrad B i (normal A w) k) 0 with h|h|h
  · exact (lower_iff A a i k r h z).mpr ((max w (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩)).trans hz.1)
  · have H := (mem A a i k r _).mp ht w
    simpa only [plane_axis,h,zero_mul] using H
  · exact (upper_iff A a i k r h z).mpr (hz.2.trans (min w (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h⟩)))

def term (f : Slice → ℝ) (w : Wall) : ℝ :=
  (planeGrad B i (normal A w) k / |planeGrad B i (normal A w) k|) *
    (face A B i).indicator f (edgeGraph B i (normal A w) k r)

include hi

theorem term_sum (f : Slice → ℝ) (single : EdgeUnique A a i k r)
    (l u : Wall) (hl : planeGrad B i (normal A l) k < 0) (hu : 0 < planeGrad B i (normal A u) k)
    (hlu : edgeHeight B i (normal A l) k r ≤ edgeHeight B i (normal A u) k r)
    (S : sectionSet A a i k r = Icc (edgeHeight B i (normal A l) k r) (edgeHeight B i (normal A u) k r)) :
    ∑ w, term A a i k r f w = f (edgeGraph B i (normal A u) k r) - f (edgeGraph B i (normal A l) k r) := by
  have gl : edgeGraph B i (normal A l) k r ∈ face A B i :=
    show edgeHeight B i (normal A l) k r ∈ sectionSet A a i k r by rw [S]; exact left_mem_Icc.mpr hlu
  have gu : edgeGraph B i (normal A u) k r ∈ face A B i :=
    show edgeHeight B i (normal A u) k r ∈ sectionSet A a i k r by rw [S]; exact right_mem_Icc.mpr hlu
  have eq (w : Wall) (wl : w ≠ l) (wu : w ≠ u) : term A a i k r f w = 0 := by
    unfold term
    by_cases hw : edgeGraph B i (normal A w) k r ∈ face A B i
    · have h : edgeHeight B i (normal A w) k r ∈ sectionSet A a i k r := hw
      rw [S] at h
      rcases lt_trichotomy (planeGrad B i (normal A w) k) 0 with hn|hz|hp
      · have ge := (lower_iff A a i k r hn _).mp ((mem A a i k r _).mp gl w)
        have e : edgeGraph B i (normal A w) k r = edgeGraph B i (normal A l) k r :=
          congrArg (axis k r) (le_antisymm ge h.1)
        exact (single w l (active_neighbor A hi hn.ne hw) (adj_ne (active_neighbor A hi hl.ne gl)).symm wl.symm hn.ne (by rw [e]; exact edge_zero hl.ne _)).elim
      · rw [hz,zero_div,zero_mul]
      · have le := (upper_iff A a i k r hp _).mp ((mem A a i k r _).mp gu w)
        have e : edgeGraph B i (normal A w) k r = edgeGraph B i (normal A u) k r :=
          congrArg (axis k r) (le_antisymm h.2 le)
        exact (single w u (active_neighbor A hi hp.ne' hw) (adj_ne (active_neighbor A hi hu.ne' gu)).symm wu.symm hp.ne' (by rw [e]; exact edge_zero hu.ne' _)).elim
    rw [Set.indicator_of_notMem hw,mul_zero]
  have ul : u ≠ l := fun e => (hl.not_ge (e ▸ hu.le))
  rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ u),Finset.sum_eq_single l]
  · rw [term,term,Set.indicator_of_mem gl,Set.indicator_of_mem gu,abs_of_pos hu,
      abs_of_neg hl,div_neg,div_self hl.ne,div_self hu.ne',one_mul,neg_one_mul,sub_eq_add_neg]
  · intro w hw h
    exact eq w h fun e => (Finset.mem_sdiff.mp hw).2 (Finset.mem_singleton.mpr e)
  · intro h
    exact (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,by simp [ul.symm]⟩)).elim

theorem line_ftc {f d : Slice → ℝ} (hd : ContinuousOn d (face A B i))
    (hf : ∀ z ∈ sectionSet A a i k r, HasDerivAt (fun t => f (axis k r t)) (d (axis k r z)) z)
    (single : EdgeUnique A a i k r) :
    (∫ z in sectionSet A a i k r, d (axis k r z)) = ∑ w, term A a i k r f w := by
  rcases (sectionSet A a i k r).eq_empty_or_nonempty with h|h
  · rw [h,setIntegral_empty]
    symm
    apply Finset.sum_eq_zero
    intro w _
    have no : edgeGraph B i (normal A w) k r ∉ face A B i := by
      change edgeHeight B i (normal A w) k r ∉ sectionSet A a i k r
      rw [h]; simp
    rw [term,Set.indicator_of_notMem no,mul_zero]
  obtain ⟨l,u,hl,hu,hlu,S⟩ := endpoints A a i k r h
  have cont : ContinuousOn (fun z => d (axis k r z)) (sectionSet A a i k r) :=
    hd.comp (axis_cont k continuous_const continuous_id).continuousOn (fun _ hx => hx)
  rw [S] at cont hf
  rw [S,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hlu,
    term_sum A a i hi k r f single l u hl hu hlu S]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (by rwa [Set.uIcc_of_le hlu]) (cont.intervalIntegrable_of_Icc hlu)

end CFMPA.Density.Flux.Planar
