import Lean_Code.Foundations.Shared.Ball
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith

/-! R1 §1. Closing a boundary edge. In a straightened fan its two
coordinates on the old axis have minimum m and the link endpoint
coordinates have minimum n. The old fan and the last tetrahedron map to
the halves m ≤ n and n ≤ m of a single tetrahedron. -/
noncomputable section
namespace CFMP7.Combinatorics.Hinge

abbrev Δ := ↥(stdSimplex ℝ (Fin 4))
def m (v : Δ) := min (v.val 0) (v.val 1)
def n (v : Δ) := min (v.val 2) (v.val 3)
theorem m0 (v : Δ) : 0 ≤ m v := le_min (v.property.1 _) (v.property.1 _)
theorem n0 (v : Δ) : 0 ≤ n v := le_min (v.property.1 _) (v.property.1 _)

def shift (v : Δ) (s : ℝ) (ha : -m v ≤ s) (hb : s ≤ n v) : Δ :=
  ⟨![v.val 0 + s, v.val 1 + s, v.val 2 - s, v.val 3 - s],by
    obtain ⟨a,b⟩ := le_min_iff.mp (show -s ≤ m v by linarith)
    obtain ⟨c,d⟩ := le_min_iff.mp hb
    constructor
    · intro i
      fin_cases i <;> simp <;> linarith
    · have h := v.property.2
      rw [Fin.sum_univ_four] at h ⊢
      simp
      linarith⟩

@[simp] theorem ms (v : Δ) (s : ℝ) (a b) : m (shift v s a b) = m v + s :=
  min_add_add_right (v.val 0) (v.val 1) s

@[simp] theorem ns (v : Δ) (s : ℝ) (a b) : n (shift v s a b) = n v - s :=
  min_sub_sub_right (v.val 2) (v.val 3) s

theorem shift_inj {v w : Δ} {s t : ℝ} {a b c d}
    (h : shift v s a b = shift w t c d) (he : s = t) : v = w := by
  subst t
  apply Subtype.ext
  funext i
  have hh := congrFun (congrArg Subtype.val h) i
  fin_cases i <;> simp [shift] at hh <;> exact hh

def left (v : Δ) := shift v (-m v/2)
  (by linarith [m0 v]) (by linarith [m0 v,n0 v])
def right (v : Δ) := shift v (n v - m v/2)
  (by linarith [m0 v,n0 v]) (by linarith [m0 v])

theorem left_inj : Function.Injective left := by
  intro v w h
  have he := congrArg m h
  simp only [left,ms] at he
  exact shift_inj h (by linarith)

theorem right_inj : Function.Injective right := by
  intro v w h
  have he := congrArg m h
  have hf := congrArg n h
  simp only [right,ms,ns] at he hf
  exact shift_inj h (by linarith)

theorem join (v w : Δ) : left v = right w ↔ v = w ∧ n v = 0 := by
  constructor
  · intro h
    have he := congrArg m h
    have hf := congrArg n h
    simp only [right,left,ms,ns] at he hf
    exact ⟨shift_inj h (by linarith [n0 v,n0 w]),by linarith [n0 v,n0 w]⟩
  · rintro ⟨rfl,h⟩
    apply Subtype.ext
    simp [left,right,shift,h,sub_eq_add_neg,neg_div]

theorem fixed (v : Δ) (h : m v = 0) : left v = v := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [left,shift,h]

theorem cont_coord (i : Fin 4) : Continuous (fun v : Δ => v.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem continuous_shift {f : Δ → ℝ} (hf : Continuous f) (a : ∀ v, -m v ≤ f v)
    (b : ∀ v, f v ≤ n v) : Continuous (fun v => shift v (f v) (a v) (b v)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact (cont_coord 0).add hf
  · exact (cont_coord 1).add hf
  · exact (cont_coord 2).sub hf
  · exact (cont_coord 3).sub hf

theorem cont_left : Continuous left := by
  apply continuous_shift
  exact ((cont_coord 0).min (cont_coord 1)).neg.div_const _

theorem cont_right : Continuous right := by
  apply continuous_shift
  exact ((cont_coord 2).min (cont_coord 3)).sub (((cont_coord 0).min (cont_coord 1)).div_const _)


theorem covered (v : Δ) : (∃ w, left w = v) ∨ ∃ w, right w = v := by
  rcases le_total (m v) (n v) with h|h
  · left
    let w := shift v (m v) (by linarith [m0 v]) h
    refine ⟨w,Subtype.ext ?_⟩
    funext i
    simp only [left,w,ms]
    fin_cases i <;> simp [shift]
  · right
    let w := shift v (2*n v - m v) (by linarith [n0 v]) (by linarith)
    refine ⟨w,Subtype.ext ?_⟩
    funext i
    simp only [right,w,ms,ns]
    fin_cases i <;> simp [shift] <;> linarith

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X]
    [T2Space Y]

theorem same_kernel {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    Nonempty (↥(Set.range f) ≃ₜ ↥(Set.range g)) := by
  have hq := IsQuotientMap.of_surjective_continuous
    Set.rangeFactorization_surjective hf.rangeFactorization
  have hr := IsQuotientMap.of_surjective_continuous
    Set.rangeFactorization_surjective hg.rangeFactorization
  have he : Setoid.ker (Set.rangeFactorization f) = Setoid.ker (Set.rangeFactorization g) := by
    refine Setoid.ext fun i j => ?_
    change Set.rangeFactorization f i = Set.rangeFactorization f j ↔
      Set.rangeFactorization g i = Set.rangeFactorization g j
    rw [Subtype.ext_iff,Subtype.ext_iff]
    exact h i j
  have e : Quotient (Setoid.ker (Set.rangeFactorization f)) ≃ₜ ↥(Set.range f) :=
    hq.homeomorph (f := ⟨_,hf.rangeFactorization⟩)
  rw [he] at e
  exact ⟨e.symm.trans (hr.homeomorph (f := ⟨_,hg.rangeFactorization⟩))⟩


variable {R : Set Y} {h j : Δ → Y}

structure Patch (R : Set Y) (h j : Δ → Y) : Prop where
  old : Function.Injective h
  fresh : Function.Injective j
  hc : Continuous h
  jc : Continuous j
  edge : ∀ v w, h v = j w ↔ v = w ∧ n v = 0
  rest : ∀ v, h v ∈ R → m v = 0
  new_rest : ∀ v, j v ∈ R → n v = 0

def paste (R : Set Y) (h j : Δ → Y) : R ⊕ Δ ⊕ Δ → Y :=
  Sum.elim Subtype.val (Sum.elim h j)

omit [T2Space Y] in
theorem Patch.on_old (p : Patch R h j) (r : R) (v : Δ) :
    r.val = h v ↔ r.val = h (left v) := by
  constructor
  · intro he
    rw [fixed v (p.rest _ (he ▸ r.property)),he]
  · intro he
    have hh := p.rest _ (show h (left v) ∈ R from he ▸ r.property)
    simp only [left,ms] at hh
    rwa [fixed v (by linarith)] at he

omit [T2Space Y] in
theorem Patch.on_new (p : Patch R h j) (r : R) (v : Δ) :
    r.val = j v ↔ r.val = h (right v) := by
  constructor
  · intro he
    have hh := p.new_rest _ (show j v ∈ R from he ▸ r.property)
    rw [← (join v v).mpr ⟨rfl,hh⟩,← p.on_old,he]
    exact ((p.edge v v).mpr ⟨rfl,hh⟩).symm
  · intro he
    have hh := p.rest _ (show h (right v) ∈ R from he ▸ r.property)
    simp only [right,ms] at hh
    have hn : n v = 0 := by linarith [m0 v,n0 v]
    rw [← (join v v).mpr ⟨rfl,hn⟩,← p.on_old] at he
    exact he.trans ((p.edge v v).mpr ⟨rfl,hn⟩)


omit [T2Space Y] in
theorem Patch.ker (p : Patch R h j) (x y : R ⊕ Δ ⊕ Δ) :
    paste R h j x = paste R h j y ↔
      paste R (h ∘ left) (h ∘ right) x = paste R (h ∘ left) (h ∘ right) y := by
  rcases x with r|v|w <;> rcases y with s|u|t
  · rfl
  · exact p.on_old r u
  · exact p.on_new r t
  · exact eq_comm.trans ((p.on_old s v).trans eq_comm)
  · exact p.old.eq_iff.trans (p.old.comp left_inj).eq_iff.symm
  · exact (p.edge v t).trans ((join v t).symm.trans p.old.eq_iff.symm)
  · exact eq_comm.trans ((p.on_new s w).trans eq_comm)
  · exact eq_comm.trans (((p.edge u w).trans ((join u w).symm.trans
      p.old.eq_iff.symm)).trans eq_comm)
  · exact p.fresh.eq_iff.trans (p.old.comp right_inj).eq_iff.symm

omit [T2Space Y] [TopologicalSpace Y] in
theorem range_paste (R : Set Y) (h j : Δ → Y) :
    Set.range (paste R h j) = R ∪ Set.range h ∪ Set.range j := by
  ext y
  constructor
  · rintro ⟨r|v|w,rfl⟩
    · exact Or.inl (Or.inl r.property)
    · exact Or.inl (Or.inr ⟨v,rfl⟩)
    · exact Or.inr ⟨w,rfl⟩
  · rintro ((hr|⟨v,rfl⟩)|⟨w,rfl⟩)
    · exact ⟨.inl ⟨y,hr⟩,rfl⟩
    · exact ⟨.inr (.inl v),rfl⟩
    · exact ⟨.inr (.inr w),rfl⟩


omit [T2Space Y] [TopologicalSpace Y] in
theorem range_left_right (R : Set Y) (h : Δ → Y) :
    Set.range (paste R (h ∘ left) (h ∘ right)) = R ∪ Set.range h := by
  rw [range_paste]
  ext y
  constructor
  · rintro ((hr|⟨v,rfl⟩)|⟨w,rfl⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨left v,rfl⟩
    · exact Or.inr ⟨right w,rfl⟩
  · rintro (hr|⟨v,rfl⟩)
    · exact Or.inl (Or.inl hr)
    · rcases covered v with ⟨w,rfl⟩|⟨w,rfl⟩
      · exact Or.inl (Or.inr ⟨w,rfl⟩)
      · exact Or.inr ⟨w,rfl⟩

omit [T2Space Y] in
theorem cont_paste (R : Set Y) {h j : Δ → Y} (hh : Continuous h) (hj : Continuous j) :
    Continuous (paste R h j) :=
  continuous_subtype_val.sumElim (hh.sumElim hj)

theorem Patch.attach (p : Patch R h j) (hr : IsCompact R) :
    Nonempty (↥(R ∪ Set.range h ∪ Set.range j) ≃ₜ ↥(R ∪ Set.range h)) := by
  letI : CompactSpace R := isCompact_iff_compactSpace.mp hr
  have he := same_kernel (cont_paste R p.hc p.jc)
    (cont_paste R (p.hc.comp cont_left) (p.hc.comp cont_right)) p.ker
  rw [range_paste,range_left_right] at he
  exact he

end CFMP7.Combinatorics.Hinge

