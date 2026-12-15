import Lean_Code.Foundations.Shared.Ball

/-! R2 §3. Version of CFMP7.Combinatorics.Cap in a vertex link.
    A triangle attached along an exposed link edge. Keep a fixed finite ambient vertex type, including vertices
    not yet used (their barycentric coordinates are zero). -/
noncomputable section
namespace CFMPA.Corner
open Finset
open scoped Classical
variable {V : Type}

/-- The new tip is b, the opposite old vertex is a. -/
structure Cap (V : Type) where
  s : Finset V
  card : s.card = 2
  a : V
  b : V
  na : a ∉ s
  nb : b ∉ s
  ne : a ≠ b

namespace Cap
variable (c : Cap V)

theorem nonempty : c.s.Nonempty := card_pos.mp (by rw [c.card]; decide)

def depth (v : V → ℝ) : ℝ := c.s.inf' c.nonempty v

theorem depth_le (v : V → ℝ) {i} (hi : i ∈ c.s) : c.depth v ≤ v i :=
  inf'_le _ hi

theorem depth_nonneg {v : V → ℝ} (h : ∀ i, 0 ≤ v i) : 0 ≤ c.depth v :=
  le_inf' _ _ (fun i _ => h i)

theorem cont_depth : Continuous c.depth :=
  Continuous.finset_inf'_apply (f := fun i (v : V → ℝ) => v i) c.nonempty
    (fun i _ => continuous_apply i)

def changeTo (v : V → ℝ) (x y m : ℝ) (i : V) : ℝ :=
  v i + (if i ∈ c.s then m - c.depth v else 0) +
    (if i = c.a then x - v c.a else 0) + (if i = c.b then y - v c.b else 0)

@[simp] theorem at_a (v : V → ℝ) (x y m : ℝ) : c.changeTo v x y m c.a = x := by
  simp [changeTo,c.na,c.ne]

@[simp] theorem at_b (v : V → ℝ) (x y m : ℝ) : c.changeTo v x y m c.b = y := by
  simp [changeTo,c.nb,c.ne.symm]

theorem on_face (v : V → ℝ) (x y m : ℝ) {i} (hi : i ∈ c.s) :
    c.changeTo v x y m i = v i + (m - c.depth v) := by
  have ha : i ≠ c.a := by rintro rfl; exact c.na hi
  have hb : i ≠ c.b := by rintro rfl; exact c.nb hi
  simp [changeTo,ha,hb,hi]

theorem outside (v : V → ℝ) (x y m : ℝ) {i} (hi : i ∉ c.s) (ha : i ≠ c.a) (hb : i ≠ c.b) :
    c.changeTo v x y m i = v i := by
  simp [changeTo,hi,ha,hb]

@[simp] theorem depth_change (v : V → ℝ) (x y m : ℝ) :
    c.depth (c.changeTo v x y m) = m := by
  apply le_antisymm
  · obtain ⟨i,hi,e⟩ := c.s.exists_mem_eq_inf' c.nonempty v
    have hh := c.depth_le (c.changeTo v x y m) hi
    rw [c.on_face v x y m hi,← show c.depth v = v i from e] at hh
    linarith
  · apply le_inf'
    intro i hi
    rw [c.on_face v x y m hi]
    linarith [c.depth_le v hi]

theorem twice (v : V → ℝ) (x y m : ℝ) :
    c.changeTo (c.changeTo v x y m) (v c.a) (v c.b) (c.depth v) = v := by
  funext i
  by_cases ha : i = c.a
  · subst i; simp
  by_cases hb : i = c.b
  · subst i; simp
  by_cases hi : i ∈ c.s
  · rw [c.on_face _ _ _ _ hi,c.depth_change,c.on_face _ _ _ _ hi]; ring
  · rw [c.outside _ _ _ _ hi ha hb,c.outside _ _ _ _ hi ha hb]

theorem cont_change {x y m : (V → ℝ) → ℝ} (hx : Continuous x) (hy : Continuous y)
    (hm : Continuous m) : Continuous (fun v => c.changeTo v (x v) (y v) (m v)) := by
  have hd := c.cont_depth
  apply continuous_pi
  intro i
  unfold changeTo
  split_ifs <;> fun_prop

theorem nonneg {v : V → ℝ} {x y m : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 ≤ m) : ∀ i, 0 ≤ c.changeTo v x y m i := by
  intro i
  by_cases ha : i = c.a
  · subst i; rwa [c.at_a]
  by_cases hb : i = c.b
  · subst i; rwa [c.at_b]
  by_cases hi : i ∈ c.s
  · rw [c.on_face _ _ _ _ hi]
    linarith [c.depth_le v hi]
  · rw [c.outside _ _ _ _ hi ha hb]
    exact hv i

theorem total [Fintype V] (v : V → ℝ) (x y m : ℝ) :
    ∑ i, c.changeTo v x y m i = ∑ i, v i + 2 * (m - c.depth v) +
      (x - v c.a) + (y - v c.b) := by
  simp only [changeTo,sum_add_distrib,← sum_filter]
  have hh (i : V) : (univ.filter fun j => j = i) = {i} := by ext; simp
  simp [c.card,hh,mul_sub]


def openCap (v : V → ℝ) :=
  let q := min (v c.a / 2) (c.depth v)
  c.changeTo v (v c.a - 2*q) (2*(c.depth v - q)) (2*q)

def closeCap (v : V → ℝ) :=
  c.changeTo v (v c.a + 2*c.depth v/2) 0 (v c.b/2 + c.depth v/2)

theorem cont_open : Continuous c.openCap := by
  have hd := c.cont_depth
  unfold openCap
  apply c.cont_change <;> fun_prop

theorem cont_close : Continuous c.closeCap := by
  have hd := c.cont_depth
  unfold closeCap
  apply c.cont_change <;> fun_prop

theorem close_open (v : V → ℝ) (hb : v c.b = 0) : c.closeCap (c.openCap v) = v := by
  let q := min (v c.a / 2) (c.depth v)
  unfold closeCap openCap
  simp only [at_a,at_b,depth_change]
  change c.changeTo (c.changeTo v _ _ _) (v c.a - 2*q + 2*(2*q)/2) 0
    (2*(c.depth v - q)/2 + 2*q/2) = _
  rw [show v c.a - 2*q + 2*(2*q)/2 = v c.a by ring,
    show 2*(c.depth v - q)/2 + 2*q/2 = c.depth v by ring,← hb]
  exact c.twice _ _ _ _

theorem open_close (v : V → ℝ) (hv : ∀ i, 0 ≤ v i) (h : v c.a = 0 ∨ v c.b = 0) :
    c.openCap (c.closeCap v) = v := by
  have he : min ((v c.a + 2*c.depth v/2)/2) (v c.b/2 + c.depth v/2) = c.depth v/2 := by
    rcases h with ha|hb
    · rw [min_eq_left (by linarith [hv c.b])]
      linarith
    · rw [min_eq_right (by linarith [hv c.a])]
      linarith
  simp only [openCap,closeCap,at_a,depth_change,he]
  rw [show v c.a + 2*c.depth v/2 - 2*(c.depth v/2) = v c.a by ring,
    show 2*(v c.b/2 + c.depth v/2 - c.depth v/2) = v c.b by ring,
    show 2*(c.depth v/2) = c.depth v by ring]
  exact c.twice _ _ _ _


variable [Fintype V]

def ridge (v : V → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧
  ∀ i, i ∉ c.s → i ≠ c.a → i ≠ c.b → v i = 0

def newCell : Set (V → ℝ) := {v | c.ridge v ∧ v c.a = 0}
def oldCell : Set (V → ℝ) := {v | c.ridge v ∧ v c.b = 0}

theorem close_into (v : V → ℝ) (hv : c.ridge v) : c.closeCap v ∈ c.oldCell := by
  have hd := c.depth_nonneg hv.1
  unfold closeCap
  refine ⟨⟨c.nonneg hv.1 ?_ le_rfl ?_,?_,?_⟩,c.at_b _ _ _ _⟩
  · linarith [hv.1 c.a]
  · linarith [hv.1 c.b]
  · rw [c.total,hv.2.1]; ring
  · intro i hi ha hb
    rw [c.outside _ _ _ _ hi ha hb,hv.2.2 i hi ha hb]

theorem open_into (v : V → ℝ) (hv : v ∈ c.oldCell) :
    c.openCap v ∈ c.oldCell ∪ c.newCell := by
  let q := min (v c.a / 2) (c.depth v)
  have he : c.ridge (c.openCap v) := by
    have H := c.depth_nonneg hv.1.1
    have hx : 0 ≤ q := le_min (by linarith [hv.1.1 c.a]) H
    change c.ridge (c.changeTo v (v c.a - 2*q) (2*(c.depth v - q)) (2*q))
    refine ⟨c.nonneg hv.1.1 ?_ ?_ ?_,?_,?_⟩
    · linarith [show q ≤ v c.a / 2 from min_le_left _ _]
    · linarith [show q ≤ c.depth v from min_le_right _ _]
    · linarith
    · rw [c.total,hv.1.2.1,hv.2]; ring
    · intro i hi ha hb
      rw [c.outside _ _ _ _ hi ha hb,hv.1.2.2 i hi ha hb]
  rcases le_total (v c.a / 2) (c.depth v) with h|h
  · right
    refine ⟨he,?_⟩
    simp only [openCap,at_a,min_eq_left h]; ring
  · left
    exact ⟨he,by simp [openCap,min_eq_right h]⟩

variable {S : Set (V → ℝ)}

structure Free (S : Set (V → ℝ)) : Prop where
  nonneg : ∀ v ∈ S, ∀ i, 0 ≤ v i
  fresh : ∀ v ∈ S, v c.b = 0
  contains : c.oldCell ⊆ S
  only : ∀ v ∈ S, 0 < c.depth v → v ∈ c.oldCell

omit [Fintype V] in
theorem close_fixed (v : V → ℝ) (hb : v c.b = 0) (hd : c.depth v = 0) :
    c.closeCap v = v := by
  funext i
  simp [closeCap,changeTo,hb,hd]

theorem open_mem (h : c.Free S) {v} (hv : v ∈ S) : c.openCap v ∈ S ∪ c.newCell := by
  rcases (c.depth_nonneg (h.nonneg v hv)).eq_or_lt with he|hl
  · have eq := c.open_close v (h.nonneg v hv) (Or.inr (h.fresh v hv))
    rw [c.close_fixed _ (h.fresh _ hv) he.symm] at eq
    rw [eq]
    exact Or.inl hv
  · rcases c.open_into v (h.only _ hv hl) with hm|hm
    · exact Or.inl (h.contains hm)
    · exact Or.inr hm

theorem close_mem (h : c.Free S) {v} (hv : v ∈ S ∪ c.newCell) : c.closeCap v ∈ S := by
  rcases hv with hv|hv
  · rcases (c.depth_nonneg (h.nonneg v hv)).eq_or_lt with he|hl
    · rw [c.close_fixed _ (h.fresh _ hv) he.symm]; exact hv
    · exact h.contains (c.close_into _ (h.only _ hv hl).1)
  · exact h.contains (c.close_into _ hv.1)

theorem right (h : c.Free S) {v} (hv : v ∈ S ∪ c.newCell) : c.openCap (c.closeCap v) = v := by
  rcases hv with hv|hv
  · exact c.open_close _ (h.nonneg v hv) (Or.inr (h.fresh _ hv))
  · exact c.open_close _ hv.1.1 (Or.inl hv.2)

def attach (h : c.Free S) : ↥S ≃ₜ ↥(S ∪ c.newCell) where
  toFun v := ⟨c.openCap v.val,c.open_mem h v.property⟩
  invFun v := ⟨c.closeCap v.val,c.close_mem h v.property⟩
  left_inv v := Subtype.ext (c.close_open _ (h.fresh _ v.property))
  right_inv v := Subtype.ext (c.right h v.property)
  continuous_toFun := (c.cont_open.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (c.cont_close.comp continuous_subtype_val).subtype_mk _

end Cap
end CFMPA.Corner

