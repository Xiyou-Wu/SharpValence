import Lean_Code.Foundations.Winding.CutEuler

/-! A positively oriented boundary fan at an interior axis crosses every
generic line at least twice. On either fixed side a projective ratio
increases strictly along each directed edge. A maximum in the finite
set of vertices must therefore have a successor on the other side. -/
noncomputable section
namespace CFMP7.Winding.Cut
open Ball Spec Sweep Equiv Finset
open scoped Classical
variable {V : Type} {D : Ball.Complex V} {u v a b : V} {p : V → V3} {h : V → ℝ}

def Arrow (D : Ball.Complex V) (v a b : V) :=
  outer D v b a ∧ ∃ t ∈ D.blocks, oriented t v b a

private theorem rim_not_axis (hi : Ball.inner D u v) (ha : rim D v a) : a ≠ u := by
  rintro rfl
  apply hi.2.2
  obtain ⟨z,hz⟩ := ha
  refine ⟨z,?_⟩
  unfold outer face contains at hz ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hz ⊢
  exact hz

theorem Arrow.dest (he : Arrow D v a b) : rim D v b := ⟨a,he.1⟩

theorem Arrow.src (he : Arrow D v a b) : rim D v a := by
  refine ⟨b,?_⟩
  have hh := he.1
  unfold outer face contains at hh ⊢
  simp only [and_assoc,and_left_comm,and_comm,ne_comm] at hh ⊢
  exact hh

theorem Arrow.positive (he : Arrow D v a b) (hi : Ball.inner D u v) (hp : Representative D p) :
    0 < det p u v a b := by
  have hd := det_outer hp he.1 he.2 hi.1 (rim_not_axis hi he.dest).symm
    (rim_not_axis hi he.src).symm
  have hh := signed_det p ![u,v,a,b] (swap 0 1 * swap 1 3)
  rw [map_mul,Perm.sign_swap (by decide), Perm.sign_swap (by decide),neg_mul_neg,one_mul] at hh
  have e : det p v b a u = det p u v a b := by simpa using hh
  rwa [← e]

private theorem ratio_strict {d sx sy sr ax ay : ℝ} (hd : 0 < d) (hr : sr ≠ 0)
    (hs : 0 < sx*sy) (he : d*sr - -ax*sy = ay*sx) :
    ax*sr/sx < ay*sr/sy := by
  have hx := left_ne_zero_of_mul hs.ne'
  have hy := right_ne_zero_of_mul hs.ne'
  have h : (ay*sr/sy - ax*sr/sx) * (sx*sy) = d*sr^2 := by
    field_simp
    linear_combination -he
  exact sub_pos.mp (pos_of_mul_pos_left (h.symm ▸ mul_pos hd (sq_pos_of_ne_zero hr)) hs.le)

variable [Fintype V]

private theorem leave (hq : Qualified D) {s g : V → ℝ}
    (hn : ∀ a, rim D v a → s a ≠ 0)
    (hg : ∀ a b, Arrow D v a b → 0 < s a * s b → g a < g b)
    (r : V) (hr : rim D v r) :
    ∃ a b, Arrow D v a b ∧ 0 < s r * s a ∧ s a * s b < 0 := by
  let S := univ.filter fun a => rim D v a ∧ 0 < s r * s a
  have hm : r ∈ S := mem_filter.mpr ⟨mem_univ _,hr,mul_self_pos.mpr (hn _ hr)⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image S g ⟨r,hm⟩
  obtain ⟨ha',hs⟩ := (mem_filter.mp ha).2
  obtain ⟨b,hb⟩ := (balanced hq v a ha').2
  have h : Arrow D v a b := hb
  refine ⟨a,b,h,hs,?_⟩
  by_contra! hle
  have hp := lt_of_le_of_ne hle (Ne.symm (mul_ne_zero (hn a ha') (hn b h.dest)))
  have hh : 0 < s r * s b := by
    apply pos_of_mul_pos_left (b := s a ^ 2) _ (sq_nonneg _)
    convert mul_pos hs hp using 1
    ring
  exact (hg a b h hp).not_ge (hmax _ (mem_filter.mpr ⟨mem_univ _,h.dest,hh⟩))

private theorem crossings (hq : Qualified D) (hp : Representative D p) (hi : Ball.inner D u v)
    (f : Flag p u h) :
    ∃ a b c d, Arrow D v a b ∧ Arrow D v c d ∧ a ≠ c ∧
      (h a - h v)*(h b - h v) < 0 ∧ (h c - h v)*(h d - h v) < 0 := by
  obtain ⟨r,z,hr⟩ := hq.2.1 v
  have h₀ : rim D v r := ⟨z,hr⟩
  let F := score f v
  let s (i) := F (normal (p i))
  have hu : F (normal (p u)) = 0 := by simp [F,score,f.zeroL,f.zeroJ]
  have hv : F (normal (p v)) = 0 := by unfold F; rw [f.score_val hi.1.symm]; ring
  have hn (a) (ha : rim D v a) : s a ≠ 0 := by
    have hau := rim_not_axis hi ha
    unfold s F
    rw [f.score_val hau]
    exact mul_ne_zero (sub_ne_zero.mpr (fun e => ha.choose_spec.1.1.symm
      (f.inj hau hi.1.symm e))) (f.pos _ hau).ne'
  let g (i) := det p u v r i * s r / s i
  have hg (a b) (he : Arrow D v a b) (hs : 0 < s a * s b) : g a < g b := by
    have hd := he.positive hi hp
    apply ratio_strict hd (hn _ h₀) hs
    have hh := cramer F hu hv hd r
    rw [det_skew p u v r a] at hh
    exact hh
  have hc {a b} (he : Arrow D v a b) (hs : s a * s b < 0) :
      (h a - h v)*(h b - h v) < 0 := by
    have na := rim_not_axis hi he.src
    have nb := rim_not_axis hi he.dest
    unfold s F at hs
    rw [f.score_val na,f.score_val nb,mul_mul_mul_comm] at hs
    exact neg_of_mul_neg_left hs (mul_pos (f.pos a na) (f.pos b nb)).le
  obtain ⟨a,b,hab,_,h₁⟩ := leave hq hn hg r h₀
  obtain ⟨c,d,hcd,h₂,h₃⟩ := leave hq hn hg b hab.dest
  have ne : a ≠ c := by rintro rfl; rw [mul_comm] at h₂; exact h₂.not_ge h₁.le
  exact ⟨a,b,c,d,hab,hcd,ne,hc hab h₁,hc hcd h₃⟩

theorem Flag.rimFan_lower (f : Flag p u h) (hq : Qualified D)
    (hp : Representative D p) (hi : Ball.inner D u v) : 2 ≤ rimFan D p h u v := by
  let G (a b : V) := if outer D v b a ∧ ∃ t ∈ D.blocks, oriented t v b a
    then cut p h u v a b else 0
  have hc (a b : V) (he : Arrow D v a b) :
      G a b = if (h a - h v)*(h b - h v) < 0 then 1 else 0 := by
    have H : 0 < A p ![u,v,a,b] := he.positive hi hp
    unfold Arrow at he
    unfold G
    rw [if_pos he,cut,index,if_pos H]
  have nn (a b : V) : 0 ≤ G a b := by
    by_cases h : Arrow D v a b
    · rw [hc _ _ h]
      split <;> norm_num
    exact le_of_eq (if_neg h).symm
  have hl (a b : V) (he : Arrow D v a b) (hs : (h a - h v)*(h b - h v) < 0) :
      1 ≤ ∑ j, G a j := by
    have hh := single_le_sum (f := G a) (fun j _ => nn _ j) (mem_univ b)
    rwa [hc _ _ he, if_pos hs] at hh
  obtain ⟨a,b,c,d,hab,hcd,hne,h₁,h₂⟩ := crossings hq hp hi f
  have hh := sum_le_sum_of_subset_of_nonneg (subset_univ ({a,c} : Finset V))
    (f := fun i => ∑ j, G i j) (fun i _ _ => sum_nonneg (fun j _ => nn i j))
  rw [sum_insert (by simp [hne]),sum_singleton] at hh
  change 2 ≤ ∑ i, ∑ j, G i j
  linarith only [hh,hl a b hab h₁,hl c d hcd h₂]

theorem Flag.positive_of_transport (f : Flag p u h) (hq : Qualified D)
    (hp : Representative D p) (he : DiskEuler D u)
    (htp : ∀ e : ↥(neighbors D u), Ball.inner D u e.val → row p h e = rimFan D p h u e.val)
    {t : Tet V} (ht : t ∈ D.blocks) (hu : u ∈ Set.range t) : 0 < A p t :=
  f.positive hq hp he (fun e hi => (htp e hi).symm ▸ f.rimFan_lower hq hp hi) ht hu

end CFMP7.Winding.Cut
