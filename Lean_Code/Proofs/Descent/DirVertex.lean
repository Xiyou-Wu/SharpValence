import Lean_Code.Proofs.Descent.DirPair

/-! R2 Lemma 7.2. The two extreme directions at any vertex of
a finite affine polygon determine precisely two active edges.
The side pairing of the Dirichlet region partitions the actual
active edges into pairs. -/
noncomputable section
namespace CFMPA.Dir
open CFMPA.HalfPlane Real Set Filter Topology
open scoped Classical

private theorem inv_even {A : Type} (f : A → A) (hf : Function.Involutive f)
    (ne : ∀ a, f a ≠ a) : Even (Nat.card A) := by
  by_cases h : Finite A
  · letI := Fintype.ofFinite A
    let m := Fintype.equivFin A
    let p : Equiv.Perm A := ⟨f,f,hf,hf⟩
    let g (a : A) := if m a < m (f a) then (1:ℕ) else 0
    have hg (a) : g a + g (p a) = 1 := by
      change g a + g (f a) = _
      simp only [g,hf a]
      rcases lt_or_gt_of_ne (m.injective.ne (ne a)) with l|l
      · simp [l,l.not_gt]
      simp [l,l.not_gt]
    refine ⟨∑ a, g a,?_⟩
    conv_rhs => rhs;rw [← Equiv.sum_comp p g]
    rw [← Finset.sum_add_distrib]
    simp [hg,Nat.card_eq_fintype_card]
  letI : Infinite A := not_finite_iff_infinite.mp h
  simp

theorem Action.even {Γ : Type} [Group Γ] [MulAction Γ H] (h : Action Γ) (o : H) :
    Even (Nat.card {γ : Γ // γ ≠ 1 ∧ (face Γ o γ).Nontrivial}) := by
  let f (g : {γ : Γ // γ ≠ 1 ∧ (face Γ o γ).Nontrivial}) :
      {γ : Γ // γ ≠ 1 ∧ (face Γ o γ).Nontrivial} :=
    ⟨g.val⁻¹,inv_ne_one.mpr g.property.1,(h.face_nontrivial o g.val).mp g.property.2⟩
  exact inv_even f (fun g => Subtype.ext (inv_inv _))
    (fun g he => h.inv_ne_self g.property.1 (congrArg Subtype.val he))

private def turn (o z : XY) : XY := (z.2-o.2,o.1-z.1)

private theorem basis (o z y : XY) (hne : o ≠ z) :
    ∃ r t : ℝ, y = z + (r • (o-z) + t • turn o z) := by
  let d := (o.1-z.1)^2+(o.2-z.2)^2
  have hd : 0 < d := by
    rcases ne_or_eq o.1 z.1 with h|h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)
    · have h' : o.2 ≠ z.2 := fun e => hne (Prod.ext h e)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))
  refine ⟨((o.1-z.1)*(y.1-z.1)+(o.2-z.2)*(y.2-z.2))/d,
    ((z.2-o.2)*(y.1-z.1)+(o.1-z.1)*(y.2-z.2))/d,?_⟩
  apply Prod.ext <;> simp only [turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp <;> unfold d <;> ring

private theorem nonzero (o z : XY) (hne : o ≠ z) {r t : ℝ} (ht : t ≠ 0) :
    r • (o-z) + t • turn o z ≠ 0 := by
  intro e
  have h1 := congrArg Prod.fst e
  have h2 := congrArg Prod.snd e
  simp only [turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Prod.fst_zero,Prod.snd_zero] at h1 h2
  have h : t*((o.1-z.1)^2+(o.2-z.2)^2) = 0 := by
    linear_combination (z.2-o.2)*h1 + (o.1-z.1)*h2
  have h' := (mul_eq_zero.mp h).resolve_left ht
  exact hne (Prod.ext (by nlinarith [sq_nonneg (o.2-z.2)]) (by nlinarith [sq_nonneg (o.1-z.1)]))

variable {I : Type} [Finite I] (L : I → Form) (o : XY) (ho : ∀ i, L i o < 0)
  (hne : ∀ i j, i ≠ j → ∀ x ∈ side L i, ∀ y ∈ side L i, x ≠ y →
    x ∈ side L j → y ∉ side L j) (z : XY)

private def slope (i : I) := ((L i).a*(z.2-o.2)+(L i).b*(o.1-z.1))/(-L i o)

omit [Finite I] in
include ho in
private theorem line_eval (i : I) (hi : L i z = 0) (r t : ℝ) :
    L i (z + (r • (o-z) + t • turn o z)) = (-L i o) * (t * slope L o z i - r) := by
  unfold slope
  have h := (ho i).ne
  field_simp
  simp only [Form.eval,turn,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul] at hi ⊢
  linear_combination (1-r)*hi

include ho in
private theorem extreme (hz : z ∈ poly L) (oz : o ≠ z) {i : I} (hi : L i z = 0)
    (t : ℝ) (ht : t ≠ 0)
    (he : ∀ j, L j z = 0 → t * slope L o z j ≤ t * slope L o z i) :
    active L i := by
  let r := t * slope L o z i
  let w := r • (o-z) + t • turn o z
  have lin (j : I) (hj : L j z = 0) (s : ℝ) :
      L j (z + s • w) = (-L j o)*(s*t*slope L o z j - s*r) := by
    unfold w
    rw [smul_add,← mul_smul,← mul_smul,line_eval L o ho z j hj]
  have hev (j : I) : ∀ᶠ s in 𝓝[>] (0:ℝ), L j (z + s • w) ≤ 0 := by
    rcases (hz j).eq_or_lt with h|h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [lin j h,mul_assoc]
      exact mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (ho j).le)
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_left (he j h) (le_of_lt hs)))
    have hc : Continuous (fun s : ℝ => L j (z+s • w)) := by unfold Form.eval;fun_prop
    have h' : L j (z+(0:ℝ) • w) < 0 := by simpa using h
    exact ((hc.tendsto 0).eventually (eventually_le_nhds h')).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hs,hh⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (eventually_all.mpr hev)).exists
  refine ⟨z,⟨hz,hi⟩,_,⟨hh,?_⟩,fun eq => ?_⟩
  · rw [lin i hi];unfold r;ring
  have eq' : s • w = 0 := add_left_cancel (eq.symm.trans (add_zero _).symm)
  exact nonzero o z oz ht ((smul_eq_zero.mp eq').resolve_left hs.ne')

omit [Finite I] in
include ho hne in
private theorem only_extreme (oz : o ≠ z) (i : I) (hi : active L i) (hz : z ∈ side L i) :
    ∃ t : ℝ, ∀ j, L j z = 0 → i ≠ j → t * slope L o z j < t * slope L o z i := by
  obtain ⟨x,hx,y,hy,ne⟩ := hi
  obtain ⟨w,hw,zw⟩ : ∃ w ∈ side L i, z ≠ w := by
    by_cases h : z = x
    · exact ⟨y,hy,h.symm ▸ ne⟩
    exact ⟨x,hx,h⟩
  obtain ⟨r,t,eq⟩ := basis o z w oz
  have he := hw.2
  rw [eq,line_eval L o ho z i hz.2] at he
  have er := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (neg_pos.mpr (ho i)).ne')
  refine ⟨t,?_⟩
  intro j hj nij
  have h : L j w < 0 := (hw.1 j).lt_of_ne fun e =>
    hne i j nij z hz w hw zw ⟨hz.1,hj⟩ ⟨hw.1,e⟩
  rw [eq,line_eval L o ho z j hj] at h
  rw [er]
  exact sub_neg.mp (neg_of_mul_neg_right h (neg_nonneg.mpr (ho j).le))

include ho hne in
theorem vertex_degree (hz : ∃ i j, i ≠ j ∧ z ∈ side L i ∧ z ∈ side L j) :
    Nat.card {i // active L i ∧ z ∈ side L i} = 2 := by
  obtain ⟨i,j,ne,hi,hj⟩ := hz
  have oz : o ≠ z := fun e => (ho i).ne (e.symm ▸ hi.2)
  letI := Fintype.ofFinite I
  let S := Finset.univ.filter (fun k => L k z = 0)
  have mem (k) : k ∈ S ↔ L k z = 0 := by simp [S]
  have hs : S.Nonempty := ⟨i,(mem i).mpr hi.2⟩
  obtain ⟨p,hp,H⟩ := Finset.exists_max_image S (slope L o z) hs
  obtain ⟨q,hq,G⟩ := Finset.exists_min_image S (slope L o z) hs
  have ha : active L p := extreme L o ho z hi.1 oz ((mem p).mp hp) 1 one_ne_zero
    (by intro k hk; simpa using H k ((mem k).mpr hk))
  have hb : active L q := extreme L o ho z hi.1 oz ((mem q).mp hq) (-1) (by norm_num)
    (by intro k hk; simpa using G k ((mem k).mpr hk))
  have fp : z ∈ side L p := ⟨hi.1,(mem p).mp hp⟩
  have fq : z ∈ side L q := ⟨hi.1,(mem q).mp hq⟩
  have npq : p ≠ q := by
    intro eq
    obtain ⟨t,ht⟩ := only_extreme L o ho hne z oz p ha fp
    obtain ⟨k,hk,pk⟩ : ∃ k, L k z = 0 ∧ p ≠ k := by
      by_cases e : p = i
      · exact ⟨j,hj.2,by rwa [e]⟩
      exact ⟨i,hi.2,e⟩
    have e : slope L o z k = slope L o z p :=
      le_antisymm (H k ((mem k).mpr hk)) (by rw [eq]; exact G k ((mem k).mpr hk))
    exact (ht k hk pk).ne (congrArg (t * ·) e)
  let A := {k // active L k ∧ z ∈ side L k}
  let l : A := ⟨_,ha,fp⟩
  let r : A := ⟨_,hb,fq⟩
  have cover (k : A) : k = l ∨ k = r := by
    by_contra! h
    obtain ⟨t,ht⟩ := only_extreme L o ho hne z oz k.val k.property.1 k.property.2
    have hk := (mem _).mpr k.property.2.2
    rcases le_total 0 t with h0|h0
    · exact (ht p fp.2 (fun e => h.1 (Subtype.ext e))).not_ge
        (mul_le_mul_of_nonneg_left (H k.val hk) h0)
    exact (ht q fq.2 (fun e => h.2 (Subtype.ext e))).not_ge
      (mul_le_mul_of_nonpos_left (G k.val hk) h0)
  let f : Bool → A := fun b => if b then l else r
  have hlr : l ≠ r := fun e => npq (congrArg Subtype.val e)
  have e : Function.Bijective f := by
    constructor
    · intro a b
      cases a <;> cases b <;> simp [f,hlr,hlr.symm]
    intro k
    rcases cover k with e|e
    · exact ⟨true,e.symm⟩
    exact ⟨false,e.symm⟩
  exact (Nat.card_congr (Equiv.ofBijective f e).symm).trans (by simp)

end CFMPA.Dir
