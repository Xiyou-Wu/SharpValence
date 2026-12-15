import Lean_Code.Foundations.Winding.Bary

/-! R1 §5. A ray toward the sum of three boundary normals cannot
exit through any exposed face. The opposite sign of the adjacent
fourth vertex then gives the unique next positive tetrahedron. -/
namespace CFMP7.Winding.Sweep
open Ball Spec Equiv
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {p : V → V3}

theorem order_face (i : Fin 4) : ∃ σ : Equiv.Perm (Fin 4), Perm.sign σ = 1 ∧ σ 3 = i := by
  by_cases h : 3 = i
  · exact ⟨1,map_one _,h⟩
  refine ⟨swap 3 i * swap 0 1, ?_, ?_⟩
  · rw [map_mul,Perm.sign_swap h,Perm.sign_swap (by decide),neg_mul_neg,one_mul]
  · exact swap_apply_left (3 : Fin 4) i

def Adj (t : Blocks D) (_ : Fin 4) (s : Blocks D) (j : Fin 4) :=
  s.val ≠ t.val ∧ ∀ l, l ≠ j → s.val l ∈ Set.range t.val

theorem unique_adj [Fintype V] (hq : Qualified D) : Unique (Adj (D:=D)) := by
  intro t i v k s j ht hv
  obtain ⟨σ,hσ,rfl⟩ := order_face j
  let x := s.val (σ 0)
  let y := s.val (σ 1)
  let z := s.val (σ 2)
  have ho : oriented s.val x y z := ⟨σ,hσ,rfl,rfl,rfl⟩
  have inj := (D.simple _ s.property).comp σ.injective
  have aux (u : Blocks D) (l : Fin 4) (hu : Adj u l s (σ 3)) :
      oriented u.val y x z :=
    (face_order (show x ≠ y from inj.ne (by decide))
      (show x ≠ z from inj.ne (by decide)) (show y ≠ z from inj.ne (by decide))
      (show contains u.val x y from ⟨hu.2 _ (σ.injective.ne (by decide)),
        hu.2 _ (σ.injective.ne (by decide))⟩)
      (show z ∈ Set.range u.val from hu.2 _ (σ.injective.ne (by decide)))).resolve_left
      (hq.2.2.1 s.val s.property _ u.property hu.1 _ _ _ ho)
  apply Subtype.ext
  by_contra hn
  exact hq.2.2.1 _ t.property _ v.property hn _ _ _ (aux t i ht) (aux v k hv)

variable {t s : Tet V} {σ τ : Equiv.Perm (Fin 4)}

theorem adjacent_slope (ht : 0 < A p t) (hs : 0 < A p s)
    (ht' : Perm.sign σ = 1) (hs' : Perm.sign τ = -1)
    (hx : s (τ 0) = t (σ 0)) (hy : s (τ 1) = t (σ 1)) (hz : s (τ 2) = t (σ 2))
    {q : V4} (hn : bary p t q (σ 3) < 0) : 0 < bary p s q (τ 3) := by
  let L := lastRow (normal (p (t (σ 0)))) (normal (p (t (σ 1)))) (normal (p (t (σ 2))))
  have h0 : L (normal (p (t (σ 0)))) = 0 :=
    Matrix.det_zero_of_row_eq (i := (0 : Fin 4)) (j := 3) (by decide) rfl
  have h1 : L (normal (p (t (σ 1)))) = 0 :=
    Matrix.det_zero_of_row_eq (i := (1 : Fin 4)) (j := 3) (by decide) rfl
  have h2 : L (normal (p (t (σ 2)))) = 0 :=
    Matrix.det_zero_of_row_eq (i := (2 : Fin 4)) (j := 3) (by decide) rfl
  have hp : 0 < L (normal (p (t (σ 3)))) := by
    have H := signed_det p t σ
    simp [ht'] at H
    exact ht.trans_eq H.symm
  have hm : L (normal (p (s (τ 3)))) < 0 := by
    have H := signed_det p s τ
    simp [hs',hx,hy,hz] at H
    exact H.trans_lt (neg_neg_of_pos hs)
  have he := (scalar_face ht q σ L h0 h1 h2).trans_lt (mul_neg_of_neg_of_pos hn hp)
  rw [scalar_face hs q τ L (hx.symm ▸ h0) (hy.symm ▸ h1) (hz.symm ▸ h2)] at he
  exact pos_of_mul_neg_left he hm.le

theorem adjacent_facet (ht : 0 < A p t) (hs : 0 < A p s)
    (hx : s (τ 0) = t (σ 0)) (hy : s (τ 1) = t (σ 1)) (hz : s (τ 2) = t (σ 2))
    {w : V4} (h0 : bary p t w (σ 3) = 0) (hh : ∀ i, i ≠ σ 3 → 0 < bary p t w i) :
    bary p s w (τ 3) = 0 ∧ ∀ j, j ≠ τ 3 → 0 < bary p s w j := by
  have he := congrArg (bary p s) (reconstruct_perm ht w σ)
  rw [h0,zero_smul,add_zero,← hx,← hy,← hz] at he
  have h1 := hh (σ 0) (σ.injective.ne (by decide))
  have h2 := hh (σ 1) (σ.injective.ne (by decide))
  have h3 := hh (σ 2) (σ.injective.ne (by decide))
  simp only [map_add,map_smul,bary_row hs] at he
  rw [he]
  constructor
  · simp [τ.injective.eq_iff]
  intro j hj
  obtain ⟨i,rfl⟩ := τ.surjective j
  fin_cases i <;> simp [τ.injective.eq_iff,h1,h2,h3] at hj ⊢

theorem adjacent_exists [Fintype V] (hq : Qualified D) (hp : Representative D p)
    (ht : t ∈ D.blocks) (ha : 0 < A p t) (hσ : Perm.sign σ = 1)
    {a b c : V} (hn : bary p t (normal (p a) + normal (p b) + normal (p c)) (σ 3) < 0) :
    ∃ s ∈ D.blocks, s ≠ t ∧ ∃ τ : Equiv.Perm (Fin 4), Perm.sign τ = -1 ∧
      s (τ 0) = t (σ 0) ∧ s (τ 1) = t (σ 1) ∧ s (τ 2) = t (σ 2) := by
  let x := t (σ 0)
  let y := t (σ 1)
  let z := t (σ 2)
  have ho : oriented t x y z := ⟨σ,hσ,rfl,rfl,rfl⟩
  have inj := (D.simple _ ht).comp σ.injective
  have hf : face D x y z := ⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),
    t,ht,⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩
  by_contra he
  have hb : outer D x y z := by
    refine ⟨hf,t,⟨ht,⟨⟨_,rfl⟩,⟨_,rfl⟩⟩,⟨_,rfl⟩⟩,?_⟩
    rintro s ⟨hs,hxy,hz⟩
    by_contra hne
    change s ≠ t at hne
    obtain ⟨τ,hτ,hy,hx,hz'⟩ := (face_order hf.1 hf.2.1 hf.2.2.1 hxy hz).resolve_left
      (hq.2.2.1 _ ht _ hs hne.symm _ _ _ ho)
    apply he
    refine ⟨s,hs,hne,τ * swap 0 1,?_,?_,?_,hz'⟩
    · rw [map_mul,hτ,one_mul,Perm.sign_swap (by decide)]
    · simpa using hx
    · simpa using hy
  obtain ⟨L,hx,hy,hz,hpos⟩ := outer_support hp hb (M:=1) Matrix.det_one
  simp only [Matrix.one_mulVec] at hx hy hz hpos
  have hL (w) : 0 ≤ L (normal (p w)) := by
    by_cases h : w = x
    · subst w; exact hx.ge
    by_cases h' : w = y
    · subst w; exact hy.ge
    by_cases h'' : w = z
    · subst w; exact hz.ge
    exact (hpos _ h h' h'').le
  have h3 := hpos (t (σ 3)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
  have hl := (scalar_face ha _ σ L hx hy hz).trans_lt (mul_neg_of_neg_of_pos hn h3)
  rw [map_add,map_add] at hl
  exact hl.not_ge (add_nonneg (add_nonneg (hL _) (hL _)) (hL _))

theorem crossing [Fintype V] (hq : Qualified D) (hp : Representative D p)
    (ha : ∀ t ∈ D.blocks, 0 < A p t) (v : V4) (a b c : V) :
    Crossing (co p D v) (co p D (normal (p a) + normal (p b) + normal (p c))) Adj := by
  let q := normal (p a) + normal (p b) + normal (p c)
  intro r t i hf hn
  obtain ⟨σ,hσ,rfl⟩ := order_face i
  have hn' : bary p t.val q (σ 3) < 0 := hn
  obtain ⟨s,hs,hne,τ,hτ,hx,hy,hz⟩ :=
    adjacent_exists hq hp t.property (ha _ t.property) hσ hn'
  refine ⟨⟨s,hs⟩,τ 3,?_,adjacent_slope (ha _ t.property) (ha _ hs) hσ hτ hx hy hz hn',
    hne,?_⟩
  · have eq (u : Blocks D) (j : Fin 4) :
        val (co p D v) (co p D q) r u j = bary p u.val (v + r • q) j := by
      simp [val,co]
    change facet (co p D v) (co p D q) r t (σ 3) at hf
    change facet (co p D v) (co p D q) r ⟨s,hs⟩ (τ 3)
    simp only [facet,eq] at hf ⊢
    exact adjacent_facet (ha _ t.property) (ha _ hs) hx hy hz hf.1 hf.2
  · intro l hl
    obtain ⟨j,rfl⟩ := τ.surjective l
    fin_cases j
    · exact ⟨_,hx.symm⟩
    · exact ⟨_,hy.symm⟩
    · exact ⟨_,hz.symm⟩
    · exact (hl rfl).elim

end
end CFMP7.Winding.Sweep

namespace CFMP7.Winding
open Ball Sweep

theorem cones_disjoint : ∀ (V : Type) [Fintype V] (D : Ball.Complex V), Qualified D →
    ∀ p, Representative D p → (∀ t ∈ D.blocks, 0 < A p t) →
    ∀ t ∈ D.blocks, ∀ s ∈ D.blocks, t ≠ s → Disjoint (OpenCone p t) (OpenCone p s) := by
  intro V _ D hq p hp ha t ht s hs hn
  by_contra he
  obtain ⟨w,hw,hw'⟩ := Set.not_disjoint_iff.mp he
  let a := t 0
  obtain ⟨b,c,hf⟩ := hq.2.1 a
  let q := normal (p a) + normal (p b) + normal (p c)
  obtain ⟨v,hv,hv',hg⟩ := generic_point ha (co p D q) ⟨t,ht⟩ ⟨s,hs⟩ hw hw'
  exact hn (congrArg Subtype.val
    (Sweep.single hg (crossing hq hp ha v a b c) (unique_adj hq) (terminal_face hp ha hf) hv hv'))

end CFMP7.Winding

