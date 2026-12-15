import Lean_Code.Foundations.Descent.CircleGenerators

/-! R1 §7. Reduce the marked deck problem to the incidence of peripheral
circles and their cross ratios. Spanning follows from the actual flags. -/

namespace CFMP7.Descent.Rigidity
open CFMP7.Spec
noncomputable section

variable {I J Z : Type} {d : H → H → ℝ} {n m : I → V4}

theorem Ends.disjoint {u v : V4} {x y : H} (he : Ends u v x y)
    (hd : Distance d) (hu : lorentz u u = 1) (hv : lorentz v v = 1) :
    Disjoint (plane u) (plane v) := by
  refine Set.disjoint_left.mpr fun z hz hz' => ?_
  have h := (unique_foot hd hu hv he.separated he.first he.second he.formula).1.2.2 z hz z hz'
  have ee := (hd z z).2
  rw [z.property.1,neg_neg] at ee
  have hh : Real.cosh (d z z) < Real.cosh (d x y) := by
    rw [ee,(hd x y).2,he.formula]
    linarith [he.separated]
  exact h.not_gt ((cosh_lt (hd z z).1 (hd x y).1).mp hh)

theorem disjoint_of_flags {x y : H} (hd : Distance d)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (f : MatchedFlags n m x y) :
    ∃ a b, Disjoint (plane (n a)) (plane (n b)) ∧ Disjoint (plane (m a)) (plane (m b)) := by
  obtain ⟨J,hJ,L,hL,v,w,t,hx,_,corners⟩ := f
  by_contra! h
  have empty (j : J) (k : L j) : False := by
    obtain ⟨a,b,u,u',z,z',p,q,_,_⟩ := corners j k
    exact h a b (p.disjoint hd (hn a) (hn b)) (q.disjoint hd (hm a) (hm b))
  have hz (j : J) : ∑ k, v j k = (0 : V4) := Finset.sum_eq_zero fun k _ => (empty j k).elim
  have h0 : normalize 0 = 0 := by simp [normalize]
  simp only [flagPoint,hz,h0,smul_zero,Finset.sum_const_zero] at hx
  have hh := x.property.2
  rw [hx] at hh
  exact lt_irrefl _ hh

theorem three_of_span {p : J → V4} (sp : Submodule.span ℝ (Set.range p) = ⊤) :
    ∃ a b c : J, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rcases finite_or_infinite J with h|h
  · letI := Fintype.ofFinite J
    have hh := finrank_range_le_card (R := ℝ) p
    change Module.finrank ℝ (Submodule.span ℝ (Set.range p)) ≤ _ at hh
    rw [sp] at hh
    have hc : 4 ≤ Fintype.card J := by simpa [V4,Module.finrank_pi] using hh
    obtain ⟨e⟩ : Nonempty (Fin 3 ↪ J) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
    exact ⟨e 0,e 1,e 2,e.injective.ne (by decide),e.injective.ne (by decide),e.injective.ne (by decide)⟩
  · let e := Infinite.natEmbedding J
    exact ⟨e 0,e 1,e 2,e.injective.ne (by decide),e.injective.ne (by decide),e.injective.ne (by decide)⟩

def IdealMatch (K : Set H) (n m : I → V4) : Prop :=
  ∃ e : ideal K ≃ ideal K,
    (∀ i (x : ideal K), lorentz (light x.val) (n i) = 0 ↔
      lorentz (light (e x).val) (m i) = 0) ∧
    CrossRatios (distortion (fun x : ideal K => x.val) (fun x => (e x).val))

theorem approx_of_ideal_match {f : H → H} (hd : Distance d)
    (hn : ∀ i, lorentz (n i) (n i) = 1) (hm : ∀ i, lorentz (m i) (m i) = 1)
    (dev : Z → H) (g : Z ≃ Z) (conj : ∀ z, f (dev z) = dev (g z))
    (inc : ∀ i, plane (n i) ⊆ Set.range dev) (map : ∀ i, f '' plane (n i) = plane (m i))
    (flags : ∀ z, MatchedFlags n m (dev z) (dev (g z)))
    (bound : IdealMatch (Set.range dev) n m) :
    Approximation d (Set.range dev) f := by
  cases isEmpty_or_nonempty Z with
  | inl h =>
    refine ⟨Equiv.refl _,fun _ _ => rfl,by simp,0,?_⟩
    rintro _ ⟨z,_⟩
    exact isEmptyElim z
  | inr h =>
    obtain ⟨e,mark,cross⟩ := bound
    let K := Set.range dev
    let p : ideal K → Space := fun x => x.val
    let q : ideal K → Space := fun x => (e x).val
    have ip : Function.Injective p := Subtype.val_injective
    have iq : Function.Injective q := ip.comp e.injective
    have mp (i) : plane (m i) ⊆ K := by
      rw [← map]
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,rfl⟩ := inc i hx
      exact ⟨g z,(conj z).symm⟩
    have cp (i) : CircleSpan p (n i) :=
      circle_span (hn i) (inc i) (fun x hx => ⟨⟨x,hx⟩,rfl⟩)
    have cq (i) : CircleSpan q (m i) := by
      refine circle_span (hm i) (mp i) (fun x hx => ⟨e.symm ⟨x,hx⟩,?_⟩)
      simp [q]
    obtain ⟨a,b,hn',hm'⟩ := disjoint_of_flags hd hn hm (flags (Classical.arbitrary Z))
    have sp := span_of_circles (hn a) (hn b) hn' (cp a) (cp b)
    have sq := span_of_circles (hm a) (hm b) hm' (cq a) (cq b)
    obtain ⟨_,_,_,ab,ac,bc⟩ := three_of_span sp
    obtain ⟨G,iso,_,agree⟩ := exact_of_cross_ratios hd hn hm dev g flags
      (fun x => x.property.2) (fun x => (e x).property.2) ip iq sp sq cp cq mark cross ab ac bc
    exact approx_of_exact hd dev g conj G iso agree

end
end CFMP7.Descent.Rigidity
