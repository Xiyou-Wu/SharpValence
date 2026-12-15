import Lean_Code.Proofs.Local.Projective
import Lean_Code.Proofs.Local.Nine
import Lean_Code.Proofs.Local.Two

/-! R2 Proposition prop:canonical. A pair of adjacent simplices in the
ordered frame and the reflected ordered frame. The face normal in these
coordinates measures signed side by the last coordinate. -/
noncomputable section
namespace CFMPA.Tilt
open CFMP7 CFMP7.Realization CFMP7.Frame CFMP7.Spec
open Set Finset

def Positive (A : Realization.Gram) : Prop :=
  ∃ p : Vec, (∀ i, 0 < p i) ∧ (∀ i, row A p i = -1)

def Polar (F : Chart) (p : V4) : Prop :=
  lorentz p p < 0 ∧ ∀ j : Idx, lorentz (F (Pi.single j 1)) p = -1

/-- The three vertices on the face lie in the orthogonal hyperplane, and
its opposite vertex is strictly on the inner side. -/
def Outward (F : Chart) (i : Idx) (n : V4) : Prop :=
  lorentz n n = 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ x, lorentz n (F x) = -c * x i

theorem negative_tilt {A : Realization.Gram} (h : Positive A) (F : Chart)
    (hF : ∀ x y, lorentz (F x) (F y) = form A x y)
    (i : Idx) (n : V4) (hn : Outward F i n) : ∃ p, Polar F p ∧ lorentz n p < 0 := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨_,c,hc,hm⟩ := hn
  refine ⟨F p,⟨?_,fun j => (row_frame hF j p).trans (he j)⟩,?_⟩
  · rw [hF,form]
    exact Finset.sum_neg (fun j _ => mul_neg_of_pos_of_neg (hp j) (by rw [he]; norm_num))
      Finset.univ_nonempty
  · rw [hm]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (hp i)

def StrictFace (A B : Realization.Gram) (i : Idx) (σ : Equiv.Perm Idx) : Prop :=
  ∃ (F G : Chart) (n p q o : V4),
    (∀ x y, lorentz (F x) (F y) = form A x y) ∧
    (∀ x y, lorentz (G x) (G y) = form B x y) ∧
    (∀ x : Vec, x i = 0 → G (move σ x) = F x) ∧
    Outward F i n ∧ Outward G (σ i) (-n) ∧
    Polar F p ∧ Polar G q ∧
    lorentz n p < 0 ∧ lorentz (-n) q < 0 ∧ lorentz n p + lorentz (-n) q < 0 ∧
    (∀ x ∈ simplex F ∪ simplex G, 0 < -lorentz x o) ∧
    Set.InjOn (project o) (simplex F ∪ simplex G)

theorem strict_face {A B : Realization.Gram} {i : Idx} {σ : Equiv.Perm Idx}
    (h : Ordinary A) (k : Ordinary B) (m : Matches A B i σ)
    (ha : Positive A) (hb : Positive B) : StrictFace A B i σ := by
  let τ : Equiv.Perm Idx := Equiv.swap 3 i
  have ht : τ 3 = i := Equiv.swap_apply_left _ _
  let F := orderedFrame h τ
  let G := (orderedFrame k (τ.trans σ)).trans Frame.flip
  have hF : ∀ x y, lorentz (F x) (F y) = form A x y := ordered_form h τ
  have hG (x y) : lorentz (G x) (G y) = form B x y :=
    (mirror_inner south _ _).trans (ordered_form k _ x y)
  have hm (x : Vec) (hx : x i = 0) : G (move σ x) = F x := ordered_match h k m τ ht hx
  obtain ⟨a,hap,he⟩ := ordered_side h τ
  obtain ⟨b,hbp,hf⟩ := ordered_side k (τ.trans σ)
  have he' (x : Vec) : F x 3 = a * x i := by rw [← ht]; exact he x
  have hf' (x : Vec) : G x 3 = -b * x (σ i) := by
    change Frame.flip _ 3 = _
    rw [Frame.flip_apply]
    change -(orderedFrame k (τ.trans σ) x 3) = _
    rw [hf,Equiv.trans_apply,ht,neg_mul]
  have hs (z) : a * F.symm z i = -b * G.symm z (σ i) := by
    rw [← he',← hf',LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have hsou : Outward F i south := by
    refine ⟨by simp [south,lorentz],a,hap,fun x => ?_⟩
    simp [lorentz,south,he']
  have hnor : Outward G (σ i) (-south) := by
    refine ⟨by simp [south,lorentz],b,hbp,fun x => ?_⟩
    simp [lorentz,south,hf']
  obtain ⟨p,hp,hpt⟩ := negative_tilt ha F hF i south hsou
  obtain ⟨q,hq,hqt⟩ := negative_tilt hb G hG _ _ hnor
  obtain ⟨hpos,hinj⟩ := projective_pair σ i hF hG hm hap hbp hs
  exact ⟨F,G,south,p,q,_,hF,hG,hm,hsou,hnor,hp,hq,hpt,hqt,
    add_neg hpt hqt,hpos,hinj⟩

variable {T : Type} [Fintype T] (P : Pairing T) {L : Edge P → ℝ}

/-- The concrete local inputs to the tilt criterion, on the given gluing. -/
def StrictTilts (P : Pairing T) (L : Edge P → ℝ) : Prop :=
  ∃ hp : ∀ e, 1 < Real.cosh (L e),
    let A := gramOf (edgeMap P) (Real.cosh ∘ L) hp
    ∀ t i, StrictFace (A t) (A (P.mate t i)) i (P.label t i)

theorem strict_tilts (g : Geometry P L)
    (hp : ∀ e, 1 < Real.cosh (L e))
    (h : ∀ t, Positive (gramOf (edgeMap P) (Real.cosh ∘ L) hp t)) : StrictTilts P L := by
  obtain ⟨_,hc,_⟩ := g
  exact ⟨hp,fun t i => strict_face (hc.ordinary t) (hc.ordinary _)
    (gramOf_compatible (edgeMap P) _ hp t i) (h t) (h _)⟩

theorem strict_nine (hn : Review.NoReturn P) (hd : ∀ e, 9 ≤ degree P e)
    (g : Geometry P L) : StrictTilts P L :=
  strict_tilts P g (fun e => Local.cosh_gt (g.1 e)) (Nine.supporting_of_nine P hn hd g)

theorem strict_two (f : Edge P ≃ Bool) (hs : Two.Sparse P f)
    (h7 : 7 ≤ degree P (f.symm true))
    (hd : degree P (f.symm true) < degree P (f.symm false))
    (g : Geometry P L) : StrictTilts P L :=
  strict_tilts P g (fun e => Local.cosh_gt (g.1 e))
    (Two.supporting P f hs h7 hd (geometry_equations P g))

theorem strict_word {n : ℕ} [NeZero n] (w : Family.Word n) (hn : 2 ≤ n)
    {K : Edge (Family.pairing w) → ℝ} (g : Geometry (Family.pairing w) K) :
    StrictTilts (Family.pairing w) K :=
  strict_tilts _ g (fun e => Local.cosh_gt (g.1 e))
    (Two.word_supporting w hn (geometry_equations _ g))

/-- A direct form of the length hypothesis in Proposition prop:canonical.
Quantifying over all ordered pairs of slots is equivalent to taking the
maximum on the left and minimum on the right, since the sets are finite. -/
theorem strict_lengths (g : Geometry P L)
    (hc : ∀ (t : T) (j k : Fin 6), 2 * Real.cosh (L (read P (t,j))) <
      1 + 3 * Real.cosh (L (read P (t,k)))) : StrictTilts P L := by
  have hp (e) : 1 < Real.cosh (L e) := Local.cosh_gt (g.1 e)
  apply strict_tilts P g hp
  intro t
  let z (j : Fin 6) := Real.cosh (L (read P (t,j)))
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) z Finset.univ_nonempty
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 6)) z Finset.univ_nonempty
  apply supporting _ (show 1 ≤ z k from (hp _).le) (hj k (mem_univ _)) (hc t j k)
  · intro l m hlm
    change -z j ≤ if l = m then 1 else -z (Glue.index l m)
    rw [if_neg hlm]
    exact neg_le_neg (hj _ (mem_univ _))
  · intro l m hlm
    change (if l = m then 1 else -z (Glue.index l m)) ≤ -z k
    rw [if_neg hlm]
    exact neg_le_neg (hk _ (mem_univ _))

end CFMPA.Tilt
