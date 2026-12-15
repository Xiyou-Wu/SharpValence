import Lean_Code.Foundations.Flow.DoubleStepGeometry

noncomputable section
namespace CFMP7.Flow.DoubleStep
open Ball Curvature Combinatorics Wave Finset Spokes
open scoped Classical

abbrev Marks (V : Type) := Fin 5 → V
abbrev Arm := Fin 5 × Fin 2

structure Panel {V : Type} (D : Ball.Complex V) (X Y : Axis V) (m : Marks V) : Prop where
  inj : Function.Injective m
  faces : ∀ j, face D (X 0) (X 1) (m j)
  away : ∀ j k, m j ≠ Y k
  terminal : ∀ j, j < 2 → ∃ k, Adj D (Y k) (m j)

variable {V : Type} [Fintype V] {D : Ball.Complex V} {X Y : Axis V} {m : Marks V}
  {x y a b z w u : V}

theorem neighbor (q : Qualified D) (hi : inner D x y) (ha : face D x y a) (b : V) :
    ∃ z, face D x y z ∧ Adj D a z ∧ z ≠ b := by
  let t := (outgoing q hi).symm ⟨a,mem_link.mpr ha⟩
  have he : (outgoing q hi t).val = a := congrArg Subtype.val ((outgoing q hi).apply_symm_apply _)
  have step (s : StarBlock D x y) : Adj D (outgoing q hi s).val (incoming q hi s).val :=
    ⟨fun e => ends_ne q hi s (Subtype.ext e),s.val,s.mem,
      ⟨_,rfl⟩,⟨_,rfl⟩⟩
  have h1 := step t
  have h2 := (step (previous q hi t)).flip
  rw [he] at h1
  rw [previous_end,he] at h2
  by_cases hh : (incoming q hi t).val = b
  · exact ⟨_,mem_link.mp (outgoing q hi (previous q hi t)).property,h2,
      fun e => other_ends q hi t (Subtype.ext (e.trans hh.symm))⟩
  exact ⟨_,mem_link.mp (incoming q hi t).property,h1,hh⟩

theorem Frame.select (h : Frame D X Y) (hl : LongConstruction D) (q : Qualified D) :
    ∃ m, Panel D X Y m := by
  obtain ⟨z,hz,az,zb⟩ := neighbor q h.left (h.tri hl 0 0) (Y 1)
  obtain ⟨w,hw,bw,wa⟩ := neighbor q h.left (h.tri hl 0 1) (Y 0)
  have zw : z ≠ w := fun he => h.clear hl hz az (he.symm ▸ bw)
  let S : Finset V := {Y 0,Y 1,z,w}
  have hs : S.card ≤ 4 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)) 1)
  have hc := (hl.high _ _ h.left).trans (valence_le_link q h.left.1)
  obtain ⟨r,hr,hm⟩ := link_embedding (n:=3) (link D (X 0) (X 1) \ S)
    ((show 3 ≤ (link D (X 0) (X 1)).card-S.card by omega).trans (le_card_sdiff _ _))
  have hf (i) := mem_link.mp (mem_sdiff.mp (hm i)).1
  have nt (i) := (mem_sdiff.mp (hm i)).2
  simp only [S,mem_insert,mem_singleton,not_or] at nt
  have nz (i) := (nt i).2.2.1
  have nw (i) := (nt i).2.2.2
  refine ⟨![z,w,r 0,r 1,r 2],?_,?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [zw,zw.symm,nz,nw,Ne.symm (nz _),Ne.symm (nw _),hr.eq_iff]
  · intro i
    fin_cases i <;> first | exact hz | exact hw | exact hf _
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact az.1.symm | exact zb | exact wa | exact bw.1.symm | exact (nt _).1 | exact (nt _).2.1
  · intro i hi
    fin_cases i <;> first | exact ⟨0,az⟩ | exact ⟨1,bw⟩ | contradiction

def row (p : Arm) : Row := if p.1 < 2 then .nearPrivate else .two .N .N

def Offer (D : Ball.Complex V) (X Y : Axis V) (m : Marks V) (p : Arm) (d : Fin 4 → V) :=
  Function.Injective d ∧ ∀ k, d k ∈ outside D (X p.2) (X (bar p.2)) (m p.1) ∧
    ∀ w, face D (X 0) (X 1) w → (∀ j, w ≠ Y j) → m p.1 ≠ w →
      d k ∈ outside D (X p.2) (X (bar p.2)) w → 6.068 ≤ cost (row p) k

theorem near_options (hl : LongConstruction D) (q : Qualified D)
    (hz : face D x y z) (hi : inner D x z) (ha : a ∈ third D x y z) :
    ∃ d : Fin 4 → V, Function.Injective d ∧ ∀ k, d k ∈ outside D x y z ∧
      ∀ w, face D x y w → w ≠ a → z ≠ w → d k ∈ outside D x y w → k = 3 := by
  let S := outside D x y z
  let T := ((third D x y z).erase a).biUnion fun v => (third D x z v).erase y
  have hs : 4 ≤ S.card := outside_card hl q hz hi
  have ht : T.card ≤ 1 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _v ∈ (third D x y z).erase a, 1 := by
        refine sum_le_sum ?_
        intro v hv
        obtain ⟨hx,hy,hv'⟩ := mem_third.mp (mem_erase.mp hv).2
        have hh := third_bound hl q (flag (from_long hl) hl.shell (Wave.front (edge_symm hz)) hv' hx)
        have hym : y ∈ third D x z v := mem_third.mpr
          ⟨Wave.front hz,(Wave.front (Wave.turn hz)).flip,hy.flip⟩
        rw [card_erase_of_mem hym]
        omega
      _ ≤ 1 := by simp [card_erase_of_mem ha]; have := third_bound hl q hz; omega
  obtain ⟨r,hr,hm⟩ := link_embedding (n:=3) (S \ T)
    ((show 3 ≤ S.card-T.card by omega).trans (le_card_sdiff _ _))
  have hc : (univ.image r).card = 3 := by simp [card_image_of_injective _ hr]
  obtain ⟨b,hb,hn⟩ := not_subset.mp (show ¬ S ⊆ univ.image r from by
    intro sub; have := card_le_card sub; omega)
  have ne (i) : r i ≠ b := fun he => hn (mem_image.mpr ⟨i,mem_univ _,he⟩)
  have sound (i) := (mem_sdiff.mp (hm i)).1
  have ok (i w) (hw : face D x y w) (wa : w ≠ a) (zw : z ≠ w) (hu : r i ∈ outside D x y w) :
      False := by
    have hzw := (competitor hl hz hw (sound i) hu zw).1
    obtain ⟨hf,ny,_⟩ := outside_mem (sound i)
    exact (mem_sdiff.mp (hm i)).2 (mem_biUnion.mpr ⟨w,mem_erase.mpr ⟨wa,mem_third.mpr
      ⟨Wave.front (edge_symm hw),Wave.front (Wave.turn hw),hzw⟩⟩,mem_erase.mpr ⟨ny,mem_third.mpr
      ⟨Wave.front (edge_symm hf),Wave.front (Wave.turn hf),Wave.front (Wave.turn (outside_mem hu).1)⟩⟩⟩)
  refine ⟨![r 0,r 1,r 2,b],?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [ne,Ne.symm (ne _),hr.eq_iff]
  intro k
  fin_cases k
  · exact ⟨sound 0,fun w hw wa zw hu => (ok 0 w hw wa zw hu).elim⟩
  · exact ⟨sound 1,fun w hw wa zw hu => (ok 1 w hw wa zw hu).elim⟩
  · exact ⟨sound 2,fun w hw wa zw hu => (ok 2 w hw wa zw hu).elim⟩
  exact ⟨hb,fun _ _ _ _ _ => rfl⟩

theorem Panel.offer (h : Frame D X Y) (hm : Panel D X Y m) (hl : LongConstruction D)
    (q : Qualified D) (p : Arm) (hi : inner D (X p.2) (m p.1)) : ∃ d, Offer D X Y m p d := by
  have hz := around (hm.faces p.1) p.2
  by_cases hp : p.1 < 2
  · obtain ⟨j,hj⟩ := hm.terminal p.1 hp
    obtain ⟨d,inj,hd⟩ := near_options hl q hz hi (mem_third.mpr
      ⟨h.cross _ j,h.cross _ j,hj.flip⟩)
    refine ⟨d,inj,fun k => ⟨(hd k).1,?_⟩⟩
    intro w hw nw zw hu
    rw [(hd k).2 w (around hw _) (nw j) zw hu]
    rw [row,if_pos hp]
    exact le_rfl
  obtain ⟨d,inj,hd⟩ := options hl q hz hi
  refine ⟨d,inj,fun k => ⟨(hd k).1,?_⟩⟩
  intro w hw _ zw hu
  rcases (hd k).2 (competitor hl hz (around hw _) (hd k).1 hu zw).2 with rfl|rfl <;>
    rw [row,if_neg hp] <;> change (6.068:ℝ) ≤ Flow.D (ratio .N) <;> norm_num [Flow.D,ratio]

theorem Offer.same {p r : Arm} {d e : Fin 4 → V} {k l : Fin 4}
    (hp : Offer D X Y m p d) (hr : Offer D X Y m r e) (he : d k = e l) : p.2 = r.2 := by
  have hu := (hr.2 l).1
  rw [← he] at hu
  by_contra ne
  have eq := other _ _ ne
  rw [eq,show bar (bar p.2) = p.2 from (other _ _ (diff p.2).symm).symm] at hu
  exact separate (hp.2 k).1 hu

theorem Panel.shared (hm : Panel D X Y m) (hl : LongConstruction D)
    {d : Arm → Fin 4 → V} {p r : Arm} {k l : Fin 4}
    (hp : Offer D X Y m p (d p)) (hr : Offer D X Y m r (d r))
    (ne : (p,k) ≠ (r,l)) (he : d p k = d r l) :
    6.068 ≤ cost (row p) k ∧ ∀ s, Offer D X Y m s (d s) → ∀ j, d s j = d p k →
      (s,j) = (p,k) ∨ (s,j) = (r,l) := by
  have eq := hp.same hr he
  have nz : m p.1 ≠ m r.1 := by
    intro e
    have aux := Prod.ext (hm.inj e) eq
    subst r
    exact ne (Prod.ext rfl (hp.1 he))
  have hh := (hr.2 l).1
  rw [← he,← eq] at hh
  refine ⟨(hp.2 k).2 _ (hm.faces _) (hm.away _) nz hh,?_⟩
  intro s hs j hj
  have es := hs.same hp hj
  have hv := (hs.2 j).1
  rw [hj,es] at hv
  rcases at_most_two hl (around (hm.faces p.1) p.2) (around (hm.faces _) _) (around (hm.faces _) _)
      (hp.2 k).1 hh hv nz with e|e
  · have aux := Prod.ext (hm.inj e) es
    subst s
    exact .inl (Prod.ext rfl (hp.1 hj))
  have aux := Prod.ext (hm.inj e) (es.trans eq)
  subst s
  exact .inr (Prod.ext rfl (hr.1 (hj.trans he)))

theorem Panel.waist_ne (hm : Panel D X Y m) (h : Frame D X Y) (hl : LongConstruction D)
    {p : Arm} {d : Fin 4 → V} (hp : Offer D X Y m p d) (k i j)
    (hu : Safe D (X i) (X (bar i)) (Y j) u) : d k ≠ u := by
  rintro rfl
  by_cases he : i = p.2
  · subst i
    exact safe_disjoint hl (h.tri hl _ _) (around (hm.faces _) _) (hm.away _ _).symm hu (hp.2 k).1
  rw [other _ _ (Ne.symm he),show bar (bar p.2) = p.2 from (other _ _ (diff p.2).symm).symm] at hu
  exact separate (hp.2 k).1 hu.1

theorem Panel.free (hm : Panel D X Y m) (h : Frame D X Y) (hl : LongConstruction D)
    {p : Arm} {d : Fin 4 → V} (hp : Offer D X Y m p d) (k) :
    (∀ i, d k ≠ X i) ∧ (∀ i, d k ≠ Y i) ∧ (∀ j, d k ≠ m j) ∧ ¬face D (Y 0) (Y 1) (d k) := by
  have hu := (hp.2 k).1
  obtain ⟨hf,ne,hn⟩ := outside_mem hu
  refine ⟨?_,fun i e => hn (e.symm ▸ h.cross _ i),fun j e => hn (e.symm ▸ atRoot (hm.faces j) _),
    spoke_new h hl _ (hm.faces _) (hm.away _) hu⟩
  intro i
  by_cases he : p.2 = i
  · rw [← he]; exact hf.2.1.symm
  rw [other _ _ he]; exact ne

end CFMP7.Flow.DoubleStep
