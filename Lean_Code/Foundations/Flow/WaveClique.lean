import Lean_Code.Foundations.Flow.WaveChords

/-! Any nonempty collection of blocks of a shellable ball has a
    private edge. Thus five pairwise adjacent vertices are impossible
    once the four-clique filling lemma has been established. -/
namespace CFMP7.Flow.Wave
open Ball Combinatorics Curvature Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {a b c d e : V} {t : Tet V}

def PrivateEdge (D : Ball.Complex V) (P : Tet V → Prop) :=
  ∃ t ∈ D.blocks, P t ∧ ∃ x y, x ≠ y ∧ contains t x y ∧
    ∀ s ∈ D.blocks, P s → contains s x y → s = t

theorem private_step (P : Tet V → Prop)
    (ih : (∃ s ∈ D.blocks, P s) → PrivateEdge D P)
    (hb : E.blocks = insert t D.blocks) (ne : a ≠ b) (ht : contains t a b)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s a b) (hx : ∃ s ∈ E.blocks, P s) :
    PrivateEdge E P := by
  by_cases hn : P t
  · refine ⟨t,by simp [hb],hn,a,b,ne,ht,?_⟩
    intro s hs hp hc
    rw [hb,mem_insert] at hs
    exact hs.resolve_right (fun hs' => fresh _ hs' hc)
  have old (s) (hs : s ∈ E.blocks) (hp : P s) : s ∈ D.blocks := by
    rw [hb,mem_insert] at hs
    exact hs.resolve_left (by rintro rfl; exact hn hp)
  obtain ⟨u,hu,pu⟩ := hx
  obtain ⟨s,hs,ps,x,y,hne,hc,he⟩ := ih ⟨u,old u hu pu,pu⟩
  exact ⟨s,by simp [hb,hs],ps,x,y,hne,hc,fun v hv pv => he _ (old v hv pv) pv⟩

theorem private_edge (h : Shellable D) (P : Tet V → Prop) :
    (∃ s ∈ D.blocks, P s) → PrivateEdge D P := by
  induction h with
  | @single D t hb =>
    rintro ⟨u,hu,pu⟩
    rw [hb,mem_singleton] at hu
    subst u
    have ht : t ∈ D.blocks := by simp [hb]
    exact ⟨t,ht,pu,_,_,(D.simple t ht).ne (show (0:Fin 4) ≠ 1 by decide),
      ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩,fun s hs _ _ => by simpa [hb] using hs⟩
  | @cap D E t a b c d _ _ fresh hb hr ih =>
    have h := states (show t ∈ E.blocks by simp [hb]) hr
    exact private_step P ih hb h.2.2.1 (by simp [contains,hr])
      (fun s hs hc => fresh _ hs hc.2)
  | @hinge D E t a b c d _ _ _ fresh hb hr _ ih =>
    have h := states (show t ∈ E.blocks by simp [hb]) hr
    exact private_step P ih hb h.2.2.2.2.2.1 (by simp [contains,hr]) fresh

theorem exact_range (hi : Function.Injective t) (ha : a ∈ Set.range t)
    (hb : b ∈ Set.range t) (hc : c ∈ Set.range t) (hd : d ∈ Set.range t)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    Set.range t = {a,b,c,d} := by
  classical
  have he : ({a,b,c,d} : Finset V) = univ.image t := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,← Set.mem_range,ha,hb,hc,hd]
    simp [card_image_of_injective _ hi,ab,ac,ad,bc,bd,cd]
  rw [← show (↑(univ.image t) : Set V) = Set.range t by ext; simp,← he]
  simp

theorem no_extension (hl : Local D) (hs : Shellable D) (ht : t ∈ D.blocks)
    (a : V) (edges : ∀ i, Edge D a (t i)) : False := by
  let S := insert a (Set.range t)
  let P (s : Tet V) := Set.range s ⊆ S
  have K {x y : V} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) : Edge D x y := by
    rcases hx with rfl|hx
    · rcases hy with rfl|⟨j,rfl⟩
      · exact (ne rfl).elim
      exact edges j
    rcases hy with rfl|hy
    · obtain ⟨i,rfl⟩ := hx
      exact (edges i).flip
    exact ⟨ne,t,ht,hx,hy⟩
  obtain ⟨u,hu,pu,x,y,ne,⟨hx,hy⟩,only⟩ := private_edge hs P
    ⟨t,ht,fun _ hi => .inr hi⟩
  have away : ∃ z ∈ S, z ∉ Set.range u := by
    by_contra! h
    have sub : univ.image t ⊆ univ.image u := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      obtain ⟨j,he⟩ := h (t i) (.inr ⟨i,rfl⟩)
      exact mem_image.mpr ⟨j,mem_univ _,he⟩
    have eq := eq_of_subset_of_card_le sub (by simp [card_image_of_injective _ (D.simple _ ht),
      card_image_of_injective _ (D.simple _ hu)])
    obtain ⟨j,hj⟩ := h a (.inl rfl)
    have hm : a ∈ univ.image u := mem_image.mpr ⟨j,mem_univ _,hj⟩
    rw [← eq] at hm
    obtain ⟨i,_,hi⟩ := mem_image.mp hm
    exact (edges i).1 hi.symm
  obtain ⟨z,hz,nz⟩ := away
  have third : ∃ w ∈ Set.range u, w ≠ x ∧ w ≠ y := by
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,rfl⟩ := hy
    have aux : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k,ki,kj⟩ := aux i j
    exact ⟨u k,⟨k,rfl⟩,(D.simple _ hu).ne ki,(D.simple _ hu).ne kj⟩
  obtain ⟨w,hw,wx,wy⟩ := third
  have nx {i : V} (hi : i ∈ Set.range u) : i ≠ z := by rintro rfl; exact nz hi
  obtain ⟨xy,xw,xz,yw,yz,wz,v,hv,vx,vy,vw,vz⟩ := clique hl hs
    (K (pu hx) (pu hy) ne) (K (pu hx) (pu hw) wx.symm) (K (pu hx) hz (nx hx))
    (K (pu hy) (pu hw) wy.symm) (K (pu hy) hz (nx hy)) (K (pu hw) hz (nx hw))
  have pv : P v := by
    unfold P
    rw [exact_range (D.simple _ hv) vx vy vw vz xy xw xz yw yz wz]
    simp [Set.insert_subset_iff,pu hx,pu hy,pu hw,hz]
  exact nz (only v hv pv ⟨vx,vy⟩ ▸ vz)

end CFMP7.Flow.Wave
