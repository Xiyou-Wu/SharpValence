import Lean_Code.Foundations.Flow.WaveLift

namespace CFMP7.Flow.Wave
open Ball Combinatorics Curvature Finset
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {n : ℕ} {a b c d o : V}
  {t : Tet V} {p q : Point V}

theorem Local.lift (hl : Local D) (o : V) (hs : Shellable E) (sub : E.blocks ⊆ D.blocks) :
    Lifts D E o := by
  induction hs with
  | @single E t hb =>
    intro x hx p hp he
    obtain ⟨s,hs,hx⟩ := hx
    rw [hb,mem_singleton] at hs
    subst s
    have hh := jump_block hl hp (show t ∈ D.blocks from sub (by simp [hb])) (he ▸ hx)
    exact ⟨jump D o p,jump_self hl he,by simpa [hb] using hh⟩
  | @cap E F t a b c d _ hf fresh hb hr ih =>
    have prev := ih ((show E.blocks ⊆ F.blocks by rw [hb]; exact subset_insert _ _).trans sub)
    obtain ⟨s,hs,⟨ha,hb'⟩,hc⟩ := hf.1.2.2.2
    refine Lifts.extend (a:=a) hl prev sub hb (by simp [hr]) ⟨s,hs,ha⟩ ?_
    intro i hi hu ne
    rw [hr] at hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨ne,s,hs,ha,hb'⟩
    · exact ⟨ne,s,hs,ha,hc⟩
    obtain ⟨u,hu,hd⟩ := hu
    exact (fresh u hu hd).elim
  | @hinge E F t a b c d _ f g _ hb hr _ ih =>
    have prev := ih ((show E.blocks ⊆ F.blocks by rw [hb]; exact subset_insert _ _).trans sub)
    obtain ⟨s,hs,⟨ha,hb'⟩,hc⟩ := f.1.2.2.2
    obtain ⟨v,hv,⟨va,_⟩,hd⟩ := g.1.2.2.2
    refine Lifts.extend (a:=a) hl prev sub hb (by simp [hr]) ⟨s,hs,ha⟩ ?_
    intro i hi _ ne
    rw [hr] at hi
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact (ne rfl).elim
    · exact ⟨ne,s,hs,ha,hb'⟩
    · exact ⟨ne,s,hs,ha,hc⟩
    · exact ⟨ne,v,hv,va,hd⟩

theorem Edge.used (h : Edge D a b) : Used D a := by
  obtain ⟨_,t,ht,ha,_⟩ := h
  exact ⟨t,ht,ha⟩

structure Cover (D : Ball.Complex V) (o : V) (g : V → Point V) : Prop where
  root : g o = origin o
  mark : ∀ i, Used D i → label (g i) = i
  hop : ∀ ⦃i j⦄, Edge D i j → Hop D o (g i) (g j)

theorem section_at (hl : Local D) (hs : Shellable D) (hu : Used D o) :
    ∃ g, Cover D o g := by
  obtain ⟨g,hg,h⟩ := hl.lift o hs (fun _ h => h) o hu _ (origin_alive D o) rfl
  refine ⟨g,hg,?_,?_⟩
  · rintro i ⟨t,ht,hi⟩
    exact ((h _ ht).1 _ hi).2
  rintro i j ⟨ne,t,ht,ha,hb⟩
  exact (h _ ht).2 _ ha _ hb ne

theorem Hop.at_one (h : Hop D o (origin o) p) :
    ∃ x : Node V 1, p = ⟨1,x⟩ := by
  unfold origin at h
  cases h with
  | up => exact ⟨_,rfl⟩
  | across _ _ hp => simp [Peer] at hp

theorem Hop.shared {x y : Node V (n+1)} (h : Hop D o ⟨n+1,x⟩ ⟨n+1,y⟩) :
    ∃ p ∈ prev x, p ∈ prev y ∧ face D (val p) (val x) (val y) := by
  cases h with
  | across _ _ hp => exact peerExists hp

theorem Hop.triangle (hl : Local D) (ha : Hop D o (origin o) p)
    (hb : Hop D o (origin o) q) (h : Hop D o p q) :
    face D o (label p) (label q) := by
  obtain ⟨x,rfl⟩ := ha.at_one
  obtain ⟨y,rfl⟩ := hb.at_one
  obtain ⟨r,hr,_,hf⟩ := h.shared
  have hh : x ∈ Live D o 1 := ha.alive
  have hu := (hl.coherent o 0 hh hr).1
  rw [Live] at hu
  have he : val r = o := (show r = (show Node V 0 from o) from hu) ▸ rfl
  rw [he] at hf
  exact hf

theorem flag (hl : Local D) (hs : Shellable D)
    (ab : Edge D a b) (bc : Edge D b c) (ac : Edge D a c) :
    face D a b c := by
  obtain ⟨g,G⟩ := section_at hl hs ab.used
  have hb := G.hop ab
  have hc := G.hop ac
  rw [G.root] at hb hc
  have hh := Hop.triangle hl hb hc (G.hop bc)
  rw [G.mark _ bc.used,G.mark _ bc.flip.used] at hh
  exact hh

theorem clique (hl : Local D) (hs : Shellable D)
    (ab : Edge D a b) (ac : Edge D a c) (ad : Edge D a d)
    (bc : Edge D b c) (bd : Edge D b d) (cd : Edge D c d) :
    sectors D a b c d :=
  (hl a).filled (flag hl hs ab bc ac) (flag hl hs ac cd ad) (flag hl hs ad bd.flip ab)

end CFMP7.Flow.Wave
