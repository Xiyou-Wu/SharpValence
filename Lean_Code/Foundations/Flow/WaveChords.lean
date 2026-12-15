import Lean_Code.Foundations.Flow.WaveFlag

namespace CFMP7.Flow.Wave
open Ball Combinatorics Curvature
variable {V : Type} {D : Ball.Complex V} {n : ℕ} {a b c d e o : V}
  {p q : Point V} {g : V → Point V}

theorem Hop.predecessor {x : Node V n} {y : Node V (n+1)}
    (h : Hop D o ⟨n,x⟩ ⟨n+1,y⟩) : x ∈ prev y := by
  cases h with
  | up _ _ hp => exact hp

theorem Hop.exterior (hl : Local D) (ha : Hop D o (origin o) p) (h : Hop D o p q)
    (ne : o ≠ label q) (out : ¬Edge D o (label q)) :
    ∃ y : Node V 2, q = ⟨2,y⟩ := by
  obtain ⟨x,rfl⟩ := ha.at_one
  cases h with
  | up => exact ⟨_,rfl⟩
  | @down _ z _ hz _ _ =>
    rw [Live] at hz
    change z = (show Node V 0 from o) at hz
    subst z
    exact (ne rfl).elim
  | @across _ _ z hx hz he =>
    obtain ⟨r,hr,_,hf⟩ := peerExists he
    have hu := (hl.coherent o 0 hx hr).1
    rw [Live] at hu
    change r = (show Node V 0 from o) at hu
    subst r
    exact (out (front (edge_symm hf))).elim

theorem Cover.second (G : Cover D o g) (hl : Local D) (oa : Edge D o a)
    (ab : Edge D a b) (ne : o ≠ b) (out : ¬Edge D o b) :
    ∃ x : Node V 1, ∃ y : Node V 2,
      val x = a ∧ val y = b ∧ x ∈ prev y ∧ g b = ⟨2,y⟩ ∧ y ∈ Live D o 2 := by
  have ha := G.hop oa
  rw [G.root] at ha
  have hb := G.hop ab
  have h1 := G.mark _ ab.used
  have h2 := G.mark _ ab.flip.used
  obtain ⟨x,hx⟩ := ha.at_one
  obtain ⟨y,hy⟩ := Hop.exterior hl ha hb (by rw [h2]; exact ne) (by rw [h2]; exact out)
  rw [hx,hy] at hb
  rw [hx] at h1
  rw [hy] at h2
  exact ⟨x,y,h1,h2,hb.predecessor,hy,hb.alive⟩

theorem square (hl : Local D) (hs : Shellable D)
    (ab : Edge D a b) (bc : Edge D b c) (cd : Edge D c d) (da : Edge D d a)
    (ac : a ≠ c) (bd : b ≠ d) : Edge D a c ∨ Edge D b d := by
  by_cases hn : Edge D a c
  · exact .inl hn
  obtain ⟨g,G⟩ := section_at hl hs ab.used
  obtain ⟨x,y,hx,_,hxy,hy,hw⟩ := G.second hl ab bc ac hn
  obtain ⟨z,u,hz,_,hzu,hu,_⟩ := G.second hl da.flip cd.flip ac hn
  have eq : y = u := by simpa using hy.symm.trans hu
  subst u
  have ne : x ≠ z := by intro e; exact bd (hx.symm.trans ((congrArg val e).trans hz))
  have hh := ((hl.coherent _ _).near hw hxy hzu ne).1.edge
  rw [hx,hz] at hh
  exact .inr hh

theorem root_edge (hl : Local D) {x : Node V 1} (h : x ∈ Live D o 1) :
    Edge D o (val x) := by
  rw [Live] at h
  obtain ⟨p,hp,w,hw,rfl⟩ := h
  rw [Live] at hp
  change p = (show Node V 0 from o) at hp
  subst p
  exact hw.1

theorem pentagon (hl : Local D) (hs : Shellable D)
    (ab : Edge D a b) (bc : Edge D b c) (cd : Edge D c d) (de : Edge D d e)
    (ea : Edge D e a) (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e)
    (da : d ≠ a) (eb : e ≠ b) :
    Edge D a c ∨ Edge D b d ∨ Edge D c e ∨ Edge D d a ∨ Edge D e b := by
  by_contra! h
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  obtain ⟨g,G⟩ := section_at hl hs ab.used
  obtain ⟨x,y,hx,hy,hxy,gy,wy⟩ := G.second hl ab bc ac h1
  obtain ⟨t,z,ht,hz,htz,gz,wz⟩ := G.second hl ea.flip de.flip da.symm (fun h => h4 h.flip)
  have he := G.hop cd
  rw [gy,gz] at he
  obtain ⟨r,hry,hrz,hr⟩ := he.shared
  rw [hy,hz] at hr
  have hr0 := (hl.coherent a 1 wy hry).1
  have ar := root_edge hl hr0
  have br : x ≠ r := by
    rintro rfl
    rw [hx] at hr
    exact h2 (front (edge_symm hr))
  have er : t ≠ r := by
    rintro rfl
    rw [ht] at hr
    exact h3 (front hr).flip
  have rb := ((hl.coherent a 1).near wy hxy hry br).2
  have re := ((hl.coherent a 1).near wz htz hrz er).2
  rw [hy,hx] at rb
  rw [hz,ht] at re
  have hba : face D (val r) a b := flag hl hs ar.flip ab (front (turn rb)).flip
  have hea : face D (val r) e a := flag hl hs (front (turn re)).flip ea ar.flip
  rcases (hl _).pentagon hba (turn (turn rb) |> edge_symm) hr (turn (turn re)) hea
      ac bd ce da eb with H|H|H|H|H
  · exact h1 (front (turn H))
  · exact h2 (front (turn H))
  · exact h3 (front (turn H))
  · exact h4 (front (turn H))
  exact h5 (front (turn H))

end CFMP7.Flow.Wave
