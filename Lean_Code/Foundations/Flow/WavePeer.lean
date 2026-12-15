import Lean_Code.Foundations.Flow.WaveNode

namespace CFMP7.Flow.Wave
open Ball Curvature
variable {V : Type} {D : Ball.Complex V} {n : ℕ} {a b c d o : V}
  {x y z : Node V (n+1)} {p q : Node V n}

def Local (D : Ball.Complex V) := ∀ i, Good D i

theorem peerExists (h : Peer D x y) :
    ∃ p ∈ prev x, p ∈ prev y ∧ face D (val p) (val x) (val y) := by
  rwa [Peer] at h

theorem Coherent.nonparent (h : Coherent D o n) (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1))
    (xy : Peer D x y) (hp : p ∈ prev x) : val p ≠ val y := by
  obtain ⟨q,hq,hqy,hf⟩ := peerExists xy
  by_cases hn : p = q
  · subst q; exact hf.2.1
  have hh := (h.near hx hq hp (Ne.symm hn)).1
  intro he
  exact hh.block (by rw [he]; exact (h hy hqy).2.1.2)

theorem Coherent.transfer (h : Coherent D o n) (hl : Local D)
    (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1))
    (xy : Peer D x y) (hp : p ∈ prev x)
    (hf : face D (val x) (val p) (val y)) : p ∈ prev y := by
  obtain ⟨q,hq,hyq,hxy⟩ := peerExists xy
  by_cases hn : p = q
  · subst q; exact hyq
  obtain ⟨hn',hz⟩ := h.near hx hq hp (Ne.symm hn)
  have hh := apex (hl _) hz hf (swap hxy)
  rw [(h hy hyq).2.2]
  exact child_prev.mpr (.inr ⟨(h hx hp).1,hn',hh⟩)

theorem Coherent.peer_same (h : Coherent D o n) (hl : Local D)
    (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1)) (hz : z ∈ Live D o (n+1))
    (xy : Peer D x y) (xz : Peer D x z) (eq : val y = val z) : y = z := by
  obtain ⟨p,hp,hpy,hf⟩ := peerExists xy
  have hpz := h.transfer hl hx hz xz hp (by rw [← eq]; exact swap hf)
  exact (h hy hpy).2.2.trans ((congrArg (child D o p) eq).trans (h hz hpz).2.2.symm)

theorem Coherent.peer_corner (h : Coherent D o n) (hl : Local D)
    (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1)) (hz : z ∈ Live D o (n+1))
    (xy : Peer D x y) (xz : Peer D x z)
    (hf : face D (val x) (val y) (val z)) : Peer D y z := by
  obtain ⟨p,hpx,hpy,hp⟩ := peerExists xy
  obtain ⟨q,hqx,hqz,hq⟩ := peerExists xz
  have via (r) (hr : r ∈ prev y) (hs : r ∈ prev z)
      (fy : face D (val x) (val r) (val y)) (fz : face D (val x) (val r) (val z)) :
      Peer D y z := by
    rw [Peer]
    exact ⟨r,hr,hs,apex (hl _) fy hf fz⟩
  by_cases hn : p = q
  · subst q; exact via _ hpy hqz (swap hp) (swap hq)
  have he := (h.near hx hpx hqx hn).2
  rcases (hl _).square (swap hp) hf (edge_symm (swap hq)) (edge_symm he)
      (h.nonparent hx hz xz hpx) (h.nonparent hx hy xy hqx).symm with h1|h2
  · exact via _ hpy (h.transfer hl hx hz xz hpx h1) (swap hp) h1
  exact via _ (h.transfer hl hx hy xy hqx (edge_symm h2)) hqz (edge_symm h2) (swap hq)

theorem Coherent.peer_clear (h : Coherent D o n) (hl : Local D)
    (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1))
    (xy : Peer D x y) (ha : Next D x a)
    (hf : face D (val x) (val y) a) : Next D y a := by
  obtain ⟨p,hpx,hpy,hp⟩ := peerExists xy
  have clear := ha.2
  rw [Clear] at clear
  have fp : ¬face D (val y) (val p) a := by
    intro ht
    exact (clear p hpx).2 (apex (hl _) (edge_symm (turn (turn hp))) ht (swap hf))
  refine ⟨front (turn hf),?_⟩
  rw [Clear]
  intro q hqy
  by_cases hn : p = q
  · subst q; exact ⟨(clear p hpx).1,fp⟩
  have hh := (h.near hy hpy hqy hn).2
  have hqa : val q ≠ a := by intro he; rw [he] at hh; exact fp hh
  refine ⟨hqa,?_⟩
  intro ht
  rcases (hl _).square (edge_symm (turn (turn hp))) hh ht (edge_symm (swap hf))
      (h.nonparent hy hx xy.flip hqy).symm (clear p hpx).1 with h1|h2
  · have hq := h.transfer hl hy hx xy.flip hqy (edge_symm h1)
    exact (clear q hq).2 (apex (hl _) h1 ht (swap hf))
  exact fp h2

end CFMP7.Flow.Wave
