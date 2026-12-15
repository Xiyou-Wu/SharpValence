import Lean_Code.Foundations.Flow.WavePeer

/-! Child construction does not depend on which predecessor was used.
    The missing chord in the four- and five-cycles at the old node
    would contradict the previously established link inequality. -/
namespace CFMP7.Flow.Wave
open Ball Curvature
variable {V : Type} {D : Ball.Complex V} {n : ℕ} {a o : V}
  {x y z : Node V (n+1)}

theorem Coherent.fan (h : Coherent D o n) (hl : Local D)
    (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1)) (hz : z ∈ Live D o (n+1))
    (xy : Peer D x y) (xz : Peer D x z) (ne : y ≠ z) (ha : Next D x a)
    (fy : face D (val x) (val y) a) (fz : face D (val x) (val z) a) :
    face D (val x) (val y) (val z) := by
  obtain ⟨p,hpx,_,hp⟩ := peerExists xy
  obtain ⟨q,hqx,_,hq⟩ := peerExists xz
  have clear := ha.2
  rw [Clear] at clear
  have yz : val y ≠ val z := fun e => ne (h.peer_same hl hx hy hz xy xz e)
  have both (r) (hr : r ∈ prev x) (fy' : face D (val x) (val r) (val y))
      (fz' : face D (val x) (val r) (val z)) : face D (val x) (val y) (val z) :=
    ((hl _).square fy (edge_symm fz) (edge_symm fz') fy' yz (clear r hr).1.symm).resolve_right
      (fun he => (clear r hr).2 (edge_symm he))
  by_cases hn : p = q
  · subst q; exact both _ hpx (swap hp) (swap hq)
  have he := (h.near hx hpx hqx hn).2
  rcases (hl _).pentagon (edge_symm fy) (edge_symm (swap hp)) he (swap hq) fz
      (clear p hpx).1.symm (h.nonparent hx hy xy hqx).symm
      (h.nonparent hx hz xz hpx) (clear q hqx).1 yz.symm with h1|h2|h3|h4|h5
  · exact ((clear p hpx).2 (edge_symm h1)).elim
  · exact both _ hqx (edge_symm h2) (swap hq)
  · exact both _ hpx (swap hp) h3
  · exact ((clear q hqx).2 h4).elim
  exact edge_symm h5

theorem Coherent.child_subset (h : Coherent D o n) (hl : Local D)
    (hx : x ∈ Live D o (n+1)) (hy : y ∈ Live D o (n+1))
    (xy : Peer D x y) (ha : Next D x a) (fy : face D (val x) (val y) a) :
    prev (child D o x a) ⊆ prev (child D o y a) := by
  intro z hz
  rw [child_prev] at hz ⊢
  rcases hz with rfl|⟨hz,xz,fz⟩
  · exact .inr ⟨hx,xy.flip,swap fy⟩
  by_cases ne : y = z
  · exact .inl ne.symm
  have h1 := h.fan hl hx hy hz xy xz ne ha fy fz
  exact .inr ⟨hz,h.peer_corner hl hx hy hz xy xz h1,apex (hl _) h1 fz fy⟩

def Stable (D : Ball.Complex V) (o : V) (n : ℕ) :=
  ∀ ⦃x y : Node V n⦄, x ∈ Live D o n → y ∈ Live D o n → Peer D x y →
    ∀ ⦃a⦄, Next D x a → face D (val x) (val y) a →
      Next D y a ∧ child D o x a = child D o y a

theorem Coherent.stable (h : Coherent D o n) (hl : Local D) : Stable D o (n+1) := by
  intro x y hx hy xy a ha fy
  have hg := h.peer_clear hl hx hy xy ha fy
  have he := Set.Subset.antisymm (h.child_subset hl hx hy xy ha fy)
    (h.child_subset hl hy hx xy.flip hg (swap fy))
  exact ⟨hg,congrArg (fun S : Set (Node V (n+1)) => (a,S)) he⟩

theorem Stable.coherent (h : Stable D o n) : Coherent D o n := by
  intro x hx p hp
  rw [Live] at hx
  obtain ⟨y,hy,a,ha,rfl⟩ := hx
  change p ∈ prev (child D o y a) at hp
  rcases child_prev.mp hp with he|⟨hp,hy',hf⟩
  · subst p
    exact ⟨hy,ha,rfl⟩
  exact ⟨hp,h hy hp hy' ha hf⟩

theorem Local.coherent (h : Local D) (o : V) (n : ℕ) : Coherent D o n := by
  induction n with
  | zero =>
    apply Stable.coherent
    intro x y _ _ xy
    simp [Peer] at xy
  | succ n ih => exact (ih.stable h).coherent

end CFMP7.Flow.Wave
