import Lean_Code.Foundations.Flow.WaveHop

namespace CFMP7.Flow.Wave
open Ball Curvature
variable {V : Type} {D : Ball.Complex V} {n : ℕ} {a o : V}
  {u v w : Point V}

theorem Hop.unique (h : Hop D o u v) (hl : Local D) (h' : Hop D o u w)
    (he : label v = label w) : v = w := by
  have hc := hl.coherent o
  cases h with
  | @up n x y hx hy hp =>
    cases h' with
    | @up _ _ z _ hz hp' =>
      have hh := (hc n hy hp).2.2
      have hh' := (hc n hz hp').2.2
      exact congrArg (Sigma.mk (β:=Node V) (n+1))
        (hh.trans ((congrArg (child D o x) he).trans hh'.symm))
    | @down m z _ hz _ hp' =>
      have hh := (hc _ hy hp).2.1.2
      rw [Clear] at hh
      exact ((hh z hp').1 he.symm).elim
    | @across _ _ z _ hz xp =>
      change val y = val z at he
      exact (xp.block (he ▸ (hc _ hy hp).2.1.2)).elim
  | @down n x y hx hy hp =>
    cases h' with
    | @up _ _ z _ hz hp' =>
      have hh := (hc _ hz hp').2.1.2
      rw [Clear] at hh
      exact ((hh x hp).1 he).elim
    | @down _ z _ hz _ hp' =>
      by_cases hn : x = z
      · subst z; rfl
      exact ((hc _).near hy hp hp' hn).1.edge.1 he |>.elim
    | @across _ _ z _ hz xp =>
      exact ((hc _).nonparent hy hz xp hp he).elim
  | @across n x y hx hy xp =>
    cases h' with
    | @up _ _ z _ hz hp' =>
      change val y = val z at he
      exact (xp.block (he.symm ▸ (hc _ hz hp').2.1.2)).elim
    | @down _ z _ hz _ hp' =>
      exact ((hc _).nonparent hx hy xp hp' he.symm).elim
    | @across _ _ z _ hz xp' =>
      cases n with
      | zero => simp [Peer] at xp
      | succ m =>
        exact congrArg (Sigma.mk (β:=Node V) (m+1))
          ((hc _).peer_same hl hx hy hz xp xp' he)

theorem Hop.corner (h : Hop D o u v) (hl : Local D) (h' : Hop D o u w)
    (hf : face D (label u) (label v) (label w)) : Hop D o v w := by
  have hc := hl.coherent o
  cases h with
  | @up n x y hx hy hp =>
    cases h' with
    | @up _ _ z _ hz hp' =>
      refine .across hy hz ?_
      rw [Peer]
      exact ⟨x,hp,hp',hf⟩
    | @down m z _ hz _ hp' =>
      have hh := (hc _ hy hp).2.1.2
      rw [Clear] at hh
      exact ((hh z hp').2 (edge_symm hf)).elim
    | @across _ _ z _ hz xp =>
      refine .down hz hy ?_
      rw [(hc _ hy hp).2.2]
      exact child_prev.mpr (.inr ⟨hz,xp,edge_symm hf⟩)
  | @down n x y hx hy hp =>
    cases h' with
    | @up _ _ z _ hz hp' =>
      have hh := (hc _ hz hp').2.1.2
      rw [Clear] at hh
      exact ((hh x hp).2 hf).elim
    | @down _ z _ hz _ hp' =>
      have hn : x ≠ z := fun e => hf.2.2.1 (congrArg val e)
      exact .across hx hz ((hc _).near hy hp hp' hn).1
    | @across _ _ z _ hz xp =>
      exact .up hx hz ((hc _).transfer hl hy hz xp hp hf)
  | @across n x y hx hy xp =>
    cases h' with
    | @up _ _ z _ hz hp' =>
      refine .up hy hz ?_
      rw [(hc _ hz hp').2.2]
      exact child_prev.mpr (.inr ⟨hy,xp,hf⟩)
    | @down _ z _ hz _ hp' =>
      exact .down hz hy ((hc _).transfer hl hx hy xp hp' (edge_symm hf))
    | @across _ _ z _ hz xp' =>
      cases n with
      | zero => simp [Peer] at xp
      | succ m =>
        exact .across hy hz ((hc _).peer_corner hl hx hy hz xp xp' hf)

end CFMP7.Flow.Wave
