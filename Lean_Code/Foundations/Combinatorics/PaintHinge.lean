import Lean_Code.Foundations.Combinatorics.PaintFan

/-! The final hinge gluing requires both entrance triangles to match.
The prescribed degree is read on a single old block. Periodicity of its
original flag orbit forces the remaining match, with no free gluing. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Flags Finset Winding.Relative
open scoped Classical
variable {T V : Type} {D E : Ball.Complex V} {t : Tet V} {Q : Pairing T}
  {a b x y : V} {k : ℕ}

namespace AxisPath

theorem inner_after (s : AxisPath D a b x y k)
    (fresh : ∀ w ∈ D.blocks, ¬ contains w x y)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,x,y}) :
    Ball.inner E a b := by
  have ht : t ∈ E.blocks := by rw [hb]; simp
  have sub : D.blocks ⊆ E.blocks := by rw [hb]; exact subset_insert _ _
  have hab : contains t a b := by unfold contains; rw [hr]; simp
  have hx : x ∈ Set.range t := by rw [hr]; simp
  have hy : y ∈ Set.range t := by rw [hr]; simp
  have ne : t ∉ D.blocks := fun h => fresh _ h ⟨hx,hy⟩
  refine ⟨s.c.axis,⟨t,ht,hab⟩,?_⟩
  rintro ⟨v,⟨_,av,bv,_⟩,w,⟨hw,hc,hm⟩,uniq⟩
  have skip (u) (hu : outer D a b u) (ht' : u ∈ Set.range t) : u ≠ v := by
    intro e
    subst v
    obtain ⟨r,h,hh,hu'⟩ := hu.1.2.2.2
    have eq := (uniq r ⟨sub h,hh,hu'⟩).trans (uniq t ⟨ht,hab,ht'⟩).symm
    exact ne (eq ▸ h)
  have xv := skip x s.left hx
  have yv := skip y s.right hy
  have hn : v ∉ Set.range t := by
    rw [hr]
    simp [av.symm,bv.symm,xv.symm,yv.symm]
  rw [hb,mem_insert] at hw
  obtain ⟨i,hi⟩ := s.allSeg _ (hw.resolve_left (by rintro rfl; exact hn hm)) hc
  rw [hi,s.c.mem_seg] at hm
  obtain ⟨j,hj⟩ : ∃ j, s.c.path j = v := by
    rcases hm with he|he|he|he
    · exact (av he.symm).elim
    · exact (bv he.symm).elim
    · exact ⟨_,he.symm⟩
    exact ⟨_,he.symm⟩
  have first : j ≠ 0 := by
    intro he
    exact xv (s.c.left_end.symm.trans (he ▸ hj))
  have last : j ≠ Fin.last (k+1) := by
    intro he
    exact yv (s.c.right_end.symm.trans (he ▸ hj))
  have only (l : Fin (k+1)) (h : j = l.castSucc ∨ j = l.succ) : l = i := by
    have hv : v ∈ Set.range (s.sel l) := by rw [← hj,s.rng,s.c.mem_path]; exact h
    have eq := uniq _ ⟨sub (s.mem l),(s.member l).1,hv⟩
    exact s.c.seg_inj (by rw [← s.rng,eq,hi])
  simp only [Ne,Fin.ext_iff,Fin.val_zero,Fin.val_last] at first last
  have l := only ⟨j.val,by omega⟩ (.inl rfl)
  have r := only ⟨j.val-1,by omega⟩ (.inr (by apply Fin.ext; change j.val = j.val-1+1; omega))
  have he : j.val = j.val-1 := congrArg Fin.val (l.trans r.symm)
  omega

theorem match_last (s : AxisPath D a b x y k) (p : Paint Q D)
    {C : Dye T V} (hr : Set.range t = {a,b,x,y}) (hc : Set.InjOn C.num (Set.range t))
    (right : Dye.Seam Q (p.dye (s.sel (Fin.last k))) C a b y)
    (close : ∀ f, Flags.edge Q f = s.axis p → Links.walk Flags.B (Flags.G Q) f (k+2) = f) :
    Dye.Seam Q (p.dye (s.sel 0)) C a b x := by
  rw [hr] at hc
  have ha := hc.ne (by simp) (by simp) s.left.1.2.1
  have hb := hc.ne (by simp) (by simp) s.left.1.2.2.1
  have hy := hc.ne (by simp) (by simp) s.apart.symm
  have e0 : s.c.path ((0 : Fin (k+1)).castSucc) = x := s.c.left_end
  have ek : s.c.path (Fin.last k).succ = y := s.c.right_end
  obtain ⟨h1,h2,h3⟩ := s.apart_num p (Fin.last k)
  rw [ek] at h1 h2 h3
  obtain ⟨f,he,h|h⟩ := s.ordered p
  · have hlast : Dye.Entry C (Links.walk Flags.B (Flags.G Q) f (k+1)) a b y :=
      Dye.Entry.step (h (Fin.last k)) right h1 h2 h3
    have hfirst : Dye.Entry (p.dye (s.sel 0)) f a b x := by
      have hh := h 0
      unfold Aligned at hh
      rw [e0] at hh
      exact hh
    have ff := close f he
    rw [← ff] at hfirst
    exact (hlast.close hfirst ha hb hy).symm
  · have hlast : Dye.Entry C (Links.walk Flags.B (Flags.G Q) f (k+1)) b a y :=
      Dye.Entry.step (h (Fin.last k)) right.swap h2 h1 h3
    have hfirst : Dye.Entry (p.dye (s.sel 0)) f b a x := by
      have hh := h 0
      unfold Aligned at hh
      rw [e0] at hh
      exact hh
    have ff := close f he
    rw [← ff] at hfirst
    exact (hlast.close hfirst hb ha hy).symm.swap

end AxisPath

theorem Paint.hinge (p : Paint Q D) (s : AxisPath D a b x y k)
    (fresh : ∀ w ∈ D.blocks, ¬ contains w x y)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,x,y})
    (close : ∀ f, Flags.edge Q f = s.axis p → Links.walk Flags.B (Flags.G Q) f (k+2) = f) :
    ∃ q : Paint Q E, p.same q := by
  have hr' : Set.range t = {a,b,y,x} := by rw [hr]; ext; simp; tauto
  obtain ⟨C,h,inj⟩ := (p.dye _).transfer (p.inj _ (s.mem (Fin.last k)))
    s.last_triple s.right.1 hr' s.left.1.2.1 s.left.1.2.2.1 s.apart.symm Q
  have step := Step.hinge s.left s.right fresh hb hr (s.inner_after fresh hb hr)
  have hl := s.match_last p hr inj h close
  obtain ⟨q,hq,_⟩ := p.extend step C inj ⟨_,s.mem _,s.start,hl⟩
    (fun _ => ⟨s.right,_,s.mem _,s.last_triple,h⟩)
  exact ⟨q,hq⟩

end CFMP7.Combinatorics

