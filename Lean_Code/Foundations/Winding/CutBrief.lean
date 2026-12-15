import Lean_Code.Foundations.Winding.ShellEuler
import Lean_Code.Foundations.Winding.ShellPaths
import Lean_Code.Foundations.Winding.CutFan
import Lean_Code.Foundations.Flow.ThreeControl

/-! No homotopy movie is needed. A single shortcut may be used for
the ordered pair in any block, even when the remaining blocks use
different frame choices and different flow histories. -/
namespace CFMP7.Winding.Cut
open Ball Spec Real Flow Assembly Annulus Combinatorics
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : Ball.Complex V} {v t : Tet V}
    {p : V → V3} {h : V → ℝ} {x y : V} {f : V → V → ℝ}

omit [Fintype V] [DecidableEq V] in
private theorem two_step {n : V → V4} {z : ℂ} {w : V}
    (hi : Function.Injective v) (hp : HalfPlanes D v n)
    (hz : ∀ a, away v a → side z (n a) ≠ 0)
    (he : ∀ a b, away v a → away v b → rim D a b → f a b = count z (n a) (n b))
    (hf : ∀ a b c, away v a → away v b → away v c → face D a b c → f a b = f a c + f c b)
    (hw : away v w) (hc : face D (v 2) (v 3) w) (hx : rim D (v 2) w) (hy : rim D w (v 3))
    (hs : |traceAngle n (Flow.arc v w)| < π-1/200) :
    f (v 2) (v 3) = count z (n (v 2)) (n (v 3)) := by
  have ha : away v (v 2) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hb : away v (v 3) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hh := walk_short hp (v 2) (v 3) [w] (by simp [hx,hy]) (by simp [ha,hb,hw]) hz hs
  rw [hf _ _ _ ha hb hw hc,he _ _ ha hw hx,he _ _ hw hb hy]
  simpa [walk] using hh

set_option maxHeartbeats 600000 in
omit [Fintype V] in
theorem Extension.direct_agree {R : Frames} (ext : Extension D x y (cut p h x y) f)
    (hh : Flag p x h) (hne : x ≠ y) (hp : Representative D p) (hr : Concentric D t p R)
    (ht : t ∈ D.blocks) (a : Pair) (hi : Inside D t a.1)
    (ho : (axes t a 0 = x ∧ axes t a 1 = y) ∨ (axes t a 0 = y ∧ axes t a 1 = x))
    (C : Chart D (axes t a) (transformed p R a))
    (hx : cosh C.H = X p (axes t a 0) (axes t a 1)) (hd : Direct D (axes t a)) :
    f (axes t a 2) (axes t a 3) = cut p h x y (axes t a 2) (axes t a 3) := by
  let v := axes t a
  let n := transformed p R a
  have hm := axial_concentric hp hr a hi
  have hc := halfPlanes_of_concentric hp hr a hi
  have inj := Winding.axes_inj (D.simple _ ht) a
  have h2 : away v (v 2) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
  have h3 : away v (v 3) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
  obtain ⟨w,hw,hf,hl,hr',hs⟩ :=
    hd.2.five_short inj C (hx.trans_lt (hd.1.bound (axes_lower a hi) hp))
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨z,hz,hg⟩ := hh.cut_eq hne.symm hm
    rw [hg _ _ h2.1 h2.2 h3.1 h3.2]
    refine two_step (n:=n) (v:=v) (z:=z) (f:=f) (w:=w) inj hc (fun i w => hz _ w.1 w.2) ?_ ?_ hw hf hl hr' hs
    · intro i j w u r
      exact (ext.fixed _ _ w.1 w.2 u.1 u.2 r).trans (hg _ _ w.1 w.2 u.1 u.2)
    · exact fun i j k w u l => ext.closed _ _ _ w.1 w.2 u.1 u.2 l.1 l.2
  · obtain ⟨z,hz,hg⟩ := hh.rev_cut_eq hne.symm hm
    rw [hg _ _ h2.2 h2.1 h3.2 h3.1,← neg_eq_iff_eq_neg]
    refine two_step (n:=n) (v:=v) (z:=z) (f:=fun i j => -f i j) (w:=w) inj hc (fun i w => hz _ w.2 w.1)
      ?_ ?_ hw hf hl hr' hs
    · intro i j w u r
      dsimp only
      rw [ext.fixed _ _ w.2 w.1 u.2 u.1 r,hg _ _ w.2 w.1 u.2 u.1,neg_neg]
      rfl
    · intro i j k w u l e
      dsimp only
      rw [ext.closed _ _ _ w.2 w.1 u.2 u.1 l.2 l.1 e,neg_add]

theorem Extension.exception_slot (ext : Extension D x y (cut p h x y) f)
    (hh : Flag p x h) (hp : Representative D p) (hxy : inner D x y) (hq : Qualified D) (hs : DoubleExceptions D)
    (ht : t ∈ D.blocks) (a : Pair)
    (ho : (axes t a 0 = x ∧ axes t a 1 = y) ∨ (axes t a 0 = y ∧ axes t a 1 = x)) :
    f (axes t a 2) (axes t a 3) = cut p h x y (axes t a 2) (axes t a 3) := by
  let v := axes t a
  have inj := Winding.axes_inj (D.simple _ ht) a
  by_cases hr : rim D (v 2) (v 3)
  · apply ext.fixed _ _ _ _ _ _ hr
    all_goals rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact inj.ne (by decide)
  have he : inner D (v 2) (v 3) :=
    ⟨inj.ne (by decide),⟨t,ht,axes_mem t a 2,axes_mem t a 3⟩,hr⟩
  have ht' : inner D (v 0) (v 1) := by
    rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hxy
    · exact rev_inner hxy
  have hi : Inside D t a.1 := by
    rcases a with ⟨i,b⟩
    cases b
    · exact ⟨ht',he⟩
    · exact ⟨he,ht'⟩
  obtain ⟨R,hR⟩ := frames_exist V D hq p hp t ht
  obtain ⟨C,hx⟩ := diskCharts V D hq p hp t ht R hR a hi
  by_cases hd : Direct D (axes t a)
  · exact ext.direct_agree hh hxy.1 hp hR ht a hi ho C hx hd
  obtain ⟨_,_,hseed,hprocess,hz,_,_,_,hn,he',htrace⟩ := hs t ht a hi hd
  obtain ⟨g,hg,_,hb⟩ := routed_of_process hseed hprocess hz hn he' htrace
  have hm : Measured D t p R a g := by
    obtain ⟨H,gap,m,hH,hx,hc',hg',hz,hpk⟩ := C.contactData ht hx
    exact ⟨H,gap,hH,hx,hg',hz,hpk g hg,fun k _ => per_branch hg inj hc' k⟩
  obtain ⟨k,hf,hl⟩ := short_of_measured hg hb hm
  exact ext.agree hh hxy.1 hp hR ht a hi ho ⟨g,k⟩ hf hl



theorem Extension.exception_opposite (ext : Extension D x y (cut p h x y) f)
    (hh : Flag p x h) (hp : Representative D p) (hxy : inner D x y) (hq : Qualified D) (hs : DoubleExceptions D)
    (t : StarBlock D x y) :
    f (StarBlock.plus hxy.1 t).val (StarBlock.minus hxy.1 t).val =
      cut p h x y (StarBlock.plus hxy.1 t).val (StarBlock.minus hxy.1 t).val := by
  obtain ⟨a,ho,hr⟩ := order_slot t.val (StarBlock.perm hxy.1 t)
  rw [(t.ends hxy.1).2.1,(t.ends hxy.1).2.2] at ho
  have he := ext.exception_slot hh hp hxy hq hs t.mem a ho
  rcases hr with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rw [h0,h1] at he
  · exact he
  · rw [ext.skew,cut_skew,neg_inj] at he; exact he

theorem Flag.exception_row (hh : Flag p x h) (hq : Qualified D)
    (hs : Relative.StarPaths D) (he : Relative.Exact D)
    (hp : Representative D p) (hshort : DoubleExceptions D)
    (e : ↥(neighbors D x)) (hxy : inner D x e.val) :
    row p h e =
      ∑ a, ∑ b, if outer D e.val b a ∧ ∃ t ∈ D.blocks, oriented t e.val b a then
        cut p h x e.val a b else 0 := by
  obtain ⟨f,ext⟩ := extend_cut hq hs he hp hxy hh
  have H := star_sum hq hxy f ext.skew ext.closed
  refine Eq.trans ?_ (H.trans ?_)
  · exact Finset.sum_congr rfl (fun t _ => (ext.exception_opposite hh hp hxy hq hshort t).symm)
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split
  next h =>
    obtain ⟨ho,_⟩ := h
    have hr : rim D a b := by
      refine ⟨e.val,?_⟩
      unfold outer face contains at ho ⊢
      simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
      exact ho
    have hne : ¬(a = x ∨ b = x) := by
      rintro (rfl|rfl)
      · apply hxy.2.2
        refine ⟨b,?_⟩
        unfold outer face contains at ho ⊢
        simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
        exact ho
      · apply hxy.2.2
        refine ⟨a,?_⟩
        unfold outer face contains at ho ⊢
        simp only [and_assoc,and_left_comm,and_comm,ne_comm] at ho ⊢
        exact ho
    exact ext.fixed _ _ (not_or.mp hne).1 ho.1.2.1.symm (not_or.mp hne).2 ho.1.1.symm hr
  · rfl

theorem positive_shell (hq : Qualified D) (hs : Shellable D) (hp : Representative D p)
    (hd : DoubleExceptions D) : ∀ t ∈ D.blocks, 0 < A p t := by
  intro t ht
  obtain ⟨h,⟨f⟩⟩ := flag_exists hp (t 0)
  exact f.positive_of_transport hq hp (disk_of_shell hs hq _) (fun e hi =>
    f.exception_row hq (Relative.star_paths hs hq.2.2.1) (Relative.exact_shellable hq hs)
      hp hd e hi) ht ⟨0,rfl⟩

end
end CFMP7.Winding.Cut

