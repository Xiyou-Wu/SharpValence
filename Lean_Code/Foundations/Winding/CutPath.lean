import Lean_Code.Foundations.Winding.CutExtension
import Lean_Code.Foundations.Winding.Handoff

namespace CFMP7.Winding.Cut
open Ball Spec Real
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {v t : Tet V} {p : V → V3} {h : V → ℝ}
  {x y : V} {g f : V → V → ℝ} {M : Mat4}

private theorem freeze {l : List V} (hr : l.IsChain (rim D))
    (ha : ∀ a ∈ l, away v a)
    (he : ∀ a b, away v a → away v b → rim D a b → f a b = g a b) :
    walk f l = walk g l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b bs =>
      rw [List.isChain_cons_cons] at hr
      rw [walk_cons,walk_cons,he a b (ha a (by simp)) (ha b (by simp)) hr.1,
        ih hr.2 (fun z hz => ha z (List.mem_cons_of_mem _ hz))]

variable [DecidableEq V]

private theorem refined {l r : List V} {s : Split V} (hr : Refines D v s l r)
    (hf : ∀ a b c, away v a → away v b → away v c → face D a b c → f a b = f a c + f c b)
    (ha : ∀ a ∈ l, away v a) :
    (∀ a ∈ r, away v a) ∧ walk f r = walk f l := by
  induction hr with
  | refl => exact ⟨ha,rfl⟩
  | @step a b x y z _ _ tri fresh _ ih =>
    have hz : away v z :=
      ⟨fun h => fresh ⟨0,h.symm⟩, fun h => fresh ⟨1,h.symm⟩⟩
    have hc := hf x y z (ih.1 x (by simp)) (ih.1 y (by simp)) hz tri
    refine ⟨?_, (walk_insert hc a b).trans ih.2⟩
    intro w hw
    by_cases hwz : w = z
    · exact hwz.symm ▸ hz
    · exact ih.1 w (by simpa [hwz] using hw)

private theorem short_value {z : ℂ} {n : V → V4} {γ : Branch V}
    (hi : Function.Injective v) (hp : HalfPlanes D v n)
    (hz : ∀ a, away v a → side z (n a) ≠ 0)
    (he : ∀ a b, away v a → away v b → rim D a b → f a b = count z (n a) (n b))
    (hf : ∀ a b c, away v a → away v b → away v c → face D a b c → f a b = f a c + f c b)
    (hg : Valid D v γ.1) (hj : ∃ j, γ.1.tag γ.2 = .inr (.inl j))
    (hs : |traceAngle n (route v (γ.1.tag γ.2) (γ.1.mid γ.2))| < π-1/200) :
    f (v 2) (v 3) = count z (n (v 2)) (n (v 3)) := by
  obtain ⟨j,hj⟩ := hj
  have hx : away v (v 2) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hy : away v (v 3) := ⟨hi.ne (by decide),hi.ne (by decide)⟩
  have hk := hg.free (γ.1.y j) (by simp [old])
  have hw : away v (γ.1.y j) :=
    ⟨fun h => hk ⟨0,h.symm⟩,fun h => hk ⟨1,h.symm⟩⟩
  have h0 : ∀ a ∈ route v (γ.1.tag γ.2) (seed γ.1 (γ.1.tag γ.2)), away v a := by
    rw [hj]
    simp [route,seed,ends,hx,hy,hw]
  obtain ⟨ha,eq⟩ := refined (hg.built γ.2) hf h0
  have hr := hg.frozen γ.2
  rw [freeze hr ha he,hj] at eq
  rw [hj] at ha hr hs
  have hu := walk_short hp (v 2) (v 3) (γ.1.mid γ.2) hr ha hz hs
  rw [← hu]
  rw [hf _ _ _ hx hy hw (hg.sy j)]
  exact (by simpa [route,seed,ends,walk] using eq.symm)

omit [DecidableEq V] in
theorem axial_concentric {R : Frames} (hp : Representative D p) (hr : Concentric D t p R)
    (a : Pair) (hi : Inside D t a.1) : Axial p (axes t a 0) (axes t a 1) (R a) := by
  let M := R a
  let n (i : V) := M.mulVec (normal (p i))
  let x := axes t a 0
  let y := axes t a 1
  obtain ⟨hd,hf,hiso,hc,hp',hn,he⟩ := hr a hi
  have h (i : V) : lorentz (n i) (n i) = 1 :=
    (hiso _ _).trans (normal_unit (hp.1 _))
  have al : Aligned (n x) (n y) :=
    ⟨h _, h _, ⟨(hc 0).1,(hc 0).2,hc 1⟩, ⟨hp',hn⟩, he⟩
  refine ⟨hd,hiso,al,?_⟩
  obtain ⟨h0,h1,⟨a1,a2,b1,b2⟩,⟨h3,h4⟩,e⟩ := al
  simp [lorentz,a1,a2,b1,b2,← e] at h0 h1
  have eq : n x 3 = -n y 3 := by nlinarith only [h0,h1,h3,h4]
  have pos (i : V) : 0 < normal (p i) 0 :=
    div_pos zero_lt_one (sqrt_pos.mpr (sub_pos.mpr (hp.1 _)))
  have H := hiso (normal (p x)+normal (p y)) (Pi.single 0 1)
  rw [Matrix.mulVec_add,Matrix.mulVec_single_one] at H
  change lorentz (n x + n y) (M.col 0) = _ at H
  simp [lorentz,Matrix.col,a1,a2,b1,b2,eq,← e] at H
  change 0 < n x 0
  change 0 < M 0 0 at hf
  by_contra! hneg
  nlinarith only [H,pos x,pos y,mul_nonpos_of_nonpos_of_nonneg hneg hf.le]

set_option maxHeartbeats 600000 in
theorem Extension.agree {R : Frames} (ext : Extension D x y (cut p h x y) f)
    (hh : Flag p x h) (hne : x ≠ y) (hp : Representative D p) (hr : Concentric D t p R)
    (ht : t ∈ D.blocks) (a : Pair) (hi : Inside D t a.1)
    (ho : (axes t a 0 = x ∧ axes t a 1 = y) ∨ (axes t a 0 = y ∧ axes t a 1 = x))
    (γ : Branch V) (hf : Final D t a.1 a.2 γ) (hs : |L t p R a.1 a.2 γ| < π-1/200) :
    f (axes t a 2) (axes t a 3) = cut p h x y (axes t a 2) (axes t a 3) := by
  let v := axes t a
  let n := transformed p R a
  have hm := axial_concentric hp hr a hi
  have hc := halfPlanes_of_concentric hp hr a hi
  have inj := Winding.axes_inj (D.simple _ ht) a
  have h2 : away v (v 2) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
  have h3 : away v (v 3) := ⟨inj.ne (by decide),inj.ne (by decide)⟩
  rcases ho with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨z,hz,hg⟩ := hh.cut_eq hne.symm hm
    rw [hg _ _ h2.1 h2.2 h3.1 h3.2]
    refine short_value (n:=n) (v:=v) (z:=z) (f:=f) (γ:=γ) inj hc (fun i w => hz _ w.1 w.2) ?_ ?_ hf.1 hf.2.2 hs
    · intro i j w u r
      exact (ext.fixed _ _ w.1 w.2 u.1 u.2 r).trans (hg _ _ w.1 w.2 u.1 u.2)
    · exact fun i j k w u l => ext.closed _ _ _ w.1 w.2 u.1 u.2 l.1 l.2
  · obtain ⟨z,hz,hg⟩ := hh.rev_cut_eq hne.symm hm
    rw [hg _ _ h2.2 h2.1 h3.2 h3.1,← neg_eq_iff_eq_neg]
    refine short_value (n:=n) (v:=v) (z:=z) (f:=fun i j => -f i j) (γ:=γ) inj hc (fun i w => hz _ w.2 w.1)
      ?_ ?_ hf.1 hf.2.2 hs
    · intro i j w u r
      dsimp only
      rw [ext.fixed _ _ w.2 w.1 u.2 u.1 r,hg _ _ w.2 w.1 u.2 u.1,neg_neg]
      rfl
    · intro i j k w u l e
      dsimp only
      rw [ext.closed _ _ _ w.2 w.1 u.2 u.1 l.2 l.1 e,neg_add]

end
end CFMP7.Winding.Cut

