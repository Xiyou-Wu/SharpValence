import Lean_Code.Foundations.Combinatorics.ExpandCollar
import Lean_Code.Foundations.Shared.Glue

/-! Block labels are independent of the order used to orient the shell.
A number on a vertex is its index in the labelled tetrahedron. Across
a common triangle the numbers are identified by the given face map. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Flags Finset Winding.Relative
open scoped Classical
variable {T V : Type} {D E : Ball.Complex V} {t w : Tet V} {Q : Pairing T}
  {a b c d x y z : V}

structure Dye (T V : Type) where
  tag : T
  num : V → Fin 4

def Dye.Seam (Q : Pairing T) (A B : Dye T V) (x y z : V) :=
  ∃ i j, Q.mate (A.tag,i) = (B.tag,j) ∧
    ∀ v ∈ ({x,y,z} : Set V), A.num v ≠ i ∧ B.num v = Glue.transport Q (A.tag,i) (A.num v)

structure Paint (Q : Pairing T) (D : Ball.Complex V) where
  dye : Tet V → Dye T V
  inj : ∀ t ∈ D.blocks, Set.InjOn (dye t).num (Set.range t)
  across : ∀ t ∈ D.blocks, ∀ w ∈ D.blocks, t ≠ w →
    ∀ x y z, face D x y z → Triple t x y z → Triple w x y z → Dye.Seam Q (dye t) (dye w) x y z

namespace Dye
variable {A B : Dye T V}

theorem Seam.symm (h : Seam Q A B x y z) : Seam Q B A x y z := by
  obtain ⟨i,j,hm,h⟩ := h
  have inv : Glue.transport Q (B.tag,j) = (Glue.transport Q (A.tag,i)).symm := by
    rw [← hm,Glue.transport_inv]
  refine ⟨j,i,by rw [← hm,Q.twice],?_⟩
  intro v hv
  obtain ⟨hn,he⟩ := h v hv
  rw [inv,he,Equiv.symm_apply_apply]
  have hi : Glue.transport Q (A.tag,i) i = j :=
    (Glue.transport_missed Q (A.tag,i)).trans (congrArg Prod.snd hm)
  exact ⟨hi ▸ (Glue.transport Q (A.tag,i)).injective.ne hn,rfl⟩

theorem Seam.reorder (h : Seam Q A B a b c) (hx : x ∈ ({a,b,c} : Set V))
    (hy : y ∈ ({a,b,c} : Set V)) (hz : z ∈ ({a,b,c} : Set V)) : Seam Q A B x y z := by
  obtain ⟨i,j,hm,h⟩ := h
  refine ⟨_,_,hm,fun v hv => h v ?_⟩
  rcases hv with rfl|rfl|rfl <;> assumption

theorem transfer (A : Dye T V) (hi : Set.InjOn A.num (Set.range w))
    (hw : Triple w a b c) (hf : face D a b c)
    (ht : Set.range t = {a,b,c,d}) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d)
    (Q : Pairing T) : ∃ B, Seam Q A B a b c ∧ Set.InjOn B.num (Set.range t) := by
  obtain ⟨ab,ac,bc,_⟩ := hf
  obtain ⟨⟨ha,hb⟩,hc⟩ := hw
  have n₁ := hi.ne ha hb ab
  have n₂ := hi.ne ha hc ac
  have n₃ := hi.ne hb hc bc
  obtain ⟨i,ia,ib,ic⟩ := (by decide : ∀ l m n : Fin 4, ∃ i, l ≠ i ∧ m ≠ i ∧ n ≠ i)
    (A.num a) (A.num b) (A.num c)
  let f : Face T := (A.tag,i)
  let B : Dye T V := ⟨(Q.mate f).1,fun v =>
    Glue.transport Q f (if v = d then i else A.num v)⟩
  refine ⟨B,⟨i,(Q.mate f).2,rfl,?_⟩,?_⟩
  · intro v hv
    rcases hv with rfl|rfl|rfl <;> simp [B,f, *]
  · rw [ht]
    intro x hx y hy he
    have eq : (if x = d then i else A.num x) = (if y = d then i else A.num y) :=
      (Glue.transport Q f).injective he
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    grind

end Dye

namespace Paint

def same (p : Paint Q D) (q : Paint Q E) := ∀ w ∈ D.blocks, p.dye w = q.dye w

def Boundary (p : Paint Q D) (B : Dye T V) (a b c : V) :=
  ∃ w ∈ D.blocks, Triple w a b c ∧ Dye.Seam Q (p.dye w) B a b c

theorem shared {p : Paint Q D} {B : Dye T V} (ho : outer D a b c)
    (h : p.Boundary B a b c) (hw : w ∈ D.blocks) (hh : Triple w x y z)
    (hf : face D x y z) (hx : x ∈ ({a,b,c} : Set V))
    (hy : y ∈ ({a,b,c} : Set V)) (hz : z ∈ ({a,b,c} : Set V)) :
    Dye.Seam Q (p.dye w) B x y z := by
  obtain ⟨r,hr,hk,hs⟩ := h
  have hw' : Triple w a b c := by
    obtain ⟨xy,xz,yz,_⟩ := hf
    obtain ⟨⟨wx,wy⟩,wz⟩ := hh
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy hz
    unfold Triple contains
    grind
  rw [ho.2.unique ⟨hw,hw'⟩ ⟨hr,hk⟩]
  exact hs.reorder hx hy hz

theorem extend (p : Paint Q D) (s : Step D E t a b c d)
    (B : Dye T V) (hb : Set.InjOn B.num (Set.range t))
    (left : p.Boundary B a b c)
    (right : Ball.inner E a b → outer D a b d ∧ p.Boundary B a b d) :
    ∃ q : Paint Q E, p.same q ∧ q.dye t = B := by
  have key (w) (hw : w ∈ D.blocks) (x y z) (he : face E x y z)
      (ht : Triple t x y z) (hh : Triple w x y z) :
      Dye.Seam Q (p.dye w) B x y z := by
    have hf : face D x y z := ⟨he.1,he.2.1,he.2.2.1,w,hw,hh⟩
    rcases s.shared x y z hf ht with ⟨hx,hy,hz⟩|⟨hi,hx,hy,hz⟩
    · exact shared s.old left hw hh hf hx hy hz
    exact shared (right hi).1 (right hi).2 hw hh hf hx hy hz
  let f := Function.update p.dye t B
  have eq : f t = B := Function.update_self _ _ _
  have old (w) (hw : w ∈ D.blocks) : f w = p.dye w :=
    Function.update_of_ne (ne_of_mem_of_not_mem hw s.fresh) _ _
  refine ⟨⟨f,?_,?_⟩,fun w hw => (old w hw).symm,eq⟩
  · intro w hw
    rw [s.blocks,mem_insert] at hw
    rcases hw with rfl|hw
    · rw [eq]; exact hb
    rw [old w hw]; exact p.inj w hw
  · intro u hu w hw hn x y z he ht hh
    rw [s.blocks,mem_insert] at hu hw
    rcases hu with rfl|hu <;> rcases hw with rfl|hw
    · exact (hn rfl).elim
    · rw [eq,old _ hw]
      exact (key _ hw _ _ _ he ht hh).symm
    · rw [eq,old _ hu]
      exact key _ hu _ _ _ he hh ht
    · rw [old _ hu,old _ hw]
      exact p.across _ hu _ hw hn _ _ _ ⟨he.1,he.2.1,he.2.2.1,u,hu,ht⟩ ht hh

theorem cap (p : Paint Q D) (hf : outer D a b c)
    (fresh : ∀ s ∈ D.blocks, d ∉ Set.range s)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) :
    ∃ q : Paint Q E, p.same q := by
  obtain ⟨w,hw,⟨ha,hb'⟩,hc⟩ := hf.1.2.2.2
  obtain ⟨B,h,inj⟩ := (p.dye w).transfer (p.inj _ hw) ⟨⟨ha,hb'⟩,hc⟩ hf.1 hr
    (fun e => fresh _ hw (e ▸ ha)) (fun e => fresh _ hw (e ▸ hb'))
    (fun e => fresh _ hw (e ▸ hc)) Q
  have s := Step.cap hf fresh hb hr
  obtain ⟨q,hq,_⟩ := p.extend s B inj ⟨_,hw,⟨⟨ha,hb'⟩,hc⟩,h⟩
    (fun hi => ((ShellDegree.cap_inner s fresh hi).2.2 ⟨c,hf⟩).elim)
  exact ⟨q,hq⟩

end Paint
end CFMP7.Combinatorics

