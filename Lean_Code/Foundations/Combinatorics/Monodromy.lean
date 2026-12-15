import Lean_Code.Foundations.Combinatorics.Component

/-! The canonical face-word development has no nontrivial connected
unbranched cover carrying the original markings. The proof acts on one
fibre at a time, so disconnected bases and self-pairings cause no problem. -/
noncomputable section
namespace CFMP7.Combinatorics
open Flags Development Links
open scoped Classical
variable {T U : Type} {Q : Pairing T} {R : Pairing U}
namespace Monodromy
variable (m : Marking R Q)

abbrev Fiber (a : T) := {u // m.label u = a}

def forward (f : Face T) (x : Fiber m f.1) : Fiber m (Q.mate f).1 :=
  ⟨(R.mate (x.val,f.2)).1, by
    have e := congrArg Prod.fst (m.mate (x.val,f.2))
    simpa only [Prod.map,x.property,id_eq,Prod.mk.eta] using e⟩

theorem side (f : Face T) (x : Fiber m f.1) :
    (R.mate (x.val,f.2)).2 = (Q.mate f).2 := by
  have e := congrArg Prod.snd (m.mate (x.val,f.2))
  simpa only [Prod.map,x.property,id_eq,Prod.mk.eta] using e

def step (f : Face T) : Fiber m f.1 ≃ Fiber m (Q.mate f).1 where
  toFun := forward m f
  invFun y := ⟨(forward m (Q.mate f) y).val,by
    exact (forward m (Q.mate f) y).property.trans (congrArg Prod.fst (Q.twice f))⟩
  left_inv x := by
    apply Subtype.ext
    change (R.mate ((R.mate (x.val,f.2)).1,(Q.mate f).2)).1 = x.val
    rw [← side m f x,Prod.mk.eta,R.twice]
  right_inv y := by
    apply Subtype.ext
    change (R.mate ((R.mate (y.val,(Q.mate f).2)).1,f.2)).1 = y.val
    have he := (side m (Q.mate f) y).trans (congrArg Prod.snd (Q.twice f))
    rw [← he,Prod.mk.eta,R.twice]

variable (a : T)

theorem trivialize {b : T} (h : Gallery Q a b) : Nonempty (Fiber m a ≃ Fiber m b) := by
  induction h with
  | start => exact ⟨Equiv.refl _⟩
  | step _ i ih => exact ⟨ih.some.trans (step m (_,i))⟩

def coord {b : T} (h : Gallery Q a b) := (trivialize m a h).some
def code (u : U) (h : Gallery Q a (m.label u)) := (coord m a h).symm ⟨u,rfl⟩

theorem decode {b : T} (h : Gallery Q a b) (x : Fiber m b) (y : Fiber m a)
    (hy : coord m a h y = x) (h' : Gallery Q a (m.label x.val)) :
    y = code m a x.val h' := by
  obtain ⟨u,rfl⟩ := x
  exact (Equiv.eq_symm_apply _).mpr hy

def move (f : Face T) : Equiv.Perm (Fiber m a) :=
  if h : Gallery Q a f.1 then
    ((coord m a h).trans ((step m f).trans (coord m a (h.step f.2)).symm)).symm
  else 1

theorem travel (u : U) (i : Fin 4) (h : Gallery Q a (m.label u))
    (h' : Gallery Q a (m.label (R.mate (u,i)).1)) :
    move m a (m.label u,i) (code m a _ h') = code m a u h := by
  rw [move,dif_pos h]
  apply (Equiv.symm_apply_eq _).mpr
  rw [Equiv.trans_apply,Equiv.trans_apply,code,code,Equiv.apply_symm_apply]
  symm
  exact decode m a (h.step i) (step m (m.label u,i) ⟨u,rfl⟩) _
    (Equiv.apply_symm_apply _ _) h'


def action := FreeGroup.lift (move m a)

theorem onto {b : T} (h : Gallery Q a b) (x : Fiber m a) :
    ∃ (u : U) (_ : m.label u = b) (hu : Gallery Q a (m.label u)), code m a u hu = x := by
  let y := coord m a h x
  have hh : Gallery Q a (m.label y.val) := y.property.symm ▸ h
  exact ⟨y.val,y.property,hh,(decode m a h y x rfl hh).symm⟩

theorem reach (u : U) (i : Fin 4) (h : Gallery Q a (m.label u)) :
    Gallery Q a (m.label (R.mate (u,i)).1) := by
  rw [show m.label (R.mate (u,i)).1 = (Q.mate (m.label u,i)).1 from
    congrArg Prod.fst (m.mate (u,i))]
  exact h.step i

theorem code_congr {u v : U} (e : u = v) (hu : Gallery Q a (m.label u))
    (hv : Gallery Q a (m.label v)) : code m a u hu = code m a v hv := by
  subst v
  rfl

theorem round_trip (f : Face T) : move m a f * move m a (Q.mate f) = 1 := by
  by_cases h : Gallery Q a f.1
  · apply Equiv.ext
    intro x
    obtain ⟨b,i⟩ := f
    obtain ⟨u,he,hu,rfl⟩ := onto m a h x
    change m.label u = b at he
    subst b
    have H := travel m a (R.mate (u,i)).1 (R.mate (u,i)).2 (reach m a u i hu)
      (by rw [Prod.mk.eta,R.twice]; exact hu)
    have hh : (m.label (R.mate (u,i)).1,(R.mate (u,i)).2) = Q.mate (m.label u,i) :=
      m.mate (u,i)
    simp only [Prod.mk.eta,hh] at H
    have H' : code m a (R.mate (R.mate (u,i))).1 (by rw [R.twice]; exact hu) = code m a u hu := by
      exact code_congr m a (congrArg Prod.fst (R.twice (u,i))) _ hu
    rw [H'] at H
    rw [Equiv.Perm.mul_apply,H]
    exact travel m a u i hu _
  · have hn : ¬ Gallery Q a (Q.mate f).1 := by
      intro hx
      exact h (hx.trans (Gallery.step (P := Q) (a := f.1) .start f.2).symm)
    rw [move,dif_neg h,move,dif_neg hn,one_mul]


theorem around {z : Flag U} (hz : Gallery Q a (m.label z.1.1)) (n : ℕ) :
    Gallery Q a (m.label (walk B (G R) z n).1.1) := by
  induction n with
  | zero => exact hz
  | succ n ih =>
    exact reach m a _ (B (walk B (G R) z n)).1.2 ih

theorem word_apply (z : Flag U) (hz : Gallery Q a (m.label z.1.1)) (n : ℕ) :
    action m a (word Q (m.flag z) n)
      (code m a _ (around m a (z := z) hz n)) = code m a _ hz := by
  induction n with
  | zero => rw [word,map_one]; rfl
  | succ n ih =>
    rw [word,map_mul,Equiv.Perm.mul_apply,← m.flag_walk]
    let k := B (walk B (G R) z n)
    have h := travel m a k.1.1 k.1.2 (around m a (z := z) hz n) (around m a (z := z) hz (n+1))
    have ht : action m a (FreeGroup.of (B (m.flag (walk B (G R) z n))).1)
        (code m a _ (around m a (z := z) hz (n+1))) = code m a _ (around m a (z := z) hz n) := by
      unfold action
      rw [FreeGroup.lift_apply_of]
      exact h
    rw [ht]
    exact ih


theorem unrelated (z : Flag T) (hz : ¬ Gallery Q a z.1.1) (n : ℕ) :
    action m a (word Q z n) = 1 ∧ ¬ Gallery Q a (walk B (G Q) z n).1.1 := by
  induction n with
  | zero => exact ⟨by rw [word,map_one],hz⟩
  | succ n ih =>
    let f := (B (walk B (G Q) z n)).1
    constructor
    · rw [word,map_mul,ih.1,one_mul]
      change action m a (FreeGroup.of f) = _
      rw [action,FreeGroup.lift_apply_of,move,dif_neg (show ¬ Gallery Q a f.1 from ih.2)]
    · intro h
      exact ih.2 (h.trans (Gallery.step (P := Q) (a := f.1) .start f.2).symm)

variable [Fintype T]

theorem closed (hc : m.Unbranched) (z : Flag T) :
    action m a (word Q z (period Q z)) = 1 := by
  by_cases hz : Gallery Q a z.1.1
  · apply Equiv.ext
    intro x
    obtain ⟨⟨b,i⟩,j⟩ := z
    obtain ⟨u,he,hu,rfl⟩ := onto m a hz x
    change m.label u = b at he
    subst b
    let k : Flag U := ((u,i),j)
    have h := word_apply m a k hu (period Q (m.flag k))
    have hh := m.close_period hc k
    rw [code_congr m a (congrArg (fun z : Flag U => z.1.1) hh) _ hu] at h
    exact h
  · exact (unrelated m a z hz _).1

theorem respects (hc : m.Unbranched) (w : FreeGroup (Face T)) (hw : w ∈ relations Q) :
    action m a w = 1 := by
  rcases hw with ⟨f,rfl⟩|⟨z,rfl⟩
  · rw [map_mul,action,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
    exact round_trip m a f
  · exact closed m a hc z

def repr (hc : m.Unbranched) : GroupOf Q →* Equiv.Perm (Fiber m a) :=
  QuotientGroup.lift _ (action m a) (by
    have H : Subgroup.normalClosure (relations Q) ≤ MonoidHom.ker (action m a) :=
      Subgroup.normalClosure_le_normal fun w hw => MonoidHom.mem_ker.mpr (respects m a hc w hw)
    exact fun _ hx => MonoidHom.mem_ker.mp (H hx))

theorem repr_gen (hc : m.Unbranched) (f : Face T) : repr m a hc (gen Q f) = move m a f :=
  FreeGroup.lift_apply_of


omit [Fintype T] in
theorem code_inj {u v : U} (he : m.label u = m.label v)
    (hu : Gallery Q a (m.label u)) (hv : Gallery Q a (m.label v))
    (h : code m a u hu = code m a v hv) : u = v := by
  let y : Fiber m (m.label u) := ⟨v,he.symm⟩
  have hh := decode m a hu y ((coord m a hu).symm y) (Equiv.apply_symm_apply _ _) hv
  exact congrArg Subtype.val ((coord m a hu).symm.injective (h.trans hh.symm))

variable (hc : m.Unbranched) (w : U → GroupOf Q)
  (step_w : ∀ u i, w (R.mate (u,i)).1 = w u * gen Q (m.label u,i))
include step_w in
theorem preserve {u v : U} (h : Gallery R u v) (hu : Gallery Q a (m.label u)) :
    repr m a hc (w v) (code m a v (hu.trans (h.map m))) =
    repr m a hc (w u) (code m a u hu) := by
  induction h with
  | start => rfl
  | @step v h i ih =>
    rw [step_w,map_mul,Equiv.Perm.mul_apply,repr_gen,travel m a v i (hu.trans (h.map m)) _]
    exact ih

include step_w hc in
theorem unique {u v : U} (h : Gallery R u v) (he : m.label u = m.label v)
    (hw : w u = w v) : u = v := by
  have hh := preserve m (m.label u) hc w step_w h .start
  rw [← hw] at hh
  exact code_inj m _ he _ _ ((repr m (m.label u) hc (w u)).injective hh.symm)

end Monodromy

namespace Component
variable [Fintype T]

theorem no_extra_identifications (m : Marking R Q) (hc : m.Unbranched)
    (n : Marking R (restricted Q))
    (hm : ∀ u, (mark Q).label (n.label u) = m.label u)
    {u v : U} (h : Gallery R u v) (he : n.label u = n.label v) : u = v := by
  let w := fun u => (n.label u).val.2
  have hw (u : U) (i : Fin 4) :
      w (R.mate (u,i)).1 = w u * gen Q (m.label u,i) := by
    rw [← hm u]
    exact congrArg (fun f : Face (Sheet Q) => f.1.val.2) (n.mate (u,i))
  apply Monodromy.unique m hc w hw h
  · rw [← hm,← hm v,he]
  · unfold w
    rw [he]

end Component
end CFMP7.Combinatorics

