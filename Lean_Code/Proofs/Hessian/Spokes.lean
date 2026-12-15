import Lean_Code.Proofs.Hessian.Belt

/-! Initial spokes on a double cone, including the gap between the fifth
and the final spoke in valences above seven. -/
noncomputable section
namespace CFMPA.Quant.Physical
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical

variable {V : Type} {D : Ball.Complex V} {a b : V} {d : ℕ}

private def initialRay (long : LongConstruction D) (x y : V) (w : Bool → V)
    (hw : Function.Injective w) (hf : ∀ i, outer D x y (w i))
    (hv : valence D x y ≤ 3) : Ray D where
  c := x
  d := y
  side := w
  inj := hw
  faces := hf
  all := by
    intro z hz
    obtain ⟨l,r,k,⟨p⟩⟩ := long.shell.path x y ⟨z,hz⟩
    have hh := p.ends (hf false)
    have hh' := p.ends (hf true)
    have hn := hw.ne (by decide : false ≠ true)
    have ha := p.ends hz
    by_cases h : w false = z
    · exact ⟨false,h⟩
    exact ⟨true,by grind⟩
  short := hv

namespace Belt
def pick (i : Fin 7) := if i.val = 6 then 0 else i.val + 1
def prev (d i : ℕ) := if i = 0 then d-1 else i-1
def nb (d : ℕ) (i : Fin 7) (u : Bool) :=
  if u then nxt d (pick i) else prev d (pick i)

theorem pick_inj : Function.Injective pick := by
  intro i j h
  unfold pick at h
  split_ifs at * <;> omega

theorem pick_lt (hd : 7 ≤ d) (i : Fin 7) : pick i < d := by unfold pick; split_ifs at * <;> omega

theorem nb_lt (hd : 7 ≤ d) (i : Fin 7) (u : Bool) : nb d i u < d := by
  have hh := pick_lt hd i
  unfold nb nxt prev
  split_ifs at * <;> omega

theorem next_prev (hd : 7 ≤ d) {i : ℕ} (hi : i < d) : nxt d (prev d i) = i := by
  unfold nxt prev
  split_ifs at * <;> omega

theorem nb_ne (hd : 7 ≤ d) (i : Fin 7) : nb d i false ≠ nb d i true := by
  have hh := pick_lt hd i
  simp only [nb,Bool.false_eq_true,↓reduceIte,nxt,prev]
  split_ifs at * <;> omega

theorem omitted (hd : 7 ≤ d) (i : Fin 7) (u : Bool)
    (ha : pick i = 1 ∨ pick i = 0) (hb : nb d i u = 1 ∨ nb d i u = 0) : Omit i u := by
  cases u <;> simp only [Omit,nb,nxt,prev,pick,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte,or_false,and_false,and_true,false_or] at * <;> split_ifs at * <;> simp_all <;> omega

theorem adjacent (hd : 7 ≤ d) (i j : Fin 7) (u v : Bool)
    (hi : pick i = nb d j v) (hj : pick j = nb d i u) :
    (i.val+1 = j.val ∧ u = true ∧ v = false) ∨
    (j.val+1 = i.val ∧ u = false ∧ v = true) ∨ (Omit i u ∧ Omit j v) := by
  cases u <;> cases v <;> simp only [Omit,nb,nxt,prev,pick,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte,or_false,and_false,and_true,false_or] at * <;> split_ifs at * <;> omega

def pole (a b : V) (u : Bool) := if u then b else a

variable (r : Belt D a b d)
theorem pole_inj (hne : a ≠ b) : Function.Injective (pole a b) := by
  intro i j h
  cases i <;> cases j <;> simp_all [pole,Ne.symm]

theorem off (u : Bool) (k : ℕ) : pole a b u ≠ r.p k := by
  cases u
  · exact (r.faces k).2.1
  exact (r.faces k).2.2.1

theorem price (star : SeedStar.Single D a b) (i : ℕ) (hi : i < d) :
    valence D (r.p i) (r.p (nxt d i)) = 1 := by
  obtain ⟨t,ht,he⟩ := r.belt i hi
  exact SeedStar.unique_valence ht (by simp [contains,he]) (fun _ hm hc => star.opposite ht he hm hc)

theorem outside (star : SeedStar.Single D a b) (i : ℕ) (hi : i < d) (u : Bool) :
    outer D (r.p i) (r.p (nxt d i)) (pole a b u) := by
  obtain ⟨t,ht,he⟩ := r.belt i hi
  have hh : contains t (r.p i) (r.p (nxt d i)) := by simp [contains,he]
  have hp : pole a b u ∈ Set.range t := by cases u <;> simp [he,pole]
  have ne : r.p i ≠ r.p (nxt d i) := by
    intro e
    have hd := r.large
    have hen := r.inj _ _ hi (show nxt d i < d by unfold nxt; split_ifs at * <;> omega) e
    unfold nxt at hen
    split_ifs at * <;> omega
  exact ⟨⟨ne,(r.off u _).symm,(r.off u _).symm,t,ht,hh,hp⟩,t,⟨ht,hh,hp⟩,
    fun _ hu => star.opposite ht he hu.1 hu.2.1⟩

theorem outer_spoke (star : SeedStar.Single D a b) (u : Bool) (i : Fin 7) (v : Bool) :
    outer D (pole a b u) (r.p (pick i)) (r.p (nb d i v)) := by
  have hi := pick_lt r.large i
  cases v
  · have h := r.outside star _ (nb_lt r.large i false) u
    rw [show nb d i false = prev d (pick i) from rfl,next_prev r.large hi] at h
    exact Roof.outer_reorder h (by ext; simp [nb]; tauto) (r.off _ _) (r.off _ _) h.1.1.symm
  have h := r.outside star _ hi u
  exact Roof.outer_reorder h (by ext; simp [nb]; tauto) (r.off _ _) (r.off _ _) h.1.1

theorem nxt_zero (hd : 7 ≤ d) : nxt d 0 = 1 := by unfold nxt; split_ifs at * <;> omega

theorem branch (star : SeedStar.Single D a b) :
    valence D (r.p 1) (r.p 0) = 1 ∧ ∀ u, outer D (r.p 1) (r.p 0) (pole a b u) := by
  have h0 : 0 < d := by have := r.large; omega
  have hc := r.price star 0 h0
  rw [nxt_zero r.large] at hc
  refine ⟨Collar.reverse.trans hc,?_⟩
  intro u
  have h := r.outside star 0 h0 u
  rw [nxt_zero r.large] at h
  exact Roof.outer_reorder h (by ext; simp; tauto) h.1.1.symm (r.off _ _).symm (r.off _ _).symm

theorem nb_inj (i : Fin 7) : Function.Injective (fun u => r.p (nb d i u)) := by
  intro u v h
  have hh := r.inj _ _ (nb_lt r.large i u) (nb_lt r.large i v) h
  have hn := nb_ne r.large i
  cases u <;> cases v <;> first | rfl | exact (hn hh).elim | exact (hn hh.symm).elim

theorem same_tri {u v : Bool} {i j k l : ℕ}
    (hi : i < d) (hj : j < d) (hk : k < d) (hl : l < d)
    (h : ({pole a b u, r.p i, r.p j} : Set V) = {pole a b v,r.p k,r.p l}) :
    u = v ∧ (i = k ∨ i = l) ∧ (j = k ∨ j = l) := by
  have hm : pole a b u ∈ ({pole a b v,r.p k,r.p l} : Set V) := h ▸ Set.mem_insert _ _
  have hn : r.p i ∈ ({pole a b v,r.p k,r.p l} : Set V) := by rw [← h]; simp
  have ho : r.p j ∈ ({pole a b v,r.p k,r.p l} : Set V) := by rw [← h]; simp
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm hn ho
  exact ⟨pole_inj (r.faces 0).1 (hm.resolve_right (not_or.mpr ⟨r.off u k,r.off u l⟩)),
    (hn.resolve_left (r.off _ _).symm).imp (r.inj _ _ hi hk) (r.inj _ _ hi hl),
    (ho.resolve_left (r.off _ _).symm).imp (r.inj _ _ hj hk) (r.inj _ _ hj hl)⟩

theorem same_edge {u v : Bool} {i j : Fin 7}
    (h : ({pole a b u,r.p (pick i)} : Set V) = {pole a b v,r.p (pick j)}) :
    u = v ∧ i = j := by
  have he : ({pole a b u,r.p (pick i),r.p (pick i)} : Set V) =
      {pole a b v,r.p (pick j),r.p (pick j)} := by simpa using h
  have hh := r.same_tri (pick_lt r.large i) (pick_lt r.large i)
    (pick_lt r.large j) (pick_lt r.large j) he
  exact ⟨hh.1,pick_inj (or_self_iff.mp hh.2.1)⟩

include r in
theorem color (i : Fin 4) :
    let j : Fin 7 := ⟨i.val+1,by omega⟩
    let k : Fin 7 := ⟨i.val+2,by omega⟩
    nb d j true = pick k ∧ nb d k false = pick j := by
  have hd := r.large
  simp only [nb,pick,nxt,prev,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> first | contradiction | omega

variable [Fintype V]
theorem price_spoke (ok : Qualified D) (star : SeedStar.Single D a b) (u : Bool) (i : Fin 7) :
    valence D (pole a b u) (r.p (pick i)) = 2 := by
  refine SeedStar.spoke_count ok star.axis (r.faces _) (fun _ hm _ => star.cover _ hm) ?_
  cases u <;> simp [pole]

theorem build_precise (ok : Qualified D) (long : LongConstruction D) (star : SeedStar.Single D a b) :
    ∃ f : Begin D, f.ang.side false = a ∧ f.ang.side true = b ∧
      f.ang.c = r.p 1 ∧ f.ang.d = r.p 0 ∧
      (∀ s i, (f.radial s i).c = pole a b s) ∧ (∀ s i, (f.radial s i).d = r.p (pick i)) ∧
      (∀ s i u, (f.radial s i).side u = r.p (nb d i u)) := by
  let ang := initialRay long (r.p 1) (r.p 0) (pole a b) (pole_inj star.axis.1)
    (r.branch star).2 ((r.branch star).1.le.trans (by decide))
  let rad := fun u i => initialRay long (pole a b u) (r.p (pick i)) (fun v => r.p (nb d i v))
    (r.nb_inj i) (r.outer_spoke star u i) ((r.price_spoke ok star u i).le.trans (by decide))
  have hd := r.large
  refine ⟨⟨ang,rad,(r.branch star).1,r.price_spoke ok star,fun _ _ => rfl,fun _ => rfl,
    fun _ => rfl,fun _ => rfl,fun _ _ _ _ h => r.same_edge h,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  · intro u i h
    change ({pole a b u, r.p (pick i)} : Set V) = {r.p 1,r.p 0} at h
    have hm : pole a b u ∈ ({r.p 1,r.p 0} : Set V) := by rw [← h]; simp
    simp [r.off] at hm
  · intro u i v w h
    change ({pole a b u,r.p (pick i),r.p (nb d i v)} : Set V) = {r.p 1,r.p 0,pole a b w} at h
    rw [show ({r.p 1,r.p 0,pole a b w} : Set V) = {pole a b w,r.p 1,r.p 0} by
      ext; simp; tauto] at h
    have hh := r.same_tri (pick_lt hd i) (nb_lt hd i v) (by omega) (by omega) h
    exact ⟨omitted hd i v hh.2.1 hh.2.2,hh.1⟩
  · intro u i v j c e hn h
    have hh := r.same_tri (pick_lt hd i) (nb_lt hd i c) (pick_lt hd j) (nb_lt hd j e) h
    have hh' := r.same_tri (pick_lt hd j) (nb_lt hd j e) (pick_lt hd i) (nb_lt hd i c) h.symm
    have ne := pick_inj.ne (hn.resolve_right (not_not.mpr hh.1))
    exact ⟨hh.1,adjacent hd i j c e (hh.2.1.resolve_left ne) (hh'.2.1.resolve_left ne.symm)⟩
  · intro u i
    dsimp only [rad,initialRay,Ray.tri]
    rw [(r.color i).1,(r.color i).2]
    ext; simp; tauto

theorem build (ok : Qualified D) (long : LongConstruction D) (star : SeedStar.Single D a b) :
    ∃ f : Begin D, f.ang.side false = a ∧ f.ang.side true = b ∧
      f.ang.c = r.p 1 ∧ f.ang.d = r.p 0 := by
  obtain ⟨f,ha,hb,hc,hd,_⟩ := r.build_precise ok long star
  exact ⟨f,ha,hb,hc,hd⟩

end Belt

theorem seed_begin [Fintype V] (ok : Qualified D) (long : LongConstruction D)
    (star : SeedStar.Single D a b) (t : Tet V) (ht : t ∈ D.blocks) :
    ∃ f : Begin D, f.ang.side false = a ∧ f.ang.side true = b ∧
      f.ang.c ∈ Set.range t ∧ f.ang.d ∈ Set.range t := by
  obtain ⟨r,h0,h1⟩ := cyclic_belt ok star.axis t ht (star.cover _ ht)
  obtain ⟨f,ha,hb,hc,hd⟩ := r.build ok long star
  exact ⟨f,ha,hb,hc.symm ▸ h1,hd.symm ▸ h0⟩

end CFMPA.Quant.Physical
