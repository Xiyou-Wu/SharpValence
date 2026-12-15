import Lean_Code.Foundations.Combinatorics.Roof

/-! Local combinatorics after all face caps. The old chain
    is extended at both ends and gains exactly two sectors. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Hinge Finset
open scoped Classical
variable {V F : Type} {D E : Ball.Complex V} {a b x y : V} {k : ℕ}

namespace AxisPath
variable (p : AxisPath D a b x y k)

def reversed : Chain ![a,b,y,x] k where
  path i := p.c.path i.rev
  inj := by
    intro i j h
    have := p.c.inj h
    simpa using congrArg Fin.rev this
  left_end := by simpa using p.c.right_end
  right_end := by simpa using p.c.left_end
  away i := p.c.away i.rev
  axis := p.c.axis

theorem rev_seg (i : Fin (k+1)) :
    Set.range (p.reversed.seg i) = Set.range (p.c.seg i.rev) := by
  ext u
  rw [Chain.mem_seg,Chain.mem_seg]
  have e : i.castSucc.rev = i.rev.succ := by
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
    omega
  have f : i.succ.rev = i.rev.castSucc := by
    simp only [Fin.ext_iff,Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
    omega
  simp only [reversed,e,f]
  exact or_congr_right (or_congr_right or_comm)

def reverse : AxisPath D a b y x k where
  c := p.reversed
  chain i := by rw [p.rev_seg];exact p.chain _
  allSeg t ht hc := by
    obtain ⟨i,hi⟩ := p.allSeg _ ht hc
    exact ⟨i.rev,by rw [p.rev_seg,Fin.rev_rev];exact hi⟩

include p in
theorem ends {u : V} (hu : outer D a b u) : u = x ∨ u = y := by
  obtain ⟨⟨_,ha,hb,_⟩,s,⟨hs,hc,hm⟩,uniq⟩ := hu
  obtain ⟨i,hi⟩ := p.allSeg _ hs hc
  rw [hi,p.c.mem_seg] at hm
  obtain ⟨j,hj,hij⟩ : ∃ j, u = p.c.path j ∧ (j = i.castSucc ∨ j = i.succ) := by
    rcases (hm.resolve_left ha.symm).resolve_left hb.symm with h|h
    · exact ⟨_,h,Or.inl rfl⟩
    · exact ⟨_,h,Or.inr rfl⟩
  have hall (l : Fin (k+1)) (h : j = l.castSucc ∨ j = l.succ) : l = i := by
    obtain ⟨t,ht,he⟩ := p.chain l
    have hu : t = s := by
      apply uniq
      refine ⟨ht,?_,?_⟩
      · rw [contains,he]
        exact ⟨⟨0,rfl⟩,⟨1,rfl⟩⟩
      · rw [he,hj,p.c.mem_path];exact h
    exact p.c.seg_inj (he.symm.trans (by rw [hu,hi]))
  have h : j = 0 ∨ j = Fin.last _ := by
    by_contra hn
    obtain ⟨hj0,hj1⟩ := not_or.mp hn
    rw [Fin.ext_iff,Fin.val_zero] at hj0
    rw [Fin.ext_iff,Fin.val_last] at hj1
    have h₁ := hall ⟨j.val,by omega⟩ (Or.inl rfl)
    have h₂ := hall ⟨j.val-1,by omega⟩ (Or.inr (by rw [Fin.ext_iff,Fin.val_succ];simp;omega))
    have he := congrArg Fin.val (h₁.trans h₂.symm)
    dsimp only at he
    omega
  rcases h with rfl|rfl
  · exact Or.inl (hj.trans p.c.left_end)
  · exact Or.inr (hj.trans p.c.right_end)
end AxisPath

namespace Roof
open AxisPath

theorem outer_reorder {u v w : V} (h : outer D a b x)
    (e : ({a,b,x} : Set V) = {u,v,w}) (hu : u ≠ v) (hv : u ≠ w) (hw : v ≠ w) :
    outer D u v w := by
  obtain ⟨_,s,⟨hs,hc,hx⟩,uniq⟩ := h
  have H (t : Tet V) : contains t a b ∧ x ∈ Set.range t ↔ contains t u v ∧ w ∈ Set.range t := by
    have H := congrArg (fun A : Set V => A ⊆ Set.range t) e
    simpa [contains,and_assoc,Set.insert_subset_iff] using iff_of_eq H
  obtain ⟨hc',hw'⟩ := (H s).mp ⟨hc,hx⟩
  exact ⟨⟨hu,hv,hw,s,hs,hc',hw'⟩,s,⟨hs,hc',hw'⟩,
    fun t ht => uniq t ⟨ht.1,(H t).mpr ht.2⟩⟩

variable (r : Roof D F)

theorem other {i : F} (hab : a ≠ b) (ha : a ∈ r.base i) (hb : b ∈ r.base i) :
    ∃ z, outer D a b z ∧ r.base i = {a,b,z} := by
  have ho := r.face i
  obtain ⟨h1,h2,h3,_⟩ := ho.1
  suffices ∃ z, a ≠ z ∧ b ≠ z ∧ r.base i = {a,b,z} by
    obtain ⟨z,hx,hy,hz⟩ := this
    exact ⟨z,outer_reorder ho hz hab hx hy,hz⟩
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> try contradiction
  · exact ⟨r.c i,h2,h3,rfl⟩
  · exact ⟨r.b i,h1,h3.symm,by ext; simp only [base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  · exact ⟨r.c i,h3,h2,by ext; simp only [base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  · exact ⟨r.a i,h1.symm,h2.symm,by ext; simp only [base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  · exact ⟨r.b i,h3.symm,h1,by ext; simp only [base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩
  · exact ⟨r.a i,h2.symm,h1.symm,by ext; simp only [base,Set.mem_insert_iff,Set.mem_singleton_iff];tauto⟩

theorem eq_cap {i : F} (h : r.base i = {a,b,x}) :
    r.cap i = Set.range ![a,b,x,r.d i] := by
  ext u
  rw [r.mem_cap,h,block_range]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

variable (p : AxisPath D a b x y k)
include p

theorem incident {i f g : F} (hf : r.base f = {a,b,x}) (hg : r.base g = {a,b,y})
    {s : Tet V} (he : Set.range s = r.cap i) (hc : contains s a b) :
    i = f ∨ i = g := by
  rw [contains,he] at hc
  obtain ⟨z,hz,hz'⟩ := r.other p.left.1.1
    (r.old_in_cap p.existing.1 hc.1) (r.old_in_cap p.existing.2.1 hc.2)
  rcases p.ends hz with rfl|rfl
  · exact Or.inl (r.once _ _ (hz'.trans hf.symm).subset)
  · exact Or.inr (r.once _ _ (hz'.trans hg.symm).subset)

theorem distinct {f g : F} (hf : r.base f = {a,b,x}) (hg : r.base g = {a,b,y}) :
    f ≠ g := by
  intro e
  have hx : x ∈ ({a,b,y} : Set V) := by rw [← hg,← e,hf];simp
  simp [p.left.1.2.1.symm,p.left.1.2.2.1.symm,p.apart] at hx

theorem ridge {S : Finset F} (h : r.Done S E) {f g : F}
    (hi : f ∈ S) (hj : g ∈ S) (hf : r.base f = {a,b,x}) (hg : r.base g = {a,b,y}) :
    Nonempty (AxisPath E a b (r.d f) (r.d g) (k+2)) := by
  obtain ⟨t,ht,ht'⟩ := h.has _ hi
  obtain ⟨u,hu,hu'⟩ := h.has _ hj
  have hsub : insert t D.blocks ⊆ E.blocks := insert_subset ht h.sub
  let G : Ball.Complex V := ⟨insert t D.blocks,fun s hs => E.simple s (hsub hs),
    fun s hs w hw => E.once s (hsub hs) w (hsub hw)⟩
  let q := (p.reverse.extend (E := G) (z := r.d f)
    (fun s hs hx => r.fresh f ⟨s,hs,hx⟩) rfl (ht'.trans (r.eq_cap hf))).reverse
  have fresh : ∀ s ∈ G.blocks, r.d g ∉ Set.range s := by
    intro s hs hm
    rcases mem_insert.mp hs with rfl|hs
    · rw [ht',r.mem_cap] at hm
      exact hm.elim (fun h => r.fresh g (r.used h))
        (fun e => r.distinct p hf hg (r.injective e.symm))
    exact r.fresh g ⟨s,hs,hm⟩
  have all (s) (hs : s ∈ E.blocks) (hc : contains s a b) : s = u ∨ s ∈ G.blocks := by
    rcases h.blocks s hs with hs|⟨j,hj,hj'⟩
    · exact Or.inr (mem_insert_of_mem hs)
    rcases r.incident p hf hg hj' hc with rfl|rfl
    · exact Or.inr (mem_insert.mpr (Or.inl (E.once s hs t ht (hj'.trans ht'.symm))))
    exact Or.inl (E.once s hs u hu (hj'.trans hu'.symm))
  have loc := hu'.trans (r.eq_cap hg)
  refine ⟨⟨q.longer fresh,?_,?_⟩⟩
  · intro j
    refine Fin.lastCases ?_ (fun l => ?_) j
    · exact ⟨u,hu,by rw [q.last]; exact loc⟩
    · obtain ⟨s,hs,he⟩ := q.chain l
      exact ⟨s,hsub hs,by rw [q.kept]; exact he⟩
  · intro s hs hc
    rcases all s hs hc with rfl|hs'
    · exact ⟨Fin.last _,by rw [q.last];exact loc⟩
    obtain ⟨j,hj⟩ := q.allSeg _ hs' hc
    exact ⟨j.castSucc,by rw [q.kept]; exact hj⟩

end Roof
end CFMP7.Combinatorics
