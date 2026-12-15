import Lean_Code.Proofs.Cover.Fans

/-! R2 §3 lines 354–358. The fans around the face tips group in pairs
along the old edges. The outer triangles after the growth are exactly
the two cones over the intervening private path. -/
noncomputable section
namespace CFMPA.Cover.Stellar
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Collar
open Set
open scoped Classical
variable {V F I : Type} {D E : Ball.Complex V}

variable (s : Collar D F I)

def quad (i : I) := pair (s.a i) (s.b i) (s.r.d (s.g i)) (s.r.d (s.f i))
def refined (i : I) := chain (s.a i) (s.b i) (s.portChain i)

theorem by_axis (full : s.Full) :
    (⋃ j, fan (s.r.base j) (s.r.d j)) = ⋃ i, quad s i := by
  ext t
  constructor
  · intro ht
    obtain ⟨j,x,hx,y,hy,ne,rfl⟩ := mem_iUnion.mp ht
    obtain ⟨i,p,ends,_,adj⟩ := s.port_at_corner full hx hy ne
    have H : ({x,y,s.r.d j} : Set V) = {s.a i,s.b i,s.r.d j} := by
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      exact insert_comm ..
    refine mem_iUnion.mpr ⟨i,?_⟩
    rw [H]
    rcases s.port_tip_iff.mp adj with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact Or.inl rfl
    exact Or.inr rfl
  intro ht
  obtain ⟨i,h⟩ := mem_iUnion.mp ht
  have ne := (s.p i).left.1.1
  rcases (show t = {s.a i,s.b i,s.r.d (s.g i)} ∨ t = {s.a i,s.b i,s.r.d (s.f i)} from h)
    with rfl|rfl
  · exact mem_iUnion.mpr ⟨s.g i,s.a i,by simp [s.right],s.b i,by simp [s.right],ne,rfl⟩
  exact mem_iUnion.mpr ⟨s.f i,s.a i,by simp [s.left],s.b i,by simp [s.left],ne,rfl⟩

theorem by_path (full : s.Full) (done : s.Done E) :
    outside E = ⋃ i, refined s i := by
  have perm (x y z : V) : ({x,y,z} : Set V) = {y,z,x} := by ext; simp; tauto
  ext t
  constructor
  · rintro ⟨x,y,z,h,rfl⟩
    obtain ⟨i,u,v,w,he,ends,_,adj,_⟩ := s.outer_ports full done h
    refine mem_iUnion.mpr ⟨i,v,w,adj,?_⟩
    rw [he,perm u v w]
    rcases ends with rfl|rfl
    · exact Or.inl rfl
    exact Or.inr rfl
  intro ht
  obtain ⟨i,x,y,h,hm⟩ := mem_iUnion.mp ht
  rcases (show t = {x,y,s.a i} ∨ t = {x,y,s.b i} from hm) with rfl|rfl
  · exact ⟨_,_,_,s.port_outer done (Or.inl rfl) h,(perm _ _ _).symm⟩
  exact ⟨_,_,_,s.port_outer done (Or.inr rfl) h,(perm _ _ _).symm⟩

theorem quad_nd (i : I) :
    [s.a i,s.b i,s.r.d (s.g i),s.r.d (s.f i)].Nodup := by
  have ne := (s.p i).left.1.1
  have diff := s.r.injective.ne (s.r.distinct (s.p i) (s.left i) (s.right i))
  have hg := s.port_excludes_axis (s.r.fresh (s.g i)) i
  have hf := s.port_excludes_axis (s.r.fresh (s.f i)) i
  simp;grind

theorem private_away (i : I) (v : V) (hv : v ∈ s.L i) :
    v ∉ [s.a i,s.b i,s.r.d (s.g i),s.r.d (s.f i)] := by
  obtain ⟨ha,hb⟩ := s.port_excludes_axis (s.fresh i v hv) i
  simp [ha,hb,s.apart i v hv]

theorem old_in {i : I} {t : Set V} {v : V} (hv : Used D v)
    (ht : t ∈ quad s i ∨ t ∈ refined s i) (mem : v ∈ t) : v = s.a i ∨ v = s.b i := by
  rcases ht with ht|⟨x,y,adj,h⟩
  · rcases pair_mem ht mem with a|b|rfl|rfl
    · exact .inl a
    · exact .inr b
    · exact (s.r.fresh _ hv).elim
    exact (s.r.fresh _ hv).elim
  rcases pair_mem h mem with rfl|rfl|e
  · exact (s.port_new adj.left hv).elim
  · exact (s.port_new adj.right hv).elim
  exact e

theorem private_in {i j : I} {t : Set V} {v : V} (hv : v ∈ s.L i)
    (ht : t ∈ quad s j ∨ t ∈ refined s j) (mem : v ∈ t) : i = j := by
  obtain ⟨ha,hb⟩ := s.port_excludes_axis (s.fresh _ _ hv) j
  rcases ht with ht|⟨x,y,adj,h⟩
  · rcases pair_mem ht mem with h|h|h|h
    · exact (ha h).elim
    · exact (hb h).elim
    · exact (s.apart _ _ hv _ h).elim
    exact (s.apart _ _ hv _ h).elim
  rcases pair_mem h mem with rfl|rfl|h|h
  · exact s.port_index hv adj.left
  · exact s.port_index hv adj.right
  · exact (ha h).elim
  exact (hb h).elim

theorem subdivide [Fintype F] [Fintype I] (full : s.Full) (done : s.Done E) :
    Refines (outside D) (outside E) := by
  apply (tips s full).trans
  rw [by_axis s full,by_path s full done]
  apply simultaneous
  intro i R hR
  apply diagonal R _ _ _ _ _ (quad_nd s i) _ (s.distinct i) _ (private_away s i) (s.positive i)
  · intro t ht ha hb
    obtain ⟨j,hj,h⟩ := hR _ ht
    have ea := old_in s (s.p i).existing.1 h ha
    have eb := old_in s (s.p i).existing.2.1 h hb
    have ne := (s.p i).left.1.1
    exact hj (s.once i j (by grind)).symm
  intro v hv t ht mem
  obtain ⟨j,hj,h⟩ := hR _ ht
  exact hj (private_in s hv h mem).symm

end CFMPA.Cover.Stellar
