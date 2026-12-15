import Lean_Code.Foundations.Winding.SphereOrder

/-! R2. Enumerate the actual marked boundary once, anchoring each
oriented triangle at its least label. -/
namespace CFMP7.Winding
open Ball Equiv
open scoped Classical
noncomputable section

variable {V : Type} {D : Ball.Complex V} {x y z : V}

theorem Facet.rotate (h : Facet D x y z) : Facet D y z x := by
  obtain ⟨⟨⟨hxy,hxz,hyz,t,ht,⟨hx,hy⟩,hz⟩,u,⟨hu,⟨ux,uy⟩,uz⟩,he⟩,
    s,hs,σ,hσ,hx',hy',hz'⟩ := h
  refine ⟨⟨⟨hyz,hxy.symm,hxz.symm,t,ht,⟨hy,hz⟩,hx⟩,u,⟨hu,⟨uy,uz⟩,ux⟩,
    fun v hv => he v ⟨hv.1,⟨hv.2.2,hv.2.1.1⟩,hv.2.1.2⟩⟩,
    s,hs,σ * (swap 0 1 * swap 1 2), ?_, hy', hz', hx'⟩
  rw [map_mul,map_mul,hσ,Perm.sign_swap (by decide),Perm.sign_swap (by decide),
    neg_mul_neg,one_mul,one_mul]

namespace Radii

def RegularRim (D : Ball.Complex V) := ∀ x y z w, Facet D x y z → Facet D x y w → z = w

variable [Fintype V]

instance : Fintype (Tri V) :=
  Fintype.ofEquiv (V × V × V)
    ⟨fun (a,b,c) => ⟨a,b,c⟩,fun t => (t.a,t.b,t.c),fun _ => rfl,fun _ => rfl⟩

def label (x : V) := (Fintype.equivFin V x).val

theorem label_inj : Function.Injective (label (V := V)) :=
  Fin.val_injective.comp (Fintype.equivFin V).injective

def surface (D : Ball.Complex V) : Finset (Tri V) :=
  Finset.univ.filter fun t => Facet D t.a t.b t.c ∧ label t.a < label t.b ∧ label t.a < label t.c

variable {t u : Tri V}

theorem mem_surface : t ∈ surface D ↔ Facet D t.a t.b t.c ∧
    label t.a < label t.b ∧ label t.a < label t.c := by simp [surface]

theorem surface_wedge : Wedge (surface D) x y z ↔ Facet D x y z := by
  constructor
  · rintro ⟨t,ht,hw⟩
    have h := (mem_surface.mp ht).1
    rcases hw with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact h
    · exact h.rotate
    exact h.rotate.rotate
  intro h
  have hxy := label_inj.ne h.1.1.1
  have hxz := label_inj.ne h.1.1.2.1
  have hyz := label_inj.ne h.1.1.2.2.1
  by_cases a : label x < label y ∧ label x < label z
  · exact ⟨⟨x,y,z⟩,mem_surface.mpr ⟨h,a⟩,Or.inl ⟨rfl,rfl,rfl⟩⟩
  by_cases b : label y < label z ∧ label y < label x
  · exact ⟨⟨y,z,x⟩,mem_surface.mpr ⟨h.rotate,b⟩,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩
  have c : label z < label x ∧ label z < label y := by omega
  exact ⟨⟨z,x,y⟩,mem_surface.mpr ⟨h.rotate.rotate,c⟩,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩

theorem surface_unique (ht : t ∈ surface D) (hu : u ∈ surface D)
    (h : t.wedge x y z) (k : u.wedge x y z) : t = u := by
  have h1 := (mem_surface.mp ht).2
  have h2 := (mem_surface.mp hu).2
  obtain ⟨a,b,c⟩ := t
  obtain ⟨d,e,f⟩ := u
  unfold Tri.wedge at h k
  dsimp only at h1 h2 h k
  grind

omit [Fintype V] in
theorem Tri.wedge_dart (h : t.wedge x y z) : ∃ i, t.dart i = (x,y) := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

omit [Fintype V] in
theorem Tri.dart_wedge (t : Tri V) (i : Fin 3) :
    ∃ z, t.wedge (t.dart i).1 (t.dart i).2 z := by
  fin_cases i
  · exact ⟨_,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨_,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  exact ⟨_,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

theorem dart_unique (hr : RegularRim D) (ht : t ∈ surface D) (hu : u ∈ surface D)
    {i j : Fin 3} (he : t.dart i = u.dart j) : (t,i) = (u,j) := by
  obtain ⟨z,hz⟩ := t.dart_wedge i
  obtain ⟨w,hw⟩ := u.dart_wedge j
  rw [← he] at hw
  have hc := hr _ _ _ _ (surface_wedge.mp ⟨t,ht,hz⟩) (surface_wedge.mp ⟨u,hu,hw⟩)
  subst w
  have hu' := surface_unique ht hu hz hw
  subst u
  have h := (mem_surface.mp ht).1.1.1
  obtain ⟨h1,h2,h3,_⟩ := h
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [Tri.dart] at he; grind)

theorem surface_paired (h : Qualified D) (hr : RegularRim D) : Paired (surface D) := by
  rintro ⟨t,i⟩ ht
  have hm : t ∈ surface D := (Finset.mem_product.mp ht).1
  obtain ⟨z,hz⟩ := t.dart_wedge i
  have hf := surface_wedge.mp ⟨t,hm,hz⟩
  obtain ⟨a,ha⟩ := (show Balanced D from Ball.balanced h) _ _ hf.left |>.2
  obtain ⟨u,hu,hw⟩ := surface_wedge.mpr ha.rotate.rotate
  obtain ⟨j,hj⟩ := Tri.wedge_dart hw
  have he : u.dart j = Prod.swap (t.dart i) := hj
  refine ⟨(u,j),⟨Finset.mem_product.mpr ⟨hu,Finset.mem_univ _⟩,?_,he⟩,?_⟩
  · intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hf.1.1.1 (congrArg Prod.fst he)
  rintro ⟨v,k⟩ ⟨hv,_,hk⟩
  exact dart_unique hr (Finset.mem_product.mp hv).1 hu (hk.trans he.symm)

theorem puncture_label (o : Tri V) (x y z : V) (h : Facet D x y z) :
    Wedge ((surface D).erase o) x y z ∨ o.rev.wedge x z y := by
  obtain ⟨t,ht,hw⟩ := surface_wedge.mpr h
  by_cases he : t = o
  · subst t
    right
    unfold Tri.wedge at hw
    unfold Tri.wedge Tri.rev
    grind
  exact Or.inl ⟨_,Finset.mem_erase.mpr ⟨he,ht⟩,hw⟩

theorem puncture_full (h : Qualified D) (o : Tri V) (ho : o ∈ surface D) (x : V) :
    ∃ y z, Wedge ((surface D).erase o) x y z := by
  obtain ⟨y,z,hz⟩ := h.2.1 x
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩⟩ := (show Balanced D from Ball.balanced h) x y ⟨z,hz⟩
  rcases puncture_label o _ _ _ hb with h1|h1
  · exact ⟨_,_,h1⟩
  rcases puncture_label o _ _ _ hc with h2|h2
  · exact ⟨_,_,h2⟩
  obtain ⟨ox,oy,oz,_⟩ := (mem_surface.mp ho).1.1.1
  have hxy := hz.1.1
  unfold Tri.wedge Tri.rev at h1 h2
  grind

end Radii
end
end CFMP7.Winding
