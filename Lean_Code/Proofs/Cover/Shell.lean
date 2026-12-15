import Lean_Code.Proofs.Cover.Attach
import Lean_Code.Proofs.Cover.Exhaust
import Lean_Code.Foundations.Combinatorics.Exhaustion

/-! R2 §3 lines 291–297 and 385–392. A contractible affine truncation of
each finite ball. Compact exhaustion gives simple connectivity of their union. -/
noncomputable section
namespace CFMPA.Cover.Truncated
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {V : Type} (e : V ↪ ℕ) {D E : Ball.Complex V} {a b c d : V} {t : Tet V}

def realization (D : Ball.Complex V) : Set Point :=
  {x | ∃ b ∈ D.blocks, x ∈ cell (Set.range (e ∘ b))}

theorem face_in (hf : face D a b c) : cell {e a,e b,e c} ⊆ realization e D := by
  obtain ⟨_,_,_,s,hs,⟨⟨i,hi⟩,⟨j,hj⟩⟩,⟨k,hk⟩⟩ := hf
  refine fun x hx => ⟨s,hs,hx.1,fun v hv => ?_⟩
  rcases hx.2 _ hv with rfl|rfl|rfl
  · exact ⟨i,congrArg e hi⟩
  · exact ⟨j,congrArg e hj⟩
  · exact ⟨k,congrArg e hk⟩

theorem addition (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,c,d}) :
    realization e E = realization e D ∪ cell {e a,e b,e c,e d} := by
  have H : Set.range (e ∘ t) = {e a,e b,e c,e d} := by
    rw [Set.range_comp,hr];simp only [Set.image_insert_eq,Set.image_singleton]
  ext x
  constructor
  · rintro ⟨s,hs,hx⟩
    rw [hb,Finset.mem_insert] at hs
    rcases hs with rfl|hs
    · exact .inr (H ▸ hx)
    exact .inl ⟨s,hs,hx⟩
  · rintro (⟨s,hs,hx⟩|hx)
    · exact ⟨s,by rw [hb];exact Finset.mem_insert_of_mem hs,hx⟩
    exact ⟨t,by rw [hb];simp,by rw [H];exact hx⟩

theorem coord_mem {s : Tet V} {x : Point} (hx : x ∈ cell (Set.range (e ∘ s))) {v : V}
    (hne : x (e v) ≠ 0) : v ∈ Set.range s := by
  obtain ⟨i,hi⟩ := hx.2 _ hne
  exact ⟨i,e.injective hi⟩

theorem contractible (h : Shellable D) : ContractibleSpace ↥(realization e D) := by
  induction h with
  | @single D t hb =>
    have H : realization e D = cell (Set.range (e ∘ t)) := by ext; simp [realization,hb]
    rw [H]
    have ne := e.injective.ne ((D.simple t (by simp [hb])).ne (by decide : (0:Fin 4) ≠ 1))
    exact (convex_cell _).contractibleSpace ⟨_,(foot_mem (S := Set.range (e ∘ t))
      ⟨0,rfl⟩ ⟨1,rfl⟩ ne).1⟩
  | @cap D E t a b c d _ hf fresh hb hr ih =>
    obtain ⟨ab,ac,bc,s,hs,⟨ha,hb'⟩,hc⟩ := hf.1
    have nd (x : V) (hx : x ∈ Set.range s) : e x ≠ e d :=
      e.injective.ne (fun eq => fresh _ hs (eq ▸ hx))
    rw [addition e hb hr]
    apply attach false ih (e.injective.ne ab) (e.injective.ne ac) (nd _ ha)
      (e.injective.ne bc) (nd _ hb') (nd _ hc) (face_in e hf.1) (by simp)
    rintro x ⟨u,hu,hx⟩
    exact ⟨hx.1,by_contra fun h => fresh _ hu (coord_mem e hx h)⟩
  | @hinge D E t a b c d _ hc hd fresh hb hr _ ih =>
    obtain ⟨ab,ac,bc,s,hs,_,hsc⟩ := hc.1
    have cd : c ≠ d := fun he => fresh _ hs ⟨hsc,he ▸ hsc⟩
    rw [addition e hb hr]
    apply attach true ih (e.injective.ne ab) (e.injective.ne ac) (e.injective.ne hd.1.2.1)
      (e.injective.ne bc) (e.injective.ne hd.1.2.2.1) (e.injective.ne cd)
      (face_in e hc.1) (fun _ => face_in e hd.1)
    rintro x ⟨u,hu,hx⟩
    refine ⟨hx.1,?_⟩
    change min (x (e c)) (x (e d)) = 0
    by_cases h : x (e c) = 0
    · rw [h,min_eq_left (hx.1.1 _).1]
    have he : x (e d) = 0 := by_contra fun ne =>
      fresh _ hu ⟨coord_mem e hx h,coord_mem e hx ne⟩
    rw [he,min_eq_right (hx.1.1 _).1]

variable {U : Type} [Fintype U] {A : Flags.Pairing U} (s : Layers.Series A)

theorem solid_contractible (src : Stage A) : ContractibleSpace ↥(solid src) :=
  contractible src.code src.shell

def layerEquiv (n : ℕ) : ↥(layer s n) ≃ₜ ↥(solid (s.stage n)) where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,Set.mem_iUnion.mpr ⟨n,x.property⟩⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

theorem layer_contractible (n : ℕ) : ContractibleSpace ↥(layer s n) :=
  (layerEquiv s n).contractibleSpace_iff.mpr (solid_contractible _)

def exhaustion : Exhaustion ↥(K s) where
  K := layer s
  fills := fills s
  enters := interior_step s
  simply n := by
    haveI := layer_contractible s n
    change SimplyConnectedSpace ↥(layer s n)
    infer_instance

theorem simply_connected : SimplyConnectedSpace ↥(K s) := (exhaustion s).simply_connected

end CFMPA.Cover.Truncated
