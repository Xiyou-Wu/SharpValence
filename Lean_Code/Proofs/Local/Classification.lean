import Lean_Code.Proofs.Local.WordSpace

/-! R2 §12. Actual isometry classification and isometry group of the
intrinsically metrized word spaces. -/
noncomputable section
namespace CFMPA.Kojima.WordSpace
open CFMP7 CFMP7.Spec CFMP7.Realization CFMPA.Descent CFMPA.Family
variable {n : ℕ} [NeZero n] {w v u : Word n}
variable {M : WordSpace w} {N : WordSpace v} {O : WordSpace u}

def Acts (M : WordSpace w) (N : WordSpace v) (F : Family.Iso w v)
    (f : M.Space → N.Space) : Prop :=
  ∀ t (x : Piece (M.A t)), ∃ y : Piece (N.A (F.f t)), y.val = x.val ∧
    f (M.includePiece t x) = N.includePiece (F.f t) y

variable {F : Family.Iso w v} {G : Family.Iso v u}
    {f : M.Space → N.Space} {g : N.Space → O.Space}

theorem Acts.comp (hg : Acts N O G g) (hf : Acts M N F f) :
    Acts M O (G.comp F) (g ∘ f) := by
  intro t x
  obtain ⟨y,hy,he⟩ := hf t x
  obtain ⟨z,hz,hf⟩ := hg _ y
  exact ⟨z,hz.trans hy,(congrArg g he).trans hf⟩

theorem Acts.eq {g : M.Space → N.Space} (hf : Acts M N F f) (hg : Acts M N F g) : f = g := by
  funext x
  obtain ⟨t,z,rfl⟩ := M.include_onto x
  obtain ⟨y,hy,he⟩ := hf t z
  obtain ⟨y',hy',he'⟩ := hg t z
  rw [he,he',show y = y' from Subtype.ext (hy.trans hy'.symm)]

theorem Acts.inverse {g : N.Space → M.Space} (hf : Acts M N F f)
    (hg : Acts N M F.symm g) : Function.LeftInverse g f := by
  intro x
  obtain ⟨t,z,rfl⟩ := M.include_onto x
  obtain ⟨y,hy,he⟩ := hf t z
  obtain ⟨r,hr,hg⟩ := hg _ y
  rw [he,hg]
  have eq : F.symm.f (F.f t) = t := F.f.symm_apply_apply _
  have aux : ∀ {a b : Tet n} (u : Piece (M.A a)) (v : Piece (M.A b)),
      a = b → u.val = v.val → M.includePiece a u = M.includePiece b v := by
    rintro a b u v rfl e; rw [show u = v from Subtype.ext e]
  exact aux _ _ eq (hr.trans hy)

theorem Acts.unique (hn : 2 ≤ n) {F' : Family.Iso w v}
    (hf : Acts M N F f) (hg : Acts M N F' f) : F = F' := by
  have hh (t) : F.f t = F'.f t := by
    obtain ⟨y,hy,he⟩ := hf t (center _)
    obtain ⟨z,hz,hg'⟩ := hg t (center _)
    rw [show y = center _ from Subtype.ext hy] at he
    exact center_unique N.c _ _ z (he.symm.trans hg')
  apply Family.Iso.ext
  · exact Equiv.ext hh
  · funext t
    exact (F.image hn t.1 t.2).2.trans (F'.image hn t.1 t.2).2.symm

theorem Acts.piece_metric (hn : 2 ≤ n) (hf : Acts M N F f) :
    Marking.PieceMetric (fun t => f ∘ M.includePiece t) := by
  intro t x
  let send (x : Piece (M.A t)) : Piece (N.A (F.f t)) :=
    ⟨x.val,by rw [← M.gram N hn F]; exact x.property⟩
  have H (u) : f (M.includePiece t u) = N.includePiece (F.f t) (send u) := by
    obtain ⟨y,hy,he⟩ := hf t u
    exact he.trans (congrArg _ (Subtype.ext hy))
  have hc : Continuous send := continuous_subtype_val.subtype_mk _
  filter_upwards [(hc.tendsto x).eventually (N.include_metric (F.f t) (send x))] with y hy
  simp only [Function.comp_apply,H]
  exact hy.trans (congrArg (fun A => distCosh A x.val y.val) (M.gram N hn F t).symm)

variable (M N)

theorem realizes (hn : 2 ≤ n) (F : Family.Iso w v) :
    ∃ f : M.Space ≃ᵢ N.Space, Acts M N F f := by
  obtain ⟨f,cf,hf⟩ := M.push_exists N hn F
  obtain ⟨g,cg,hg⟩ := N.push_exists M hn F.symm
  change Acts M N F f at hf
  change Acts N M F.symm g at hg
  have hfg : Function.LeftInverse f g := by
    apply hg.inverse
    have eq : F.symm.symm = F := by
      apply Family.Iso.ext
      · rfl
      · funext t
        exact (F.symm.symm.image hn t.1 t.2).2.trans (F.image hn t.1 t.2).2.symm
    rw [eq]
    exact hf
  let e : M.Space ≃ₜ N.Space := ⟨⟨f,g,hf.inverse hg,hfg⟩,cf,cg⟩
  exact ⟨⟨e.toEquiv,Marking.piece_isometry M.include_cont M.include_onto e
    M.include_metric (hf.piece_metric hn) M.intrinsic N.intrinsic⟩,hf⟩

def realize (hn : 2 ≤ n) (F : Family.Iso w v) : M.Space ≃ᵢ N.Space := (M.realizes N hn F).choose

theorem realize_acts (hn : 2 ≤ n) (F : Family.Iso w v) :
    Acts M N F (M.realize N hn F) := (M.realizes N hn F).choose_spec

theorem realize_bijective (hn : 2 ≤ n) : Function.Bijective (M.realize N hn) := by
  constructor
  · intro F G e
    have h := M.realize_acts N hn F
    rw [e] at h
    exact h.unique hn (M.realize_acts N hn G)
  · intro f
    obtain ⟨F,hF⟩ := M.extract N hn f
    exact ⟨F,IsometryEquiv.ext (congrFun ((M.realize_acts N hn F).eq hF))⟩

def equivalent (hn : 2 ≤ n) : (M.Space ≃ᵢ N.Space) ≃ {k // Shift w v k} :=
  (Equiv.ofBijective _ (M.realize_bijective N hn)).symm.trans (rotationEquiv hn w v)

theorem isometry_iff (hn : 2 ≤ n) : Nonempty (M.Space ≃ᵢ N.Space) ↔ ∃ k, Shift w v k :=
  (M.equivalent N hn).nonempty_congr.trans nonempty_subtype

def automorphisms (hn : 2 ≤ n) : (M.Space ≃ᵢ M.Space) ≃* Family.Iso w w := by
  let F : Family.Iso w w →* (M.Space ≃ᵢ M.Space) := {
    toFun := M.realize M hn
    map_one' := by
      apply IsometryEquiv.ext
      exact congrFun ((M.realize_acts M hn 1).eq (g := id) (fun _ x => ⟨x,rfl,rfl⟩))
    map_mul' := by
      intro A B
      apply IsometryEquiv.ext
      exact congrFun ((M.realize_acts M hn (A*B)).eq
        ((M.realize_acts M hn A).comp (M.realize_acts M hn B))) }
  exact (MulEquiv.ofBijective F (M.realize_bijective M hn)).symm

def isometryGroup (hn : 2 ≤ n) {j : ℕ} (a : Weighted n j) (M : WordSpace a.val) :
    (M.Space ≃ᵢ M.Space) ≃* Multiplicative ↥(AddAction.stabilizer (ZMod n) a) :=
  (M.automorphisms hn).trans (Family.Iso.autEquiv hn a)

end CFMPA.Kojima.WordSpace
