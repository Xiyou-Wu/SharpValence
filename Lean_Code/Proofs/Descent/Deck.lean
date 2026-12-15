import Lean_Code.Proofs.Descent.Actual
import Lean_Code.MainTheorem

/-! R2, 1820 and 1848–1851. Extend the action on the marked normals
to the whole Lorentz space, and identify every point of the lifted
pieces. Also record the development of the canonical orientation cover
on the very same lengths as the base solution. -/
noncomputable section
namespace CFMPA.Descent.Deck
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Descent.Rigidity
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing

variable {W J : Type} {n : W → V4} {t : J → Tile n} {p : Equiv.Perm J} {q : Equiv.Perm W}

theorem gram_eq (labels : ∀ j i, (t (p j)).label i = q ((t j).label i))
    (pres : ∀ i j, lorentz (n (q i)) (n (q j)) = lorentz (n i) (n j))
    (j : J) : (t (p j)).A = (t j).A := by
  have he : (t (p j)).A.g = (t j).A.g := by
    funext a b
    rw [← Tile.product,← Tile.product,labels,labels,pres]
  generalize (t (p j)).A = B at *
  generalize (t j).A = A at *
  cases A
  cases B
  cases he
  rfl

theorem extension (root : J) (ha : ∀ j, Ordinary (t j).A)
    (labels : ∀ j i, (t (p j)).label i = q ((t j).label i))
    (pres : ∀ i j, lorentz (n (q i)) (n (q j)) = lorentz (n i) (n j)) :
    ∃ L : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (L x) (L y) = lorentz x y) ∧
      (∀ i, L (n i) = n (q i)) ∧ ∀ j x, L ((t j).F x) = (t (p j)).F x := by
  let L := ((t root).coord (ha root)).trans ((t (p root)).basis (ha (p root)))
  have lp (x) : L ((t root).F x) = (t (p root)).F x := by
    change (t (p root)).F (((t root).basis (ha root)).symm ((t root).basis (ha root) x)) = _
    rw [LinearEquiv.symm_apply_apply]
  have iso (x y) : lorentz (L x) (L y) = lorentz x y := by
    obtain ⟨x,hx⟩ := ((t root).basis (ha root)).surjective x
    obtain ⟨y,hy⟩ := ((t root).basis (ha root)).surjective y
    change (t root).F x = _ at hx
    change (t root).F y = _ at hy
    rw [← hx,← hy,lp,lp,Tile.gram,Tile.gram,gram_eq labels pres]
  have col (i) : L (n ((t root).label i)) = n (q ((t root).label i)) := by
    rw [← labels,(t root).col,(t (p root)).col,lp]
  have all (i) : L (n i) = n (q i) := by
    apply lorentz_ext
    intro z
    obtain ⟨x,hx⟩ := ((t (p root)).basis (ha (p root))).surjective z.val
    change (t (p root)).F x = _ at hx
    let B (v : V4) : V4 →ₗ[ℝ] ℝ := {
      toFun := fun u => lorentz u v
      map_add' := fun _ _ => lorentz_add _ _ _
      map_smul' := fun _ _ => lorentz_scale _ _ _ }
    rw [← hx,lorentz_swap,lorentz_swap (n _),Tile.expansion]
    change B (L (n i)) _ = B (n (q i)) _
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,map_smul,labels]
    apply congrArg
    change lorentz _ _ = lorentz _ _
    rw [pres,← col,iso]
  refine ⟨L,iso,all,?_⟩
  intro j x
  rw [Tile.expansion,Tile.expansion,map_sum]
  simp only [map_smul,all,labels]

theorem points (root : J) (ha : ∀ j, Ordinary (t j).A)
    (labels : ∀ j i, (t (p j)).label i = q ((t j).label i))
    (pres : ∀ i j, lorentz (n (q i)) (n (q j)) = lorentz (n i) (n j))
    (hn : WallNormals n) :
    ∃ L : V4 ≃ₗ[ℝ] V4, (∀ x y, lorentz (L x) (L y) = lorentz x y) ∧
      (∀ i, L (n i) = n (q i)) ∧
      ∀ j (x : Piece (t j).A) (y : Piece (t (p j)).A),
        x.val = y.val → L ((t j).point hn x).val = ((t (p j)).point hn y).val := by
  obtain ⟨L,iso,all,agree⟩ := extension root ha labels pres
  refine ⟨L,iso,all,?_⟩
  intro j x y e
  change L ((t j).F (Realization.normalize (t j).A x.val)) =
    (t (p j)).F (Realization.normalize (t (p j)).A y.val)
  rw [agree,← e,gram_eq labels pres]

variable {T : Type} [Fintype T] [Nonempty T] (P : Pairing T)

/-- No orientability assumed downstairs. This is a wall model for
the lifted components upstairs, not a second choice of lengths. -/
theorem lifted_model (h : Review.NoReturn P) (d : Seven P) :
    ∃ L, Geometry P L ∧ (∀ K, Equations P K → K = L) ∧
      ∃ (Q : Flags.Pairing (T × ℤˣ)) (r : Relabel (Cover.Q P) (Glue.pairing Q)),
        ∀ b, Nonempty (Members Q b) → Actual.Develops r (L ∘ Cover.proj P) b := by
  obtain ⟨L,g,u⟩ := CFMPA.main P h d
  obtain ⟨Q,σ,he⟩ := Cover.orientable P
  let r : Relabel (Cover.Q P) (Glue.pairing Q) := ⟨σ,he⟩
  obtain ⟨K,gK,dev⟩ := Actual.actual r (Cover.seven P d)
  have noflip := Cover.noFlip_of_coherent P ((Review.noReturn_iff_coherent P).mp h)
  have eq : K = L ∘ Cover.proj P := by
    apply (CFMPA.rigidity _ gK _).symm
    obtain ⟨hl,cl,_⟩ := g
    exact ⟨fun e => hl _,(((projection P noflip).closed_iff (X := Real.cosh ∘ L)).mpr cl).turns⟩
  rw [eq] at dev
  exact ⟨L,g,u,Q,r,dev⟩

end CFMPA.Descent.Deck
