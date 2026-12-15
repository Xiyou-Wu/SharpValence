import Lean_Code.Foundations.Flow.SingleFront

/-! Single-star front. The abstract link is indexed by W. The two
    incident faces at a spoke are read at the current and preceding
    link positions on the same side of the axis. This enforces the
    two-source rule even if several spokes are frozen or omitted. -/
namespace CFMP7.Flow.Spokes
open Ball CFMP7.Combinatorics.Layer
noncomputable section

variable {V W : Type} {D : Ball.Complex V} {x y : V} {a : Fin 7 → V}
  {A : Finset I} {d : I → Fin 4 → V} {pos : Fin 7 → W} {prev : W → W}

abbrev Label (W : Type) := Vert W (W × Fin 2) (fun _ : I => 2)

def label (pos : Fin 7 → W) (prev : W → W) (i : I) (k : Fin 4) : Label W :=
  ![pt _ i 0,pt _ i 1,tip _ (pos i.1,i.2),tip _ (prev (pos i.1),i.2)] k

theorem label_new (i : I) (k : Fin 4) (w : W) :
    label pos prev i k ≠ CFMP7.Combinatorics.Layer.old (fun _ : I => 2) w := by
  fin_cases k <;> simp [label,pt,tip,CFMP7.Combinatorics.Layer.old]

theorem label_inj (hp : Function.Injective pos) (ht : Function.Injective prev)
    (k : Fin 4) : Function.Injective (fun i => label pos prev i k) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  fin_cases k <;> simpa [label,pt,tip,ht.eq_iff,hp.eq_iff] using he

theorem overlap {i j : I} {k l : Fin 4}
    (hne : (i,k) ≠ (j,l)) (he : label pos prev i k = label pos prev j l) :
    (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) ∨ (k = l ∧ (k = 2 ∨ k = 3)) := by
  fin_cases k <;> fin_cases l <;> simp_all [label,pt,tip]

theorem overlap_only (hp : Function.Injective pos) (ht : Function.Injective prev)
    {i j : I} {k l : Fin 4}
    (hne : (i,k) ≠ (j,l)) (he : label pos prev i k = label pos prev j l) :
    (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 2) := by
  rcases overlap hne he with h|h|⟨rfl,_⟩
  · exact .inl h
  · exact .inr h
  · exact (hne (congrArg (fun z => (z,k)) (label_inj hp ht k he))).elim

/-- Only selected marks and the destinations of active spokes need
    labels. No entire abstract layer is postulated inside D. -/
structure Reading (W : Type) (a : Fin 7 → V) (A : Finset I) (d : I → Fin 4 → V) where
  pos : Fin 7 → W
  prev : W → W
  mark : Function.Injective pos
  order : Function.Injective prev
  name : V → Label W
  starts : ∀ j, name (a j) = CFMP7.Combinatorics.Layer.old _ (pos j)
  landing : ∀ i ∈ A, ∀ k, name (d i k) = label pos prev i k

variable (r : Reading W a A d)

include r in
theorem Reading.distinct : Function.Injective a := by
  intro i j he
  have hh := congrArg r.name he
  simpa [r.starts,CFMP7.Combinatorics.Layer.old,r.mark.eq_iff] using hh

include r in
theorem Reading.layout
    (fixed : ∀ i ∉ A, rim D (left x a i) (right y a i))
    (split : ∀ i ∈ A, inner D (left x a i) (right y a i) ∧
      ∀ k, face D (left x a i) (right y a i) (d i k)) :
    Layout D x y a A d := by
  refine ⟨fixed,split,?_,?_⟩
  · intro i hi k j he
    have hh := congrArg r.name he
    rw [r.landing i hi,r.starts] at hh
    exact label_new i k _ hh
  intro i hi j hj k l hn he
  have eq := congrArg r.name he
  rw [r.landing i hi,r.landing j hj] at eq
  have h := overlap_only r.mark r.order hn eq
  refine ⟨h.imp And.left And.left,?_⟩
  intro u hu m hm
  by_cases hh : (u,m) = (i,k)
  · exact .inl hh
  have eq' := congrArg r.name hm
  rw [r.landing u hu,r.landing i hi] at eq'
  have h' := overlap_only r.mark r.order hh eq'
  have em : m = l := by
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rcases h' with ⟨h3,h4⟩|⟨h3,h4⟩ <;> omega
  subst m
  exact .inr (congrArg (fun z => (z,l)) (label_inj r.mark r.order l (eq'.trans eq)))

include r in
theorem Reading.routes [DecidableEq V]
    (fixed : ∀ i ∉ A, rim D (left x a i) (right y a i))
    (split : ∀ i ∈ A, inner D (left x a i) (right y a i) ∧
      ∀ k, face D (left x a i) (right y a i) (d i k))
    (hc : closes D x y a A d) : SingleRoutes D x y :=
  (r.layout fixed split).routes r.distinct hc

end
end CFMP7.Flow.Spokes
