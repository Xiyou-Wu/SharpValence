import Lean_Code.Foundations.Winding.SphereOrder

/-! R2. Peeling a free edge of a triangular face preserves connectivity,
since the two other sides give a replacement path. -/
namespace CFMP7.Winding.Radii
open Finset
open scoped Classical
noncomputable section

variable {V : Type} {S T : Finset V} {E : Finset (V × V)} {a b c : V}

def ConnectedOn (S : Finset V) (E : Finset (V × V)) :=
  ∀ P : V → Prop, (∀ x y, (x,y) ∈ E → (P x ↔ P y)) →
    ∀ x ∈ S, ∀ y ∈ S, P x → P y

def lose (E : Finset (V × V)) (a b : V) := E.erase (a,b) |>.erase (b,a)

theorem lose_card (hab : (a,b) ∈ E) (hba : (b,a) ∈ E) (hne : a ≠ b) :
    (lose E a b).card + 2 = E.card := by
  have he : (b,a) ∈ E.erase (a,b) := mem_erase.mpr ⟨by simp [hne.symm],hba⟩
  have h1 := card_erase_add_one hab
  have h2 := card_erase_add_one he
  unfold lose
  omega

structure GraphOn (S : Finset V) (E : Finset (V × V)) : Prop where
  ends : ∀ a b, (a,b) ∈ E → a ∈ S ∧ b ∈ S
  swap : ∀ a b, (a,b) ∈ E → (b,a) ∈ E
  conn : ConnectedOn S E

theorem GraphOn.lose (h : GraphOn S E) (hac : (a,c) ∈ E) (hcb : (c,b) ∈ E)
    (h1 : a ≠ c) (h2 : b ≠ c) : GraphOn S (lose E a b) := by
  refine ⟨?_,?_,?_⟩
  · intro x y he
    exact h.ends _ _ (mem_erase.mp (mem_erase.mp he).2).2
  · intro x y he
    simp only [Radii.lose,mem_erase,ne_eq,Prod.mk.injEq] at he ⊢
    exact ⟨by tauto,by tauto,h.swap _ _ he.2.2⟩
  intro P hp
  have he : P a ↔ P b := (hp a c (by simp [Radii.lose,hac,h1.symm,h2.symm])).trans
    (hp c b (by simp [Radii.lose,hcb,h1.symm,h2.symm]))
  refine h.conn P (fun x y hxy => ?_)
  by_cases hx : (x,y) = (a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    exact he
  by_cases hy : (x,y) = (b,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hy
    exact he.symm
  exact hp _ _ (mem_erase.mpr ⟨hy,mem_erase.mpr ⟨hx,hxy⟩⟩)

private def outside (E : Finset (V × V)) (T : Finset V) :=
  E.filter fun e => e.1 ∉ T ∨ e.2 ∉ T

theorem GraphOn.grow (h : GraphOn S E) (T : Finset V) (ht : T ⊆ S) (hn : T.Nonempty) :
    2*S.card ≤ (outside E T).card + 2*T.card := by
  suffices ∀ n, ∀ U ⊆ S, U.Nonempty → S.card ≤ n+U.card →
      2*S.card ≤ (outside E U).card + 2*U.card from this S.card T ht hn (by omega)
  intro n
  induction n with
  | zero =>
    intro U _ _ h
    omega
  | succ n ih =>
    intro U hu hn hcard
    by_cases he : S ⊆ U
    · have := card_le_card he
      omega
    obtain ⟨a,ha⟩ := hn
    obtain ⟨b,hb,hb'⟩ := not_subset.mp he
    obtain ⟨i,j,hij,hi,hj⟩ : ∃ i j, (i,j) ∈ E ∧ i ∈ U ∧ j ∉ U := by
      by_contra! hno
      exact hb' (h.conn (fun x => x ∈ U) (fun x y hxy =>
        ⟨hno x y hxy,hno y x (h.swap _ _ hxy)⟩) a (hu ha) b hb ha)
    have hne : i ≠ j := by rintro rfl; contradiction
    have hu' := insert_subset ((h.ends i j hij).2) hu
    have hcard' := card_insert_of_notMem hj
    have he1 : (i,j) ∈ outside E U := mem_filter.mpr ⟨hij,Or.inr hj⟩
    have he2 : (j,i) ∈ outside E U := mem_filter.mpr ⟨h.swap _ _ hij,Or.inl hj⟩
    have hle : outside E (insert j U) ⊆ Radii.lose (outside E U) i j := by
      rintro ⟨x,y⟩ hxy
      simp only [outside,Radii.lose,mem_erase,mem_filter,mem_insert,ne_eq,Prod.mk.injEq] at hxy ⊢
      grind
    have hle' := card_le_card hle
    have hl := lose_card he1 he2 hne
    specialize ih _ hu' (insert_nonempty _ _) (by omega)
    omega

theorem GraphOn.card (h : GraphOn S E) (hs : S.Nonempty) :
    2*S.card ≤ E.card + 2 := by
  obtain ⟨i,hi⟩ := hs
  have h1 := h.grow {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  have h2 : (outside E {i}).card ≤ E.card := card_filter_le _ _
  rw [card_singleton] at h1
  omega

end
end CFMP7.Winding.Radii
