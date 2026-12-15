import Lean_Code.Proofs.Local.Lifting
import Lean_Code.Proofs.Cover.Sheets

/-! R2 §12. Actual lifted charts. Any two sheets with the same base
tetrahedron and common point at the same local coordinates agree. -/
noncomputable section
namespace CFMPA.Family.Lift
open CFMP7 CFMP7.Spec CFMP7.Realization CFMP7.Kernel
open CFMP7.Combinatorics CFMP7.Combinatorics.Component CFMP7.Combinatorics.Growing
open CFMPA.Descent.Actual
local notation "Model" => CFMPA.Cover.Charts.Model
variable {T : Type} {P : Pairing T} {Q : Flags.Pairing T}
  (r : Relabel P (Glue.pairing Q)) {b : T}

def tag (j : Members Q b) (i k : Idx) :=
  Flags.edge (restricted Q) (Flags.mark (j.val, Glue.index
    (r.σ (base j) i) (r.σ (base j) k)))

theorem tag_cross (j : Members Q b) (f i k : Idx) (hi : i ≠ f) (hk : k ≠ f) (ne : i ≠ k) :
    tag r j i k = tag r (next r j f) (P.label (base j) f i) (P.label (base j) f k) := by
  unfold tag
  rw [transport,transport]
  exact (Glue.edgeMap (Flags.edge_connected (restricted Q))).across j.val
    (r.σ (base j) f) (r.σ (base j) i) (r.σ (base j) k)
    ((r.σ (base j)).injective.ne hi) ((r.σ (base j)).injective.ne hk)
    ((r.σ (base j)).injective.ne ne)

def PairAt (x : Vec) (i k : Idx) := i ≠ k ∧ ∀ l, x l ≠ 0 ↔ l = i ∨ l = k

theorem pair_at {x : Model} {i k : Idx} (hi : x.val i = 0) (hk : x.val k = 0) (ne : i ≠ k) :
    ∃ a b, PairAt x.val a b := by
  have K : ∀ i k : Idx, i ≠ k → ∃ a b : Idx, a ≠ b ∧ ∀ l, l = i ∨ l = k ∨ l = a ∨ l = b :=
    by decide
  obtain ⟨a,d,had,H⟩ := K i k ne
  have h (u : Idx) : (∀ l, l = u ∨ x.val l = 0) → False := by
    intro g
    have hu := Finset.sum_eq_single_of_mem u (Finset.mem_univ _)
      (fun l _ hl => (g l).resolve_left hl)
    have hx := (standard_block _).mp x.property
    linarith [hx.2.1,hx.2.2 u]
  have xnz (l) (hl : x.val l ≠ 0) : l = a ∨ l = d := by
    rcases H l with rfl|rfl|ha
    · contradiction
    · contradiction
    · exact ha
  refine ⟨a,d,had,fun l => ⟨xnz l,?_⟩⟩
  rintro (rfl|rfl) h0
  · exact h d (fun m => or_iff_not_imp_left.mpr fun ne' =>
      by_contra fun hm => hm (((xnz m hm).resolve_right ne') ▸ h0))
  · exact h a (fun m => or_iff_not_imp_left.mpr fun ne' =>
      by_contra fun hm => hm (((xnz m hm).resolve_left ne') ▸ h0))

local notation "B" => CFMPA.Cover.Charts.base
theorem tag_eq (j k : Members Q b) (x : Model) (i l : Idx) (hp : PairAt x.val i l)
    (e : B (lifted r b) j x = B (lifted r b) k x) : tag r j i l = tag r k i l := by
  have H : ∃ a d, PairAt x.val a d ∧ tag r j i l = tag r k a d := by
    refine seam_property (standard_compatible (lifted r b))
      (fun s => ∃ a d, PairAt s.2.val a d ∧ tag r j i l = tag r s.1 a d)
      ?_ e ⟨i,l,hp,rfl⟩
    intro s u h
    cases h with
    | face t f z =>
      rintro ⟨a,d,⟨had,ha⟩,eq⟩
      change ∀ q, z.val q ≠ 0 ↔ q = a ∨ q = d at ha
      have af : a ≠ f := fun ea => (ha f).mpr (.inl ea.symm) z.property.2
      have df : d ≠ f := fun ed => (ha f).mpr (.inr ed.symm) z.property.2
      let g := P.label (base t) f
      refine ⟨g a,g d,⟨g.injective.ne had,?_⟩,eq.trans (tag_cross r t f a d af df had)⟩
      intro q
      obtain ⟨q,rfl⟩ := g.surjective q
      change Realization.move g z.val (g q) ≠ 0 ↔ _
      rw [move_at,ha,g.injective.eq_iff,g.injective.eq_iff]
  obtain ⟨a,d,⟨had,ha⟩,eq⟩ := H
  have h₁ := (hp.2 a).mp ((ha a).mpr (.inl rfl))
  have h₂ := (hp.2 d).mp ((ha d).mpr (.inr rfl))
  rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> try contradiction
  · exact eq
  · rw [eq,tag,tag,Glue.index_symm]

theorem unique [Fintype T] (j k : Members Q b) (x : Model) (h : base j = base k)
    (e : B (lifted r b) j x = B (lifted r b) k x) : j = k := by
  let c := standard_compatible (lifted r b)
  by_cases hx : Realization.regular (G := fun _ : Members Q b => standard) ⟨j,x⟩
  · rcases (regular_fiber c hx).mp e with e'|se
    · exact congrArg Sigma.fst e'
    · have he : ∀ a d, Seam c a d → a.2.val = d.2.val → base a.1 = base d.1 →
          Realization.regular a → False := by
        intro a d hs
        cases hs with
        | face t i y =>
          intro eq hb hr
          have E : y.val = Realization.move (P.label (base t) i) y.val := eq
          have F : y.val (P.label (base t) i i) = 0 := by
            exact (congrFun E _).trans ((move_at _ _ _).trans y.property.2)
          have G : base t = base (next r t i) := hb
          rw [next_base] at G
          exact (P.free (base t) i).elim (fun ne => ne G.symm)
            (fun ne => ne (hr _ _ F y.property.2))
      exact (he _ _ se rfl h hx).elim
  · change ¬ ∀ i l, x.val i = 0 → x.val l = 0 → i = l at hx
    push Not at hx
    obtain ⟨i,l,hi,hl,ne⟩ := hx
    obtain ⟨a,d,had⟩ := pair_at hi hl ne
    have H := tag_eq r j k x a d had e
    unfold tag at H
    rw [h] at H
    have K := (Component.mark Q).lift_unique (unbranched Q) H (congrArg (fun u => Flags.mark (u,Glue.index (r.σ (base k) a) (r.σ (base k) d))) h)
    apply Subtype.ext
    exact congrArg (fun z : Flags.Flag (Sheet Q) => z.1.1) K

end CFMPA.Family.Lift
