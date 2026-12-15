import Lean_Code.Proofs.Cover.Projection

/-! R2 Proposition 3.1, the untruncated growth and incidence assertions.
The initial block and edge are freely specified in the input numbering.
Each layer retains a concrete collar, not just a numerical bound. -/
noncomputable section
namespace CFMPA.Cover.Layers
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.Component
open CFMP7.Combinatorics.StepTower CFMP7.Realization CFMP7.Spec Filter
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {P : Pairing T} {A : Flags.Pairing (T × ℤˣ)}
  (r : Relabel (Q P) (Glue.pairing A))

inductive Reach (P : Pairing T) (t : T) : T → Prop
  | start : Reach P t t
  | cross {u} (h : Reach P t u) (i : Idx) : Reach P t (P.mate u i)

include r in
theorem every_model (s : Series A) (c : (s.stage 0).Cell) {t : T}
    (path : Reach P (tet c).1 t) :
    ∀ᶠ n in atTop, ∃ d : (s.stage n).Cell, (tet d).1 = t := by
  suffices ∃ m, ∃ b : (s.stage m).Cell, (tet b).1 = t by
    obtain ⟨m,b,he⟩ := this
    filter_upwards [eventually_ge_atTop m] with n hn
    obtain ⟨d,hd⟩ := s.mono hn (show (s.stage m).tag b ∈ (s.stage m).seen from ⟨b,rfl⟩)
    exact ⟨d,(congrArg (fun z => ((Component.mark A).label z).1) hd).trans he⟩
  induction path with
  | start => exact ⟨0,c,rfl⟩
  | cross _ i ih =>
    obtain ⟨m,b,rfl⟩ := ih
    obtain ⟨d,_,he,_⟩ := mate_exists r (s.next m).toLink b i
    exact ⟨m+1,d,he ▸ rfl⟩

theorem grow_at (hf : NoFlip P) (h7 : Seven P) (t : T) (j k : Idx) (jk : j ≠ k) :
    ∃ (s : Series A) (c : (s.stage 0).Cell), tet c = (t,1) ∧
      SeedStar.Single (s.stage 0).ball (vert r c j) (vert r c k) ∧
      (s.stage 0).ball.blocks.card = degree P (read P (t,Glue.index j k)) := by
  obtain ⟨sheet,hs⟩ := Component.onto A (t,1)
  have ne := (r.σ (t,1)).injective.ne jk
  obtain ⟨first,z,tag,straight,star⟩ := SeedStar.single (seven P h7) r sheet ne
  let large := high (seven P h7) r
  let stage : ℕ → Stage A := Nat.rec first (fun _ x => (generation large x).choose)
  let s : Series A := ⟨stage,fun n => Classical.choice (generation large (stage n)).choose_spec⟩
  have lab : tet z = (t,1) := (congrArg (Component.mark A).label tag).trans hs
  have H : SeedStar.Single first.ball (vert r z j) (vert r z k) := by
    rw [vert,vert,lab,straight]
    exact star
  refine ⟨s,z,lab,H,?_⟩
  exact H.card.trans ((valence_base r hf z jk H.axis).trans (by rw [lab]))

theorem grow {P : Pairing T} (hf : NoFlip P) (h7 : Seven P) (t : T) (j k : Idx) (jk : j ≠ k) :
    ∃ (A : Flags.Pairing (T × ℤˣ)) (r : Relabel (Q P) (Glue.pairing A))
      (s : Series A) (c : (s.stage 0).Cell), tet c = (t,1) ∧
      SeedStar.Single (s.stage 0).ball (vert r c j) (vert r c k) ∧
      (s.stage 0).ball.blocks.card = degree P (read P (t,Glue.index j k)) ∧
      (∀ n, Nonempty (↥(body (s.stage n).ball) ≃ₜ ↥(Metric.closedBall (0 : V3) 1)) ∧
        (∀ x, ∃ y z, outer (s.stage n).ball x y z) ∧
        ∀ x y, rim (s.stage n).ball x y → valence (s.stage n).ball x y ≤ 3) ∧
      (∀ n, Function.Injective (s.stage n).tag) ∧
      (∀ u, Reach P t u → ∀ᶠ n in atTop, ∃ d : (s.stage n).Cell, (tet d).1 = u) ∧
      (∀ n (b : (s.stage n).Cell) (i : Idx),
        ∃ d : (s.stage (n+1)).Cell, (s.next n).toLink.lift b ≠ d ∧
          (tet d).1 = P.mate (tet b).1 i ∧
          ∀ l, l ≠ i → (s.next n).inc (vert r b l) = vert r d (P.label (tet b).1 i l)) ∧
      (∀ n (b : (s.stage n).Cell) (l m : Idx), l ≠ m →
        valence (s.stage (n+1)).ball ((s.next n).inc (vert r b l)) ((s.next n).inc (vert r b m)) =
          degree P (read P ((tet b).1,Glue.index l m))) := by
  obtain ⟨A,σ,hσ⟩ := orientable P
  let r : Relabel (Q P) (Glue.pairing A) := ⟨σ,hσ⟩
  obtain ⟨s,c,lab,star,count⟩ := grow_at r hf h7 t j k jk
  refine ⟨A,r,s,c,lab,star,count,fun n => ball_front _,s.tag_injective,?_,?_,
    fun n b _ _ ne => after_one r hf (s.next n).toLink b ne⟩
  · intro u hu
    exact every_model r s c (by rw [lab];exact hu)
  · intro n b i
    obtain ⟨d,ne,he,vs⟩ := mate_exists r (s.next n).toLink b i
    exact ⟨d,ne,congrArg Prod.fst he,vs⟩

end CFMPA.Cover.Layers
