import Lean_Code.Foundations.Geometry.DevelopFaith
import Lean_Code.Foundations.Geometry.DevelopTiles

noncomputable section
namespace CFMP7.Combinatorics.Growing
open Flags Assembly Component Filter Frame.Develop
open Realization (Idx)
open scoped Classical Topology

variable {T : Type} [Fintype T] {P : Realization.Pairing T} {Q : Pairing T}
  {r : Relabel P (Glue.pairing Q)}
  (g : Growing r) {b : T} {l : E Q → ℝ}

def shape (hl : (canonical Q r).up.LimitData l) (j : Members Q b) : Realization.Gram where
  g i k := if i = k then 1 else -Limits.X l ((canonical Q r).up.slot j.val (Glue.index i k))
  diag i := by simp
  symm i k := by
    by_cases ne : i = k
    · subst k; rfl
    · rw [if_neg ne,if_neg (Ne.symm ne),Glue.index_symm]
  off i k ne := by rw [if_neg ne]; exact neg_lt_neg (hl.2.1 _)

theorem shape_edge (hl : (canonical Q r).up.LimitData l)
    (j : Members Q b) {i k : Idx} (ne : i ≠ k) :
    Realization.edge (shape hl j) i k = Limits.X l ((canonical Q r).up.slot j.val (Glue.index i k)) := by
  simp [Realization.edge,shape,ne]

theorem shape_slots (hl : (canonical Q r).up.LimitData l)
    (j : Members Q b) :
    Frame.slots (shape hl j) = Limits.X l ∘ (canonical Q r).up.slot j.val := by
  funext i
  fin_cases i
  · exact shape_edge hl j (by decide : (0:Idx) ≠ 1)
  · exact shape_edge hl j (by decide : (0:Idx) ≠ 2)
  · exact shape_edge hl j (by decide : (0:Idx) ≠ 3)
  · exact shape_edge hl j (by decide : (1:Idx) ≠ 2)
  · exact shape_edge hl j (by decide : (1:Idx) ≠ 3)
  · exact shape_edge hl j (by decide : (2:Idx) ≠ 3)

theorem shape_ordinary (hl : (canonical Q r).up.LimitData l) (j : Members Q b) :
    Realization.Ordinary (shape hl j) := by
  change 0 < Frame.Δ (Frame.slots (shape hl j))
  rw [shape_slots]
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3000) (hl.2.2.1 j.val)

theorem read_local (j : Members Q b) (i k : Idx) (ne : i ≠ k) :
    ∀ᶠ n in atTop, ∀ p,
      Limits.X (g.lengths n p) ((canonical Q r).up.slot j.val (Glue.index i k)) =
        Ball.X (p b).val (g.placed n j i) (g.placed n j k) := by
  let ρ := r.σ ((Component.mark Q).label j.val)
  filter_upwards [g.read_flag (Flags.mark (j.val,Glue.index (ρ i) (ρ k)))] with n hn p
  change Limits.X _ (edge _ (Flags.mark (j.val,(r.slot (_,Glue.index i k)).2))) = _
  rw [r.slot_index _ _ _ ne]
  have H := hn p
  change Limits.X _ _ = (g.w n (idx j.val)).value (p (idx j.val)) _ at H
  rw [j.property] at H
  exact H.trans ((g.w n b).value_index _ _ _ _ (ρ.injective.ne ne))

variable (p : ∀ n i, (g.w n i).l.Rep) {φ : ℕ → ℕ}

theorem read_limit (hl : (canonical Q r).up.LimitData l)
    (hφ : StrictMono φ) (hL : Tendsto ((fun n => g.lengths n (p n)) ∘ φ) atTop (𝓝 l))
    (j : Members Q b) (i k : Idx) (ne : i ≠ k) :
    Tendsto (fun n => Ball.X (p (φ n) b).val (g.representative (φ n) (label r j i))
      (g.representative (φ n) (label r j k))) atTop (𝓝 (Realization.edge (shape hl j) i k)) := by
  rw [shape_edge hl j ne]
  let e := (canonical Q r).up.slot j.val (Glue.index i k)
  have hc : Continuous (fun x => Limits.X x e) := by unfold Limits.X; fun_prop
  apply ((hc.tendsto l).comp hL).congr'
  filter_upwards [hφ.tendsto_atTop.eventually (g.representative_eq j i),
    hφ.tendsto_atTop.eventually (g.representative_eq j k),
    hφ.tendsto_atTop.eventually (g.read_local j i k ne)] with n h1 h2 h3
  rw [h1,h2]
  exact h3 _

def stages (b : T) (hl : (canonical Q r).up.LimitData l)
    (hφ : StrictMono φ) (hL : Tendsto ((fun n => g.lengths n (p n)) ∘ φ) atTop (𝓝 l))
    (hf : ∀ n, (g.w n b).FullFaces) (hs : ∀ n, Shellable (g.w n b).l.ball)
    (hp : ∀ n t, t ∈ (g.w n b).l.ball.blocks → 0 < Ball.A (p n b).val t) :
    Stages (label r (b := b)) (shape hl) where
  l n := (g.w (φ n) b).l
  p n := p (φ n) b
  positive n := hp (φ n)
  v n := g.representative (φ n)
  onto := label_onto
  connected := member_connected r
  distinct i k ne := hφ.tendsto_atTop.eventually (g.representative_ne hf hs i k ne)
  block n j := (g.w (φ n) b).block j.val
  proper j := by
    filter_upwards [hφ.tendsto_atTop.eventually (g.seen j),
      hφ.tendsto_atTop.eventually (eventually_all.mpr (g.representative_eq j))] with n hn he
    let W := g.w (φ n) b
    have H : g.representative (φ n) ∘ label r j = W.v j.val ∘ r.σ ((Component.mark Q).label j.val) :=
      funext he
    refine ⟨W.mem _ hn,?_⟩
    rw [H]
    rcases W.order _ hn with h|h
    · exact ⟨Equiv.refl _,h⟩
    · exact ⟨Equiv.swap 0 1,h⟩
  unique j k ne := by
    filter_upwards [hφ.tendsto_atTop.eventually (g.seen j),
      hφ.tendsto_atTop.eventually (g.seen k)] with n hj hk
    exact fun e => ne (Subtype.ext ((g.w (φ n) b).unique hj hk e))
  lengths := g.read_limit p hl hφ hL

end CFMP7.Combinatorics.Growing
