import Lean_Code.Proofs.Global.RimStep

/-! R2 §4. Use a single outer generation for every final edge in the
binary tree. The forbidden window is any finite set of developed tiles. -/
noncomputable section
namespace CFMPA.Quant.Axis.Poles
open CFMP7 CFMP7.Ball CFMP7.Combinatorics CFMP7.Combinatorics.StepTower
open CFMP7.Realization CFMP7.Descent.Rigidity CFMPA.Cover.Layers
open scoped Classical
attribute [local instance] Stage.finite Stage.live
variable {T : Type} [Fintype T] {Q : Flags.Pairing T} {W J : Type} {n : W → Spec.V4}
  (t : J → Tile n) (s : Series Q) (f : ∀ i, (s.stage i).V → W)

def surface (m : ℕ) (u v : W) : Prop :=
  ∃ x y, rim (s.stage m).ball x y ∧ f m x = u ∧ f m y = v

def covered (m : ℕ) (a b : W) (D : Set J) :=
  ∀ c d, surface s f m c d → Off a b c → Off a b d → OuterTree t a b D c d

theorem tower_tree
    (inj : ∀ i, Function.Injective (f i))
    (keep : ∀ i x, f (i+1) ((s.next i).inc x) = f i x)
    (tiles : ∀ i (u : (s.stage i).Cell), ∃ j, ∀ x ∈ Set.range u.val, f i x ∈ Set.range (t j).label)
    (a b : W) (ha : a ∈ Set.range (f 0)) (hb : b ∈ Set.range (f 0))
    (D : Set J) (hD : D.Finite) : covered t s f 0 a b D := by
  let F (i) := Set.range (f i)
  have mono : Monotone F := monotone_nat_of_le_succ (by
    rintro i _ ⟨x,rfl⟩
    exact ⟨_,keep i x⟩)
  let B := ⋃ j ∈ D, Set.range (t j).label
  have hB : B.Finite := hD.biUnion (fun j _ => Set.finite_range _)
  obtain ⟨N,hN⟩ := stable F mono hB
  have descend (i : ℕ) (h : N ≤ i ∨ covered t s f (i+1) a b D) : covered t s f i a b D := by
    rintro _ _ ⟨x,y,hxy,rfl,rfl⟩ hx hy
    obtain ⟨w,u,fresh,xu,wu,yu,hxw,hwy⟩ := rim_step (s.next i) hxy
    have old : f (i+1) w ∉ F i := by
      rintro ⟨v,hv⟩
      exact fresh ⟨v,inj _ ((keep i v).trans hv)⟩
    have off : Off a b (f (i+1) w) :=
      ⟨fun he => old (he.symm ▸ mono (Nat.zero_le i) ha),
       fun he => old (he.symm ▸ mono (Nat.zero_le i) hb)⟩
    obtain ⟨j,hj⟩ := tiles (i+1) u
    have xc := hj _ xu
    have yd := hj _ yu
    rw [keep] at xc yd
    have ww := hj _ wu
    apply OuterTree.split (w := f (i+1) w) ⟨hx,off,hy,j,xc,ww,yd⟩
    · rcases h with hi|next
      · have out : j ∉ D := fun hj => hN i hi _ ⟨w,rfl⟩ old
          (Set.mem_iUnion₂.mpr ⟨j,hj,ww⟩)
        obtain ⟨k,hk⟩ := xc
        obtain ⟨l,hl⟩ := ww
        have ne : k ≠ l := fun e => old ⟨x,hk.symm.trans (e ▸ hl)⟩
        rw [← hk,← hl]
        exact .start out ne (hk.symm ▸ hx) (hl.symm ▸ off)
      · exact next _ _ ⟨_,_,hxw,keep _ _,rfl⟩ hx off
    · rcases h with hi|next
      · have out : j ∉ D := fun hj => hN i hi _ ⟨w,rfl⟩ old
          (Set.mem_iUnion₂.mpr ⟨j,hj,ww⟩)
        obtain ⟨k,hk⟩ := ww
        obtain ⟨l,hl⟩ := yd
        have ne : k ≠ l := fun e => old ⟨y,hl.symm.trans (e ▸ hk)⟩
        rw [← hk,← hl]
        exact .start out ne (hk.symm ▸ off) (hl.symm ▸ hy)
      · exact next _ _ ⟨_,_,hwy,rfl,keep _ _⟩ off hy
  have all (k) (hk : k ≤ N) : covered t s f (N-k) a b D := by
    induction k with
    | zero => exact descend _ (.inl le_rfl)
    | succ k ih =>
      apply descend
      right
      rw [show N-(k+1)+1 = N-k by omega]
      exact ih (by omega)
  simpa using all N le_rfl

end CFMPA.Quant.Axis.Poles
