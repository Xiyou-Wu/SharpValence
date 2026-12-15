import Lean_Code.Proofs.Volume.Chord
import Lean_Code.Proofs.Sharp.Model

/-! R2 Lemma 7.2. The chords of the upper-half-plane triangle are the
straight edges of the convex hull of its three vertices in the K chart. -/
noncomputable section
namespace CFMPA.HalfPlane
open CFMPA.Dir Real Set Parabolic Arc

def Vertex.toH (A : Vertex) : H := ⟨(A.x,A.y),A.pos⟩
def Triangle.vertex : Triangle → Fin 3 → H
  | .left A B C _ _ _ | .right A B C _ _ _ | .proper A B C _ _ _ =>
      ![A.toH,B.toH,C.toH]

namespace Parabolic
variable {a b c : ℝ} {S : Set XY} {g h k : Arc} {z : XY}

theorem point_line (A : Vertex) (g : Arc) (h : g.height A.x = A.y) :
    liftK A.toH = chord g A.x := by
  have hp := A.pos
  have he := graph (g:=g) (x:=A.x) (by rwa [h])
  rw [h] at he
  exact Prod.ext rfl he.symm

theorem in_band (hg : g.Covers a b) (hh : h.Covers a b) (hp : 0 < z.2) :
    z ∈ band a b g h ↔ z.1 ∈ Icc a b ∧ (K z).2 ∈ Icc (line g z.1) (line h z.1) := by
  constructor
  · intro ⟨hx,hl,hr⟩
    rw [graph (hg _ hx),graph (hh _ hx)]
    exact ⟨hx,add_le_add_right (sq_le_sq₀ (hg _ hx).le hp.le |>.mpr hl) _,
      add_le_add_right (sq_le_sq₀ hp.le (hh _ hx).le |>.mpr hr) _⟩
  intro ⟨hx,hl,hr⟩
  rw [graph (hg _ hx)] at hl
  rw [graph (hh _ hx)] at hr
  exact ⟨hx,(sq_le_sq₀ (hg _ hx).le hp.le).mp (le_of_add_le_add_left hl),
    (sq_le_sq₀ hp.le (hh _ hx).le).mp (le_of_add_le_add_left hr)⟩

theorem band_mem (hg : g.Covers a b) (hh : h.Covers a b) (hab : a < b)
    (ga : chord g a ∈ convexHull ℝ S) (gb : chord g b ∈ convexHull ℝ S)
    (ha : chord h a ∈ convexHull ℝ S) (hb : chord h b ∈ convexHull ℝ S)
    (hz : z ∈ band a b g h) : K z ∈ convexHull ℝ S := by
  obtain ⟨hx,hy⟩ := (in_band hg hh ((hg _ hz.1).trans_le hz.2.1)).mp hz
  exact between (chord_mem ga gb hab hx) (chord_mem ha hb hab hx) hy

theorem vertical (hg : g.Covers a b) (hh : h.Covers a b) (hab : a < b)
    (ha : g.height a ≤ h.height a) (hb : g.height b ≤ h.height b)
    (hs : S = {chord g a,chord h a,chord g b,chord h b}) (hp : 0 < z.2) :
    z ∈ band a b g h ↔ K z ∈ convexHull ℝ S := by
  subst S
  constructor
  · apply band_mem hg hh hab <;> apply subset_convexHull <;> simp
  intro hz
  have h₁ : line g a ≤ line h a := by
    rw [graph (hg _ (left_mem_Icc.mpr hab.le)),graph (hh _ (left_mem_Icc.mpr hab.le))]
    gcongr; exact (hg _ (left_mem_Icc.mpr hab.le)).le
  have h₂ : line g b ≤ line h b := by
    rw [graph (hg _ (right_mem_Icc.mpr hab.le)),graph (hh _ (right_mem_Icc.mpr hab.le))]
    gcongr; exact (hg _ (right_mem_Icc.mpr hab.le)).le
  apply (in_band hg hh hp).mpr
  exact ⟨xRange (z:=K z) hz (by simp [chord,hab.le]),lower (g:=g) hz (by simp [chord,h₁,h₂]),
    upper (g:=h) hz (by simp [chord,h₁,h₂])⟩

theorem proper (hab : a < b) (hbc : b < c)
    (hg : g.Covers a b) (hh : h.Covers b c) (hk : k.Covers a c)
    (ea : g.height a = k.height a) (eb : g.height b = h.height b) (ec : h.height c = k.height c)
    (hp : 0 < z.2) :
    z ∈ region a b c g h k ↔ K z ∈ fan (chord g a) (chord g b) (chord h c) := by
  have la : line g a = line k a := by
    rw [graph (hg _ (left_mem_Icc.mpr hab.le)),graph (hk _ (left_mem_Icc.mpr (hab.trans hbc).le)),ea]
  have lb : line g b = line h b := by
    rw [graph (hg _ (right_mem_Icc.mpr hab.le)),graph (hh _ (left_mem_Icc.mpr hbc.le)),eb]
  have lc : line h c = line k c := by
    rw [graph (hh _ (right_mem_Icc.mpr hbc.le)),graph (hk _ (right_mem_Icc.mpr (hab.trans hbc).le)),ec]
  have hl : k.Covers a b := fun x hx => hk x ⟨hx.1,hx.2.trans hbc.le⟩
  have hr : k.Covers b c := fun x hx => hk x ⟨hab.le.trans hx.1,hx.2⟩
  have gb := hg _ (right_mem_Icc.mpr hab.le)
  have kb := hk _ ⟨hab.le,hbc.le⟩
  let S : Set XY := {chord g a,chord g b,chord h c}
  change _ ↔ K z ∈ convexHull ℝ S
  constructor
  · have ag : chord g a ∈ convexHull ℝ S := subset_convexHull _ _ (by simp [S])
    have bg : chord g b ∈ convexHull ℝ S := subset_convexHull _ _ (by simp [S])
    have ch : chord h c ∈ convexHull ℝ S := subset_convexHull _ _ (by simp [S])
    have ak : chord k a ∈ convexHull ℝ S := (Prod.ext rfl la : chord g a = chord k a) ▸ ag
    have bh : chord h b ∈ convexHull ℝ S := (Prod.ext rfl lb : chord g b = chord h b) ▸ bg
    have ck : chord k c ∈ convexHull ℝ S := (Prod.ext rfl lc : chord h c = chord k c) ▸ ch
    have bk := chord_mem ak ck (hab.trans hbc) ⟨hab.le,hbc.le⟩
    unfold region
    split
    · exact fun hz => hz.elim (band_mem hg hl hab ag bg ak bk) (band_mem hh hr hbc bh ch bk ck)
    exact fun hz => hz.elim (band_mem hl hg hab ak bk ag bg) (band_mem hr hh hbc bk ck bh ch)
  intro hz
  have hx : z.1 ∈ Icc a c := xRange (z:=K z) hz (by simp [S,chord,hab.le,hbc.le,(hab.trans hbc).le])
  unfold region
  split
  next hlt =>
    have gl : line g b ≤ line k b := by
      rw [graph gb,graph kb]; gcongr
    have gc := compare_right hab hbc.le la gl
    have ha := compare_left hab.le hbc lc (lb ▸ gl)
    have uk := upper (g:=k) hz (by simp [S,chord,la,lc,gl])
    rcases le_total z.1 b with h1|h1
    · exact Or.inl ((in_band hg hl hp).mpr ⟨⟨hx.1,h1⟩,
        lower (g:=g) hz (by simp [S,chord,lc,gc]),uk⟩)
    exact Or.inr ((in_band hh hr hp).mpr ⟨⟨h1,hx.2⟩,
      lower (g:=h) hz (by simp [S,chord,la,lb,ha]),uk⟩)
  next hlt =>
    have gl : line k b ≤ line g b := by
      rw [graph gb,graph kb]; gcongr; exact le_of_not_gt hlt
    have gc := compare_right hab hbc.le la.symm gl
    have ha := compare_left hab.le hbc lc.symm (lb ▸ gl)
    have uk := lower (g:=k) hz (by simp [S,chord,la,lc,gl])
    rcases le_total z.1 b with h1|h1
    · exact Or.inl ((in_band hl hg hp).mpr ⟨⟨hx.1,h1⟩,
        uk,upper (g:=g) hz (by simp [S,chord,lc,gc])⟩)
    exact Or.inr ((in_band hr hh hp).mpr ⟨⟨h1,hx.2⟩,
      uk,upper (g:=h) hz (by simp [S,chord,la,lb,ha])⟩)

end Parabolic
end CFMPA.HalfPlane

