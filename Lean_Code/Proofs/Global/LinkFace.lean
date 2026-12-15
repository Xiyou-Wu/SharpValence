import Lean_Code.Proofs.Global.LinkCap
import Lean_Code.Proofs.Global.LinkHinge
import Lean_Code.Foundations.Combinatorics.Construction

/-! R2 §3. Shelling vertex links. The actual barycentric link opposite x is
supported on triangles of tetrahedra incident to x. -/
noncomputable section
namespace CFMPA.Corner
open CFMP7 CFMP7.Ball Finset
open scoped Classical
abbrev Δ := Hinge.Δ
variable {V : Type} [Fintype V] {D E : Ball.Complex V} {t : Tet V} {x a b d : V}

def triangle (t : Tet V) (x : V) : Set (V → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ (∑ i, v i) = 1 ∧ v x = 0 ∧ ∀ i, v i ≠ 0 → i ∈ Set.range t}

def link (D : Ball.Complex V) (x : V) : Set (V → ℝ) :=
  {v | ∃ s ∈ D.blocks, x ∈ Set.range s ∧ v ∈ triangle s x}

def Disk (D : Ball.Complex V) (x : V) := Nonempty (Δ ≃ₜ ↥(link D x))

theorem ins (hb : E.blocks = insert t D.blocks) (hx : x ∈ Set.range t) :
    link E x = link D x ∪ triangle t x := by
  ext v
  simp only [link, Set.mem_setOf_eq, hb, mem_insert, Set.mem_union]
  grind

theorem keep (hb : E.blocks = insert t D.blocks) (hx : x ∉ Set.range t) :
    link E x = link D x := by
  ext v
  simp only [link, Set.mem_setOf_eq, hb, mem_insert]
  grind

theorem cap (hf : outer D a b x)
    (fresh : ∀ s ∈ D.blocks, ¬ contains s x d)
    (hb : E.blocks = insert t D.blocks) (hr : Set.range t = {a,b,x,d})
    (prev : Disk D x) : Disk E x := by
  obtain ⟨⟨ab,ax,bx,_⟩,s,⟨hs,⟨sa,sb⟩,sx⟩,uniq⟩ := hf
  let S : Finset V := {a,b,x}
  have hS : S.card = 3 := by simp [S,ab,ax,bx]
  let T := univ.image s
  have hT : T.card = 4 := by simp [T,card_image_of_injective _ (D.simple s hs)]
  have he : (T : Set V) = Set.range s := by ext; simp [T]
  have sub : S ⊆ T := by
    intro i hi
    change i ∈ (T : Set V)
    rw [he]
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> assumption
  obtain ⟨y,hy⟩ := card_pos.mp
    (show 0 < (T \ S).card by rw [card_sdiff_of_subset sub,hS,hT]; decide)
  obtain ⟨yt,ys⟩ := mem_sdiff.mp hy
  have hd : d ∉ T := by
    change d ∉ (T : Set V)
    rw [he]
    exact fun h => fresh s hs ⟨sx,h⟩
  have e : insert y S = T := eq_of_subset_of_card_le (insert_subset yt sub)
    (by rw [card_insert_of_notMem ys,hS,hT])
  have rs : Set.range s = {y,a,b,x} := by rw [← he,← e]; simp [S]
  have yd : y ≠ d := fun h => hd (h ▸ yt)
  have ys' : y ≠ a ∧ y ≠ b ∧ y ≠ x := by simpa [S] using ys
  have ds' : d ≠ a ∧ d ≠ b ∧ d ≠ x := by
    simpa [S] using show d ∉ S from fun h => hd (sub h)
  let c : Cap V := ⟨{a,b},by simp [ab],y,d,by simp [ys'],by simp [ds'],yd⟩
  have hd0 (v) (hv : v ∈ link D x) : v d = 0 := by
    obtain ⟨u,hu,hx,_,_,_,h⟩ := hv
    exact by_contra fun hn => fresh u hu ⟨hx,h d hn⟩
  have free : c.Free (link D x) := by
    refine ⟨?_,hd0,?_,?_⟩
    · rintro v ⟨u,_,_,h⟩
      exact h.1
    · rintro v ⟨⟨h,h1,ho⟩,h0⟩
      simp only [c,mem_insert,mem_singleton] at ho h0
      refine ⟨s,hs,sx,h,h1,ho _ (by grind) (by grind) (by grind),?_⟩
      intro i hi
      rw [rs]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      by_contra hn
      exact hi (ho _ (by grind) (by grind) (by grind))
    · intro v hv h
      have ha := (h.trans_le (c.depth_le v (i := a) (by simp [c]))).ne'
      have hb' := (h.trans_le (c.depth_le v (i := b) (by simp [c]))).ne'
      have hd' := hd0 v hv
      obtain ⟨u,hu,hx,hv,h1,h0,ho⟩ := hv
      have eu := uniq u ⟨hu,⟨ho a ha,ho b hb'⟩,hx⟩
      refine ⟨⟨hv,h1,?_⟩,hd'⟩
      intro i hi he _
      simp only [c,mem_insert,mem_singleton] at hi he
      by_contra hn
      have hm := ho i hn
      rw [eu,rs] at hm
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm
      grind
  have en : triangle t x = c.newCell := by
    ext v
    simp only [triangle, Cap.newCell, Cap.ridge, c, Set.mem_setOf_eq,
      mem_insert,mem_singleton,hr,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  unfold Disk
  rw [ins hb (by rw [hr]; simp),en]
  exact ⟨prev.some.trans (c.attach free)⟩

end CFMPA.Corner
