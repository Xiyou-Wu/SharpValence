import Lean_Code.Foundations.Shared.Edges
import Mathlib.Data.ZMod.Basic

/-! R2 §11, face table. A = false, B = true. X,Y,Z = 0,1,2.
Each entry records the tetrahedron, missing vertex and the three positions in
the oriented CFMP7.Flags.vertex chart. Indices 0/1, 2/3, 4/5, 6/7 are the four
left-to-right internal matches. Indices 8,9 are L and 10,11 are R. -/
namespace CFMPA.Family
open CFMP7

abbrev Tet (n : ℕ) := ZMod n × Fin 3
abbrev Word (n : ℕ) := ZMod n → Bool
abbrev Code := Fin 12
abbrev Frame := Fin 3 × Fin 4 × (Fin 3 → Fin 3)

def table : Bool → Code → Frame
 | false =>
   ![(0,2,![0,2,1]),(2,0,![0,1,2]),(0,3,![0,1,2]),(2,1,![0,2,1]),
     (1,2,![0,2,1]),(2,2,![2,0,1]),(1,3,![0,1,2]),(2,3,![0,2,1]),
     (1,0,![0,1,2]),(1,1,![1,0,2]),(0,0,![0,2,1]),(0,1,![0,1,2])]
 | true =>
   ![(0,2,![0,2,1]),(1,0,![0,1,2]),(0,3,![0,1,2]),(2,0,![0,2,1]),
     (1,1,![0,1,2]),(2,1,![0,2,1]),(1,2,![0,2,1]),(1,3,![1,2,0]),
     (0,1,![1,2,0]),(2,3,![2,1,0]),(0,0,![0,2,1]),(2,2,![0,1,2])]

def tet (b : Bool) (k : Code) := (table b k).1
def miss (b : Bool) (k : Code) := (table b k).2.1
def pos (b : Bool) (k : Code) := (table b k).2.2
def vertex (b : Bool) (k : Code) (r : Fin 3) := Flags.vertex (miss b k, pos b k r)
def code : Bool → Fin 3 → Fin 4 → Code
 | false => ![![10,11,0,2],![8,9,4,6],![1,3,5,7]]
 | true => ![![10,8,0,2],![1,4,6,7],![3,5,11,9]]

def flipCode : Code → Code := ![1,0,3,2,5,4,7,6,10,11,8,9]
theorem flip_twice : ∀ k, flipCode (flipCode k) = k := by decide
theorem flip_ne : ∀ k, flipCode k ≠ k := by decide

noncomputable def chart (b : Bool) (k : Code) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (pos b k) (by
    have H : ∀ b k i j, pos b k i = pos b k j → i = j := by decide
    have G : ∀ b k j, ∃ i, pos b k i = j := by decide
    exact ⟨fun _ _ => H b k _ _, G b k⟩)

noncomputable def move (b c : Bool) (k : Code) := (chart b k).symm.trans (chart c (flipCode k))

theorem move_pos (b c : Bool) (k : Code) (j : Fin 3) :
    move b c k (pos b k j) = pos c (flipCode k) j :=
  congrArg (chart c (flipCode k)) ((chart b k).symm_apply_apply j)

theorem move_inv (b c : Bool) (k : Code) (j : Fin 3) :
    move c b (flipCode k) (move b c k j) = j := by simp [move, flip_twice]

theorem move_rev (b c : Bool) (k : Code) (h : k < 8 → c = b) (j : Fin 3) :
    move b c k (Flags.next j) = Flags.prev (move b c k j) := by
  have H : ∀ (b c : Bool) (k : Code), (k < 8 → c = b) → ∀ i j,
      Flags.next (pos b k i) = pos b k j →
      pos c (flipCode k) j = Flags.prev (pos c (flipCode k) i) := by decide
  obtain ⟨i, rfl⟩ := (chart b k).surjective j
  obtain ⟨r, hr⟩ := (chart b k).surjective (Flags.next (pos b k i))
  change pos b k r = _ at hr
  change move _ _ _ (Flags.next (pos b k i)) = Flags.prev (move b c k (pos b k i))
  rw [← hr, move_pos, move_pos]
  exact H b c k h i r hr.symm

variable {n : ℕ} (w : Word n)

def face (i : ZMod n) (k : Code) : Flags.Face (Tet n) :=
  ((i,tet (w i) k),miss (w i) k)

def indexOf (f : Flags.Face (Tet n)) := code (w f.1.1) f.1.2 f.2

@[simp] theorem index_face (i : ZMod n) (k : Code) : indexOf w (face w i k) = k := by
  have H : ∀ b k, code b (tet b k) (miss b k) = k := by decide
  exact H _ _

@[simp] theorem face_index (f : Flags.Face (Tet n)) : face w f.1.1 (indexOf w f) = f := by
  have H : ∀ b t u, tet b (code b t u) = t ∧ miss b (code b t u) = u := by decide
  rcases f with ⟨⟨i,t⟩,u⟩
  exact Prod.ext (Prod.ext rfl (H (w i) t u).1) (H (w i) t u).2

def step (i : ZMod n) (k : Code) := if k < 8 then i else if k < 10 then i-1 else i+1

theorem step_step (i : ZMod n) (k : Code) : step (step i k) (flipCode k) = i := by
  fin_cases k <;> simp [step,flipCode]

def mate (f : Flags.Face (Tet n)) :=
  face w (step f.1.1 (indexOf w f)) (flipCode (indexOf w f))

@[simp] theorem mate_face (i : ZMod n) (k : Code) :
    mate w (face w i k) = face w (step i k) (flipCode k) := by
  rw [mate,index_face]
  rfl

noncomputable def flags : Flags.Pairing (Tet n) where
  mate := mate w
  twice := by
    intro f
    unfold mate
    rw [index_face]
    change face w (step (step f.1.1 (indexOf w f)) (flipCode (indexOf w f)))
      (flipCode (flipCode (indexOf w f))) = f
    rw [step_step, flip_twice, face_index]
  different f h := by
    have H := congrArg (indexOf w) h
    change indexOf w (mate w f) = indexOf w f at H
    rw [mate,index_face] at H
    exact flip_ne _ H
  perm f := move (w f.1.1) (w (step f.1.1 (indexOf w f))) (indexOf w f)
  inverse f j := by
    simp only [mate,index_face]
    change move _ (w (step (step f.1.1 (indexOf w f)) (flipCode (indexOf w f)))) _ _ = _
    rw [step_step]
    exact move_inv _ _ _ _
  reverses f j := move_rev _ _ _ (fun h => by rw [step, if_pos h]) j

noncomputable def pairing := Glue.pairing (flags w)
theorem orientable : Spec.Orientable (pairing w) := Spec.oriented_input (flags w)

theorem face_vertex (i : ZMod n) (k : Code) (r : Fin 3) :
    (pairing w).label (i,tet (w i) k) (miss (w i) k) (vertex (w i) k r) =
      vertex (w (step i k)) (flipCode k) r := by
  change Glue.transport (flags w) (face w i k) (Flags.vertex ((face w i k).2,pos (w i) k r)) = _
  rw [Glue.transport_vertex]
  change Flags.vertex ((mate w (face w i k)).2,
    move (w i) (w (step i (indexOf w (face w i k)))) (indexOf w (face w i k)) (pos (w i) k r)) = _
  rw [mate_face,index_face,move_pos]
  rfl

theorem face_mate (i : ZMod n) (k : Code) :
    (pairing w).mate (i,tet (w i) k) (miss (w i) k) =
      (step i k,tet (w (step i k)) (flipCode k)) := congrArg Prod.fst (mate_face w i k)
end CFMPA.Family
