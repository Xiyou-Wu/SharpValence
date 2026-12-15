import Lean_Code.Proofs.Family.Edges
import Lean_Code.Foundations.Geometry.DevelopLabels

/-! R2 §11, lines 2598 and 2616. The first and third corners of each left face
at code 8 coincide internally. This joins the two internal vertex classes
of every A block through the next block's left face. -/
noncomputable section
namespace CFMPA.Family
open CFMP7 Combinatorics
variable {E : Type}
abbrev Corners (E : Type) := Fin 3 → Fin 4 → E
def C (b : Bool) (x : Corners E) (k : Code) (r : Fin 3) : E :=
  x (tet b k) (vertex b k r)

theorem vertex_local (b : Bool) (x : Corners E)
    (h : ∀ k : Code, k < 8 → ∀ r, C b x k r = C b x (flipCode k) r) :
    C b x 8 0 = C b x 8 2 ∧ (C b x 10 0 = C b x 10 2 → ∀ t u, x t u = x 0 0) := by
  cases b with
  | false =>
    have h00 : x 0 0 = x 2 1 := h 0 (by decide) 0
    have h01 : x 0 1 = x 2 3 := h 0 (by decide) 1
    have h02 : x 0 3 = x 2 2 := h 0 (by decide) 2
    have h20 : x 0 0 = x 2 0 := h 2 (by decide) 0
    have h21 : x 0 1 = x 2 3 := h 2 (by decide) 1
    have h22 : x 0 2 = x 2 2 := h 2 (by decide) 2
    have h40 : x 1 0 = x 2 1 := h 4 (by decide) 0
    have h41 : x 1 1 = x 2 0 := h 4 (by decide) 1
    have h42 : x 1 3 = x 2 3 := h 4 (by decide) 2
    have h60 : x 1 0 = x 2 0 := h 6 (by decide) 0
    have h61 : x 1 1 = x 2 2 := h 6 (by decide) 1
    have h62 : x 1 2 = x 2 1 := h 6 (by decide) 2
    refine ⟨(((h41.trans h20.symm).trans h00).trans h62.symm),?_⟩
    intro hNp t u
    have hN : x 0 1 = x 0 3 := hNp
    fin_cases t <;> fin_cases u
    · exact rfl
    · exact ((((hN.trans h02).trans h61.symm).trans h41).trans h20.symm)
    · exact (((h22.trans h61.symm).trans h41).trans h20.symm)
    · exact (((h02.trans h61.symm).trans h41).trans h20.symm)
    · exact (h40.trans h00.symm)
    · exact (h41.trans h20.symm)
    · exact (h62.trans h00.symm)
    · exact ((((((h42.trans h01.symm).trans hN).trans h02).trans h61.symm).trans h41).trans h20.symm)
    · exact h20.symm
    · exact h00.symm
    · exact ((h61.symm.trans h41).trans h20.symm)
    · exact (((((h01.symm.trans hN).trans h02).trans h61.symm).trans h41).trans h20.symm)
  | true =>
    have h00 : x 0 0 = x 1 1 := h 0 (by decide) 0
    have h01 : x 0 1 = x 1 3 := h 0 (by decide) 1
    have h02 : x 0 3 = x 1 2 := h 0 (by decide) 2
    have h20 : x 0 0 = x 2 1 := h 2 (by decide) 0
    have h21 : x 0 1 = x 2 2 := h 2 (by decide) 1
    have h22 : x 0 2 = x 2 3 := h 2 (by decide) 2
    have h40 : x 1 0 = x 2 0 := h 4 (by decide) 0
    have h41 : x 1 2 = x 2 3 := h 4 (by decide) 1
    have h42 : x 1 3 = x 2 2 := h 4 (by decide) 2
    have h60 : x 1 0 = x 1 1 := h 6 (by decide) 0
    have h61 : x 1 1 = x 1 2 := h 6 (by decide) 1
    have h62 : x 1 3 = x 1 0 := h 6 (by decide) 2
    refine ⟨(((h22.trans h41.symm).trans h61.symm).trans h00.symm),?_⟩
    intro hNp t u
    fin_cases t <;> fin_cases u
    · exact rfl
    · exact (((h01.trans h62).trans h60).trans h00.symm)
    · exact (((h22.trans h41.symm).trans h61.symm).trans h00.symm)
    · exact ((h02.trans h61.symm).trans h00.symm)
    · exact (h60.trans h00.symm)
    · exact h00.symm
    · exact (h61.symm.trans h00.symm)
    · exact ((h62.trans h60).trans h00.symm)
    · exact ((h40.symm.trans h60).trans h00.symm)
    · exact h20.symm
    · exact (((h42.symm.trans h62).trans h60).trans h00.symm)
    · exact ((h41.symm.trans h61.symm).trans h00.symm)

variable {n : ℕ} (w : Word n)

theorem vertex_global [NeZero n] (x : ZMod n → Corners E)
    (h : ∀ i k r, C (w i) (x i) k r =
      C (w (step i k)) (x (step i k)) (flipCode k) r)
    (i : ZMod n) (t : Fin 3) (u : Fin 4) : x i t u = x 0 0 0 := by
  have H := fun i => vertex_local (w i) (x i) (fun k hk r => by
    have H := h i k r
    rw [step,if_pos hk] at H
    exact H)
  have link : ∀ i r, C (w i) (x i) 10 r = C (w (i+1)) (x (i+1)) 8 r :=
    fun i r => h i 10 r
  have K : ∀ i t u, x i t u = x i 0 0 := by
    intro i
    apply (H i).2
    rw [link i 0,link i 2]
    exact (H _).1
  refine (K i t u).trans (const_zmod (fun a => x a 0 0) ?_ i)
  intro a
  exact ((K a _ _).symm.trans (link a 0)).trans (K (a+1) _ _)

theorem single_vertex [NeZero n] : Subsingleton (Vertex (flags w)) := by
  let x : ZMod n → Corners (Vertex (flags w)) :=
    fun i t u => vertexOf (flags w) (i,t) u
  have H : ∀ i k r, C (w i) (x i) k r =
      C (w (step i k)) (x (step i k)) (flipCode k) r := by
    intro i k r
    have ha : x i (tet (w i) k) (vertex (w i) k r) =
        vertexOf (flags w) ((pairing w).mate (i,tet (w i) k) (miss (w i) k))
          ((pairing w).label (i,tet (w i) k) (miss (w i) k) (vertex (w i) k r)) :=
      Quot.sound (AtFace.face (R := flags w) (face w i k) _ (vertex_ne _ _ _))
    rw [face_vertex,face_mate] at ha
    exact ha
  have all : ∀ y : Vertex (flags w), y = x 0 0 0 := by
    intro y
    induction y using Quot.inductionOn with
    | _ s => exact vertex_global w x H s.1.1 s.1.2 s.2
  exact ⟨fun a b => (all a).trans (all b).symm⟩

/-- Every function on the dual graph constant along paired faces is constant. -/
theorem dual_connected [NeZero n] (v : Tet n → E)
    (h : ∀ t f, v t = v ((pairing w).mate t f)) (s t : Tet n) : v s = v t := by
  have K := vertex_global w (fun i a _ => v (i,a)) (fun i k _ => by
    have H := h (i,tet (w i) k) (miss (w i) k)
    rw [face_mate] at H
    exact H)
  exact (K s.1 s.2 0).trans (K t.1 t.2 0).symm

end CFMPA.Family
