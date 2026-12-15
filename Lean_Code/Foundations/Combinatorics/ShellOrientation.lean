import Lean_Code.Foundations.Combinatorics.ShellDegree
import Lean_Code.Foundations.Winding.ShellPaths

/-! A choice of order at just one attaching triangle suffices, even at a
hinge. The incidence identity around the sealed edge forces the second. -/
noncomputable section
namespace CFMP7.Combinatorics
open Ball Finset Winding Winding.Relative
open scoped Classical
variable {V : Type} {D E : Ball.Complex V} {t w : Tet V} {x y z a b c d : V}

def Opposes (D : Ball.Complex V) (t : Tet V) (a b c : V) :=
  ∃ w ∈ D.blocks, (oriented w a b c ∧ oriented t b a c) ∨
    (oriented w b a c ∧ oriented t a b c)

namespace ShellOrientation

theorem single (hb : D.blocks = {t}) : Coherent D := by
  intro u hu v hv n
  rw [hb,mem_singleton] at hu hv
  exact (n (hu.trans hv.symm)).elim

private theorem top (hc : Coherent D) (hw : w ∈ D.blocks) (ho : oriented w x y z) :
    (∑ r ∈ D.blocks, (1:ℝ) * contribution r x y z) = 1 := by
  rw [sum_eq_single_of_mem w hw]
  · simp [contribution,ho]
  · intro r hr n
    simp [contribution,hc _ hw _ hr n.symm _ _ _ ho]

private theorem residual (hc : Coherent D) (hr : incidence D (fun _ => 1) x y z ≠ 0) :
    outer D x y z := by
  have hf := incidence_support D _ x y z hr
  obtain ⟨w,hw,hh⟩ := hf.2.2.2
  refine ⟨hf,w,⟨hw,hh⟩,?_⟩
  rintro r ⟨hm,hk⟩
  by_contra n
  rcases face_order hf.1 hf.2.1 hf.2.2.1 hh.1 hh.2 with u|u <;>
    rcases face_order hf.1 hf.2.1 hf.2.2.1 hk.1 hk.2 with v|v
  · exact hc _ hw _ hm (Ne.symm n) _ _ _ u v
  · exact hr (sub_eq_zero.mpr ((top hc hw u).trans (top hc hm v).symm))
  · exact hr (sub_eq_zero.mpr ((top hc hm v).trans (top hc hw u).symm))
  · exact hc _ hw _ hm (Ne.symm n) _ _ _ u v

private theorem insert_eq (s : Step D E t a b c d) :
    incidence E (fun _ => 1) x y z = incidence D (fun _ => 1) x y z +
      (contribution t x y z - contribution t y x z) := by
  simp only [incidence,s.blocks,sum_insert s.fresh,one_mul]
  ring

private theorem value (ho : outer D a b c) (hw : w ∈ D.blocks) (hh : Triple w a b c) :
    incidence D (fun _ => 1) a b c = contribution w a b c - contribution w b a c := by
  simp only [incidence,one_mul]
  rw [sum_eq_single_of_mem _ hw,sum_eq_single_of_mem _ hw]
  · intro r hr n
    apply if_neg
    intro h
    obtain ⟨⟨hb,ha⟩,hc⟩ := orient_triple h
    exact n (ho.2.unique ⟨hr,⟨ha,hb⟩,hc⟩ ⟨hw,hh⟩)
  · intro r hr n
    apply if_neg
    intro h
    exact n (ho.2.unique ⟨hr,orient_triple h⟩ ⟨hw,hh⟩)

theorem agree (s : Step D E t a b c d) (ho : Opposes D t a b c) :
    incidence E (fun _ => 1) a b c = 0 := by
  have hi := E.simple t (by rw [s.blocks]; exact mem_insert_self _ _)
  rw [insert_eq s]
  obtain ⟨w,hw,⟨u,v⟩|⟨u,v⟩⟩ := ho
  · rw [value s.old hw (orient_triple u)]
    simp [contribution,u,v,no_reverse hi v,no_reverse (D.simple _ hw) u]
  · obtain ⟨⟨hb,ha⟩,hc⟩ := orient_triple u
    rw [value s.old hw ⟨⟨ha,hb⟩,hc⟩]
    simp [contribution,u,v,no_reverse hi v,no_reverse (D.simple _ hw) u]

variable [Fintype V]

theorem agree_second (s : Step D E t a b c d) (hc : Coherent D)
    (ho : Opposes D t a b c) (hi : Ball.inner E a b) :
    incidence E (fun _ => 1) a b d = 0 := by
  have he := incidence_zero E (fun _ => 1) a b
  rw [sum_eq_single_of_mem d (mem_univ _)] at he
  · exact he
  intro w _ hw
  by_contra hn
  have hf := incidence_support E _ a b w hn
  have ht : ¬ Triple t a b w := by
    intro ht
    have hh := ht.2
    rw [s.loc] at hh
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
    exact hn (((hh.resolve_left hf.2.1.symm).resolve_left hf.2.2.1.symm).resolve_right hw ▸
      agree s ho)
  have h₁ : ¬oriented t a b w := fun u => ht (orient_triple u)
  have h₂ : ¬oriented t b a w := by
    intro u
    obtain ⟨⟨hb,ha⟩,hw⟩ := orient_triple u
    exact ht ⟨⟨ha,hb⟩,hw⟩
  apply hi.2.2
  refine ⟨w,s.outer_up ht (residual hc ?_)⟩
  simpa only [insert_eq s,contribution,if_neg h₁,if_neg h₂,sub_zero,add_zero] using hn

theorem extend (s : Step D E t a b c d) (hc : Coherent D)
    (ho : Opposes D t a b c) : Coherent E := by
  have ht := E.simple t (by rw [s.blocks]; exact mem_insert_self _ _)
  have key (w) (hw : w ∈ D.blocks) (x y z) (u : oriented t x y z) (v : oriented w x y z) :
      False := by
    have hf := oriented_face hw v
    have hz : incidence E (fun _ => 1) x y z = 0 := by
      have ha := incidence_alt (D:=E) (fun _ => 1)
      rcases s.shared x y z hf (orient_triple u) with ⟨hx,hy,hz⟩|⟨hi,hx,hy,hz⟩
      · exact ha.permute (agree s ho) hx hy hz hf.1 hf.2.1 hf.2.2.1
      · exact ha.permute (agree_second s hc ho hi) hx hy hz hf.1 hf.2.1 hf.2.2.1
    rw [insert_eq s] at hz
    unfold incidence at hz
    rw [top hc hw v] at hz
    simp only [show contribution t x y z = 1 from if_pos u,
      show contribution t y x z = 0 from if_neg (no_reverse ht u)] at hz
    by_cases h : ∃ r ∈ D.blocks, oriented r y x z
    · obtain ⟨r,hr,h⟩ := h
      rw [top hc hr h] at hz
      norm_num at hz
    push Not at h
    rw [sum_eq_zero (fun r hr => by rw [show contribution r y x z = 0 from if_neg (h r hr),
      mul_zero])] at hz
    norm_num at hz
  intro r hr w hw n x y z u v
  rw [s.blocks,mem_insert] at hr hw
  rcases hr with rfl|hr <;> rcases hw with rfl|hw
  · exact n rfl
  · exact key _ hw _ _ _ u v
  · exact key _ hr _ _ _ v u
  · exact hc _ hr _ hw n _ _ _ u v

end ShellOrientation
end CFMP7.Combinatorics

