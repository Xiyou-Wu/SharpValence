import Lean_Code.Proofs.Volume.Fan

/-! R2 Lemma 7.2. The differential of the parabolic chart identifies
the two incident geodesic unit tangents with positive edge rays. -/
noncomputable section
namespace CFMPA.HalfPlane.Triangle
open CFMPA.Dir Real Set Parabolic Arc

def towards (A B : H) (θ : ℝ) :=
  ∃ a : ℝ, 0 < a ∧ dK A (ray θ) = a • (liftK B - liftK A)

variable {A B C : Vertex}

theorem toRight (h : A.x < B.x) : towards A.toH B.toH ((A.link B).incl A.x) := by
  let g := A.link B
  have ha : g.height A.x = A.y := A.left _
  have hb : g.height B.x = B.y := A.right _ h
  have h₁ : 0 < g.height A.x := by rw [ha]; exact A.pos
  have h₂ := g.pos
  have h₃ := sub_pos.mpr h
  refine ⟨g.height A.x/g.radius/(B.x-A.x),by positivity,?_⟩
  change dK A.toH (ray (g.incl A.x)) = _
  rw [point_line A g ha,point_line B g hb]
  ext <;> simp [chord,line,dK,ray,Vertex.toH,g.incl_cos h₁,g.incl_sin h₁,ha] <;> field_simp <;> ring

theorem toLeft (h : A.x < B.x) : towards B.toH A.toH ((A.link B).incl B.x+π) := by
  let g := A.link B
  have ha : g.height A.x = A.y := A.left _
  have hb : g.height B.x = B.y := A.right _ h
  have h₁ : 0 < g.height B.x := by rw [hb]; exact B.pos
  have h₂ := g.pos
  have h₃ := sub_pos.mpr h
  refine ⟨g.height B.x/g.radius/(B.x-A.x),by positivity,?_⟩
  change dK B.toH (ray (g.incl B.x + π)) = _
  rw [point_line A g ha,point_line B g hb]
  ext <;> simp [chord,line,dK,ray,Vertex.toH,g.incl_cos h₁,g.incl_sin h₁,hb] <;> field_simp <;> ring

theorem toUp (e : A.x = B.x) (h : A.y < B.y) : towards A.toH B.toH (π/2) := by
  have ha := A.pos
  have hd : 0 < B.y^2 - A.y^2 := sub_pos.mpr ((sq_lt_sq₀ ha.le B.pos.le).mpr h)
  refine ⟨2*A.y/(B.y^2-A.y^2),by positivity,?_⟩
  ext <;> simp [dK,ray,Vertex.toH,liftK,K,e] <;> field_simp

theorem toDown (e : A.x = B.x) (h : A.y < B.y) : towards B.toH A.toH (-π/2) := by
  have hb := B.pos
  have hd : 0 < B.y^2 - A.y^2 := sub_pos.mpr ((sq_lt_sq₀ A.pos.le hb.le).mpr h)
  refine ⟨2*B.y/(B.y^2-A.y^2),by positivity,?_⟩
  rw [neg_div]
  ext <;> simp [dK,ray,Vertex.toH,liftK,K,e] <;> field_simp <;> ring

def incident (x y z : H) (p : ℝ × ℝ) :=
  (towards x y p.1 ∧ towards x z p.2) ∨ (towards x z p.1 ∧ towards x y p.2)

theorem parallel_incident {x y z : H} {a b d : ℝ} (ha : towards x y (a+d))
    (hb : towards x z (b+d)) : incident x y z (parallelRays a b d) := by
  rcases le_total a b with h|h
  · rw [parallelRays,min_eq_left h,max_eq_right h]
    exact .inl ⟨ha,hb⟩
  rw [parallelRays,min_eq_right h,max_eq_left h]
  exact .inr ⟨hb,ha⟩

theorem opposite_incident {x y z : H} {a b : ℝ} (ha : towards x y (a+π))
    (hb : towards x z b) : incident x y z (oppositeRays a b) := by
  unfold oppositeRays
  split
  · exact .inr ⟨hb,ha⟩
  have he : ray (a-π) = ray (a+π) := by simp [ray]
  refine Or.inl ⟨?_,hb⟩
  change towards x y (a-π)
  unfold towards at *
  rw [he]
  exact ha

def oriented (t : Triangle) (i : Fin 3) : Prop :=
  ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
    towards (t.vertex i) (t.vertex j) (t.sector i).1 ∧
    towards (t.vertex i) (t.vertex k) (t.sector i).2

theorem of_incident (t : Triangle) (i j k : Fin 3) (a : i ≠ j) (b : j ≠ k) (c : k ≠ i)
    (h : incident (t.vertex i) (t.vertex j) (t.vertex k) (t.sector i)) : oriented t i := by
  rcases h with h|h
  · exact ⟨j,k,a,b,c,h⟩
  exact ⟨k,j,c.symm,b.symm,a.symm,h⟩

theorem sectors (t : Triangle) (i : Fin 3) : oriented t i := by
  cases t with
  | left A B C e h r =>
    have ac := e.trans_lt r
    fin_cases i
    · exact of_incident _ _ 2 1 (by decide) (by decide) (by decide) (.inl ⟨toRight ac,toUp e h⟩)
    · apply of_incident _ _ 0 2 (by decide) (by decide) (by decide)
      have hr : towards B.toH C.toH ((B.link C).incl A.x) := by rw [e]; exact toRight r
      exact .inl ⟨toDown e h,hr⟩
    exact of_incident _ _ 0 1 (by decide) (by decide) (by decide)
      (parallel_incident (toLeft ac) (toLeft r))
  | right A B C e h r =>
    have ac := r.trans_eq e
    fin_cases i
    · apply of_incident _ _ 2 1 (by decide) (by decide) (by decide)
      exact parallel_incident (d:=0) (a:=(A.link C).incl A.x) (b:=(A.link B).incl A.x)
        (by rw [add_zero]; exact toRight ac) (by rw [add_zero]; exact toRight r)
    · exact of_incident _ _ 2 0 (by decide) (by decide) (by decide) (.inl ⟨toUp e h,toLeft r⟩)
    apply of_incident _ _ 0 1 (by decide) (by decide) (by decide)
    have hl : towards C.toH A.toH ((A.link C).incl B.x+π) := by rw [e]; exact toLeft ac
    have hu : towards C.toH B.toH (3*π/2) := by
      have he : ray (3*π/2) = ray (-π/2) := by
        rw [show 3*π/2 = -π/2+2*π by ring]; simp [ray]
      unfold towards
      rw [he]
      exact toDown e h
    exact .inl ⟨hl,hu⟩
  | proper A B C ab bc nc =>
    have ac := ab.trans bc
    fin_cases i
    · apply of_incident _ _ 2 1 (by decide) (by decide) (by decide)
      exact parallel_incident (d:=0) (a:=(A.link C).incl A.x) (b:=(A.link B).incl A.x)
        (by rw [add_zero]; exact toRight ac) (by rw [add_zero]; exact toRight ab)
    · exact of_incident _ _ 0 2 (by decide) (by decide) (by decide)
        (opposite_incident (toLeft ab) (toRight bc))
    exact of_incident _ _ 1 0 (by decide) (by decide) (by decide)
      (parallel_incident (toLeft bc) (toLeft ac))

theorem rays (t : Triangle) (i : Fin 3) :
    ∃ j k : Fin 3, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    dK (t.vertex i) (t.firstRay i) = a • (liftK (t.vertex j) - liftK (t.vertex i)) ∧
    dK (t.vertex i) (t.lastRay i) = b • (liftK (t.vertex k) - liftK (t.vertex i)) := by
  obtain ⟨j,k,h1,h2,h3,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := sectors t i
  exact ⟨j,k,h1,h2,h3,a,b,ha,hb,ea,eb⟩

end CFMPA.HalfPlane.Triangle

