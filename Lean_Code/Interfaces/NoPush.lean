import Lean_Code.Proofs.Brouwer

/-! No continuous deformation can move an interior point off itself
everywhere while fixing the outside of a small ball. -/
noncomputable section
namespace CFMPA.Review.Walls
open CFMPA.Brouwer Set Metric Topology
open scoped Classical unitInterval

theorem no_extension {a : E} {r : ℝ} (hr : 0 < r)
    (F : closedBall a r → E) (cf : Continuous F)
    (bd : ∀ p : closedBall a r, dist p.val a = r → F p = p.val) :
    ∃ p, F p = a := by
  by_contra! h
  let D := closedBall a r
  let u : D → E := fun p => F p - a
  have cu : Continuous u := cf.sub continuous_const
  have hp (p) : 0 < ‖u p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h p))
  let v : D → E := fun p => a - (r / ‖u p‖) • u p
  have cv : Continuous v :=
    continuous_const.sub ((continuous_const.div cu.norm (fun p => (hp p).ne')).smul cu)
  have he (p : D) : dist (v p) a = r := by
    unfold v
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_eq_abs,abs_of_pos (div_pos hr (hp p)), div_mul_cancel₀ _ (hp p).ne']
  let g : E → E := fun x => if hx : x ∈ D then v ⟨x,hx⟩ else a
  have gv (x : D) : g x.val = v x := dif_pos x.property
  have cg : ContinuousOn g D := continuousOn_iff_continuous_restrict.mpr
    (cv.congr (fun x => (gv x).symm))
  have mg : MapsTo g D D := fun x hx => mem_closedBall.mpr
    (((congrArg (dist · a) (gv ⟨x,hx⟩)).trans (he _)).le)
  obtain ⟨x,hx,eq⟩ := fixed (convex_closedBall _ _) (isCompact_closedBall _ _)
    ⟨a,mem_closedBall_self hr.le⟩ cg mg
  let p : D := ⟨x,hx⟩
  have ep : v p = x := (gv p).symm.trans eq
  have hx' := he p
  rw [ep] at hx'
  have eu : u p = x-a := congrArg (· - a) (bd p hx')
  unfold v at ep
  rw [eu,← dist_eq_norm,hx',div_self hr.ne',one_smul] at ep
  have hxa : x = a := by
    have e : x + x = a+a := by calc
      _ = a - (x-a) + x := by rw [ep]
      _ = _ := by abel
    exact (smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)) (by simp only [two_smul,e])
  exact h p ((bd p hx').trans hxa)

theorem no_outpush {X : Type} [TopologicalSpace X] {D : Set X} (b : X ≃ₜ E)
    (x : D) (hx : x.val ∈ interior D)
    (F : I → D → D) (hf : Continuous (Function.uncurry F))
    (start : ∀ y, F 0 y = y)
    (move : ∀ t : I, 0 < t.val → ∀ y, F t y ≠ x) : False := by
  let a := b x.val
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (b.symm.continuous.continuousAt.preimage_mem_nhds
      (show D ∈ 𝓝 (b.symm a) from by
        rw [show b.symm a = x.val from b.symm_apply_apply _]
        exact mem_interior_iff_mem_nhds.mp hx))
  let K := closedBall a r
  let point : K → D := fun p => ⟨b.symm p.val,hsub p.property⟩
  have cp : Continuous point := (b.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let t : K → I := fun p => ⟨(r-dist p.val a)/r,div_nonneg
    (sub_nonneg.mpr (mem_closedBall.mp p.property)) hr.le,
    (div_le_one hr).mpr (sub_le_self _ dist_nonneg)⟩
  have ct : Continuous t := (continuous_const.sub (continuous_subtype_val.dist
    continuous_const) |>.div_const r).subtype_mk _
  let g : K → E := fun p => b (F (t p) (point p)).val
  have cg : Continuous g := b.continuous.comp (hf.comp (ct.prodMk cp)).subtype_val
  have bd (p : K) (hp : dist p.val a = r) : g p = p.val := by
    have ht : t p = 0 := Subtype.ext (by simp [t,hp])
    unfold g
    rw [ht,start]
    exact b.apply_symm_apply _
  obtain ⟨p,hp⟩ := no_extension hr g cg bd
  rcases (mem_closedBall.mp p.property).eq_or_lt with he|hl
  · have eq : p.val = a := (bd p he).symm.trans hp
    rw [eq,dist_self] at he
    exact hr.ne he
  exact move (t p) (div_pos (sub_pos.mpr hl) hr) (point p)
    (Subtype.ext (b.injective hp))

end CFMPA.Review.Walls
#print axioms CFMPA.Review.Walls.no_outpush
