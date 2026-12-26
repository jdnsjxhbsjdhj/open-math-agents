import OMAStatements.S_mo_469328
open OMA.S_mo_469328
-- The alternating symbol x.1 • y - y.1 • x has affine geodesics; negation preserves them but not the connection.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469328.main) := fun h => by
  let f := (LinearMap.fst ℝ ℝ ℝ).smulRight (.id : E →ₗ[ℝ] E)
  have i (p v : E) (c : ℝ → E) : Geodesic (f-f.flip) c ∧ c 0 = p ∧ deriv c 0 = v ↔ c = fun t => p+t•v := by
    constructor
    · rintro ⟨g,rfl,rfl⟩
      have H t := (g t).2.prodMk ((g t).1.hasDerivAt.sub ((hasDerivAt_id t).smul (g t).2))
      have k t := is_const_of_deriv_eq_zero (fun t => (H t).differentiableAt) (fun t => (H t).deriv.trans (by simp)) t 0
      simp at k
      ext1 t
      simp [← (k t).2, ← (k t).1]
    · rintro rfl
      have : deriv (fun t:ℝ=>p+t•v) = fun _=>v := by ext1; simp [deriv_smul_const]
      simp [Geodesic, this, hasDerivAt_const, congrFun this 0]
  have := h (f-f.flip) (.neg ℝ) (·+·) (by simp [i]) (fun p v c a b d => by simp [(i p v c).1 ⟨a,b,d⟩]) (map_add _) (fun _=>(1,0)) (fun _=>(0,1)) contDiff_const contDiff_const 0
  norm_num +unfoldPartialApp [Cov, Push, f] at this
