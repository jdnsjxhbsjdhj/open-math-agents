import OMAStatements.S_mo_158533

theorem OMA.solution : type_of% @OMA.S_mo_158533.main := by
  intro E _ _ _ _ P Q pq qp fix lift op d
  have qq (x : E) := fix (Q x) (pq x)
  have split (y : E) : ∃ x, P x + Q y = y := by
    obtain ⟨x,h⟩ := lift (y - Q y) (by rw [map_sub, qq, sub_self])
    exact ⟨x, by rw [h, sub_add_cancel]⟩
  let T := P + Q
  have sur : Function.Surjective T := by
    intro y
    obtain ⟨x,h⟩ := split y
    refine ⟨x - Q x + Q y, ?_⟩
    change P (x - Q x + Q y) + Q (x - Q x + Q y) = y
    simp only [map_add, map_sub, pq, qq, sub_zero, add_zero, sub_self, zero_add]
    exact h
  have inj : Function.Injective T := by
    intro x y h
    change P x + Q x = P y + Q y at h
    have q := congrArg Q h
    simp only [map_add, qp, qq, zero_add] at q
    rw [q] at h
    have eq := fix (x - y) (by rw [map_sub, add_right_cancel h, sub_self])
    rw [map_sub, q, sub_self] at eq
    exact sub_eq_zero.mp eq.symm
  let e := LinearEquiv.ofBijective T.toLinearMap ⟨inj, sur⟩
  have ce : Continuous e.symm := by
    apply continuous_def.mpr
    intro s hs
    have pre : e.symm ⁻¹' s = T '' s := by
      ext x
      exact ⟨fun hx => ⟨e.symm x, hx, e.apply_symm_apply x⟩, by
        rintro ⟨z,hz,rfl⟩
        change e.symm (e z) ∈ s
        simpa using hz⟩
    rw [pre]
    exact op s hs
  let R : E →L[ℝ] E := ⟨e.symm.toLinearMap, ce⟩
  have rp (x : E) : R (P x) = x - Q x := by
    apply inj
    rw [show T (R (P x)) = P x from e.apply_symm_apply _]
    simp [T, pq, qq]
  have rq (x : E) (hx : P x = 0) : R x = x := by
    apply inj
    rw [show T (R x) = x from e.apply_symm_apply _]
    simp [T, hx, fix x hx]
  have sol (c : E →L[ℝ] ℝ) (hc : ∀ x, P x = 0 → d x = c x) :
      ∀ x, ((d - c).comp R) (P x) = d x - c x := by
    intro x
    simp only [ContinuousLinearMap.comp_apply, rp, map_sub,
      ContinuousLinearMap.sub_apply, hc (Q x) (pq x), sub_self, sub_zero]
  constructor
  · refine ⟨(d - d.comp Q).comp R, ⟨sol _ ?_, ?_⟩, ?_⟩
    · intro x hx
      simp [fix x hx]
    · intro x hx
      simp [rq x hx, fix x hx]
    · rintro G ⟨gp,gk⟩
      ext y
      obtain ⟨x,h⟩ := split y
      conv_lhs => rw [← h, map_add, gp, gk _ (pq y), add_zero]
      conv_rhs => rw [← h, map_add]
      rw [sol (d.comp Q) (by intro z hz; simp [fix z hz])]
      simp [rq _ (pq y), qq]
  · intro c
    constructor
    · rintro ⟨G,h⟩ x hx
      exact sub_eq_zero.mp (by rw [← h, hx, map_zero])
    · exact fun hc => ⟨_, sol c hc⟩
