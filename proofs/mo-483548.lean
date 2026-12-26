import OMAStatements.S_mo_483548

-- Disproof of mo-483548 by @YevhenDiachenko0. Statement by @bigdegenenergy (statements/mo-483548.lean, PR #301022).
-- The first form fails: !![1,1;0,1] is a unit over F2 that does not commute with the companion matrix C.
-- The second fails: C itself centralizes the torus, but C P = P diag(a,b) forces the first column of P to vanish
-- (t^2 + t + 1 has no root in F2), contradicting det P a unit.

open OMA.S_mo_483548 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483548.main) := by
  intro h
  have hCdet : IsUnit (companion (ZMod 2)).det := by
    rw [isUnit_iff_ne_zero]; simp [companion, Matrix.det_fin_two]
  rcases h with h1 | ⟨P, hP, h2⟩
  · -- every unit would centralize the torus; !![1,1;0,1] does not commute with the companion matrix
    have hX := (h1 (ZMod 2) (RingHom.id _) !![1, 1; 0, 1]).mpr (by simp [Matrix.det_fin_two])
    have hc := hX.2 (ZMod 2) (RingHom.id _) (companion (ZMod 2)) ⟨hCdet, rfl⟩
    have e := congrFun (congrFun hc 0) 0
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two] at e
  · -- the companion matrix centralizes the torus, but has no eigenvalue in F₂
    have hC : companion (ZMod 2) ∈ centralizerPoints (ZMod 2) := by
      refine ⟨hCdet, fun B _ f Y hY => ?_⟩
      have hm : (companion (ZMod 2)).map f = companion B := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [companion]
      rw [hm]; exact hY.2.symm
    obtain ⟨_, a, b, hab⟩ := (h2 (ZMod 2) (RingHom.id _) _).mp hC
    have e00 := congrFun (congrFun hab 0) 0
    have e10 := congrFun (congrFun hab 1) 0
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
    rw [Matrix.det_fin_two, isUnit_iff_ne_zero] at hP
    have key : ∀ x y z w a : ZMod 2, y = x * a → x + y = y * a → x * w - z * y = 0 := by decide
    exact hP (key _ _ _ _ a e00 e10)
