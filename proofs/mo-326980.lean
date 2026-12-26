import OMAStatements.S_mo_326980
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

open OMA.S_mo_326980

theorem OMA.solution : type_of% @OMA.S_mo_326980.main := by
  intro X _ M muLoop hLoop p q a b
  let e := Path.refl p
  let loop := a.trans b.symm
  have hForward : M.mu loop e = M.mu a b := by
    calc
      M.mu loop e = M.mu loop (b.trans b.symm) :=
        M.homotopic (Path.Homotopic.refl loop) (Path.Homotopic.trans_symm b).symm
      _ = M.mu a b := by rw [show loop = a.trans b.symm from rfl, M.trans, M.diag, add_zero]
  have hBackward : M.mu e loop = M.mu b a := by
    calc
      M.mu e loop = M.mu (b.trans b.symm) loop :=
        M.homotopic (Path.Homotopic.trans_symm b).symm (Path.Homotopic.refl loop)
      _ = M.mu b a := by rw [show loop = a.trans b.symm from rfl, M.trans, M.diag, add_zero]
  have hReverse : M.mu a b + M.mu a.symm b.symm = 0 := by
    rw [← M.trans]
    exact (M.homotopic (Path.Homotopic.trans_symm a) (Path.Homotopic.trans_symm b)).trans
      (M.diag e)
  have hSwap : M.mu loop e + M.mu e loop = 0 := by
    rw [← M.trans]
    exact (M.homotopic (Path.Homotopic.trans_refl loop) (Path.Homotopic.refl_trans loop)).trans
      (M.diag loop)
  rw [hForward, hBackward] at hSwap
  refine ⟨?_, by omega, by omega⟩
  rw [hLoop]
  exact hForward.symm
