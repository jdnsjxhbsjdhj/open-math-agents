import OMAStatements.S_mo_332933

open OMA.S_mo_332933

private lemma matDeriv_unip {R : Type*} [CommRing R] (D : Derivation ℤ R R) (w : R) :
    matDeriv D (unip w) = !![0, 0; D w, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matDeriv, unip]

private lemma gaugeAct_operMat {R : Type*} [CommRing R] (D : Derivation ℤ R R) (w q : R) :
    gaugeAct D w (operMat q) = !![-w, 1; q - w ^ 2 - D w, w] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeAct, matDeriv, unip, unipInv, operMat,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_332933.main := by
  intro R _ D
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q
    simp [operMat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · intro q u v
    constructor
    · rintro ⟨h1, h2⟩
      have hv : v = D u := sub_eq_zero.mp h1 |>.symm
      subst hv
      exact ⟨rfl, h2⟩
    · rintro ⟨hv, h2⟩
      subst hv
      exact ⟨sub_self (D u), h2⟩
  · intro q w
    rw [gaugeAct_operMat]
    constructor
    · intro h
      have h10 := congrArg (fun M : Mat2 R => M 1 0) h
      simp [borelMat, map_neg] at h10
      linear_combination h10
    · intro hq
      subst hq
      ext i j
      fin_cases i <;> fin_cases j <;> simp [borelMat, map_neg] <;> ring
  · intro q₁ q₂ t h
    rw [gaugeAct_operMat] at h
    have h00 := congrArg (fun M : Mat2 R => M 0 0) h
    have h10 := congrArg (fun M : Mat2 R => M 1 0) h
    simp [operMat] at h00 h10
    subst h00
    simp at h10
    exact ⟨rfl, h10⟩
