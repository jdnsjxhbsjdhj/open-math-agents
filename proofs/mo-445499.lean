import OMAStatements.S_mo_445499
import Mathlib

open OMA.S_mo_445499

namespace OMAMo445499Proof

private lemma mk2_mul {R : Type} [CommRing R] (a b c d e f g h : R) :
    (Matrix.of fun r t : Fin 2 => match r, t with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d) *
    (Matrix.of fun r t : Fin 2 => match r, t with | 0, 0 => e | 0, 1 => f | 1, 0 => g | 1, 1 => h) =
    (Matrix.of fun r t : Fin 2 => match r, t with
      | 0, 0 => a * e + b * g | 0, 1 => a * f + b * h
      | 1, 0 => c * e + d * g | 1, 1 => c * f + d * h) := by
  ext r t; rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases t <;> rfl

private lemma isDiag2_conj {k : Type} [Field k] (S : Matrix (Fin 2) (Fin 2) k)
    (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    IsDiag2 (g.val * S * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) ↔ IsDiag2 S := by
  constructor
  · rintro ⟨h, d0, d1, hh⟩
    refine ⟨h * g, d0, d1, ?_⟩
    simpa [mul_assoc, Matrix.GeneralLinearGroup.coe_mul] using hh
  · rintro ⟨h, d0, d1, hh⟩
    refine ⟨h * g⁻¹, d0, d1, ?_⟩
    simpa [mul_assoc, Matrix.GeneralLinearGroup.coe_mul] using hh

private def mkGL {k : Type} [Field k] (x y z w : k) (hd : x * w - y * z ≠ 0) :
    Matrix.GeneralLinearGroup (Fin 2) k :=
  { val := Matrix.of fun i j => match i, j with | 0, 0 => x | 0, 1 => y | 1, 0 => z | 1, 1 => w
    inv := Matrix.of fun i j => match i, j with
      | 0, 0 => w * (x * w - y * z)⁻¹ | 0, 1 => -y * (x * w - y * z)⁻¹
      | 1, 0 => -z * (x * w - y * z)⁻¹ | 1, 1 => x * (x * w - y * z)⁻¹
    val_inv := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
      · rw [show x * (w * (x * w - y * z)⁻¹) + -(y * (z * (x * w - y * z)⁻¹)) = (x * w - y * z) * (x * w - y * z)⁻¹ by ring, mul_inv_cancel₀ hd]
      · ring
      · ring
      · rw [show -(z * (y * (x * w - y * z)⁻¹)) + w * (x * (x * w - y * z)⁻¹) = (x * w - y * z) * (x * w - y * z)⁻¹ by ring, mul_inv_cancel₀ hd]
    inv_val := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp
      · rw [show w * (x * w - y * z)⁻¹ * x + -(y * (x * w - y * z)⁻¹ * z) = (x * w - y * z) * (x * w - y * z)⁻¹ by ring, mul_inv_cancel₀ hd]
      · ring
      · ring
      · rw [show -(z * (x * w - y * z)⁻¹ * y) + x * (x * w - y * z)⁻¹ * w = (x * w - y * z) * (x * w - y * z)⁻¹ by ring, mul_inv_cancel₀ hd] }

private lemma gl_mul_inv {k : Type} [Field k] (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 :=
  show (g * g⁻¹).val = (1 : Matrix.GeneralLinearGroup (Fin 2) k).val by rw [mul_inv_cancel]

private lemma gl_inv_mul {k : Type} [Field k] (g : Matrix.GeneralLinearGroup (Fin 2) k) :
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * g.val = 1 :=
  show (g⁻¹ * g).val = (1 : Matrix.GeneralLinearGroup (Fin 2) k).val by rw [inv_mul_cancel]

private lemma uniq_jordan {k : Type} [Field k] (d0 d1 : k) (beta : k)
    (hJ : d0 = d1 ∨ beta = 0)
    (S N : Matrix (Fin 2) (Fin 2) k)
    (hSd : IsDiag2 S) (hN2 : N * N = 0) (hSN : S * N = N * S)
    (hsumJ : (Matrix.of fun i j : Fin 2 =>
      match i, j with | 0, 0 => d0 | 0, 1 => beta | 1, 0 => 0 | 1, 1 => d1) = S + N) :
    S = (Matrix.of fun i j : Fin 2 =>
      match i, j with | 0, 0 => d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => d1) ∧
    N = (Matrix.of fun i j : Fin 2 =>
      match i, j with | 0, 0 => 0 | 0, 1 => beta | 1, 0 => 0 | 1, 1 => 0) := by
  let J : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j =>
    match i, j with | 0, 0 => d0 | 0, 1 => beta | 1, 0 => 0 | 1, 1 => d1
  let S0 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j =>
    match i, j with | 0, 0 => d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => d1
  let N0 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j =>
    match i, j with | 0, 0 => 0 | 0, 1 => beta | 1, 0 => 0 | 1, 1 => 0
  have hscalar_nilp : d0 = d1 →
      (S - d0 • (1 : Matrix (Fin 2) (Fin 2) k)) * (S - d0 • 1) * (S - d0 • 1) = 0 →
      S = S0 ∧ N = N0 := by
    intro hde hS_nilp
    subst hde
    obtain ⟨h, x0, x1, hh⟩ := hSd
    have hconj : h.val * (S - d0 • (1 : Matrix (Fin 2) (Fin 2) k)) * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val =
        Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => x0 - d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => x1 - d0 := by
      rw [mul_sub, sub_mul, hh, mul_smul_comm, smul_mul_assoc, mul_one,
        show h.val * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 from h.val_inv]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hcu : (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => x0 - d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => x1 - d0) *
        (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => x0 - d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => x1 - d0) *
        (Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => x0 - d0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => x1 - d0) = 0 := by
      rw [← hconj]
      have hih : (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * h.val = 1 := h.inv_val
      let T := S - d0 • (1 : Matrix (Fin 2) (Fin 2) k)
      calc (h.val * T * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
            (h.val * T * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
            (h.val * T * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val)
          = h.val * T * ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * h.val) * T *
            ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * h.val) * T *
            (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by simp only [mul_assoc]
        _ = h.val * (T * T * T) * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
            rw [hih, mul_one, mul_one]; simp only [mul_assoc]
        _ = 0 := by rw [hS_nilp, mul_zero, zero_mul]
    rw [mk2_mul, mk2_mul] at hcu
    have hx0 : x0 = d0 := sub_eq_zero.mp (by
      have h00 : (x0 - d0) ^ 3 = 0 := by
        have := congr_fun (congr_fun hcu 0) 0; dsimp at this; linear_combination this
      exact eq_zero_of_pow_eq_zero h00)
    have hx1 : x1 = d0 := sub_eq_zero.mp (by
      have h11 : (x1 - d0) ^ 3 = 0 := by
        have := congr_fun (congr_fun hcu 1) 1; dsimp at this; linear_combination this
      exact eq_zero_of_pow_eq_zero h11)
    rw [hx0, hx1] at hh
    have hS_eq : S = S0 := by
      have hdiag : h.val * S * (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = d0 • 1 := by
        rw [hh]; ext i j; fin_cases i <;> fin_cases j <;> simp
      have := congr_arg (fun X => (h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * X * h.val) hdiag
      simp only [gl_inv_mul, mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one] at this
      rw [← mul_assoc ((h⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) h.val, gl_inv_mul, one_mul] at this
      ext i j; have hij := congr_fun (congr_fun this i) j
      fin_cases i <;> fin_cases j <;> simp [S0] at hij ⊢ <;> exact hij
    have hN_eq : N = N0 := by
      rw [hS_eq] at hsumJ
      ext i j; have hij := congr_fun (congr_fun hsumJ i) j
      fin_cases i <;> fin_cases j <;> simp [S0, N0] at hij ⊢ <;>
        first | exact hij.symm | exact hij | linear_combination -hij
    exact ⟨hS_eq, hN_eq⟩
  rcases hJ with hde | rfl
  · refine hscalar_nilp hde ?_
    subst hde
    have : S - d0 • (1 : Matrix (Fin 2) (Fin 2) k) = N0 - N := by
      ext i j; have hij := congr_fun (congr_fun hsumJ i) j
      fin_cases i <;> fin_cases j <;> simp [N0] at hij ⊢ <;> linear_combination -hij
    rw [this]
    have hN02 : N0 * N0 = 0 := by dsimp [N0]; rw [mk2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have hN0c : N0 * N = N * N0 := by
      have hJ_c : J * N = N * J := by rw [show J = S + N from hsumJ, add_mul, mul_add, hSN]
      have hJeq : J = d0 • (1 : Matrix (Fin 2) (Fin 2) k) + N0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, N0]
      rw [hJeq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at hJ_c
      exact add_left_cancel hJ_c
    have hsq : (N0 - N) * (N0 - N) = -(N0 * N + N * N0) := by
      rw [sub_mul, mul_sub, mul_sub, hN02, hN2]; abel
    have hkill : N * N0 * (N0 - N) = 0 := by
      rw [mul_sub, mul_assoc, hN02, mul_zero, zero_sub, neg_eq_zero,
        mul_assoc, hN0c, ← mul_assoc, hN2, zero_mul]
    rw [hsq, hN0c, neg_mul, add_mul, hkill, add_zero, neg_zero]
  · by_cases hde : d0 = d1
    · refine hscalar_nilp hde ?_
      subst hde
      have : S - d0 • (1 : Matrix (Fin 2) (Fin 2) k) = -N := by
        ext i j; have hij := congr_fun (congr_fun hsumJ i) j
        fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linear_combination -hij
      rw [this, neg_mul_neg, hN2, zero_mul]
    · have hJN : J * N = N * J := by rw [show J = S + N from hsumJ, add_mul, mul_add, hSN]
      have h01 : N 0 1 = 0 := by
        have := congr_fun (congr_fun hJN 0) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, J, Matrix.of_apply] at this
        have : (d0 - d1) * N 0 1 = 0 := by linear_combination this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hde)
      have h10 : N 1 0 = 0 := by
        have := congr_fun (congr_fun hJN 1) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, J, Matrix.of_apply] at this
        have : (d1 - d0) * N 1 0 = 0 := by linear_combination this
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hde))
      have h00 : N 0 0 = 0 := by
        have := congr_fun (congr_fun hN2 0) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, Matrix.zero_apply] at this
        exact mul_self_eq_zero.mp (by simpa using this)
      have h11 : N 1 1 = 0 := by
        have := congr_fun (congr_fun hN2 1) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, Matrix.zero_apply] at this
        exact mul_self_eq_zero.mp (by simpa using this)
      have hN_eq : N = N0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [N0, h00, h01, h10, h11]
      exact ⟨by rw [hN_eq] at hsumJ; ext i j; have hij := congr_fun (congr_fun hsumJ i) j; fin_cases i <;> fin_cases j <;> simp [N0] at hij ⊢ <;> first | exact hij.symm | exact hij, hN_eq⟩

private lemma jc_part (k : Type) [Field k] [IsAlgClosed k] (M : Matrix (Fin 2) (Fin 2) k) :
    ∃! p : Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k,
      IsDiag2 p.1 ∧ p.2 * p.2 = 0 ∧ p.1 * p.2 = p.2 * p.1 ∧ M = p.1 + p.2 := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  let tr := a + d
  let dt := a * d - b * c
  let charP : Polynomial k := Polynomial.X ^ 2 - Polynomial.C tr * Polynomial.X + Polynomial.C dt
  have hdeg : charP.degree ≠ 0 := by
    have hc2 : charP.coeff 2 = 1 := by
      simp [charP, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    have hd : charP.natDegree = 2 := by
      apply le_antisymm
      · dsimp [charP]; compute_degree!
      · exact Polynomial.le_natDegree_of_ne_zero (by rw [hc2]; exact one_ne_zero)
    rw [Polynomial.degree_eq_natDegree (fun h => by simp [h] at hc2), hd]; decide
  obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_root charP hdeg
  have hroot : lam ^ 2 - tr * lam + dt = 0 := by
    simpa [charP, Polynomial.IsRoot] using hlam
  let mu := tr - lam
  have hsum : lam + mu = tr := by dsimp [mu]; ring
  have hprod : lam * mu = dt := by dsimp [mu]; linear_combination -hroot
  have hex_tri : ∃ (g : Matrix.GeneralLinearGroup (Fin 2) k) (beta : k),
      g.val * M * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val =
        Matrix.of fun i j => match i, j with | 0, 0 => lam | 0, 1 => beta | 1, 0 => 0 | 1, 1 => mu := by
    have hM_eq : M = Matrix.of fun i j => match i, j with | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hsing : (a - lam) * (d - lam) - b * c = 0 := by
      dsimp [tr, dt] at hroot; linear_combination hroot
    have heig : ∃ v0 v1 : k, (v0 ≠ 0 ∨ v1 ≠ 0) ∧
        a * v0 + b * v1 = lam * v0 ∧ c * v0 + d * v1 = lam * v1 := by
      by_cases h1 : a - lam ≠ 0 ∨ b ≠ 0
      · refine ⟨-b, a - lam, h1.elim (fun ha => Or.inr ha) (fun hb => Or.inl (neg_ne_zero.mpr hb)),
          by ring, by linear_combination hsing⟩
      · push Not at h1
        have hlam_a : a = lam := sub_eq_zero.mp h1.1
        by_cases hc0 : c = 0
        · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hlam_a], by simp [hc0]⟩
        · exact ⟨-(d - lam), c, Or.inr hc0, by simp [hlam_a, h1.2], by ring⟩
    obtain ⟨v0, v1, hvn, he0, he1⟩ := heig
    have hex_P : ∃ P : Matrix.GeneralLinearGroup (Fin 2) k, P.val 0 0 = v0 ∧ P.val 1 0 = v1 := by
      by_cases hv0 : v0 ≠ 0
      · exact ⟨mkGL v0 0 v1 1 (by simpa using hv0), rfl, rfl⟩
      · push Not at hv0
        have hv1 : v1 ≠ 0 := hvn.resolve_left (by simp [hv0])
        exact ⟨mkGL v0 1 v1 0 (by simpa [hv0] using neg_ne_zero.mpr hv1), rfl, rfl⟩
    obtain ⟨P, hP00, hP10⟩ := hex_P
    let A := (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * M * P.val
    have hMP : M * P.val = P.val * A := by
      dsimp only [A]
      rw [← mul_assoc (P.val), ← mul_assoc (P.val)]
      have hPP : P.val * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 := P.val_inv
      rw [hPP, one_mul]
    have hcol0 : A 0 0 = lam ∧ A 1 0 = 0 := by
      have h0 := congr_fun (congr_fun hMP 0) 0
      have h1 := congr_fun (congr_fun hMP 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hP00, hP10] at h0 h1
      have he0' : P.val 0 0 * (A 0 0 - lam) + P.val 0 1 * A 1 0 = 0 := by
        rw [hP00]; linear_combination -h0 + he0
      have he1' : P.val 1 0 * (A 0 0 - lam) + P.val 1 1 * A 1 0 = 0 := by
        rw [hP10]; linear_combination -h1 + he1
      have hdetP : P.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit).ne_zero
      rw [Matrix.det_fin_two] at hdetP
      have hA10 : A 1 0 = 0 := by
        have : (P.val 0 0 * P.val 1 1 - P.val 0 1 * P.val 1 0) * A 1 0 = 0 := by
          linear_combination P.val 0 0 * he1' - P.val 1 0 * he0'
        exact (mul_eq_zero.mp this).resolve_left hdetP
      have hA00 : A 0 0 = lam := by
        have : (P.val 0 0 * P.val 1 1 - P.val 0 1 * P.val 1 0) * (A 0 0 - lam) = 0 := by
          linear_combination P.val 1 1 * he0' - P.val 0 1 * he1'
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hdetP)
      exact ⟨hA00, hA10⟩
    have htrA : A 0 0 + A 1 1 = tr := by
      have hPP : P.val * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 := P.val_inv
      have : A.trace = M.trace := by
        change ((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * M * P.val).trace = M.trace
        rw [Matrix.trace_mul_cycle, hPP, one_mul]
      simpa [Matrix.trace, Fin.sum_univ_two, tr, a, d] using this
    have hA11 : A 1 1 = mu := by dsimp [mu]; linear_combination htrA - hcol0.1
    refine ⟨P⁻¹, A 0 1, ?_⟩
    rw [inv_inv]
    change A = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcol0.1, hcol0.2, hA11]
  obtain ⟨g, beta, htri⟩ := hex_tri
  have hex_and_uniq : ∃! q : Matrix (Fin 2) (Fin 2) k × Matrix (Fin 2) (Fin 2) k,
      IsDiag2 q.1 ∧ q.2 * q.2 = 0 ∧ q.1 * q.2 = q.2 * q.1 ∧
      g.val * M * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = q.1 + q.2 := by
    rw [htri]
    by_cases hlm : lam = mu
    · rw [← hlm]
      let S0 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => match i, j with | 0, 0 => lam | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => lam
      let N0 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => match i, j with | 0, 0 => 0 | 0, 1 => beta | 1, 0 => 0 | 1, 1 => 0
      refine ⟨(S0, N0), ⟨⟨1, lam, lam, by ext i j; fin_cases i <;> fin_cases j <;> simp [S0]⟩,
        by dsimp [N0]; rw [mk2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp,
        by dsimp [S0, N0]; rw [mk2_mul, mk2_mul]; ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> ring,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [S0, N0]⟩, ?_⟩
      rintro ⟨S, N⟩ ⟨hSd, hN2, hSN, hsumJ⟩
      obtain ⟨h1, h2⟩ := uniq_jordan lam lam beta (Or.inl rfl) S N hSd hN2 hSN hsumJ
      exact Prod.ext h1 h2
    · let S0 : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => match i, j with | 0, 0 => lam | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => mu
      let J : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => match i, j with | 0, 0 => lam | 0, 1 => beta | 1, 0 => 0 | 1, 1 => mu
      let P := mkGL 1 (-(beta * (mu - lam)⁻¹)) 0 1 (by norm_num)
      have hPJ : P.val * J * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = S0 := by
        have hPv : P.val = Matrix.of fun i j => match i, j with
            | 0, 0 => (1 : k) | 0, 1 => -(beta * (mu - lam)⁻¹) | 1, 0 => 0 | 1, 1 => 1 := rfl
        have hPi : (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = Matrix.of fun i j => match i, j with
            | 0, 0 => (1 : k) | 0, 1 => beta * (mu - lam)⁻¹ | 1, 0 => 0 | 1, 1 => 1 := by
          have h1 : P.val * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 1 := gl_mul_inv P
          let Q : Matrix (Fin 2) (Fin 2) k := Matrix.of fun i j => match i, j with
            | 0, 0 => (1 : k) | 0, 1 => beta * (mu - lam)⁻¹ | 1, 0 => 0 | 1, 1 => 1
          have hQP : Q * P.val = 1 := by
            rw [hPv]; dsimp [Q]; rw [mk2_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp
          calc (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val
              = (Q * P.val) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by rw [hQP, one_mul]
            _ = Q * (P.val * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) := by rw [mul_assoc]
            _ = Q := by rw [h1, mul_one]
        rw [hPv, hPi]; dsimp [J, S0]; rw [mk2_mul, mk2_mul]
        have hne : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hlm)
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> (field_simp [hne]; ring)
      refine ⟨(J, 0), ⟨(isDiag2_conj J P).mp ⟨1, lam, mu, by rw [hPJ]; ext i j; fin_cases i <;> fin_cases j <;> simp [S0]⟩, by simp, by simp, by simp [J]⟩, ?_⟩
      rintro ⟨S, N⟩ ⟨hSd, hN2, hSN, hsumJ⟩
      have hconj := congr_arg (fun X => P.val * X * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) hsumJ
      rw [hPJ, mul_add, add_mul] at hconj
      have hN'2 : (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
          (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) = 0 := by
        calc (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
              (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val)
            = P.val * (N * (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * P.val) * N)) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
              simp only [mul_assoc]
          _ = P.val * (N * N) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
              rw [gl_inv_mul P, one_mul]
          _ = 0 := by rw [hN2, mul_zero, zero_mul]
      have hSN' : (P.val * S * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
          (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) =
          (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
          (P.val * S * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) := by
        calc (P.val * S * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
              (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val)
            = P.val * (S * (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * P.val) * N)) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
              simp only [mul_assoc]
          _ = P.val * (S * N) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by rw [gl_inv_mul P, one_mul]
          _ = P.val * (N * S) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by rw [hSN]
          _ = P.val * (N * (((P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * P.val) * S)) * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
              rw [gl_inv_mul P, one_mul]
          _ = (P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
              (P.val * S * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) := by
              simp only [mul_assoc]
      obtain ⟨h1, h2⟩ := uniq_jordan lam mu 0 (Or.inr rfl) _ _ ((isDiag2_conj S P).mpr hSd) hN'2 hSN' hconj
      have hS_eq : S = J := by
        change P.val * S * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = S0 at h1
        rw [← hPJ] at h1
        have := congr_arg (fun X => (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * X * P.val) h1
        simpa [← mul_assoc, gl_inv_mul P, mul_assoc, gl_mul_inv P] using this
      have hN_eq : N = 0 := by
        have h2' : P.val * N * (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val = 0 := by
          rw [h2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
        have := congr_arg (fun X => (P⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * X * P.val) h2'
        simpa [← mul_assoc, gl_inv_mul P, mul_assoc, gl_mul_inv P] using this
      exact Prod.ext hS_eq hN_eq
  obtain ⟨⟨S, N⟩, ⟨hSd, hN2, hSN, hsum⟩, huniq⟩ := hex_and_uniq
  let cInv (X : Matrix (Fin 2) (Fin 2) k) : Matrix (Fin 2) (Fin 2) k :=
    (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * X * g.val
  refine ⟨(cInv S, cInv N), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [cInv, inv_inv] using (isDiag2_conj S g⁻¹).mpr hSd
  · calc cInv N * cInv N
        = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * (N * ((g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) * N)) * g.val := by
          simp only [cInv, mul_assoc]
      _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * (N * N) * g.val := by rw [gl_mul_inv g, one_mul]
      _ = 0 := by rw [hN2, mul_zero, zero_mul]
  · calc cInv S * cInv N
        = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * (S * ((g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) * N)) * g.val := by
          simp only [cInv, mul_assoc]
      _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * (S * N) * g.val := by rw [gl_mul_inv g, one_mul]
      _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * (N * S) * g.val := by rw [hSN]
      _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * (N * ((g.val * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) * S)) * g.val := by
          rw [gl_mul_inv g, one_mul]
      _ = cInv N * cInv S := by simp only [cInv, mul_assoc]
  · have := congr_arg cInv hsum
    simpa [cInv, mul_add, add_mul, ← mul_assoc, gl_inv_mul g, mul_assoc, gl_mul_inv g] using this
  · rintro ⟨S', N'⟩ ⟨hSd', hN2', hSN', hsum'⟩
    have hq := huniq (g.val * S' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val,
                      g.val * N' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val)
      ⟨(isDiag2_conj S' g).mpr hSd',
       by
         calc (g.val * N' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
               (g.val * N' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val)
             = g.val * (N' * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * g.val) * N')) * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
               simp only [mul_assoc]
           _ = g.val * (N' * N') * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by rw [gl_inv_mul g, one_mul]
           _ = 0 := by rw [hN2', mul_zero, zero_mul],
       by
         calc (g.val * S' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
               (g.val * N' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val)
             = g.val * (S' * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * g.val) * N')) * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
               simp only [mul_assoc]
           _ = g.val * (S' * N') * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by rw [gl_inv_mul g, one_mul]
           _ = g.val * (N' * S') * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by rw [hSN']
           _ = g.val * (N' * (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val * g.val) * S')) * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val := by
               rw [gl_inv_mul g, one_mul]
           _ = (g.val * N' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) *
               (g.val * S' * (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) k).val) := by
               simp only [mul_assoc],
       by rw [hsum', mul_add, add_mul]⟩
    have h1 := congr_arg cInv (congr_arg Prod.fst hq)
    have h2 := congr_arg cInv (congr_arg Prod.snd hq)
    exact Prod.ext (by simpa [cInv, ← mul_assoc, gl_inv_mul g, mul_assoc, gl_mul_inv g] using h1)
      (by simpa [cInv, ← mul_assoc, gl_inv_mul g, mul_assoc, gl_mul_inv g] using h2)

private lemma iwasawa_part (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃! q : (ℝ × ℝ) × ℝ × ℝ,
      q.1.1 ^ 2 + q.1.2 ^ 2 = 1 ∧ 0 < q.2.1 ∧
      g.1 = rotMat q.1.1 q.1.2 * diagSL2 q.2.1 * unipSL2 q.2.2 := by
  let a := g.1 0 0; let b := g.1 0 1; let c := g.1 1 0; let d := g.1 1 1
  have hdet : a * d - b * c = 1 := by
    have := g.prop; rwa [Matrix.det_fin_two] at this
  have hsq_pos : 0 < a ^ 2 + c ^ 2 := by
    by_contra hle; have hz : a ^ 2 + c ^ 2 = 0 := by nlinarith
    have ha : a = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    simp [ha, hc] at hdet
  let r := Real.sqrt (a ^ 2 + c ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr2 : r ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (le_of_lt hsq_pos)
  let c0 := a / r; let s0 := c / r; let x := (a * b + c * d) / (r ^ 2)
  have hcs : c0 ^ 2 + s0 ^ 2 = 1 := by dsimp [c0, s0]; field_simp [hr_pos.ne']; linarith [hr2]
  refine ⟨((c0, s0), r, x), ⟨hcs, hr_pos, ?_⟩, ?_⟩
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, unipSL2, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.isValue] <;>
      simp only [Fin.zero_eta, Fin.mk_one, mul_zero, mul_one, add_zero, zero_add]
    · change a = c0 * r; dsimp only [c0]; field_simp [hr_pos.ne']
    · change b = c0 * r * x + -s0 * r⁻¹
      rw [show c0 * r * x + -s0 * r⁻¹ = (a * (a * b + c * d) - c) / r ^ 2 by
        dsimp only [c0, s0, x]; field_simp [hr_pos.ne']; ring]
      field_simp [hr_pos.ne']; linear_combination b * hr2 - c * hdet
    · change c = s0 * r; dsimp only [s0]; field_simp [hr_pos.ne']
    · change d = s0 * r * x + c0 * r⁻¹
      rw [show s0 * r * x + c0 * r⁻¹ = (c * (a * b + c * d) + a) / r ^ 2 by
        dsimp only [c0, s0, x]; field_simp [hr_pos.ne']]
      field_simp [hr_pos.ne']; linear_combination d * hr2 + a * hdet
  · rintro ⟨⟨c', s'⟩, r', x'⟩ ⟨hcs', hr'p, heq⟩
    dsimp only at hcs' hr'p heq
    have h00 : a = c' * r' := by
      have := congr_fun (congr_fun heq 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, unipSL2] using this
    have h10 : c = s' * r' := by
      have := congr_fun (congr_fun heq 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, unipSL2] using this
    have h01 : b = c' * r' * x' - s' * r'⁻¹ := by
      have := congr_fun (congr_fun heq 0) 1
      have h' : g.1 0 1 = c' * r' * x' + -(s' * r'⁻¹) := by
        simpa [Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, unipSL2] using this
      linear_combination h'
    have h11 : d = s' * r' * x' + c' * r'⁻¹ := by
      have := congr_fun (congr_fun heq 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, unipSL2] using this
    have hr'2 : r' ^ 2 = r ^ 2 := by rw [hr2, h00, h10]; linear_combination -r' ^ 2 * hcs'
    have hr'_eq : r' = r := by nlinarith [hr_pos, hr'p]
    have hc'_eq : c' = c0 := by dsimp [c0]; rw [h00, hr'_eq]; field_simp [hr_pos.ne']
    have hs'_eq : s' = s0 := by dsimp [s0]; rw [h10, hr'_eq]; field_simp [hr_pos.ne']
    have hx'_eq : x' = x := by
      dsimp [x]; rw [h00, h10, h01, h11, hr'_eq]
      field_simp [hr_pos.ne']; linear_combination -r ^ 2 * x' * hcs'
    exact Prod.ext (Prod.ext hc'_eq hs'_eq) (Prod.ext hr'_eq hx'_eq)

private lemma cartan_part (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) :
    ∃ r : ℝ, 1 ≤ r ∧
      (∃ c1 s1 c2 s2 : ℝ, c1 ^ 2 + s1 ^ 2 = 1 ∧ c2 ^ 2 + s2 ^ 2 = 1 ∧
        g.1 = rotMat c1 s1 * diagSL2 r * rotMat c2 s2) ∧
      ∀ r' : ℝ, 1 ≤ r' →
        (∃ c1 s1 c2 s2 : ℝ, c1 ^ 2 + s1 ^ 2 = 1 ∧ c2 ^ 2 + s2 ^ 2 = 1 ∧
          g.1 = rotMat c1 s1 * diagSL2 r' * rotMat c2 s2) → r' = r := by
  let a := g.1 0 0; let b := g.1 0 1; let c := g.1 1 0; let d := g.1 1 1
  have hdet : a * d - b * c = 1 := by have := g.prop; rwa [Matrix.det_fin_two] at this
  let T := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  have hT_ge2 : 2 ≤ T := by
    have : (a - d) ^ 2 + (b + c) ^ 2 ≥ 0 := by positivity
    dsimp [T]; nlinarith [hdet]
  let u := (T + Real.sqrt (T ^ 2 - 4)) / 2
  have hdisc_nn : 0 ≤ T ^ 2 - 4 := by nlinarith
  have hu_ge1 : 1 ≤ u := by
    have : 0 ≤ Real.sqrt (T ^ 2 - 4) := Real.sqrt_nonneg _; dsimp [u]; linarith
  let r := Real.sqrt u
  have hr_ge1 : 1 ≤ r := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hu_ge1
  have hr_pos : 0 < r := by linarith
  have hr2_eq : r ^ 2 = u := Real.sq_sqrt (by linarith)
  have hr_sum : r ^ 2 + r⁻¹ ^ 2 = T := by
    have hsq : Real.sqrt (T ^ 2 - 4) ^ 2 = T ^ 2 - 4 := Real.sq_sqrt hdisc_nn
    have hprod : u * ((T - Real.sqrt (T ^ 2 - 4)) / 2) = 1 := by dsimp [u]; nlinarith [hsq]
    have hinv : r⁻¹ ^ 2 = (T - Real.sqrt (T ^ 2 - 4)) / 2 := by
      rw [inv_pow, hr2_eq]; exact inv_eq_of_mul_eq_one_right hprod
    rw [hr2_eq, hinv]; dsimp [u]; ring
  have htr_id : ∀ (r' c1 s1 c2 s2 : ℝ), r' ≠ 0 → c1 ^ 2 + s1 ^ 2 = 1 → c2 ^ 2 + s2 ^ 2 = 1 →
      g.1 = rotMat c1 s1 * diagSL2 r' * rotMat c2 s2 → r' ^ 2 + r'⁻¹ ^ 2 = T := by
    intro r' c1 s1 c2 s2 hr' h1 h2 heq
    have hG : g.1.transpose * g.1 = rotMat c2 (-s2) * diagSL2 (r' ^ 2) * rotMat c2 s2 := by
      rw [heq]
      have hT1 : (rotMat c1 s1).transpose * rotMat c1 s1 = 1 := by
        ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
          rotMat, Matrix.of_apply, Matrix.one_apply]
        fin_cases i <;> fin_cases j <;> dsimp <;> first | linear_combination h1 | ring
      have hTd : (diagSL2 r').transpose = diagSL2 r' := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      have hT2 : (rotMat c2 s2).transpose = rotMat c2 (-s2) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]
      calc (rotMat c1 s1 * diagSL2 r' * rotMat c2 s2).transpose * (rotMat c1 s1 * diagSL2 r' * rotMat c2 s2)
          = (rotMat c2 s2).transpose * (diagSL2 r').transpose * ((rotMat c1 s1).transpose * rotMat c1 s1) * diagSL2 r' * rotMat c2 s2 := by
            simp only [Matrix.transpose_mul, mul_assoc]
        _ = rotMat c2 (-s2) * (diagSL2 r' * diagSL2 r') * rotMat c2 s2 := by
            rw [hT1, hTd, hT2, mul_one]; simp only [mul_assoc]
        _ = rotMat c2 (-s2) * diagSL2 (r' ^ 2) * rotMat c2 s2 := by
            congr 2; ext i j
            simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL2, Matrix.of_apply]
            fin_cases i <;> fin_cases j <;> simp [sq]
    have htr := congr_arg Matrix.trace hG
    have hL : (g.1.transpose * g.1).trace = T := by
      rw [Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, a, b, c, d, T]
      ring
    have hR : (rotMat c2 (-s2) * diagSL2 (r' ^ 2) * rotMat c2 s2).trace = r' ^ 2 + r'⁻¹ ^ 2 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, Matrix.of_apply, inv_pow]
      linear_combination (r' ^ 2 + (r' ^ 2)⁻¹) * h2
    linarith
  let G00 := a ^ 2 + c ^ 2
  let G01 := a * b + c * d
  let G11 := b ^ 2 + d ^ 2
  have hGtr : G00 + G11 = T := by dsimp [G00, G11, T]; ring
  have hGdet : G00 * G11 - G01 ^ 2 = 1 := by dsimp [G00, G01, G11]; linear_combination (a * d - b * c + 1) * hdet
  have heig : ∃ c2 s2 : ℝ, c2 ^ 2 + s2 ^ 2 = 1 ∧
      G00 * c2 - G01 * s2 = r ^ 2 * c2 ∧ G01 * c2 - G11 * s2 = -(r ^ 2 * s2) := by
    have hchar : (G00 - r ^ 2) * (G11 - r ^ 2) - G01 ^ 2 = 0 := by
      have hprod1 : r ^ 2 * (T - r ^ 2) = 1 := by
        have hTsub : T - r ^ 2 = r⁻¹ ^ 2 := by linarith [hr_sum]
        rw [hTsub, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hr_pos.ne')]
      linear_combination hGdet - r ^ 2 * hGtr - hprod1
    by_cases h01 : G01 = 0
    · by_cases h0 : G00 = r ^ 2
      · exact ⟨1, 0, by norm_num, by simp [h0], by simp [h01]⟩
      · have h1 : G11 = r ^ 2 := by
          have : (G00 - r ^ 2) * (G11 - r ^ 2) = 0 := by simpa [h01] using hchar
          exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h0))
        exact ⟨0, 1, by norm_num, by simp [h01], by simp [h1]⟩
    · let v0 := G01; let v1 := G00 - r ^ 2
      have hn : 0 < v0 ^ 2 + v1 ^ 2 := by positivity
      let L := Real.sqrt (v0 ^ 2 + v1 ^ 2)
      have hLp : 0 < L := Real.sqrt_pos.mpr hn
      have hL2 : L ^ 2 = v0 ^ 2 + v1 ^ 2 := Real.sq_sqrt (le_of_lt hn)
      refine ⟨v0 / L, v1 / L, by field_simp [hLp.ne']; linarith [hL2], ?_, ?_⟩
      · dsimp [v0, v1]; field_simp [hLp.ne']; ring
      · dsimp [v0, v1]; field_simp [hLp.ne']; linear_combination -hchar
  obtain ⟨c2, s2, hcs2, he0, he1⟩ := heig
  let K1 := g.1 * rotMat c2 (-s2) * diagSL2 r⁻¹
  have hK1_orth : K1.transpose * K1 = 1 := by
    have hGt : g.1.transpose * g.1 =
        Matrix.of fun i j : Fin 2 => match i, j with | 0, 0 => G00 | 0, 1 => G01 | 1, 0 => G01 | 1, 1 => G11 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [G00, G01, G11, a, b, c, d] <;> ring
    have hRGR : rotMat c2 s2 * (g.1.transpose * g.1) * rotMat c2 (-s2) = diagSL2 (r ^ 2) := by
      rw [hGt]; ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat, diagSL2, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> dsimp
      · linear_combination c2 * he0 - s2 * he1 + r ^ 2 * hcs2
      · linear_combination s2 * he0 + c2 * he1
      · linear_combination s2 * he0 + c2 * he1
      · have hsum_diag : (G00 * s2 ^ 2 + 2 * G01 * c2 * s2 + G11 * c2 ^ 2) +
            (G00 * c2 ^ 2 - 2 * G01 * c2 * s2 + G11 * s2 ^ 2) = T := by
          linear_combination (G00 + G11) * hcs2 + hGtr
        have htop : G00 * c2 ^ 2 - 2 * G01 * c2 * s2 + G11 * s2 ^ 2 = r ^ 2 := by
          linear_combination c2 * he0 - s2 * he1 + r ^ 2 * hcs2
        have hinv : (r ^ 2)⁻¹ = r⁻¹ ^ 2 := (inv_pow r 2).symm
        rw [hinv]; linarith [hsum_diag, htop, hr_sum]
    have hT2 : (rotMat c2 (-s2)).transpose = rotMat c2 s2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat]
    have hTd : (diagSL2 r⁻¹).transpose = diagSL2 r⁻¹ := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    calc K1.transpose * K1
        = diagSL2 r⁻¹ * (rotMat c2 s2 * (g.1.transpose * g.1) * rotMat c2 (-s2)) * diagSL2 r⁻¹ := by
            dsimp [K1]; simp only [Matrix.transpose_mul, hT2, hTd, mul_assoc]
      _ = diagSL2 r⁻¹ * diagSL2 (r ^ 2) * diagSL2 r⁻¹ := by rw [hRGR]
      _ = 1 := by
            ext i j
            simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL2, Matrix.of_apply, Matrix.one_apply]
            fin_cases i <;> fin_cases j <;> simp <;> field_simp [hr_pos.ne']
  have hK1_det : K1.det = 1 := by
    dsimp [K1]; rw [Matrix.det_mul, Matrix.det_mul, g.prop,
      show (rotMat c2 (-s2)).det = 1 by rw [Matrix.det_fin_two]; dsimp [rotMat]; linarith [hcs2],
      show (diagSL2 r⁻¹).det = 1 by rw [Matrix.det_fin_two]; dsimp [diagSL2]; simp [hr_pos.ne']]
    ring
  let c1 := K1 0 0; let s1 := K1 1 0
  have hcs1 : c1 ^ 2 + s1 ^ 2 = 1 := by
    have := congr_fun (congr_fun hK1_orth 0) 0
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply, ite_true] at this
    dsimp [c1, s1]; linarith
  have hK1_eq : K1 = rotMat c1 s1 := by
    have h01_orth : c1 * K1 0 1 + s1 * K1 1 1 = 0 := by
      have := congr_fun (congr_fun hK1_orth 0) 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply] at this
      dsimp [c1, s1]; simpa using this
    have hd : c1 * K1 1 1 - K1 0 1 * s1 = 1 := by dsimp [c1, s1]; rwa [Matrix.det_fin_two] at hK1_det
    have h01 : K1 0 1 = -s1 := by linear_combination c1 * h01_orth - s1 * hd - K1 0 1 * hcs1
    have h11 : K1 1 1 = c1 := by linear_combination s1 * h01_orth + c1 * hd - K1 1 1 * hcs1
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat, c1, s1, h01, h11]
  have hfac : g.1 = rotMat c1 s1 * diagSL2 r * rotMat c2 s2 := by
    rw [← hK1_eq]; dsimp [K1]
    have hdd : diagSL2 r⁻¹ * diagSL2 r = 1 := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, diagSL2, Matrix.of_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [hr_pos.ne']
    have hRR : rotMat c2 (-s2) * rotMat c2 s2 = 1 := by
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, rotMat, Matrix.of_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> dsimp <;> first | linear_combination hcs2 | ring
    symm
    calc g.1 * rotMat c2 (-s2) * diagSL2 r⁻¹ * diagSL2 r * rotMat c2 s2
        = g.1 * rotMat c2 (-s2) * (diagSL2 r⁻¹ * diagSL2 r) * rotMat c2 s2 := by simp only [mul_assoc]
      _ = g.1 * (rotMat c2 (-s2) * rotMat c2 s2) := by rw [hdd, mul_one, mul_assoc]
      _ = g.1 := by rw [hRR, mul_one]
  refine ⟨r, hr_ge1, ⟨c1, s1, c2, s2, hcs1, hcs2, hfac⟩, ?_⟩
  rintro r' hr' ⟨c1', s1', c2', s2', h1', h2', hf'⟩
  have heq := (htr_id r' c1' s1' c2' s2' (by linarith) h1' h2' hf').trans hr_sum.symm
  have hfac' : (r' ^ 2 - r ^ 2) * (r' ^ 2 * r ^ 2 - 1) = 0 := by
    have hr'n : r' ^ 2 ≠ 0 := by positivity
    have hrn : r ^ 2 ≠ 0 := by positivity
    field_simp [inv_pow, hr'n, hrn] at heq
    linear_combination heq
  rcases mul_eq_zero.mp hfac' with h1 | h2
  · have hsq : r' ^ 2 = r ^ 2 := sub_eq_zero.mp h1
    have hdiff : (r' - r) * (r' + r) = 0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith))
  · have hprod1 : r' ^ 2 * r ^ 2 = 1 := sub_eq_zero.mp h2
    have hr'1 : 1 ≤ r' ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hr' hr'
    have hr1 : 1 ≤ r ^ 2 := by rw [sq]; exact one_le_mul_of_one_le_of_one_le hr_ge1 hr_ge1
    have hr'eq : r' ^ 2 = 1 := by
      by_contra hne
      have hgt : 1 < r' ^ 2 := lt_of_le_of_ne hr'1 (Ne.symm hne)
      have hmul : 1 < r' ^ 2 * r ^ 2 := calc
        1 = 1 * 1 := (one_mul 1).symm
        _ < r' ^ 2 * 1 := by linarith
        _ ≤ r' ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left hr1 (by positivity)
      linarith
    have hreq : r ^ 2 = 1 := by rw [hr'eq, one_mul] at hprod1; exact hprod1
    have hsq : r' ^ 2 = r ^ 2 := hr'eq.trans hreq.symm
    have hdiff : (r' - r) * (r' + r) = 0 := by linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by linarith))

private lemma bruhat_part (k : Type) [Field k] (g : Matrix.SpecialLinearGroup (Fin 2) k) :
    (g.1 1 0 = 0 ∧ ¬ ∃ b1 b2 : Matrix.SpecialLinearGroup (Fin 2) k,
      b1.1 1 0 = 0 ∧ b2.1 1 0 = 0 ∧ g.1 = b1.1 * weylSL2 k * b2.1) ∨
    (g.1 1 0 ≠ 0 ∧ ∃ b1 b2 : Matrix.SpecialLinearGroup (Fin 2) k,
      b1.1 1 0 = 0 ∧ b2.1 1 0 = 0 ∧ g.1 = b1.1 * weylSL2 k * b2.1) := by
  by_cases hc : g.1 1 0 = 0
  · left; refine ⟨hc, ?_⟩
    rintro ⟨b1, b2, h1, h2, he⟩
    have hv := congr_fun (congr_fun he 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, weylSL2, Matrix.of_apply, h1, h2, hc] at hv
    have hd1 : b1.1 0 0 * b1.1 1 1 = 1 := by
      have := b1.prop; rw [Matrix.det_fin_two, h1] at this; simpa using this
    have hd2 : b2.1 0 0 * b2.1 1 1 = 1 := by
      have := b2.prop; rw [Matrix.det_fin_two, h2] at this; simpa using this
    have : b1.1 1 1 * b2.1 0 0 = 0 := by simpa using hv.symm
    rcases mul_eq_zero.mp this with hb1 | hb2
    · simp [hb1] at hd1
    · simp [hb2] at hd2
  · right; refine ⟨hc, ?_⟩
    let a := g.1 0 0; let b := g.1 0 1; let c := g.1 1 0; let d := g.1 1 1
    have hdet : a * d - b * c = 1 := by have := g.prop; rwa [Matrix.det_fin_two] at this
    let b1 : Matrix.SpecialLinearGroup (Fin 2) k :=
      ⟨Matrix.of fun i j => match i, j with | 0, 0 => c⁻¹ | 0, 1 => a | 1, 0 => 0 | 1, 1 => c,
       by rw [Matrix.det_fin_two]; simp; exact inv_mul_cancel₀ hc⟩
    let b2 : Matrix.SpecialLinearGroup (Fin 2) k :=
      ⟨Matrix.of fun i j => match i, j with | 0, 0 => 1 | 0, 1 => c⁻¹ * d | 1, 0 => 0 | 1, 1 => 1,
       by simp [Matrix.det_fin_two]⟩
    refine ⟨b1, b2, rfl, rfl, ?_⟩
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, b1, b2, weylSL2, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.isValue] <;>
      simp only [Fin.zero_eta, Fin.mk_one, mul_zero, mul_one, add_zero, zero_add]
    · change a = _; field_simp [hc]
    · change b = _; simp only [mul_neg, mul_one]; rw [show a * (c⁻¹ * d) + -c⁻¹ = (a * d - 1) / c by field_simp [hc]; ring, eq_div_iff hc]; linear_combination -hdet
    · change c = _; field_simp [hc]
    · change d = _; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]; ring

end OMAMo445499Proof

theorem OMA.solution : type_of% @OMA.S_mo_445499.main :=
  ⟨OMAMo445499Proof.jc_part, OMAMo445499Proof.iwasawa_part, OMAMo445499Proof.cartan_part, OMAMo445499Proof.bruhat_part⟩
