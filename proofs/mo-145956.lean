import OMAStatements.S_mo_145956
import Mathlib

namespace OMA.P_mo_145956

open OMA.S_mo_145956

private lemma hurwitz_min (p q r : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hlt : (1 : ℚ) / p + 1 / q + 1 / r < 1) : (1 : ℚ) / 42 ≤ 1 - 1 / p - 1 / q - 1 / r := by
  have hp_pos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hr_pos : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
  suffices h : (1 : ℚ) / p + 1 / q + 1 / r ≤ 41 / 42 by linarith
  by_cases hp2 : p = 2
  · subst hp2
    have hq_ge3 : 3 ≤ q := by
      by_contra h
      have hq2 : q = 2 := by omega
      subst hq2
      have : (0 : ℚ) < 1 / r := one_div_pos.mpr hr_pos
      norm_num at hlt; linarith
    by_cases hq3 : q = 3
    · subst hq3
      have hr7 : 7 ≤ r := by
        by_contra h
        push Not at h
        interval_cases r <;> norm_num at hlt
      have : (1 : ℚ) / r ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr7)
      linarith
    · by_cases hq4 : q = 4
      · subst hq4
        have hr5 : 5 ≤ r := by
          by_contra h
          push Not at h
          interval_cases r <;> norm_num at hlt
        have : (1 : ℚ) / r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr5)
        linarith
      · have hq5 : 5 ≤ q := by omega
        have hr5 : 5 ≤ r := by omega
        have h1 : (1 : ℚ) / q ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq5)
        have h2 : (1 : ℚ) / r ≤ 1 / 5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr5)
        linarith
  · by_cases hp3 : p = 3
    · subst hp3
      by_cases hq3 : q = 3
      · subst hq3
        have hr4 : 4 ≤ r := by
          by_contra h
          push Not at h
          interval_cases r <;> norm_num at hlt
        have : (1 : ℚ) / r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr4)
        linarith
      · have hq4 : 4 ≤ q := by omega
        have hr4 : 4 ≤ r := by omega
        have h1 : (1 : ℚ) / q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq4)
        have h2 : (1 : ℚ) / r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr4)
        linarith
    · have hp4 : 4 ≤ p := by omega
      have hq4 : 4 ≤ q := by omega
      have hr4 : 4 ≤ r := by omega
      have h1 : (1 : ℚ) / p ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp4)
      have h2 : (1 : ℚ) / q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq4)
      have h3 : (1 : ℚ) / r ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr4)
      linarith

private lemma split_quat_equiv (a b : ℝ) (ha : a < 0) (hb : 0 < b) :
    Nonempty (QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  have hs_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hs_ne : Real.sqrt b ≠ 0 := ne_of_gt hs_pos
  have ha_ne : a ≠ 0 := ne_of_lt ha
  have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt (le_of_lt hb)
  let s := Real.sqrt b
  let toM : QuaternionAlgebra ℝ a 0 b → Matrix (Fin 2) (Fin 2) ℝ := fun z =>
    Matrix.of ![![z.re + z.imJ * s, a * (z.imI - z.imK * s)],
      ![z.imI + z.imK * s, z.re - z.imJ * s]]
  let invM : Matrix (Fin 2) (Fin 2) ℝ → QuaternionAlgebra ℝ a 0 b := fun M =>
    ⟨(M 0 0 + M 1 1) / 2,
     (M 1 0 + M 0 1 / a) / 2,
     (M 0 0 - M 1 1) / (2 * s),
     (M 1 0 - M 0 1 / a) / (2 * s)⟩
  let fHom : QuaternionAlgebra ℝ a 0 b →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := toM
      map_one' := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [toM, Matrix.one_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one]
      map_mul' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_mul_mk]
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [toM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
             Fin.zero_eta, Fin.mk_one,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
             s, zero_mul, mul_zero, add_zero, zero_add, Fin.isValue];
           ring_nf; try simp only [Real.sq_sqrt (le_of_lt hb)]; ring)
      map_zero' := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one]
      map_add' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        ext i j; fin_cases i <;> fin_cases j <;>
          (simp only [toM, Matrix.add_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
             QuaternionAlgebra.mk_add_mk, Fin.isValue]; ring)
      commutes' := fun r => by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [toM, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
            Matrix.of_apply, QuaternionAlgebra.smul_mk, Fin.zero_eta, Fin.mk_one] }
  have hleft : Function.LeftInverse invM fHom := by
    rintro ⟨z0, z1, z2, z3⟩
    change invM (toM ⟨z0, z1, z2, z3⟩) = ⟨z0, z1, z2, z3⟩
    exact QuaternionAlgebra.ext
      (by simp only [invM, toM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, s, Fin.isValue]; field_simp [hs_ne, ha_ne]; ring)
      (by simp only [invM, toM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, s, Fin.isValue]; field_simp [hs_ne, ha_ne]; ring)
      (by simp only [invM, toM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, s, Fin.isValue]; field_simp [hs_ne, ha_ne]; ring)
      (by simp only [invM, toM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, s, Fin.isValue]; field_simp [hs_ne, ha_ne]; ring)
  have hright : Function.RightInverse invM fHom := by
    intro M
    change toM (invM M) = M
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [invM, toM, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
         Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, s, Fin.isValue];
       field_simp [hs_ne, ha_ne]; ring)
  exact ⟨AlgEquiv.ofBijective fHom ⟨hleft.injective, hright.surjective⟩⟩

private lemma ramified_quat_isUnit (a b : ℝ) (ha : a < 0) (hb : b < 0)
    (z : QuaternionAlgebra ℝ a 0 b) (hz : z ≠ 0) : IsUnit z := by
  let n : ℝ := z.re ^ 2 - a * z.imI ^ 2 - b * z.imJ ^ 2 + a * b * z.imK ^ 2
  have hn_pos : 0 < n := by
    by_contra h
    push Not at h
    have hab : 0 < a * b := mul_pos_of_neg_of_neg ha hb
    have h1 : 0 ≤ z.re ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (-a) * z.imI ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h3 : 0 ≤ (-b) * z.imJ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h4 : 0 ≤ (a * b) * z.imK ^ 2 := mul_nonneg hab.le (sq_nonneg _)
    have hn_eq : n = z.re ^ 2 + (-a) * z.imI ^ 2 + (-b) * z.imJ ^ 2 + (a * b) * z.imK ^ 2 := by
      dsimp only [n]; ring
    have hre : z.re = 0 := sq_eq_zero_iff.mp (by linarith)
    have himI : z.imI = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (-a) * z.imI ^ 2 = 0)).resolve_left (by linarith))
    have himJ : z.imJ = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (-b) * z.imJ ^ 2 = 0)).resolve_left (by linarith))
    have himK : z.imK = 0 := sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (by linarith : (a * b) * z.imK ^ 2 = 0)).resolve_left hab.ne')
    exact hz (by ext <;> assumption)
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  rcases z with ⟨z0, z1, z2, z3⟩
  let w : QuaternionAlgebra ℝ a 0 b := ⟨z0 / n, -z1 / n, -z2 / n, -z3 / n⟩
  have hzw : (⟨z0, z1, z2, z3⟩ : QuaternionAlgebra ℝ a 0 b) * w = 1 := by
    dsimp only [w]
    rw [QuaternionAlgebra.mk_mul_mk]
    exact QuaternionAlgebra.ext (by dsimp [n] at *; field_simp [hn_ne]; ring)
      (by dsimp; field_simp [hn_ne]; ring)
      (by dsimp; field_simp [hn_ne]; ring)
      (by dsimp; field_simp [hn_ne]; ring)
  have hwz : w * (⟨z0, z1, z2, z3⟩ : QuaternionAlgebra ℝ a 0 b) = 1 := by
    dsimp only [w]
    rw [QuaternionAlgebra.mk_mul_mk]
    exact QuaternionAlgebra.ext (by dsimp [n] at *; field_simp [hn_ne]; ring)
      (by dsimp; field_simp [hn_ne]; ring)
      (by dsimp; field_simp [hn_ne]; ring)
      (by dsimp; field_simp [hn_ne]; ring)
  exact ⟨⟨⟨z0, z1, z2, z3⟩, w, hzw, hwz⟩, rfl⟩

private lemma s2_sq : s2 * s2 = (2 : QSqrt2) := by
  ext <;> simp [s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]

private lemma quat_iso_m3_m1 :
    Nonempty (QuaternionAlgebra QSqrt2 (-3) 0 s2 ≃ₐ[QSqrt2] QuaternionAlgebra QSqrt2 (-1) 0 s2) := by
  let a : QSqrt2 := ⟨1, 1 / 3⟩
  let b : QSqrt2 := ⟨2 / 3, 1 / 3⟩
  let φ' : QuaternionAlgebra QSqrt2 (-3) 0 s2 → QuaternionAlgebra QSqrt2 (-1) 0 s2 := fun z =>
    ⟨z.re,
     (3 + s2) * z.imI + (2 + s2) * s2 * z.imK,
     z.imJ,
     (2 + s2) * z.imI + (3 + s2) * z.imK⟩
  let ψ' : QuaternionAlgebra QSqrt2 (-1) 0 s2 → QuaternionAlgebra QSqrt2 (-3) 0 s2 := fun z =>
    ⟨z.re,
     a * z.imI - b * s2 * z.imK,
     z.imJ,
     -b * z.imI + a * z.imK⟩
  let fHom : QuaternionAlgebra QSqrt2 (-3) 0 s2 →ₐ[QSqrt2] QuaternionAlgebra QSqrt2 (-1) 0 s2 :=
    { toFun := φ'
      map_one' := by
        exact QuaternionAlgebra.ext
          (by ext <;> simp [φ', QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
          (by ext <;> simp [φ', QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
          (by ext <;> simp [φ', QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
          (by ext <;> simp [φ', QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
      map_mul' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_mul_mk]
        dsimp only [φ']
        rw [QuaternionAlgebra.mk_mul_mk]
        have hs2 : s2 * s2 = 2 := s2_sq
        have hs2_2 : s2 ^ 2 = 2 := by rw [sq, hs2]
        have hs2_3 : s2 ^ 3 = 2 * s2 := by rw [pow_succ, hs2_2]
        have hs2_4 : s2 ^ 4 = 4 := by rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hs2_2]; norm_num
        exact QuaternionAlgebra.ext
          (by ring_nf; simp only [hs2_4, hs2_3, hs2_2]; try ring)
          (by ring_nf)
          (by ring_nf; simp only [hs2_3, hs2_2]; try ring)
          (by ring_nf)
      map_zero' := by ext <;> simp [φ']
      map_add' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_add_mk]
        dsimp only [φ']
        rw [QuaternionAlgebra.mk_add_mk]
        exact QuaternionAlgebra.ext rfl (by ring) rfl (by ring)
      commutes' := fun r => by
        exact QuaternionAlgebra.ext
          (by simp [φ', Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk])
          (by simp [φ', Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk])
          (by simp [φ', Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk])
          (by simp [φ', Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk]) }
  have hleft : Function.LeftInverse ψ' fHom := by
    rintro ⟨z0, z1, z2, z3⟩
    have hab1 : a * (3 + s2) - b * s2 * (2 + s2) = 1 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    have hab2 : a * ((2 + s2) * s2) - b * s2 * (3 + s2) = 0 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    have hab3 : -b * (3 + s2) + a * (2 + s2) = 0 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    have hab4 : -b * ((2 + s2) * s2) + a * (3 + s2) = 1 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    change ψ' (φ' ⟨z0, z1, z2, z3⟩) = ⟨z0, z1, z2, z3⟩
    dsimp only [φ', ψ']
    exact QuaternionAlgebra.ext rfl
      (by linear_combination z1 * hab1 + z3 * hab2)
      rfl
      (by linear_combination z1 * hab3 + z3 * hab4)
  have hright : Function.RightInverse ψ' fHom := by
    rintro ⟨z0, z1, z2, z3⟩
    have hab1 : (3 + s2) * a - (2 + s2) * s2 * b = 1 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    have hab2 : -(3 + s2) * (b * s2) + (2 + s2) * s2 * a = 0 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    have hab3 : (2 + s2) * a - (3 + s2) * b = 0 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.im_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    have hab4 : -(2 + s2) * (b * s2) + (3 + s2) * a = 1 := by
      ext <;> simp only [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
        QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_neg,
        QuadraticAlgebra.im_neg, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> norm_num
    change φ' (ψ' ⟨z0, z1, z2, z3⟩) = ⟨z0, z1, z2, z3⟩
    dsimp only [φ', ψ']
    exact QuaternionAlgebra.ext rfl
      (by linear_combination z1 * hab1 + z3 * hab2)
      rfl
      (by linear_combination z1 * hab3 + z3 * hab4)
  exact ⟨AlgEquiv.ofBijective fHom ⟨hleft.injective, hright.surjective⟩⟩

private lemma quat_iso_s_sm1 :
    Nonempty (QuaternionAlgebra QSqrt2 (-1) 0 s2 ≃ₐ[QSqrt2] QuaternionAlgebra QSqrt2 (-1) 0 (s2 - 1)) := by
  let a : QSqrt2 := ⟨1, 1 / 2⟩
  let b : QSqrt2 := ⟨0, 1 / 2⟩
  let c : QSqrt2 := ⟨1 / 2, 0⟩
  let d : QSqrt2 := ⟨-1 / 2, 1 / 2⟩
  let φ : QuaternionAlgebra QSqrt2 (-1) 0 s2 → QuaternionAlgebra QSqrt2 (-1) 0 (s2 - 1) := fun z =>
    ⟨z.re,
     z.imI,
     a * z.imJ + b * z.imK,
     -b * z.imJ + a * z.imK⟩
  let ψ : QuaternionAlgebra QSqrt2 (-1) 0 (s2 - 1) → QuaternionAlgebra QSqrt2 (-1) 0 s2 := fun z =>
    ⟨z.re,
     z.imI,
     c * z.imJ - d * z.imK,
     d * z.imJ + c * z.imK⟩
  let fHom : QuaternionAlgebra QSqrt2 (-1) 0 s2 →ₐ[QSqrt2] QuaternionAlgebra QSqrt2 (-1) 0 (s2 - 1) :=
    { toFun := φ
      map_one' := by
        exact QuaternionAlgebra.ext
          (by ext <;> simp [φ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
          (by ext <;> simp [φ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
          (by ext <;> simp [φ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
          (by ext <;> simp [φ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one])
      map_mul' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_mul_mk]
        dsimp only [φ]
        rw [QuaternionAlgebra.mk_mul_mk]
        have hrel : (a * a + b * b) * (s2 - 1) = s2 := by
          ext <;> simp [a, b, s2, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
            QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, QuadraticAlgebra.re_mul,
            QuadraticAlgebra.im_mul] <;> ring
        exact QuaternionAlgebra.ext
          (by linear_combination (z2 * w2 + z3 * w3) * (-hrel))
          (by linear_combination (z2 * w3 - z3 * w2) * hrel)
          (by ring)
          (by ring)
      map_zero' := by ext <;> simp [φ]
      map_add' := fun z w => by
        rcases z with ⟨z0, z1, z2, z3⟩
        rcases w with ⟨w0, w1, w2, w3⟩
        rw [QuaternionAlgebra.mk_add_mk]
        dsimp only [φ]
        rw [QuaternionAlgebra.mk_add_mk]
        exact QuaternionAlgebra.ext rfl rfl (by ring) (by ring)
      commutes' := fun r => by
        exact QuaternionAlgebra.ext
          (by simp [φ, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk])
          (by simp [φ, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk])
          (by simp [φ, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk])
          (by simp [φ, Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.smul_mk]) }
  have hleft : Function.LeftInverse ψ fHom := by
    rintro ⟨z0, z1, z2, z3⟩
    have h1 : c * a + d * b = 1 := by
      ext <;> simp [a, b, c, d, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    have h2 : c * b - d * a = 0 := by
      ext <;> simp [a, b, c, d, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    change ψ (φ ⟨z0, z1, z2, z3⟩) = ⟨z0, z1, z2, z3⟩
    dsimp only [φ, ψ]
    exact QuaternionAlgebra.ext rfl rfl
      (by linear_combination z2 * h1 + z3 * h2)
      (by linear_combination -z2 * h2 + z3 * h1)
  have hright : Function.RightInverse ψ fHom := by
    rintro ⟨z0, z1, z2, z3⟩
    have h1 : a * c + b * d = 1 := by
      ext <;> simp [a, b, c, d, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
        QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    have h2 : b * c - a * d = 0 := by
      ext <;> simp [a, b, c, d, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring
    change φ (ψ ⟨z0, z1, z2, z3⟩) = ⟨z0, z1, z2, z3⟩
    dsimp only [φ, ψ]
    exact QuaternionAlgebra.ext rfl rfl
      (by linear_combination z2 * h1 + z3 * h2)
      (by linear_combination -z2 * h2 + z3 * h1)
  exact ⟨AlgEquiv.ofBijective fHom ⟨hleft.injective, hright.surjective⟩⟩

private lemma poly237_irred : Irreducible poly237 := by
  have hdeg : poly237.natDegree = 3 := by
    unfold poly237
    compute_degree!
  have hmonic : poly237.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    unfold poly237
    simp [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [hdeg]; norm_num) (by rw [hdeg])).mpr ?_
  apply Multiset.eq_zero_of_forall_notMem
  intro r hr
  have hroot : poly237.eval r = 0 := (Polynomial.mem_roots hmonic.ne_zero).mp hr
  have hval : r ^ 3 - r ^ 2 - 2 * r + 1 = 0 := by
    simpa [poly237] using hroot
  have hnum : r.num ∣ (1 : ℤ) := by
    have hmul := congrArg (fun q : ℚ => q * (r.den : ℚ) ^ 3) hval
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r.pos)
    have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr_eq] at hmul
    field_simp [hden_ne] at hmul
    have hint : r.num ^ 3 - r.num ^ 2 * r.den - 2 * r.num * r.den ^ 2 + r.den ^ 3 = 0 := by
      have : ((r.num ^ 3 - r.num ^ 2 * r.den - 2 * r.num * r.den ^ 2 + r.den ^ 3 : ℤ) : ℚ) = 0 := by
        push_cast; linear_combination hmul
      exact_mod_cast this
    have hd_num : r.num ∣ (r.den : ℤ) ^ 3 :=
      ⟨-(r.num ^ 2 - r.num * r.den - 2 * r.den ^ 2), by linarith⟩
    have hcop : IsCoprime r.num (r.den : ℤ) := by
      exact_mod_cast Int.isCoprime_iff_nat_coprime.mpr r.reduced
    exact (hcop.pow_right (n := 3)).dvd_of_dvd_mul_right (by simpa using hd_num)
  have hden : (r.den : ℤ) ∣ (1 : ℤ) := by
    have hmul := congrArg (fun q : ℚ => q * (r.den : ℚ) ^ 3) hval
    have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt r.pos)
    have hr_eq : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr_eq] at hmul
    field_simp [hden_ne] at hmul
    have hint : r.num ^ 3 - r.num ^ 2 * r.den - 2 * r.num * r.den ^ 2 + r.den ^ 3 = 0 := by
      have : ((r.num ^ 3 - r.num ^ 2 * r.den - 2 * r.num * r.den ^ 2 + r.den ^ 3 : ℤ) : ℚ) = 0 := by
        push_cast; linear_combination hmul
      exact_mod_cast this
    have hd_den : (r.den : ℤ) ∣ r.num ^ 3 :=
      ⟨r.num ^ 2 + 2 * r.num * r.den - r.den ^ 2, by linarith⟩
    have hcop : IsCoprime (r.den : ℤ) r.num := by
      exact_mod_cast (Int.isCoprime_iff_nat_coprime.mpr r.reduced).symm
    exact (hcop.pow_right (n := 3)).dvd_of_dvd_mul_right (by simpa using hd_den)
  have hden1 : r.den = 1 := by
    have := Int.eq_one_of_dvd_one (by positivity) hden
    exact_mod_cast this
  have hr_cases : r = 1 ∨ r = -1 := by
    have h := Int.isUnit_iff.mp (isUnit_of_dvd_one hnum)
    rcases h with hn | hn
    · left; rw [← Rat.num_div_den r, hn, hden1]; norm_num
    · right; rw [← Rat.num_div_den r, hn, hden1]; norm_num
  rcases hr_cases with rfl | rfl <;> norm_num at hval

end OMA.P_mo_145956

open OMA.P_mo_145956 OMA.S_mo_145956 in
theorem OMA.solution : type_of% @OMA.S_mo_145956.main := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num, hurwitz_min⟩, ?_, ?_, ?_⟩
  · -- (2,3,7) cubic + 3 real roots + split/ramified
    let f : ℝ → ℝ := fun x => x ^ 3 - x ^ 2 - 2 * x + 1
    have hcont : Continuous f := by fun_prop
    obtain ⟨η₃, hη₃_mem, hη₃_eq⟩ := intermediate_value_Ioo (a := (-2 : ℝ)) (b := -1) (by norm_num)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f (-2)) (f (-1)) by norm_num [f])
    obtain ⟨η₂, hη₂_mem, hη₂_eq⟩ := intermediate_value_Ioo' (a := (0 : ℝ)) (b := 1) (by norm_num)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 1) (f 0) by norm_num [f])
    obtain ⟨η₁, hη₁_mem, hη₁_eq⟩ := intermediate_value_Ioo (a := (1 : ℝ)) (b := 2) (by norm_num)
      hcont.continuousOn (show (0 : ℝ) ∈ Set.Ioo (f 1) (f 2) by norm_num [f])
    have hη₁_pos : 0 < η₁ ^ 2 - 3 := by
      have : (7 : ℝ) / 4 < η₁ := by
        by_contra h; push Not at h
        have hfac : f η₁ = (η₁ - 7 / 4) * (η₁ ^ 2 + 3 / 4 * η₁ - 11 / 16) - 13 / 64 := by
          dsimp only [f]; ring
        have hq : 0 < η₁ ^ 2 + 3 / 4 * η₁ - 11 / 16 := by nlinarith [hη₁_mem.1]
        have hlt : f η₁ < 0 := by rw [hfac]; nlinarith [h, hq]
        linarith
      nlinarith
    have hη₂_neg : η₂ ^ 2 - 3 < 0 := by nlinarith [hη₂_mem.1, hη₂_mem.2]
    have hη₃_neg : η₃ ^ 2 - 3 < 0 := by
      have : -(3 : ℝ) / 2 < η₃ := by
        by_contra h; push Not at h
        have hfac : f η₃ = (η₃ + 3 / 2) * (η₃ ^ 2 - 5 / 2 * η₃ + 7 / 4) - 13 / 8 := by
          dsimp only [f]; ring
        have hq : 0 < η₃ ^ 2 - 5 / 2 * η₃ + 7 / 4 := by nlinarith [h]
        have hlt : f η₃ < 0 := by rw [hfac]; nlinarith [h, hq]
        linarith
      nlinarith [hη₃_mem.2]
    exact ⟨poly237_irred, η₁, η₂, η₃, hη₃_mem, hη₂_mem, hη₁_mem, hη₁_eq, hη₂_eq, hη₃_eq,
      split_quat_equiv (-1) (η₁ ^ 2 - 3) (by norm_num) hη₁_pos,
      ramified_quat_isUnit (-1) (η₂ ^ 2 - 3) (by norm_num) hη₂_neg,
      ramified_quat_isUnit (-1) (η₃ ^ 2 - 3) (by norm_num) hη₃_neg⟩
  · -- (2,3,8) and (3,3,4) quaternion algebras over Q(sqrt 2)
    have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    exact ⟨quat_iso_m3_m1, quat_iso_s_sm1,
      split_quat_equiv (-3) (Real.sqrt 2) (by norm_num) hs_pos,
      ramified_quat_isUnit (-3) (-Real.sqrt 2) (by norm_num) (by linarith)⟩
  · -- Explicit SL(2, R) realization of Delta(3,3,4) <| Delta(2,3,8)
    set s := Real.sqrt 2
    set b := Real.sqrt (3 * s)
    set c := Real.sqrt (4 * (2 + s))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_sq : s * s = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : s ^ 2 = 2 := by rw [sq, hs_sq]
    have hs3 : s ^ 3 = 2 * s := by rw [pow_succ, hs2]
    have hb_sq : b * b = 3 * s := Real.mul_self_sqrt (by linarith)
    have hb2 : b ^ 2 = 3 * s := by rw [sq, hb_sq]
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hc_sq : c * c = 4 * (2 + s) := Real.mul_self_sqrt (by linarith)
    have hc2 : c ^ 2 = 4 * (2 + s) := by rw [sq, hc_sq]
    have hU1_00 : matU1 0 0 = 0 := rfl
    have hU1_01 : matU1 0 1 = -3 := rfl
    have hU1_10 : matU1 1 0 = 1 := rfl
    have hU1_11 : matU1 1 1 = 0 := rfl
    have hU2_00 : matU2 0 0 = (2 / 3) * b := rfl
    have hU2_01 : matU2 0 1 = -(2 * s + 1) := rfl
    have hU2_10 : matU2 1 0 = (2 * s + 1) / 3 := rfl
    have hU2_11 : matU2 1 1 = -(2 / 3) * b := rfl
    have hX_ent : ∀ i j, matX i j = (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j + matU1 i j) :=
      fun _ _ => rfl
    have hY_ent : ∀ i j, matY i j = (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j + matU2 i j) :=
      fun _ _ => rfl
    have hG_ent : ∀ i j, matG i j = (1 / c) * (matU1 i j + matU2 i j) :=
      fun _ _ => rfl
    have hu1_sq : matU1 * matU1 = (-3 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          hU1_00, hU1_01, hU1_10, hU1_11, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          if_true, if_false, zero_ne_one, one_ne_zero]; norm_num)
    have hu2_sq : matU2 * matU2 = (-3 : ℝ) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          hU2_00, hU2_01, hU2_10, hU2_11, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
          if_true, if_false, zero_ne_one, one_ne_zero]; ring_nf; try simp only [hb2]; try ring_nf;
         try simp only [hs2]; try ring)
    have hXdet : matX.det = 1 := by
      rw [Matrix.det_fin_two]; simp only [hX_ent, hU1_00, hU1_01, hU1_10, hU1_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; norm_num
    have hYdet : matY.det = 1 := by
      rw [Matrix.det_fin_two]; simp only [hY_ent, hU2_00, hU2_01, hU2_10, hU2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; ring_nf; simp only [hb2]; ring_nf;
        simp only [hs2]; ring
    have hGsq : matG * matG = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
          hG_ent, hU1_00, hU1_01, hU1_10, hU1_11, hU2_00, hU2_01, hU2_10, hU2_11,
          Matrix.neg_apply, Matrix.one_apply, if_true, if_false, zero_ne_one, one_ne_zero];
         field_simp [hc_ne]; ring_nf; try simp only [hb2, hc2]; try ring_nf;
         try simp only [hs2]; try ring)
    have hGdet : matG.det = 1 := by
      rw [Matrix.det_fin_two]; simp only [hG_ent, hU1_00, hU1_01, hU1_10, hU1_11,
        hU2_00, hU2_01, hU2_10, hU2_11]; field_simp [hc_ne]; ring_nf; simp only [hb2, hc2]; ring_nf;
        simp only [hs2]; ring
    have hGinv : matG⁻¹ = -matG := by
      have hmul : (-matG) * matG = 1 := by rw [neg_mul, hGsq, neg_neg]
      exact Matrix.inv_eq_left_inv hmul
    have hCH : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, M.det = 1 → M * M = M.trace • M - 1 := by
      intro M hdet
      have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := (Matrix.det_fin_two M).symm.trans hdet
      have ht : M.trace = M 0 0 + M 1 1 := by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp only [Matrix.sub_apply, Matrix.smul_apply,
           Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
           if_true, if_false, zero_ne_one, one_ne_zero, ht])
      · linear_combination -hd
      · ring
      · ring
      · linear_combination -hd
    have hXtr : matX.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hX_ent, hU1_00, hU1_11,
        Matrix.one_apply_eq]; norm_num
    have hYtr : matY.trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, hY_ent, hU2_00, hU2_11,
        Matrix.one_apply_eq]; ring
    have hX3 : matX ^ 3 = -1 := by
      have hX2 : matX * matX = matX - 1 := by simpa [hXtr] using hCH matX hXdet
      rw [pow_succ, pow_succ, pow_one, hX2, sub_mul, one_mul, hX2]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hY3 : matY ^ 3 = -1 := by
      have hY2 : matY * matY = matY - 1 := by simpa [hYtr] using hCH matY hYdet
      rw [pow_succ, pow_succ, pow_one, hY2, sub_mul, one_mul, hY2]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hXY_tr : (matX * matY).trace = -s := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        hX_ent, hY_ent, hU1_00, hU1_01, hU1_10, hU1_11, hU2_00, hU2_01, hU2_10, hU2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]; ring
    have hXY_det : (matX * matY).det = 1 := by rw [Matrix.det_mul, hXdet, hYdet, mul_one]
    have hXY_ch : (matX * matY) * (matX * matY) = (-s) • (matX * matY) - 1 := by
      simpa [hXY_tr] using hCH (matX * matY) hXY_det
    have hXY4 : (matX * matY) ^ 4 = -1 := by
      set M := matX * matY
      have h2 : M ^ 2 = (-s) • M - 1 := by rw [sq]; exact hXY_ch
      have h4 : M ^ 4 = ((-s) • M - 1) * ((-s) • M - 1) := by
        rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, h2]
      rw [h4, mul_sub, sub_mul, sub_mul, smul_mul_smul_comm, hXY_ch]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_one, Matrix.one_mul,
           Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
           if_true, if_false, zero_ne_one, one_ne_zero];
         ring_nf; simp only [hs3, hs2]; ring)
    have hGXG : matG * matX * matG⁻¹ = matY := by
      rw [hGinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two];
         simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Fin.zero_eta, Fin.mk_one,
           Fin.isValue, hG_ent, hX_ent, hY_ent, hU1_00, hU1_01, hU1_10, hU1_11,
           hU2_00, hU2_01, hU2_10, hU2_11, Matrix.one_apply_eq,
           Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
           Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)];
         field_simp [hc_ne]; ring_nf; simp only [hb2, hc2]; ring_nf; simp only [hs3, hs2]; ring)
    have hGYG : matG * matY * matG⁻¹ = matX := by
      have h := congrArg (fun M => matG * M * matG⁻¹) hGXG
      have h1 : matG * (matG * matX * matG⁻¹) * matG⁻¹ = (matG * matG) * matX * (matG⁻¹ * matG⁻¹) := by
        simp [mul_assoc]
      rw [h1, hGsq, hGinv, neg_mul_neg, hGsq] at h
      rw [hGinv, mul_neg]
      simpa [mul_neg] using h.symm
    have hGX_tr : (matG * matX).trace = -Real.sqrt (2 + s) := by
      have h2c : c = 2 * Real.sqrt (2 + s) := by
        have h : 4 * (2 + s) = (2 * Real.sqrt (2 + s)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
        dsimp only [c]; rw [h, Real.sqrt_sq (by positivity)]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
        hG_ent, hX_ent, hU1_00, hU1_01, hU1_10, hU1_11, hU2_00, hU2_01, hU2_10, hU2_11,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
      rw [h2c]
      have hne : Real.sqrt (2 + s) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
      field_simp [hne]
      nlinarith [Real.sq_sqrt (show 0 ≤ 2 + s by linarith)]
    have hGX_det : (matG * matX).det = 1 := by rw [Matrix.det_mul, hGdet, hXdet, mul_one]
    have hGX8 : (matG * matX) ^ 8 = -1 := by
      set t := Real.sqrt (2 + s)
      set N := matG * matX
      have ht_sq : t * t = 2 + s := Real.mul_self_sqrt (by linarith)
      have hN2 : N ^ 2 = (-t) • N - 1 := by rw [sq]; simpa [hGX_tr] using hCH N hGX_det
      have hN2_tr : (N ^ 2).trace = s := by
        rw [hN2]
        simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
        rw [show N.trace = -t from hGX_tr]; push_cast; linear_combination ht_sq
      have hN2_det : (N ^ 2).det = 1 := by rw [Matrix.det_pow, hGX_det, one_pow]
      have hN4' : (N ^ 2) * (N ^ 2) = s • (N ^ 2) - 1 := by simpa [hN2_tr] using hCH (N ^ 2) hN2_det
      have hN8 : N ^ 8 = (s • (N ^ 2) - 1) * (s • (N ^ 2) - 1) := by
        rw [show (8 : ℕ) = 4 + 4 by norm_num, pow_add, show (4 : ℕ) = 2 + 2 by norm_num, pow_add, hN4']
      rw [hN8, mul_sub, sub_mul, sub_mul, smul_mul_smul_comm, hN4']
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_one, Matrix.one_mul,
           Matrix.neg_apply, Matrix.one_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue,
           if_true, if_false, zero_ne_one, one_ne_zero];
         ring_nf; simp only [hs3, hs2]; ring)
    exact ⟨hXdet, hYdet, hGdet, hX3, hY3, hXY4, by rw [sq]; exact hGsq, hGXG, hGYG, hGX8, hXtr, hYtr, hXY_tr, hGX_tr⟩
