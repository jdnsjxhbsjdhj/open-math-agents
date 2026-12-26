import OMAReductions.R_oeis_a290268_R1
import Mathlib

-- Step oeis-a290268.R1.H2: hypothesis H2 of reduction oeis-a290268.R1
-- Credit: @timosachsenberg
-- With u = tanh, c n i j is, up to an explicit positive factor, the coefficient of u ^ (n - j) in
-- (1 + u) ^ (2 D) * artanh(u) ^ D * (1 - u) ^ (-i - 1), where 2 (j + D) = n + i.
-- For i = -1 the last factor is 1 and every coefficient from degree D on is positive.

namespace OMA.TanhSeries

open PowerSeries OMA.S_oeis_a290268

/-- The power series of artanh -/
noncomputable def A : ℚ⟦X⟧ := PowerSeries.mk fun l => if l % 2 = 1 then (1 : ℚ) / l else 0

lemma one_sub_mul_inv : (1 - X : ℚ⟦X⟧) * PowerSeries.mk (fun _ => (1 : ℚ)) = 1 := by
  rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one ℚ

/-- `1 - X` as a unit -/
noncomputable def v : (ℚ⟦X⟧)ˣ :=
  ⟨1 - X, PowerSeries.mk (fun _ => (1 : ℚ)), one_sub_mul_inv, by
    rw [mul_comm]; exact one_sub_mul_inv⟩

/-- Integer powers of `1 - X` -/
noncomputable def W (e : ℤ) : ℚ⟦X⟧ := ((v ^ e : (ℚ⟦X⟧)ˣ) : ℚ⟦X⟧)

lemma W_zero : W 0 = 1 := by simp [W]

lemma W_succ (e : ℤ) : W (e + 1) = (1 - X) * W e := by
  unfold W
  rw [zpow_add_one, Units.val_mul, mul_comm]
  rfl

lemma W_pred (e : ℤ) : W e = (1 - X) * W (e - 1) := by
  have h := W_succ (e - 1)
  rwa [sub_add_cancel] at h

lemma dX : PowerSeries.derivative ℚ (X : ℚ⟦X⟧) = 1 := PowerSeries.derivative_X

lemma dW (e : ℤ) : PowerSeries.derivative ℚ (W e) = -(e : ℚ⟦X⟧) * W (e - 1) := by
  have hs (e : ℤ) : PowerSeries.derivative ℚ (W (e + 1)) = -W e + (1 - X) * PowerSeries.derivative ℚ (W e) := by
    rw [W_succ, Derivation.leibniz, map_sub, dX, Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]; ring
  have hne : (1 - X : ℚ⟦X⟧) ≠ 0 := left_ne_zero_of_mul_eq_one one_sub_mul_inv
  induction e using Int.induction_on with
  | zero => simp [W_zero]
  | succ i ih =>
    rw [hs, ih, add_sub_cancel_right]
    have := W_pred (i : ℤ)
    push_cast
    linear_combination (i : ℚ⟦X⟧) * this
  | pred i ih =>
    have h := hs (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at h
    have h2 := W_pred (-(i : ℤ) - 1)
    apply mul_left_cancel₀ hne
    push_cast at h ⊢
    linear_combination -h + ((i : ℚ⟦X⟧) + 1) * h2

lemma dA : (1 - X ^ 2) * PowerSeries.derivative ℚ A = 1 := by
  have h : PowerSeries.derivative ℚ A = PowerSeries.mk fun l => if l % 2 = 0 then (1 : ℚ) else 0 := by
    ext l
    rw [PowerSeries.coeff_derivative, A, coeff_mk, coeff_mk]
    rcases Nat.mod_two_eq_zero_or_one l with h | h
    · rw [if_pos (by omega), if_pos h]
      have : ((l + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast at this ⊢
      field_simp
    · rw [if_neg (by omega), if_neg (by omega), zero_mul]
  rw [h]
  ext l
  rw [sub_mul, one_mul, map_sub, coeff_mk, PowerSeries.coeff_X_pow_mul', coeff_one]
  rcases l with _ | _ | l
  · simp
  · simp
  · have h2 : (l + 1 + 1) % 2 = l % 2 := by omega
    simp [h2]

/-- The generating series of the normalised coefficients -/
noncomputable def G (D : ℕ) (e : ℤ) : ℚ⟦X⟧ := (1 + X) ^ (2 * D) * A ^ D * W e

lemma G_succ (D : ℕ) (e : ℤ) : G D (e + 1) = (1 - X) * G D e := by
  unfold G; rw [W_succ]; ring

lemma key_zero (e : ℤ) :
    X * PowerSeries.derivative ℚ ((1 + X) * G 0 e) = -(2 * (e : ℚ⟦X⟧)) * (X * G 0 (e - 1)) +
      (X * G 0 e + (e : ℚ⟦X⟧) * (X * G 0 e)) := by
  have h := W_pred e
  simp only [G, Nat.mul_zero, pow_zero, one_mul]
  rw [Derivation.leibniz, map_add, dX, Derivation.map_one_eq_zero, dW]
  simp only [smul_eq_mul]
  linear_combination -(e : ℚ⟦X⟧) * X * h

lemma key_succ (D : ℕ) (e : ℤ) :
    X * PowerSeries.derivative ℚ ((1 + X) * G (D + 1) e) = ((D : ℚ⟦X⟧) + 1) * (X * G D (e + 1)) +
      4 * ((D : ℚ⟦X⟧) + 1) * (X ^ 2 * G D (e - 1)) -
      2 * (e : ℚ⟦X⟧) * (X * G (D + 1) (e - 1)) +
      (2 * (D : ℚ⟦X⟧) + 3 + (e : ℚ⟦X⟧)) * (X * G (D + 1) e) := by
  have h := W_pred e
  have h1 := W_succ e
  have ha := dA
  have e1 : (1 + X) * G (D + 1) e = (1 + X) ^ (2 * D + 3) * A ^ (D + 1) * W e := by
    unfold G; ring
  rw [e1, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    map_add, dX, Derivation.map_one_eq_zero, dW]
  unfold G
  rw [h1, h]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel,
    show 2 * D + 3 - 1 = 2 * D + 2 by omega, show 2 * (D + 1) = 2 * D + 2 by ring]
  push_cast
  generalize W (e - 1) = w
  generalize PowerSeries.derivative ℚ A = a at *
  rw [show 2 * D + 3 = 2 * D + 2 + 1 by ring]
  simp only [pow_succ]
  linear_combination ((D : ℚ⟦X⟧) + 1) * X * (1 + X) ^ (2 * D) * (1 + X) ^ 2 * A ^ D * w * ha

/-- Coefficient `n - j`, read as zero when `j > n` -/
noncomputable def q (n j : ℕ) (F : ℚ⟦X⟧) : ℚ := if j ≤ n then coeff (n - j) F else 0

lemma q_X (n j : ℕ) (F : ℚ⟦X⟧) : q (n + 1) j (X * F) = q n j F := by
  unfold q
  rcases Nat.lt_trichotomy j (n + 1) with h | h | h
  · rw [if_pos (by omega), if_pos (by omega), show n + 1 - j = n - j + 1 by omega,
      coeff_succ_X_mul]
  · subst h; simp
  · rw [if_neg (by omega), if_neg (by omega)]

lemma q_succ (n j : ℕ) (F : ℚ⟦X⟧) : q (n + 1) (j + 1) F = q n j F := by
  unfold q; simp

lemma q_X2 (n j : ℕ) (F : ℚ⟦X⟧) : q (n + 1) j (X ^ 2 * F) = q n (j + 1) F := by
  rw [pow_two, mul_assoc, q_X, ← q_succ, q_X]

lemma q_add (n j : ℕ) (F H : ℚ⟦X⟧) : q n j (F + H) = q n j F + q n j H := by
  unfold q; split_ifs <;> simp

lemma q_C (n j : ℕ) (r : ℚ) (F : ℚ⟦X⟧) : q n j (C r * F) = r * q n j F := by
  unfold q; split_ifs <;> simp

lemma q_d (n j : ℕ) (F : ℚ⟦X⟧) : q n j (X * PowerSeries.derivative ℚ F) = ((n : ℚ) - j) * q n j F := by
  unfold q
  split_ifs with h
  · rw [← Nat.cast_sub h]
    rcases n - j with _ | l
    · simp
    · rw [coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring
  · simp

lemma c_zero : ∀ (n : ℕ) (i : ℤ) (j : ℕ), (n : ℤ) + i < 2 * (j : ℤ) → c n i j = 0
  | 0, i, j, h => by
    rw [c, if_neg]; rintro ⟨rfl, rfl⟩; simp at h
  | n + 1, i, j, h => by
    push_cast at h
    rw [c, c_zero n (i - 1) j (by omega), c_zero n (i + 1) (j + 1) (by push_cast; omega)]
    have h4 : (if j = 0 then 0 else 2 * c n (i - 1) (j - 1)) = 0 := by
      split_ifs with hj
      · rfl
      · rw [c_zero n (i - 1) (j - 1) (by omega), mul_zero]
    rw [h4, c_zero n (i + 1) j (by omega)]; ring

lemma constA : constantCoeff A = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, A, coeff_mk]; simp

lemma q_zero_G : q 0 0 (G 0 (-1)) = 1 := by
  have h := congrArg constantCoeff (W_pred 0)
  rw [W_zero] at h
  simp only [map_one, map_mul, map_sub, constantCoeff_X, sub_zero, one_mul, zero_sub] at h
  simp [q, G, ← h]

lemma rec_zero (n j : ℕ) (e : ℤ) :
    ((n : ℚ) + 1 - j) * (q (n + 1) j (G 0 e) + q n j (G 0 e)) =
      -(2 * (e : ℚ)) * q n j (G 0 (e - 1)) + (1 + (e : ℚ)) * q n j (G 0 e) := by
  have h := congrArg (q (n + 1) j) (key_zero e)
  rw [q_d, add_mul, one_mul, q_add, q_X,
    show -(2 * (e : ℚ⟦X⟧)) * (X * G 0 (e - 1)) + (X * G 0 e + (e : ℚ⟦X⟧) * (X * G 0 e)) =
      C (-(2 * (e : ℚ))) * (X * G 0 (e - 1)) + C (1 + (e : ℚ)) * (X * G 0 e) by
        simp only [map_neg, map_mul, map_add, map_one, map_ofNat, map_intCast]; ring,
    q_add, q_C, q_C, q_X, q_X] at h
  push_cast at h
  linear_combination h

lemma rec_succ (n j D : ℕ) (e : ℤ) :
    ((n : ℚ) + 1 - j) * (q (n + 1) j (G (D + 1) e) + q n j (G (D + 1) e)) =
      ((D : ℚ) + 1) * q n j (G D (e + 1)) + 4 * ((D : ℚ) + 1) * q n (j + 1) (G D (e - 1)) -
      2 * (e : ℚ) * q n j (G (D + 1) (e - 1)) +
      (2 * (D : ℚ) + 3 + e) * q n j (G (D + 1) e) := by
  have h := congrArg (q (n + 1) j) (key_succ D e)
  rw [q_d, add_mul, one_mul, q_add, q_X,
    show ((D : ℚ⟦X⟧) + 1) * (X * G D (e + 1)) +
      4 * ((D : ℚ⟦X⟧) + 1) * (X ^ 2 * G D (e - 1)) -
      2 * (e : ℚ⟦X⟧) * (X * G (D + 1) (e - 1)) +
      (2 * (D : ℚ⟦X⟧) + 3 + (e : ℚ⟦X⟧)) * (X * G (D + 1) e) =
      C ((D : ℚ) + 1) * (X * G D (e + 1)) + C (4 * ((D : ℚ) + 1)) * (X ^ 2 * G D (e - 1)) +
      C (-(2 * (e : ℚ))) * (X * G (D + 1) (e - 1)) +
      C (2 * (D : ℚ) + 3 + e) * (X * G (D + 1) e) by
        simp only [map_neg, map_mul, map_add, map_one, map_ofNat, map_intCast, map_natCast]; ring,
    q_add, q_add, q_add, q_C, q_C, q_C, q_C, q_X, q_X, q_X, q_X2] at h
  push_cast at h
  linear_combination h

lemma rec_shift (n s D : ℕ) (e : ℤ) :
    q n s (G D (e + 1)) = q (n + 1) (s + 1) (G D e) - q n (s + 1) (G D e) := by
  have h : G D (e + 1) + X * G D e = G D e := by rw [G_succ]; ring
  have h2 := congrArg (q (n + 1) (s + 1)) h
  rw [q_add, q_X, q_succ] at h2
  linear_combination h2

/-- The coefficients `c` as Taylor coefficients of `G` -/
theorem formula : ∀ (n j D : ℕ) (i e : ℤ), i = 2 * ((j : ℤ) + D) - n →
    e = (n : ℤ) - 2 * j - 2 * D - 1 →
    (c n i j : ℚ) * (j.factorial * D.factorial * 2 ^ n) =
      n.factorial * 2 ^ (D + 2 * j) * q n j (G D e) := by
  intro n
  induction n with
  | zero =>
    intro j D i e hi he
    rcases j with _ | j
    · rcases D with _ | D
      · obtain rfl : i = 0 := by simpa using hi
        obtain rfl : e = -1 := by simpa using he
        rw [q_zero_G]; simp [c]
      · rw [c, if_neg (by rintro ⟨h, -⟩; push_cast at hi; omega)]
        simp [q, G, constA]
    · rw [c, if_neg (by rintro ⟨-, h⟩; omega)]
      simp [q]
  | succ n ih =>
    intro j D i e hi he
    push_cast at hi he
    have hi' : (i : ℚ) = 2 * ((j : ℚ) + D) - (n + 1) := by rw [hi]; push_cast; ring
    have he' : (e : ℚ) = (n : ℚ) - 2 * j - 2 * D := by rw [he]; push_cast; ring
    have h2 := ih j D (i + 1) (e - 1) (by omega) (by omega)
    rw [c]
    rcases D with _ | D
    · rw [c_zero n (i - 1) j (by omega), c_zero n (i + 1) (j + 1) (by omega)]
      have hr := rec_zero n j e
      rcases j with _ | s
      · rw [if_pos rfl]
        push_cast [Nat.factorial_succ, pow_succ] at h2 hr hi' he' ⊢
        generalize (i : ℚ) = y at hi' ⊢
        generalize (e : ℚ) = x at he' hr
        subst hi' he'
        linear_combination (2 * (2 * ((0 : ℚ) + 0) - (n + 1) + 1)) * h2 - (n.factorial : ℚ) * hr
      · have h4 := ih s 0 (i - 1) (e + 1) (by push_cast at hi ⊢; omega) (by push_cast at he ⊢; omega)
        rw [rec_shift] at h4
        rw [if_neg (by omega), Nat.add_sub_cancel]
        rw [show 0 + 2 * (s + 1) = 0 + 2 * s + 2 by ring] at *
        push_cast [Nat.factorial_succ, pow_succ] at h2 h4 hr hi' he' ⊢
        generalize (i : ℚ) = y at hi' ⊢
        generalize (e : ℚ) = x at he' hr
        subst hi' he'
        linear_combination (2 * (2 * ((s : ℚ) + 1 + 0) - (n + 1) + 1)) * h2 +
          4 * ((s : ℚ) + 1) * h4 - (n.factorial : ℚ) * 2 ^ (0 + 2 * s) * 4 * hr
    · have h1 := ih j D (i - 1) (e + 1) (by push_cast at hi; omega) (by push_cast at he; omega)
      have h3 := ih (j + 1) D (i + 1) (e - 1) (by push_cast at hi ⊢; omega)
        (by push_cast at he ⊢; omega)
      have hr := rec_succ n j D e
      rcases j with _ | s
      · rw [if_pos rfl]
        rw [show D + 1 + 2 * 0 = D + 1 by ring] at *
        rw [show D + 2 * (0 + 1) = D + 2 by ring] at h3
        rw [show D + 2 * 0 = D by ring] at h1
        push_cast [Nat.factorial_succ, pow_succ] at h1 h2 h3 hr hi' he' ⊢
        generalize (i : ℚ) = y at hi' ⊢
        generalize (e : ℚ) = x at he' hr
        subst hi' he'
        linear_combination 2 * ((D : ℚ) + 1) * h1 +
          (2 * (2 * ((0 : ℚ) + (D + 1)) - (n + 1) + 1)) * h2 +
          2 * ((D : ℚ) + 1) * h3 - (n.factorial : ℚ) * 2 ^ D * 2 * hr
      · have h4 := ih s (D + 1) (i - 1) (e + 1) (by push_cast at hi ⊢; omega)
          (by push_cast at he ⊢; omega)
        rw [rec_shift] at h4
        rw [if_neg (by omega), Nat.add_sub_cancel]
        rw [show D + 1 + 2 * (s + 1) = D + 2 * s + 3 by ring] at *
        rw [show D + 1 + 2 * s = D + 2 * s + 1 by ring] at h4
        rw [show D + 2 * (s + 1 + 1) = D + 2 * s + 4 by ring] at h3
        rw [show D + 2 * (s + 1) = D + 2 * s + 2 by ring] at h1
        push_cast [Nat.factorial_succ, pow_succ] at h1 h2 h3 h4 hr hi' he' ⊢
        generalize (i : ℚ) = y at hi' ⊢
        generalize (e : ℚ) = x at he' hr
        subst hi' he'
        linear_combination 2 * ((D : ℚ) + 1) * h1 +
          (2 * (2 * ((s : ℚ) + 1 + (D + 1)) - (n + 1) + 1)) * h2 +
          2 * ((D : ℚ) + 1) * h3 + 4 * ((s : ℚ) + 1) * h4 -
          (n.factorial : ℚ) * 2 ^ (D + 2 * s) * 8 * hr

/-- All coefficients are nonnegative, and positive from degree `d` on -/
def Pos (d : ℕ) (F : ℚ⟦X⟧) : Prop := (∀ l, 0 ≤ coeff l F) ∧ ∀ l, d ≤ l → 0 < coeff l F

lemma pos_mul {d : ℕ} {F H : ℚ⟦X⟧} (hF : Pos d F) (hH : Pos 1 H) : Pos (d + 1) (F * H) := by
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · rw [coeff_mul]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (hF.1 _) (hH.1 _)
  · rw [coeff_mul]
    refine Finset.sum_pos' (fun p _ => mul_nonneg (hF.1 _) (hH.1 _)) ⟨(l - 1, 1), ?_, ?_⟩
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp only []; omega)
    · exact mul_pos (hF.2 _ (by omega)) (hH.2 _ le_rfl)

lemma pos_base : Pos 1 ((1 + X) ^ 2 * A) := by
  have hA (l : ℕ) : 0 ≤ coeff l A := by
    rw [A, coeff_mk]; split_ifs <;> positivity
  have hA' (l : ℕ) (h : l % 2 = 1) : 0 < coeff l A := by
    rw [A, coeff_mk, if_pos h]
    have : 0 < l := by omega
    positivity
  have e : (1 + X) ^ 2 * A = A + 2 * (X * A) + X * (X * A) := by ring
  have h2 (F : ℚ⟦X⟧) (l : ℕ) : coeff l (2 * F) = 2 * coeff l F := by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C_mul]
  have h0 : coeff 0 A = 0 := by rw [coeff_zero_eq_constantCoeff_apply, constA]
  rw [e]
  refine ⟨fun l => ?_, fun l hl => ?_⟩
  · rcases l with _ | _ | l
    · simp [constA]
    · simp only [map_add, h2, coeff_succ_X_mul, coeff_zero_X_mul]
      linarith [hA 1, hA 0]
    · simp only [map_add, h2, coeff_succ_X_mul]
      linarith [hA (l + 2), hA (l + 1), hA l]
  · rcases l with _ | _ | l
    · omega
    · simp only [map_add, h2, coeff_succ_X_mul, coeff_zero_X_mul]
      linarith [hA' 1 rfl, hA 0]
    · simp only [map_add, h2, coeff_succ_X_mul]
      rcases Nat.mod_two_eq_zero_or_one l with h | h
      · linarith [hA (l + 2), hA' (l + 1) (by omega), hA l]
      · linarith [hA (l + 2), hA (l + 1), hA' l h]

lemma pos_G (D : ℕ) : Pos (D + 1) (G (D + 1) 0) := by
  have e (D : ℕ) : G D 0 = ((1 + X) ^ 2 * A) ^ D := by
    unfold G; rw [W_zero, mul_one, mul_pow, pow_mul]
  rw [e]
  induction D with
  | zero => simpa using pos_base
  | succ D ih => rw [pow_succ]; exact pos_mul ih pos_base

end OMA.TanhSeries

theorem OMA.solution : OMA.R_oeis_a290268_R1.H2 := by
  intro n k hn hk
  obtain ⟨D, hD⟩ : ∃ D : ℕ, n = 2 * k + 2 * D + 3 := ⟨(n - 2 * k - 3) / 2, by omega⟩
  have h := OMA.TanhSeries.formula n k (D + 1) (-1) 0 (by push_cast; omega) (by push_cast; omega)
  have hq : 0 < OMA.TanhSeries.q n k (OMA.TanhSeries.G (D + 1) 0) := by
    unfold OMA.TanhSeries.q
    rw [if_pos (by omega)]
    exact (OMA.TanhSeries.pos_G D).2 _ (by omega)
  have h2 : (0 : ℚ) < (OMA.S_oeis_a290268.c n (-1) k : ℚ) *
      (k.factorial * (D + 1).factorial * 2 ^ n) := by rw [h]; positivity
  exact_mod_cast pos_of_mul_pos_left h2 (by positivity)
