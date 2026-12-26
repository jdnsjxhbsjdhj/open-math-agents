import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H1

open Polynomial Finset OMA.S_mo_491563

private lemma qdeg (R : Type*) [CommSemiring R] :
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X]).natDegree ≤ 5 := by
  compute_degree

private lemma qcoeff_zero (R : Type*) [CommSemiring R] :
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X]).coeff 0 = 0 := by
  simp [coeff_X_pow, mul_comm]

private lemma qcoeff_three (R : Type*) [CommSemiring R] :
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X]).coeff 3 = 2 := by
  simp [coeff_X, coeff_X_pow, mul_comm]

lemma append_zero (m : ℕ) :
    centralTrinomial (3 * (m + 1)) ≡
      centralTrinomial (m + 1) + 6 * (m + 1) * centralTrinomial m [MOD 9] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 9) (3 * (m + 1)),
    OMA.R_mo_491563_R1_H1_R1.expand_nine, coeff_add,
    coeff_expand_mul' (by decide : 0 < 3),
    OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 9) (m + 1)]
  have hc : (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ m) *
      (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])).coeff (3 * (m + 1)) =
      (centralTrinomial m : ZMod 9) * 2 := by
    rw [show 3 * (m + 1) = 3 * m + 3 by omega]
    rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 3),
      OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 9) m, qcoeff_three]
    intro j hj _
    by_cases hle : j ≤ 5
    · have hj0 : j = 0 := by omega
      rw [hj0, qcoeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt ((qdeg _).trans_lt (by omega))
  have hscale : (3 * (m + 1) : (ZMod 9)[X]) = ((3 * (m + 1) : ℕ) : (ZMod 9)[X]) := by simp
  rw [hscale, mul_comm ((3 * (m + 1) : ℕ) : (ZMod 9)[X]), coeff_mul_natCast, hc]
  push_cast
  ring

private lemma three_mul_zero {z : ZMod 9}
    (h : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) z = 0) : 3 * z = 0 := by
  rw [← ZMod.natCast_zmod_val z, map_natCast] at h
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff z.val 3).mp h
  rw [← ZMod.natCast_zmod_val z, hk, Nat.cast_mul]
  calc
    _ = (9 : ZMod 9) * k := by ring
    _ = 0 := by rw [show (9 : ZMod 9) = 0 by decide, zero_mul]

private lemma three_mul_eq_of_proj {z w : ZMod 9}
    (h : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) z =
      (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) w) : 3 * z = 3 * w := by
  have h0 : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) (z - w) = 0 := by
    rw [map_sub, h, sub_self]
  have hm := three_mul_zero h0
  linear_combination hm

private lemma q_mul_p_four :
    ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) *
      (1 + X + X^2 : (ZMod 3)[X])).coeff 4 = 0 := by
  have h : (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) * (1 + X + X^2 : (ZMod 3)[X]) =
      X + 3*X^2 + 5*X^3 + 6*X^4 + 5*X^5 + 3*X^6 + X^7 := by
    ring
  rw [h]
  simp [coeff_X, coeff_X_pow, mul_comm]
  decide

private lemma higher_expand_vanishes (s : ℕ) :
    (expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X]) ^ s) *
      ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) *
        (1 + X + X^2 : (ZMod 3)[X]))).coeff (9 * s + 4) = 0 := by
  rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 9),
    q_mul_p_four, mul_zero]
  intro j hj _
  have hdeg : ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) *
      (1 + X + X^2 : (ZMod 3)[X])).natDegree ≤ 7 := by
    compute_degree
  exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

private lemma projected_correction (s : ℕ) :
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      ((expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ (3 * s)) *
        (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) *
          (1 + X + X^2 : (ZMod 9)[X])).coeff (3 * (3 * s + 1) + 1)) = 0 := by
  rw [← coeff_map, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_expand, Polynomial.map_pow]
  have hp : Polynomial.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      (1 + X + X^2 : (ZMod 9)[X]) = (1 + X + X^2 : (ZMod 3)[X]) := by simp
  have hq : Polynomial.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) =
        (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) := by simp
  rw [hp, hq]
  have he : expand (ZMod 3) 3 ((1 + X + X^2 : (ZMod 3)[X]) ^ (3 * s)) =
      expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X]) ^ s) := by
    have hh := ZMod.expand_card ((1 + X + X^2 : (ZMod 3)[X]) ^ s)
    rw [← pow_mul, mul_comm s 3] at hh
    rw [← hh, ← expand_mul]
  rw [he, mul_assoc, show 3 * (3 * s + 1) + 1 = 9 * s + 4 by omega]
  exact higher_expand_vanishes s

private lemma lead_one (m : ℕ) :
    (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ m) *
      (1 + X + X^2 : (ZMod 9)[X])).coeff (3 * m + 1) =
      (centralTrinomial m : ZMod 9) := by
  rw [OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 3),
    OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 9) m]
  · have hp : (1 + X + X^2 : (ZMod 9)[X]).coeff 1 = 1 := by simp [coeff_one, coeff_X_pow]
    rw [hp, mul_one]
  · intro j hj _
    have hdeg : (1 + X + X^2 : (ZMod 9)[X]).natDegree ≤ 2 := by compute_degree
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

lemma append_one_le (m : ℕ) (hm : (m + 1) % 3 ≤ 1) :
    centralTrinomial (3 * (m + 1) + 1) ≡ centralTrinomial (m + 1) [MOD 9] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 9) (3 * (m + 1) + 1),
    pow_succ, OMA.R_mo_491563_R1_H1_R1.expand_nine, add_mul, coeff_add, lead_one]
  let G := expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ m) *
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) * (1 + X + X^2 : (ZMod 9)[X])
  have hscale : (3 * (m + 1) : (ZMod 9)[X]) = ((3 * (m + 1) : ℕ) : (ZMod 9)[X]) := by simp
  rw [hscale, mul_assoc, mul_comm ((3 * (m + 1) : ℕ) : (ZMod 9)[X]), coeff_mul_natCast]
  change (centralTrinomial (m + 1) : ZMod 9) + G.coeff (3 * (m + 1) + 1) *
    (↑(3 * (m + 1)) : ZMod 9) = _
  rw [mul_comm (G.coeff (3 * (m + 1) + 1))]
  suffices hs : (↑(3 * (m + 1)) : ZMod 9) * G.coeff (3 * (m + 1) + 1) = 0 by rw [hs, add_zero]
  by_cases h0 : (m + 1) % 3 = 0
  · have hπ : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) ((m + 1 : ℕ) : ZMod 9) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_iff_mod_eq_zero.mpr h0
    rw [Nat.cast_mul, Nat.cast_ofNat, three_mul_zero hπ, zero_mul]
  · have he : m = 3 * (m / 3) := by omega
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, m = 3 * s := ⟨m / 3, he⟩
    have hz : 3 * G.coeff (3 * (3 * s + 1) + 1) = 0 :=
      three_mul_zero (projected_correction s)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (3 : ZMod 9), mul_assoc, hz, mul_zero]

private lemma r_poly_seven :
    (expand (ZMod 3) 3 (1 + X + X^2 : (ZMod 3)[X]) *
      (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) *
        (1 + X + X^2 : (ZMod 3)[X])).coeff 7 = 2 := by
  have h : expand (ZMod 3) 3 (1 + X + X^2 : (ZMod 3)[X]) *
      (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) * (1 + X + X^2 : (ZMod 3)[X]) =
      X + 3*X^2 + 5*X^3 + 7*X^4 + 8*X^5 + 8*X^6 + 8*X^7 + 8*X^8 + 8*X^9 +
        7*X^10 + 5*X^11 + 3*X^12 + X^13 := by
    simp
    ring
  rw [h]
  simp [coeff_X, coeff_X_pow, mul_comm]
  decide

private lemma projected_two_one (m : ℕ) :
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      ((expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ (3 * m + 1)) *
        (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) *
          (1 + X + X^2 : (ZMod 9)[X])).coeff (3 * (3 * m + 2) + 1)) =
      (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) ((2 * centralTrinomial m : ℕ) : ZMod 9) := by
  rw [map_natCast, ← coeff_map, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_expand, Polynomial.map_pow]
  have hp : Polynomial.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      (1 + X + X^2 : (ZMod 9)[X]) = (1 + X + X^2 : (ZMod 3)[X]) := by simp
  have hq : Polynomial.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) =
        (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) := by simp
  rw [hp, hq, pow_succ, map_mul]
  have he : expand (ZMod 3) 3 ((1 + X + X^2 : (ZMod 3)[X]) ^ (3 * m)) =
      expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X]) ^ m) := by
    have hh := ZMod.expand_card ((1 + X + X^2 : (ZMod 3)[X]) ^ m)
    rw [← pow_mul, mul_comm m 3] at hh
    rw [← hh, ← expand_mul]
  rw [he, show 3 * (3 * m + 2) + 1 = 9 * m + 7 by omega]
  let H3 := expand (ZMod 3) 3 (1 + X + X^2 : (ZMod 3)[X]) *
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) * (1 + X + X^2 : (ZMod 3)[X])
  have hassoc : expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X]) ^ m) *
      expand (ZMod 3) 3 (1 + X + X^2 : (ZMod 3)[X]) *
      (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) * (1 + X + X^2 : (ZMod 3)[X]) =
      expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X]) ^ m) * H3 := by
    dsimp only [H3]; ring
  rw [hassoc, OMA.R_mo_491563_R1_H1_R1.coeff_expand_mul_unique (by decide : 0 < 9),
    OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 3) m]
  · have hr7 : H3.coeff 7 = 2 := r_poly_seven
    rw [hr7]
    push_cast
    ring
  · intro j hj _
    have hdeg : H3.natDegree ≤ 13 := by
      have h : H3 = X + 3*X^2 + 5*X^3 + 7*X^4 + 8*X^5 + 8*X^6 + 8*X^7 + 8*X^8 + 8*X^9 +
          7*X^10 + 5*X^11 + 3*X^12 + X^13 := by
        dsimp only [H3]; simp; ring
      rw [h]
      compute_degree
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

private lemma append_one_eq (k : ℕ) :
    (centralTrinomial (3 * (k + 1) + 1) : ZMod 9) =
      (centralTrinomial (k + 1) : ZMod 9) +
        (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ k) *
          (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) *
            (1 + X + X^2 : (ZMod 9)[X])).coeff (3 * (k + 1) + 1) *
          ((3 * (k + 1) : ℕ) : ZMod 9) := by
  rw [← OMA.R_mo_491563_R1_H1_R1.central_coeff (ZMod 9) (3 * (k + 1) + 1),
    pow_succ, OMA.R_mo_491563_R1_H1_R1.expand_nine, add_mul, coeff_add, lead_one]
  have hscale : (3 * (k + 1) : (ZMod 9)[X]) = ((3 * (k + 1) : ℕ) : (ZMod 9)[X]) := by simp
  rw [hscale, mul_assoc, mul_comm ((3 * (k + 1) : ℕ) : (ZMod 9)[X]), coeff_mul_natCast]

lemma append_two_one (m : ℕ) :
    centralTrinomial (3 * (3 * m + 2) + 1) ≡ 3 * (m + 2) * centralTrinomial m [MOD 9] := by
  have ht2 := (ZMod.natCast_eq_natCast_iff _ _ 9).mpr (OMA.R_mo_491563_R1_H1_R1.append_two m)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have hstep := append_one_eq (3 * m + 1)
  rw [show (3 * m + 1) + 1 = 3 * m + 2 by omega] at hstep
  rw [hstep]
  let G := expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X]) ^ (3 * m + 1)) *
    (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) * (1 + X + X^2 : (ZMod 9)[X])
  change (centralTrinomial (3 * m + 2) : ZMod 9) +
    G.coeff (3 * (3 * m + 2) + 1) * ((3 * (3 * m + 2) : ℕ) : ZMod 9) = _
  have h3eq : 3 * G.coeff (3 * (3 * m + 2) + 1) =
      3 * ((2 * centralTrinomial m : ℕ) : ZMod 9) :=
    three_mul_eq_of_proj (projected_two_one m)
  have h9 : (9 : ZMod 9) = 0 := by decide
  have hc6 : ((3 * (3 * m + 2) : ℕ) : ZMod 9) = 2 * 3 := by
    calc ((3 * (3 * m + 2) : ℕ) : ZMod 9)
      _ = (9 : ZMod 9) * (m : ZMod 9) + 2 * 3 := by push_cast; ring
      _ = 2 * 3 := by rw [h9, zero_mul, zero_add]
  have hmul : G.coeff (3 * (3 * m + 2) + 1) * ((3 * (3 * m + 2) : ℕ) : ZMod 9) =
      3 * (centralTrinomial m : ZMod 9) := by
    rw [hc6]
    calc G.coeff (3 * (3 * m + 2) + 1) * (2 * 3)
      _ = 2 * (3 * G.coeff (3 * (3 * m + 2) + 1)) := by ring
      _ = 2 * (3 * ((2 * centralTrinomial m : ℕ) : ZMod 9)) := by rw [h3eq]
      _ = (9 : ZMod 9) * (centralTrinomial m : ZMod 9) + 3 * (centralTrinomial m : ZMod 9) := by
          push_cast; ring
      _ = 3 * (centralTrinomial m : ZMod 9) := by rw [h9, zero_mul, zero_add]
  rw [hmul, ht2]
  push_cast
  ring

lemma append_two_zero (m : ℕ) :
    centralTrinomial (3 * (3 * m + 2)) ≡ 3 * (m + 2) * centralTrinomial m [MOD 9] := by
  have hz := (ZMod.natCast_eq_natCast_iff _ _ 9).mpr (append_zero (3 * m + 1))
  rw [show 3 * m + 1 + 1 = 3 * m + 2 by omega] at hz
  have ht2 := (ZMod.natCast_eq_natCast_iff _ _ 9).mpr (OMA.R_mo_491563_R1_H1_R1.append_two m)
  have hd := OMA.R_mo_491563_R1_H1_R1.central_digit_mod (m := m) (r := 1)
    Nat.prime_three (by decide)
  rw [OMA.R_mo_491563_R1_H1_R1.a_1, mul_one] at hd
  have hd_proj : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3))
      (centralTrinomial (3 * m + 1) : ZMod 9) =
      (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) (centralTrinomial m : ZMod 9) := by
    rw [map_natCast, map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ 3).mpr hd
  have h3eq : 3 * (centralTrinomial (3 * m + 1) : ZMod 9) =
      3 * (centralTrinomial m : ZMod 9) :=
    three_mul_eq_of_proj hd_proj
  have h9 : (9 : ZMod 9) = 0 := by decide
  have hc3 : ((6 * (3 * m + 2) : ℕ) : ZMod 9) = 3 := by
    calc ((6 * (3 * m + 2) : ℕ) : ZMod 9)
      _ = (9 : ZMod 9) * (2 * (m : ZMod 9) + 1) + 3 := by push_cast; ring
      _ = 3 := by rw [h9, zero_mul, zero_add]
  apply (ZMod.natCast_eq_natCast_iff _ _ 9).mp
  rw [hz, Nat.cast_add, Nat.cast_mul, hc3, h3eq, ht2]
  push_cast
  ring

lemma preserve_zero_one {q r : ℕ} (hq : 0 < q) (hqr : q % 3 ≤ 1)
    (hd3 : centralTrinomial q % 3 = 0) (hr : r ≤ 1) :
    centralTrinomial (3 * q + r) ≡ centralTrinomial q [MOD 9] := by
  let m := q - 1
  have hmq : m + 1 = q := by dsimp only [m]; omega
  rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
  · rw [add_zero]
    have hz := append_zero m
    rw [hmq] at hz
    unfold Nat.ModEq at hz ⊢
    by_cases hq0 : q % 3 = 0
    · have h6 : (6 * q * centralTrinomial m) % 9 = 0 := by
        have h9 : 9 ∣ 6 * q * centralTrinomial m := by
          obtain ⟨s, rfl⟩ := Nat.dvd_iff_mod_eq_zero.mpr hq0
          refine ⟨2 * s * centralTrinomial m, ?_⟩
          ring
        exact Nat.dvd_iff_mod_eq_zero.mp h9
      omega
    · have hq1 : q % 3 = 1 := by omega
      let s := q / 3
      have hqs : 3 * s + 1 = q := by dsimp only [s]; omega
      have hms : 3 * s + 0 = m := by dsimp only [s, m]; omega
      have hdq := OMA.R_mo_491563_R1_H1_R1.central_digit_mod (m := s) (r := 1)
        Nat.prime_three (by decide)
      rw [hqs, OMA.R_mo_491563_R1_H1_R1.a_1, mul_one] at hdq
      have hdm := OMA.R_mo_491563_R1_H1_R1.central_digit_mod (m := s) (r := 0)
        Nat.prime_three (by decide)
      rw [hms, OMA.R_mo_491563_R1_H1_R1.a_0, mul_one] at hdm
      unfold Nat.ModEq at hdq hdm
      have hm3 : centralTrinomial m % 3 = 0 := by omega
      have h6 : (6 * q * centralTrinomial m) % 9 = 0 := by
        obtain ⟨t, ht⟩ := Nat.dvd_iff_mod_eq_zero.mpr hm3
        have h9 : 9 ∣ 6 * q * centralTrinomial m := by
          rw [ht]
          refine ⟨2 * q * t, ?_⟩
          ring
        exact Nat.dvd_iff_mod_eq_zero.mp h9
      omega
  · have ho := append_one_le m (by rw [hmq]; exact hqr)
    rwa [hmq] at ho

private lemma not_mem_zip_tail_cons {r : ℕ} {ds : List ℕ}
    (h : (2, 1) ∉ (r :: ds).zip (r :: ds).tail) :
    (2, 1) ∉ ds.zip ds.tail := by
  cases ds with
  | nil => simp
  | cons s rest =>
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, not_or] at h
    exact h.2

private lemma not_one_after_two {r a : ℕ} {rest : List ℕ}
    (h : (2, 1) ∉ (r :: 2 :: a :: rest).zip (r :: 2 :: a :: rest).tail) :
    a ≠ 1 := by
  rintro rfl
  simp at h

theorem valuation_one_law : OMA.R_mo_491563_R1_H1_R1_H1_R1.H1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hcnt hcond
    have h2in : 2 ∈ Nat.digits 3 n := List.count_pos_iff.mp (by omega)
    have hmod3 : centralTrinomial n % 3 = 0 := by
      rw [OMA.R_mo_491563_R1_H1_R1.ternary_residue n, if_pos h2in]
    refine ⟨hmod3, ?_⟩
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at h2in
    let q := n / 3
    let r := n % 3
    have hrepr : 3 * q + r = n := by dsimp only [q, r]; omega
    have hdigs : Nat.digits 3 n = r :: Nat.digits 3 q :=
      Nat.digits_eq_cons_digits_div (by decide) hn0
    by_cases hr2 : r = 2
    · have hqcnt : (Nat.digits 3 q).count 2 = 0 := by
        rw [hdigs, hr2, List.count_cons_self] at hcnt
        omega
      have hqnot2 : 2 ∉ Nat.digits 3 q := List.count_eq_zero.mp hqcnt
      have htq : centralTrinomial q % 3 = 1 := by
        rw [OMA.R_mo_491563_R1_H1_R1.ternary_residue q, if_neg hqnot2]
      have hqm3 : q % 3 ≠ 2 := by
        intro hq2
        have hq0 : q ≠ 0 := by omega
        apply hqnot2
        rw [Nat.digits_eq_cons_digits_div (by decide) hq0, hq2]
        simp
      have hap := OMA.R_mo_491563_R1_H1_R1.append_two q
      rw [← hr2, hrepr] at hap
      unfold Nat.ModEq at hap
      have hmul : ((q + 1) * centralTrinomial q) % 3 ≠ 0 := by
        rw [Nat.mul_mod, htq]
        omega
      rw [mul_assoc] at hap
      omega
    · have hrle : r ≤ 1 := by
        have hlt : r < 3 := Nat.mod_lt n (by decide)
        omega
      have hnotpair : (2, 1) ∉ (Nat.digits 3 n).zip (Nat.digits 3 n).tail := by
        rcases hcond with hmod | hnp
        · exact (hr2 hmod).elim
        · exact hnp
      have hqcnt : (Nat.digits 3 q).count 2 = 1 := by
        simp only [hdigs, List.count_cons, beq_iff_eq, hr2, ↓reduceIte, add_zero] at hcnt
        exact hcnt
      have hq2in : 2 ∈ Nat.digits 3 q := List.count_pos_iff.mp (by omega)
      have hq0 : q ≠ 0 := by
        intro hqz
        rw [hqz] at hq2in
        simp at hq2in
      have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
      by_cases hq2 : q % 3 = 2
      · let m := q / 3
        have hqrepr : 3 * m + 2 = q := by dsimp only [m]; omega
        have hqdigs : Nat.digits 3 q = 2 :: Nat.digits 3 m := by
          rw [Nat.digits_eq_cons_digits_div (by decide) hq0, hq2]
        have hmcnt : (Nat.digits 3 m).count 2 = 0 := by
          rw [hqdigs, List.count_cons_self] at hqcnt
          omega
        have hmnot2 : 2 ∉ Nat.digits 3 m := List.count_eq_zero.mp hmcnt
        have htm : centralTrinomial m % 3 = 1 := by
          rw [OMA.R_mo_491563_R1_H1_R1.ternary_residue m, if_neg hmnot2]
        have hmm3 : m % 3 = 0 := by
          by_cases hm0 : m = 0
          · rw [hm0]
          · have hmdigs : Nat.digits 3 m = m % 3 :: Nat.digits 3 (m / 3) :=
              Nat.digits_eq_cons_digits_div (by decide) hm0
            have hmne2 : m % 3 ≠ 2 := by
              intro he
              apply hmnot2
              rw [hmdigs, he]
              simp
            have hmne1 : m % 3 ≠ 1 := by
              rw [hdigs, hqdigs, hmdigs] at hnotpair
              exact not_one_after_two hnotpair
            have hmlt : m % 3 < 3 := Nat.mod_lt m (by decide)
            omega
        have hmul : ((m + 2) * centralTrinomial m) % 3 ≠ 0 := by
          rw [Nat.mul_mod, htm]
          omega
        rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
        · have hn_eq : n = 3 * (3 * m + 2) := by omega
          have hap := append_two_zero m
          rw [← hn_eq, mul_assoc] at hap
          unfold Nat.ModEq at hap
          omega
        · have hn_eq : n = 3 * (3 * m + 2) + 1 := by omega
          have hap := append_two_one m
          rw [← hn_eq, mul_assoc] at hap
          unfold Nat.ModEq at hap
          omega
      · have hqle : q % 3 ≤ 1 := by
          have hlt : q % 3 < 3 := Nat.mod_lt q (by decide)
          omega
        have hqlt : q < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
        have hqnp : (2, 1) ∉ (Nat.digits 3 q).zip (Nat.digits 3 q).tail := by
          rw [hdigs] at hnotpair
          exact not_mem_zip_tail_cons hnotpair
        obtain ⟨hqd3, hqnd9⟩ := ih q hqlt hqcnt (Or.inr hqnp)
        have hpres := preserve_zero_one hqpos hqle hqd3 hrle
        rw [hrepr] at hpres
        unfold Nat.ModEq at hpres
        rw [hpres]
        exact hqnd9

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_491563_R1_H1_R1_H1_R1_H1.valuation_one_law
