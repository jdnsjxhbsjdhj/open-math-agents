import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_Psi3_eval_ne_zero_of_rsFamily.lean

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_exists_isKleinDatum.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_disc_coeff_ne_zero.lean

/-!
# Differential identities for the homogeneous Klein forms

The three forms and their syzygy are adapted from Fermat's Last Theorem
in Lean 4, copyright 2026 Anthropic, PBC, licensed under Apache 2.0.

The identities for directional derivatives are polynomial identities over ℤ.
We prove them before substituting the linear forms. This also fixes the
orientation of the determinant as n e − b d.
-/

namespace KleinSwitch

open Polynomial

section Forms

variable {R : Type*} [CommRing R]

def kleinVHom (n d : R) : R := n * d * (n ^ 10 + 11 * n ^ 5 * d ^ 5 - d ^ 10)

def kleinHHom (n d : R) : R :=
  n ^ 20 - 228 * n ^ 15 * d ^ 5 + 494 * n ^ 10 * d ^ 10 + 228 * n ^ 5 * d ^ 15 + d ^ 20

def kleinTHom (n d : R) : R :=
  n ^ 30 + 522 * n ^ 25 * d ^ 5 - 10005 * n ^ 20 * d ^ 10 - 10005 * n ^ 10 * d ^ 20
    - 522 * n ^ 5 * d ^ 25 + d ^ 30

set_option maxHeartbeats 800000 in
theorem klein_syzygy (n d : R) :
    kleinHHom n d ^ 3 - kleinTHom n d ^ 2 = -1728 * kleinVHom n d ^ 5 := by
  unfold kleinHHom kleinTHom kleinVHom
  ring

theorem kleinH_remainder (n d : R) :
    kleinHHom n d =
      (n ^ 10 + 11 * n ^ 5 * d ^ 5 - d ^ 10) * (n ^ 10 - 239 * n ^ 5 * d ^ 5 - d ^ 10)
        + 3125 * n ^ 10 * d ^ 10 := by
  unfold kleinHHom
  ring

theorem kleinH_ne_zero_of_V_zero [IsDomain R] [CharZero R] {n d : R}
    (hnd : n ≠ 0 ∨ d ≠ 0) (hV : kleinVHom n d = 0) : kleinHHom n d ≠ 0 := by
  by_cases hn : n = 0
  · have hd := hnd.resolve_left (fun h => h hn)
    simpa [kleinHHom, hn] using pow_ne_zero 20 hd
  by_cases hd : d = 0
  · simpa [kleinHHom, hd] using pow_ne_zero 20 hn
  unfold kleinVHom at hV
  have hf := (mul_eq_zero.mp hV).resolve_left (mul_ne_zero hn hd)
  rw [kleinH_remainder, hf, zero_mul, zero_add]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (pow_ne_zero _ hd)

private def dirV (n d b e : R) : R :=
  b * (11 * n ^ 10 * d + 66 * n ^ 5 * d ^ 6 - d ^ 11)
    + e * (n ^ 11 + 66 * n ^ 6 * d ^ 5 - 11 * n * d ^ 10)

private def dirVV (n d b e : R) : R :=
  b ^ 2 * (110 * n ^ 9 * d + 330 * n ^ 4 * d ^ 6)
    + 2 * b * e * (11 * n ^ 10 + 396 * n ^ 5 * d ^ 5 - 11 * d ^ 10)
    + e ^ 2 * (330 * n ^ 6 * d ^ 4 - 110 * n * d ^ 9)

private def dirH (n d b e : R) : R :=
  20 * (b * (n ^ 19 - 171 * n ^ 14 * d ^ 5 + 247 * n ^ 9 * d ^ 10 + 57 * n ^ 4 * d ^ 15)
    + e * (-57 * n ^ 15 * d ^ 4 + 247 * n ^ 10 * d ^ 9 + 171 * n ^ 5 * d ^ 14 + d ^ 19))

private def dirT (n d b e : R) : R :=
  30 * (b * (n ^ 29 + 435 * n ^ 24 * d ^ 5 - 6670 * n ^ 19 * d ^ 10
      - 3335 * n ^ 9 * d ^ 20 - 87 * n ^ 4 * d ^ 25)
    + e * (87 * n ^ 25 * d ^ 4 - 3335 * n ^ 20 * d ^ 9
      - 6670 * n ^ 10 * d ^ 19 - 435 * n ^ 5 * d ^ 24 + d ^ 29))

set_option maxHeartbeats 800000 in
private lemma symbolic_V (n d b e : R) :
    12 * kleinVHom n d * dirVV n d b e - 11 * dirV n d b e ^ 2 =
      -11 * kleinHHom n d * (n * e - b * d) ^ 2 := by
  unfold kleinVHom kleinHHom dirV dirVV
  ring

set_option maxHeartbeats 800000 in
private lemma symbolic_H (n d b e : R) :
    12 * kleinVHom n d * dirH n d b e - 20 * kleinHHom n d * dirV n d b e =
      -20 * kleinTHom n d * (n * e - b * d) := by
  unfold kleinVHom kleinHHom kleinTHom dirH dirV
  ring

set_option maxHeartbeats 1000000 in
private lemma symbolic_T (n d b e : R) :
    12 * kleinVHom n d * dirT n d b e - 30 * kleinTHom n d * dirV n d b e =
      -30 * kleinHHom n d ^ 2 * (n * e - b * d) := by
  unfold kleinVHom kleinHHom kleinTHom dirT dirV
  ring

end Forms

section LinearForms

variable {R : Type*} [CommRing R]

private lemma derivative_V (n d : R[X]) :
    derivative (kleinVHom n d) = dirV n d (derivative n) (derivative d) := by
  unfold kleinVHom dirV
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, Nat.reduceSub, Nat.cast_ofNat, C_ofNat, zero_mul, zero_add]
  ring

private lemma derivative_dirV (n d : R[X]) (b e : R)
    (hn : derivative n = C b) (hd : derivative d = C e) :
    derivative (dirV n d (C b) (C e)) = dirVV n d (C b) (C e) := by
  unfold dirV dirVV
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, derivative_C, Nat.reduceSub, Nat.cast_ofNat, C_ofNat,
    hn, hd, zero_mul, zero_add]
  ring

private lemma derivative_H (n d : R[X]) :
    derivative (kleinHHom n d) = dirH n d (derivative n) (derivative d) := by
  unfold kleinHHom dirH
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, Nat.reduceSub, Nat.cast_ofNat, C_ofNat, zero_mul, zero_add]
  ring

private lemma derivative_T (n d : R[X]) :
    derivative (kleinTHom n d) = dirT n d (derivative n) (derivative d) := by
  unfold kleinTHom dirT
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow,
    derivative_ofNat, Nat.reduceSub, Nat.cast_ofNat, C_ofNat, zero_mul, zero_add]
  ring

theorem klein_odes (a b c e : R) :
    let n := C a + C b * X
    let d := C c + C e * X
    let w := C (a * e - b * c)
    let V := kleinVHom n d
    let H := kleinHHom n d
    let T := kleinTHom n d
    12 * V * derivative (derivative V) - 11 * derivative V ^ 2 = -11 * H * w ^ 2 ∧
    12 * V * derivative H - 20 * H * derivative V = -20 * T * w ∧
    12 * V * derivative T - 30 * T * derivative V = -30 * H ^ 2 * w := by
  intro n d w V H T
  have hn : derivative n = C b := by
    dsimp only [n]
    rw [derivative_add, derivative_C, derivative_C_mul_X, zero_add]
  have hd : derivative d = C e := by
    dsimp only [d]
    rw [derivative_add, derivative_C, derivative_C_mul_X, zero_add]
  have hw : n * C e - C b * d = w := by
    dsimp only [n, d, w]
    rw [map_sub, map_mul, map_mul]
    ring
  have hV : derivative V = dirV n d (C b) (C e) := by
    rw [show V = kleinVHom n d from rfl, derivative_V, hn, hd]
  have hVV : derivative (derivative V) = dirVV n d (C b) (C e) := by
    rw [hV, derivative_dirV n d b e hn hd]
  have hH : derivative H = dirH n d (C b) (C e) := by
    rw [show H = kleinHHom n d from rfl, derivative_H, hn, hd]
  have hT : derivative T = dirT n d (C b) (C e) := by
    rw [show T = kleinTHom n d from rfl, derivative_T, hn, hd]
  rw [hVV, hV, hH, hT, ← hw]
  exact ⟨symbolic_V n d (C b) (C e), symbolic_H n d (C b) (C e),
    symbolic_T n d (C b) (C e)⟩

theorem kleinH_eval_ne_zero_of_V_eval_zero [IsDomain R] [CharZero R] {a b c e x : R}
    (hw : a * e - b * c ≠ 0)
    (hV : eval x (kleinVHom (C a + C b * X) (C c + C e * X)) = 0) :
    eval x (kleinHHom (C a + C b * X) (C c + C e * X)) ≠ 0 := by
  have hnd : a + b * x ≠ 0 ∨ c + e * x ≠ 0 := by
    by_contra! h
    apply hw
    linear_combination e * h.1 - b * h.2
  have hv : kleinVHom (a + b * x) (c + e * x) = 0 := by
    simpa only [kleinVHom, eval_mul, eval_add, eval_sub, eval_pow, eval_C,
      eval_X, eval_ofNat] using hV
  simpa only [kleinHHom, eval_mul, eval_add, eval_sub, eval_pow, eval_C,
    eval_X, eval_ofNat] using kleinH_ne_zero_of_V_zero hnd hv

end LinearForms

end KleinSwitch

namespace KleinSwitch

open Polynomial

section Forms

variable {R : Type*} [CommRing R]

def kleinH (u : R) : R := u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1

def kleinT (u : R) : R :=
  u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1

private lemma coprime_forms (u : R) :
    (950431323 + 20237705983 * u ^ 5 - 103588896 * u ^ 10 + 20237108822 * u ^ 15
      - 1055557719 * u ^ 20 - 2022161 * u ^ 25) * kleinH u +
    (455818677 + 1001301767 * u ^ 5 - 461063031 * u ^ 10 + 2022161 * u ^ 15) * kleinT u =
      1406250000 := by
  unfold kleinH kleinT
  ring

end Forms

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

private lemma ratio_root (H T : K) (hD : T ^ 2 - H ^ 3 ≠ 0) :
    ∃ u : K, T ^ 2 * kleinH u ^ 3 = H ^ 3 * kleinT u ^ 2 := by
  let P : K[X] := C (T ^ 2) * kleinH X ^ 3 - C (H ^ 3) * kleinT X ^ 2
  have h60 : P.coeff 60 = T ^ 2 - H ^ 3 := by
    have dh : (kleinH (X : K[X])).natDegree ≤ 20 := by unfold kleinH; compute_degree
    have dt : (kleinT (X : K[X])).natDegree ≤ 30 := by unfold kleinT; compute_degree
    have ch : (kleinH (X : K[X])).coeff 20 = 1 := by
      simp [kleinH, coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]
    have ct : (kleinT (X : K[X])).coeff 30 = 1 := by
      simp [kleinT, coeff_X_pow, coeff_one, ← C_ofNat, coeff_C_mul]
    have eh := coeff_pow_of_natDegree_le dh (m := 3)
    have et := coeff_pow_of_natDegree_le dt (m := 2)
    rw [show 3 * 20 = 60 from rfl, ch, one_pow] at eh
    rw [show 2 * 30 = 60 from rfl, ct, one_pow] at et
    unfold P
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, eh, et, mul_one, mul_one]
  have hdeg : P.degree ≠ 0 := by
    intro h
    have h₀ := natDegree_eq_zero_iff_degree_le_zero.mpr h.le
    have h₁ : 60 ≤ P.natDegree := le_natDegree_of_ne_zero (by rwa [h60])
    omega
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨u, sub_eq_zero.mp ?_⟩
  simpa only [IsRoot.def, P, kleinH, kleinT, eval_sub, eval_add, eval_mul,
    eval_pow, eval_C, eval_ofNat, eval_X, eval_one] using hu

theorem exists_klein_seed (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ∃ n d : K, kleinHHom n d = -48 * a ∧ kleinTHom n d = 864 * b ∧ kleinVHom n d ≠ 0 := by
  let H := -48 * a
  let T := 864 * b
  have hH : H ≠ 0 := mul_ne_zero (by norm_num) ha
  have hT : T ≠ 0 := mul_ne_zero (by norm_num) hb
  have hΔ : T ^ 2 - H ^ 3 ≠ 0 := by
    rw [show T ^ 2 - H ^ 3 = 27648 * (4 * a ^ 3 + 27 * b ^ 2) by unfold T H; ring]
    exact mul_ne_zero (by norm_num) hD
  obtain ⟨u, he⟩ := ratio_root H T hΔ
  have hh : kleinH u ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 3 ≠ 0), mul_zero] at he
    have et := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero 3 hH))
    have hc := coprime_forms u
    rw [e, et, mul_zero, mul_zero, add_zero] at hc
    norm_num at hc
  have ht : kleinT u ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 2 hT) (pow_ne_zero 3 hh)
    rw [he, e, zero_pow (by decide : 2 ≠ 0), mul_zero]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq
    (T * kleinH u / (H * kleinT u)) (by decide : 0 < 10)
  have hn := mul_ne_zero hH ht
  have h20 : d ^ 20 * kleinH u = H := by
    rw [show d ^ 20 = (d ^ 10) ^ 2 by ring, hd, div_pow, div_mul_eq_mul_div₀,
      div_eq_iff (pow_ne_zero 2 hn)]
    linear_combination he
  have h30 : d ^ 30 * kleinT u = T := by
    apply mul_right_cancel₀ hh
    calc
      _ = d ^ 10 * ((d ^ 20 * kleinH u) * kleinT u) := by ring
      _ = T * kleinH u := by rw [h20]; exact (eq_div_iff hn).mp hd
  have eH : kleinHHom (u * d) d = H := by
    rw [← h20]
    unfold kleinHHom kleinH
    ring
  have eT : kleinTHom (u * d) d = T := by
    rw [← h30]
    unfold kleinTHom kleinT
    ring
  refine ⟨u * d, d, eH, eT, fun e => hΔ ?_⟩
  rw [← eT, ← eH]
  have hs := klein_syzygy (u*d) d
  rw [e, zero_pow (by decide : 5 ≠ 0), mul_zero] at hs
  exact sub_eq_zero.mpr (sub_eq_zero.mp hs).symm

end KleinSwitch

/-!
# Rational descent for a polynomial differential system

Write D = C'. At order n the four equations determine the next coefficients
of C, D, H and T from their coefficients through order n. In particular,
C(0) = 1 makes the term involving the unknown coefficient of a polynomial
P in the product 12 C P' equal to 12 (n+1) times that coefficient.
-/

namespace KleinDescent

open Polynomial

section Coefficients

variable {K : Type*} [Field K]

private lemma product_coeff_mem (S : Subfield K) {n : ℕ} {P Q : K[X]}
    (hP : ∀ i ≤ n, P.coeff i ∈ S) (hQ : ∀ i ≤ n, Q.coeff i ∈ S) :
    (P * Q).coeff n ∈ S := by
  rw [coeff_mul]
  refine S.sum_mem ?_
  rintro ⟨i, j⟩ hij
  have e : i + j = n := by simpa using hij
  exact S.mul_mem (hP i (by omega)) (hQ j (by omega))

variable [CharZero K]

private lemma succ_coeff_mem (S : Subfield K) {n : ℕ} {P : K[X]}
    (h : (derivative P).coeff n ∈ S) : P.coeff (n + 1) ∈ S := by
  rw [coeff_derivative] at h
  have hn : (n : K) + 1 ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hx := S.div_mem h (S.add_mem (natCast_mem S n) S.one_mem)
  rwa [mul_div_cancel_right₀ _ hn] at hx

private lemma succ_coeff_mem_ode (S : Subfield K) {n : ℕ} {C P : K[X]}
    (h0 : C.coeff 0 = 1) (hC : ∀ i ≤ n, C.coeff i ∈ S) (hP : ∀ i ≤ n, P.coeff i ∈ S)
    (h : (12 * (C * derivative P)).coeff n ∈ S) : P.coeff (n + 1) ∈ S := by
  apply succ_coeff_mem S
  rw [coeff_ofNat_mul] at h
  have hh := S.div_mem h (ofNat_mem S 12)
  rw [mul_div_cancel_left₀ _ (by norm_num : (12 : K) ≠ 0), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one,
    Finset.sum_range_succ'] at hh
  have hrest : (∑ i ∈ Finset.range n,
      C.coeff (i + 1) * (derivative P).coeff (n - (i + 1))) ∈ S := by
    refine S.sum_mem ?_
    intro i hi
    have hin := Finset.mem_range.mp hi
    rw [coeff_derivative]
    exact S.mul_mem (hC (i + 1) (by omega))
      (S.mul_mem (hP (n - (i + 1) + 1) (by omega))
        (S.add_mem (natCast_mem S _) S.one_mem))
  simpa only [Nat.sub_zero, h0, one_mul, add_sub_cancel_left] using S.sub_mem hh hrest

/-- The coefficient recurrence preserves any subfield containing the initial values. -/
theorem coefficients_in_subfield (S : Subfield K) (C H T : K[X])
    (hC : C.eval 0 = 1) (hD : (derivative C).eval 0 ∈ S)
    (hH : H.eval 0 ∈ S) (hT : T.eval 0 ∈ S)
    (eD : 12 * C * derivative (derivative C) - 11 * derivative C ^ 2 = -11 * H)
    (eH : 12 * C * derivative H - 20 * H * derivative C = 20 * T)
    (eT : 12 * C * derivative T - 30 * T * derivative C = 30 * H ^ 2) :
    ∀ n : ℕ, C.coeff n ∈ S ∧ (derivative C).coeff n ∈ S ∧ H.coeff n ∈ S ∧ T.coeff n ∈ S := by
  have c0 : C.coeff 0 = 1 := by rw [coeff_zero_eq_eval_zero, hC]
  have dEq : 12 * (C * derivative (derivative C)) =
      11 * (derivative C * derivative C - H) := by linear_combination eD
  have hEq : 12 * (C * derivative H) =
      20 * (H * derivative C + T) := by linear_combination eH
  have tEq : 12 * (C * derivative T) =
      30 * (T * derivative C + H * H) := by linear_combination eT
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp only [coeff_zero_eq_eval_zero, hC]
      exact ⟨S.one_mem, hD, hH, hT⟩
    | succ n =>
      have c : ∀ i ≤ n, C.coeff i ∈ S := fun i hi => (ih i (Nat.lt_succ_of_le hi)).1
      have d : ∀ i ≤ n, (derivative C).coeff i ∈ S :=
        fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.1
      have h : ∀ i ≤ n, H.coeff i ∈ S := fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.2.1
      have t : ∀ i ≤ n, T.coeff i ∈ S := fun i hi => (ih i (Nat.lt_succ_of_le hi)).2.2.2
      refine ⟨succ_coeff_mem S (d n le_rfl), succ_coeff_mem_ode S c0 c d ?_,
        succ_coeff_mem_ode S c0 c h ?_, succ_coeff_mem_ode S c0 c t ?_⟩
      · rw [dEq, coeff_ofNat_mul, coeff_sub]
        exact S.mul_mem (ofNat_mem S 11) (S.sub_mem (product_coeff_mem S d d) (h n le_rfl))
      · rw [hEq, coeff_ofNat_mul, coeff_add]
        exact S.mul_mem (ofNat_mem S 20) (S.add_mem (product_coeff_mem S h d) (t n le_rfl))
      · rw [tEq, coeff_ofNat_mul, coeff_add]
        exact S.mul_mem (ofNat_mem S 30)
          (S.add_mem (product_coeff_mem S t d) (product_coeff_mem S h h))

end Coefficients

theorem exists_rational_polynomials (C H T : Polynomial (AlgebraicClosure ℚ))
    (hC : C.eval 0 = 1)
    (hD : ∃ d : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) d = (derivative C).eval 0)
    (hH : ∃ a : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) a = H.eval 0)
    (hT : ∃ b : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) b = T.eval 0)
    (eD : 12 * C * derivative (derivative C) - 11 * derivative C ^ 2 = -11 * H)
    (eH : 12 * C * derivative H - 20 * H * derivative C = 20 * T)
    (eT : 12 * C * derivative T - 30 * T * derivative C = 30 * H ^ 2) :
    ∃ h t : ℚ[X], h.map (algebraMap ℚ (AlgebraicClosure ℚ)) = H ∧
      t.map (algebraMap ℚ (AlgebraicClosure ℚ)) = T := by
  let f := algebraMap ℚ (AlgebraicClosure ℚ)
  have hc := coefficients_in_subfield f.fieldRange C H T hC
    (RingHom.mem_fieldRange.mpr hD) (RingHom.mem_fieldRange.mpr hH)
    (RingHom.mem_fieldRange.mpr hT) eD eH eT
  have hL : H ∈ Polynomial.lifts f :=
    (Polynomial.lifts_iff_coeff_lifts H).mpr fun n => RingHom.mem_fieldRange.mp (hc n).2.2.1
  have tL : T ∈ Polynomial.lifts f :=
    (Polynomial.lifts_iff_coeff_lifts T).mpr fun n => RingHom.mem_fieldRange.mp (hc n).2.2.2
  obtain ⟨h, hh⟩ := (Polynomial.mem_lifts H).mp hL
  obtain ⟨t, ht⟩ := (Polynomial.mem_lifts T).mp tL
  exact ⟨h, t, hh, ht⟩

end KleinDescent

namespace KleinSwitch

open Polynomial

variable {K : Type} [Field K] [CharZero K]

private theorem topTerm (a b c d : K) (i j : ℕ) :
    ((C a + C b * X) ^ i * (C c + C d * X) ^ j).coeff (i + j) = b ^ i * d ^ j := by
  have hn : (C a + C b * X).natDegree ≤ 1 := by compute_degree
  have hd : (C c + C d * X).natDegree ≤ 1 := by compute_degree
  rw [coeff_mul_add_eq_of_natDegree_le (df := i) (dg := j)]
  · have en := coeff_pow_of_natDegree_le (m := i) hn
    have ed := coeff_pow_of_natDegree_le (m := j) hd
    rw [mul_one] at en ed
    rw [en, ed]
    simp [coeff_one]
  · simpa using natDegree_pow_le_of_le i hn
  · simpa using natDegree_pow_le_of_le j hd

private theorem topV (a b c d : K) :
    (kleinVHom (C a + C b * X) (C c + C d * X)).coeff 12 = kleinVHom b d := by
  have e (x y : K[X]) : kleinVHom x y = x ^ 11 * y ^ 1 + 11 * (x ^ 6 * y ^ 6) - x ^ 1 * y ^ 11 := by
    unfold kleinVHom
    ring
  rw [e, coeff_sub, coeff_add, coeff_ofNat_mul, show _ = _ from topTerm a b c d 11 1,
    show _ = _ from topTerm a b c d 6 6, show _ = _ from topTerm a b c d 1 11]
  unfold kleinVHom
  ring

private lemma chooseDirection (a c : K) (hv : kleinVHom a c ≠ 0) :
    ∃ b d : K, a * d - b * c = -kleinVHom a c ∧ kleinVHom b d ≠ 0 ∧
      ∃ q : ℚ, dirV a c b d = algebraMap ℚ K q * kleinVHom a c := by
  let p := (a ^ 11 + 66 * a ^ 6 * c ^ 5 - 11 * a * c ^ 10) / 12
  let q := -(11 * a ^ 10 * c + 66 * a ^ 5 * c ^ 6 - c ^ 11) / 12
  let V := kleinVHom (C p + C a * X) (C q + C c * X)
  have hn : V ≠ 0 := by
    intro h
    apply hv
    rw [← topV p a q c]
    change V.coeff 12 = 0
    rw [h, coeff_zero]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, V.eval (m : K) ≠ 0 := by
    by_contra! hh
    have hinf : Set.Infinite ((fun n : ℕ => (n : K)) ⁻¹' {x | V.IsRoot x}) := by
      convert Set.infinite_univ (α := ℕ) using 1
      ext i
      simp only [Set.mem_preimage, Set.mem_setOf_eq, IsRoot, hh, Set.mem_univ]
    exact hinf ((Polynomial.finite_setOfPred_isRoot hn).preimage (Nat.cast_injective.injOn))
  refine ⟨p + a * m, q + c * m, ?_, ?_, 12 * m, ?_⟩
  · unfold p q kleinVHom
    ring
  · simpa only [V, kleinVHom, eval_mul, eval_add, eval_sub, eval_pow, eval_ofNat,
      eval_C, eval_X] using hm
  · rw [map_mul, map_natCast, map_ofNat]
    unfold dirV p q kleinVHom
    ring

private theorem normalised (a b c d : K)
    (hw : a * d - b * c = -kleinVHom a c) (hV : kleinVHom a c ≠ 0)
    (hq : ∃ q : ℚ, dirV a c b d = algebraMap ℚ K q * kleinVHom a c) :
    let n := C a + C b * X
    let z := C c + C d * X
    let v := C (kleinVHom a c)⁻¹ * kleinVHom n z
    let h := kleinHHom n z
    let t := kleinTHom n z
    v.eval 0 = 1 ∧ (∃ q : ℚ, algebraMap ℚ K q = (derivative v).eval 0) ∧
    12 * v * derivative (derivative v) - 11 * derivative v ^ 2 = -11 * h ∧
    12 * v * derivative h - 20 * h * derivative v = 20 * t ∧
    12 * v * derivative t - 30 * t * derivative v = 30 * h ^ 2 := by
  intro n z v h t
  obtain ⟨k, hk⟩ := hq
  have hc : C (kleinVHom a c)⁻¹ * C (kleinVHom a c) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hV, C_1]
  obtain ⟨ev, eh, et⟩ := klein_odes a b c d
  rw [hw, map_neg] at ev eh et
  have dn : derivative n = C b := by simp [n]
  have dz : derivative z = C d := by simp [z]
  refine ⟨?_, ⟨k, ?_⟩, ?_, ?_, ?_⟩
  · have hv0 : (kleinVHom n z).eval 0 = kleinVHom a c := by simp [n, z, kleinVHom]
    rw [show v = _ * kleinVHom n z from rfl, eval_mul, eval_C, hv0, inv_mul_cancel₀ hV]
  · have hv1 : (derivative (kleinVHom n z)).eval 0 = dirV a c b d := by
      rw [derivative_V, dn, dz]
      simp [n, z, dirV]
    unfold v
    rw [derivative_C_mul, eval_mul, eval_C, hv1, hk, mul_left_comm, inv_mul_cancel₀ hV, mul_one]
  · unfold v
    rw [derivative_C_mul, derivative_C_mul]
    linear_combination C (kleinVHom a c)⁻¹ ^ 2 * ev -
      11 * h * (C (kleinVHom a c)⁻¹ * C (kleinVHom a c) + 1) * hc
  · unfold v
    rw [derivative_C_mul]
    linear_combination C (kleinVHom a c)⁻¹ * eh + 20 * t * hc
  · unfold v
    rw [derivative_C_mul]
    linear_combination C (kleinVHom a c)⁻¹ * et + 30 * h ^ 2 * hc

end KleinSwitch

namespace KleinSwitch

open Polynomial

variable {K : Type} [Field K] [CharZero K]

private lemma smoothTop (a b c d : K) (hv : kleinVHom b d ≠ 0) :
    let n := C a + C b * X
    let z := C c + C d * X
    let H := kleinHHom n z
    let T := kleinTHom n z
    4 * ((-1 / 48 : K) * H.coeff 20) ^ 3 + 27 * ((1 / 864 : K) * T.coeff 30) ^ 2 ≠ 0 := by
  intro n z H T
  let V := kleinVHom n z
  have hdH : H.natDegree ≤ 20 := by unfold H kleinHHom n z; compute_degree
  have hdT : T.natDegree ≤ 30 := by unfold T kleinTHom n z; compute_degree
  have hdV : V.natDegree ≤ 12 := by unfold V kleinVHom n z; compute_degree
  have eH : (H ^ 3).coeff 60 = H.coeff 20 ^ 3 := coeff_pow_of_natDegree_le hdH
  have eT : (T ^ 2).coeff 60 = T.coeff 30 ^ 2 := coeff_pow_of_natDegree_le hdT
  have eV : (V ^ 5).coeff 60 = V.coeff 12 ^ 5 := coeff_pow_of_natDegree_le hdV
  have e : H ^ 3 - T ^ 2 = -(1728 * V ^ 5) := by rw [← neg_mul]; exact klein_syzygy n z
  have h : H.coeff 20 ^ 3 - T.coeff 30 ^ 2 = -(1728 * kleinVHom b d ^ 5) := by
    have hc : (H ^ 3 - T ^ 2).coeff 60 = (-(1728 * V ^ 5)).coeff 60 := by rw [e]
    rw [coeff_sub, coeff_neg, coeff_ofNat_mul, eH, eT, eV, show V.coeff 12 = _ from topV a b c d] at hc
    exact hc
  intro h0
  apply mul_ne_zero (by norm_num : (1728 : K) ≠ 0) (pow_ne_zero 5 hv)
  linear_combination h + 27648 * h0

private lemma coprime (a b c d : K) [IsAlgClosed K] (hw : a * d - b * c ≠ 0)
    (P Q : ℚ[X]) (hP : P.map (algebraMap ℚ K) =
      C (-1 / 48) * kleinHHom (C a + C b * X) (C c + C d * X))
    (hQ : Q.map (algebraMap ℚ K) =
      C (1 / 864) * kleinTHom (C a + C b * X) (C c + C d * X)) : IsCoprime P Q := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ K P Q).mpr
  intro x
  rw [← eval_map_algebraMap, ← eval_map_algebraMap, hP, hQ, eval_mul, eval_C, eval_mul, eval_C]
  by_contra! h
  have he := (mul_eq_zero.mp h.1).resolve_left (by norm_num)
  have ht := (mul_eq_zero.mp h.2).resolve_left (by norm_num)
  have hs := congrArg (eval x) (klein_syzygy (C a + C b * X) (C c + C d * X))
  rw [eval_sub, eval_pow, eval_pow, eval_mul, eval_neg, eval_ofNat, eval_pow, he, ht] at hs
  apply kleinH_eval_ne_zero_of_V_eval_zero hw _ he
  rw [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), sub_zero] at hs
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs.symm).resolve_left (by norm_num))

end KleinSwitch

open KleinSwitch Polynomial

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro A B ha hb hd
  let K := AlgebraicClosure ℚ
  let ι := algebraMap ℚ K
  obtain ⟨a, c, ea, ec, hv⟩ := KleinSwitch.exists_klein_seed (ι A) (ι B)
    ((map_ne_zero_iff ι ι.injective).mpr ha) ((map_ne_zero_iff ι ι.injective).mpr hb)
    (by simpa only [map_add, map_mul, map_pow, map_ofNat] using (map_ne_zero_iff ι ι.injective).mpr hd)
  obtain ⟨b, d, hw, htop, hq⟩ := chooseDirection a c hv
  obtain ⟨hv0, hder, ev, eh, et⟩ := normalised a b c d hw hv hq
  let n := C a + C b * X
  let z := C c + C d * X
  let H := kleinHHom n z
  let T := kleinTHom n z
  have hH : H.eval 0 = -48 * ι A := by
    simpa [H, kleinHHom, n, z] using ea
  have hT : T.eval 0 = 864 * ι B := by
    simpa [T, kleinTHom, n, z] using ec
  obtain ⟨p, q, hp, hq'⟩ := KleinDescent.exists_rational_polynomials
    (C (kleinVHom a c)⁻¹ * kleinVHom n z) H T hv0 hder
    ⟨-48 * A, by rw [hH, map_mul, map_neg, map_ofNat]⟩
    ⟨864 * B, by rw [hT, map_mul, map_ofNat]⟩ ev eh et
  let P := C (-1 / 48 : ℚ) * p
  let Q := C (1 / 864 : ℚ) * q
  change p.map ι = H at hp
  change q.map ι = T at hq'
  have hP : P.map ι = C (-1 / 48) * H := by
    simp only [P, Polynomial.map_mul, map_C, map_div₀, map_neg, map_one, map_ofNat, hp]
  have hQ : Q.map ι = C (1 / 864) * T := by
    simp only [Q, Polynomial.map_mul, map_C, map_div₀, map_one, map_ofNat, hq']
  have hn : a * d - b * c ≠ 0 := by rw [hw]; exact neg_ne_zero.mpr hv
  refine ⟨P, Q, ?_, ?_, KleinSwitch.coprime a b c d hn P Q hP hQ, ?_, ?_, ?_, a, b, c, d, hn, hP, hQ⟩
  · apply ι.injective
    rw [← eval₂_at_apply, ← eval_map, hP, map_zero, eval_mul, eval_C, hH]
    ring
  · apply ι.injective
    rw [← eval₂_at_apply, ← eval_map, hQ, map_zero, eval_mul, eval_C, hT]
    ring
  · rw [← natDegree_map_eq_of_injective ι.injective (p := P), hP]
    unfold H kleinHHom n z
    compute_degree
  · rw [← natDegree_map_eq_of_injective ι.injective (p := Q), hQ]
    unfold T kleinTHom n z
    compute_degree
  · intro e
    have h := congrArg ι e
    rw [map_add, map_mul, map_ofNat, map_pow, map_mul, map_ofNat, map_pow, map_zero,
      ← coeff_map, ← coeff_map, hP, hQ, coeff_C_mul, coeff_C_mul] at h
    exact smoothTop a b c d htop h
