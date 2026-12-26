import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_EllipticCurve_RubinSilverbergFamily.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_RubinSilverberg_kleinCurve_Psi3_eval_ne_zero.lean

/-!
# The Klein family has no rational 3-division root

The Klein forms and the short model are adapted from Fermat's Last Theorem
in Lean 4, copyright 2026 Anthropic, PBC, licensed under Apache 2.0 (see LICENSE).
The following proof uses only the two cusps at zero and infinity. It works
over every field of characteristic zero without assuming a fifth root of unity.

Writing y = 12x makes the 3-division equation monic. A rational function
solution would therefore be a polynomial, of degree at most ten. At zero
the triple root cannot lift, because its multiplicity does not divide five.
The simple root forces the fifth coefficient to be −18. At infinity the
same calculation forces the very same coefficient to be 18.
-/

namespace KleinSwitch

open Polynomial

def kleinH {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 20 - 228 * u ^ 15 + 494 * u ^ 10 + 228 * u ^ 5 + 1

def kleinT {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 30 + 522 * u ^ 25 - 10005 * u ^ 20 - 10005 * u ^ 10 - 522 * u ^ 5 + 1

def kleinCurve {K : Type*} [Field K] (u : K) : WeierstrassCurve K :=
  ⟨0, 0, 0, -kleinH u / 48, kleinT u / 864⟩

def quartic {R : Type*} [CommRing R] (H T y : R) : R :=
  y ^ 4 - (6 * (H * y ^ 2) - 8 * (T * y) + 3 * H ^ 2)

variable {K : Type*} [Field K]

/-- A bound uniform in the weights of the two coefficients. -/
theorem quartic_natDegree_le {d : ℕ} {H T y : K[X]}
    (hH : H.natDegree ≤ 2 * d) (hT : T.natDegree ≤ 3 * d)
    (hy : quartic H T y = 0) : y.natDegree ≤ d := by
  have h6 : (6 * (H * y ^ 2)).natDegree ≤ 2 * d + 2 * y.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, zero_add]
    exact natDegree_mul_le_of_le hH natDegree_pow_le
  have h8 : (8 * (T * y)).natDegree ≤ 3 * d + y.natDegree := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, zero_add]
    exact natDegree_mul_le_of_le hT le_rfl
  have h3 : (3 * H ^ 2).natDegree ≤ 2 * (2 * d) := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_ofNat, zero_add]
    exact natDegree_pow_le_of_le 2 hH
  have hb := natDegree_add_le_of_le (natDegree_sub_le_of_le h6 h8) h3
  unfold quartic at hy
  rw [← sub_eq_zero.mp hy, natDegree_pow] at hb
  rcases le_max_iff.mp hb with hab | hc
  · rcases le_max_iff.mp hab with ha | hb' <;> omega
  · omega

private theorem no_triple_lift (u v r : K[X]) (hv : v.coeff 0 ≠ 0) (hr : r.coeff 0 ≠ 0)
    (he : u ^ 3 * v = X ^ 5 * r) : False := by
  have hv' : v ≠ 0 := fun e => hv (by rw [e, coeff_zero])
  have hr' : r ≠ 0 := fun e => hr (by rw [e, coeff_zero])
  have hu : u ≠ 0 := by
    intro e
    apply mul_ne_zero (pow_ne_zero 5 (X_ne_zero : (X : K[X]) ≠ 0)) hr'
    rw [← he, e, zero_pow (by decide : 3 ≠ 0), zero_mul]
  have hd := congrArg natTrailingDegree he
  rw [natTrailingDegree_mul (pow_ne_zero 3 hu) hv',
    natTrailingDegree_mul (pow_ne_zero 5 X_ne_zero) hr', natTrailingDegree_X_pow,
    natTrailingDegree_eq_zero.mpr (Or.inr hv), natTrailingDegree_eq_zero.mpr (Or.inr hr),
    show u ^ 3 = u ^ 2 * u by ring, natTrailingDegree_mul (pow_ne_zero 2 hu) hu,
    pow_two, natTrailingDegree_mul hu hu] at hd
  omega

private theorem reflect_num_mul (n : ℕ) [n.AtLeastTwo] (f : K[X]) (N : ℕ) :
    reflect N (ofNat(n) * f) = ofNat(n) * reflect N f := by
  simpa only [C_ofNat] using reflect_C_mul f (ofNat(n) : K) N

private theorem reflect_sq {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) :
    reflect (n + n) (p ^ 2) = reflect n p ^ 2 := by
  simpa only [pow_two] using reflect_mul p p hp hp

private theorem reflect_fourth {n : ℕ} {p : K[X]} (hp : p.natDegree ≤ n) :
    reflect ((n + n) + (n + n)) (p ^ 4) = reflect n p ^ 4 := by
  have hp₂ : (p ^ 2).natDegree ≤ n + n := by rw [pow_two]; exact natDegree_mul_le_of_le hp hp
  have h4 (Q : K[X]) : Q ^ 4 = (Q ^ 2) ^ 2 := by ring
  rw [h4 p, reflect_sq hp₂, reflect_sq hp, ← h4]

private theorem reflect_quartic_aux (a b c d : K[X]) (N : ℕ)
    (hy : a - (6 * b - 8 * c + 3 * d) = 0) :
    reflect N a - (6 * reflect N b - 8 * reflect N c + 3 * reflect N d) = 0 := by
  rw [← reflect_num_mul, ← reflect_num_mul, ← reflect_num_mul,
    ← reflect_sub, ← reflect_add, ← reflect_sub, hy, reflect_zero]

private theorem reflect_quartic_core {H T y : K[X]} {n : ℕ}
    (hH : H.natDegree ≤ n+n) (hT : T.natDegree ≤ (n+n)+n) (hd : y.natDegree ≤ n)
    (hy : quartic H T y = 0) :
    quartic (reflect (n+n) H) (reflect ((n+n)+n) T) (reflect n y) = 0 := by
  have hd₂ : (y ^ 2).natDegree ≤ n+n := by rw [pow_two]; exact natDegree_mul_le_of_le hd hd
  have he := reflect_quartic_aux (y^4) (H*y^2) (T*y) (H^2) ((n+n)+(n+n)) hy
  have ht := reflect_mul T y hT hd
  rw [Nat.add_assoc (n+n) n n] at ht
  rw [reflect_fourth hd, reflect_sq hH, reflect_mul H (y ^ 2) hH hd₂, ht, reflect_sq hd] at he
  exact he

private theorem reflect_quartic {H T y : K[X]} (hH : H.natDegree ≤ 20)
    (hT : T.natDegree ≤ 30) (hy : quartic H T y = 0) :
    quartic (reflect 20 H) (reflect 30 T) (reflect 10 y) = 0 := by
  have hd : y.natDegree ≤ 10 := quartic_natDegree_le (d := 10) hH hT hy
  exact reflect_quartic_core (n := 10) hH hT hd hy

variable [CharZero K]

set_option maxHeartbeats 800000 in
/-- The sign of the first perturbation distinguishes the two cusps. -/
theorem cusp_fifth_coeff (y h t : K[X]) (s : K) (hs : s ≠ 0)
    (hh : h.eval 0 = 228 * s) (ht : t.eval 0 = -522 * s)
    (he : quartic (1 + X ^ 5 * h) (1 + X ^ 5 * t) y = 0) :
    y.coeff 5 = -18 * s := by
  let r : K[X] := 6 * h * y ^ 2 - 8 * t * y + 3 * h * (2 + X ^ 5 * h)
  have hfac : (y - 1) ^ 3 * (y + 3) = X ^ 5 * r := by
    unfold quartic at he
    dsimp only [r]
    linear_combination he
  have hne : y.eval 0 ≠ 1 := by
    intro h1
    have hv : (y + 3).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_add, eval_ofNat, h1]
      norm_num
    have hr : r.eval 0 = 6912 * s := by
      simp only [r, eval_sub, eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, hh, ht, h1]
      ring
    exact no_triple_lift (y - 1) (y + 3) r hv (by
      rw [coeff_zero_eq_eval_zero, hr]
      exact mul_ne_zero (by norm_num) hs) hfac
  have hnd : ¬ (X : K[X]) ∣ y - 1 := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_one, sub_eq_zero]
    exact hne
  have hc : IsCoprime ((X : K[X]) ^ 5) ((y - 1) ^ 3) :=
    (irreducible_X.coprime_iff_not_dvd.mpr hnd).pow
  obtain ⟨q, hq⟩ : X ^ 5 ∣ y + 3 := hc.dvd_of_dvd_mul_left ⟨r, hfac⟩
  have hy : y.eval 0 = -3 := by
    have hzero := congrArg (eval (0 : K)) hq
    simp only [eval_add, eval_ofNat, eval_mul, eval_pow, eval_X,
      zero_pow (by decide : 5 ≠ 0), zero_mul] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hq' : (y - 1) ^ 3 * q = r := by
    apply mul_left_cancel₀ (pow_ne_zero 5 (X_ne_zero : (X : K[X]) ≠ 0))
    rw [← hfac, hq, mul_left_comm (X ^ 5)]
  have hz := congrArg (eval (0 : K)) hq'
  simp only [r, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one,
    hh, ht, hy] at hz
  have hq0 : q.eval 0 = -18 * s := by
    apply mul_left_cancel₀ (show (-64 : K) ≠ 0 by norm_num)
    linear_combination hz
  calc
    y.coeff 5 = (y + 3).coeff 5 := by
      rw [coeff_add, coeff_eq_zero_of_natDegree_lt (p := (3 : K[X])) (n := 5) (by simp), add_zero]
    _ = q.coeff 0 := by rw [hq]; exact coeff_X_pow_mul q 5 0
    _ = _ := by rw [coeff_zero_eq_eval_zero, hq0]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem klein_quartic_poly_ne_zero (y : K[X]) :
    quartic (kleinH X) (kleinT X) y ≠ 0 := by
  intro hy
  have hH : (kleinH (X : K[X])).natDegree ≤ 20 := by unfold kleinH; compute_degree
  have hT : (kleinT (X : K[X])).natDegree ≤ 30 := by unfold kleinT; compute_degree
  have hinf := reflect_quartic hH hT hy
  have h0 : y.coeff 5 = -18 * 1 := by
    refine cusp_fifth_coeff y (228 + 494 * X ^ 5 - 228 * X ^ 10 + X ^ 15)
      (-522 - 10005 * X ^ 5 - 10005 * X ^ 15 + 522 * X ^ 20 + X ^ 25)
      1 one_ne_zero (by norm_num) (by norm_num) ?_
    have hh : kleinH (X : K[X]) =
        1 + X ^ 5 * (228 + 494 * X ^ 5 - 228 * X ^ 10 + X ^ 15) := by
      unfold kleinH
      ring
    have ht : kleinT (X : K[X]) =
        1 + X ^ 5 * (-522 - 10005 * X ^ 5 - 10005 * X ^ 15 + 522 * X ^ 20 + X ^ 25) := by
      unfold kleinT
      ring
    rw [hh, ht] at hy
    exact hy
  have hHr : reflect 20 (kleinH (X : K[X])) =
      1 + X ^ 5 * (-228 + 494 * X ^ 5 + 228 * X ^ 10 + X ^ 15) := by
    simp only [kleinH, reflect_add, reflect_sub, reflect_num_mul, reflect_monomial,
      reflect_one, show revAt 20 20 = 0 from rfl, show revAt 20 15 = 5 from rfl,
      show revAt 20 10 = 10 from rfl, show revAt 20 5 = 15 from rfl]
    ring
  have hTr : reflect 30 (kleinT (X : K[X])) =
      1 + X ^ 5 * (522 - 10005 * X ^ 5 - 10005 * X ^ 15 - 522 * X ^ 20 + X ^ 25) := by
    simp only [kleinT, reflect_add, reflect_sub, reflect_num_mul, reflect_monomial,
      reflect_one, show revAt 30 30 = 0 from rfl, show revAt 30 25 = 5 from rfl,
      show revAt 30 20 = 10 from rfl, show revAt 30 10 = 20 from rfl, show revAt 30 5 = 25 from rfl]
    ring
  rw [hHr, hTr] at hinf
  have hinf5 := cusp_fifth_coeff (reflect 10 y)
    (-228 + 494 * X ^ 5 + 228 * X ^ 10 + X ^ 15)
    (522 - 10005 * X ^ 5 - 10005 * X ^ 15 - 522 * X ^ 20 + X ^ 25)
    (-1) (by norm_num) (by norm_num) (by norm_num) hinf
  rw [coeff_reflect, show revAt 10 5 = 5 from rfl, h0] at hinf5
  norm_num at hinf5

/-- Monicity rules out extra roots with polynomial denominators. -/
theorem klein_quartic_ratFunc_ne_zero (y : RatFunc K) :
    quartic (kleinH RatFunc.X) (kleinT RatFunc.X) y ≠ 0 := by
  intro hy
  let P : K[X][X] := quartic (C (kleinH X)) (C (kleinT X)) X
  have hm : P.Monic := by
    unfold P quartic
    apply monic_X_pow_sub
    refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 2) ?_) ?_
    · compute_degree
    · norm_num
  have ha : aeval y P = 0 := by
    simpa only [P, quartic, kleinH, kleinT, aeval_X, aeval_C, map_sub, map_add,
      map_mul, map_pow, map_ofNat, map_one, RatFunc.algebraMap_X] using hy
  obtain ⟨q, hq, _⟩ := exists_integer_of_is_root_of_monic hm ha
  apply klein_quartic_poly_ne_zero q
  apply IsFractionRing.injective K[X] (RatFunc K)
  rw [hq] at hy
  simpa only [quartic, kleinH, kleinT, map_sub, map_add, map_mul, map_pow,
    map_ofNat, map_one, map_zero, RatFunc.algebraMap_X] using hy

set_option maxHeartbeats 800000 in
theorem kleinCurve_Psi3_eval_ne_zero (x : RatFunc K) :
    (kleinCurve (RatFunc.X : RatFunc K)).Ψ₃.eval x ≠ 0 := by
  intro hx
  apply klein_quartic_ratFunc_ne_zero (12 * x)
  have he : quartic (kleinH RatFunc.X) (kleinT RatFunc.X) (12 * x) =
      6912 * (kleinCurve (RatFunc.X : RatFunc K)).Ψ₃.eval x := by
    simp only [kleinCurve, quartic, WeierstrassCurve.Ψ₃, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
      eval_add, eval_mul, eval_pow, eval_ofNat, eval_X, eval_C]
    field_simp <;> ring
  rw [he, hx, mul_zero]

end KleinSwitch

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro K h c u H T x
  exact KleinSwitch.kleinCurve_Psi3_eval_ne_zero x
