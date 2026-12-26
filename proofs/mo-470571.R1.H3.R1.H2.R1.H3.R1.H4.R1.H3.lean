import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Elementary eighth-system Gauss-lemma proof of the 16th-power reciprocity law
-- for singly-even generalized Fermat primes p = (2 * m)^4 + 1 (m odd).
-- Using the balanced odd-coordinate cube Omega in [-(2m-1), 2m-1]^4 and
-- the eighth-system E = {u in Omega : u0 > 0, u1 > 0, u3 > 0}, multiplication
-- by (1 + z^2) with z = 2 * m reduces with carries in {-1, 1} into Omega,
-- and the exponent sum over E evaluates by a 9x9 cell decomposition to
-- 112 h^4 + 216 h^3 + 144 h^2 + 36 h + 3 = 4 h + 3 (mod 8), where m = 2h + 1.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3

/-- 4-tuple of integers representing base-(2m) digits. -/
private abbrev T4 := ℤ × ℤ × ℤ × ℤ

/-- Eighth-system index type: Bool selects sign of u2 (true = positive, false = negative). -/
private abbrev E (m : ℕ) := Bool × Fin m × Fin m × Fin m × Fin m

/-- Valid balanced odd 4-tuple for parameter m. -/
private def Valid (m : ℕ) (w : T4) : Prop :=
  (w.1 % 2 = 1 ∧ |w.1| ≤ 2 * (m : ℤ) - 1) ∧
  (w.2.1 % 2 = 1 ∧ |w.2.1| ≤ 2 * (m : ℤ) - 1) ∧
  (w.2.2.1 % 2 = 1 ∧ |w.2.2.1| ≤ 2 * (m : ℤ) - 1) ∧
  (w.2.2.2 % 2 = 1 ∧ |w.2.2.2| ≤ 2 * (m : ℤ) - 1)

/-- Convert an index in E m to its balanced odd 4-tuple. -/
private def tupleOfE {m : ℕ} (x : E m) : T4 :=
  let (b, i0, i1, i2, i3) := x
  (2 * (i0.1 : ℤ) + 1,
   2 * (i1.1 : ℤ) + 1,
   if b then 2 * (i2.1 : ℤ) + 1 else -(2 * (i2.1 : ℤ) + 1),
   2 * (i3.1 : ℤ) + 1)

/-- Integer evaluation in base 2*m. -/
private def evalZ (m : ℕ) (w : T4) : ℤ :=
  w.1 + w.2.1 * (2 * (m : ℤ)) + w.2.2.1 * (2 * (m : ℤ)) ^ 2 + w.2.2.2 * (2 * (m : ℤ)) ^ 3

/-- Evaluation modulo p = (2 * m)^4 + 1. -/
private def evalMod (m : ℕ) (w : T4) : ZMod ((2 * m) ^ 4 + 1) :=
  (evalZ m w : ZMod ((2 * m) ^ 4 + 1))

/-- Signed cyclic shift corresponding to multiplication by z = 2 * m. -/
private def rot (w : T4) : T4 :=
  (-w.2.2.2, w.1, w.2.1, w.2.2.1)

/-- Inverse signed cyclic shift. -/
private def invRot (w : T4) : T4 :=
  (w.2.1, w.2.2.1, w.2.2.2, -w.1)

private lemma rot_invRot (w : T4) : rot (invRot w) = w := by
  rcases w with ⟨a, b, c, d⟩
  simp [rot, invRot]

private lemma rot_iter_invRot_iter (e : ℕ) (w : T4) :
    rot^[e] (invRot^[e] w) = w := by
  induction e generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, rot_invRot]

private lemma valid_rot {m : ℕ} {w : T4} (hw : Valid m w) : Valid m (rot w) := by
  rcases w with ⟨a, b, c, d⟩
  dsimp only [Valid, rot] at hw ⊢
  rcases hw with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩
  refine ⟨⟨?_, ?_⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩⟩
  · omega
  · simpa [abs_neg] using hd2

private lemma valid_invRot {m : ℕ} {w : T4} (hw : Valid m w) : Valid m (invRot w) := by
  rcases w with ⟨a, b, c, d⟩
  dsimp only [Valid, invRot] at hw ⊢
  rcases hw with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩
  refine ⟨⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩, ⟨?_, ?_⟩⟩
  · omega
  · simpa [abs_neg] using ha2

private lemma valid_rot_iter {m : ℕ} (k : ℕ) {w : T4} (hw : Valid m w) : Valid m (rot^[k] w) := by
  induction k generalizing w with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (valid_rot hw)

private lemma valid_invRot_iter {m : ℕ} (k : ℕ) {w : T4} (hw : Valid m w) : Valid m (invRot^[k] w) := by
  induction k generalizing w with
  | zero => exact hw
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (valid_invRot hw)

private lemma valid_tupleOfE {m : ℕ} (x : E m) : Valid m (tupleOfE x) := by
  rcases x with ⟨b, i0, i1, i2, i3⟩
  have h0 : (i0.1 : ℤ) < (m : ℤ) := by exact_mod_cast i0.2
  have h1 : (i1.1 : ℤ) < (m : ℤ) := by exact_mod_cast i1.2
  have h2 : (i2.1 : ℤ) < (m : ℤ) := by exact_mod_cast i2.2
  have h3 : (i3.1 : ℤ) < (m : ℤ) := by exact_mod_cast i3.2
  cases b <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [tupleOfE, Bool.false_eq_true, ite_true, ite_false] <;>
    (try rw [abs_of_nonneg (by omega)]) <;>
    (try rw [abs_of_nonpos (by omega)]) <;> omega

private lemma evalZ_abs_lt {m : ℕ} (hm : 1 ≤ m) {d : T4}
    (h0 : |d.1| ≤ 2 * (m : ℤ) - 1)
    (h1 : |d.2.1| ≤ 2 * (m : ℤ) - 1)
    (h2 : |d.2.2.1| ≤ 2 * (m : ℤ) - 1)
    (h3 : |d.2.2.2| ≤ 2 * (m : ℤ) - 1) :
    |evalZ m d| < (((2 * m) ^ 4 + 1 : ℕ) : ℤ) := by
  set B : ℤ := 2 * (m : ℤ)
  have hB : 2 ≤ B := by omega
  have hB0 : 0 ≤ B := by omega
  have htri : |evalZ m d| ≤ |d.1| + |d.2.1| * B + |d.2.2.1| * B ^ 2 + |d.2.2.2| * B ^ 3 := by
    unfold evalZ
    have h1' : |d.2.1 * B| = |d.2.1| * B := by rw [abs_mul, abs_of_nonneg hB0]
    have h2' : |d.2.2.1 * B ^ 2| = |d.2.2.1| * B ^ 2 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 2)]
    have h3' : |d.2.2.2 * B ^ 3| = |d.2.2.2| * B ^ 3 := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hB0 3)]
    calc |d.1 + d.2.1 * B + d.2.2.1 * B ^ 2 + d.2.2.2 * B ^ 3|
        ≤ |d.1 + d.2.1 * B + d.2.2.1 * B ^ 2| + |d.2.2.2 * B ^ 3| := abs_add_le _ _
      _ ≤ (|d.1 + d.2.1 * B| + |d.2.2.1 * B ^ 2|) + |d.2.2.2 * B ^ 3| := by
          gcongr; exact abs_add_le _ _
      _ ≤ (|d.1| + |d.2.1 * B|) + |d.2.2.1 * B ^ 2| + |d.2.2.2 * B ^ 3| := by
          gcongr; exact abs_add_le _ _
      _ = |d.1| + |d.2.1| * B + |d.2.2.1| * B ^ 2 + |d.2.2.2| * B ^ 3 := by
          rw [h1', h2', h3']
  have hbound : |d.1| + |d.2.1| * B + |d.2.2.1| * B ^ 2 + |d.2.2.2| * B ^ 3 ≤
      (B - 1) + (B - 1) * B + (B - 1) * B ^ 2 + (B - 1) * B ^ 3 := by
    have h1' : |d.2.1| * B ≤ (B - 1) * B := mul_le_mul_of_nonneg_right h1 hB0
    have h2' : |d.2.2.1| * B ^ 2 ≤ (B - 1) * B ^ 2 :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hB0 2)
    have h3' : |d.2.2.2| * B ^ 3 ≤ (B - 1) * B ^ 3 :=
      mul_le_mul_of_nonneg_right h3 (pow_nonneg hB0 3)
    linarith
  have halg : (B - 1) + (B - 1) * B + (B - 1) * B ^ 2 + (B - 1) * B ^ 3 = B ^ 4 - 1 := by ring
  have hcast : (((2 * m) ^ 4 + 1 : ℕ) : ℤ) = B ^ 4 + 1 := by push_cast [B]; ring
  linarith

private lemma evalZ_eq_zero_of_bounded {m : ℕ} (hm : 1 ≤ m) {d : T4}
    (h0 : |d.1| ≤ 2 * (m : ℤ) - 1)
    (h1 : |d.2.1| ≤ 2 * (m : ℤ) - 1)
    (h2 : |d.2.2.1| ≤ 2 * (m : ℤ) - 1)
    (h3 : |d.2.2.2| ≤ 2 * (m : ℤ) - 1)
    (heq : evalZ m d = 0) : d = (0, 0, 0, 0) := by
  rcases d with ⟨d0, d1, d2, d3⟩
  set B : ℤ := 2 * (m : ℤ)
  have hB : 2 ≤ B := by omega
  simp only [evalZ] at heq
  have hd0_dvd : B ∣ d0 := ⟨-(d1 + d2 * B + d3 * B ^ 2), by linarith⟩
  have hd0 : d0 = 0 := by
    obtain ⟨k, hk⟩ := hd0_dvd
    have : |d0| ≤ B - 1 := h0
    rw [hk, abs_mul, abs_of_nonneg (by omega : 0 ≤ B)] at this
    have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
    have : k = 0 := abs_eq_zero.mp hk0
    rw [hk, this, mul_zero]
  rw [hd0, zero_add] at heq
  have heq1 : d1 + d2 * B + d3 * B ^ 2 = 0 := by
    have : B * (d1 + d2 * B + d3 * B ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  have hd1_dvd : B ∣ d1 := ⟨-(d2 + d3 * B), by linarith⟩
  have hd1 : d1 = 0 := by
    obtain ⟨k, hk⟩ := hd1_dvd
    have : |d1| ≤ B - 1 := h1
    rw [hk, abs_mul, abs_of_nonneg (by omega : 0 ≤ B)] at this
    have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
    have : k = 0 := abs_eq_zero.mp hk0
    rw [hk, this, mul_zero]
  rw [hd1, zero_add] at heq1
  have heq2 : d2 + d3 * B = 0 := by
    have : B * (d2 + d3 * B) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by omega)
  have hd2_dvd : B ∣ d2 := ⟨-d3, by linarith⟩
  have hd2 : d2 = 0 := by
    obtain ⟨k, hk⟩ := hd2_dvd
    have : |d2| ≤ B - 1 := h2
    rw [hk, abs_mul, abs_of_nonneg (by omega : 0 ≤ B)] at this
    have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
    have : k = 0 := abs_eq_zero.mp hk0
    rw [hk, this, mul_zero]
  rw [hd2, zero_add] at heq2
  have hd3 : d3 = 0 := (mul_eq_zero.mp heq2).resolve_right (by omega)
  simp [hd0, hd1, hd2, hd3]

private lemma evalMod_ne_zero {m : ℕ} (hm : 1 ≤ m) {w : T4} (hw : Valid m w) :
    evalMod m w ≠ 0 := by
  intro h0
  have hdvd : ((((2 * m) ^ 4 + 1 : ℕ) : ℤ)) ∣ evalZ m w :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (evalZ m w) ((2 * m) ^ 4 + 1)).mp h0
  have hlt : |evalZ m w| < (((2 * m) ^ 4 + 1 : ℕ) : ℤ) :=
    evalZ_abs_lt hm hw.1.2 hw.2.1.2 hw.2.2.1.2 hw.2.2.2.2
  have hzero : evalZ m w = 0 := by
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * m) ^ 4 + 1 : ℕ))] at hlt
    have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
    rw [hk, abs_eq_zero.mp hk0, mul_zero]
  have hodd : evalZ m w % 2 = 1 := by
    unfold evalZ
    have hw1 : w.1 % 2 = 1 := hw.1.1
    have h2 : (w.2.1 * (2 * (m : ℤ)) + w.2.2.1 * (2 * (m : ℤ)) ^ 2 +
        w.2.2.2 * (2 * (m : ℤ)) ^ 3) % 2 = 0 := by
      have : 2 ∣ (w.2.1 * (2 * (m : ℤ)) + w.2.2.1 * (2 * (m : ℤ)) ^ 2 +
          w.2.2.2 * (2 * (m : ℤ)) ^ 3) :=
        ⟨w.2.1 * m + w.2.2.1 * (2 * m ^ 2) + w.2.2.2 * (4 * m ^ 3), by ring⟩
      exact Int.emod_eq_zero_of_dvd this
    omega
  omega

private lemma evalMod_inj {m : ℕ} (hm : 1 ≤ m) {w w' : T4} (hw : Valid m w) (hw' : Valid m w')
    (heq : evalMod m w = evalMod m w') : w = w' := by
  have hsub0 : ((evalZ m w - evalZ m w' : ℤ) : ZMod ((2 * m) ^ 4 + 1)) = 0 := by
    push_cast
    exact sub_eq_zero.mpr heq
  have hdvd : ((((2 * m) ^ 4 + 1 : ℕ) : ℤ)) ∣ evalZ m w - evalZ m w' :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
  set d : T4 := ((w.1 - w'.1) / 2, (w.2.1 - w'.2.1) / 2,
                 (w.2.2.1 - w'.2.2.1) / 2, (w.2.2.2 - w'.2.2.2) / 2)
  have h20 : w.1 - w'.1 = 2 * d.1 := by have := hw.1.1; have := hw'.1.1; simp only [d]; omega
  have h21 : w.2.1 - w'.2.1 = 2 * d.2.1 := by
    have := hw.2.1.1; have := hw'.2.1.1; simp only [d]; omega
  have h22 : w.2.2.1 - w'.2.2.1 = 2 * d.2.2.1 := by
    have := hw.2.2.1.1; have := hw'.2.2.1.1; simp only [d]; omega
  have h23 : w.2.2.2 - w'.2.2.2 = 2 * d.2.2.2 := by
    have := hw.2.2.2.1; have := hw'.2.2.2.1; simp only [d]; omega
  have heval_sub : evalZ m w - evalZ m w' = 2 * evalZ m d := by
    unfold evalZ
    linear_combination h20 + h21 * (2 * (m : ℤ)) +
      h22 * (2 * (m : ℤ)) ^ 2 + h23 * (2 * (m : ℤ)) ^ 3
  rw [heval_sub] at hdvd
  have hcop : IsCoprime ((((2 * m) ^ 4 + 1 : ℕ) : ℤ)) (2 : ℤ) := by
    refine ⟨1, -(8 * (m : ℤ) ^ 4), ?_⟩
    push_cast
    ring
  have hdvd_d : ((((2 * m) ^ 4 + 1 : ℕ) : ℤ)) ∣ evalZ m d :=
    hcop.dvd_of_dvd_mul_left hdvd
  have hb0 : |d.1| ≤ 2 * (m : ℤ) - 1 := by
    have a := abs_le.mp hw.1.2; have b := abs_le.mp hw'.1.2
    rw [abs_le]; omega
  have hb1 : |d.2.1| ≤ 2 * (m : ℤ) - 1 := by
    have a := abs_le.mp hw.2.1.2; have b := abs_le.mp hw'.2.1.2
    rw [abs_le]; omega
  have hb2 : |d.2.2.1| ≤ 2 * (m : ℤ) - 1 := by
    have a := abs_le.mp hw.2.2.1.2; have b := abs_le.mp hw'.2.2.1.2
    rw [abs_le]; omega
  have hb3 : |d.2.2.2| ≤ 2 * (m : ℤ) - 1 := by
    have a := abs_le.mp hw.2.2.2.2; have b := abs_le.mp hw'.2.2.2.2
    rw [abs_le]; omega
  have hlt : |evalZ m d| < (((2 * m) ^ 4 + 1 : ℕ) : ℤ) := evalZ_abs_lt hm hb0 hb1 hb2 hb3
  have hzero : evalZ m d = 0 := by
    obtain ⟨k, hk⟩ := hdvd_d
    rw [hk, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((2 * m) ^ 4 + 1 : ℕ))] at hlt
    have hk0 : |k| = 0 := by have := abs_nonneg k; nlinarith
    rw [hk, abs_eq_zero.mp hk0, mul_zero]
  have hd0 : d = (0, 0, 0, 0) := evalZ_eq_zero_of_bounded hm hb0 hb1 hb2 hb3 hzero
  have hd0_1 : d.1 = 0 := congrArg Prod.fst hd0
  have hd0_2 : d.2.1 = 0 := congrArg (fun t => t.2.1) hd0
  have hd0_3 : d.2.2.1 = 0 := congrArg (fun t => t.2.2.1) hd0
  have hd0_4 : d.2.2.2 = 0 := congrArg (fun t => t.2.2.2) hd0
  rcases w with ⟨a0, a1, a2, a3⟩
  rcases w' with ⟨b0, b1, b2, b3⟩
  simp only at h20 h21 h22 h23 hd0_1 hd0_2 hd0_3 hd0_4
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

private lemma evalMod_rot (m : ℕ) (w : T4) :
    evalMod m (rot w) = ((2 * m : ℕ) : ZMod ((2 * m) ^ 4 + 1)) * evalMod m w := by
  have hsub : evalZ m (rot w) - (2 * (m : ℤ)) * evalZ m w =
      -w.2.2.2 * (((2 * m) ^ 4 + 1 : ℕ) : ℤ) := by
    unfold evalZ rot
    push_cast
    ring
  have h0 : ((evalZ m (rot w) - (2 * (m : ℤ)) * evalZ m w : ℤ) : ZMod ((2 * m) ^ 4 + 1)) = 0 := by
    rw [hsub]
    push_cast
    have hp0 : ((((2 * m) ^ 4 + 1 : ℕ) : ZMod ((2 * m) ^ 4 + 1))) = 0 :=
      ZMod.natCast_self ((2 * m) ^ 4 + 1)
    push_cast at hp0
    linear_combination -w.2.2.2 * hp0
  unfold evalMod
  push_cast at h0 ⊢
  exact sub_eq_zero.mp h0

private lemma evalMod_rot_iter (m : ℕ) (e : ℕ) (w : T4) :
    evalMod m (rot^[e] w) = ((2 * m : ℕ) : ZMod ((2 * m) ^ 4 + 1)) ^ e * evalMod m w := by
  induction e generalizing w with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, evalMod_rot]
    ring

/-- Comparison into Fin 3: 0 = lt, 1 = eq, 2 = gt. -/
private def cmp3 (a b : ℕ) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

/-- Cell of a pair (i, j) in Fin m x Fin m: (cmp3 i j, cmp3 (i + j) (m - 1)). -/
private def cellOf (m : ℕ) (i j : Fin m) : Fin 3 × Fin 3 :=
  (cmp3 i.1 j.1, cmp3 (i.1 + j.1) (m - 1))

/-- Sign-pattern exponent e in {0..7} sending (s0, s1, s2, s3) via invRot^e to (true, true, _, true). -/
private def eOfSigns (s0 s1 s2 s3 : Bool) : ℕ :=
  match s0, s1, s2, s3 with
  | true,  true,  true,  true  => 0
  | false, true,  true,  true  => 1
  | false, false, true,  true  => 2
  | false, false, false, true  => 3
  | false, false, false, false => 4
  | true,  false, false, false => 5
  | true,  true,  false, false => 6
  | true,  true,  true,  false => 7
  | true,  true,  false, true  => 0
  | false, true,  true,  false => 1
  | true,  false, true,  true  => 2
  | false, true,  false, true  => 3
  | false, false, true,  false => 4
  | true,  false, false, true  => 5
  | false, true,  false, false => 6
  | true,  false, true,  false => 7

private lemma eOfSigns_lt_eight (s0 s1 s2 s3 : Bool) : eOfSigns s0 s1 s2 s3 < 8 := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

private lemma invRot_eOfSigns_pos (w : T4)
    (h0 : w.1 ≠ 0) (h1 : w.2.1 ≠ 0) (h2 : w.2.2.1 ≠ 0) (h3 : w.2.2.2 ≠ 0) :
    let e := eOfSigns (decide (0 < w.1)) (decide (0 < w.2.1))
                      (decide (0 < w.2.2.1)) (decide (0 < w.2.2.2))
    let w' := invRot^[e] w
    0 < w'.1 ∧ 0 < w'.2.1 ∧ 0 < w'.2.2.2 := by
  rcases w with ⟨a, b, c, d⟩
  simp only at h0 h1 h2 h3 ⊢
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hc : 0 < c <;> by_cases hd : 0 < d <;>
  · simp [ha, hb, hc, hd, eOfSigns, invRot, Function.iterate_succ_apply']
    try omega

/-- Explicit carries c0, c1, c2, c3 in {-1, 1} for reducing (1 + z^2) * tupleOfE x into Omega. -/
private def carries {m : ℕ} (x : E m) : T4 :=
  let (b, i0, i1, i2, i3) := x
  if b then
    let c0 : ℤ := if i0.1 > i2.1 then -1 else 1
    let c1 : ℤ := if i1.1 > i3.1 then -1 else if i1.1 < i3.1 then 1 else c0
    (c0, c1, -1, -1)
  else
    let c1 : ℤ := if i1.1 < i3.1 then 1 else -1
    let c2 : ℤ := if i0.1 > i2.1 then -1 else if i0.1 < i2.1 then 1 else c1
    (-1, c1, c2, -1)

/-- Reduced 4-tuple in Omega congruent to (1 + z^2) * tupleOfE x modulo p. -/
private def red {m : ℕ} (x : E m) : T4 :=
  let u := tupleOfE x
  let v0 := u.1 - u.2.2.1
  let v1 := u.2.1 - u.2.2.2
  let v2 := u.1 + u.2.2.1
  let v3 := u.2.1 + u.2.2.2
  let c := carries x
  (v0 + 2 * (m : ℤ) * c.1 + c.2.2.2,
   v1 + 2 * (m : ℤ) * c.2.1 - c.1,
   v2 + 2 * (m : ℤ) * c.2.2.1 - c.2.1,
   v3 + 2 * (m : ℤ) * c.2.2.2 - c.2.2.1)

private lemma evalMod_red {m : ℕ} (x : E m) :
    evalMod m (red x) =
      (1 + ((2 * m : ℕ) : ZMod ((2 * m) ^ 4 + 1)) ^ 2) * evalMod m (tupleOfE x) := by
  set u := tupleOfE x
  set c := carries x
  have hsub : evalZ m (red x) - (1 + (2 * (m : ℤ)) ^ 2) * evalZ m u =
      (c.2.2.2 - u.2.2.1 - u.2.2.2 * (2 * (m : ℤ))) * (((2 * m) ^ 4 + 1 : ℕ) : ℤ) := by
    unfold evalZ red
    dsimp only [u, c]
    push_cast
    ring
  have h0 : ((evalZ m (red x) - (1 + (2 * (m : ℤ)) ^ 2) * evalZ m u : ℤ) :
      ZMod ((2 * m) ^ 4 + 1)) = 0 := by
    rw [hsub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
  unfold evalMod
  push_cast at h0 ⊢
  exact sub_eq_zero.mp h0

private lemma valid_red {m : ℕ} (x : E m) : Valid m (red x) := by
  rcases x with ⟨b, i0, i1, i2, i3⟩
  have h0 : (i0.1 : ℤ) < (m : ℤ) := by exact_mod_cast i0.2
  have h1 : (i1.1 : ℤ) < (m : ℤ) := by exact_mod_cast i1.2
  have h2 : (i2.1 : ℤ) < (m : ℤ) := by exact_mod_cast i2.2
  have h3 : (i3.1 : ℤ) < (m : ℤ) := by exact_mod_cast i3.2
  cases b <;>
  · simp only [Valid, red, tupleOfE, carries, Bool.false_eq_true, ite_true, ite_false]
    split_ifs <;>
    · try dsimp only
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      (try rw [abs_le]) <;> omega

/-- Cell-level formula for the exponent e in {0..7}. -/
private def eOfCell (b : Bool) (c02 c13 : Fin 3 × Fin 3) : ℕ :=
  let (cd02, cs02) := c02
  let (cd13, cs13) := c13
  if b then
    let c0 : Bool := decide (cd02 ≠ 2)
    let c1 : Bool := if cd13 = 2 then false else if cd13 = 0 then true else c0
    let s0 : Bool := c0
    let s1 : Bool := c1
    let s2 : Bool := if cs02 = 2 then true else if cs02 = 0 then false else !c1
    let s3 : Bool := decide (cs13 ≠ 0)
    eOfSigns s0 s1 s2 s3
  else
    let c1 : Bool := decide (cd13 = 0)
    let c2 : Bool := if cd02 = 2 then false else if cd02 = 0 then true else c1
    let s0 : Bool := decide (cs02 = 2)
    let s1 : Bool := c1
    let s2 : Bool := c2
    let s3 : Bool := if cs13 = 2 then true else if cs13 = 0 then false else !c2
    eOfSigns s0 s1 s2 s3

/-- Exponent of red x. -/
private def expOf {m : ℕ} (x : E m) : ℕ :=
  let w := red x
  eOfSigns (decide (0 < w.1)) (decide (0 < w.2.1))
           (decide (0 < w.2.2.1)) (decide (0 < w.2.2.2))

private lemma expOf_eq_eOfCell {m : ℕ} (x : E m) :
    expOf x = eOfCell x.1 (cellOf m x.2.1 x.2.2.2.1) (cellOf m x.2.2.1 x.2.2.2.2) := by
  rcases x with ⟨b, i0, i1, i2, i3⟩
  have h0 : i0.1 < m := i0.2
  have h1 : i1.1 < m := i1.2
  have h2 : i2.1 < m := i2.2
  have h3 : i3.1 < m := i3.2
  have hcmp_eq0 : ∀ a c : ℕ, (cmp3 a c = 0) ↔ a < c := by
    intro a c; unfold cmp3; split_ifs <;> (try simp) <;> omega
  have hcmp_eq2 : ∀ a c : ℕ, (cmp3 a c = 2) ↔ c < a := by
    intro a c; unfold cmp3; split_ifs <;> (try simp) <;> omega
  cases b
  · simp only [expOf, red, tupleOfE, carries, eOfCell, cellOf, Bool.false_eq_true, ite_false]
    congr 1
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff, hcmp_eq2]
      omega
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff, hcmp_eq0]
      split_ifs <;> omega
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      by_cases h02_gt : i2.1 < i0.1
      · have hc2 : cmp3 i0.1 i2.1 = 2 := (hcmp_eq2 i0.1 i2.1).mpr h02_gt
        simp only [hc2, ite_true, Bool.false_eq_true, iff_false, not_lt]
        split_ifs <;> omega
      · by_cases h02_lt : i0.1 < i2.1
        · have hc0 : cmp3 i0.1 i2.1 = 0 := (hcmp_eq0 i0.1 i2.1).mpr h02_lt
          simp only [hc0, Fin.reduceEq, ite_false, ite_true, eq_self_iff_true, iff_true]
          split_ifs <;> omega
        · have heq : i0.1 = i2.1 := by omega
          have hc1 : cmp3 i0.1 i2.1 = 1 := by simp [cmp3, heq]
          simp only [hc1, Fin.reduceEq, ite_false, decide_eq_true_iff, hcmp_eq0]
          split_ifs <;> omega
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      by_cases hs_gt : m - 1 < i1.1 + i3.1
      · have hc2 : cmp3 (i1.1 + i3.1) (m - 1) = 2 := (hcmp_eq2 _ _).mpr hs_gt
        simp only [hc2, ite_true, eq_self_iff_true, iff_true]
        split_ifs <;> omega
      · by_cases hs_lt : i1.1 + i3.1 < m - 1
        · have hc0 : cmp3 (i1.1 + i3.1) (m - 1) = 0 := (hcmp_eq0 _ _).mpr hs_lt
          simp only [hc0, Fin.reduceEq, ite_false, ite_true, Bool.false_eq_true, iff_false, not_lt]
          split_ifs <;> omega
        · have hseq : i1.1 + i3.1 = m - 1 := by omega
          have hc1 : cmp3 (i1.1 + i3.1) (m - 1) = 1 := by simp [cmp3, hseq]
          simp only [hc1, Fin.reduceEq, ite_false, Bool.not_eq_true']
          by_cases h02_gt : i2.1 < i0.1
          · have h2' : cmp3 i0.1 i2.1 = 2 := (hcmp_eq2 _ _).mpr h02_gt
            simp only [h2', ite_true, eq_self_iff_true, iff_true]
            split_ifs <;> omega
          · by_cases h02_lt : i0.1 < i2.1
            · have h0' : cmp3 i0.1 i2.1 = 0 := (hcmp_eq0 _ _).mpr h02_lt
              simp only [h0', Fin.reduceEq, ite_false, ite_true, Bool.true_eq_false, iff_false, not_lt]
              split_ifs <;> omega
            · have h02_eq : i0.1 = i2.1 := by omega
              have h1' : cmp3 i0.1 i2.1 = 1 := by simp [cmp3, h02_eq]
              simp only [h1', Fin.reduceEq, ite_false, decide_eq_false_iff_not, hcmp_eq0]
              split_ifs <;> omega
  · simp only [expOf, red, tupleOfE, carries, eOfCell, cellOf, ite_true]
    congr 1
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff, ne_eq, hcmp_eq2]
      split_ifs <;> omega
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      by_cases h13_gt : i3.1 < i1.1
      · have hc2 : cmp3 i1.1 i3.1 = 2 := (hcmp_eq2 _ _).mpr h13_gt
        simp only [hc2, ite_true, Bool.false_eq_true, iff_false, not_lt]
        split_ifs <;> omega
      · by_cases h13_lt : i1.1 < i3.1
        · have hc0 : cmp3 i1.1 i3.1 = 0 := (hcmp_eq0 _ _).mpr h13_lt
          simp only [hc0, Fin.reduceEq, ite_false, ite_true, eq_self_iff_true, iff_true]
          split_ifs <;> omega
        · have heq : i1.1 = i3.1 := by omega
          have hc1 : cmp3 i1.1 i3.1 = 1 := by simp [cmp3, heq]
          simp only [hc1, Fin.reduceEq, ite_false, decide_eq_true_iff, ne_eq, hcmp_eq2]
          split_ifs <;> omega
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff]
      by_cases hs_gt : m - 1 < i0.1 + i2.1
      · have hc2 : cmp3 (i0.1 + i2.1) (m - 1) = 2 := (hcmp_eq2 _ _).mpr hs_gt
        simp only [hc2, ite_true, eq_self_iff_true, iff_true]
        split_ifs <;> omega
      · by_cases hs_lt : i0.1 + i2.1 < m - 1
        · have hc0 : cmp3 (i0.1 + i2.1) (m - 1) = 0 := (hcmp_eq0 _ _).mpr hs_lt
          simp only [hc0, Fin.reduceEq, ite_false, ite_true, Bool.false_eq_true, iff_false, not_lt]
          split_ifs <;> omega
        · have hseq : i0.1 + i2.1 = m - 1 := by omega
          have hc1 : cmp3 (i0.1 + i2.1) (m - 1) = 1 := by simp [cmp3, hseq]
          simp only [hc1, Fin.reduceEq, ite_false, Bool.not_eq_true']
          by_cases h13_gt : i3.1 < i1.1
          · have h2' : cmp3 i1.1 i3.1 = 2 := (hcmp_eq2 _ _).mpr h13_gt
            simp only [h2', ite_true, eq_self_iff_true, iff_true]
            split_ifs <;> omega
          · by_cases h13_lt : i1.1 < i3.1
            · have h0' : cmp3 i1.1 i3.1 = 0 := (hcmp_eq0 _ _).mpr h13_lt
              simp only [h0', Fin.reduceEq, ite_false, ite_true, Bool.true_eq_false, iff_false, not_lt]
              split_ifs <;> omega
            · have h13_eq : i1.1 = i3.1 := by omega
              have h1' : cmp3 i1.1 i3.1 = 1 := by simp [cmp3, h13_eq]
              simp only [h1', Fin.reduceEq, ite_false, decide_eq_false_iff_not, ne_eq,
                not_not, hcmp_eq2]
              split_ifs <;> omega
    · rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_iff, ne_eq, hcmp_eq0]
      omega

/-- Recover an element of E m from a valid 4-tuple with w0 > 0, w1 > 0, w3 > 0. -/
private def eOfValid {m : ℕ} (w : T4) (hw : Valid m w)
    (hp0 : 0 < w.1) (hp1 : 0 < w.2.1) (hp3 : 0 < w.2.2.2) : E m :=
  let i0 : Fin m := ⟨(w.1 - 1).toNat / 2, by
    have := hw.1.1; have := abs_le.mp hw.1.2; omega⟩
  let i1 : Fin m := ⟨(w.2.1 - 1).toNat / 2, by
    have := hw.2.1.1; have := abs_le.mp hw.2.1.2; omega⟩
  let b : Bool := decide (0 < w.2.2.1)
  let i2 : Fin m := ⟨(w.2.2.1.natAbs - 1) / 2, by
    have := hw.2.2.1.1; have := abs_le.mp hw.2.2.1.2; omega⟩
  let i3 : Fin m := ⟨(w.2.2.2 - 1).toNat / 2, by
    have := hw.2.2.2.1; have := abs_le.mp hw.2.2.2.2; omega⟩
  (b, i0, i1, i2, i3)

private lemma tupleOfE_eOfValid {m : ℕ} (w : T4) (hw : Valid m w)
    (hp0 : 0 < w.1) (hp1 : 0 < w.2.1) (hp3 : 0 < w.2.2.2) :
    tupleOfE (eOfValid w hw hp0 hp1 hp3) = w := by
  rcases w with ⟨a, b, c, d⟩
  rcases hw with ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, ⟨hc1, hc2⟩, ⟨hd1, hd2⟩⟩
  dsimp only at ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 hp0 hp1 hp3
  simp only [tupleOfE, eOfValid]
  have ha := abs_le.mp ha2
  have hb := abs_le.mp hb2
  have hc := abs_le.mp hc2
  have hd := abs_le.mp hd2
  by_cases hc0 : 0 < c
  · simp only [decide_eq_true hc0, ite_true, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · simp only [decide_eq_false hc0, Bool.false_eq_true, ite_false, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩

/-- Induced map target : E m -> E m such that (1 + z^2) * u(x) = z^(expOf x) * u(target x). -/
private def target {m : ℕ} (x : E m) : E m :=
  let w := red x
  let hw := valid_red x
  have hne0 : w.1 ≠ 0 := by have : w.1 % 2 = 1 := hw.1.1; omega
  have hne1 : w.2.1 ≠ 0 := by have : w.2.1 % 2 = 1 := hw.2.1.1; omega
  have hne2 : w.2.2.1 ≠ 0 := by have : w.2.2.1 % 2 = 1 := hw.2.2.1.1; omega
  have hne3 : w.2.2.2 ≠ 0 := by have : w.2.2.2 % 2 = 1 := hw.2.2.2.1; omega
  let hpos := invRot_eOfSigns_pos w hne0 hne1 hne2 hne3
  eOfValid (invRot^[expOf x] w) (valid_invRot_iter (expOf x) hw) hpos.1 hpos.2.1 hpos.2.2

private lemma evalMod_target {m : ℕ} (x : E m) :
    (1 + ((2 * m : ℕ) : ZMod ((2 * m) ^ 4 + 1)) ^ 2) * evalMod m (tupleOfE x) =
      ((2 * m : ℕ) : ZMod ((2 * m) ^ 4 + 1)) ^ (expOf x) * evalMod m (tupleOfE (target x)) := by
  rw [← evalMod_red x]
  have htu : tupleOfE (target x) = invRot^[expOf x] (red x) := by
    unfold target
    exact tupleOfE_eOfValid _ _ _ _ _
  rw [htu, ← evalMod_rot_iter, rot_iter_invRot_iter]

private lemma tupleOfE_inj {m : ℕ} {x y : E m} (h : tupleOfE x = tupleOfE y) : x = y := by
  rcases x with ⟨bx, i0, i1, i2, i3⟩
  rcases y with ⟨by_, j0, j1, j2, j3⟩
  simp only [tupleOfE, Prod.mk.injEq] at h
  rcases h with ⟨h0, h1, h2, h3⟩
  have hb : bx = by_ := by
    cases bx <;> cases by_
    · rfl
    · simp only [Bool.false_eq_true, ite_false, ite_true] at h2; omega
    · simp only [Bool.false_eq_true, ite_false, ite_true] at h2; omega
    · rfl
  subst hb
  have hi0 : i0 = j0 := Fin.ext (by omega)
  have hi1 : i1 = j1 := Fin.ext (by omega)
  have hi2 : i2 = j2 := Fin.ext (by
    cases bx
    · simp only [Bool.false_eq_true, ite_false] at h2; omega
    · simp only [ite_true] at h2; omega)
  have hi3 : i3 = j3 := Fin.ext (by omega)
  simp [hi0, hi1, hi2, hi3]

private lemma rot_iter_eq_of_pos {w w' : T4} {k : ℕ} (hk : k < 8)
    (hw0 : 0 < w.1) (hw1 : 0 < w.2.1) (hw3 : 0 < w.2.2.2)
    (hw'0 : 0 < w'.1) (hw'1 : 0 < w'.2.1) (hw'3 : 0 < w'.2.2.2)
    (heq : w = rot^[k] w') : k = 0 := by
  rcases w with ⟨a0, a1, a2, a3⟩
  rcases w' with ⟨b0, b1, b2, b3⟩
  simp only at hw0 hw1 hw3 hw'0 hw'1 hw'3
  interval_cases k <;> simp only [Function.iterate_zero, Function.iterate_succ_apply',
    id_eq, rot, Prod.mk.injEq] at heq <;> first | rfl | omega

private lemma target_bijective {m : ℕ} (hm : 1 < m) (hp : ((2 * m) ^ 4 + 1).Prime) :
    Function.Bijective (target (m := m)) := by
  have : Fact ((2 * m) ^ 4 + 1).Prime := ⟨hp⟩
  apply Finite.injective_iff_bijective.mp
  intro x y hxy
  set p : ℕ := (2 * m) ^ 4 + 1
  set z : ZMod p := ((2 * m : ℕ) : ZMod p)
  have hz4 : z ^ 4 = -1 := by
    have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    push_cast [p, z] at hp0 ⊢
    linear_combination hp0
  have hz8 : z ^ 8 = 1 := by
    calc z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz4]
      _ = 1 := by norm_num
  have hz_ne : z ≠ 0 := by
    intro h
    rw [h] at hz8
    norm_num at hz8
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have : 2 ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have h1z2_ne : 1 + z ^ 2 ≠ 0 := by
    intro h
    have hsq : (1 + z ^ 2) ^ 2 = 2 * z ^ 2 := by linear_combination hz4
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hsq
    have : 2 * z ^ 2 = 0 := hsq.symm
    rcases mul_eq_zero.mp this with h2 | hz2
    · exact h2_ne h2
    · exact pow_ne_zero 2 hz_ne hz2
  have hx := evalMod_target x
  have hy := evalMod_target y
  rw [hxy] at hx
  have hmul : z ^ (expOf y) * ((1 + z ^ 2) * evalMod m (tupleOfE x)) =
      z ^ (expOf x) * ((1 + z ^ 2) * evalMod m (tupleOfE y)) := by
    rw [hx, hy]
    ring
  have hmul' : (1 + z ^ 2) * (z ^ (expOf y) * evalMod m (tupleOfE x)) =
      (1 + z ^ 2) * (z ^ (expOf x) * evalMod m (tupleOfE y)) := by
    linear_combination hmul
  have hcancel : z ^ (expOf y) * evalMod m (tupleOfE x) =
      z ^ (expOf x) * evalMod m (tupleOfE y) := mul_left_cancel₀ h1z2_ne hmul'
  have hey : expOf y < 8 := eOfSigns_lt_eight _ _ _ _
  have hex : expOf x < 8 := eOfSigns_lt_eight _ _ _ _
  have hshift : evalMod m (tupleOfE x) =
      z ^ ((expOf x + (8 - expOf y)) % 8) * evalMod m (tupleOfE y) := by
    have h1 := congrArg (fun t => z ^ (8 - expOf y) * t) hcancel
    have hL : z ^ (8 - expOf y) * (z ^ (expOf y) * evalMod m (tupleOfE x)) =
        evalMod m (tupleOfE x) := by
      rw [← mul_assoc, ← pow_add, show 8 - expOf y + expOf y = 8 by omega, hz8, one_mul]
    have hR : z ^ (8 - expOf y) * (z ^ (expOf x) * evalMod m (tupleOfE y)) =
        z ^ ((expOf x + (8 - expOf y)) % 8) * evalMod m (tupleOfE y) := by
      rw [← mul_assoc, ← pow_add, add_comm (8 - expOf y) (expOf x)]
      have hdiv := Nat.div_add_mod (expOf x + (8 - expOf y)) 8
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hz8, one_pow, one_mul]
    rw [hL, hR] at h1
    exact h1
  set k : ℕ := (expOf x + (8 - expOf y)) % 8
  have hk8 : k < 8 := Nat.mod_lt _ (by decide)
  rw [← evalMod_rot_iter] at hshift
  have hteq : tupleOfE x = rot^[k] (tupleOfE y) :=
    evalMod_inj (by omega) (valid_tupleOfE x) (valid_rot_iter k (valid_tupleOfE y)) hshift
  have hpos_x : 0 < (tupleOfE x).1 ∧ 0 < (tupleOfE x).2.1 ∧ 0 < (tupleOfE x).2.2.2 := by
    rcases x with ⟨b, i0, i1, i2, i3⟩; simp [tupleOfE]
  have hpos_y : 0 < (tupleOfE y).1 ∧ 0 < (tupleOfE y).2.1 ∧ 0 < (tupleOfE y).2.2.2 := by
    rcases y with ⟨b, i0, i1, i2, i3⟩; simp [tupleOfE]
  have hk0 : k = 0 := rot_iter_eq_of_pos hk8 hpos_x.1 hpos_x.2.1 hpos_x.2.2
    hpos_y.1 hpos_y.2.1 hpos_y.2.2 hteq
  rw [hk0, Function.iterate_zero, id_eq] at hteq
  exact tupleOfE_inj hteq

/-- Degree in h of the cardinality of cell c (0 -> 1, 1 -> h, 2 -> h^2). -/
private def cellDeg (c : Fin 3 × Fin 3) : ℕ :=
  (if c.1 = 1 then 0 else 1) + (if c.2 = 1 then 0 else 1)

/-- Filter of pairs in Fin (2h+1) x Fin (2h+1) belonging to cell d. -/
private def cellFilt (h : ℕ) (d : Fin 3 × Fin 3) :
    Finset (Fin (2 * h + 1) × Fin (2 * h + 1)) :=
  Finset.univ.filter (fun q : Fin (2 * h + 1) × Fin (2 * h + 1) =>
    cellOf (2 * h + 1) q.1 q.2 = d)

private lemma card_cellFilt_11 (h : ℕ) : (cellFilt h (1, 1)).card = 1 := by
  have hset : cellFilt h (1, 1) = {(⟨h, by omega⟩, ⟨h, by omega⟩)} := by
    ext ⟨i, j⟩
    simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, Fin.ext_iff, cellOf, cmp3]
    constructor
    · intro ⟨h1, h2⟩
      split_ifs at h1 h2 <;> first | omega | (exfalso; revert h1 h2; decide)
    · rintro ⟨hi, hj⟩
      split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  rw [hset, Finset.card_singleton]

private lemma card_cellFilt_10 (h : ℕ) : (cellFilt h (1, 0)).card = h := by
  let f : Fin h → Fin (2 * h + 1) × Fin (2 * h + 1) :=
    fun k => (⟨k.1, by omega⟩, ⟨k.1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext hab.1
  have hset : cellFilt h (1, 0) = Finset.univ.image f := by
    ext ⟨i, j⟩
    simp only [cellFilt, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, Fin.ext_iff, cellOf, cmp3]
    constructor
    · intro ⟨h1, h2⟩
      have hij : i.1 = j.1 ∧ i.1 + j.1 < 2 * h := by
        split_ifs at h1 h2 <;> first | exact ⟨by omega, by omega⟩ | (exfalso; revert h1 h2; decide)
      exact ⟨⟨i.1, by omega⟩, rfl, by dsimp only; omega⟩
    · rintro ⟨k, hi, hj⟩
      have hk : k.1 < h := k.2
      split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_cellFilt_12 (h : ℕ) : (cellFilt h (1, 2)).card = h := by
  let f : Fin h → Fin (2 * h + 1) × Fin (2 * h + 1) :=
    fun k => (⟨h + 1 + k.1, by omega⟩, ⟨h + 1 + k.1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext (by omega)
  have hset : cellFilt h (1, 2) = Finset.univ.image f := by
    ext ⟨i, j⟩
    simp only [cellFilt, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, Fin.ext_iff, cellOf, cmp3]
    constructor
    · intro ⟨h1, h2⟩
      have hij : i.1 = j.1 ∧ 2 * h < i.1 + j.1 := by
        split_ifs at h1 h2 <;> first | exact ⟨by omega, by omega⟩ | (exfalso; revert h1 h2; decide)
      have hi_lt : i.1 < 2 * h + 1 := i.2
      exact ⟨⟨i.1 - (h + 1), by omega⟩, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨k, hi, hj⟩
      have hk : k.1 < h := k.2
      split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_cellFilt_01 (h : ℕ) : (cellFilt h (0, 1)).card = h := by
  let f : Fin h → Fin (2 * h + 1) × Fin (2 * h + 1) :=
    fun k => (⟨k.1, by omega⟩, ⟨2 * h - k.1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext hab.1
  have hset : cellFilt h (0, 1) = Finset.univ.image f := by
    ext ⟨i, j⟩
    simp only [cellFilt, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, Fin.ext_iff, cellOf, cmp3]
    constructor
    · intro ⟨h1, h2⟩
      have hij : i.1 < j.1 ∧ i.1 + j.1 = 2 * h := by
        split_ifs at h1 h2 <;> first | exact ⟨by omega, by omega⟩ | (exfalso; revert h1 h2; decide)
      exact ⟨⟨i.1, by omega⟩, rfl, by dsimp only; omega⟩
    · rintro ⟨k, hi, hj⟩
      have hk : k.1 < h := k.2
      split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_cellFilt_21 (h : ℕ) : (cellFilt h (2, 1)).card = h := by
  let f : Fin h → Fin (2 * h + 1) × Fin (2 * h + 1) :=
    fun k => (⟨2 * h - k.1, by omega⟩, ⟨k.1, by omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hab
    exact Fin.ext hab.2
  have hset : cellFilt h (2, 1) = Finset.univ.image f := by
    ext ⟨i, j⟩
    simp only [cellFilt, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq, Fin.ext_iff, cellOf, cmp3]
    constructor
    · intro ⟨h1, h2⟩
      have hij : j.1 < i.1 ∧ i.1 + j.1 = 2 * h := by
        split_ifs at h1 h2 <;> first | exact ⟨by omega, by omega⟩ | (exfalso; revert h1 h2; decide)
      exact ⟨⟨j.1, by omega⟩, by dsimp only; omega, rfl⟩
    · rintro ⟨k, hi, hj⟩
      have hk : k.1 < h := k.2
      split_ifs <;> first | exact ⟨rfl, rfl⟩ | omega
  rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

private lemma card_cellFilt_20_eq (h : ℕ) :
    (cellFilt h (2, 0)).card = (cellFilt h (0, 0)).card := by
  refine Finset.card_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hmem
    simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, cellOf, cmp3,
      Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨h1, h2⟩
    split_ifs at h1 h2 ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2 heq.1
  · intro ⟨i, j⟩ hmem
    refine ⟨(j, i), ?_, rfl⟩
    simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, cellOf, cmp3,
      Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨h1, h2⟩
    split_ifs at h1 h2 ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega

private lemma card_cellFilt_02_eq (h : ℕ) :
    (cellFilt h (0, 2)).card = (cellFilt h (0, 0)).card := by
  refine Finset.card_bij (fun q _ => (⟨2 * h - q.2.1, by omega⟩, ⟨2 * h - q.1.1, by omega⟩)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hmem
    have hi : i.1 < 2 * h + 1 := i.2
    have hj : j.1 < 2 * h + 1 := j.2
    simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, cellOf, cmp3,
      Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨h1, h2⟩
    split_ifs at h1 h2 ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega | (exfalso; revert h1 h2; decide)
  · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
    have hi1 : i1.1 < 2 * h + 1 := i1.2; have hj1 : j1.1 < 2 * h + 1 := j1.2
    have hi2 : i2.1 < 2 * h + 1 := i2.2; have hj2 : j2.1 < 2 * h + 1 := j2.2
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    simp only [Prod.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  · intro ⟨i, j⟩ hmem
    have hi : i.1 < 2 * h + 1 := i.2
    have hj : j.1 < 2 * h + 1 := j.2
    refine ⟨(⟨2 * h - j.1, by omega⟩, ⟨2 * h - i.1, by omega⟩), ?_, ?_⟩
    · simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, cellOf, cmp3,
        Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨h1, h2⟩
      split_ifs at h1 h2 ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega | (exfalso; revert h1 h2; decide)
    · simp only [Prod.mk.injEq, Fin.ext_iff]
      constructor <;> omega

private lemma card_cellFilt_22_eq (h : ℕ) :
    (cellFilt h (2, 2)).card = (cellFilt h (0, 0)).card := by
  refine Finset.card_bij (fun q _ => (⟨2 * h - q.1.1, by omega⟩, ⟨2 * h - q.2.1, by omega⟩)) ?_ ?_ ?_
  · intro ⟨i, j⟩ hmem
    have hi : i.1 < 2 * h + 1 := i.2
    have hj : j.1 < 2 * h + 1 := j.2
    simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, cellOf, cmp3,
      Prod.mk.injEq] at hmem ⊢
    rcases hmem with ⟨h1, h2⟩
    split_ifs at h1 h2 ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega | (exfalso; revert h1 h2; decide)
  · intro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ heq
    have hi1 : i1.1 < 2 * h + 1 := i1.2; have hj1 : j1.1 < 2 * h + 1 := j1.2
    have hi2 : i2.1 < 2 * h + 1 := i2.2; have hj2 : j2.1 < 2 * h + 1 := j2.2
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    simp only [Prod.mk.injEq, Fin.ext_iff]
    constructor <;> omega
  · intro ⟨i, j⟩ hmem
    have hi : i.1 < 2 * h + 1 := i.2
    have hj : j.1 < 2 * h + 1 := j.2
    refine ⟨(⟨2 * h - i.1, by omega⟩, ⟨2 * h - j.1, by omega⟩), ?_, ?_⟩
    · simp only [cellFilt, Finset.mem_filter, Finset.mem_univ, true_and, cellOf, cmp3,
        Prod.mk.injEq] at hmem ⊢
      rcases hmem with ⟨h1, h2⟩
      split_ifs at h1 h2 ⊢ <;> first | exact ⟨rfl, rfl⟩ | omega | (exfalso; revert h1 h2; decide)
    · simp only [Prod.mk.injEq, Fin.ext_iff]
      constructor <;> omega

private lemma card_cell_filter (h : ℕ) (c : Fin 3 × Fin 3) :
    (Finset.univ.filter (fun q : Fin (2 * h + 1) × Fin (2 * h + 1) =>
      cellOf (2 * h + 1) q.1 q.2 = c)).card = h ^ cellDeg c := by
  change (cellFilt h c).card = h ^ cellDeg c
  have hsum_all : ∑ d : Fin 3 × Fin 3, (cellFilt h d).card = (2 * h + 1) * (2 * h + 1) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin (2 * h + 1) × Fin (2 * h + 1))))
      (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (g := fun q : Fin (2 * h + 1) × Fin (2 * h + 1) => cellOf (2 * h + 1) q.1 q.2)
      (fun _ _ => Finset.mem_univ _)
      (fun _ => (1 : ℕ))
    simpa [cellFilt, Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fin] using hfib
  have h00 : (cellFilt h (0, 0)).card = h ^ 2 := by
    rw [Fintype.sum_prod_type] at hsum_all
    simp only [Fin.sum_univ_three] at hsum_all
    rw [card_cellFilt_11, card_cellFilt_10, card_cellFilt_12, card_cellFilt_01,
      card_cellFilt_21, card_cellFilt_20_eq, card_cellFilt_02_eq, card_cellFilt_22_eq] at hsum_all
    have hm2 : (2 * h + 1) * (2 * h + 1) = 4 * h ^ 2 + 4 * h + 1 := by ring
    omega
  rcases c with ⟨c1, c2⟩
  fin_cases c1 <;> fin_cases c2
  · change (cellFilt h (0, 0)).card = h ^ 2; exact h00
  · change (cellFilt h (0, 1)).card = h ^ 1; rw [pow_one]; exact card_cellFilt_01 h
  · change (cellFilt h (0, 2)).card = h ^ 2; rw [card_cellFilt_02_eq, h00]
  · change (cellFilt h (1, 0)).card = h ^ 1; rw [pow_one]; exact card_cellFilt_10 h
  · change (cellFilt h (1, 1)).card = h ^ 0; rw [pow_zero]; exact card_cellFilt_11 h
  · change (cellFilt h (1, 2)).card = h ^ 1; rw [pow_one]; exact card_cellFilt_12 h
  · change (cellFilt h (2, 0)).card = h ^ 2; rw [card_cellFilt_20_eq, h00]
  · change (cellFilt h (2, 1)).card = h ^ 1; rw [pow_one]; exact card_cellFilt_21 h
  · change (cellFilt h (2, 2)).card = h ^ 2; rw [card_cellFilt_22_eq, h00]

/-- Explicit 9-term sum over Fin 3 x Fin 3 without Finset overhead. -/
private def sumCell (f : Fin 3 × Fin 3 → ℕ) : ℕ :=
  f (0, 0) + f (0, 1) + f (0, 2) +
  f (1, 0) + f (1, 1) + f (1, 2) +
  f (2, 0) + f (2, 1) + f (2, 2)

private lemma sum_eq_sumCell (f : Fin 3 × Fin 3 → ℕ) :
    ∑ c : Fin 3 × Fin 3, f c = sumCell f := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three, sumCell]
  ring

/-- Coefficient of h^k in the 9x9 cell sum for expOf over E (2*h + 1). -/
private def cellCoeff (k : ℕ) : ℕ :=
  ∑ b : Bool, ∑ c02 : Fin 3 × Fin 3, ∑ c13 : Fin 3 × Fin 3,
    if cellDeg c02 + cellDeg c13 = k then eOfCell b c02 c13 else 0

private def cellCoeffFast (k : ℕ) : ℕ :=
  sumCell (fun c02 => sumCell (fun c13 =>
    if cellDeg c02 + cellDeg c13 = k then eOfCell true c02 c13 else 0)) +
  sumCell (fun c02 => sumCell (fun c13 =>
    if cellDeg c02 + cellDeg c13 = k then eOfCell false c02 c13 else 0))

private lemma cellCoeff_eq_fast (k : ℕ) : cellCoeff k = cellCoeffFast k := by
  unfold cellCoeff cellCoeffFast
  rw [Fintype.sum_bool]
  simp_rw [sum_eq_sumCell]

private lemma cellCoeff_0 : cellCoeff 0 = 3 := by rw [cellCoeff_eq_fast]; decide +kernel
private lemma cellCoeff_1 : cellCoeff 1 = 36 := by rw [cellCoeff_eq_fast]; decide +kernel
private lemma cellCoeff_2 : cellCoeff 2 = 144 := by rw [cellCoeff_eq_fast]; decide +kernel
private lemma cellCoeff_3 : cellCoeff 3 = 216 := by rw [cellCoeff_eq_fast]; decide +kernel
private lemma cellCoeff_4 : cellCoeff 4 = 112 := by rw [cellCoeff_eq_fast]; decide +kernel

private lemma sum_expOf_eq (h : ℕ) :
    ∑ x : E (2 * h + 1), expOf x =
      112 * h ^ 4 + 216 * h ^ 3 + 144 * h ^ 2 + 36 * h + 3 := by
  set m := 2 * h + 1
  have h1 : ∑ x : E m, expOf x =
      ∑ b : Bool, ∑ q02 : Fin m × Fin m, ∑ q13 : Fin m × Fin m,
        eOfCell b (cellOf m q02.1 q02.2) (cellOf m q13.1 q13.2) := by
    let equiv : E m ≃ Bool × (Fin m × Fin m) × (Fin m × Fin m) :=
      { toFun := fun ⟨b, i0, i1, i2, i3⟩ => (b, (i0, i2), (i1, i3))
        invFun := fun ⟨b, ⟨i0, i2⟩, ⟨i1, i3⟩⟩ => (b, i0, i1, i2, i3)
        left_inv := fun ⟨_, _, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    rw [Fintype.sum_equiv equiv _
      (fun y => eOfCell y.1 (cellOf m y.2.1.1 y.2.1.2) (cellOf m y.2.2.1 y.2.2.2))]
    · simp only [Fintype.sum_prod_type]
    · intro x
      exact expOf_eq_eOfCell x
  have h2 : ∑ b : Bool, ∑ q02 : Fin m × Fin m, ∑ q13 : Fin m × Fin m,
        eOfCell b (cellOf m q02.1 q02.2) (cellOf m q13.1 q13.2) =
      ∑ b : Bool, ∑ c02 : Fin 3 × Fin 3, ∑ c13 : Fin 3 × Fin 3,
        eOfCell b c02 c13 * h ^ (cellDeg c02 + cellDeg c13) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have houter := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m × Fin m)))
      (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (g := fun q : Fin m × Fin m => cellOf m q.1 q.2)
      (fun _ _ => Finset.mem_univ _)
      (fun q02 => ∑ q13 : Fin m × Fin m,
        eOfCell b (cellOf m q02.1 q02.2) (cellOf m q13.1 q13.2))).symm
    rw [houter]
    refine Finset.sum_congr rfl fun c02 _ => ?_
    have hconst : ∑ q02 ∈ Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c02),
        ∑ q13 : Fin m × Fin m, eOfCell b (cellOf m q02.1 q02.2) (cellOf m q13.1 q13.2) =
        (Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c02)).card *
          (∑ q13 : Fin m × Fin m, eOfCell b c02 (cellOf m q13.1 q13.2)) := by
      calc ∑ q02 ∈ Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c02),
              ∑ q13 : Fin m × Fin m, eOfCell b (cellOf m q02.1 q02.2) (cellOf m q13.1 q13.2)
          = ∑ _q02 ∈ Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c02),
              ∑ q13 : Fin m × Fin m, eOfCell b c02 (cellOf m q13.1 q13.2) := by
            refine Finset.sum_congr rfl fun q02 hq02 => ?_
            rw [(Finset.mem_filter.mp hq02).2]
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    rw [hconst, card_cell_filter h c02]
    have hinner := (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin m × Fin m)))
      (t := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (g := fun q : Fin m × Fin m => cellOf m q.1 q.2)
      (fun _ _ => Finset.mem_univ _)
      (fun q13 => eOfCell b c02 (cellOf m q13.1 q13.2))).symm
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c13 _ => ?_
    have hinner_c :
        ∑ q13 ∈ Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c13),
          eOfCell b c02 (cellOf m q13.1 q13.2) =
        (Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c13)).card *
          eOfCell b c02 c13 := by
      calc ∑ q13 ∈ Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c13),
              eOfCell b c02 (cellOf m q13.1 q13.2)
          = ∑ _q13 ∈ Finset.univ.filter (fun q : Fin m × Fin m => cellOf m q.1 q.2 = c13),
              eOfCell b c02 c13 := by
            refine Finset.sum_congr rfl fun q13 hq13 => ?_
            rw [(Finset.mem_filter.mp hq13).2]
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    rw [hinner_c, card_cell_filter h c13, pow_add]
    ring
  have h3 : ∑ b : Bool, ∑ c02 : Fin 3 × Fin 3, ∑ c13 : Fin 3 × Fin 3,
        eOfCell b c02 c13 * h ^ (cellDeg c02 + cellDeg c13) =
      ∑ k : Fin 5, cellCoeff k.1 * h ^ k.1 := by
    have hdeg_lt : ∀ c02 c13 : Fin 3 × Fin 3, cellDeg c02 + cellDeg c13 < 5 := by
      intro c02 c13
      unfold cellDeg
      split_ifs <;> omega
    have hterm : ∀ b c02 c13,
        eOfCell b c02 c13 * h ^ (cellDeg c02 + cellDeg c13) =
        ∑ k : Fin 5, (if cellDeg c02 + cellDeg c13 = k.1 then eOfCell b c02 c13 else 0) * h ^ k.1 := by
      intro b c02 c13
      have hmem : (⟨cellDeg c02 + cellDeg c13, hdeg_lt c02 c13⟩ : Fin 5) ∈ Finset.univ :=
        Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨cellDeg c02 + cellDeg c13, hdeg_lt c02 c13⟩]
      · simp
      · intro k _ hne
        have hne' : cellDeg c02 + cellDeg c13 ≠ k.1 := by
          intro heq
          exact hne (Fin.ext heq.symm)
        simp [hne']
      · intro hnot; exact absurd hmem hnot
    simp_rw [hterm]
    calc ∑ b : Bool, ∑ c02 : Fin 3 × Fin 3, ∑ c13 : Fin 3 × Fin 3,
            ∑ k : Fin 5, (if cellDeg c02 + cellDeg c13 = k.1 then eOfCell b c02 c13 else 0) * h ^ k.1
        = ∑ b : Bool, ∑ c02 : Fin 3 × Fin 3, ∑ k : Fin 5, ∑ c13 : Fin 3 × Fin 3,
            (if cellDeg c02 + cellDeg c13 = k.1 then eOfCell b c02 c13 else 0) * h ^ k.1 := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c02 _ => Finset.sum_comm
      _ = ∑ b : Bool, ∑ k : Fin 5, ∑ c02 : Fin 3 × Fin 3, ∑ c13 : Fin 3 × Fin 3,
            (if cellDeg c02 + cellDeg c13 = k.1 then eOfCell b c02 c13 else 0) * h ^ k.1 := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ k : Fin 5, ∑ b : Bool, ∑ c02 : Fin 3 × Fin 3, ∑ c13 : Fin 3 × Fin 3,
            (if cellDeg c02 + cellDeg c13 = k.1 then eOfCell b c02 c13 else 0) * h ^ k.1 :=
          Finset.sum_comm
      _ = ∑ k : Fin 5, cellCoeff k.1 * h ^ k.1 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [cellCoeff, Finset.sum_mul]
  rw [h1, h2, h3]
  simp only [Fin.sum_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
    cellCoeff_0, cellCoeff_1, cellCoeff_2, cellCoeff_3, cellCoeff_4]
  ring

private lemma sum_expOf_eq' {m h : ℕ} (hm : m = 2 * h + 1) :
    ∑ x : E m, expOf x =
      112 * h ^ 4 + 216 * h ^ 3 + 144 * h ^ 2 + 36 * h + 3 := by
  subst hm
  exact sum_expOf_eq h

theorem main_proof : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro m hm hodd hp
  have : Fact ((2 * m) ^ 4 + 1).Prime := ⟨hp⟩
  set p : ℕ := (2 * m) ^ 4 + 1
  set z : ZMod p := ((2 * m : ℕ) : ZMod p)
  obtain ⟨h, hm_eq⟩ := hodd
  have hm_eq' : m = 2 * h + 1 := by omega
  have hz4 : z ^ 4 = -1 := by
    have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    push_cast [p, z] at hp0 ⊢
    linear_combination hp0
  have hz8 : z ^ 8 = 1 := by
    calc z ^ 8 = (z ^ 4) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hz4]
      _ = 1 := by norm_num
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0] at hz8
    norm_num at hz8
  have hprod_eq :
      ∏ x : E m, ((1 + z ^ 2) * evalMod m (tupleOfE x)) =
      ∏ x : E m, (z ^ (expOf x) * evalMod m (tupleOfE (target x))) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    exact evalMod_target x
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Finset.prod_pow_eq_pow_sum] at hprod_eq
  have hbij := target_bijective hm hp
  have hprod_target :
      ∏ x : E m, evalMod m (tupleOfE (target x)) = ∏ x : E m, evalMod m (tupleOfE x) :=
    Fintype.prod_bijective target hbij _ _ (fun _ => rfl)
  rw [hprod_target] at hprod_eq
  have hprod_ne : ∏ x : E m, evalMod m (tupleOfE x) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x _
    exact evalMod_ne_zero (by omega) (valid_tupleOfE x)
  have hpow_eq : (1 + z ^ 2) ^ Fintype.card (E m) = z ^ (∑ x : E m, expOf x) :=
    mul_right_cancel₀ hprod_ne hprod_eq
  have hcard : Fintype.card (E m) = 2 * m ^ 4 := by
    simp only [E, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  have hsum : ∑ x : E m, expOf x =
      112 * h ^ 4 + 216 * h ^ 3 + 144 * h ^ 2 + 36 * h + 3 :=
    sum_expOf_eq' hm_eq'
  rw [hcard, hsum] at hpow_eq
  have hz_pow_mod : ∀ N : ℕ, z ^ N = z ^ (N % 8) := by
    intro N
    have hdiv := Nat.div_add_mod N 8
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hz8, one_pow, one_mul]
  have hsum_mod : (112 * h ^ 4 + 216 * h ^ 3 + 144 * h ^ 2 + 36 * h + 3) % 8 =
      if m % 4 = 1 then 3 else 7 := by
    have hsplit : 112 * h ^ 4 + 216 * h ^ 3 + 144 * h ^ 2 + 36 * h + 3 =
        8 * (14 * h ^ 4 + 27 * h ^ 3 + 18 * h ^ 2 + 4 * h) + (4 * h + 3) := by ring
    rw [hsplit]
    split_ifs <;> omega
  have hlhs : (1 + z ^ 2) ^ (2 * m ^ 4) = (2 : ZMod p) ^ (m ^ 4) * z ^ 2 := by
    have hsq : (1 + z ^ 2) ^ 2 = (2 : ZMod p) * z ^ 2 := by linear_combination hz4
    rw [pow_mul, hsq, mul_pow, ← pow_mul]
    have h2m4_mod : (2 * m ^ 4) % 8 = 2 := by
      have hm4 : m ^ 4 % 8 = 1 := by
        rw [hm_eq']
        have : (2 * h + 1) ^ 4 = 8 * (2 * h ^ 4 + 4 * h ^ 3 + 3 * h ^ 2 + h) + 1 := by ring
        omega
      omega
    rw [hz_pow_mod (2 * m ^ 4), h2m4_mod]
  have hrhs : z ^ (112 * h ^ 4 + 216 * h ^ 3 + 144 * h ^ 2 + 36 * h + 3) =
      (if m % 4 = 1 then (1 : ZMod p) else -1) * z ^ 3 := by
    rw [hz_pow_mod, hsum_mod]
    split_ifs
    · simp
    · calc z ^ 7 = z ^ 4 * z ^ 3 := by ring
        _ = (-1) * z ^ 3 := by rw [hz4]
  rw [hlhs, hrhs] at hpow_eq
  have hm4_mod : m ^ 4 % 8 = 1 := by
    rw [hm_eq']
    have : (2 * h + 1) ^ 4 = 8 * (2 * h ^ 4 + 4 * h ^ 3 + 3 * h ^ 2 + h) + 1 := by ring
    omega
  have hz_m4 : z ^ (m ^ 4) = z := by
    rw [hz_pow_mod (m ^ 4), hm4_mod, pow_one]
  have hzm : (2 : ZMod p) ^ (m ^ 4) * (m : ZMod p) ^ (m ^ 4) = z := by
    rw [← mul_pow]
    have h2m : (2 : ZMod p) * (m : ZMod p) = z := by simp only [z]; push_cast; ring
    rw [h2m, hz_m4]
  have hmul_m := congrArg (fun t => t * (m : ZMod p) ^ (m ^ 4)) hpow_eq
  have hL : (2 : ZMod p) ^ (m ^ 4) * z ^ 2 * (m : ZMod p) ^ (m ^ 4) = z ^ 3 := by
    calc (2 : ZMod p) ^ (m ^ 4) * z ^ 2 * (m : ZMod p) ^ (m ^ 4)
        = ((2 : ZMod p) ^ (m ^ 4) * (m : ZMod p) ^ (m ^ 4)) * z ^ 2 := by ring
      _ = z * z ^ 2 := by rw [hzm]
      _ = z ^ 3 := by ring
  have hR : (if m % 4 = 1 then (1 : ZMod p) else -1) * z ^ 3 * (m : ZMod p) ^ (m ^ 4) =
      ((if m % 4 = 1 then (1 : ZMod p) else -1) * (m : ZMod p) ^ (m ^ 4)) * z ^ 3 := by ring
  rw [hL, hR] at hmul_m
  have hz3_ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz_ne
  have h1 : (1 : ZMod p) = (if m % 4 = 1 then (1 : ZMod p) else -1) * (m : ZMod p) ^ (m ^ 4) := by
    apply mul_right_cancel₀ hz3_ne
    simpa [one_mul] using hmul_m
  split_ifs at h1 ⊢
  · simpa using h1.symm
  · linear_combination h1

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3.main_proof
