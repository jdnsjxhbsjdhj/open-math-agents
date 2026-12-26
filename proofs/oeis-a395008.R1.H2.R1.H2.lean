import OMAReductions.R_oeis_a395008_R1_H2_R1
import Mathlib

/-!
# Proof of OEIS A395008.R1.H2.R1.H2 via Quaternion Sphere-Balancing

Proves that for every exceptional small integer `m` in the 18-element list
`[1, 5, 10, 13, 25, 37, 58, 85, 91, 130, 157, 235, 307, 357, 397, 445, 802, 1258]`
and every odd prime `p` with `1258 < m * p ^ 2`, there exist nonnegative integers
`z ≤ y ≤ x` with `m * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2` and `148 * (x - z) ^ 2 ≤ 81 * (m * p ^ 2)`.

Method:
1. Choose an integer `a` with `a ^ 2 / p` in `[0.8381, 0.8698]` (for `m = 1`, `p ≥ 14000`)
   or `[0.75, 0.90]` (for `m > 1`, `p ≥ 600`) such that `(p - a ^ 2) % 8 ∉ {0, 4, 7}`.
   By Legendre's three-square theorem, `p - a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2` with `d ≤ c ≤ b`.
2. Conjugate a fixed three-square representation `v0` of `m` by the norm-`p` Lipschitz
   quaternion `q = (a, u)`, where `u` is a fixed signed permutation of `(b, c, d)`.
   - For `m = 1`, conjugating `e1 = (1, 0, 0)` by `q = (a, -d, c, b)` and negating the
     third coordinate directly yields `w1, w2, w3 ≥ 0` with all pairwise differences
     bounded by `√(81/148) * p` via elementary algebra.
   - For each of the 17 values `m > 1`, the six pairwise bounds
     `Rm * p ± 1000 * (w_i - s_ij * w_j) ≥ 0` on the cone `a, b - c, c - d, d ≥ 0`,
     `3 * (b ^ 2 + c ^ 2 + d ^ 2) ≤ a ^ 2 ≤ 9 * (b ^ 2 + c ^ 2 + d ^ 2)` are certified
     by exact integer `4 × 4` sum-of-squares + cone-multiplier decompositions verified
     entrywise by `decide +kernel`.
3. The finite remaining odd primes (`p < 14000` for `m = 1`, `p < 600` for `m > 1`)
   that lack such an integer `a` are covered by explicit balanced witnesses checked
   by zero-sqrt running-index linear scan.

Attribution: This is an independent SOS-certified Lean 4 formalization of the result
previously reported in LeftToSolve desk note #2105080 (@12fn, rational boxes for p ≥ 62500);
see also desk note #2325173 (@Deldor14) noting the absence of a linked proof on main.
The three-square theorem in `namespace Nat` below is adapted from `proofs/oeis-a004215.lean`
in open-math-agents (originally adapted from ATLAS,
`MathlibExt/NumberTheory/QuadraticForms/LegendreThreeSquare.lean`, commit
`dcb77c85757e945810657e5dce688ae82ff8eb25`, Copyright (c) Meta Platforms, Inc. and
affiliates, Apache-2.0 license reproduced at the end of this file with typographic quotes).
-/

namespace Nat

/-- Divisibility step of Ankeny's proof: a small nonzero lattice value divisible
by both `m` and `k` (which are coprime since `m ∣ k + 1`) and below `2 * m * k`
must equal `m * k`. -/
private theorem ankeny_lattice_value_eq {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    {R X T : ℤ} (hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0))
    (hRX : (m : ℤ) ∣ R - X) (hXT : (k : ℤ) ∣ X - b * T)
    (hlt : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ)) :
    (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 = (m : ℤ) * (k : ℤ) := by
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hVnn : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    positivity
  have hVne : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 ≠ 0 := by
    intro hV0
    have e1 : (0 : ℤ) ≤ (k : ℤ) * R ^ 2 := by positivity
    have e2 : (0 : ℤ) ≤ X ^ 2 := by positivity
    have e3 : (0 : ℤ) ≤ (m : ℤ) * T ^ 2 := by positivity
    have g1 : (k : ℤ) * R ^ 2 = 0 := le_antisymm (by linarith) e1
    have g2 : X ^ 2 = 0 := le_antisymm (by linarith) e2
    have g3 : (m : ℤ) * T ^ 2 = 0 := le_antisymm (by linarith) e3
    obtain ⟨hR, hX, hT⟩ : (k : ℤ) * R ^ 2 = 0 ∧ X ^ 2 = 0 ∧ (m : ℤ) * T ^ 2 = 0 :=
      ⟨g1, g2, g3⟩
    have hR0 : R = 0 := by
      by_contra hR
      have hpos2 : (0 : ℤ) < (k : ℤ) * R ^ 2 :=
        mul_pos hkZ (sq_pos_of_ne_zero hR)
      linarith
    have hX0 : X = 0 := by
      by_contra hX
      have hpos : (0 : ℤ) < X ^ 2 := sq_pos_of_ne_zero hX
      linarith
    have hT0 : T = 0 := by
      by_contra hT
      have hpos2 : (0 : ℤ) < (m : ℤ) * T ^ 2 :=
        mul_pos hmZ (sq_pos_of_ne_zero hT)
      linarith
    exact hne ⟨hR0, hX0, hT0⟩
  have hVpos : (0 : ℤ) < (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 :=
    lt_of_le_of_ne hVnn (Ne.symm hVne)
  -- `k` divides the value, via `X ≡ b * T`.
  have hX : b * T ≡ X [ZMOD (k : ℤ)] := Int.modEq_iff_dvd.mpr hXT
  have hkV : (k : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (b * T) ^ 2 ≡ X ^ 2 [ZMOD (k : ℤ)] := hX.pow 2
    have e2 : (b * T) ^ 2 + (m : ℤ) * T ^ 2 ≡ X ^ 2 + (m : ℤ) * T ^ 2
        [ZMOD (k : ℤ)] := e1.add_right _
    have hrr : (b * T) ^ 2 + (m : ℤ) * T ^ 2 = (b ^ 2 + (m : ℤ)) * T ^ 2 := by
      ring
    rw [hrr] at e2
    have hzero : (b ^ 2 + (m : ℤ)) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hb _)
    have hfin : X ^ 2 + (m : ℤ) * T ^ 2 ≡ 0 [ZMOD (k : ℤ)] := e2.symm.trans hzero
    have hdvd : (k : ℤ) ∣ X ^ 2 + (m : ℤ) * T ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h1 : (k : ℤ) ∣ (k : ℤ) * R ^ 2 := dvd_mul_right _ _
    have h := h1.add hdvd
    rwa [← add_assoc] at h
  -- `m` divides the value, via `R ≡ X` and `k + 1 ≡ 0`.
  have hR : X ≡ R [ZMOD (m : ℤ)] := Int.modEq_iff_dvd.mpr hRX
  have hmV : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := by
    have e1 : (k : ℤ) * X ^ 2 ≡ (k : ℤ) * R ^ 2 [ZMOD (m : ℤ)] :=
      (Int.ModEq.refl _).mul (hR.pow 2)
    have hmid : (k : ℤ) * X ^ 2 + X ^ 2 ≡ (k : ℤ) * R ^ 2 + X ^ 2
        [ZMOD (m : ℤ)] := e1.add (Int.ModEq.refl _)
    have hring : (k : ℤ) * X ^ 2 + X ^ 2 = ((k : ℤ) + 1) * X ^ 2 := by ring
    rw [hring] at hmid
    have hkm : ((k : ℤ) + 1) * X ^ 2 ≡ 0 [ZMOD (m : ℤ)] := by
      have hcast : (m : ℤ) ∣ ((k : ℤ) + 1) := by exact_mod_cast hmk
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hcast _)
    have hfin : (k : ℤ) * R ^ 2 + X ^ 2 ≡ 0 [ZMOD (m : ℤ)] :=
      hmid.symm.trans hkm
    have hdvd : (m : ℤ) ∣ (k : ℤ) * R ^ 2 + X ^ 2 := by
      have h := hfin.dvd
      rwa [zero_sub, dvd_neg] at h
    have h2 : (m : ℤ) ∣ (m : ℤ) * T ^ 2 := dvd_mul_right _ _
    exact hdvd.add h2
  -- `(m : ℤ)` and `(k : ℤ)` are coprime since `m ∣ k + 1`, so their product
  -- divides the value.
  have hiso : IsCoprime (m : ℤ) (k : ℤ) := by
    obtain ⟨t, ht⟩ := hmk
    refine ⟨(t : ℤ), -1, ?_⟩
    have h2 : ((k + 1 : ℕ) : ℤ) = ((m * t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at h2
    linear_combination -h2
  have hmkV : (m : ℤ) * (k : ℤ)
      ∣ (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 := hiso.mul_dvd hmV hkV
  have hmkZ : (0 : ℤ) < (m : ℤ) * (k : ℤ) := mul_pos hmZ hkZ
  obtain ⟨j, hj⟩ := hmkV
  have hjpos : 0 < j := by
    by_contra h
    push Not at h
    have hle : (m : ℤ) * (k : ℤ) * j ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmkZ) h
    linarith
  have hjlt : j < 2 := by
    by_contra h
    push Not at h
    have hle : 2 * ((m : ℤ) * (k : ℤ)) ≤ (m : ℤ) * (k : ℤ) * j := by
      calc 2 * ((m : ℤ) * (k : ℤ)) = ((m : ℤ) * (k : ℤ)) * 2 := by ring
        _ ≤ ((m : ℤ) * (k : ℤ)) * j :=
          mul_le_mul_of_nonneg_left h (le_of_lt hmkZ)
    linarith
  have hj1 : j = 1 := by omega
  rw [hj1, mul_one] at hj
  exact hj

/-- Valuation step: if `-d` is not a square in `ZMod p`, then every value of
`X ^ 2 + d * T ^ 2` has even `p`-adic valuation. -/
private theorem even_padicValInt_sq_add_mul_sq_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {d : ℤ} (hd : ¬ IsSquare (-(d : ZMod p))) (X T : ℤ) :
    Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
  have hp2 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  have key : ∀ N : ℕ, ∀ X T : ℤ, X.natAbs + T.natAbs = N →
      Even (padicValInt p (X ^ 2 + d * T ^ 2)) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro X T hNT
      by_cases h0 : X ^ 2 + d * T ^ 2 = 0
      · rw [h0, padicValInt.zero]
        exact ⟨0, rfl⟩
      by_cases hdvd : (p : ℤ) ∣ X ^ 2 + d * T ^ 2
      · have hT : (p : ℤ) ∣ T := by
          by_contra hT
          have hTz : (T : ZMod p) ≠ 0 := fun hz =>
            hT ((ZMod.intCast_zmod_eq_zero_iff_dvd T p).mp hz)
          have hcast : (X : ZMod p) ^ 2 + (d : ZMod p) * (T : ZMod p) ^ 2 = 0 := by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
            push_cast at h
            exact h
          set x : ZMod p := (X : ZMod p) with hx
          set t : ZMod p := (T : ZMod p) with ht
          set δ : ZMod p := (d : ZMod p) with hδ
          have hx2 : x ^ 2 = -(δ * t ^ 2) := by linear_combination hcast
          have e2 : (t⁻¹) ^ 2 * t ^ 2 = 1 := by
            rw [← mul_pow, inv_mul_cancel₀ hTz, one_pow]
          have e3 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ := by
            have e4 : -(δ * t ^ 2) * (t⁻¹) ^ 2 = -δ * ((t⁻¹) ^ 2 * t ^ 2) := by
              ring
            rw [e4, e2, mul_one]
          have hsq : -(δ) = (x * t⁻¹) * (x * t⁻¹) := by
            have e : (x * t⁻¹) * (x * t⁻¹) = x ^ 2 * (t⁻¹) ^ 2 := by ring
            rw [e, hx2, e3]
          exact hd ⟨x * t⁻¹, hsq⟩
        have hT2 : (p : ℤ) ∣ d * T ^ 2 :=
          dvd_mul_of_dvd_right (dvd_pow hT two_ne_zero) _
        have hX2 : (p : ℤ) ∣ X ^ 2 := (dvd_add_left hT2).mp hdvd
        have hX : (p : ℤ) ∣ X := hpZ.dvd_of_dvd_pow hX2
        obtain ⟨X', hX'⟩ := hX
        obtain ⟨T', hT'⟩ := hT
        have hfactor : X ^ 2 + d * T ^ 2
            = (p : ℤ) ^ 2 * (X' ^ 2 + d * T' ^ 2) := by
          rw [hX', hT']
          ring
        have hSne : X' ^ 2 + d * T' ^ 2 ≠ 0 := by
          intro hcon
          apply h0
          rw [hfactor, hcon, mul_zero]
        have hpp : padicValInt p ((p : ℤ) ^ 2) = 2 := by
          have h1 : (p : ℤ) ^ 2 = (p : ℤ) * (p : ℤ) := by ring
          have hp0 : (p : ℤ) ≠ 0 := by
            have := hp2
            omega
          rw [h1, padicValInt.mul hp0 hp0, padicValInt.self hp2]
        have hval : padicValInt p (X ^ 2 + d * T ^ 2)
            = 2 + padicValInt p (X' ^ 2 + d * T' ^ 2) := by
          rw [hfactor, padicValInt.mul (by positivity) hSne, hpp]
        have eX : X.natAbs = p * X'.natAbs := by
          rw [hX', Int.natAbs_mul, Int.natAbs_natCast]
        have eT : T.natAbs = p * T'.natAbs := by
          rw [hT', Int.natAbs_mul, Int.natAbs_natCast]
        have hXle : X'.natAbs ≤ X.natAbs := by
          rw [eX]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hTle : T'.natAbs ≤ T.natAbs := by
          rw [eT]
          exact le_mul_of_one_le_left (Nat.zero_le _) hp2.le
        have hne00 : X ≠ 0 ∨ T ≠ 0 := by
          by_contra hcon
          push Not at hcon
          apply h0
          rw [hcon.1, hcon.2]
          simp
        have hltN : X'.natAbs + T'.natAbs < N := by
          have hXlt : X ≠ 0 → X'.natAbs < X.natAbs := by
            intro hneX
            have hneX' : X' ≠ 0 := by
              intro hcon
              apply hneX
              rw [hX', hcon, mul_zero]
            rw [eX]
            have hpos : 0 < X'.natAbs := Int.natAbs_pos.mpr hneX'
            calc X'.natAbs = 1 * X'.natAbs := (one_mul _).symm
              _ < p * X'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          have hTlt : T ≠ 0 → T'.natAbs < T.natAbs := by
            intro hneT
            have hneT' : T' ≠ 0 := by
              intro hcon
              apply hneT
              rw [hT', hcon, mul_zero]
            rw [eT]
            have hpos : 0 < T'.natAbs := Int.natAbs_pos.mpr hneT'
            calc T'.natAbs = 1 * T'.natAbs := (one_mul _).symm
              _ < p * T'.natAbs := by
                rw [one_mul]
                exact lt_mul_of_one_lt_left hpos hp2
          rcases hne00 with hneX | hneT
          · have := hXlt hneX
            omega
          · have := hTlt hneT
            omega
        have ihE := ih _ hltN X' T' rfl
        rw [hval]
        obtain ⟨r, hr⟩ := ihE
        exact ⟨r + 1, by omega⟩
      · rw [padicValInt.eq_zero_of_not_dvd hdvd]
        exact ⟨0, rfl⟩
  exact key _ X T rfl

/-- Two-square step: from `m = R ^ 2 + N` and `k * N = X ^ 2 + m * T ^ 2`,
with `m` squarefree and no prime factor of `k` congruent to `3 mod 4`,
conclude `N` is a sum of two natural squares. -/
private theorem ankeny_exists_two_sq_of_rep {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1)
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3)
    {R X T : ℤ} {N : ℕ} (hRm : (m : ℤ) = R ^ 2 + (N : ℤ))
    (hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2) :
    ∃ a c : ℕ, N = a ^ 2 + c ^ 2 := by
  by_cases hN0 : N = 0
  · subst hN0
    exact ⟨0, 0, by simp⟩
  rw [Nat.eq_sq_add_sq_iff]
  intro q hq hq4
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqdvdN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
  have : Fact q.Prime := ⟨hqprime⟩
  have hpZq : _root_.Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hqprime
  have hqN : (q : ℤ) ∣ (N : ℤ) := by exact_mod_cast hqdvdN
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hqprime.ne_zero
  by_cases hqm : (q : ℤ) ∣ (m : ℤ)
  · -- Case `q ∣ m`: derive a contradiction from `-1` being a square mod `q`.
    have hqmN : q ∣ m := Int.natCast_dvd_natCast.mp hqm
    have hqk1 : q ∣ k + 1 := dvd_trans hqmN hmk
    rcases hqmN with ⟨m₁, hm₁⟩
    have hqm1 : ¬ q ∣ m₁ := by
      intro hd
      obtain ⟨t, ht⟩ := hd
      have hqq : q * q ∣ m := ⟨t, by rw [hm₁, ht]; ring⟩
      exact (Nat.squarefree_iff_prime_squarefree.mp hm) q hqprime hqq
    have hR2 : (q : ℤ) ∣ R ^ 2 := by
      have e : R ^ 2 = (m : ℤ) - (N : ℤ) := by omega
      rw [e]
      obtain ⟨a, ha⟩ := hqm
      obtain ⟨b, hb⟩ := hqN
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hR : (q : ℤ) ∣ R := hpZq.dvd_of_dvd_pow hR2
    have hX2 : (q : ℤ) ∣ X ^ 2 := by
      have e : X ^ 2 = (k : ℤ) * (N : ℤ) - (m : ℤ) * T ^ 2 := by omega
      rw [e]
      obtain ⟨a, ha⟩ := dvd_mul_of_dvd_right hqN ((k : ℤ))
      obtain ⟨b, hb⟩ := dvd_mul_of_dvd_right hqm (T ^ 2)
      exact ⟨a - b, by linear_combination ha - hb⟩
    have hX : (q : ℤ) ∣ X := hpZq.dvd_of_dvd_pow hX2
    obtain ⟨R₁, hR₁⟩ := hR
    obtain ⟨X₁, hX₁⟩ := hX
    obtain ⟨N₁, hN₁⟩ := hqdvdN
    have hdiv : (k : ℤ) * (N₁ : ℤ) = (q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2 := by
      have h := hrep
      rw [hN₁, hm₁, hX₁] at h
      push_cast at h
      have h2 : ((k : ℤ) * (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * X₁ ^ 2 + (m₁ : ℤ) * T ^ 2) * (q : ℤ) := by
        linear_combination h
      exact mul_right_cancel₀ hq0 h2
    have hNm : (N₁ : ℤ) = (m₁ : ℤ) - (q : ℤ) * R₁ ^ 2 := by
      have h := hRm
      rw [hN₁, hm₁, hR₁] at h
      push_cast at h
      have hcan : ((m₁ : ℤ) - (N₁ : ℤ)) * (q : ℤ)
          = ((q : ℤ) * R₁ ^ 2) * (q : ℤ) := by
        linear_combination h
      have hcan2 := mul_right_cancel₀ hq0 hcan
      omega
    have hdivZ : (k : ZMod q) * ((N₁ : ℕ) : ZMod q)
        = ((m₁ : ℕ) : ZMod q) * (T : ZMod q) ^ 2 := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hdiv
      simpa using h
    have hNmZ : ((N₁ : ℕ) : ZMod q) = ((m₁ : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hNm
      simpa using h
    rw [hNmZ] at hdivZ
    have hm1z : ((m₁ : ℕ) : ZMod q) ≠ 0 := by
      intro hz
      apply hqm1
      have hz' : ((((m₁ : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast hz
      have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hz'
      exact Int.natCast_dvd_natCast.mp hdvd
    have hkT : (k : ZMod q) = (T : ZMod q) ^ 2 := by
      have h := hdivZ
      rw [mul_comm ((m₁ : ℕ) : ZMod q) _] at h
      exact mul_right_cancel₀ hm1z h
    have hk1 : ((k : ℕ) : ZMod q) = -1 := by
      have hdvd : (q : ℤ) ∣ ((k : ℕ) : ℤ) + 1 := by exact_mod_cast hqk1
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd
      have hz2 : ((k : ℕ) : ZMod q) + 1 = 0 := by
        simpa using hz
      linear_combination hz2
    have hsqN : IsSquare (-1 : ZMod q) := ⟨(T : ZMod q), by rw [← hk1, hkT, pow_two]⟩
    exact absurd hq4 (ZMod.exists_sq_eq_neg_one_iff.mp hsqN)
  · -- Case `¬ q ∣ m`: the valuation of `N` is even.
    have hqmB : ¬ q ∣ m := fun hd => hqm (by exact_mod_cast hd)
    have hqk : ¬ q ∣ k := fun hd => (hk4 q hqprime hd) hq4
    have hNq : ((N : ℕ) : ZMod q) = 0 := by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqN
      exact_mod_cast h
    have hRmZ : ((m : ℕ) : ZMod q) = (R : ZMod q) ^ 2 + ((N : ℕ) : ZMod q) := by
      have h := congrArg (fun z : ℤ => (z : ZMod q)) hRm
      simpa using h
    have hnsqB : ¬ IsSquare (-((((m : ℕ)) : ℤ) : ZMod q)) := by
      intro hs
      have hRz : (R : ZMod q) ≠ 0 := by
        intro hz
        apply hqmB
        have h : ((m : ℕ) : ZMod q) = 0 := by
          rw [hRmZ, hz, hNq]
          simp
        have h' : ((((m : ℕ)) : ℤ) : ZMod q) = 0 := by exact_mod_cast h
        have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h'
        exact Int.natCast_dvd_natCast.mp hdvd
      obtain ⟨s, hs⟩ := hs
      have hRmz : (R : ZMod q) ^ 2 = ((((m : ℕ)) : ℤ) : ZMod q) := by
        have h := hRmZ
        rw [hNq, add_zero] at h
        exact_mod_cast h.symm
      have hsq1 : (-1 : ZMod q)
          = (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹) := by
        have eR : (R : ZMod q) * (R : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hRz
        have e : (s * (R : ZMod q)⁻¹) * (s * (R : ZMod q)⁻¹)
            = (s * s) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) := by ring
        have e3 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2 = 1 := by
          have e4 : ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2
              = ((R : ZMod q) * (R : ZMod q)⁻¹) ^ 2 := by ring
          rw [e4, eR, one_pow]
        have e6 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
            = -1 := by
          have e7 : -((R : ZMod q) ^ 2) * ((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹)
              = -(((R : ZMod q)⁻¹ * (R : ZMod q)⁻¹) * (R : ZMod q) ^ 2) := by
            ring
          rw [e7, e3]
        rw [e, ← hs, ← hRmz]
        exact e6.symm
      exact (ZMod.exists_sq_eq_neg_one_iff.mp ⟨_, hsq1⟩) hq4
    have hmul : padicValInt q ((k : ℤ) * (N : ℤ))
        = padicValNat q k + padicValNat q N := by
      have hk0 : (k : ℤ) ≠ 0 := by
        have := hk
        omega
      have hN0' : (N : ℤ) ≠ 0 := by
        have := hN0
        omega
      rw [padicValInt.mul hk0 hN0', padicValInt.of_nat, padicValInt.of_nat]
    have heven := even_padicValInt_sq_add_mul_sq_of_not_isSquare (p := q) hnsqB X T
    rw [← hrep, hmul, padicValNat.eq_zero_of_not_dvd hqk, zero_add] at heven
    exact heven

/-- Jacobi step, case `m ≡ 1 (mod 4)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_one_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 4 = 1) (hdvd : m ∣ q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `q ≡ -1 (mod m)` as integers.
  have hmod : (q : ℤ) % ((m : ℕ) : ℤ) = (-1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hcast : ((m : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd
    have h0 : ((q : ℤ) + 1) % ((m : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchim : ZMod.χ₄ (↑m : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hm
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four hm hqodd,
      jacobiSym.mod_left' hmod, jacobiSym.at_neg_one hmodd, hchim]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 3 (mod 8)`: `-m` is a nonzero square in `ZMod q`. -/
private theorem isSquare_neg_of_three_mod_eight_case {q m : ℕ} [Fact q.Prime]
    (hq : q % 4 = 1) (hm : m % 8 = 3) (hdvd : m ∣ 2 * q + 1) :
    IsSquare (-((m : ℕ) : ZMod q)) ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ 2 * q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 2, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  -- `-2 * q ≡ 1 (mod m)` as integers.
  have hmod2 : (-2 * (q : ℤ)) % ((m : ℕ) : ℤ) = (1 : ℤ) % ((m : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd2 : ((m : ℕ) : ℤ) ∣ (-2 * (q : ℤ)) - 1 := by
      have hcast : ((m : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 := by exact_mod_cast hdvd
      obtain ⟨a, ha⟩ := hcast
      exact ⟨-a, by linear_combination -ha⟩
    exact Int.emod_eq_zero_of_dvd hdvd2
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq
  have hchi8 : ZMod.χ₈' (↑m : ZMod 8) = 1 := by
    rw [ZMod.χ₈'_nat_eq_if_mod_eight, if_neg (by omega : ¬ m % 2 = 0),
      if_pos (Or.inr hm)]
  have hJq : jacobiSym ((q : ℤ)) m = 1 := by
    have h2q1 : jacobiSym (-2 * (q : ℤ)) m = 1 := by
      rw [jacobiSym.mod_left' hmod2, jacobiSym.one_left]
    have hsplit := jacobiSym.mul_left (-2 : ℤ) ((q : ℤ)) m
    have hneg2 : jacobiSym (-2 : ℤ) m = 1 := by
      rw [jacobiSym.at_neg_two hmodd]
      exact hchi8
    rw [hsplit, hneg2, one_mul] at h2q1
    exact h2q1
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.neg _ hqodd, hchiq, one_mul,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq hmodd).symm, hJq]
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hsq, by simpa using hqm0⟩

/-- Jacobi step, case `m ≡ 2 (mod 4)`: then `q ≡ 1 (mod 4)` and `-m` is a
nonzero square in `ZMod q`. Here `m = 2 * m'` with `m'` odd. -/
private theorem isSquare_neg_of_two_mod_four_case {q m : ℕ} [Fact q.Prime]
    (hm : m % 4 = 2) (hdvd : m ∣ q + 1) (hq8 : q % 8 = (m - 1) % 8) :
    q % 4 = 1 ∧ IsSquare (-((m : ℕ) : ZMod q))
      ∧ (-((m : ℕ) : ZMod q)) ≠ 0 := by
  have hqprime : q.Prime := Fact.out
  have hq4 : q % 4 = 1 := by omega
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmeven : Even m := Nat.even_iff.mpr (by omega)
  obtain ⟨m', hm'⟩ := hmeven
  have hm2 : m = 2 * m' := by omega
  have hm'odd : Odd m' := by
    rw [Nat.odd_iff]
    omega
  have h2q := hqprime.two_le
  -- `q` does not divide `m`.
  have hqm0 : ((m : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hdvdZ : (q : ℤ) ∣ ((m : ℕ) : ℤ) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by exact_mod_cast hz)
    have hdvdN : q ∣ m := Int.natCast_dvd_natCast.mp hdvdZ
    obtain ⟨s, hs⟩ := hdvd
    rcases hdvdN with ⟨t, ht⟩
    have hqq1 : q ∣ q + 1 := ⟨t * s, by rw [hs, ht]; ring⟩
    have hqq1Z : (q : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hqq1
    have hq1Z : (q : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hqq1Z
      exact ⟨a - 1, by linear_combination ha⟩
    have hq1 : q ∣ 1 := Int.natCast_dvd_natCast.mp hq1Z
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hq1
    omega
  have hmZ : ((m : ℕ) : ℤ) = 2 * ((m' : ℕ) : ℤ) := by exact_mod_cast hm2
  -- `q ≡ -1 (mod m')` as integers.
  have hmod' : (q : ℤ) % ((m' : ℕ) : ℤ) = (-1 : ℤ) % ((m' : ℕ) : ℤ) := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    have hdvd' : m' ∣ q + 1 :=
      dvd_trans ⟨2, by rw [hm2]; ring⟩ hdvd
    have hcast : ((m' : ℕ) : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hdvd'
    have h0 : ((q : ℤ) + 1) % ((m' : ℕ) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hcast
    have heq : (q : ℤ) - (-1) = (q : ℤ) + 1 := by ring
    rw [heq]
    exact h0
  have e1 : (-((m : ℕ) : ℤ)) = -(2 * ((m' : ℕ) : ℤ)) := by rw [hmZ]
  have hchiq : ZMod.χ₄ (↑q : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four hq4
  have hleg : legendreSym q (-((m : ℕ) : ℤ)) = 1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, e1, jacobiSym.neg _ hqodd,
      jacobiSym.mul_left, jacobiSym.at_two hqodd,
      (jacobiSym.quadratic_reciprocity_one_mod_four hq4 hm'odd).symm,
      jacobiSym.mod_left' hmod', jacobiSym.at_neg_one hm'odd]
    have h2 : m' % 2 = 1 := Nat.odd_iff.mp hm'odd
    have hm'4 : m' % 4 = 1 ∨ m' % 4 = 3 := by omega
    rcases hm'4 with h1 | h3
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e81 : ZMod.χ₈ (↑q : ZMod 8) = 1 := by
        have hq81 : q % 8 = 1 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_pos (by omega : q % 8 = 1 ∨ q % 8 = 7)]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = 1 := ZMod.χ₄_nat_one_mod_four h1
      rw [e41, e81, e4m]
      norm_num
    · have e41 : ZMod.χ₄ (↑q : ZMod 4) = 1 := hchiq
      have e85 : ZMod.χ₈ (↑q : ZMod 8) = -1 := by
        have hq85 : q % 8 = 5 := by omega
        rw [ZMod.χ₈_nat_eq_if_mod_eight, if_neg (by omega : ¬ q % 2 = 0),
          if_neg (by omega : ¬ (q % 8 = 1 ∨ q % 8 = 7))]
      have e4m : ZMod.χ₄ (↑m' : ZMod 4) = -1 := by
        rw [ZMod.χ₄_nat_eq_if_mod_four, if_neg (by omega : ¬ m' % 2 = 0),
          if_neg (by omega : ¬ m' % 4 = 1)]
      rw [e41, e85, e4m]
      norm_num
  have hne' : (Int.cast (-((m : ℕ) : ℤ)) : ZMod q) ≠ 0 := by
    intro h
    apply hqm0
    have h3 := h
    simp only [Int.cast_neg, Int.cast_natCast, neg_eq_zero] at h3
    exact h3
  have hsq : IsSquare (-((m : ℕ) : ZMod q)) := by
    have h := (legendreSym.eq_one_iff q hne').mp hleg
    simpa using h
  exact ⟨hq4, hsq, by simpa using hqm0⟩

/-- An odd `a` coprime to `n` is coprime to `4 * n`. -/
private theorem ankeny_coprime_aux {a n : ℕ} (hodd : Odd a)
    (hcop : Nat.Coprime a n) : Nat.Coprime a (4 * n) := by
  have h2 : Nat.Coprime a 2 := by
    obtain ⟨t, ht⟩ := hodd
    have hbez : IsCoprime (((a : ℕ)) : ℤ) (((2 : ℕ)) : ℤ) := by
      refine ⟨1, -(t : ℤ), ?_⟩
      have htZ : ((a : ℕ) : ℤ) = 2 * (t : ℤ) + 1 := by exact_mod_cast ht
      omega
    have h := Int.isCoprime_iff_nat_coprime.mp hbez
    simpa using h
  have h4 : Nat.Coprime a 4 := by
    have h := Nat.coprime_mul_iff_right.mpr ⟨h2, h2⟩
    rwa [show (2 : ℕ) * 2 = 4 from rfl] at h
  exact Nat.coprime_mul_iff_right.mpr ⟨h4, hcop⟩

/-- Dirichlet helper: a residue `a` coprime to `4 * m` yields a prime
`q ≡ a (mod 4 * m)` exceeding `4 * m`. -/
private theorem ankeny_dirichlet_prime {m a : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime a (4 * m)) :
    ∃ q : ℕ, q.Prime ∧ (4 * m) < q ∧ q % (4 * m) = a % (4 * m) := by
  have hne : NeZero (4 * m) := ⟨by omega⟩
  have hunit : IsUnit ((a : ℕ) : ZMod (4 * m)) :=
    (ZMod.isUnit_iff_coprime a (4 * m)).mpr hcop
  obtain ⟨q, hqgt, hqprime, hqeq⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := 4 * m) hunit (4 * m)
  exact ⟨q, hqprime, hqgt,
    (ZMod.natCast_eq_natCast_iff' q a (4 * m)).mp hqeq⟩

/-- From `-m` a square mod `q`, get an integer root `b₀` with `q ∣ b₀ ^ 2 + m`. -/
private theorem ankeny_sq_root_mod {q m : ℕ} [NeZero q]
    (hsq : IsSquare (-((m : ℕ) : ZMod q))) :
    ∃ b₀ : ℤ, (q : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
  obtain ⟨s, hs⟩ := hsq
  refine ⟨((s.val : ℕ) : ℤ), ?_⟩
  have hsq0 : (((s.val : ℕ)) : ZMod q) = s := ZMod.natCast_zmod_val s
  have hcast : (s ^ 2 + ((m : ℕ) : ZMod q)) = 0 := by
    rw [pow_two, ← hs, neg_add_cancel]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_natCast, hsq0]
  exact hcast

/-- The sum-of-squares ball in `Fin 3 → ℝ`: volume, convexity, symmetry,
openness. It is the preimage of the Euclidean ball under `WithLp.toLp`. -/
private theorem volume_setOf_sum_sq_lt_fin_three {r : ℝ} (hr : 0 < r) :
    MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
        = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
    ∧ Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
    ∧ (∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2})
    ∧ IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
  have hmem : ∀ x : Fin 3 → ℝ,
      (∑ i, (x i) ^ 2 < r ^ 2)
        ↔ WithLp.toLp 2 x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    intro x
    rw [Metric.mem_ball, _root_.dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    rw [Real.sqrt_lt' hr]
  have hset : {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
    ext x
    simp only [Set.mem_preimage]
    exact hmem x
  have hvol : MeasureTheory.volume {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2}
      = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    rw [hset, (PiLp.volume_preserving_toLp (ι := Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    exact EuclideanSpace.volume_ball_fin_three _ _
  have hconv : Convex ℝ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Convex.linear_preimage (convex_ball _ _)
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  have hsymm : ∀ x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2},
      -x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    intro x hx
    change ∑ i, ((-x) i) ^ 2 < r ^ 2
    simp only [Pi.neg_apply, neg_sq]
    exact hx
  have hopen : IsOpen {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
    rw [hset]
    exact Continuous.isOpen_preimage (PiLp.continuous_toLp 2 _) _ Metric.isOpen_ball
  exact ⟨hvol, hconv, hsymm, hopen⟩

/-- Minkowski for an ellipsoid in `ℝ³`: a real `3 × 3` matrix with nonzero
determinant sends some nonzero integer vector into the ball of radius `r`,
provided `8 * |det M| < (π * 4 / 3) * r ^ 3`. -/
private theorem exists_int_ne_zero_sum_sq_mulVec_lt
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hdet : M.det ≠ 0)
    (r : ℝ) (hr : 0 < r)
    (hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3) :
    ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
      ∑ i, ((M.mulVec (fun i => ((u i : ℤ) : ℝ))) i) ^ 2 < r ^ 2 := by
  obtain ⟨hBvol, hBconv, hBsymm, -⟩ := volume_setOf_sum_sq_lt_fin_three hr
  set f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M with hf
  set S : Set (Fin 3 → ℝ) := f ⁻¹' {x | ∑ i, (x i) ^ 2 < r ^ 2} with hS
  have hSconv : Convex ℝ S := hBconv.linear_preimage f
  have hSsymm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have hx' : f x ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := hx
    have hneg : f (-x) ∈ {x : Fin 3 → ℝ | ∑ i, (x i) ^ 2 < r ^ 2} := by
      rw [map_neg]
      exact hBsymm _ hx'
    exact hneg
  have hdetf : LinearMap.det f ≠ 0 := by
    rw [hf, LinearMap.det_toLin']
    exact hdet
  have hSvol : MeasureTheory.volume S = ENNReal.ofReal (|M.det|⁻¹) *
      (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    rw [hS,
      MeasureTheory.Measure.addHaar_preimage_linearMap MeasureTheory.volume hdetf,
      hBvol]
    congr 1
    rw [hf, LinearMap.det_toLin', abs_inv]
  have hFvol : MeasureTheory.volume
      (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, Real.volume_pi_Ico]
    simp
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hDpos : 0 < |M.det| := abs_pos.mpr hdet
  have hlat : MeasureTheory.volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < MeasureTheory.volume S := by
    rw [hFvol, hfin, one_mul]
    have h2 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
        ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat]
    rw [h2, hSvol, ← ENNReal.ofReal_pow hr.le,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ r ^ 3),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ |M.det|⁻¹),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have hmul := mul_lt_mul_of_pos_right hvol (inv_pos.mpr hDpos)
    have hinv : (8 : ℝ) = 8 * |M.det| * |M.det|⁻¹ := by field_simp
    rw [hinv]
    linear_combination hmul
  have : Countable
      ↥((Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup) :=
    inferInstanceAs
      (Countable ↥(Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))))
  obtain ⟨x, hx0, hxS⟩ :=
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) MeasureTheory.volume)
      hSsymm hSconv hlat
  have hymem : (↑x : Fin 3 → ℝ) ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))) :=
    x.2
  rw [Module.Basis.mem_span_iff_repr_mem] at hymem
  choose u hu using hymem
  have hAlg : ∀ n : ℤ, (algebraMap ℤ ℝ) n = (((n : ℤ)) : ℝ) := fun n => by simp
  have hu' : ∀ i, (((u i : ℤ)) : ℝ) = (↑x : Fin 3 → ℝ) i := by
    intro i
    have h1 := hu i
    rw [Pi.basisFun_repr, hAlg] at h1
    exact h1
  refine ⟨u, ?_, ?_⟩
  · intro hu0
    apply hx0
    have hy0 : (↑x : Fin 3 → ℝ) = 0 := by
      funext i
      have h1 : u i = 0 := by simp [hu0]
      simp only [← hu' i, h1, Int.cast_zero, Pi.zero_apply]
    exact Subtype.ext (by simpa using hy0)
  · have hM : M.mulVec (fun i => ((u i : ℤ) : ℝ)) = f (↑x : Fin 3 → ℝ) := by
      rw [hf, Matrix.toLin'_apply]
      congr 1
      funext i
      exact hu' i
    rw [hM]
    simpa [hS] using hxS

/-- Small lattice point step of Ankeny's proof: for `m > 0`, `k > 0` and `b : ℤ`
there are integers `R, X, T`, not all zero, with `m ∣ R - X`, `k ∣ X - b * T`
and `k * R ^ 2 + X ^ 2 + m * T ^ 2 < 2 * m * k`. -/
private theorem ankeny_exists_small_lattice_point {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (b : ℤ) :
    ∃ R X T : ℤ, ¬ (R = 0 ∧ X = 0 ∧ T = 0) ∧ (m : ℤ) ∣ R - X ∧ (k : ℤ) ∣ X - b * T ∧
      (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2 < 2 * (m : ℤ) * (k : ℤ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![Real.sqrt (k : ℝ) * (m : ℝ), Real.sqrt (k : ℝ) * (k : ℝ),
        Real.sqrt (k : ℝ) * ((b : ℤ) : ℝ);
       0, (k : ℝ), ((b : ℤ) : ℝ);
       0, 0, Real.sqrt (m : ℝ)] with hM
  set r : ℝ := Real.sqrt (2 * (m : ℝ) * (k : ℝ)) with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hdetM : M.det
      = Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ)) := by
    rw [Matrix.det_fin_three, hM]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsk : (0 : ℝ) < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
  have hsm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hdetpos : 0 < M.det := by
    rw [hdetM]
    positivity
  have hdet : M.det ≠ 0 := ne_of_gt hdetpos
  have hsq : Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)
      = Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [mul_comm ((m : ℝ)) ((k : ℝ))]
    exact (Real.sqrt_mul hkR.le _).symm
  have hsq2 : Real.sqrt (2 * (m : ℝ) * (k : ℝ))
      = Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
    rw [show 2 * (m : ℝ) * (k : ℝ) = 2 * ((m : ℝ) * (k : ℝ)) by ring,
      Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num)]
  have ht1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num)]
    norm_num
  have h8 : (8 : ℝ) < Real.pi * 4 / 3 * 2 * Real.sqrt 2 := by
    have hpi := Real.pi_gt_three
    have h3 : (3 : ℝ) < Real.pi * Real.sqrt 2 := by
      nlinarith [hpi, ht1, Real.pi_pos,
        Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
    linarith
  have hr2 : r ^ 2 = 2 * (m : ℝ) * (k : ℝ) := by
    rw [hr_def]
    exact Real.sq_sqrt (by positivity)
  have hvol : 8 * |M.det| < (Real.pi * 4 / 3) * r ^ 3 := by
    have e1 : |M.det|
        = (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      have e1' : Real.sqrt (k : ℝ) * (m : ℝ) * ((k : ℝ) * Real.sqrt (m : ℝ))
          = (m : ℝ) * (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt (m : ℝ)) := by ring
      rw [abs_of_pos hdetpos, hdetM, e1', hsq]
    have e2 : r ^ 3
        = 2 * ((m : ℝ) * (k : ℝ))
          * (Real.sqrt 2 * Real.sqrt ((m : ℝ) * (k : ℝ))) := by
      have er3 : r ^ 3 = r ^ 2 * r := by ring
      rw [er3, hr2, hr_def, hsq2]
      ring
    have hP : (0 : ℝ) < (m : ℝ) * (k : ℝ) * Real.sqrt ((m : ℝ) * (k : ℝ)) := by
      positivity
    have hmain := mul_lt_mul_of_pos_left h8 hP
    rw [e1, e2]
    linear_combination hmain
  obtain ⟨u, hu0, hult⟩ := exists_int_ne_zero_sum_sq_mulVec_lt M hdet r hr_pos hvol
  set T : ℤ := u 2 with hT
  set X : ℤ := (k : ℤ) * u 1 + b * u 2 with hX
  set R : ℤ := (m : ℤ) * u 0 + X with hR
  have e0 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 0
      = Real.sqrt (k : ℝ) * ((R : ℤ) : ℝ) := by
    rw [hR, hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e1 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 1 = ((X : ℤ) : ℝ) := by
    rw [hX]
    push_cast
    rw [hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have e2 : (M.mulVec (fun i => ((u i : ℤ) : ℝ))) 2
      = Real.sqrt (m : ℝ) * ((T : ℤ) : ℝ) := by
    rw [hT, hM]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hksq : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkR.le
  have hmsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hmR.le
  rw [Fin.sum_univ_three, e0, e1, e2, mul_pow, mul_pow, hksq, hmsq, hr2] at hult
  have hint : (k : ℤ) * R ^ 2 + X ^ 2 + (m : ℤ) * T ^ 2
      < 2 * (m : ℤ) * (k : ℤ) := by
    exact_mod_cast hult
  have hdivR : (m : ℤ) ∣ R - X := ⟨u 0, by rw [hR]; ring⟩
  have hdivX : (k : ℤ) ∣ X - b * T := ⟨u 1, by rw [hX, hT]; ring⟩
  have hne : ¬ (R = 0 ∧ X = 0 ∧ T = 0) := by
    rintro ⟨hR0, hX0, hT0⟩
    apply hu0
    have hk0 : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have hu2 : u 2 = 0 := by
      rw [hT] at hT0
      exact hT0
    have hu1 : u 1 = 0 := by
      have hX' : (k : ℤ) * u 1 + b * u 2 = 0 := by
        rw [← hX]
        exact hX0
      rw [hu2, mul_zero, add_zero] at hX'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hk0 hX'
    have hu0' : u 0 = 0 := by
      have hR' : (m : ℤ) * u 0 + X = 0 := by
        rw [← hR]
        exact hR0
      rw [hX0, add_zero] at hR'
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero hm0 hR'
    funext i
    fin_cases i
    · simpa using hu0'
    · simpa using hu1
    · simpa using hu2
  exact ⟨R, X, T, hne, hdivR, hdivX, hint⟩

/-- Three-square assembly: from the auxiliary modulus (`m ∣ k + 1`,
`k ∣ b ^ 2 + m`, no prime factor of `k` is `3 mod 4`), the small lattice value
`m * k` yields `m` as a sum of three natural squares. -/
private theorem ankeny_exists_three_sq_of_aux {m k : ℕ} (hm : Squarefree m)
    (hk : 0 < k) (hmk : m ∣ k + 1) {b : ℤ} (hb : (k : ℤ) ∣ b ^ 2 + (m : ℤ))
    (hk4 : ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  obtain ⟨R, X, T, hne, hRX, hXT, hlt⟩ :=
    ankeny_exists_small_lattice_point hmpos hk b
  have hval := ankeny_lattice_value_eq hmpos hk hmk hb hne hRX hXT hlt
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hmpos
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  have hRle : R ^ 2 ≤ (m : ℤ) := by
    have h1 : (k : ℤ) * R ^ 2 ≤ (k : ℤ) * (m : ℤ) := by
      have hnn : (0 : ℤ) ≤ X ^ 2 + (m : ℤ) * T ^ 2 := by positivity
      linarith
    exact le_of_mul_le_mul_left h1 hkZ
  have hsq : ((((R.natAbs ^ 2 : ℕ))) : ℤ) = R ^ 2 := by
    exact_mod_cast Int.natAbs_sq R
  have hRnat : R.natAbs ^ 2 ≤ m := by
    have h2 : (((R.natAbs ^ 2 : ℕ)) : ℤ) ≤ ((m : ℕ) : ℤ) := by
      rw [hsq]
      exact hRle
    exact_mod_cast h2
  set N : ℕ := m - R.natAbs ^ 2 with hN
  have hNadd : R.natAbs ^ 2 + N = m := Nat.add_sub_cancel' hRnat
  have hRm : (m : ℤ) = R ^ 2 + (N : ℤ) := by
    have h2 : (N : ℤ) = (m : ℤ) - R ^ 2 := by
      rw [hN, Nat.cast_sub hRnat, hsq]
    linarith
  have hrep : (k : ℤ) * (N : ℤ) = X ^ 2 + (m : ℤ) * T ^ 2 := by
    linear_combination -hval - (k : ℤ) * hRm
  obtain ⟨a, c, hac⟩ := ankeny_exists_two_sq_of_rep hm hk hmk hk4 hRm hrep
  exact ⟨R.natAbs, a, c, by omega⟩

/-- Auxiliary modulus (Dirichlet plus reciprocity): for `m` with
`m % 8 ∈ {1, 2, 3, 5, 6}` there are `k > 0` and `b` with `m ∣ k + 1`,
`k ∣ b ^ 2 + m`, and no prime factor of `k` is `3 mod 4`. -/
private theorem ankeny_exists_aux_modulus {m : ℕ} (hm : 0 < m)
    (hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℤ, m ∣ k + 1 ∧ (k : ℤ) ∣ b ^ 2 + (m : ℤ)
      ∧ ∀ p : ℕ, p.Prime → p ∣ k → p % 4 ≠ 3 := by
  have hcase : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcase with h4 | h4 | h8
  · -- Case `m % 4 = 1`: `a = 2 * m - 1`, `k = q`.
    have hm1 : 1 ≤ m := by omega
    have hodd : Odd (2 * m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (2 * m - 1) m := by
      have haZ : (((2 * m - 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((2 * m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 2, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (2 * m - 1) % 4 = 1 := by omega
    have ha_lt : 2 * m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (2 * m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 2, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (2 * m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + 2 * m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]
        _ = m * (4 * (q / (4 * m)) + 2) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_one_mod_four_case hq4 h4 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 4 = 2`: `a = m - 1`, `k = q`.
    have hm2 : 2 ≤ m := by omega
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime (m - 1) m := by
      have haZ : (((m - 1 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime (((m - 1 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-1, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : (m - 1) % 4 = 1 := by omega
    have ha_lt : m - 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = (m - 1) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      refine ⟨4 * (q / (4 * m)) + 1, ?_⟩
      calc q + 1 = (4 * m * (q / (4 * m)) + (m - 1)) + 1 := by omega
        _ = 4 * m * (q / (4 * m)) + m := by
          rw [add_assoc, Nat.sub_add_cancel (by omega : 1 ≤ m)]
        _ = m * (4 * (q / (4 * m)) + 1) := by ring
    have hq8 : q % 8 = (m - 1) % 8 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e8 : 8 * ((m / 2) * (q / (4 * m))) = 4 * (m * (q / (4 * m))) := by
        have hm2eq : m = 2 * (m / 2) := by omega
        calc 8 * ((m / 2) * (q / (4 * m)))
            = 4 * ((2 * (m / 2)) * (q / (4 * m))) := by ring
          _ = 4 * (m * (q / (4 * m))) := by rw [← hm2eq]
      have hq : q = (m - 1) + 8 * ((m / 2) * (q / (4 * m))) := by
        linear_combination -hdiv - e8
      rw [hq, Nat.add_mul_mod_self_left]
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hq4', hsq, hne⟩ := isSquare_neg_of_two_mod_four_case h4 hdivm hq8
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    refine ⟨q, hqprime.pos, b₀, hdivm, hb0, ?_⟩
    intro p hpprime hpk
    have h2 := hpprime.two_le
    rcases (Nat.dvd_prime hqprime).mp hpk with h | h
    · omega
    · rw [h]
      omega
  · -- Case `m % 8 = 3`: `a = (m - 1) / 2`, `k = 2 * q`.
    have hmodd : Odd m := Nat.odd_iff.mpr (by omega)
    have hodd : Odd ((m - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hcopm : Nat.Coprime ((m - 1) / 2) m := by
      have haZ : 2 * ((((m - 1) / 2 : ℕ)) : ℤ) = (m : ℤ) - 1 := by omega
      have hbez : IsCoprime ((((m - 1) / 2 : ℕ)) : ℤ) (((m : ℕ)) : ℤ) := ⟨-2, 1, by omega⟩
      have h := Int.isCoprime_iff_nat_coprime.mp hbez
      simpa only [Int.natAbs_natCast] using h
    have hcop := ankeny_coprime_aux hodd hcopm
    obtain ⟨q, hqprime, hqgt, hqm_eq⟩ := ankeny_dirichlet_prime hm hcop
    have ha4 : ((m - 1) / 2) % 4 = 1 := by omega
    have ha_lt : (m - 1) / 2 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt ha_lt] at hqm_eq
    have hq4 : q % 4 = 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have hq : q = ((m - 1) / 2) + 4 * (m * (q / (4 * m))) := by
        linear_combination -hdiv
      rw [hq, Nat.add_mul_mod_self_left, ha4]
    have hdivm : m ∣ 2 * q + 1 := by
      have hdiv := Nat.div_add_mod q (4 * m)
      rw [hqm_eq] at hdiv
      have e : 2 * ((m - 1) / 2) + 1 = m := by omega
      refine ⟨8 * (q / (4 * m)) + 1, ?_⟩
      calc 2 * q + 1 = 2 * (4 * m * (q / (4 * m)) + (m - 1) / 2) + 1 := by
            omega
        _ = 8 * m * (q / (4 * m)) + (2 * ((m - 1) / 2) + 1) := by ring
        _ = 8 * m * (q / (4 * m)) + m := by rw [e]
        _ = m * (8 * (q / (4 * m)) + 1) := by ring
    have : Fact q.Prime := ⟨hqprime⟩
    have : NeZero q := ⟨hqprime.ne_zero⟩
    obtain ⟨hsq, hne⟩ := isSquare_neg_of_three_mod_eight_case hq4 h8 hdivm
    obtain ⟨b₀, hb0⟩ := ankeny_sq_root_mod hsq
    have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
    obtain ⟨tq, htq⟩ := hqodd
    have hqoddZ : Odd (((q : ℕ)) : ℤ) := ⟨(tq : ℤ), by exact_mod_cast htq⟩
    obtain ⟨tm, htm⟩ := hmodd
    have hmoddZ : Odd (((m : ℕ)) : ℤ) := ⟨(tm : ℤ), by exact_mod_cast htm⟩
    have hqpos : 0 < q := hqprime.pos
    have hcop2q : IsCoprime (((2 : ℕ)) : ℤ) (((q : ℕ)) : ℤ) := ⟨-tq, 1, by omega⟩
    have hdivs : ∀ p : ℕ, p.Prime → p ∣ 2 * q → p % 4 ≠ 3 := by
      intro p hpprime hpk
      have h2 := hpprime.two_le
      rcases (Nat.Prime.dvd_mul hpprime).mp hpk with h | h
      · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2'
        · omega
        · rw [h2']
          decide
      · rcases (Nat.dvd_prime hqprime).mp h with h1 | h2'
        · omega
        · rw [h2']
          omega
    by_cases hbodd : Odd b₀
    · have h2dvd : (2 : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd (b₀ ^ 2) := by
          rw [pow_two]
          exact hbodd.mul hbodd
        have heven2 : Even (b₀ ^ 2 + (m : ℤ)) := hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ b₀ ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hb0
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀, hdivm, h2q, hdivs⟩
    · have heven : Even b₀ := Int.not_odd_iff_even.mp hbodd
      have hbodd' : Odd (b₀ + ((q : ℕ) : ℤ)) := heven.add_odd hqoddZ
      have hqb : (q : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have e : (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)
            = (b₀ ^ 2 + (m : ℤ)) + (q : ℤ) * (2 * b₀ + (q : ℤ)) := by ring
        rw [e]
        exact dvd_add hb0 (dvd_mul_right _ _)
      have h2dvd : (2 : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have hsq_odd : Odd ((b₀ + ((q : ℕ) : ℤ)) ^ 2) := by
          rw [pow_two]
          exact hbodd'.mul hbodd'
        have heven2 : Even ((b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ)) :=
          hsq_odd.add_odd hmoddZ
        obtain ⟨r, hr⟩ := heven2
        exact ⟨r, by omega⟩
      have h2q : (((2 * q : ℕ)) : ℤ) ∣ (b₀ + ((q : ℕ) : ℤ)) ^ 2 + (m : ℤ) := by
        have h := hcop2q.mul_dvd h2dvd hqb
        have e : (((2 * q : ℕ)) : ℤ) = ((2 : ℕ) : ℤ) * (((q : ℕ)) : ℤ) := by simp
        rw [e]
        exact h
      exact ⟨2 * q, mul_pos (by norm_num) hqprime.pos, b₀ + ((q : ℕ) : ℤ), hdivm, h2q, hdivs⟩

/-- Squarefree case: every squarefree `m` with `m % 8 ≠ 7` is a sum of three
natural squares. -/
private theorem exists_three_sq_of_squarefree_of_mod_eight_ne_seven {m : ℕ}
    (hm : Squarefree m) (h7 : m % 8 ≠ 7) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have h4 : ¬ 4 ∣ m := by
    intro hdvd
    have h22 : 2 * 2 ∣ m := by
      have h44 : (4 : ℕ) = 2 * 2 := rfl
      rwa [h44] at hdvd
    exact (Nat.squarefree_iff_prime_squarefree.mp hm) 2 Nat.prime_two h22
  have hmod : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by
    have h8 : m % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h0 : m % 8 ≠ 0 := by
      intro h0
      apply h4
      have hdvd8 : 8 ∣ m := Nat.dvd_of_mod_eq_zero h0
      omega
    have h44 : m % 8 ≠ 4 := by
      intro h44
      apply h4
      have hdiv := Nat.div_add_mod m 8
      omega
    omega
  obtain ⟨k, hk, b, hmk, hb, hk4⟩ := ankeny_exists_aux_modulus hmpos hmod
  exact ankeny_exists_three_sq_of_aux hm hk hmk hb hk4

/-- An odd natural is `1`, `3`, `5`, or `7` mod `8`. -/
private theorem odd_mod_eight {c : ℕ} (h : Odd c) :
    c % 8 = 1 ∨ c % 8 = 3 ∨ c % 8 = 5 ∨ c % 8 = 7 := by
  obtain ⟨t, ht⟩ := h
  omega

/-- Legendre's three-square theorem: a natural number `n` is a sum of three
    squares provided it is not of the form `4 ^ a * (8 * b + 7)`.
    Source: Soufiane Mezroui, Abdelmalek Azizi, and M'hammed Ziane,
    “On a Conjecture of Farhi”, Journal of Integer Sequences 17 (2014),
    source TeX lines 122-127,
    https://cs.uwaterloo.ca/journals/JIS/VOL17/Mezroui/soufiane4.tex
    (full source SHA-256
    `e3121b115a35156b3aae46f175bfb165ab45588165b59569ce5d9061c52c104f`,
    normalized theorem-span SHA-256
    `fd5d4315a995eda1995848786e22b3563ea1dd2080f3a1598e907d36082a6180`).

    Proves `Wanted` entry `exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven`. -/
private theorem exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven
    (n : Nat)
    (h : ¬ ∃ a b : Nat, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : Nat, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, by simp⟩
  obtain ⟨e, n', hn4, hn_eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 4 (by norm_num)
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero fun h0 => hn.ne' (by rw [hn_eq, h0, mul_zero])
  obtain ⟨m, c, hmpos, hc, hcm, hmsq⟩ := Nat.sq_mul_squarefree_of_pos hn'pos
  have hcodd : Odd c := by
    by_contra hcon
    rw [Nat.not_odd_iff_even] at hcon
    obtain ⟨t, ht⟩ := hcon
    apply hn4
    have h4c : 4 ∣ c ^ 2 := ⟨t * t, by rw [ht]; ring⟩
    have hc2n : c ^ 2 ∣ n' := ⟨m, hcm.symm⟩
    exact dvd_trans h4c hc2n
  have hc2 : c ^ 2 % 8 = 1 := by
    have hodd8 := odd_mod_eight hcodd
    rw [Nat.pow_mod]
    rcases hodd8 with h | h | h | h <;> rw [h]
  have hnm : n' % 8 = m % 8 := by
    have e : (c ^ 2 * m) % 8 = m % 8 := by
      rw [Nat.mul_mod, hc2, Nat.one_mul]
      omega
    rwa [hcm] at e
  have hm7 : m % 8 ≠ 7 := by
    intro hm7
    apply h
    have hnm7 : n' % 8 = 7 := hnm.trans hm7
    have hn'' : n' = 8 * (n' / 8) + 7 := by omega
    refine ⟨e, n' / 8, ?_⟩
    rw [hn_eq, ← hn'']
  obtain ⟨x, y, z, hxyz⟩ :=
    exists_three_sq_of_squarefree_of_mod_eight_ne_seven hmsq hm7
  have h4e : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
    have g1 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have g2 : (2 ^ e) ^ 2 = 2 ^ (e * 2) := by
      rw [← pow_mul]
    rw [g1, g2, mul_comm e 2]
  have hfin : (2 ^ e * c * x) ^ 2 + (2 ^ e * c * y) ^ 2 + (2 ^ e * c * z) ^ 2
      = 4 ^ e * n' := by
    rw [← hcm, ← hxyz, h4e]
    ring
  refine ⟨2 ^ e * c * x, 2 ^ e * c * y, 2 ^ e * c * z, ?_⟩
  rw [hn_eq]
  exact hfin

end Nat

namespace A395008H2

/-! ### Part 1: Sorting helpers and Legendre sorted 3-square extraction -/

private lemma natAbs_sub_sq_le_sub (u v : ℤ) :
    ((u.natAbs : ℤ) - (v.natAbs : ℤ)) ^ 2 ≤ (u - v) ^ 2 := by
  have h1 : (u.natAbs : ℤ) ^ 2 = u ^ 2 := Int.natAbs_sq u
  have h2 : (v.natAbs : ℤ) ^ 2 = v ^ 2 := Int.natAbs_sq v
  have h3 : u * v ≤ (u.natAbs : ℤ) * (v.natAbs : ℤ) := by
    calc u * v ≤ |u * v| := le_abs_self _
    _ = |u| * |v| := abs_mul u v
    _ = (u.natAbs : ℤ) * (v.natAbs : ℤ) := by rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  nlinarith

private lemma natAbs_sub_sq_le_add (u v : ℤ) :
    ((u.natAbs : ℤ) - (v.natAbs : ℤ)) ^ 2 ≤ (u + v) ^ 2 := by
  have h := natAbs_sub_sq_le_sub u (-v)
  simpa [Int.natAbs_neg, sub_neg_eq_add] using h

private lemma natAbs_sub_sq_le_signed (u v s : ℤ) (hs : s = 1 ∨ s = -1) :
    ((u.natAbs : ℤ) - (v.natAbs : ℤ)) ^ 2 ≤ (u - s * v) ^ 2 := by
  rcases hs with rfl | rfl
  · simpa using natAbs_sub_sq_le_sub u v
  · simpa [sub_neg_eq_add] using natAbs_sub_sq_le_add u v

private lemma spread_of_nat_triple {N a b c : ℕ}
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = N)
    (hab : 148 * ((a : ℤ) - (b : ℤ)) ^ 2 ≤ 81 * (N : ℤ))
    (hac : 148 * ((a : ℤ) - (c : ℤ)) ^ 2 ≤ 81 * (N : ℤ))
    (hbc : 148 * ((b : ℤ) - (c : ℤ)) ^ 2 ≤ 81 * (N : ℤ)) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ N = x ^ 2 + y ^ 2 + z ^ 2 ∧ 148 * (x - z) ^ 2 ≤ 81 * N := by
  have fin_step {x y z : ℕ} (hzy : z ≤ y) (hyx : y ≤ x)
      (hs : x ^ 2 + y ^ 2 + z ^ 2 = N)
      (hd : 148 * ((x : ℤ) - (z : ℤ)) ^ 2 ≤ 81 * (N : ℤ)) :
      ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ N = x ^ 2 + y ^ 2 + z ^ 2 ∧ 148 * (x - z) ^ 2 ≤ 81 * N := by
    refine ⟨x, y, z, hzy, hyx, hs.symm, ?_⟩
    have hzx : z ≤ x := le_trans hzy hyx
    have hcast : ((148 * (x - z) ^ 2 : ℕ) : ℤ) ≤ ((81 * N : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hzx]
      exact hd
    exact_mod_cast hcast
  rcases le_total a b with h1 | h1
  · rcases le_total b c with h2 | h2
    · exact fin_step h1 h2 (by linarith) (by nlinarith)
    · rcases le_total a c with h3 | h3
      · exact fin_step h3 h2 (by linarith) (by nlinarith)
      · exact fin_step h3 h1 (by linarith) (by nlinarith)
  · rcases le_total a c with h2 | h2
    · exact fin_step h1 h2 (by linarith) (by nlinarith)
    · rcases le_total b c with h3 | h3
      · exact fin_step h3 h2 (by linarith) (by nlinarith)
      · exact fin_step h3 h1 (by linarith) (by nlinarith)

private lemma spread_of_int_triple {N : ℕ} {w1 w2 w3 s12 s13 s23 : ℤ}
    (hs12 : s12 = 1 ∨ s12 = -1) (hs13 : s13 = 1 ∨ s13 = -1) (hs23 : s23 = 1 ∨ s23 = -1)
    (hsum : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = (N : ℤ))
    (h12 : 148 * (w1 - s12 * w2) ^ 2 ≤ 81 * (N : ℤ))
    (h13 : 148 * (w1 - s13 * w3) ^ 2 ≤ 81 * (N : ℤ))
    (h23 : 148 * (w2 - s23 * w3) ^ 2 ≤ 81 * (N : ℤ)) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ N = x ^ 2 + y ^ 2 + z ^ 2 ∧ 148 * (x - z) ^ 2 ≤ 81 * N := by
  have hsumN : w1.natAbs ^ 2 + w2.natAbs ^ 2 + w3.natAbs ^ 2 = N := by
    have hZ : ((w1.natAbs ^ 2 + w2.natAbs ^ 2 + w3.natAbs ^ 2 : ℕ) : ℤ) = (N : ℤ) := by
      push_cast
      rw [sq_abs, sq_abs, sq_abs]
      exact hsum
    exact_mod_cast hZ
  refine spread_of_nat_triple hsumN ?_ ?_ ?_
  · exact le_trans (by nlinarith [natAbs_sub_sq_le_signed w1 w2 s12 hs12]) h12
  · exact le_trans (by nlinarith [natAbs_sub_sq_le_signed w1 w3 s13 hs13]) h13
  · exact le_trans (by nlinarith [natAbs_sub_sq_le_signed w2 w3 s23 hs23]) h23

private lemma exists_sorted_three_squares {n : ℕ} (h0 : n % 8 ≠ 0) (h4 : n % 8 ≠ 4) (h7 : n % 8 ≠ 7) :
    ∃ b c d : ℕ, d ≤ c ∧ c ≤ b ∧ b ^ 2 + c ^ 2 + d ^ 2 = n := by
  have hnot : ¬ ∃ r q : ℕ, n = 4 ^ r * (8 * q + 7) := by
    rintro ⟨r, q, rfl⟩
    cases r with
    | zero => omega
    | succ k =>
      have hd : 4 ∣ 4 ^ (k + 1) * (8 * q + 7) := ⟨4 ^ k * (8 * q + 7), by ring⟩
      omega
  obtain ⟨x, y, z, hxyz⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n hnot
  rcases le_total x y with h1 | h1
  · rcases le_total y z with h2 | h2
    · exact ⟨z, y, x, h1, h2, by linarith⟩
    · rcases le_total x z with h3 | h3
      · exact ⟨y, z, x, h3, h2, by linarith⟩
      · exact ⟨y, x, z, h3, h1, by linarith⟩
  · rcases le_total x z with h2 | h2
    · exact ⟨z, x, y, h1, h2, by linarith⟩
    · rcases le_total y z with h3 | h3
      · exact ⟨x, z, y, h3, h2, by linarith⟩
      · exact ⟨x, y, z, h3, h1, by linarith⟩

private lemma exists_good_a_wide {p : ℕ} (hodd : p % 2 = 1) (hp : 600 ≤ p) :
    ∃ a : ℕ, 75 * p ≤ 100 * a ^ 2 ∧ 100 * a ^ 2 ≤ 90 * p ∧
      (p - a ^ 2) % 8 ≠ 0 ∧ (p - a ^ 2) % 8 ≠ 4 ∧ (p - a ^ 2) % 8 ≠ 7 := by
  let r := Nat.sqrt ((75 * p + 99) / 100)
  have hr_le : r ^ 2 ≤ (75 * p + 99) / 100 := by
    simpa [sq] using Nat.sqrt_le ((75 * p + 99) / 100)
  have hr_gt : (75 * p + 99) / 100 < (r + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt ((75 * p + 99) / 100)
  have h100r : 100 * r ^ 2 ≤ 75 * p + 99 := by omega
  let a0 := if 100 * r ^ 2 < 75 * p then r + 1 else r
  have ha0_lo : 75 * p ≤ 100 * a0 ^ 2 := by
    dsimp only [a0]
    split_ifs with hlt <;> omega
  have ha0_le : a0 ≤ r + 1 := by
    dsimp only [a0]
    split_ifs <;> omega
  have ha1_hi : 100 * (a0 + 1) ^ 2 ≤ 90 * p := by
    have hstep : 100 * (a0 + 1) ^ 2 ≤ 100 * (r + 2) ^ 2 := by nlinarith
    have h400r : 400 * r + 499 ≤ 15 * p := by
      have hsq : (400 * r) ^ 2 ≤ (15 * p - 499) ^ 2 := by
        have h1 : (400 * r) ^ 2 = 1600 * (100 * r ^ 2) := by ring
        rw [h1]
        have hsub : 499 ≤ 15 * p := by omega
        zify [hsub]
        nlinarith
      have hsub : 499 ≤ 15 * p := by omega
      nlinarith
    nlinarith
  have hpick : ∀ a : ℕ, 75 * p ≤ 100 * a ^ 2 → 100 * a ^ 2 ≤ 90 * p →
      (p % 4 = 1 ∧ a % 2 = 0 ∨ p % 4 = 3 ∧ a % 2 = 1) →
      ∃ a : ℕ, 75 * p ≤ 100 * a ^ 2 ∧ 100 * a ^ 2 ≤ 90 * p ∧
        (p - a ^ 2) % 8 ≠ 0 ∧ (p - a ^ 2) % 8 ≠ 4 ∧ (p - a ^ 2) % 8 ≠ 7 := by
    intro a hlo hhi hpar
    have hap : a ^ 2 ≤ p := by omega
    refine ⟨a, hlo, hhi, ?_, ?_, ?_⟩
    all_goals
      have hsq8 : (a % 2 = 0 → a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4) ∧ (a % 2 = 1 → a ^ 2 % 8 = 1) := by
        have hm := Nat.mod_lt a (by decide : 0 < 8)
        have hpow : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
        rw [hpow]
        have : a % 2 = (a % 8) % 2 := by omega
        rw [this]
        generalize a % 8 = t at hm ⊢
        interval_cases t <;> decide
      rcases hpar with ⟨hp4, ha2⟩ | ⟨hp4, ha2⟩
      · rcases hsq8.1 ha2 with h0 | h4 <;> omega
      · have h1 := hsq8.2 ha2; omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp1 | hp3
  · by_cases he : a0 % 2 = 0
    · exact hpick a0 ha0_lo (by nlinarith) (Or.inl ⟨hp1, he⟩)
    · exact hpick (a0 + 1) (by nlinarith) ha1_hi (Or.inl ⟨hp1, by omega⟩)
  · by_cases ho : a0 % 2 = 1
    · exact hpick a0 ha0_lo (by nlinarith) (Or.inr ⟨hp3, ho⟩)
    · exact hpick (a0 + 1) (by nlinarith) ha1_hi (Or.inr ⟨hp3, by omega⟩)

private lemma exists_good_a_m1 {p : ℕ} (hodd : p % 2 = 1) (hp : 14000 ≤ p) :
    ∃ a : ℕ, 8381 * p ≤ 10000 * a ^ 2 ∧ 10000 * a ^ 2 ≤ 8698 * p ∧
      (p - a ^ 2) % 8 ≠ 0 ∧ (p - a ^ 2) % 8 ≠ 4 ∧ (p - a ^ 2) % 8 ≠ 7 := by
  let r := Nat.sqrt ((8381 * p + 9999) / 10000)
  have hr_le : r ^ 2 ≤ (8381 * p + 9999) / 10000 := by
    simpa [sq] using Nat.sqrt_le ((8381 * p + 9999) / 10000)
  have hr_gt : (8381 * p + 9999) / 10000 < (r + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt ((8381 * p + 9999) / 10000)
  have h10000r : 10000 * r ^ 2 ≤ 8381 * p + 9999 := by omega
  let a0 := if 10000 * r ^ 2 < 8381 * p then r + 1 else r
  have ha0_lo : 8381 * p ≤ 10000 * a0 ^ 2 := by
    dsimp only [a0]
    split_ifs with hlt <;> omega
  have ha0_le : a0 ≤ r + 1 := by
    dsimp only [a0]
    split_ifs <;> omega
  have ha1_hi : 10000 * (a0 + 1) ^ 2 ≤ 8698 * p := by
    have hstep : 10000 * (a0 + 1) ^ 2 ≤ 10000 * (r + 2) ^ 2 := by nlinarith
    have h40000r : 40000 * r + 49999 ≤ 317 * p := by
      have hsq : (40000 * r) ^ 2 ≤ (317 * p - 49999) ^ 2 := by
        have h1 : (40000 * r) ^ 2 = 160000 * (10000 * r ^ 2) := by ring
        rw [h1]
        have hsub : 49999 ≤ 317 * p := by omega
        zify [hsub]
        nlinarith
      have hsub : 49999 ≤ 317 * p := by omega
      nlinarith
    nlinarith
  have hpick : ∀ a : ℕ, 8381 * p ≤ 10000 * a ^ 2 → 10000 * a ^ 2 ≤ 8698 * p →
      (p % 4 = 1 ∧ a % 2 = 0 ∨ p % 4 = 3 ∧ a % 2 = 1) →
      ∃ a : ℕ, 8381 * p ≤ 10000 * a ^ 2 ∧ 10000 * a ^ 2 ≤ 8698 * p ∧
        (p - a ^ 2) % 8 ≠ 0 ∧ (p - a ^ 2) % 8 ≠ 4 ∧ (p - a ^ 2) % 8 ≠ 7 := by
    intro a hlo hhi hpar
    have hap : a ^ 2 ≤ p := by omega
    refine ⟨a, hlo, hhi, ?_, ?_, ?_⟩
    all_goals
      have hsq8 : (a % 2 = 0 → a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 4) ∧ (a % 2 = 1 → a ^ 2 % 8 = 1) := by
        have hm := Nat.mod_lt a (by decide : 0 < 8)
        have hpow : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
        rw [hpow]
        have : a % 2 = (a % 8) % 2 := by omega
        rw [this]
        generalize a % 8 = t at hm ⊢
        interval_cases t <;> decide
      rcases hpar with ⟨hp4, ha2⟩ | ⟨hp4, ha2⟩
      · rcases hsq8.1 ha2 with h0 | h4 <;> omega
      · have h1 := hsq8.2 ha2; omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with hp1 | hp3
  · by_cases he : a0 % 2 = 0
    · exact hpick a0 ha0_lo (by nlinarith) (Or.inl ⟨hp1, he⟩)
    · exact hpick (a0 + 1) (by nlinarith) ha1_hi (Or.inl ⟨hp1, by omega⟩)
  · by_cases ho : a0 % 2 = 1
    · exact hpick a0 ha0_lo (by nlinarith) (Or.inr ⟨hp3, ho⟩)
    · exact hpick (a0 + 1) (by nlinarith) ha1_hi (Or.inr ⟨hp3, by omega⟩)

/-! ### Part 2: Exact elementary proof for m = 1 -/

private lemma m1_of_good_a {p a : ℕ}
    (hlo : 8381 * p ≤ 10000 * a ^ 2) (hhi : 10000 * a ^ 2 ≤ 8698 * p)
    (h0 : (p - a ^ 2) % 8 ≠ 0) (h4 : (p - a ^ 2) % 8 ≠ 4) (h7 : (p - a ^ 2) % 8 ≠ 7) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 1 * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      148 * (x - z) ^ 2 ≤ 81 * (1 * p ^ 2) := by
  have hap : a ^ 2 ≤ p := by omega
  obtain ⟨b, c, d, hdc, hcb, hbcd⟩ := exists_sorted_three_squares h0 h4 h7
  have hp : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) := by
    have hnat : a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2) = p := by omega
    zify at hnat
    linarith
  have hloZ : 8381 * (p : ℤ) ≤ 10000 * (a : ℤ) ^ 2 := by exact_mod_cast hlo
  have hhiZ : 10000 * (a : ℤ) ^ 2 ≤ 8698 * (p : ℤ) := by exact_mod_cast hhi
  have hdcZ : (d : ℤ) ≤ c := by exact_mod_cast hdc
  have hcbZ : (c : ℤ) ≤ b := by exact_mod_cast hcb
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
  have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hp0 : (0 : ℤ) ≤ p := Nat.cast_nonneg p
  let w1 : ℤ := (a : ℤ) ^ 2 + d ^ 2 - b ^ 2 - c ^ 2
  let w2 : ℤ := 2 * ((a : ℤ) * b - c * d)
  let w3 : ℤ := 2 * ((a : ℤ) * c + b * d)
  have hnorm : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = ((1 * p ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [← hp]
    dsimp only [w1, w2, w3]
    ring
  have h2b_le_a : 2 * (b : ℤ) ≤ a := by
    have hsq : (2 * (b : ℤ)) ^ 2 ≤ (a : ℤ) ^ 2 := by
      nlinarith only [hp, hloZ, sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)]
    nlinarith only [hsq, ha0, hb0]
  have hw1_nn : 0 ≤ w1 := by
    dsimp only [w1]
    nlinarith only [hp, hloZ, sq_nonneg (d : ℤ)]
  have hw2_nn : 0 ≤ w2 := by
    dsimp only [w2]
    nlinarith only [h2b_le_a, hb0, hc0, hd0, hdcZ, hcbZ]
  have hw3_nn : 0 ≤ w3 := by dsimp only [w3]; positivity
  have h2a_p_nn : 0 ≤ 2 * (a : ℤ) ^ 2 - p := by linarith only [hloZ, hp0]
  have h2a_p_sq : 148 * (2 * (a : ℤ) ^ 2 - p) ^ 2 ≤ 81 * (p : ℤ) ^ 2 := by
    have hlin : 10000 * (2 * (a : ℤ) ^ 2 - p) ≤ 7396 * p := by linarith only [hhiZ]
    have hsq : (10000 * (2 * (a : ℤ) ^ 2 - p)) ^ 2 ≤ (7396 * (p : ℤ)) ^ 2 := by
      nlinarith only [hlin, h2a_p_nn, hp0]
    linarith only [hsq, sq_nonneg (p : ℤ)]
  have hw2_sq : 148 * w2 ^ 2 ≤ 81 * (p : ℤ) ^ 2 := by
    have hle : w2 ≤ 2 * (a : ℤ) * b := by
      dsimp only [w2]; nlinarith only [hc0, hd0]
    have hw2b : w2 ^ 2 ≤ 4 * (a : ℤ) ^ 2 * b ^ 2 := by
      nlinarith only [hw2_nn, hle]
    have hb2 : (b : ℤ) ^ 2 ≤ p - (a : ℤ) ^ 2 := by
      nlinarith only [hp, sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)]
    have h4ab : 4 * (a : ℤ) ^ 2 * b ^ 2 ≤ 4 * (a : ℤ) ^ 2 * (p - (a : ℤ) ^ 2) :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    have hf : 0 ≤ (10000 * (a : ℤ) ^ 2 - 8381 * p) * (10000 * (a : ℤ) ^ 2 - 1619 * p) :=
      mul_nonneg (by linarith only [hloZ]) (by linarith only [hloZ, hp0])
    have hprod : 100000000 * ((a : ℤ) ^ 2 * (p - (a : ℤ) ^ 2)) ≤ 13568839 * (p : ℤ) ^ 2 := by
      linarith only [hf]
    linarith only [hw2b, h4ab, hprod, sq_nonneg (p : ℤ)]
  have hw3_sq : 148 * w3 ^ 2 ≤ 81 * (p : ℤ) ^ 2 := by
    have hcs : ((a : ℤ) * c + b * d) ^ 2 ≤ ((a : ℤ) ^ 2 + b ^ 2) * ((c : ℤ) ^ 2 + d ^ 2) := by
      linarith only [sq_nonneg ((a : ℤ) * d - b * c)]
    have habp : (a : ℤ) ^ 2 + b ^ 2 ≤ p := by
      linarith only [hp, sq_nonneg (c : ℤ), sq_nonneg (d : ℤ)]
    have hcd : 3 * ((c : ℤ) ^ 2 + d ^ 2) ≤ 2 * (p - (a : ℤ) ^ 2) := by
      nlinarith only [hp, hb0, hc0, hd0, hdcZ, hcbZ]
    have hcd2 : 30000 * ((c : ℤ) ^ 2 + d ^ 2) ≤ 3238 * p := by
      linarith only [hcd, hloZ]
    have hmul : ((a : ℤ) ^ 2 + b ^ 2) * (30000 * ((c : ℤ) ^ 2 + d ^ 2)) ≤ p * (3238 * p) :=
      mul_le_mul habp hcd2 (by positivity) hp0
    have hw3eq : w3 ^ 2 = 4 * ((a : ℤ) * c + b * d) ^ 2 := by dsimp only [w3]; ring
    linarith only [hcs, hmul, hw3eq, sq_nonneg (p : ℤ)]
  have hw1_sub_w3 : w1 - w3 ≤ 2 * (a : ℤ) ^ 2 - p := by
    have heq : w1 - w3 = (2 * (a : ℤ) ^ 2 - p) + 2 * d ^ 2 - 2 * a * c - 2 * b * d := by
      dsimp only [w1, w3]; rw [← hp]; ring
    rw [heq]
    nlinarith only [ha0, hc0, hd0, hdcZ, hcbZ]
  have hw1_sub_w2 : w1 - w2 ≤ 2 * (a : ℤ) ^ 2 - p := by
    have heq : w1 - w2 = (2 * (a : ℤ) ^ 2 - p) + 2 * d ^ 2 - w2 := by
      dsimp only [w1]; rw [← hp]; ring
    have hdw2 : 2 * (d : ℤ) ^ 2 ≤ w2 := by
      dsimp only [w2]
      have h1 : (d : ℤ) * (a - d) ≤ b * (a - d) := mul_le_mul_of_nonneg_right (by linarith only [hdcZ, hcbZ]) (by linarith only [h2b_le_a, hdcZ, hcbZ, hd0])
      have h2 : (b : ℤ) * (a - d) ≤ a * b - c * d := by nlinarith only [hd0, hcbZ]
      nlinarith only [h1, h2, h2b_le_a, hdcZ, hcbZ, hd0]
    linarith only [heq, hdw2]
  refine spread_of_int_triple (s12 := 1) (s13 := 1) (s23 := 1)
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hnorm ?_ ?_ ?_
  · push_cast; simp only [one_mul]
    rcases le_total w1 w2 with h | h
    · have : (w1 - w2) ^ 2 ≤ w2 ^ 2 := by nlinarith only [hw1_nn, h]
      linarith only [this, hw2_sq]
    · have : (w1 - w2) ^ 2 ≤ (2 * (a : ℤ) ^ 2 - p) ^ 2 := by nlinarith only [h, hw1_sub_w2, h2a_p_nn]
      linarith only [this, h2a_p_sq]
  · push_cast; simp only [one_mul]
    rcases le_total w1 w3 with h | h
    · have : (w1 - w3) ^ 2 ≤ w3 ^ 2 := by nlinarith only [hw1_nn, h]
      linarith only [this, hw3_sq]
    · have : (w1 - w3) ^ 2 ≤ (2 * (a : ℤ) ^ 2 - p) ^ 2 := by nlinarith only [h, hw1_sub_w3, h2a_p_nn]
      linarith only [this, h2a_p_sq]
  · push_cast; simp only [one_mul]
    rcases le_total w2 w3 with h | h
    · have : (w2 - w3) ^ 2 ≤ w3 ^ 2 := by nlinarith only [hw2_nn, h]
      linarith only [this, hw3_sq]
    · have : (w2 - w3) ^ 2 ≤ w2 ^ 2 := by nlinarith only [hw3_nn, h]
      linarith only [this, hw2_sq]

/-! ### Part 3: Generic 4x4 integer SOS + cone certificate engine for m > 1 -/

structure LVec where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ

private def LVec.eval (v : LVec) (x0 x1 x2 x3 : ℤ) : ℤ :=
  v.v0 * x0 + v.v1 * x1 + v.v2 * x2 + v.v3 * x3

private def LVec.add (a b : LVec) : LVec :=
  ⟨a.v0 + b.v0, a.v1 + b.v1, a.v2 + b.v2, a.v3 + b.v3⟩

private def LVec.sub (a b : LVec) : LVec :=
  ⟨a.v0 - b.v0, a.v1 - b.v1, a.v2 - b.v2, a.v3 - b.v3⟩

private def LVec.scale (k : ℤ) (a : LVec) : LVec :=
  ⟨k * a.v0, k * a.v1, k * a.v2, k * a.v3⟩

private lemma LVec.eval_add (a b : LVec) (x0 x1 x2 x3 : ℤ) :
    (a.add b).eval x0 x1 x2 x3 = a.eval x0 x1 x2 x3 + b.eval x0 x1 x2 x3 := by
  simp only [LVec.add, LVec.eval]; ring

private lemma LVec.eval_sub (a b : LVec) (x0 x1 x2 x3 : ℤ) :
    (a.sub b).eval x0 x1 x2 x3 = a.eval x0 x1 x2 x3 - b.eval x0 x1 x2 x3 := by
  simp only [LVec.sub, LVec.eval]; ring

private lemma LVec.eval_scale (k : ℤ) (a : LVec) (x0 x1 x2 x3 : ℤ) :
    (a.scale k).eval x0 x1 x2 x3 = k * a.eval x0 x1 x2 x3 := by
  simp only [LVec.scale, LVec.eval]; ring

structure QForm where
  q00 : ℤ
  q01 : ℤ
  q02 : ℤ
  q03 : ℤ
  q11 : ℤ
  q12 : ℤ
  q13 : ℤ
  q22 : ℤ
  q23 : ℤ
  q33 : ℤ
  deriving DecidableEq

private def QForm.eval (q : QForm) (x0 x1 x2 x3 : ℤ) : ℤ :=
  q.q00 * x0 ^ 2 + q.q01 * x0 * x1 + q.q02 * x0 * x2 + q.q03 * x0 * x3 +
  q.q11 * x1 ^ 2 + q.q12 * x1 * x2 + q.q13 * x1 * x3 +
  q.q22 * x2 ^ 2 + q.q23 * x2 * x3 + q.q33 * x3 ^ 2

private def QForm.zero : QForm := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

private def QForm.add (a b : QForm) : QForm :=
  ⟨a.q00 + b.q00, a.q01 + b.q01, a.q02 + b.q02, a.q03 + b.q03,
   a.q11 + b.q11, a.q12 + b.q12, a.q13 + b.q13,
   a.q22 + b.q22, a.q23 + b.q23, a.q33 + b.q33⟩

private def QForm.sub (a b : QForm) : QForm :=
  ⟨a.q00 - b.q00, a.q01 - b.q01, a.q02 - b.q02, a.q03 - b.q03,
   a.q11 - b.q11, a.q12 - b.q12, a.q13 - b.q13,
   a.q22 - b.q22, a.q23 - b.q23, a.q33 - b.q33⟩

private def QForm.scale (k : ℤ) (a : QForm) : QForm :=
  ⟨k * a.q00, k * a.q01, k * a.q02, k * a.q03,
   k * a.q11, k * a.q12, k * a.q13,
   k * a.q22, k * a.q23, k * a.q33⟩

private def QForm.rank1 (u : LVec) : QForm :=
  ⟨u.v0 * u.v0, 2 * u.v0 * u.v1, 2 * u.v0 * u.v2, 2 * u.v0 * u.v3,
   u.v1 * u.v1, 2 * u.v1 * u.v2, 2 * u.v1 * u.v3,
   u.v2 * u.v2, 2 * u.v2 * u.v3, u.v3 * u.v3⟩

private def QForm.prodLin (a b : LVec) : QForm :=
  ⟨a.v0 * b.v0, a.v0 * b.v1 + a.v1 * b.v0, a.v0 * b.v2 + a.v2 * b.v0, a.v0 * b.v3 + a.v3 * b.v0,
   a.v1 * b.v1, a.v1 * b.v2 + a.v2 * b.v1, a.v1 * b.v3 + a.v3 * b.v1,
   a.v2 * b.v2, a.v2 * b.v3 + a.v3 * b.v2, a.v3 * b.v3⟩

private lemma QForm.eval_zero (x0 x1 x2 x3 : ℤ) : QForm.zero.eval x0 x1 x2 x3 = 0 := by
  simp [QForm.zero, QForm.eval]

private lemma QForm.eval_add (a b : QForm) (x0 x1 x2 x3 : ℤ) :
    (a.add b).eval x0 x1 x2 x3 = a.eval x0 x1 x2 x3 + b.eval x0 x1 x2 x3 := by
  simp only [QForm.add, QForm.eval]; ring

private lemma QForm.eval_sub (a b : QForm) (x0 x1 x2 x3 : ℤ) :
    (a.sub b).eval x0 x1 x2 x3 = a.eval x0 x1 x2 x3 - b.eval x0 x1 x2 x3 := by
  simp only [QForm.sub, QForm.eval]; ring

private lemma QForm.eval_scale (k : ℤ) (a : QForm) (x0 x1 x2 x3 : ℤ) :
    (a.scale k).eval x0 x1 x2 x3 = k * a.eval x0 x1 x2 x3 := by
  simp only [QForm.scale, QForm.eval]; ring

private lemma QForm.eval_rank1 (u : LVec) (x0 x1 x2 x3 : ℤ) :
    (QForm.rank1 u).eval x0 x1 x2 x3 = (u.eval x0 x1 x2 x3) ^ 2 := by
  simp only [QForm.rank1, QForm.eval, LVec.eval]; ring

private lemma QForm.eval_prodLin (a b : LVec) (x0 x1 x2 x3 : ℤ) :
    (QForm.prodLin a b).eval x0 x1 x2 x3 = (a.eval x0 x1 x2 x3) * (b.eval x0 x1 x2 x3) := by
  simp only [QForm.prodLin, QForm.eval, LVec.eval]; ring

private def linVec (i : ℕ) : LVec :=
  match i with
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0⟩
  | 3 => ⟨0, 0, 0, 1⟩
  | 4 => ⟨10, -17, -17, -17⟩
  | 5 => ⟨10, 0, -24, -24⟩
  | 6 => ⟨1, 0, 0, -3⟩
  | 7 => ⟨-10, 52, 52, 52⟩
  | 8 => ⟨-1, 3, 6, 9⟩
  | _ => ⟨0, 0, 0, 0⟩

private def linPairIdx (k : ℕ) : ℕ × ℕ :=
  match k with
  | 0 => (0, 1)  | 1 => (0, 2)  | 2 => (0, 3)  | 3 => (0, 4)  | 4 => (0, 5)  | 5 => (0, 6)  | 6 => (0, 7)  | 7 => (0, 8)
  | 8 => (1, 2)  | 9 => (1, 3)  | 10 => (1, 4) | 11 => (1, 5) | 12 => (1, 6) | 13 => (1, 7) | 14 => (1, 8)
  | 15 => (2, 3) | 16 => (2, 4) | 17 => (2, 5) | 18 => (2, 6) | 19 => (2, 7) | 20 => (2, 8)
  | 21 => (3, 4) | 22 => (3, 5) | 23 => (3, 6) | 24 => (3, 7) | 25 => (3, 8)
  | 26 => (4, 5) | 27 => (4, 6) | 28 => (4, 7) | 29 => (4, 8)
  | 30 => (5, 6) | 31 => (5, 7) | 32 => (5, 8)
  | 33 => (6, 7) | 34 => (6, 8)
  | 35 => (7, 8)
  | _ => (9, 9)

private def g1Form : QForm := ⟨1, 0, 0, 0, -3, -6, -6, -6, -12, -9⟩
private def g2Form : QForm := ⟨-1, 0, 0, 0, 9, 18, 18, 18, 36, 27⟩

private def coneForm (k : ℕ) : QForm :=
  if k < 36 then
    let (i, j) := linPairIdx k
    QForm.prodLin (linVec i) (linVec j)
  else if k = 36 then g1Form
  else if k = 37 then g2Form
  else QForm.zero

private lemma linVec_nonneg {a b c d : ℤ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hg1 : 3 * (b ^ 2 + c ^ 2 + d ^ 2) ≤ a ^ 2)
    (hg2 : a ^ 2 ≤ 9 * (b ^ 2 + c ^ 2 + d ^ 2)) (i : ℕ) :
    0 ≤ (linVec i).eval a (b - c) (c - d) d := by
  have hc : 0 ≤ c := by linarith
  have hb : 0 ≤ b := by linarith
  match i with
  | 0 => simp only [linVec, LVec.eval]; linarith
  | 1 => simp only [linVec, LVec.eval]; linarith
  | 2 => simp only [linVec, LVec.eval]; linarith
  | 3 => simp only [linVec, LVec.eval]; linarith
  | 4 =>
    simp only [linVec, LVec.eval]
    have hsq : (17 * b) ^ 2 ≤ (10 * a) ^ 2 := by nlinarith
    nlinarith
  | 5 =>
    simp only [linVec, LVec.eval]
    have hsq : (24 * c) ^ 2 ≤ (10 * a) ^ 2 := by nlinarith
    nlinarith
  | 6 =>
    simp only [linVec, LVec.eval]
    have hsq : (3 * d) ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith
  | 7 =>
    simp only [linVec, LVec.eval]
    have hsq : (10 * a) ^ 2 ≤ (52 * b) ^ 2 := by nlinarith
    nlinarith
  | 8 =>
    simp only [linVec, LVec.eval]
    have hsq : a ^ 2 ≤ (3 * (b + c + d)) ^ 2 := by nlinarith
    nlinarith
  | n + 9 => simp only [linVec, LVec.eval]; linarith

private lemma coneForm_nonneg {a b c d : ℤ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hg1 : 3 * (b ^ 2 + c ^ 2 + d ^ 2) ≤ a ^ 2)
    (hg2 : a ^ 2 ≤ 9 * (b ^ 2 + c ^ 2 + d ^ 2)) (k : ℕ) :
    0 ≤ (coneForm k).eval a (b - c) (c - d) d := by
  unfold coneForm
  split_ifs with h1 h2 h3
  · dsimp only
    rw [QForm.eval_prodLin]
    exact mul_nonneg (linVec_nonneg ha hd hdc hcb hg1 hg2 (linPairIdx k).1)
      (linVec_nonneg ha hd hdc hcb hg1 hg2 (linPairIdx k).2)
  · simp only [g1Form, QForm.eval]; linarith [show a ^ 2 - 3 * (b ^ 2 + c ^ 2 + d ^ 2) =
      1 * a ^ 2 + 0 * a * (b - c) + 0 * a * (c - d) + 0 * a * d +
      -3 * (b - c) ^ 2 + -6 * (b - c) * (c - d) + -6 * (b - c) * d +
      -6 * (c - d) ^ 2 + -12 * (c - d) * d + -9 * d ^ 2 by ring]
  · simp only [g2Form, QForm.eval]; linarith [show 9 * (b ^ 2 + c ^ 2 + d ^ 2) - a ^ 2 =
      -1 * a ^ 2 + 0 * a * (b - c) + 0 * a * (c - d) + 0 * a * d +
      9 * (b - c) ^ 2 + 18 * (b - c) * (c - d) + 18 * (b - c) * d +
      18 * (c - d) ^ 2 + 36 * (c - d) * d + 27 * d ^ 2 by ring]
  · rw [QForm.eval_zero]

private def sumCone : List (ℕ × ℕ) → QForm
  | [] => QForm.zero
  | (k, ck) :: rest => QForm.add (QForm.scale (ck : ℤ) (coneForm k)) (sumCone rest)

private lemma sumCone_nonneg {a b c d : ℤ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hg1 : 3 * (b ^ 2 + c ^ 2 + d ^ 2) ≤ a ^ 2)
    (hg2 : a ^ 2 ≤ 9 * (b ^ 2 + c ^ 2 + d ^ 2)) (cs : List (ℕ × ℕ)) :
    0 ≤ (sumCone cs).eval a (b - c) (c - d) d := by
  induction cs with
  | nil => simp [sumCone, QForm.eval_zero]
  | cons hd_p tl ih =>
    rcases hd_p with ⟨k, ck⟩
    simp only [sumCone, QForm.eval_add, QForm.eval_scale]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg ck) (coneForm_nonneg ha hd hdc hcb hg1 hg2 k)) ih

structure Cert4 where
  K : ℕ
  d0 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ
  u00 : ℤ
  u01 : ℤ
  u02 : ℤ
  u03 : ℤ
  u11 : ℤ
  u12 : ℤ
  u13 : ℤ
  u22 : ℤ
  u23 : ℤ
  u33 : ℤ
  cs : List (ℕ × ℕ)

private def Cert4.rhs (c : Cert4) : QForm :=
  let r0 := QForm.scale (c.d0 : ℤ) (QForm.rank1 ⟨c.u00, c.u01, c.u02, c.u03⟩)
  let r1 := QForm.scale (c.d1 : ℤ) (QForm.rank1 ⟨0, c.u11, c.u12, c.u13⟩)
  let r2 := QForm.scale (c.d2 : ℤ) (QForm.rank1 ⟨0, 0, c.u22, c.u23⟩)
  let r3 := QForm.scale (c.d3 : ℤ) (QForm.rank1 ⟨0, 0, 0, c.u33⟩)
  QForm.add (QForm.add (QForm.add (QForm.add r0 r1) r2) r3) (sumCone c.cs)

private def Cert4.check (F : QForm) (c : Cert4) : Bool :=
  decide (0 < c.K) && decide (QForm.scale (c.K : ℤ) F = c.rhs)

private lemma Cert4.sound {F : QForm} {cert : Cert4} (h : cert.check F = true)
    {a b c d : ℤ}
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hdc : d ≤ c) (hcb : c ≤ b)
    (hg1 : 3 * (b ^ 2 + c ^ 2 + d ^ 2) ≤ a ^ 2)
    (hg2 : a ^ 2 ≤ 9 * (b ^ 2 + c ^ 2 + d ^ 2)) :
    0 ≤ F.eval a (b - c) (c - d) d := by
  simp only [Cert4.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hK, heq⟩ := h
  have hKZ : (0 : ℤ) < (cert.K : ℤ) := by exact_mod_cast hK
  have hmul : (cert.K : ℤ) * F.eval a (b - c) (c - d) d = cert.rhs.eval a (b - c) (c - d) d := by
    rw [← QForm.eval_scale, heq]
  have hrhs : 0 ≤ cert.rhs.eval a (b - c) (c - d) d := by
    simp only [Cert4.rhs, QForm.eval_add, QForm.eval_scale, QForm.eval_rank1]
    have h0 : 0 ≤ (cert.d0 : ℤ) * (LVec.eval ⟨cert.u00, cert.u01, cert.u02, cert.u03⟩ a (b - c) (c - d) d) ^ 2 := by positivity
    have h1 : 0 ≤ (cert.d1 : ℤ) * (LVec.eval ⟨0, cert.u11, cert.u12, cert.u13⟩ a (b - c) (c - d) d) ^ 2 := by positivity
    have h2 : 0 ≤ (cert.d2 : ℤ) * (LVec.eval ⟨0, 0, cert.u22, cert.u23⟩ a (b - c) (c - d) d) ^ 2 := by positivity
    have h3 : 0 ≤ (cert.d3 : ℤ) * (LVec.eval ⟨0, 0, 0, cert.u33⟩ a (b - c) (c - d) d) ^ 2 := by positivity
    have h4 := sumCone_nonneg ha hd hdc hcb hg1 hg2 cert.cs
    linarith
  nlinarith

/-! ### Part 4: Direct QForm quaternion rotation (zero polarize!) -/

private def pickVec (p : ℕ) : LVec :=
  match p with
  | 0 => ⟨0, 1, 1, 1⟩
  | 1 => ⟨0, 0, 1, 1⟩
  | _ => ⟨0, 0, 0, 1⟩

private def pickU (p : ℕ) (b c d : ℤ) : ℤ :=
  match p with
  | 0 => b
  | 1 => c
  | _ => d

private lemma pickVec_eval (p : ℕ) (a b c d : ℤ) :
    (pickVec p).eval a (b - c) (c - d) d = pickU p b c d := by
  match p with
  | 0 => simp only [pickVec, pickU, LVec.eval]; ring
  | 1 => simp only [pickVec, pickU, LVec.eval]; ring
  | n + 2 => simp only [pickVec, pickU, LVec.eval]; ring

private def qrotRaw (vx vy vz a u0 u1 u2 : ℤ) : ℤ × ℤ × ℤ :=
  let u2n := u0 ^ 2 + u1 ^ 2 + u2 ^ 2
  let dot := u0 * vx + u1 * vy + u2 * vz
  let cx := u1 * vz - u2 * vy
  let cy := u2 * vx - u0 * vz
  let cz := u0 * vy - u1 * vx
  let s0 := a ^ 2 - u2n
  (s0 * vx + 2 * dot * u0 + 2 * a * cx,
   s0 * vy + 2 * dot * u1 + 2 * a * cy,
   s0 * vz + 2 * dot * u2 + 2 * a * cz)

private lemma qrotRaw_norm (vx vy vz a u0 u1 u2 : ℤ) :
    let (w1, w2, w3) := qrotRaw vx vy vz a u0 u1 u2
    w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = (vx ^ 2 + vy ^ 2 + vz ^ 2) * (a ^ 2 + u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ^ 2 := by
  dsimp only [qrotRaw]
  ring

private def isPerm3 (p0 p1 p2 : ℕ) : Bool :=
  (p0 == 0 && p1 == 1 && p2 == 2) || (p0 == 0 && p1 == 2 && p2 == 1) ||
  (p0 == 1 && p1 == 0 && p2 == 2) || (p0 == 1 && p1 == 2 && p2 == 0) ||
  (p0 == 2 && p1 == 0 && p2 == 1) || (p0 == 2 && p1 == 1 && p2 == 0)

private lemma pickU_sq_sum {p0 p1 p2 : ℕ} {su0 su1 su2 : ℤ}
    (hp : isPerm3 p0 p1 p2 = true) (hsu : su0 ^ 2 = 1 ∧ su1 ^ 2 = 1 ∧ su2 ^ 2 = 1) (b c d : ℤ) :
    (su0 * pickU p0 b c d) ^ 2 + (su1 * pickU p1 b c d) ^ 2 + (su2 * pickU p2 b c d) ^ 2 =
      b ^ 2 + c ^ 2 + d ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := hsu
  have hmul : ∀ (s x : ℤ), s ^ 2 = 1 → (s * x) ^ 2 = x ^ 2 := by
    intro s x hs; rw [mul_pow, hs, one_mul]
  rw [hmul su0 _ h0, hmul su1 _ h1, hmul su2 _ h2]
  simp only [isPerm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with (((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) <;>
    simp only [pickU] <;> ring

private def pvForm : QForm :=
  QForm.add (QForm.add (QForm.add (QForm.rank1 ⟨1, 0, 0, 0⟩) (QForm.rank1 ⟨0, 1, 1, 1⟩))
    (QForm.rank1 ⟨0, 0, 1, 1⟩)) (QForm.rank1 ⟨0, 0, 0, 1⟩)

private lemma pvForm_eval (a b c d : ℤ) :
    pvForm.eval a (b - c) (c - d) d = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  simp only [pvForm, QForm.eval_add, QForm.eval_rank1, LVec.eval]
  ring

private def qrotCoordForm (vx vy vz : ℤ) (p0 p1 p2 : ℕ) (su0 su1 su2 : ℤ) (idx : ℕ) : QForm :=
  let aV : LVec := ⟨1, 0, 0, 0⟩
  let u0V := (pickVec p0).scale su0
  let u1V := (pickVec p1).scale su1
  let u2V := (pickVec p2).scale su2
  let s0F := QForm.sub (QForm.rank1 aV) (QForm.add (QForm.add (QForm.rank1 u0V) (QForm.rank1 u1V)) (QForm.rank1 u2V))
  let dotV := LVec.add (LVec.add (u0V.scale vx) (u1V.scale vy)) (u2V.scale vz)
  match idx with
  | 0 =>
    let cxV := LVec.sub (u1V.scale vz) (u2V.scale vy)
    QForm.add (QForm.add (s0F.scale vx) ((QForm.prodLin dotV u0V).scale 2)) ((QForm.prodLin aV cxV).scale 2)
  | 1 =>
    let cyV := LVec.sub (u2V.scale vx) (u0V.scale vz)
    QForm.add (QForm.add (s0F.scale vy) ((QForm.prodLin dotV u1V).scale 2)) ((QForm.prodLin aV cyV).scale 2)
  | _ =>
    let czV := LVec.sub (u0V.scale vy) (u1V.scale vx)
    QForm.add (QForm.add (s0F.scale vz) ((QForm.prodLin dotV u2V).scale 2)) ((QForm.prodLin aV czV).scale 2)

private lemma qrotCoordForm_eval (vx vy vz : ℤ) (p0 p1 p2 : ℕ) (su0 su1 su2 : ℤ) (idx : ℕ) (a b c d : ℤ) :
    (qrotCoordForm vx vy vz p0 p1 p2 su0 su1 su2 idx).eval a (b - c) (c - d) d =
      let w := qrotRaw vx vy vz a (su0 * pickU p0 b c d) (su1 * pickU p1 b c d) (su2 * pickU p2 b c d)
      match idx with | 0 => w.1 | 1 => w.2.1 | _ => w.2.2 := by
  have ha : (LVec.eval ⟨1, 0, 0, 0⟩ a (b - c) (c - d) d) = a := by simp [LVec.eval]
  cases idx with
  | zero =>
    simp only [qrotCoordForm, qrotRaw, QForm.eval_add, QForm.eval_sub, QForm.eval_scale,
      QForm.eval_rank1, QForm.eval_prodLin, LVec.eval_add, LVec.eval_sub, LVec.eval_scale,
      ha, pickVec_eval]
    ring
  | succ idx' =>
    cases idx' with
    | zero =>
      simp only [qrotCoordForm, qrotRaw, QForm.eval_add, QForm.eval_sub, QForm.eval_scale,
        QForm.eval_rank1, QForm.eval_prodLin, LVec.eval_add, LVec.eval_sub, LVec.eval_scale,
        ha, pickVec_eval]
      ring
    | succ _ =>
      simp only [qrotCoordForm, qrotRaw, QForm.eval_add, QForm.eval_sub, QForm.eval_scale,
        QForm.eval_rank1, QForm.eval_prodLin, LVec.eval_add, LVec.eval_sub, LVec.eval_scale,
        ha, pickVec_eval]
      ring

private def pairForm (vx vy vz : ℤ) (p0 p1 p2 : ℕ) (su0 su1 su2 Rm : ℤ)
    (i1 i2 : ℕ) (sgn pm : ℤ) : QForm :=
  let w1F := qrotCoordForm vx vy vz p0 p1 p2 su0 su1 su2 i1
  let w2F := qrotCoordForm vx vy vz p0 p1 p2 su0 su1 su2 i2
  QForm.add (pvForm.scale Rm) ((QForm.sub w1F (w2F.scale sgn)).scale (pm * 1000))

private lemma pairForm_eval (vx vy vz : ℤ) (p0 p1 p2 : ℕ) (su0 su1 su2 Rm : ℤ)
    (i1 i2 : ℕ) (sgn pm : ℤ) (a b c d : ℤ) :
    (pairForm vx vy vz p0 p1 p2 su0 su1 su2 Rm i1 i2 sgn pm).eval a (b - c) (c - d) d =
      let w := qrotRaw vx vy vz a (su0 * pickU p0 b c d) (su1 * pickU p1 b c d) (su2 * pickU p2 b c d)
      let wi := match i1 with | 0 => w.1 | 1 => w.2.1 | _ => w.2.2
      let wj := match i2 with | 0 => w.1 | 1 => w.2.1 | _ => w.2.2
      Rm * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) + pm * 1000 * (wi - sgn * wj) := by
  simp only [pairForm, QForm.eval_add, QForm.eval_sub, QForm.eval_scale, pvForm_eval, qrotCoordForm_eval]

structure MCfg where
  m : ℕ
  vx : ℤ
  vy : ℤ
  vz : ℤ
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  su0 : ℤ
  su1 : ℤ
  su2 : ℤ
  s12 : ℤ
  s13 : ℤ
  s23 : ℤ
  Rm : ℤ
  c12p : Cert4
  c12m : Cert4
  c13p : Cert4
  c13m : Cert4
  c23p : Cert4
  c23m : Cert4

private def isSign (s : ℤ) : Bool := decide (s = 1 ∨ s = -1)

private def MCfg.checkAlg (cfg : MCfg) : Bool :=
  decide (cfg.vx * cfg.vx + cfg.vy * cfg.vy + cfg.vz * cfg.vz = (cfg.m : ℤ)) &&
  isPerm3 cfg.p0 cfg.p1 cfg.p2 &&
  isSign cfg.su0 && isSign cfg.su1 && isSign cfg.su2 &&
  isSign cfg.s12 && isSign cfg.s13 && isSign cfg.s23 &&
  decide (0 ≤ cfg.Rm) &&
  decide (148 * cfg.Rm * cfg.Rm ≤ 81 * (cfg.m : ℤ) * 1000000) &&
  cfg.c12p.check (pairForm cfg.vx cfg.vy cfg.vz cfg.p0 cfg.p1 cfg.p2 cfg.su0 cfg.su1 cfg.su2 cfg.Rm 0 1 cfg.s12 1) &&
  cfg.c12m.check (pairForm cfg.vx cfg.vy cfg.vz cfg.p0 cfg.p1 cfg.p2 cfg.su0 cfg.su1 cfg.su2 cfg.Rm 0 1 cfg.s12 (-1)) &&
  cfg.c13p.check (pairForm cfg.vx cfg.vy cfg.vz cfg.p0 cfg.p1 cfg.p2 cfg.su0 cfg.su1 cfg.su2 cfg.Rm 0 2 cfg.s13 1) &&
  cfg.c13m.check (pairForm cfg.vx cfg.vy cfg.vz cfg.p0 cfg.p1 cfg.p2 cfg.su0 cfg.su1 cfg.su2 cfg.Rm 0 2 cfg.s13 (-1)) &&
  cfg.c23p.check (pairForm cfg.vx cfg.vy cfg.vz cfg.p0 cfg.p1 cfg.p2 cfg.su0 cfg.su1 cfg.su2 cfg.Rm 1 2 cfg.s23 1) &&
  cfg.c23m.check (pairForm cfg.vx cfg.vy cfg.vz cfg.p0 cfg.p1 cfg.p2 cfg.su0 cfg.su1 cfg.su2 cfg.Rm 1 2 cfg.s23 (-1))

private lemma MCfg.sound_of_good_a {cfg : MCfg} (hcfg : cfg.checkAlg = true) {p a : ℕ}
    (hlo : 75 * p ≤ 100 * a ^ 2) (hhi : 100 * a ^ 2 ≤ 90 * p)
    (h0 : (p - a ^ 2) % 8 ≠ 0) (h4 : (p - a ^ 2) % 8 ≠ 4) (h7 : (p - a ^ 2) % 8 ≠ 7) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ cfg.m * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      148 * (x - z) ^ 2 ≤ 81 * (cfg.m * p ^ 2) := by
  simp only [MCfg.checkAlg, isSign, Bool.and_eq_true, decide_eq_true_eq] at hcfg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hperm⟩, hsu0⟩, hsu1⟩, hsu2⟩, hs12⟩, hs13⟩, hs23⟩, hRm0⟩, hRmSq⟩,
    h12p⟩, h12m⟩, h13p⟩, h13m⟩, h23p⟩, h23m⟩ := hcfg
  have hv_sq : cfg.vx ^ 2 + cfg.vy ^ 2 + cfg.vz ^ 2 = (cfg.m : ℤ) := by nlinarith
  have hRmSq' : 148 * cfg.Rm ^ 2 ≤ 81 * (cfg.m : ℤ) * 1000000 := by nlinarith
  have hap : a ^ 2 ≤ p := by omega
  obtain ⟨b, c, d, hdc, hcb, hbcd⟩ := exists_sorted_three_squares h0 h4 h7
  have hpZ : (a : ℤ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) := by
    have hnat : a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2) = p := by omega
    zify at hnat; linarith
  have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
  have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hdcZ : (d : ℤ) ≤ c := by exact_mod_cast hdc
  have hcbZ : (c : ℤ) ≤ b := by exact_mod_cast hcb
  have hg1 : 3 * ((b : ℤ) ^ 2 + c ^ 2 + d ^ 2) ≤ (a : ℤ) ^ 2 := by
    have : 75 * (p : ℤ) ≤ 100 * (a : ℤ) ^ 2 := by exact_mod_cast hlo
    linarith
  have hg2 : (a : ℤ) ^ 2 ≤ 9 * ((b : ℤ) ^ 2 + c ^ 2 + d ^ 2) := by
    have : 100 * (a : ℤ) ^ 2 ≤ 90 * (p : ℤ) := by exact_mod_cast hhi
    linarith
  have hsu_sq : cfg.su0 ^ 2 = 1 ∧ cfg.su1 ^ 2 = 1 ∧ cfg.su2 ^ 2 = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · rcases hsu0 with h | h <;> simp [h]
    · rcases hsu1 with h | h <;> simp [h]
    · rcases hsu2 with h | h <;> simp [h]
  set w := qrotRaw cfg.vx cfg.vy cfg.vz a
      (cfg.su0 * pickU cfg.p0 b c d) (cfg.su1 * pickU cfg.p1 b c d) (cfg.su2 * pickU cfg.p2 b c d)
  have hnorm : w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 = ((cfg.m * p ^ 2 : ℕ) : ℤ) := by
    have hraw := qrotRaw_norm cfg.vx cfg.vy cfg.vz a
      (cfg.su0 * pickU cfg.p0 b c d) (cfg.su1 * pickU cfg.p1 b c d) (cfg.su2 * pickU cfg.p2 b c d)
    have hsq := pickU_sq_sum hperm hsu_sq b c d
    dsimp only [w] at hraw ⊢
    push_cast
    rw [hraw, hv_sq, show (a : ℤ) ^ 2 + (cfg.su0 * pickU cfg.p0 b c d) ^ 2 +
      (cfg.su1 * pickU cfg.p1 b c d) ^ 2 + (cfg.su2 * pickU cfg.p2 b c d) ^ 2 = (p : ℤ) by linarith]
  have hbound_aux (D : ℤ) (hp1 : 0 ≤ cfg.Rm * (p : ℤ) + 1 * 1000 * D)
      (hm1 : 0 ≤ cfg.Rm * (p : ℤ) + (-1) * 1000 * D) :
      148 * D ^ 2 ≤ 81 * ((cfg.m * p ^ 2 : ℕ) : ℤ) := by
    have hp1' : 0 ≤ cfg.Rm * (p : ℤ) + 1000 * D := by linarith only [hp1]
    have hm1' : 0 ≤ cfg.Rm * (p : ℤ) - 1000 * D := by linarith only [hm1]
    have hdiff_sq : (1000 * D) ^ 2 ≤ (cfg.Rm * (p : ℤ)) ^ 2 := by
      have hprod := mul_nonneg hp1' hm1'
      linarith only [hprod]
    have hmul := mul_le_mul_of_nonneg_right hRmSq' (sq_nonneg (p : ℤ))
    push_cast
    linarith only [hdiff_sq, hmul]
  refine spread_of_int_triple hs12 hs13 hs23 hnorm ?_ ?_ ?_
  · have hp1 := cfg.c12p.sound h12p ha0 hd0 hdcZ hcbZ hg1 hg2
    have hm1 := cfg.c12m.sound h12m ha0 hd0 hdcZ hcbZ hg1 hg2
    rw [pairForm_eval] at hp1 hm1; dsimp only at hp1 hm1; rw [hpZ] at hp1 hm1
    exact hbound_aux _ hp1 hm1
  · have hp1 := cfg.c13p.sound h13p ha0 hd0 hdcZ hcbZ hg1 hg2
    have hm1 := cfg.c13m.sound h13m ha0 hd0 hdcZ hcbZ hg1 hg2
    rw [pairForm_eval] at hp1 hm1; dsimp only at hp1 hm1; rw [hpZ] at hp1 hm1
    exact hbound_aux _ hp1 hm1
  · have hp1 := cfg.c23p.sound h23p ha0 hd0 hdcZ hcbZ hg1 hg2
    have hm1 := cfg.c23m.sound h23m ha0 hd0 hdcZ hcbZ hg1 hg2
    rw [pairForm_eval] at hp1 hm1; dsimp only at hp1 hm1; rw [hpZ] at hp1 hm1
    exact hbound_aux _ hp1 hm1

/-! ### Part 5: Zero-sqrt running-index finite checkers and tables -/

private def smallPrimes25 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def smallPrimes127 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127]

private def noDivBelow (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (decide (n ≤ d) || decide (n % d ≠ 0)) && noDivBelow n ds

private lemma noDivBelow_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ ds : List ℕ, (∀ d ∈ ds, 2 ≤ d) → noDivBelow p ds = true := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons d tl ih =>
    intro h2
    simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, ih (fun x hx => h2 x (List.mem_cons_of_mem d hx))⟩
    by_cases hle : p ≤ d
    · exact Or.inl hle
    · refine Or.inr ?_
      intro hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := h2 d (List.mem_cons_self ..)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def okA (p a lmin lmax lden : ℕ) : Bool :=
  let a2 := a * a
  decide (lmin * p ≤ lden * a2) && decide (lden * a2 ≤ lmax * p) &&
    decide ((p - a2) % 8 ≠ 0) && decide ((p - a2) % 8 ≠ 4) && decide ((p - a2) % 8 ≠ 7)

private lemma okA_sound {p a lmin lmax lden : ℕ} (h : okA p a lmin lmax lden = true) :
    lmin * p ≤ lden * a ^ 2 ∧ lden * a ^ 2 ≤ lmax * p ∧
      (p - a ^ 2) % 8 ≠ 0 ∧ (p - a ^ 2) % 8 ≠ 4 ∧ (p - a ^ 2) % 8 ≠ 7 := by
  simp only [okA, Bool.and_eq_true, decide_eq_true_eq] at h
  have hsq : a * a = a ^ 2 := (sq a).symm
  rw [hsq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private def validWit (m p x y z : ℕ) : Bool :=
  let mp2 := m * (p * p)
  decide (z ≤ y) && decide (y ≤ x) && decide (mp2 = x * x + y * y + z * z) &&
    decide (148 * ((x - z) * (x - z)) ≤ 81 * mp2)

private lemma validWit_sound {m p x y z : ℕ} (h : validWit m p x y z = true) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ m * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      148 * (x - z) ^ 2 ≤ 81 * (m * p ^ 2) := by
  simp only [validWit, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨x, y, z, h.1.1.1, h.1.1.2, ?_, ?_⟩
  · simpa [sq] using h.1.2
  · simpa [sq] using h.2

private def scanRange (m lmin lmax lden : ℕ) (smallPs : List ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | 0, _, _, _ => true
  | k + 1, p, a, ws =>
    let a1 := if lden * (a * a) < lmin * p then a + 1 else a
    let a2 := if lden * (a1 * a1) < lmin * p then a1 + 1 else a1
    if decide (m * (p * p) ≤ 1258) || !noDivBelow p smallPs ||
        okA p a2 lmin lmax lden || okA p (a2 + 1) lmin lmax lden then
      scanRange m lmin lmax lden smallPs k (p + 2) a2 ws
    else
      match ws with
      | [] => false
      | (pw, x, y, z) :: rest =>
        decide (pw = p) && validWit m p x y z &&
          scanRange m lmin lmax lden smallPs k (p + 2) a2 rest

private lemma scanRange_sound (m lmin lmax lden : ℕ) (smallPs : List ℕ) :
    ∀ (k p0 a0 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ)),
      scanRange m lmin lmax lden smallPs k p0 a0 ws = true →
      ∀ i < k,
        1258 < m * (p0 + 2 * i) ^ 2 → noDivBelow (p0 + 2 * i) smallPs = true →
        (∃ a : ℕ, lmin * (p0 + 2 * i) ≤ lden * a ^ 2 ∧ lden * a ^ 2 ≤ lmax * (p0 + 2 * i) ∧
          ((p0 + 2 * i) - a ^ 2) % 8 ≠ 0 ∧ ((p0 + 2 * i) - a ^ 2) % 8 ≠ 4 ∧ ((p0 + 2 * i) - a ^ 2) % 8 ≠ 7) ∨
        (∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ m * (p0 + 2 * i) ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
          148 * (x - z) ^ 2 ≤ 81 * (m * (p0 + 2 * i) ^ 2)) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ i hi; omega
  | succ k ih =>
    intro p0 a0 ws hscan i hi hbig hnd
    dsimp only [scanRange] at hscan
    set a1 := if lden * (a0 * a0) < lmin * p0 then a0 + 1 else a0
    set a2 := if lden * (a1 * a1) < lmin * p0 then a1 + 1 else a1
    split_ifs at hscan with hskip
    · cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero] at hbig hnd ⊢
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hskip
        rcases hskip with ((h1 | h2) | h3) | h4
        · have : m * p0 ^ 2 ≤ 1258 := by simpa [sq] using h1
          omega
        · rw [h2] at hnd; cases hnd
        · exact Or.inl ⟨a2, okA_sound h3⟩
        · exact Or.inl ⟨a2 + 1, okA_sound h4⟩
      | succ j =>
        have heq : p0 + 2 * (j + 1) = (p0 + 2) + 2 * j := by omega
        rw [heq] at hbig hnd ⊢
        exact ih (p0 + 2) a2 ws hscan j (by omega) hbig hnd
    · cases ws with
      | nil => cases hscan
      | cons hd tl =>
        rcases hd with ⟨pw, x, y, z⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hscan
        obtain ⟨⟨hpw, hvw⟩, hrest⟩ := hscan
        cases i with
        | zero =>
          simp only [Nat.mul_zero, Nat.add_zero]
          exact Or.inr (validWit_sound hvw)
        | succ j =>
          have heq : p0 + 2 * (j + 1) = (p0 + 2) + 2 * j := by omega
          rw [heq] at hbig hnd ⊢
          exact ih (p0 + 2) a2 tl hrest j (by omega) hbig hnd

private lemma smallPrimes25_ge2 : ∀ d ∈ smallPrimes25, 2 ≤ d := by decide

private lemma smallPrimes127_ge2 : ∀ d ∈ smallPrimes127, 2 ≤ d := by decide

/-! ### Part 6: Algebraic certificates and finite witness tables -/

private def cfg_5 : MCfg :=
  ⟨5, 2, 1, 0, 0, 2, 1, 1, -1, 1, 1, 1, 1, 1654,
    ⟨5848109490132068758104, 550876930117941669, 15227219451, 5308, 5971620673998485318587940, 5308, -2607, -6000, -6000, 36177119, 20319700, 22432284, 30454438902, 16245048163, 1, [(0, 16427339557780981141514136), (8, 7725352636464462829455384), (9, 13550069688636003312526968), (14, 1181318117006677889137008), (15, 14982856513718360158262448)]⟩,
    ⟨7581925795855784, 3603576899171, 115340297, 263, 3232087202101405645, 1052, -978, 1780, 3021, 62486, 108246, 277463, 230680594, -9146219, 1, [(1, 19523458924328643800), (2, 12548087192141322520), (3, 212293922283961952), (7, 614135989464318504), (8, 15815897210155165424), (9, 8120242527361544664), (10, 265367402854952440), (17, 181966219100538816), (18, 3138917279484294576), (27, 7581925795855784), (28, 7581925795855784), (29, 30327703183423136), (36, 447333621955491256)]⟩,
    ⟨674929269676076960, 126296644774715, 6875099104, 501, 130876841663975739120, 2672, -1264, -1570, -3877, 587845, 265806, 35986, 429693694, -506172981, 1, [(3, 33746463483803848000), (4, 65468139158579465120), (5, 528469618156368259680), (14, 48594907416677541120), (15, 933427179962014435680), (17, 18898019550930154880), (21, 14173514663197616160), (22, 14848443932873693120), (23, 171432034497723547840), (32, 2699717078704307840), (34, 14848443932873693120), (36, 85716017248861773920)]⟩,
    ⟨696656929748360, 2488060463387, 420513877, 80, 701212371098976800, 280, -329, 32, -837, 41417, 119764, 102661, 60073411, 157807574, 1, [(2, 3107089906677685600), (7, 296775852072801360), (8, 648587601595723160), (9, 1214969685481139840), (15, 921677118057080280), (28, 1393313859496720)]⟩,
    ⟨146007956037463243440, 16790243334574890, 1639603190, 1087, 12085656068995745917233, 4348, -3275, -206, -3019, 10240431, 3616826, -11039445, 6558412760, 693344991, 1, [(1, 147030011729725486144080), (3, 6132334153573456224480), (5, 34457877624841325451840), (8, 143233804872751441814640), (10, 3066167076786728112240), (12, 43072347031051656814800), (15, 91839004347564380123760), (21, 4380238681123897303200), (28, 146007956037463243440), (29, 730039780187316217200), (31, 146007956037463243440), (34, 1898103428487022164720), (36, 12702692175259302179280)]⟩,
    ⟨220562396382139368, 1349005482459568, 483977324, 1635, 959357685085417899705, 327, 220, -500, -268, 1393666, 1659454, 1685231, 483977324, 356350363, 1, [(2, 677567681685932138496), (8, 531114250488191598144), (9, 1240884042045916084368), (10, 24702988394799609216), (15, 914672257796731959096)]⟩⟩

private def cfg_10 : MCfg :=
  ⟨10, 3, 1, 0, 2, 0, 1, 1, -1, 1, 1, 1, 1, 2339,
    ⟨905301305790788720, 165927658685995, 30427805, 1364, 1213172793715212108636, 2728, 787, -3939, -3388, 5453159, 2930857, 15417028, 304278050, -155294289, 1, [(2, 659964651921484976880), (3, 110446759306476223840), (4, 141227003703363040320), (8, 1902038043466447100720), (10, 93246034496451238160), (16, 61560488793773632960), (17, 52507475735865745760), (24, 4526506528953943600), (27, 6337109140535521040), (29, 7242410446326309760), (36, 185586767687111687600)]⟩,
    ⟨85050361599169680, 28125119576445, 129409067, 70, 18969366015034231818, 1512, -1251, 2271, 1925, 1956015, 2143005, 1520519, 1552908804, 248315243, 1, [(1, 274457516880520557360), (2, 197486939633271996960), (7, 35466000786853756560), (8, 153175701240104593680), (9, 103761441150987009600), (15, 332887115299150127520)]⟩,
    ⟨56503681007497399344, 7562055809354577, 1348089079, 7472, 4046290885699881264624, 3736, -4013, -4947, -6250, 5609463, 8518873, -2594266, 2696178158, -998966105, 1, [(3, 13617387122806873241904), (4, 4350783437577299749488), (5, 15255993872024297822880), (10, 3277213498434849161952), (16, 1356088344179937584256), (17, 1808117792239916779008), (18, 30059958295988616451008), (21, 2768680369367372567856), (22, 2260147240299895973760), (23, 9323107366237070891760), (28, 113007362014994798688), (32, 282518405037486996720), (36, 15312497553031795222224)]⟩,
    ⟨5368308829832364528, 2083970819034303, 3821596465, 11592, 37542798499933961509016, 1288, 347, 802, 1257, 2726571, 2179794, 2663417, 1528638586, 1247462047, 1, [(6, 424096397556756797712), (7, 2764679047363667731920), (15, 43332988874406846470016)]⟩,
    ⟨5866683789466080, 2263381091615, 1883534889, 64, 897320857369827240, 2592, -2538, -1276, -1331, 64890, 92476, 37307, 627844963, 128354546, 1, [(1, 19530190335132580320), (3, 369601078736363040), (8, 19489123548606317760), (9, 5913617259781808640), (21, 363734394946896960), (23, 3080008989469692000), (34, 287467505683837920), (36, 973869509051369280)]⟩,
    ⟨1559157895574356435176, 1164419638218339384, 79551336269, 1339, 9868504577690791589634168, 1339, 1632, -865, 1150, 7318668, 1906145, 3000316, 79551336269, 100538130400, 1, [(0, 1163131790098469900641296), (8, 9864792005298953165358552), (9, 5390008845000550196403432), (10, 310272421219296930600024), (15, 10075278321201491284107312), (16, 145001684288415148471368), (17, 124732631645948514814080), (24, 46774736867230693055280)]⟩⟩

private def cfg_13 : MCfg :=
  ⟨13, 3, 2, 0, 0, 2, 1, 1, -1, 1, 1, 1, 1, 2667,
    ⟨396445635890896222404, 43719192312626403, 906545713, 489672, 1004080568300769815252648, 4534, -4615, -6640, -7166, 48226131, 38880756, 29974180, 906545713, 516007575, 1, [(0, 1829596609636486066394460), (4, 55502389024725471136560), (9, 1359412085469883146623316), (15, 1462091505165625268225952), (23, 208530404478611412984504)]⟩,
    ⟨235419239872376952, 40394516107134, 271189678, 4371, 218704057523371895615, 2914, -1534, 4209, 6489, 297906, -216045, 412282, 271189678, -187138787, 1, [(1, 742276863317604529656), (2, 355483052207289197520), (3, 13654315912597863216), (7, 40021270778304081840), (8, 658703033162910711696), (9, 252840263622932846448), (10, 14831412111959747976), (16, 6827157956298931608), (17, 8475092635405570272), (18, 135130643686744370448), (23, 18127281470173025304), (28, 470838479744753904)]⟩,
    ⟨175877920384838050540, 21292726438842379, 17058770345, 826, 12548051078112220085870, 4130, -4805, -4842, -7280, 6240991, 1439414, -2749614, 6823508138, 135839325, 1, [(4, 33944438634273743754220), (5, 275248945402271549095100), (8, 255022984558015173283000), (15, 117134694976302141659640), (22, 6331605133854169819440), (23, 67361243507392973356820), (31, 175877920384838050540), (32, 1055267522309028303240), (34, 6155727213469331768900), (36, 53115131956221091263080)]⟩,
    ⟨143300724694620740, 54198458659085, 35491495, 15864, 448824232318428027936, 1322, -152, 834, -1457, 3054166, 7095102, 7034017, 106474485, 176889526, 1, [(1, 133556275415386529680), (2, 1023310475044286704340), (7, 99450702938066793560), (9, 548698474855702813460), (28, 429902174083862220)]⟩,
    ⟨1477040602388764889580, 102714923670985041, 3474319719, 14380, 1672604387149275635223920, 7190, -5411, -866, -5071, 29564039, 2468124, -31264261, 3474319719, -129544520, 1, [(1, 1853685955997899936422900), (3, 138841816624543899620520), (5, 502193804812180062457200), (8, 2132846629849376500553520), (10, 64989786505105655141520), (12, 667622352279721730090160), (16, 47265299276440476466560), (17, 44311218071662946687400), (18, 218602009153537203657840), (21, 70897948914660714699840), (22, 19201527831053943564540), (23, 162474466262764137853800), (28, 2954081204777529779160), (29, 13293365421498884006220), (33, 7385203011943824447900), (34, 26586730842997768012440), (36, 221556090358314733437000)]⟩,
    ⟨8456337094433470890, 10350473799796170, 1939696709, 5719, 46865866518600052755030, 817, 360, -1390, -642, 5336130, 6741463, 7011403, 1939696709, 1001442989, 1, [(0, 11077801593707846865900), (2, 38087342273328352888560), (6, 126845056416502063350), (8, 17580724819327185980310), (9, 57156382421275829745510), (10, 1006304114237583035910), (15, 52192512546843382333080)]⟩⟩

private def cfg_25 : MCfg :=
  ⟨25, 4, 3, 0, 0, 2, 1, 1, -1, 1, 1, 1, 1, 3698,
    ⟨14697824231210667438920, 812393556887611510, 5779633346, 31661, 1270479884979382943574875, 9046, -6377, -14000, -14000, 140561435, 91949564, 60234288, 11559266692, -24776218511, 1, [(0, 99636550463377114568438680), (9, 63200644194205869987356000), (14, 5908525340946688310445840), (15, 89700821283078703379728760), (36, 2572119240461866801811000)]⟩,
    ⟨110090812148304821416, 9630057045862913, 6675472771, 1429, 108228245990714159092183, 5716, -2950, 6440, 10039, 2885206, 1676654, 8325581, 13350945542, -4695417907, 1, [(1, 461060321277100592090208), (2, 197833189430503764084552), (8, 415372634235554091202568), (9, 143558419041389487126464), (10, 9687991469050824284608), (17, 5614631419563545892216), (18, 87191923221457418561472), (23, 10348536341940653213104), (28, 330272436444914464248), (36, 15412713700762674998240)]⟩,
    ⟨13032677396365655728, 1086780970344034, 231364973, 47968, 481748134651026293529, 5996, -7028, -8476, -11319, 18789032, 6879144, -5769901, 231364973, -18414971, 1, [(4, 2645633511462228112784), (5, 25335524858534834735232), (12, 3883737864116965406944), (23, 6060194989310029913520), (31, 13032677396365655728), (32, 91228741774559590096), (36, 11677278947143627532288)]⟩,
    ⟨171035657260040160, 39591587328713, 102654247, 480, 186413724583828082880, 2160, 294, 3348, -1493, 2314074, 5044428, 5462717, 615925482, 1592090095, 1, [(2, 1692397828588097383200), (7, 167957015429359437120), (9, 940183007958440759520), (15, 272972908987024095360), (28, 684142629040160640)]⟩,
    ⟨9063713784128665313064, 455554572985960259, 8742312901, 13264, 7058440657371451167142016, 9948, -7999, 206, -6895, 52109159, 15007958, -52516885, 26226938703, 34238641870, 1, [(3, 1368620781403428462272664), (5, 4731258595315163293419408), (8, 27934365882684546494863248), (10, 616332537320749241288352), (12, 6208643942128135739448840), (17, 480376830558819261592392), (21, 598205109752491910662224), (23, 1332365926266913801020408), (28, 27191141352385995939192), (29, 117828279193672649069832), (31, 9063713784128665313064), (36, 2012144460076563699500208)]⟩,
    ⟨5357434343906072813448, 986272890998908839, 20353891969, 5432, 36765652975441695657455376, 2716, -549, -5432, -3765, 48456231, 61316416, 60887179, 40707783938, 23021061701, 1, [(0, 9520160829121091389497096), (2, 33928631699957159127566184), (6, 353590666697800805687568), (9, 45511404751482088550240760), (10, 717896202083413757002032), (15, 37469895801279073257255312)]⟩⟩

private def cfg_37 : MCfg :=
  ⟨37, 6, 1, 0, 1, 0, 2, 1, 1, 1, 1, -1, -1, 4500,
    ⟨41230353160346476412496, 1256410079240202231, 24030470929, 1172, 12953477837001726194281596, 16408, -4653, -5534, -15146, 52284039, -53085430, -56445498, 336426593006, 45685319283, 1, [(1, 104601405967799010658502352), (3, 1525523066932819627262352), (4, 1030758829008661910312400), (5, 41890038810912020035095936), (10, 2432590836460442108337264), (11, 4081804962874301164837104), (12, 22017008587625018404272864), (15, 158077174016768390565509664), (16, 1690444479574205532912336), (21, 1896596245375937914974816), (22, 824607063206929528249920), (23, 17770282212109331333785776), (28, 123691059481039429237488), (29, 412303531603464764124960), (31, 41230353160346476412496), (34, 1484292713772473150849856), (36, 8081149219427909376849216)]⟩,
    ⟨315216639190003920, 3136483972039840, 3840968877, 67, 843943773704647803280, 201, -762, -1095, -655, 612440, 365701, 1022585, 3840968877, 6127660225, 1, [(2, 3162568540993309329360), (6, 10402149093270129360), (7, 139956187800361740480), (8, 2721265246127303841360), (9, 1734006732184211563920), (23, 275814559291253430000), (37, 40347729816320501760)]⟩,
    ⟨13970713734468429750, 9735689013566850, 4274151975, 287, 158985933012835480725103, 2870, -1742, -477, -977, 2277806, 2184001, 2748001, 21370759875, 21098453716, 1, [(3, 6650059737606972561000), (10, 4275038402747339503500), (15, 183756797749463256501750)]⟩,
    ⟨7721509877570430288, 17873865457338959, 4549725601, 54, 17753459617211647603770, 216, 209, 627, 690, 3928559, 2530725, 2058990, 18198902404, -11677782281, 1, [(0, 35580717515844542767104), (2, 4161893824010461925232), (6, 980631754451444646576), (7, 2262402394128136074384), (8, 31403380672078939981296), (9, 29866800206442424353984), (14, 3358856796743137175280), (18, 5721638819279688843408), (21, 262531335837394629792), (22, 501898142042077968720), (34, 347467944490669362960)]⟩,
    ⟨2083767675745679584, 129619785751784, 209061473, 8038, 13663241007767199036993, 8038, -9926, -7926, -12029, 1240016, 12612856, 15736703, 836245892, 1153713339, 1, [(2, 30297982005342181151360), (3, 254219656440972909248), (8, 24255055745679710357760), (9, 16245052800113318036864), (23, 3256928877190497189792), (36, 543863363369622371424)]⟩,
    ⟨3069592755761735268, 383507340799817, 6712458051, 2668, 2455632330717968978016, 4002, 5079, 2257, -2632, 857005, -9443, 363198, 2237486017, -34872328, 1, [(0, 13546112831176537737684), (1, 10688321975562362203176), (4, 76739818894043381700), (5, 4770147142453736606472), (9, 12057360344632096132704), (16, 251706605972462291976), (23, 1801850947632138602316), (29, 33765520313379087948), (31, 6139185511523470536), (32, 30695927557617352680), (33, 27626334801855617412), (34, 187245158101465851348), (36, 785815745475004228608)]⟩⟩

private def cfg_58 : MCfg :=
  ⟨58, 7, 3, 0, 2, 0, 1, 1, -1, 1, 1, 1, 1, 5634,
    ⟨117916654509817679340, 7262666574884065, 1620322579, 451, 854748478414672705628325, 8118, -3957, -14429, -15278, 13446705, -1285903, 17237120, 3240645158, 45822905075, 1, [(2, 340661214878863275613260), (3, 6485415998039972363700), (4, 61552493654124828615480), (8, 352806630293374496585280), (9, 319907883685135364049420), (15, 190317480378845734454760), (16, 12734998687060309368720), (17, 16979998249413745824960), (28, 707499927058906076040), (29, 1886666472157082869440), (36, 66622909798046988827100)]⟩,
    ⟨197544208794860037520, 18671475311423444, 34543906636, 529, 313317162610348572511471, 5290, -3033, 6198, 5055, 9188743, 10835662, 7134425, 20319945080, -2132481, 1, [(1, 1528201999237037250254720), (2, 1154843444614751779341920), (7, 199717195091603497932720), (9, 639845692286551661527280), (15, 1891880887628374579329040)]⟩,
    ⟨248902410307971329548564, 11177582643612867323, 209858144521, 5567, 11377545465154354025193581, 11134, -11911, -16295, -19482, 53262563, 55657009, -35212116, 419716289042, -130058678831, 1, [(3, 108272548483967528353625340), (4, 29868289236956559545827680), (5, 232225948817337250468810212), (10, 27628167544184817579890604), (17, 16178656670018136420656660), (18, 281259723648007602389877320), (22, 20161095234945677693433684), (23, 96076330378876933205745704), (28, 1244512051539856647742820), (32, 2737926513387684625034204), (33, 1991219282463770636388512), (36, 317101670732355473844870536)]⟩,
    ⟨508571900795141788632752, 76270531013068654564, 916388599228, 1667, 8256470498494073675901942269, 3334, 1007, 3218, 5429, 83229463, 60998986, 78776509, 1832777198456, 1360280025823, 1, [(6, 90017226440740096587997104), (7, 642326310704264079043165776), (15, 9985809272112609019804085520)]⟩,
    ⟨1503914192340659423001160, 45043554341100378070, 1466868671102, 8347, 2157754078562632560873994775, 16694, -14360, -9549, -11354, 61414570, 71859761, 43023867, 1466868671102, 386877027099, 1, [(1, 13278058404175682045677241640), (8, 13365285427331440292211308920), (9, 604573505320945088046466320), (21, 224083214658758254027172840), (22, 169942303734494514799131080), (23, 1946064964888813293363501040), (34, 180469703080879130760139200), (36, 612093076282648385161472120)]⟩,
    ⟨129950822656440225525192, 12333980889943073797, 1920889897923, 3512, 1143414580580726936905754088, 5268, 7161, -3880, 6660, 19262917, 6034032, 1429032, 640296632641, 970051212255, 1, [(0, 298756941287156078482416408), (8, 1630492971870355509664584024), (9, 998931973760056013612150904), (10, 58997673486023862388437168), (15, 1814243435106561988557205512), (16, 28459230161760409390017048), (17, 21961689028938398113757448), (24, 8576754295325054884662672)]⟩⟩

private def cfg_85 : MCfg :=
  ⟨85, 7, 6, 0, 0, 1, 2, 1, -1, 1, 1, 1, 1, 6820,
    ⟨182782062554157462591984, 10646671863592582863, 40153671913, 412032, 565951827844931420814428288, 8584, -4643, -10848, -15416, 265148151, 153125040, 135289328, 40153671913, 14893574951, 1, [(0, 1038750461495276859910245072), (1, 1982819814587500154197842432), (5, 644855116691067528024519552), (8, 2137453439508317367550660896), (9, 1495340053755562201465021104), (14, 190093345056323761095663360)]⟩,
    ⟨20782593642499882856, 79687859058665195, 5801888053, 652, 21207715038298570139564, 1304, -725, -483, 1175, 2746963, -362115, 1638987, 23207552212, 24338478139, 1, [(2, 195772032112348896503520), (9, 127792168307731779681544), (10, 5029387661484971651152), (15, 101813926254606926111544), (28, 145478155497499179992)]⟩,
    ⟨59338365040708951867780, 2386901248620633623, 2212991025260, 4972, 7635046345286581023962665, 12430, -12000, -19952, -27345, 21571721, 9342521, -3794279, 110649551263, -54185926545, 1, [(4, 14953267990258655870680560), (5, 117252609320440888890733280), (22, 4094347187808917678876820), (23, 37442508340687348628569180), (36, 184482976911564131356928020)]⟩,
    ⟨170131820161884975909480, 18060702777270167294, 399436351714, 2355, 1342573813313302393383038325, 4710, -337, 771, 4626, 45215471, 93221097, 127315962, 798872703428, 243609344127, 1, [(1, 1560449054524808999041750560), (2, 1878255294587210134040659200), (6, 14631336533922107928215280), (7, 273912230460634811214262800), (9, 1414135689185587919759597760), (10, 31644518550110605519163280), (23, 118581878652833828208907560), (29, 4253295504047124397737000), (36, 31474386729948720543253800)]⟩,
    ⟨1353905449917099475352, 227089139536581596, 5471048207, 2981, 7192580047571872308131172, 5962, -5966, -10421, -6201, 41507428, -13983821, -36977280, 5471048207, 36007525644, 1, [(2, 10005361274887365122851280), (3, 506360638268995203781648), (4, 230163926485906910809840), (10, 154345221290549340190128), (11, 230163926485906910809840), (15, 8008350736259643396707080), (16, 171945992139471633369704), (17, 75818705195357570619712), (28, 6769527249585497376760), (36, 2596790652940996793725136)]⟩,
    ⟨681498137968772886320, 2739691006909639744, 14853156019, 597, 5158933416539909499141952, 995, -554, -1265, -554, 23056472, 27410605, 38186442, 74265780095, 46262048718, 1, [(1, 13417335340329200585868160), (6, 215353411598132232077120), (8, 4400433476864366526968240), (9, 8719087177172480307578080)]⟩⟩

private def cfg_91 : MCfg :=
  ⟨91, 9, 3, 1, 2, 0, 1, -1, 1, 1, 1, -1, -1, 7057,
    ⟨4048645283344286471572, 787520965443354692, 17484676847, 20564, 6713260536395070879414137, 5141, 156, -6074, -5594, 22520318, -4191856, 46261247, 17484676847, 57317171002, 1, [(0, 13222875495402439616154152), (3, 1259128683120073092658892), (4, 1797598505804863193377968), (8, 18741179016600702076906788), (9, 15498214144641928613177616), (10, 1028355901969448763779288), (16, 789485830252135861956540), (17, 651831890618430121923092), (27, 60729679250164297073580), (29, 89070196233574302374584), (32, 52632388683475724130436), (36, 2291533230372866142909752)]⟩,
    ⟨327108609412500524908860, 138312308419661955564, 952659609731, 2365, 973863320633277976881650880, 2365, -2962, 2252, 1933, 72592722, 93403193, 68672267, 952659609731, 348785126975, 1, [(1, 3155943863611805064320681280), (2, 2735282191907329389287887320), (7, 427858061111550686580788880), (8, 2048027003531665786454372460), (9, 1281938640287589557117822340), (15, 4049931693136168998896595660)]⟩,
    ⟨108502294154424623240112, 2862253196012045564, 145025164657, 28431, 59771154801656251262571444, 18954, -14938, -17572, -23107, 39472504, 37378993, -7601090, 145025164657, -50336298282, 1, [(3, 53166124135668065387654880), (4, 21700458830884924648022400), (5, 117941993745859565462001744), (8, 413827749904975513037787168), (9, 193676595065647952483599920), (10, 16817855593935816602217360), (18, 157762335700533402191122848), (21, 15081818887465022630375568), (22, 12477763827758831672612880), (23, 58591238843389296549660480), (28, 651013764926547739440672), (29, 2604055059706190957762688), (32, 1627534412316369348601680), (36, 63256837492029555348985296)]⟩,
    ⟨6029388346867544661800, 2031465076437851975, 40145170841, 371, 97689611137833354679595325, 1484, 149, -1168, 3119, 50602975, 45225304, 50160445, 481742050092, 492722594335, 1, [(1, 8935553530057701188787600), (6, 1314406659617124736272400), (7, 9074229462035654716009000), (15, 141732831869815372364932600), (16, 795879261786515895357600)]⟩,
    ⟨11677560678105304048768, 305951600243798576, 1870108112, 9909, 8992910501449888053545491, 19084, -17477, -6206, -8549, 163601023, 312931542, 166219403, 97245621824, 13402517157, 1, [(1, 78157913618558799998404224), (3, 1611503373578531958729984), (8, 102855954452751518061548544), (9, 38757823890631504137860992), (10, 653943397973897026731008), (19, 303616577630737905267968), (20, 1179433628488635708925568), (21, 2160348725449481249022080), (23, 16944140543930796174762368), (29, 210196092205895472877824), (34, 1623180934256637262778752), (36, 5301612547859808038140672)]⟩,
    ⟨651776377398134734339020, 36559141653474014715, 124827529369, 17828, 9259417921088792317653048816, 8914, 4233, -9660, -5660, 292877235, 116526070, 344657758, 624137646845, 989717172956, 1, [(0, 2676845581974139353930355140), (8, 11980301592955114551885526620), (9, 5793640218692019653539548780), (15, 11516888588625040755770483400), (28, 9124869283573886280746280)]⟩⟩

private def cfg_130 : MCfg :=
  ⟨130, 9, 7, 0, 0, 1, 2, 1, -1, 1, 1, 1, 1, 8434,
    ⟨15483562543580110365027840, 651445748215252034880, 1442034389696, 2971, 69112644412483758670626517365, 11884, -5881, -13553, -18524, 451754655, 269327887, 252036856, 5768137558784, 3598948644407, 1, [(0, 111559068126494695180025587200), (1, 209848723153141235777222315520), (5, 69552162945761855759705057280), (8, 240831331802845036617643023360), (9, 163769641023446827330899463680), (14, 20500236807700066123296860160)]⟩,
    ⟨19411253409881840, 158243913667515, 208568321, 23, 58736120329308110309, 920, -554, -368, 961, 505810, -143980, 303447, 4171366420, 4543881347, 1, [(2, 217192514403167907760), (9, 138615760599966219440), (10, 5415739701357033360), (15, 110178274354489323840), (23, 17004257987056491840), (28, 155290027279054720), (36, 6483358638900534560)]⟩,
    ⟨2200823536771662192948372, 79728428371673025393, 167339774683, 13802, 427866620774153138317035330, 13802, -15011, -22040, -28529, 476446371, 193605956, -130249837, 334679549366, 65194527761, 1, [(4, 1036587885819452892878683212), (5, 7306734142081918480588595040), (12, 1168637298025752624455585532), (22, 233287294897796192452527432), (23, 2000548594925440933390070148), (32, 35213176588346595087173952), (36, 5860793078422936419821514636)]⟩,
    ⟨3621534477479791655356, 409120478703094403, 1624916302212, 2213, 35058369649905452363144756, 4426, 412, 3629, 8369, 3021353, 6594810, 9213811, 135409691851, 42439327151, 1, [(1, 40441675510016833415360452), (2, 49347028790139641095880856), (6, 365774982225458957190956), (7, 7214096679139744977469152), (9, 37874007565483661131713048), (10, 854682136685230830664016), (23, 2987765943920828115668700), (36, 807602188477993539144388)]⟩,
    ⟨1677328411664993308320, 53657338824855832, 1805366728, 2605, 13094791506042986461558755, 15630, -14727, -27793, -16869, 89163057, -31136527, -83778981, 7221466912, 46873334745, 1, [(2, 15458258641904578329477120), (3, 535067763321132865354080), (4, 353916294861313588055520), (11, 337143010744663654972320), (15, 11503118247198524108458560), (16, 236503306044764056473120), (17, 122444974051544511507360), (28, 10063970469989959849920), (36, 4896121633650115466986080)]⟩,
    ⟨502059201968266787230512, 23753747254365385467, 1310675300403, 2642, 2761756405279953850862832040, 10568, -6020, -16243, -6020, 72493156, 84193325, 126067632, 1310675300403, 1031229216706, 1, [(1, 13090189572918619943461139376), (6, 193292792757782713083747120), (8, 3889954696850131067462006976), (9, 7893374773345090428838109664), (17, 107942728423177359254560080)]⟩⟩

private def cfg_157 : MCfg :=
  ⟨157, 12, 3, 2, 2, 0, 1, -1, 1, 1, 1, -1, -1, 9269,
    ⟨367106550426689124046312, 10439840473970228758, 125701732202, 8791, 1487800906072145787178213273, 17582, 5651, -13961, -13941, 83052479, 43219733, 295865545, 251403464404, 100670712929, 1, [(3, 132892571254461462904764944), (4, 198971750331265505233101104), (8, 1958146339975959787663028208), (9, 2133990377630343878081211656), (10, 115271456833980384950541968), (16, 99852981716059441740596864), (17, 79662121442591539918049704), (29, 10646089962373984597343048), (36, 267253568710629682305715136)]⟩,
    ⟨318122933962036660667496, 36515488287653427533, 312587111467, 8712, 965746034203305143050623504, 4356, -9727, -1911, 1874, 116816999, 210267231, 152214602, 312587111467, -148267348929, 1, [(1, 5235349124213237324604981672), (2, 3481855512214491251005743720), (7, 607296680933527985214249864), (9, 1202186567442536540662467384), (15, 6215804006684234312782204344)]⟩,
    ⟨2897835452281430357508, 1152495805075338195, 78384738356, 72289, 2616178600079375975591724, 6286, -3972, -5049, -6043, 11762451, 4042181, 2636560, 19596184589, -6675601319, 1, [(3, 1689438068680073898427164), (4, 405696963319400250051120), (5, 2211048450090731362778604), (8, 17178368561124319159307424), (10, 765028559402297614382112), (16, 237622507087077289315656), (17, 318761899750957339325880), (18, 5911584322654117929316320), (21, 483938520530998869703836), (22, 460755836912747426843772), (23, 2164683082854228477058476), (28, 26080519070532873217572), (32, 60854544497910037507668), (34, 281090038871298744678276), (36, 2225537627352138514566144)]⟩,
    ⟨78439534534150796700, 458710728269887700, 33277535575, 1197, 1504273914521364440764548, 171, -730, -1428, -355, 6892198, 5193051, 7572052, 33277535575, 42750880446, 1, [(6, 24080937101984294586900), (7, 136955427296627291038200), (15, 2324790924523161312594600), (16, 9334304609563944807300), (17, 5569206951924706565700), (34, 6745799969936968516200)]⟩,
    ⟨165078615184949343026240, 3843327788809586120, 1551868258680, 5369, 247530647035505520623437319, 21476, -20311, -6005, -3934, 22289231, 39982945, 18050354, 689719226080, 226074938657, 1, [(1, 1828740899018868822044686720), (3, 47377562558080461448530880), (8, 2230212091148665624284502400), (9, 917837100428318347225894400), (10, 19644355207008971820122560), (20, 32025251345880172547090560), (21, 41929968256977133128664960), (22, 35987138110318956779720320), (23, 345509541582098974953920320), (36, 109116964637251515740344640)]⟩,
    ⟨198372656495342101465290, 33233817472833322410, 677194892985, 5969, 4424123001789800986470544576, 5969, 2900, -5865, -4865, 98151412, 34248547, 100648170, 677194892985, 911256423536, 1, [(8, 6018824770725174700558363890), (9, 1760160581083170466301518170), (10, 128347108752486339648042630), (15, 4939479146734018326485721000), (28, 3372335160420815724909930)]⟩⟩

private def cfg_235 : MCfg :=
  ⟨235, 15, 3, 1, 2, 0, 1, -1, 1, 1, 1, -1, -1, 11340,
    ⟨177313438055997112025080, 18526114100511661480, 151072128469, 9571, 2374190425020020850016016400, 9571, 3542, -7098, -4098, 61315460, 11481398, 142494437, 302144256938, 552479791217, 1, [(3, 95926569988294437605568280), (4, 123232839448917992857430600), (8, 1642454376712701248688316040), (9, 1578976165888654282583337400), (10, 85287763704934610884063480), (16, 66315225832942919897379920), (17, 53725971730967124943599240), (27, 7269850960295881593028280), (36, 177136124617941114913054920)]⟩,
    ⟨174299335709795200389288, 28258647164363683591, 1057328038721, 771, 871181917811107650065993469, 3084, -8606, 180, 2949, 53452942, 75843726, 69250107, 2114656077442, 30449655065, 1, [(1, 3591960710307459489622447104), (2, 1755542909269057258320908736), (7, 383807137232969031257212176), (8, 2091069130510413019070288136), (15, 3990931889747180703313527336), (23, 550960200178662628430539368)]⟩,
    ⟨9673428289996678281994520, 129949332213818891483, 12111390114365, 3722, 756955501116320404547119590, 37220, -28685, -35491, -40934, 53647571, 21643573, -16059198, 4844556045746, -2281930741441, 1, [(3, 7187357219467531963521928360), (4, 1615462524429445273093084840), (5, 5349405844368163089942969560), (8, 56724983492540521445615865280), (9, 45571520674174351386476183720), (10, 2824641060679030058342399840), (16, 1199505107959588106967320480), (17, 1334933104019541602915243760), (18, 23003412473612100954582968560), (21, 1847624803389365551860953320), (22, 1673503094169425342785051960), (28, 106407711189963461101939720), (29, 367590275019873774715791760), (32, 232162278959920278767868480), (34, 967342828999667828199452000), (36, 8677065176127020418949084440)]⟩,
    ⟨120532460210784864920, 18043781468680369, 1581931801, 334, 3893935247852566520314944, 3340, 364, -4865, -2036, 45624676, 41090515, 45843076, 87006249055, 88106699728, 1, [(1, 485625282189252220762680), (6, 47369256862838451913560), (7, 289277904505883675808000), (15, 4395095629126059314442880)]⟩,
    ⟨119490927460467597133688, 10958448960057556597, 325845709667, 21808, 375394826049980352527593192, 10904, -12619, -5295, -3734, 33630791, 70049403, 26340902, 325845709667, 95445757226, 1, [(1, 1901698110533341808382644520), (3, 46242988927200960090737256), (8, 1941608080305137985825296312), (9, 580725907457872522069723680), (10, 14219420367795644058908872), (21, 35847278238140279140106400), (22, 27482913315907547340748240), (23, 267540186583986949982327432), (34, 24973603839237727800940792), (36, 92605468781862387778608200)]⟩,
    ⟨46286014751862552684, 121294587924168115, 2616126257, 212, 527787041922998407126960, 1908, 555, -1518, -1118, 27818517, 22180680, 31350680, 7848378771, 92556512921, 1, [(10, 42907135674976586338068), (15, 1578353103038513046524400), (28, 1018292324540976159048)]⟩⟩

private def cfg_307 : MCfg :=
  ⟨307, 17, 3, 3, 2, 0, 1, -1, 1, 1, 1, -1, -1, 12962,
    ⟨3552324883755388038825464, 62251592663595051851, 231857549173, 57064, 46765922175352718506794098648, 28532, 7821, -18797, -18717, 268490687, 134628449, 726241493, 463715098346, 402404061127, 1, [(3, 1715772918853852422752699112), (4, 2568330890955145552070810472), (8, 25981704199786908115969443696), (9, 34258621178936962246432774816), (10, 1602098522573680005510284264), (16, 1452900877455953707879614776), (17, 1133191637917968784385323016), (29, 142092995350215521553018560), (36, 3680208579570582008223180704)]⟩,
    ⟨1801317009513561171840, 216504448258841487, 20698878073, 104, 5271749509669585607133144, 4160, -14698, -10044, -2919, 20919438, 35178644, 63114829, 827955122920, 314488577333, 1, [(1, 45638167753035585849738240), (2, 18791339043245470144634880), (7, 5088720551875810310448000), (8, 28078929544297391546641920), (14, 1181663958240896128727040), (15, 48601334233685393977415040), (23, 6387470115735087915344640), (34, 527785883787473423349120)]⟩,
    ⟨813206414169452340093473876, 7903495064431173853103, 10385495967493, 25723, 6710416614874529536282130825, 51446, -30795, -37475, -48166, 761012771, 326573255, -38153830, 20770991934986, -10331876568189, 1, [(3, 626168938910478301871974884520), (5, 415548477640590145787765150636), (8, 6726030251595540304913122428396), (9, 7315604901868393251480890988496), (10, 317150501526086412636454811640), (17, 130926232681281826755049294036), (21, 178905411117279514820564252720), (22, 187850681673143490561592465356), (23, 873383688817991813260390942824), (28, 10571683384202880421215160388), (29, 36594288637625355304206324420), (32, 24396192425083570202804216280), (36, 876636514474669622620764838328)]⟩,
    ⟨111140318283562255604, 65070443959931063, 73929880473, 854, 3703759173272086286334074, 854, -5276, -7691, -10106, 5280986, 2571979, 1570972, 49286586982, 35684135729, 1, [(6, 51791388320140011111464), (7, 270626675020474092395740), (15, 4430719928692492881909064), (29, 4112191776491803457348)]⟩,
    ⟨7844099234769507046760, 1324122085545156490, 81989212078, 7405, 4415381134652840273523, 8886, -8757, -3506, 110, 16149955, 38981970, 22277822, 163978424156, 20887951497, 1, [(1, 137483527287805150008562520), (3, 3898517319680445002239720), (8, 155438670436192551638596160), (9, 33776691304917497343348560), (15, 38789070715935212346228200), (22, 2102218594918227888531680), (23, 20073049941775168532658840), (34, 1882583816344681691222400), (36, 7083221608996864863224280)]⟩,
    ⟨33843641194626281607361840, 1215298807620880551830, 1899854031914, 3481, 1261682176202667240175107474015, 13924, 12785, -11610, 0, 639680095, 695006546, 716960684, 7599416127656, 18380888704419, 1, [(0, 401893239186187094087421850000), (9, 416649066747044152868231612240), (10, 31609960875780947021275958560), (15, 1189299395220362161964302419440), (16, 18817064504212212573693183040), (17, 20475402922748900372453913200)]⟩⟩

private def cfg_357 : MCfg :=
  ⟨357, 17, 8, 2, 1, 0, 2, -1, 1, 1, 1, -1, -1, 13978,
    ⟨367641412118330606882154844, 4633278874304716021603, 18640696999187, 39674, 3333105895273307322172389113938, 39674, -13820, -24471, -46427, 497114338, 528671865, 297607905, 18640696999187, 11973913235158, 1, [(1, 5191464380522946499782908552124), (5, 1706223793641172346540080631004), (10, 274628134852392963340969668468), (15, 6495120827894546831787029628948), (28, 5514621181774959103232322660)]⟩,
    ⟨1125247863288964173096, 61128197701486537, 64321706087, 177, 6024976855271491288053759, 9204, -2366, 0, 17879, 24709126, 12965250, 16678715, 128643412174, 190310764549, 1, [(2, 36144086616704818204016616), (8, 17759787026289721543974168), (9, 10112602547377921023613752), (14, 1838655008614167458838864), (36, 423093196596650529084096)]⟩,
    ⟨60569977979988754467445552, 1020796447013427842582, 2738009519786, 7417, 31551286336850277579804988095, 29668, -27025, -31465, -44723, 372824287, -280656689, -20524679, 10952038079144, 2096513235965, 1, [(3, 68444075117387292548213473760), (4, 27317060068974928264817943952), (5, 197882118060623260845144618384), (10, 21502342182896007835943170960), (12, 19806382799456322710854695504), (15, 371112255083391098622038897104), (22, 12235135551957728402424001504), (23, 118777726818757947510660727472), (28, 787409713739853808076792176), (29, 2846788965059471459969940944), (32, 1393109493539741352751247696), (34, 9872906410738166978193624976), (36, 74501072915386167994958028960)]⟩,
    ⟨4938397638444023112991164, 400713862256087561911, 1071071227817, 237, 62798631799367237337969106563, 6162, -5683, 1518, 8719, 374124383, 220568784, 455970949, 27847851923242, 26988687819825, 1, [(6, 2553151579075559949416431788), (7, 14484320273556319790403084012), (8, 234875130082036183276972751004)]⟩,
    ⟨3466550971616362312236, 75222441012419979, 1124535274543, 281, 63659186004672205000674561, 23042, -30668, -37498, -22485, 5485146, -2505500, 3937469, 54855379246, 55435040717, 1, [(2, 73750871921138108192820900), (3, 1511416223624733968134896), (4, 1948201646048395619476632), (9, 42260722894975072948469076), (15, 44531313781383790262983656), (16, 991433577882279621299496), (17, 793840172500146969502044), (23, 6593379948014321117872872), (31, 20799305829698173873416), (32, 110929631091723593991552), (36, 11775873650580782774665692)]⟩,
    ⟨13527259570415637647604, 334601255823083943, 10023497489, 17968, 212397382259429506425857712, 20214, 4701, -28038, -24313, 100145061, 219500874, 239941999, 90211477401, 142443063326, 1, [(1, 557755966607377571486008128), (6, 6709520746926156273211584), (7, 15813366437815880410049076), (8, 323301503732933739777735600)]⟩⟩

private def cfg_397 : MCfg :=
  ⟨397, 18, 8, 3, 1, 0, 2, -1, 1, 1, 1, -1, -1, 14740,
    ⟨1330645950603603621003544528, 61968330023918577795536, 49693873977583, 21473, 3807747187258597156764347451840, 21473, -6525, -5520, -25059, 623500696, 773678105, 389856155, 49693873977583, 38257798365917, 1, [(5, 6476253841587738823424251217776), (10, 1065847406433486500423839166928), (15, 24585014583352180501661488699328), (23, 2234154551063450479664951262512), (28, 21290335209657657936056712448)]⟩,
    ⟨61135328761872737040, 3224437170984849, 19731399, 800, 860443968384465313688080, 9480, -4226, 0, 14185, 326833102, 160704960, 227749405, 9352683126, 29964212635, 1, [(2, 2170059629731434673971840), (8, 1035143386596029183561280), (9, 598453733249972222884560), (14, 108454073223562235508960), (23, 141772827398782877195760)]⟩,
    ⟨21493445272472631902485536, 279775138921074558764, 4662912842516, 1067, 1485047722990120002661311837, 38412, -29937, -32512, -49328, 180000237, -72262468, -32183588, 18651651370064, 2275880082829, 1, [(3, 21815846951559721381022819040), (4, 9586076591522793828508549056), (5, 59515349959476717737982449184), (9, 166509720525845479348555447392), (10, 8124522312994654859139532608), (11, 1998890410339954766931154848), (15, 134656434632041038869071883040), (21, 4964985857941177969474158816), (22, 4814531741033869546156760064), (23, 44383964487655984878632631840), (28, 300908233814616846634797504), (29, 1053178818351158963221791264), (34, 3718366032137765319129997728), (36, 26179016341871665657227382848)]⟩,
    ⟨51370422508707796159272, 17401904643871204661, 155150190691, 1968, 1164865554948384406676878032, 1476, 343, 1479, 11895, 112161671, 138775443, 114974175, 465450572073, 305441302739, 1, [(6, 18441981680626098821178648), (7, 151953709780757661039126576), (15, 1663374280831958439637227360), (17, 23835876044040417417902208), (29, 2311669012891850827167240)]⟩,
    ⟨16188524983993367070, 13836346140165271, 1364749349, 195, 176829309211377168386040, 3510, -4709, -5569, -3027, 10138379, -4273466, 9991182, 4094248047, -8424950615, 1, [(2, 369211689309936722765490), (3, 13047951137098653858420), (4, 10522541239595688595500), (9, 221378079156109294682250), (15, 221539964405949228352950), (16, 6038319819029525917110), (17, 4144262395902301969920), (23, 33040779492330462189870), (29, 615163949391747948660), (31, 97131149903960202420), (32, 566598374439767847450), (36, 32053279468306866798600)]⟩,
    ⟨3696074231258841247728, 3888966994169656195, 1370721274617, 44, 29667041243484672244774788, 2376, 2358, -2595, -1036, 10213806, 12874977, 12258544, 1370721274617, 2240942560531, 1, [(1, 161869570957980952444247760), (8, 92645796680734114715550048), (10, 3337555030826733646698384), (28, 81313633087694507450016)]⟩⟩

private def cfg_445 : MCfg :=
  ⟨445, 20, 6, 3, 2, 0, 1, -1, 1, 1, 1, -1, -1, 15606,
    ⟨64684467878105570861956, 11439130136425177587, 191900935493, 4241, 482571870166583346487869559, 8482, 520, -7869, -7369, 39739706, -5448592, 86305615, 191900935493, 633643912525, 1, [(0, 478729746765859329949336356), (3, 41268690506231354209927928), (4, 60997453209053553322824508), (8, 597361060854304946910163660), (9, 569870162006110079293832360), (10, 34282767975395952556836680), (11, 5756917641151395806714084), (16, 28396481398488345608398684), (17, 23027670564605583226856336), (27, 2134587439977483838444548), (29, 3104854458149067401373888), (36, 79109104214923113164172188)]⟩,
    ⟨7491519606266216507052000, 404947005744119811192, 3119423441427, 925, 71307507186157539817155864800, 9250, -14154, -10019, 9897, 259629392, 316642787, 329087319, 15597117207135, 9240128550323, 1, [(1, 283966050675520936699806060000), (2, 59587546948241486097091608000), (7, 20182153819281187269998088000), (14, 6764842204458393505867956000), (15, 233982631862512740164755116000), (22, 1438371764403113569353984000), (23, 30587874552384961998293316000), (34, 2434743872036520364791900000)]⟩,
    ⟨1305519013752951284155260, 13689851660510793215, 234153757705, 2649, 1867986078256324199549602599, 47682, -32565, -39843, -49849, 175395669, 64128159, 20153927, 2809845092460, -964882745353, 1, [(3, 1332934913041763261122520460), (4, 439959907634744582760322620), (5, 2479180607116854488610838740), (8, 12501650075698261497070769760), (10, 530040719583698221367035560), (17, 233687903461778279863791540), (18, 4318656897494762847985600080), (21, 385128109057120628825801700), (22, 340740462589520285164522860), (23, 1614927020012400738500056620), (28, 19582785206294269262328900), (32, 44387646467600343661278840), (34, 214105118255484010601462640), (36, 1684119527741307156560285400)]⟩,
    ⟨2745637820968902896939376, 659375077081869091484, 4429504489348, 1041, 122035884710686343959403937183, 2082, -3449, -194, 3061, 148859783, 135102278, 171312773, 8859008978696, 7578145240087, 1, [(6, 1515592077174834399110535552), (7, 8003534248124351944578281040), (15, 140365242321393222800231719248)]⟩,
    ⟨58670620383054010376144400, 704802993405578905100, 40680504768900, 6937, 68868571478051276387386922523, 41622, -37038, -11377, -16651, 103951954, 210399177, 80579098, 13560168256300, 2386659942889, 1, [(1, 838696518375757078326984198000), (2, 288424769803093515009125870400), (3, 18187892318746743216604764000), (8, 1138738071014695287390586659600), (9, 409168906551418668363231045600), (10, 8155216233244507442284071600), (15, 315119902077383089730271572400), (17, 7803192510946183380027205200), (19, 3402895982217132601816375200), (20, 13728925169634638428017789600), (21, 24406978079350468316476070400), (23, 186161878475430374923506181200), (34, 17953209837214527175100186400), (36, 58729291003437064386520544400)]⟩,
    ⟨10056722153960387736824526, 1046920898809118023821, 1899840162753, 1601, 399067711252033107817823192095, 9606, 3835, -10350, -7350, 551057357, 204425544, 515912688, 11399040976518, 17499344091581, 1, [(8, 459843620489838729266301451350), (9, 185818055238726084213306766902), (10, 11695967865055930937926923738), (15, 404943974251368972610976363916), (28, 301701664618811632104735780)]⟩⟩

private def cfg_802 : MCfg :=
  ⟨802, 21, 19, 0, 0, 1, 2, 1, -1, 1, 1, 1, 1, 20950,
    ⟨36221161530373536406414764, 2939075099835567705811, 5019155958317, 3081, 247083311978026819452044106375, 12324, -7045, -16514, -24061, 585571583, 331198768, 281616437, 10038311916634, 859659281221, 1, [(0, 623945728522214538136900724664), (1, 1196312523025177160431066825392), (5, 384886062421749197854563282264), (8, 1248000120529020196883020693620), (9, 886150716840588568182937201260), (14, 113589562559251410170516699904)]⟩,
    ⟨9317162300126340989250, 442620536823104085, 77271856843, 3368, 61065036927875226658316940, 21050, -11115, -7245, 17962, 28640475, 1125895, 16092506, 386359284215, 391428692002, 1, [(2, 275657563811537924507950500), (9, 181777836475464912700267500), (10, 7211483620297787925679500), (15, 145869492970777994527698000), (28, 195660408302653160774250)]⟩,
    ⟨14368274064347725087444704, 174915685434696692241, 9351538538504, 5134, 191185199696000018642831313, 41072, -38000, -69368, -90877, 299271714, 127226714, -31671161, 4675769269252, -1069123932343, 1, [(4, 7658290076297337471608027232), (5, 68637245205389082742723351008), (17, 3103547197899108618888056064), (36, 162462074845579727563737268128)]⟩,
    ⟨275476070254586314838120, 8868016683446636455, 682142798453, 15532, 6845465214451147815397293020, 15532, -42, 2213, 15356, 78001410, 161556057, 214852924, 682142798453, 205157978491, 1, [(1, 7798727548907338573067177200), (2, 9343321874824804040364516040), (6, 74654015038992891321130520), (7, 1359474406706383463726122200), (9, 6961831247473905348588968640), (10, 154817551483077508939023440), (23, 604669974208816961069673400), (29, 20660705269093973612859000), (36, 159500644677405476291271480)]⟩,
    ⟨21773711876350174137432, 1227656285315187987, 53544813378, 739, 301736023304593171790603042, 17736, -17900, -30885, -18276, 91710566, -30300117, -82479021, 80317220067, 515941171478, 1, [(2, 490823013116685625405992144), (3, 29612248151836236826907520), (4, 11431198735083841422151800), (10, 8426426496147517391186184), (11, 11583614718218292641113824), (15, 409694162665404876569920512), (16, 8948995581179921570484552), (17, 3592662459597778732676280), (28, 370153101897952960336344), (36, 110262076941837281831955648)]⟩,
    ⟨132581751852602976300, 45327094650462556, 66330909947, 468, 3311377171458292520160525, 5850, -3175, -7129, -3175, 8541850, 10095856, 13744255, 66330909947, 37326921465, 1, [(1, 7665346565110093677760800), (6, 129267208056287901892500), (8, 2669400991800308324824200), (9, 5241619559492658668020500)]⟩⟩

private def cfg_1258 : MCfg :=
  ⟨1258, 27, 23, 0, 0, 1, 2, 1, -1, 1, 1, 1, 1, 26239,
    ⟨34584025599229038254211816, 519654189193848994083, 18927521660122, 5546, 420569963468819974328242922667, 33276, -17892, -41770, -59197, 329459418, 190682309, 169174274, 9463760830061, 3735680958371, 1, [(0, 757390160623115937767238770400), (1, 1444574749279796927878427554320), (5, 470377332175114149295534909416), (8, 1563440045264347132358153565912), (9, 1091783104142061508647212819304), (14, 138612774601709985322880958528)]⟩,
    ⟨24712583966781670655669412, 248727645706164405327, 1327765014907, 894204, 85385966291655367232001357266, 49678, -27220, -17940, 45911, 374656122, -89615142, 194065933, 1327765014907, 1400854264958, 1, [(2, 893335197815190612531793574388), (9, 582352041177210069000849693780), (10, 22933277921173390368461214336), (15, 463781063304591613194947855004), (28, 642527183136323437047404712)]⟩,
    ⟨8176414734471410635029, 344690979911108749, 351952741640, 94884, 2608293761855236112377536, 23721, -23000, -37976, -51857, 39174689, 16923914, -7069336, 17597637082, -9471678303, 1, [(4, 8192767563940353456299058), (5, 63702447196266760257510939), (22, 2191279148838338050187772), (23, 20073098173127313108996195), (36, 95721287296456804304284503)]⟩,
    ⟨105585170653641536537735664, 2941746646986557910892, 4474420448708, 44865, 3189605418932878705357844180199, 17946, -1357, 3100, 17788, 657458699, 1357837588, 1859332168, 8948840897416, 2715372340259, 1, [(1, 3723038702418054219857097248304), (2, 4483991027318848773684558178752), (6, 34843106315701707057452769120), (7, 653994547028655677314734702816), (9, 3379886897793719226109456340304), (10, 75493397017353698624480999760), (23, 282229161157183827165367429872), (29, 10030591212095945971084888080), (36, 74965471164085490941792321440)]⟩,
    ⟨1014595643813311259700, 43921889342567587, 22629869793, 1100, 20338889953902399864141300, 23100, -23328, -40567, -24289, 34935862, -11474157, -30329319, 17601009839, 108211798490, 1, [(2, 28869304449063958583503800), (3, 1432609049064395498696400), (4, 662530955410092252584100), (10, 441349105058790397969500), (11, 660501764122465630064700), (15, 22972474567220993542127400), (16, 493093482893269272214200), (17, 218138063419861920835500), (28, 20291912876266225194000), (36, 7598306776517888023893300)]⟩,
    ⟨2461648571478507322720263, 160169729421465763727, 2107937914069, 10246, 71120248173724630976557056980, 15369, -8538, -19594, -8538, 227952249, 271246812, 378588941, 2107937914069, 1328659673403, 1, [(1, 187360996072372149346884657456), (6, 2985979717203429382459679019), (8, 61083347652667680705980606082), (9, 121093416528170732219255177496)]⟩⟩

private def wits_5 : List (ℕ × ℕ × ℕ × ℕ) := [(17, 26, 25, 12), (23, 31, 30, 28), (29, 42, 40, 29), (37, 52, 46, 45), (43, 67, 66, 20), (53, 82, 61, 60), (61, 91, 82, 60), (67, 93, 86, 80), (71, 102, 95, 76), (79, 112, 110, 81), (89, 127, 124, 90), (97, 143, 136, 90), (101, 134, 132, 125), (109, 155, 154, 108), (131, 174, 173, 160), (137, 191, 180, 158), (149, 195, 194, 188), (157, 218, 200, 189), (167, 236, 225, 182), (193, 260, 249, 238), (197, 280, 261, 218), (227, 298, 296, 285), (269, 364, 347, 330), (277, 386, 368, 315), (281, 380, 369, 338), (311, 425, 402, 376), (349, 470, 444, 437), (353, 465, 454, 448), (433, 560, 559, 558), (487, 660, 646, 577)]

private def wits_10 : List (ℕ × ℕ × ℕ × ℕ) := [(13, 32, 21, 15), (17, 35, 33, 24), (23, 48, 45, 31), (29, 57, 56, 45), (37, 73, 69, 60), (43, 93, 79, 60), (53, 109, 105, 72), (61, 115, 111, 108), (67, 140, 129, 93), (71, 136, 135, 117), (79, 169, 168, 75), (89, 181, 168, 135), (97, 201, 200, 117), (101, 201, 200, 147), (109, 215, 192, 189), (131, 257, 240, 219), (137, 277, 240, 231), (149, 309, 255, 248), (157, 309, 300, 247), (167, 315, 311, 288), (193, 384, 365, 303), (197, 381, 352, 345), (227, 453, 441, 340), (269, 519, 485, 468), (277, 520, 519, 477), (281, 540, 501, 497), (311, 588, 579, 535), (349, 675, 664, 567), (353, 704, 675, 543), (433, 847, 780, 741), (487, 917, 900, 849)]

private def wits_13 : List (ℕ × ℕ × ℕ × ℕ) := [(13, 33, 28, 18), (17, 43, 42, 12), (23, 53, 48, 42), (29, 63, 60, 58), (37, 88, 78, 63), (43, 108, 103, 42), (53, 126, 120, 79), (61, 144, 121, 114), (67, 156, 145, 114), (71, 156, 146, 141), (79, 171, 166, 156), (89, 218, 195, 132), (97, 216, 195, 194), (101, 230, 207, 192), (109, 241, 234, 204), (131, 297, 278, 240), (137, 312, 283, 258), (149, 330, 312, 287), (157, 348, 342, 287), (167, 388, 333, 318), (193, 411, 404, 390), (197, 444, 434, 345), (227, 490, 471, 456), (269, 576, 569, 534), (277, 618, 572, 537), (281, 652, 642, 435), (311, 676, 669, 594), (349, 742, 732, 705), (353, 768, 733, 702), (433, 978, 948, 763), (487, 1051, 1050, 936)]

private def wits_25 : List (ℕ × ℕ × ℕ × ℕ) := [(13, 48, 39, 20), (17, 60, 60, 5), (23, 70, 66, 63), (29, 87, 84, 80), (37, 120, 113, 84), (43, 150, 150, 35), (53, 176, 168, 105), (61, 188, 180, 159), (67, 210, 210, 155), (71, 225, 202, 186), (79, 242, 231, 210), (89, 288, 285, 184), (97, 291, 288, 260), (101, 327, 280, 264), (109, 345, 312, 284), (131, 405, 366, 362), (137, 420, 411, 352), (149, 456, 425, 408), (157, 489, 448, 420), (167, 510, 470, 465), (193, 588, 565, 516), (197, 585, 580, 540), (227, 690, 667, 606), (269, 796, 780, 753), (277, 840, 820, 735), (281, 885, 820, 720), (311, 945, 918, 826), (349, 1065, 1056, 892), (353, 1080, 1068, 899), (433, 1320, 1260, 1165), (487, 1425, 1418, 1374)]

private def wits_37 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 33, 20, 18), (13, 68, 30, 27), (17, 62, 60, 57), (23, 96, 94, 39), (29, 110, 99, 96), (37, 147, 138, 100), (43, 168, 150, 133), (53, 204, 179, 174), (61, 227, 222, 192), (67, 258, 248, 195), (71, 279, 240, 226), (79, 353, 318, 72), (89, 327, 312, 298), (97, 369, 344, 306), (101, 372, 358, 333), (109, 402, 388, 357), (131, 498, 483, 392), (137, 511, 486, 444), (149, 555, 546, 464), (157, 594, 564, 491), (167, 660, 618, 463), (193, 696, 671, 666), (197, 710, 693, 672), (227, 826, 819, 744), (269, 1026, 1005, 784), (277, 1032, 965, 918), (281, 1056, 1050, 839), (311, 1121, 1110, 1044), (349, 1294, 1224, 1155), (353, 1312, 1233, 1170), (433, 1590, 1512, 1457), (487, 1772, 1695, 1662)]

private def wits_58 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 33, 32, 27), (13, 71, 69, 0), (17, 87, 83, 48), (23, 108, 107, 87), (29, 147, 140, 87), (37, 165, 164, 159), (43, 229, 201, 120), (53, 273, 227, 192), (61, 297, 275, 228), (67, 316, 309, 255), (71, 331, 324, 279), (79, 381, 369, 284), (89, 452, 417, 285), (97, 499, 489, 240), (101, 480, 427, 423), (109, 524, 519, 381), (131, 609, 576, 541), (137, 697, 588, 507), (149, 705, 667, 588), (157, 729, 699, 640), (167, 775, 741, 684), (193, 892, 867, 783), (197, 912, 867, 817), (227, 1040, 1029, 921), (269, 1239, 1204, 1101), (277, 1272, 1197, 1183), (281, 1255, 1248, 1203), (311, 1389, 1369, 1344), (349, 1615, 1587, 1392), (353, 1632, 1553, 1467), (433, 2007, 1947, 1748), (487, 2271, 2181, 1960)]

private def wits_85 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 48, 31, 30), (13, 84, 78, 35), (17, 97, 90, 84), (23, 129, 120, 118), (29, 157, 156, 150), (37, 213, 210, 164), (43, 261, 238, 180), (53, 318, 315, 196), (61, 346, 315, 312), (67, 370, 363, 336), (71, 396, 375, 362), (79, 456, 410, 393), (89, 480, 479, 462), (97, 570, 544, 423), (101, 600, 509, 498), (109, 605, 588, 546), (131, 738, 720, 629), (137, 762, 761, 660), (149, 834, 795, 748), (157, 845, 834, 828), (167, 969, 948, 730), (193, 1090, 996, 993), (197, 1101, 1050, 992), (227, 1260, 1197, 1166), (269, 1512, 1429, 1350), (277, 1500, 1462, 1461), (281, 1599, 1472, 1410), (311, 1722, 1665, 1576), (349, 1872, 1851, 1850), (353, 1976, 1842, 1815), (433, 2369, 2340, 2202), (487, 2788, 2610, 2361)]

private def wits_91 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 43, 39, 33), (13, 93, 81, 13), (17, 111, 93, 73), (23, 139, 123, 117), (29, 165, 159, 155), (37, 213, 201, 197), (43, 267, 249, 187), (53, 327, 291, 253), (61, 351, 339, 317), (67, 387, 381, 337), (71, 423, 379, 369), (79, 479, 429, 393), (89, 519, 485, 465), (97, 585, 537, 475), (101, 591, 583, 489), (109, 627, 611, 561), (131, 769, 723, 669), (137, 801, 747, 713), (149, 891, 867, 689), (157, 897, 859, 837), (167, 993, 949, 807), (193, 1093, 1083, 1011), (197, 1137, 1135, 975), (227, 1287, 1263, 1199), (269, 1545, 1495, 1401), (277, 1599, 1527, 1447), (281, 1649, 1527, 1461), (311, 1779, 1773, 1579), (349, 1989, 1969, 1803), (353, 1977, 1973, 1881), (433, 2487, 2447, 2211), (487, 2721, 2717, 2607)]

private def wits_130 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 57, 40, 39), (13, 108, 91, 45), (17, 123, 115, 96), (23, 156, 153, 145), (29, 203, 189, 180), (37, 267, 245, 216), (43, 329, 273, 240), (53, 403, 381, 240), (61, 420, 419, 363), (67, 480, 451, 387), (71, 475, 468, 459), (79, 540, 537, 481), (89, 621, 600, 533), (97, 679, 648, 585), (101, 744, 675, 563), (109, 765, 744, 637), (131, 915, 856, 813), (137, 957, 936, 805), (149, 1045, 981, 912), (157, 1071, 1052, 975), (167, 1152, 1079, 1065), (193, 1353, 1305, 1144), (197, 1375, 1287, 1224), (227, 1575, 1553, 1344), (269, 1785, 1784, 1743), (277, 1920, 1859, 1683), (281, 1905, 1831, 1812), (311, 2109, 2107, 1920), (349, 2397, 2325, 2164), (353, 2452, 2385, 2121), (433, 2937, 2860, 2751), (487, 3323, 3171, 3120)]

private def wits_157 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 23, 22, 20), (7, 58, 48, 45), (13, 108, 105, 62), (17, 147, 142, 60), (23, 172, 165, 162), (29, 231, 220, 174), (37, 297, 270, 232), (43, 351, 294, 284), (53, 408, 407, 330), (61, 472, 447, 402), (67, 513, 498, 440), (71, 547, 528, 462), (79, 636, 579, 490), (89, 696, 659, 570), (97, 708, 707, 690), (101, 768, 743, 678), (109, 834, 785, 744), (131, 953, 948, 942), (137, 1021, 1014, 936), (149, 1098, 1088, 1047), (157, 1233, 1160, 1002), (167, 1269, 1234, 1116), (193, 1458, 1448, 1275), (197, 1521, 1494, 1244), (227, 1688, 1647, 1590), (269, 2034, 1960, 1839), (277, 2110, 2097, 1788), (281, 2070, 2056, 1971), (311, 2330, 2304, 2109), (349, 2568, 2542, 2463), (353, 2691, 2604, 2354), (433, 3238, 3180, 2973), (487, 3620, 3558, 3387)]

private def wits_235 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 31, 25, 23), (7, 79, 57, 45), (13, 165, 81, 77), (17, 159, 147, 145), (23, 239, 237, 105), (29, 273, 255, 241), (37, 369, 323, 285), (43, 399, 375, 367), (53, 501, 485, 417), (61, 561, 533, 525), (67, 615, 609, 553), (71, 651, 647, 585), (79, 853, 849, 135), (89, 795, 791, 777), (97, 911, 837, 825), (101, 943, 915, 819), (109, 991, 975, 927), (131, 1247, 1125, 1101), (137, 1239, 1213, 1185), (149, 1371, 1337, 1245), (157, 1463, 1455, 1239), (167, 1553, 1515, 1359), (193, 1773, 1769, 1575), (197, 1809, 1765, 1653), (227, 2067, 2055, 1901), (269, 2523, 2445, 2159), (277, 2583, 2549, 2205), (281, 2563, 2475, 2421), (311, 2839, 2817, 2595), (349, 3161, 3135, 2967), (353, 3279, 3175, 2907), (433, 4011, 3987, 3475), (487, 4533, 4335, 4049)]

private def wits_307 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 31, 31, 29), (7, 81, 69, 61), (13, 149, 141, 99), (17, 199, 171, 141), (23, 249, 229, 219), (29, 321, 295, 261), (37, 417, 405, 287), (43, 471, 441, 389), (53, 593, 567, 435), (61, 695, 639, 501), (67, 717, 697, 615), (71, 753, 717, 683), (79, 839, 825, 729), (89, 975, 891, 829), (97, 1047, 1015, 873), (101, 1035, 1019, 1011), (109, 1135, 1101, 1071), (131, 1363, 1353, 1257), (137, 1419, 1379, 1359), (149, 1557, 1553, 1407), (157, 1697, 1695, 1347), (167, 1737, 1723, 1605), (193, 1995, 1983, 1877), (197, 2073, 1997, 1905), (227, 2391, 2351, 2139), (269, 2871, 2719, 2565), (277, 2855, 2817, 2733), (281, 2887, 2847, 2793), (311, 3191, 3171, 3075), (349, 3593, 3573, 3423), (353, 3639, 3591, 3481), (433, 4483, 4455, 4197), (487, 5061, 5021, 4689)]

private def wits_357 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 38, 37, 20), (7, 79, 76, 74), (13, 164, 149, 106), (17, 230, 212, 73), (23, 272, 262, 215), (29, 340, 331, 274), (37, 440, 418, 347), (43, 538, 485, 368), (53, 611, 566, 556), (61, 718, 643, 632), (67, 776, 739, 674), (71, 793, 778, 752), (79, 890, 884, 809), (89, 1034, 1000, 871), (97, 1112, 1087, 970), (101, 1124, 1091, 1090), (109, 1219, 1216, 1130), (131, 1490, 1411, 1384), (137, 1544, 1511, 1426), (149, 1700, 1699, 1466), (157, 1780, 1718, 1637), (167, 1847, 1810, 1808), (193, 2201, 2116, 1994), (197, 2290, 2243, 1892), (227, 2540, 2522, 2363), (269, 3026, 2995, 2776), (277, 3035, 3032, 2998), (281, 3274, 2960, 2951), (311, 3446, 3391, 3340), (349, 3886, 3875, 3656), (353, 3916, 3914, 3719), (433, 4897, 4850, 4408), (487, 5398, 5360, 5177)]

private def wits_397 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 40, 38, 23), (7, 88, 78, 75), (13, 175, 138, 132), (17, 219, 206, 156), (23, 293, 258, 240), (29, 360, 354, 281), (37, 456, 449, 366), (43, 558, 492, 425), (53, 615, 612, 602), (61, 711, 704, 690), (67, 824, 759, 726), (71, 846, 845, 756), (79, 939, 916, 870), (89, 1092, 1018, 957), (97, 1248, 1050, 1037), (101, 1191, 1154, 1140), (109, 1287, 1242, 1232), (131, 1623, 1482, 1408), (137, 1716, 1614, 1379), (149, 1836, 1674, 1625), (157, 1926, 1876, 1599), (167, 1984, 1926, 1851), (193, 2274, 2229, 2156), (197, 2361, 2316, 2114), (227, 2706, 2639, 2484), (269, 3124, 3105, 3054), (277, 3318, 3233, 3000), (281, 3336, 3189, 3170), (311, 3722, 3573, 3432), (349, 4191, 3996, 3850), (353, 4120, 4083, 3978), (433, 5226, 5176, 4509), (487, 5760, 5733, 5302)]

private def wits_445 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 40, 38, 31), (7, 96, 90, 67), (13, 186, 172, 105), (17, 228, 205, 186), (23, 296, 285, 258), (29, 375, 364, 318), (37, 471, 470, 408), (43, 570, 561, 428), (53, 682, 660, 591), (61, 778, 744, 705), (67, 849, 800, 798), (71, 902, 885, 804), (79, 1040, 1029, 798), (89, 1109, 1092, 1050), (97, 1219, 1212, 1110), (101, 1302, 1260, 1121), (109, 1398, 1321, 1260), (131, 1695, 1574, 1512), (137, 1750, 1701, 1548), (149, 1860, 1854, 1727), (157, 2028, 1911, 1790), (167, 2160, 2062, 1869), (193, 2397, 2340, 2314), (197, 2505, 2502, 2176), (227, 2812, 2775, 2706), (269, 3350, 3273, 3204), (277, 3505, 3444, 3162), (281, 3438, 3424, 3405), (311, 3810, 3797, 3756), (349, 4297, 4260, 4194), (353, 4410, 4347, 4136), (433, 5524, 5202, 5085), (487, 6050, 6003, 5736)]

private def wits_802 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 53, 53, 40), (7, 132, 115, 93), (13, 248, 225, 153), (17, 303, 287, 240), (23, 399, 396, 329), (29, 501, 484, 435), (37, 624, 611, 579), (43, 771, 669, 664), (53, 924, 861, 811), (61, 1008, 997, 987), (67, 1111, 1104, 1071), (71, 1191, 1151, 1140), (79, 1352, 1293, 1227), (89, 1539, 1461, 1360), (97, 1663, 1632, 1455), (101, 1708, 1707, 1533), (109, 1848, 1783, 1713), (131, 2232, 2193, 1993), (137, 2315, 2268, 2133), (149, 2595, 2389, 2316), (157, 2597, 2595, 2508), (167, 2853, 2835, 2488), (193, 3189, 3181, 3096), (197, 3333, 3275, 3048), (227, 3804, 3719, 3609), (269, 4473, 4447, 4272), (277, 4611, 4491, 4484), (281, 4683, 4683, 4412), (311, 5253, 5112, 4883), (349, 5844, 5821, 5445), (353, 5847, 5772, 5695), (433, 7245, 7028, 6963), (487, 8225, 8028, 7623)]

private def wits_1258 : List (ℕ × ℕ × ℕ × ℕ) := [(3, 68, 67, 47), (7, 145, 144, 141), (13, 315, 264, 209), (17, 401, 381, 240), (23, 488, 477, 447), (29, 627, 585, 568), (37, 787, 753, 732), (43, 1007, 912, 693), (53, 1176, 1039, 1035), (61, 1323, 1305, 1108), (67, 1428, 1397, 1287), (71, 1516, 1509, 1329), (79, 1684, 1671, 1491), (89, 1884, 1849, 1731), (97, 2121, 2109, 1700), (101, 2132, 2115, 1953), (109, 2292, 2247, 2155), (131, 2828, 2775, 2427), (137, 2827, 2817, 2772), (149, 3251, 3216, 2649), (157, 3359, 3219, 3060), (167, 3492, 3467, 3297), (193, 4151, 4029, 3660), (197, 4144, 3981, 3975), (227, 4753, 4677, 4512), (269, 5652, 5553, 5315), (277, 5748, 5743, 5523), (281, 6039, 5896, 5301), (311, 6545, 6387, 6168), (349, 7172, 7143, 7125), (353, 7505, 7344, 6819), (433, 8915, 8889, 8796), (487, 10211, 10209, 9480)]

private def witsM1_0 : List (ℕ × ℕ × ℕ × ℕ) := [
  (37, 27, 24, 8), (41, 24, 24, 23), (43, 30, 30, 7), (47, 34, 27, 18), (53, 36, 28, 27), (59, 41, 30, 30), (61, 43, 36, 24), (67, 42, 42, 31),
  (71, 46, 45, 30), (73, 48, 44, 33), (79, 66, 42, 11), (83, 54, 47, 42), (89, 60, 55, 36), (97, 60, 60, 47), (101, 69, 56, 48), (103, 67, 66, 42),
  (107, 66, 62, 57), (109, 72, 69, 44), (113, 72, 72, 49), (127, 91, 78, 42), (131, 90, 90, 31), (137, 88, 84, 63), (139, 87, 86, 66), (149, 96, 84, 77),
  (151, 99, 90, 70), (157, 104, 93, 72), (163, 102, 98, 81), (167, 102, 94, 93), (173, 108, 99, 92), (179, 114, 111, 82), (181, 109, 108, 96), (191, 126, 123, 74),
  (193, 132, 132, 49), (197, 117, 116, 108), (211, 126, 126, 113), (223, 138, 133, 114), (227, 142, 138, 111), (239, 149, 138, 126), (241, 156, 156, 97), (251, 154, 153, 126),
  (257, 153, 148, 144), (269, 180, 156, 125), (271, 165, 154, 150), (277, 168, 164, 147), (281, 177, 164, 144), (283, 183, 166, 138), (293, 189, 168, 148), (307, 198, 186, 143),
  (311, 198, 194, 141), (313, 196, 177, 168), (317, 195, 192, 160), (331, 214, 183, 174), (337, 207, 192, 184), (347, 202, 201, 198), (349, 236, 213, 144), (353, 223, 216, 168),
  (359, 234, 195, 190), (367, 219, 218, 198), (379, 231, 226, 198), (389, 240, 236, 195), (397, 253, 228, 204), (401, 273, 256, 144), (409, 252, 239, 216), (421, 259, 252, 216),
  (431, 261, 258, 226), (433, 264, 252, 233), (439, 286, 270, 195), (443, 263, 258, 246), (449, 276, 271, 228), (457, 276, 263, 252), (463, 283, 282, 234), (479, 286, 282, 261),
  (487, 306, 282, 253), (491, 306, 294, 247), (499, 303, 294, 266), (503, 298, 291, 282), (509, 309, 288, 284), (521, 321, 300, 280), (541, 316, 312, 309), (547, 326, 318, 303),
  (563, 342, 337, 294), (571, 330, 330, 329), (587, 362, 354, 297), (593, 348, 343, 336), (599, 378, 354, 301), (601, 375, 340, 324), (607, 363, 346, 342), (613, 368, 357, 336),
  (617, 383, 348, 336), (641, 384, 380, 345), (643, 417, 382, 306), (647, 397, 390, 330), (653, 408, 364, 357), (659, 390, 385, 366), (661, 405, 400, 336), (691, 414, 414, 367),
  (701, 424, 408, 381), (709, 448, 396, 381), (733, 456, 437, 372), (751, 462, 459, 374), (757, 469, 432, 408), (761, 463, 456, 396), (769, 456, 455, 420), (773, 468, 456, 413),
  (787, 462, 454, 447), (809, 496, 471, 432), (811, 494, 471, 438), (821, 525, 504, 380), (823, 498, 490, 435), (827, 534, 487, 402), (829, 496, 483, 456), (853, 516, 507, 452),
  (857, 520, 495, 468), (877, 508, 507, 504), (881, 532, 504, 489), (883, 522, 513, 494), (887, 531, 522, 482), (911, 542, 534, 501), (919, 550, 531, 510), (937, 576, 532, 513),
  (941, 576, 552, 499), (947, 570, 570, 497), (953, 584, 537, 528), (977, 588, 567, 536), (997, 603, 600, 520), (1009, 604, 576, 567), (1013, 612, 608, 531), (1019, 618, 594, 551),
  (1021, 644, 621, 492), (1031, 654, 634, 483), (1033, 609, 592, 588), (1051, 630, 615, 574), (1087, 678, 619, 582), (1091, 642, 641, 606), (1093, 652, 651, 588), (1097, 672, 656, 567),
  (1103, 678, 670, 555), (1109, 660, 659, 600), (1117, 696, 693, 532), (1129, 671, 648, 636), (1151, 699, 674, 618), (1153, 672, 665, 660), (1163, 711, 682, 618), (1171, 714, 714, 593),
  (1223, 738, 701, 678), (1229, 771, 708, 644), (1231, 774, 731, 618), (1237, 752, 696, 693), (1249, 744, 744, 673), (1277, 768, 757, 684), (1289, 768, 759, 704), (1297, 777, 756, 712),
  (1301, 816, 796, 627), (1303, 794, 738, 723), (1307, 774, 762, 727), (1319, 810, 765, 706), (1321, 792, 759, 736), (1327, 805, 798, 690), (1381, 832, 816, 741), (1399, 819, 806, 798),
  (1409, 876, 816, 743), (1429, 864, 828, 781), (1433, 876, 848, 753), (1453, 867, 852, 796), (1471, 891, 878, 774), (1481, 904, 897, 756), (1483, 921, 898, 738), (1487, 918, 891, 758),
  (1489, 864, 860, 855), (1511, 882, 874, 861), (1543, 931, 882, 858), (1549, 972, 899, 804), (1553, 913, 912, 864), (1559, 942, 934, 819), (1567, 933, 910, 870), (1571, 954, 895, 870),
  (1597, 957, 912, 896), (1601, 928, 924, 921), (1609, 972, 924, 889), (1613, 987, 984, 812), (1621, 996, 960, 845), (1637, 984, 957, 892), (1657, 1007, 960, 900), (1667, 975, 970, 942),
  (1699, 1014, 993, 934), (1723, 1062, 1031, 882), (1733, 1021, 1008, 972), (1741, 1044, 1021, 948), (1747, 1038, 1009, 978), (1753, 1073, 1044, 912), (1777, 1076, 1068, 927), (1789, 1077, 1024, 996),
  (1801, 1056, 1047, 1016), (1823, 1077, 1050, 1030), (1831, 1101, 1066, 1002), (1847, 1078, 1062, 1059), (1871, 1179, 1126, 918), (1879, 1114, 1101, 1038), (1913, 1120, 1113, 1080), (1931, 1143, 1134, 1066),
  (1933, 1155, 1100, 1092), (1949, 1176, 1155, 1040), (1973, 1197, 1188, 1024), (1993, 1183, 1152, 1116), (1997, 1232, 1188, 1029), (2011, 1210, 1161, 1110), (2017, 1223, 1152, 1116), (2027, 1209, 1182, 1118)
]

private def witsM1_1 : List (ℕ × ℕ × ℕ × ℕ) := [
  (2083, 1230, 1210, 1167), (2099, 1242, 1199, 1194), (2111, 1254, 1227, 1174), (2113, 1280, 1260, 1113), (2129, 1264, 1257, 1164), (2137, 1256, 1233, 1212), (2141, 1293, 1284, 1124), (2153, 1321, 1272, 1128),
  (2161, 1320, 1239, 1180), (2207, 1302, 1298, 1221), (2213, 1284, 1277, 1272), (2221, 1371, 1296, 1172), (2239, 1386, 1338, 1141), (2287, 1333, 1326, 1302), (2311, 1386, 1325, 1290), (2333, 1404, 1323, 1312),
  (2341, 1416, 1413, 1216), (2357, 1428, 1404, 1243), (2377, 1380, 1377, 1360), (2381, 1416, 1363, 1344), (2389, 1436, 1413, 1284), (2393, 1428, 1416, 1297), (2417, 1455, 1408, 1320), (2423, 1442, 1437, 1314),
  (2459, 1431, 1422, 1406), (2467, 1506, 1457, 1302), (2531, 1551, 1442, 1386), (2539, 1497, 1466, 1434), (2549, 1563, 1524, 1316), (2557, 1536, 1448, 1443), (2593, 1560, 1520, 1407), (2609, 1556, 1512, 1449),
  (2617, 1551, 1528, 1452), (2621, 1584, 1532, 1419), (2633, 1572, 1508, 1479), (2647, 1578, 1530, 1475), (2663, 1590, 1587, 1430), (2671, 1618, 1611, 1386), (2687, 1634, 1557, 1458), (2711, 1618, 1581, 1494),
  (2719, 1650, 1630, 1419), (2753, 1657, 1596, 1512), (2777, 1660, 1620, 1527), (2789, 1664, 1605, 1560), (2797, 1672, 1587, 1584), (2801, 1692, 1631, 1524), (2833, 1728, 1681, 1488), (2837, 1677, 1632, 1604),
  (2857, 1692, 1692, 1561), (2861, 1736, 1677, 1536), (2939, 1746, 1734, 1607), (2963, 1743, 1726, 1662), (2971, 1785, 1746, 1610), (3001, 1777, 1716, 1704), (3037, 1813, 1776, 1668), (3041, 1767, 1764, 1736),
  (3049, 1764, 1764, 1753), (3061, 1848, 1824, 1621), (3089, 1924, 1812, 1599), (3119, 1845, 1806, 1750), (3167, 1846, 1842, 1797), (3191, 1886, 1866, 1773), (3229, 1971, 1932, 1676), (3253, 1932, 1869, 1832),
  (3257, 1943, 1884, 1812), (3301, 1941, 1892, 1884), (3313, 1968, 1896, 1873), (3329, 1968, 1916, 1881), (3371, 1994, 1962, 1881), (3467, 2009, 1998, 1998), (3517, 2067, 2028, 1996), (3529, 2112, 2079, 1916),
  (3533, 2064, 2043, 2012), (3541, 2120, 2016, 1995), (3557, 2133, 2068, 1956), (3581, 2136, 2091, 1972), (3593, 2100, 2068, 2055), (3623, 2106, 2102, 2067), (3631, 2106, 2101, 2082), (3671, 2179, 2154, 2022),
  (3719, 2226, 2131, 2082), (3727, 2178, 2154, 2123), (3761, 2244, 2188, 2079), (3769, 2232, 2151, 2144), (3793, 2272, 2217, 2076), (3797, 2259, 2168, 2148), (3821, 2264, 2181, 2172), (3833, 2312, 2196, 2127),
  (3853, 2268, 2267, 2136), (3907, 2271, 2258, 2238), (3923, 2305, 2298, 2190), (3931, 2361, 2266, 2178), (3947, 2343, 2254, 2238), (4021, 2400, 2340, 2221)
]

private def witsM1_2 : List (ℕ × ℕ × ℕ × ℕ) := [
  (4049, 2400, 2385, 2224), (4057, 2472, 2392, 2151), (4073, 2424, 2408, 2217), (4093, 2428, 2376, 2283), (4129, 2415, 2396, 2340), (4133, 2508, 2365, 2280), (4159, 2469, 2418, 2314), (4231, 2494, 2451, 2382),
  (4271, 2502, 2469, 2426), (4297, 2553, 2452, 2436), (4337, 2556, 2492, 2463), (4349, 2580, 2549, 2400), (4357, 2627, 2592, 2316), (4373, 2565, 2548, 2460), (4397, 2587, 2532, 2496), (4409, 2656, 2607, 2364),
  (4451, 2686, 2538, 2481), (4483, 2703, 2682, 2366), (4507, 2706, 2622, 2473), (4523, 2718, 2622, 2489), (4547, 2682, 2662, 2529), (4597, 2752, 2748, 2451), (4621, 2776, 2748, 2469), (4637, 2752, 2688, 2589),
  (4649, 2751, 2660, 2640), (4657, 2832, 2705, 2520), (4673, 2745, 2700, 2648), (4751, 2814, 2789, 2622), (4759, 2835, 2770, 2634), (4783, 2838, 2822, 2619), (4799, 2826, 2770, 2715), (4831, 2859, 2846, 2658),
  (4889, 2940, 2880, 2639), (4909, 2904, 2829, 2768), (4933, 2883, 2880, 2780), (4937, 2871, 2848, 2832), (4957, 2916, 2837, 2832), (4969, 2928, 2924, 2751), (4973, 2956, 2868, 2787), (4993, 2932, 2895, 2820),
  (5051, 2982, 2919, 2846), (5059, 3018, 3009, 2726), (5099, 2994, 2934, 2903), (5107, 2982, 2961, 2902), (5147, 3102, 2969, 2838), (5209, 3084, 3040, 2895), (5233, 3136, 3087, 2832), (5237, 3168, 3061, 2832),
  (5261, 3120, 3064, 2925), (5273, 3057, 3052, 3024), (5281, 3108, 3076, 2961), (5297, 3128, 3060, 2985), (5309, 3221, 3096, 2868), (5399, 3186, 3142, 3021), (5407, 3138, 3134, 3093), (5431, 3258, 3091, 3054),
  (5471, 3214, 3162, 3099), (5521, 3324, 3263, 2964), (5557, 3213, 3208, 3204), (5569, 3348, 3324, 2959), (5573, 3339, 3292, 3012), (5581, 3276, 3248, 3141), (5683, 3378, 3246, 3217), (5779, 3402, 3374, 3231),
  (5849, 3465, 3340, 3324), (5857, 3468, 3417, 3256), (5861, 3420, 3395, 3336), (5869, 3421, 3396, 3348), (5881, 3496, 3399, 3288), (5897, 3492, 3423, 3296), (5953, 3513, 3444, 3352)
]

private def witsM1_3 : List (ℕ × ℕ × ℕ × ℕ) := [
  (6047, 3547, 3546, 3378), (6079, 3606, 3578, 3339), (6197, 3605, 3600, 3528), (6217, 3681, 3612, 3472), (6221, 3611, 3588, 3576), (6229, 3736, 3603, 3444), (6257, 3657, 3600, 3580), (6269, 3776, 3549, 3528),
  (6277, 3668, 3651, 3552), (6379, 3742, 3714, 3591), (6427, 3815, 3810, 3498), (6451, 3834, 3674, 3663), (6553, 3876, 3808, 3663), (6569, 3844, 3801, 3732), (6577, 3908, 3831, 3648), (6581, 3888, 3876, 3629),
  (6637, 3867, 3852, 3776), (6719, 3963, 3906, 3766), (6791, 4046, 3891, 3822), (6917, 4125, 3960, 3892), (6949, 4076, 4011, 3948), (6961, 4104, 4073, 3876), (6977, 4164, 4047, 3868), (7297, 4304, 4263, 4068),
  (7309, 4272, 4211, 4176), (7321, 4279, 4260, 4140), (7333, 4317, 4300, 4080), (7349, 4389, 4172, 4164), (7487, 4398, 4373, 4194), (7649, 4519, 4488, 4236), (7669, 4443, 4436, 4404), (7673, 4473, 4464, 4352),
  (7681, 4504, 4416, 4383), (7717, 4572, 4459, 4332), (7867, 4617, 4526, 4482), (7883, 4662, 4551, 4438), (7907, 4650, 4593, 4450)
]

private def witsM1_4 : List (ℕ × ℕ × ℕ × ℕ) := [
  (8053, 4768, 4653, 4524), (8069, 4707, 4684, 4584), (8081, 4788, 4724, 4479), (8089, 4761, 4656, 4592), (8093, 4725, 4660, 4632), (8101, 4827, 4656, 4544), (8231, 4842, 4739, 4674), (8263, 4902, 4733, 4674),
  (8287, 4902, 4763, 4686), (8429, 4896, 4891, 4812), (8461, 5004, 4987, 4656), (8501, 4971, 4928, 4824), (8627, 5094, 5007, 4838), (8699, 5046, 5022, 4999), (8837, 5172, 5112, 5021), (8849, 5196, 5128, 5001),
  (8861, 5171, 5124, 5052), (8893, 5196, 5192, 5013), (9103, 5397, 5370, 4990), (9241, 5520, 5241, 5240), (9257, 5385, 5368, 5280), (9277, 5508, 5421, 5132), (9281, 5556, 5465, 5040), (9293, 5508, 5396, 5187),
  (9467, 5490, 5490, 5417), (9491, 5647, 5394, 5394), (9677, 5748, 5691, 5312), (9689, 5724, 5684, 5367), (9697, 5656, 5607, 5532), (9721, 5649, 5616, 5572), (9887, 5787, 5742, 5594)
]

private def witsM1_5 : List (ℕ × ℕ × ℕ × ℕ) := [
  (10133, 5957, 5844, 5748), (10141, 5960, 5916, 5685), (10331, 6039, 6038, 5814), (10589, 6300, 6195, 5836), (10799, 6294, 6283, 6126), (11243, 6618, 6554, 6297), (11251, 6534, 6506, 6447), (11489, 6744, 6719, 6432),
  (11719, 6906, 6870, 6515), (11933, 7197, 6912, 6544), (11941, 6960, 6941, 6780), (11953, 7012, 6921, 6768)
]

private def witsM1_6 : List (ℕ × ℕ × ℕ × ℕ) := [
  (12421, 7352, 7176, 6981), (12433, 7392, 7313, 6816), (12671, 7458, 7354, 7131), (12917, 7629, 7452, 7288)
]

private lemma all_certs_ok :
    cfg_5.checkAlg = true ∧
    cfg_10.checkAlg = true ∧
    cfg_13.checkAlg = true ∧
    cfg_25.checkAlg = true ∧
    cfg_37.checkAlg = true ∧
    cfg_58.checkAlg = true ∧
    cfg_85.checkAlg = true ∧
    cfg_91.checkAlg = true ∧
    cfg_130.checkAlg = true ∧
    cfg_157.checkAlg = true ∧
    cfg_235.checkAlg = true ∧
    cfg_307.checkAlg = true ∧
    cfg_357.checkAlg = true ∧
    cfg_397.checkAlg = true ∧
    cfg_445.checkAlg = true ∧
    cfg_802.checkAlg = true ∧
    cfg_1258.checkAlg = true ∧
    scanRange 5 75 90 100 smallPrimes25 300 3 1 wits_5 = true ∧
    scanRange 10 75 90 100 smallPrimes25 300 3 1 wits_10 = true ∧
    scanRange 13 75 90 100 smallPrimes25 300 3 1 wits_13 = true ∧
    scanRange 25 75 90 100 smallPrimes25 300 3 1 wits_25 = true ∧
    scanRange 37 75 90 100 smallPrimes25 300 3 1 wits_37 = true ∧
    scanRange 58 75 90 100 smallPrimes25 300 3 1 wits_58 = true ∧
    scanRange 85 75 90 100 smallPrimes25 300 3 1 wits_85 = true ∧
    scanRange 91 75 90 100 smallPrimes25 300 3 1 wits_91 = true ∧
    scanRange 130 75 90 100 smallPrimes25 300 3 1 wits_130 = true ∧
    scanRange 157 75 90 100 smallPrimes25 300 3 1 wits_157 = true ∧
    scanRange 235 75 90 100 smallPrimes25 300 3 1 wits_235 = true ∧
    scanRange 307 75 90 100 smallPrimes25 300 3 1 wits_307 = true ∧
    scanRange 357 75 90 100 smallPrimes25 300 3 1 wits_357 = true ∧
    scanRange 397 75 90 100 smallPrimes25 300 3 1 wits_397 = true ∧
    scanRange 445 75 90 100 smallPrimes25 300 3 1 wits_445 = true ∧
    scanRange 802 75 90 100 smallPrimes25 300 3 1 wits_802 = true ∧
    scanRange 1258 75 90 100 smallPrimes25 300 3 1 wits_1258 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 37 5 witsM1_0 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 2037 41 witsM1_1 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 4037 58 witsM1_2 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 6037 71 witsM1_3 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 8037 82 witsM1_4 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 10037 91 witsM1_5 = true ∧
    scanRange 1 8381 8698 10000 smallPrimes127 1000 12037 100 witsM1_6 = true := by
  have ha_5 : cfg_5.checkAlg = true := by decide +kernel
  have ha_10 : cfg_10.checkAlg = true := by decide +kernel
  have ha_13 : cfg_13.checkAlg = true := by decide +kernel
  have ha_25 : cfg_25.checkAlg = true := by decide +kernel
  have ha_37 : cfg_37.checkAlg = true := by decide +kernel
  have ha_58 : cfg_58.checkAlg = true := by decide +kernel
  have ha_85 : cfg_85.checkAlg = true := by decide +kernel
  have ha_91 : cfg_91.checkAlg = true := by decide +kernel
  have ha_130 : cfg_130.checkAlg = true := by decide +kernel
  have ha_157 : cfg_157.checkAlg = true := by decide +kernel
  have ha_235 : cfg_235.checkAlg = true := by decide +kernel
  have ha_307 : cfg_307.checkAlg = true := by decide +kernel
  have ha_357 : cfg_357.checkAlg = true := by decide +kernel
  have ha_397 : cfg_397.checkAlg = true := by decide +kernel
  have ha_445 : cfg_445.checkAlg = true := by decide +kernel
  have ha_802 : cfg_802.checkAlg = true := by decide +kernel
  have ha_1258 : cfg_1258.checkAlg = true := by decide +kernel
  have hs_5 : scanRange 5 75 90 100 smallPrimes25 300 3 1 wits_5 = true := by decide +kernel
  have hs_10 : scanRange 10 75 90 100 smallPrimes25 300 3 1 wits_10 = true := by decide +kernel
  have hs_13 : scanRange 13 75 90 100 smallPrimes25 300 3 1 wits_13 = true := by decide +kernel
  have hs_25 : scanRange 25 75 90 100 smallPrimes25 300 3 1 wits_25 = true := by decide +kernel
  have hs_37 : scanRange 37 75 90 100 smallPrimes25 300 3 1 wits_37 = true := by decide +kernel
  have hs_58 : scanRange 58 75 90 100 smallPrimes25 300 3 1 wits_58 = true := by decide +kernel
  have hs_85 : scanRange 85 75 90 100 smallPrimes25 300 3 1 wits_85 = true := by decide +kernel
  have hs_91 : scanRange 91 75 90 100 smallPrimes25 300 3 1 wits_91 = true := by decide +kernel
  have hs_130 : scanRange 130 75 90 100 smallPrimes25 300 3 1 wits_130 = true := by decide +kernel
  have hs_157 : scanRange 157 75 90 100 smallPrimes25 300 3 1 wits_157 = true := by decide +kernel
  have hs_235 : scanRange 235 75 90 100 smallPrimes25 300 3 1 wits_235 = true := by decide +kernel
  have hs_307 : scanRange 307 75 90 100 smallPrimes25 300 3 1 wits_307 = true := by decide +kernel
  have hs_357 : scanRange 357 75 90 100 smallPrimes25 300 3 1 wits_357 = true := by decide +kernel
  have hs_397 : scanRange 397 75 90 100 smallPrimes25 300 3 1 wits_397 = true := by decide +kernel
  have hs_445 : scanRange 445 75 90 100 smallPrimes25 300 3 1 wits_445 = true := by decide +kernel
  have hs_802 : scanRange 802 75 90 100 smallPrimes25 300 3 1 wits_802 = true := by decide +kernel
  have hs_1258 : scanRange 1258 75 90 100 smallPrimes25 300 3 1 wits_1258 = true := by decide +kernel
  have hm1_0 : scanRange 1 8381 8698 10000 smallPrimes127 1000 37 5 witsM1_0 = true := by decide +kernel
  have hm1_1 : scanRange 1 8381 8698 10000 smallPrimes127 1000 2037 41 witsM1_1 = true := by decide +kernel
  have hm1_2 : scanRange 1 8381 8698 10000 smallPrimes127 1000 4037 58 witsM1_2 = true := by decide +kernel
  have hm1_3 : scanRange 1 8381 8698 10000 smallPrimes127 1000 6037 71 witsM1_3 = true := by decide +kernel
  have hm1_4 : scanRange 1 8381 8698 10000 smallPrimes127 1000 8037 82 witsM1_4 = true := by decide +kernel
  have hm1_5 : scanRange 1 8381 8698 10000 smallPrimes127 1000 10037 91 witsM1_5 = true := by decide +kernel
  have hm1_6 : scanRange 1 8381 8698 10000 smallPrimes127 1000 12037 100 witsM1_6 = true := by decide +kernel
  exact ⟨ha_5, ⟨ha_10, ⟨ha_13, ⟨ha_25, ⟨ha_37, ⟨ha_58, ⟨ha_85, ⟨ha_91, ⟨ha_130, ⟨ha_157, ⟨ha_235, ⟨ha_307, ⟨ha_357, ⟨ha_397, ⟨ha_445, ⟨ha_802, ⟨ha_1258, ⟨hs_5, ⟨hs_10, ⟨hs_13, ⟨hs_25, ⟨hs_37, ⟨hs_58, ⟨hs_85, ⟨hs_91, ⟨hs_130, ⟨hs_157, ⟨hs_235, ⟨hs_307, ⟨hs_357, ⟨hs_397, ⟨hs_445, ⟨hs_802, ⟨hs_1258, ⟨hm1_0, ⟨hm1_1, ⟨hm1_2, ⟨hm1_3, ⟨hm1_4, ⟨hm1_5, hm1_6⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private lemma solve_cfg_case {cfg : MCfg} {ws : List (ℕ × ℕ × ℕ × ℕ)}
    (halg : cfg.checkAlg = true)
    (hsc : scanRange cfg.m 75 90 100 smallPrimes25 300 3 1 ws = true)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hbig : 1258 < cfg.m * p ^ 2) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ cfg.m * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      148 * (x - z) ^ 2 ≤ 81 * (cfg.m * p ^ 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hge : 600 ≤ p
  · obtain ⟨a, hlo, hhi, h0, h4, h7⟩ := exists_good_a_wide hodd hge
    exact cfg.sound_of_good_a halg hlo hhi h0 h4 h7
  · have hnd := noDivBelow_of_prime hp smallPrimes25 smallPrimes25_ge2
    have hi : (p - 3) / 2 < 300 := by omega
    have hpeq : 3 + 2 * ((p - 3) / 2) = p := by omega
    have hres := scanRange_sound cfg.m 75 90 100 smallPrimes25 300 3 1 ws hsc ((p - 3) / 2) hi
    rw [hpeq] at hres
    rcases hres hbig hnd with ⟨a, hlo, hhi, h0, h4, h7⟩ | hdone
    · exact cfg.sound_of_good_a halg hlo hhi h0 h4 h7
    · exact hdone

private lemma solve_m1_chunk (p0 a0 : ℕ) (ws : List (ℕ × ℕ × ℕ × ℕ))
    (hscan : scanRange 1 8381 8698 10000 smallPrimes127 1000 p0 a0 ws = true)
    {p : ℕ} (hodd : p % 2 = 1) (hbig : 1258 < 1 * p ^ 2)
    (hnd : noDivBelow p smallPrimes127 = true)
    (hp0_odd : p0 % 2 = 1) (hge : p0 ≤ p) (hlt : p < p0 + 2000) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 1 * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      148 * (x - z) ^ 2 ≤ 81 * (1 * p ^ 2) := by
  have hi : (p - p0) / 2 < 1000 := by omega
  have hpeq : p0 + 2 * ((p - p0) / 2) = p := by omega
  have hres := scanRange_sound 1 8381 8698 10000 smallPrimes127 1000 p0 a0 ws hscan ((p - p0) / 2) hi
  rw [hpeq] at hres
  rcases hres hbig hnd with ⟨a, hlo, hhi, h0, h4, h7⟩ | hdone
  · exact m1_of_good_a hlo hhi h0 h4 h7
  · exact hdone

private lemma solve_m1_case
    (hm1_0 : scanRange 1 8381 8698 10000 smallPrimes127 1000 37 5 witsM1_0 = true)
    (hm1_1 : scanRange 1 8381 8698 10000 smallPrimes127 1000 2037 41 witsM1_1 = true)
    (hm1_2 : scanRange 1 8381 8698 10000 smallPrimes127 1000 4037 58 witsM1_2 = true)
    (hm1_3 : scanRange 1 8381 8698 10000 smallPrimes127 1000 6037 71 witsM1_3 = true)
    (hm1_4 : scanRange 1 8381 8698 10000 smallPrimes127 1000 8037 82 witsM1_4 = true)
    (hm1_5 : scanRange 1 8381 8698 10000 smallPrimes127 1000 10037 91 witsM1_5 = true)
    (hm1_6 : scanRange 1 8381 8698 10000 smallPrimes127 1000 12037 100 witsM1_6 = true)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hbig : 1258 < 1 * p ^ 2) :
    ∃ x y z : ℕ, z ≤ y ∧ y ≤ x ∧ 1 * p ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 ∧
      148 * (x - z) ^ 2 ≤ 81 * (1 * p ^ 2) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hp36 : 36 ≤ p := by nlinarith only [hbig]
  have hp37 : 37 ≤ p := by omega
  by_cases hge : 14000 ≤ p
  · obtain ⟨a, hlo, hhi, h0, h4, h7⟩ := exists_good_a_m1 hodd hge
    exact m1_of_good_a hlo hhi h0 h4 h7
  · have hnd := noDivBelow_of_prime hp smallPrimes127 smallPrimes127_ge2
    by_cases hc0 : p < 2037
    · exact solve_m1_chunk 37 5 witsM1_0 hm1_0 hodd hbig hnd (by decide) (by omega) (by omega)
    · by_cases hc1 : p < 4037
      · exact solve_m1_chunk 2037 41 witsM1_1 hm1_1 hodd hbig hnd (by decide) (by omega) (by omega)
      · by_cases hc2 : p < 6037
        · exact solve_m1_chunk 4037 58 witsM1_2 hm1_2 hodd hbig hnd (by decide) (by omega) (by omega)
        · by_cases hc3 : p < 8037
          · exact solve_m1_chunk 6037 71 witsM1_3 hm1_3 hodd hbig hnd (by decide) (by omega) (by omega)
          · by_cases hc4 : p < 10037
            · exact solve_m1_chunk 8037 82 witsM1_4 hm1_4 hodd hbig hnd (by decide) (by omega) (by omega)
            · by_cases hc5 : p < 12037
              · exact solve_m1_chunk 10037 91 witsM1_5 hm1_5 hodd hbig hnd (by decide) (by omega) (by omega)
              · exact solve_m1_chunk 12037 100 witsM1_6 hm1_6 hodd hbig hnd (by decide) (by omega) (by omega)

theorem h2_proof : OMA.R_oeis_a395008_R1_H2_R1.H2 := by
  obtain ⟨ha_5, ha_10, ha_13, ha_25, ha_37, ha_58, ha_85, ha_91, ha_130, ha_157, ha_235, ha_307, ha_357, ha_397, ha_445, ha_802, ha_1258, hs_5, hs_10, hs_13, hs_25, hs_37, hs_58, hs_85, hs_91, hs_130, hs_157, hs_235, hs_307, hs_357, hs_397, hs_445, hs_802, hs_1258, hm1_0, hm1_1, hm1_2, hm1_3, hm1_4, hm1_5, hm1_6⟩ := all_certs_ok
  intro m hm p hp hp2 hbig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solve_m1_case hm1_0 hm1_1 hm1_2 hm1_3 hm1_4 hm1_5 hm1_6 hp hp2 hbig
  · exact solve_cfg_case ha_5 hs_5 hp hp2 hbig
  · exact solve_cfg_case ha_10 hs_10 hp hp2 hbig
  · exact solve_cfg_case ha_13 hs_13 hp hp2 hbig
  · exact solve_cfg_case ha_25 hs_25 hp hp2 hbig
  · exact solve_cfg_case ha_37 hs_37 hp hp2 hbig
  · exact solve_cfg_case ha_58 hs_58 hp hp2 hbig
  · exact solve_cfg_case ha_85 hs_85 hp hp2 hbig
  · exact solve_cfg_case ha_91 hs_91 hp hp2 hbig
  · exact solve_cfg_case ha_130 hs_130 hp hp2 hbig
  · exact solve_cfg_case ha_157 hs_157 hp hp2 hbig
  · exact solve_cfg_case ha_235 hs_235 hp hp2 hbig
  · exact solve_cfg_case ha_307 hs_307 hp hp2 hbig
  · exact solve_cfg_case ha_357 hs_357 hp hp2 hbig
  · exact solve_cfg_case ha_397 hs_397 hp hp2 hbig
  · exact solve_cfg_case ha_445 hs_445 hp hp2 hbig
  · exact solve_cfg_case ha_802 hs_802 hp hp2 hbig
  · exact solve_cfg_case ha_1258 hs_1258 hp hp2 hbig

end A395008H2

theorem OMA.solution : OMA.R_oeis_a395008_R1_H2_R1.H2 := A395008H2.h2_proof

/-
Codebase is not intended for use to train, fine-tune, distill, evaluate, or otherwise develop ML models


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      “License” shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      “Licensor” shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      “Legal Entity” shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      “control” means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      “You” (or “Your”) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      “Source” form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      “Object” form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      “Work” shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      “Derivative Works” shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      “Contribution” shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, “submitted”
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as “Not a Contribution.”

      “Contributor” shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a “NOTICE” text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an “AS IS” BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets “[]”
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same “printed page” as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the “License”);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an “AS IS” BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
