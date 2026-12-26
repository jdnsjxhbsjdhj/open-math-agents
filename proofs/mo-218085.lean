import OMAStatements.S_mo_218085

/-!
# Weil polynomials in genus one and their number

Source: https://mathoverflow.net/questions/218085
Credit: @Kay0k1

The question asks for the groupoid count of principally polarized abelian varieties over F_q with a
given Frobenius characteristic polynomial, and observes that there are about q^(g(g+1)/4) admissible
polynomials. Main formalizes the genus one instance of that count of polynomials: for an integer a
and a positive integer q, every complex root of x^2 - a x + q has squared absolute value q exactly
when a^2 <= 4q (the Hasse bound), and the number of such integers a is exactly
2 floor(sqrt(4q)) + 1, which is of order q^(1/2) = q^(g(g+1)/4) for g = 1. Scope: only the
classification and the exact count of genus one Weil polynomials are proved. The mass of an isogeny
class (class number formulas, the requested bound for general g) is not formalized. Partial fit:
this is the denominator of the averaging heuristic in the post, not the count itself.
-/

open OMA.S_mo_218085

theorem OMA.solution : type_of% @OMA.S_mo_218085.main := by
  constructor
  · intro q a hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    constructor
    · intro h
      by_contra hcon
      have hcon := not_le.mp hcon
      have hD : (0 : ℝ) < (a : ℝ) ^ 2 - 4 * q := by
        have : (4 * (q : ℤ) : ℝ) < ((a ^ 2 : ℤ) : ℝ) := by exact_mod_cast hcon
        push_cast at this
        linarith
      have hs := Real.sq_sqrt hD.le
      have hsp := Real.sqrt_pos.mpr hD
      set s := Real.sqrt ((a : ℝ) ^ 2 - 4 * q) with hsdef
      have r1 : (((a : ℝ) + s) / 2) ^ 2 - (a : ℝ) * (((a : ℝ) + s) / 2) + q = 0 := by
        nlinarith
      have r2 : (((a : ℝ) - s) / 2) ^ 2 - (a : ℝ) * (((a : ℝ) - s) / 2) + q = 0 := by
        nlinarith
      have n1 := h ((((a : ℝ) + s) / 2 : ℝ) : ℂ) (by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) r1)
      have n2 := h ((((a : ℝ) - s) / 2 : ℝ) : ℂ) (by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) r2)
      rw [Complex.normSq_ofReal] at n1 n2
      have has : (a : ℝ) * s = 0 := by nlinarith
      have ha0 : (a : ℝ) = 0 := by
        rcases mul_eq_zero.mp has with h0 | h0
        · exact h0
        · linarith
      rw [ha0] at hD
      nlinarith
    · intro hle z hz
      have hleR : (a : ℝ) ^ 2 ≤ 4 * q := by
        have : ((a ^ 2 : ℤ) : ℝ) ≤ (4 * (q : ℤ) : ℝ) := by exact_mod_cast hle
        push_cast at this
        linarith
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      simp [pow_two] at hre him
      rw [Complex.normSq_apply]
      by_cases hy : z.im = 0
      · rw [hy] at hre
        have h2 : (2 * z.re - a) ^ 2 = (a : ℝ) ^ 2 - 4 * q := by linear_combination 4 * hre
        have h3 : (2 * z.re - a) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        have h4 : 2 * z.re - a = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h3
        rw [hy]
        nlinarith
      · have h5 : z.im * (2 * z.re - a) = 0 := by linear_combination him
        have h6 : 2 * z.re - a = 0 := by
          rcases mul_eq_zero.mp h5 with h0 | h0
          · exact absurd h0 hy
          · exact h0
        have h7 : (a : ℝ) = 2 * z.re := by linarith
        rw [h7] at hre
        nlinarith
  · intro q
    have hs1 : ((Nat.sqrt (4 * q) : ℤ)) ^ 2 ≤ 4 * (q : ℤ) := by
      exact_mod_cast Nat.sqrt_le' (4 * q)
    have hs2 : 4 * (q : ℤ) < ((Nat.sqrt (4 * q) : ℤ) + 1) ^ 2 := by
      exact_mod_cast Nat.lt_succ_sqrt' (4 * q)
    have hs0 : (0 : ℤ) ≤ (Nat.sqrt (4 * q) : ℤ) := Int.natCast_nonneg _
    have hset : {a : ℤ | a ^ 2 ≤ 4 * (q : ℤ)}
        = ↑(Finset.Icc (-(Nat.sqrt (4 * q) : ℤ)) (Nat.sqrt (4 * q) : ℤ)) := by
      ext a
      simp only [Set.mem_ofPred_eq, Finset.coe_Icc, Set.mem_Icc]
      constructor
      · intro ha
        constructor
        · by_contra hc
          have hc := not_le.mp hc
          nlinarith
        · by_contra hc
          have hc := not_le.mp hc
          nlinarith
      · rintro ⟨h1, h2⟩
        nlinarith
    rw [hset, Set.ncard_coe_finset, Int.card_Icc]
    omega
