import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H1.R1 of step
-- Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Lemma 4.1 and Theorem 4.2.
-- Credit: @bigdegenenergy

/-!
The step is the modified Bombieri-Vinogradov theorem (BFM Theorem 4.2 with Lemma 4.1): moduli
`q < N ^ (1/2 - δ)` that are multiples of a smooth squarefree `q₀` and coprime to the
exceptional prime `Z`, with the saving `N / (φ(q₀) (log N) ^ C)`. As in every proof of
Bombieri-Vinogradov, the moduli are split at a power of `log N`.

* `H1` (small moduli) is the Siegel-Walfisz theorem in the form
  `|ψ(x; q, a) - ψ(x) / φ(q)| ≤ K x / (log x) ^ A` for `q ≤ (log x) ^ A`. It needs no
  exceptional modulus: by Siegel's theorem an exceptional zero of a modulus `q ≤ (log x) ^ A`
  is too far from `1` to matter. It follows from the primitive character Siegel-Walfisz
  theorem that is proved on main (`SiegelWalfisz` in proofs/oeis-a217564.lean) by
  orthogonality of characters and the reduction to primitive characters.
* `H2` (large moduli) is the same estimate as the step, restricted to the moduli
  `q > (log N) ^ B` for a threshold `B` that may depend on `δ` and `C`. This is where the
  large sieve, the zero density estimate and the exceptional modulus `Z` of Lemma 4.1 enter.

`main` takes the bound of `H2` on the large moduli and the bound of `H1` with
`A = 2 B + ⌈C⌉` on the small moduli. There are at most `(log N) ^ B` small moduli, and if one
exists then `φ(q₀) ≤ q₀ ≤ (log N) ^ B`, so their total is at most
`3 K N / (φ(q₀) (log N) ^ C)`.
-/

open Filter Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1

/-- Siegel-Walfisz: for moduli `q ≤ (log x) ^ A` the primes weighted by the von Mangoldt
function are equidistributed in the reduced classes up to `K x / (log x) ^ A`. -/
def H1 : Prop :=
  ∀ A : ℕ, ∃ (K : ℝ) (x₀ : ℕ), ∀ x : ℕ, x₀ ≤ x → ∀ q : ℕ, 0 < q →
    (q : ℝ) ≤ log (x : ℝ) ^ A → ∀ a : ℕ, Nat.Coprime a q →
      |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
          ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
        ≤ K * (x : ℝ) / log (x : ℝ) ^ A

/-- BFM Lemma 4.1 + Theorem 4.2 for the moduli above `(log N) ^ B`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ C : ℝ, 0 < C → ∃ B : ℕ,
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ →
      ∃ (K : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
        ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N : ℝ)) ≤ (Z : ℝ))) ∧
          (∀ q₀ : ℕ, Squarefree q₀ → (q₀ : ℝ) < (N : ℝ) ^ ε →
            (∀ p ∈ q₀.primeFactors, (p : ℝ) < (N : ℝ) ^ (ε / log (log (N : ℝ)))) →
            ∀ x : ℕ, N ≤ x → x ≤ 3 * N →
              ∃ M : ℕ → ℝ,
                (∀ q ∈ (Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z),
                  log (N : ℝ) ^ B < (q : ℝ) →
                  ∀ a : ℕ, Nat.Coprime a q →
                    |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % q = a % q),
                        ArithmeticFunction.vonMangoldt n) -
                      (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (q.totient : ℝ)|
                      ≤ M q) ∧
                (∑ q ∈ ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
                    (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
                    (fun q : ℕ => log (N : ℝ) ^ B < (q : ℝ)), M q) ≤
                  K * (N : ℝ) / ((q₀.totient : ℝ) * (log (N : ℝ)) ^ C))

/-- The small moduli: at most `L ^ B` of them, each with error at most `K x / (log x) ^ A`. -/
lemma small_total (L Lx K P T X Y card : ℝ) (B c : ℕ) (hL : 1 ≤ L) (hLx : L ≤ Lx)
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hXY : X ≤ 3 * Y) (hcard : card ≤ L ^ B) (hcard0 : 0 ≤ card)
    (hP : 0 < P) (hPB : P ≤ L ^ B) (hT : 0 < T) (hTc : T ≤ L ^ c) :
    card * (K * X / Lx ^ (B + B + c)) ≤ 3 * K * Y / (P * T) := by
  have hL0 : 0 < L := by linarith
  have hLB : 0 < L ^ B := pow_pos hL0 B
  have hLc : 0 < L ^ c := pow_pos hL0 c
  have hpow : L ^ (B + B + c) ≤ Lx ^ (B + B + c) := pow_le_pow_left₀ hL0.le hLx _
  have hA : 0 < L ^ (B + B + c) := pow_pos hL0 _
  have h1 : K * X / Lx ^ (B + B + c) ≤ K * (3 * Y) / L ^ (B + B + c) := by
    apply div_le_div₀ (mul_nonneg hK (by linarith)) (mul_le_mul_of_nonneg_left hXY hK) hA hpow
  have h2 : card * (K * X / Lx ^ (B + B + c)) ≤ L ^ B * (K * (3 * Y) / L ^ (B + B + c)) :=
    mul_le_mul hcard h1 (div_nonneg (mul_nonneg hK hX) (le_trans hA.le hpow)) hLB.le
  have h3 : L ^ B * (K * (3 * Y) / L ^ (B + B + c)) = 3 * K * Y / (L ^ B * L ^ c) := by
    rw [pow_add, pow_add]
    field_simp
  have h4 : 3 * K * Y / (L ^ B * L ^ c) ≤ 3 * K * Y / (P * T) := by
    apply div_le_div_of_nonneg_left (by nlinarith) (mul_pos hP hT)
    exact mul_le_mul hPB hTc hT.le hLB.le
  linarith

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨c, hc, h2⟩ := h2
  refine ⟨c, hc, fun δ hδ hδ2 C hC => ?_⟩
  obtain ⟨B, ε₁, hε₁, h2⟩ := h2 δ hδ hδ2 C hC
  refine ⟨ε₁, hε₁, fun ε hε hεlt => ?_⟩
  obtain ⟨K₂, N₂, h2⟩ := h2 ε hε hεlt
  obtain ⟨K₁, x₀, h1⟩ := h1 (B + B + ⌈C⌉₊)
  refine ⟨K₂ + 3 * max K₁ 0, max N₂ (max x₀ 3), fun N hN => ?_⟩
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hx0 : x₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨Z, hZ, h2⟩ := h2 N hN2
  refine ⟨Z, hZ, fun q₀ hq₀ hq₀N hq₀p x hx1 hx2 => ?_⟩
  obtain ⟨M₂, hM₂, hsum⟩ := h2 q₀ hq₀ hq₀N hq₀p x hx1 hx2
  have hN3r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hL1 : 1 ≤ log (N : ℝ) := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h4 := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at h4
  have hxr : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hLx : log (N : ℝ) ≤ log (x : ℝ) := Real.log_le_log (by linarith) hxr
  have hx3 : (x : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hx2
  have hK1 : K₁ ≤ max K₁ 0 := le_max_left _ _
  have hK0 : 0 ≤ max K₁ 0 := le_max_right _ _
  refine ⟨fun q : ℕ => if log (N : ℝ) ^ B < (q : ℝ) then M₂ q
    else max K₁ 0 * (x : ℝ) / log (x : ℝ) ^ (B + B + ⌈C⌉₊), ?_, ?_⟩
  · intro q hq a ha
    by_cases hb : log (N : ℝ) ^ B < (q : ℝ)
    · simp only [hb, if_true]
      exact hM₂ q hq hb a ha
    · simp only [hb, if_false]
      have hq' := (Finset.mem_filter.mp hq).2
      have hqle : (q : ℝ) ≤ log (x : ℝ) ^ (B + B + ⌈C⌉₊) := by
        calc (q : ℝ) ≤ log (N : ℝ) ^ B := le_of_not_gt hb
          _ ≤ log (x : ℝ) ^ B := pow_le_pow_left₀ (by linarith) hLx B
          _ ≤ log (x : ℝ) ^ (B + B + ⌈C⌉₊) :=
            pow_le_pow_right₀ (by linarith) (by omega)
      have hb1 := h1 x (le_trans hx0 hx1) q hq'.1 hqle a ha
      refine le_trans hb1 ?_
      apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg x))
      exact pow_nonneg (by linarith) _
  · rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
    have hq0 : q₀ ≠ 0 := hq₀.ne_zero
    have hP : (0 : ℝ) < (q₀.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hT : 0 < log (N : ℝ) ^ C := Real.rpow_pos_of_pos (by linarith) C
    have hTc : log (N : ℝ) ^ C ≤ log (N : ℝ) ^ ⌈C⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil C)
    have hsmall : ((((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
          (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
          (fun q : ℕ => ¬ log (N : ℝ) ^ B < (q : ℝ))).card : ℝ) *
        (max K₁ 0 * (x : ℝ) / log (x : ℝ) ^ (B + B + ⌈C⌉₊)) ≤
        3 * max K₁ 0 * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by
      set S := ((Finset.range ⌈(N : ℝ) ^ ((1 : ℝ) / 2 - δ)⌉₊).filter
          (fun q : ℕ => 0 < q ∧ q₀ ∣ q ∧ Nat.Coprime q Z)).filter
          (fun q : ℕ => ¬ log (N : ℝ) ^ B < (q : ℝ)) with hS
      rcases S.eq_empty_or_nonempty with hE | ⟨q, hq⟩
      · rw [hE, Finset.card_empty, Nat.cast_zero, zero_mul]
        exact div_nonneg (by positivity) (mul_pos hP hT).le
      · have hmem : ∀ q ∈ S, 0 < q ∧ q₀ ∣ q ∧ (q : ℝ) ≤ log (N : ℝ) ^ B := by
          intro q hq
          have h3 := Finset.mem_filter.mp hq
          have h4 := (Finset.mem_filter.mp h3.1).2
          exact ⟨h4.1, h4.2.1, le_of_not_gt h3.2⟩
        have hLB0 : 0 ≤ log (N : ℝ) ^ B := pow_nonneg (by linarith) B
        have hsub : S ⊆ Finset.Icc 1 ⌊log (N : ℝ) ^ B⌋₊ := by
          intro q hq
          obtain ⟨h3, -, h5⟩ := hmem q hq
          exact Finset.mem_Icc.mpr ⟨h3, Nat.le_floor h5⟩
        have hcard : (S.card : ℝ) ≤ log (N : ℝ) ^ B := by
          have h3 := Finset.card_le_card hsub
          rw [Nat.card_Icc] at h3
          have h4 : (S.card : ℝ) ≤ (⌊log (N : ℝ) ^ B⌋₊ : ℝ) := by
            exact_mod_cast (by omega : S.card ≤ ⌊log (N : ℝ) ^ B⌋₊)
          exact h4.trans (Nat.floor_le hLB0)
        obtain ⟨hq1, hq2, hq3⟩ := hmem q hq
        have hPB : (q₀.totient : ℝ) ≤ log (N : ℝ) ^ B := by
          have h3 : q₀.totient ≤ q := (Nat.totient_le q₀).trans (Nat.le_of_dvd hq1 hq2)
          have h4 : (q₀.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast h3
          exact h4.trans hq3
        exact small_total _ _ _ _ _ _ _ _ _ _ hL1 hLx hK0 (Nat.cast_nonneg x) hx3 hcard
          (Nat.cast_nonneg _) hP hPB hT hTc
    have hsplit : (K₂ + 3 * max K₁ 0) * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) =
        K₂ * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) +
          3 * max K₁ 0 * (N : ℝ) / ((q₀.totient : ℝ) * log (N : ℝ) ^ C) := by ring
    rw [hsplit]
    exact add_le_add hsum hsmall

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1_H1_R1
