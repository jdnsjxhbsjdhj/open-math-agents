import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1
import Mathlib

/-!
# Multiplicative Dirichlet Character Orthogonality Reduction for Bombieri–Vinogradov (`D ≈ n^{3/8}`)

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1` (weighted variation of primes in arithmetic
progressions `p ≡ n (mod d)` up to `D = Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))` for even `n > 50,000`) to:
* `H1`: Principal-character (`χ = 1`) prime-divisor coprimality error bound
  `∑_{2 ≤ d ≤ D, gcd(d, n)=1} |μ(d)| log d * (∑_{p ≤ n, ¬ p.Coprime d} log p) / φ(d) ≤ n / 64`.
* `H2`: Non-principal character (`χ ≠ 1`) Bombieri–Vinogradov mean-variation bound
  `∑_{2 ≤ d ≤ D, gcd(d, n)=1} (|μ(d)| log d / φ(d)) * ‖∑_{χ ≠ 1} χ(n)⁻¹ ∑_{p ≤ n} χ(p) log p‖ ≤ (7 / 64) * n`.

Inside `main`, we prove exact multiplicative character orthogonality on `ZMod d` via
`DirichletCharacter.sum_char_inv_mul_char_eq` (`ℂ` algebraically closed) and separate `χ = 1`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

private lemma zmod_eq_iff_dvd_sub {d n p : ℕ} (hpn : p ≤ n) :
    (n : ZMod d) = (p : ZMod d) ↔ d ∣ n - p := by
  rw [← sub_eq_zero, ← Nat.cast_sub hpn, ZMod.natCast_eq_zero_iff]

private lemma ap_minus_principal_eq_nonprincipal {d n : ℕ} (hd2 : 2 ≤ d) (hdn : d.Coprime n) :
    let P := (Icc 1 n).filter Nat.Prime
    let A : ℝ := ∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)
    let θ : ℝ := ∑ p ∈ P, Real.log (p : ℝ)
    let E₀ : ℝ := ∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)
    A - θ / (Nat.totient d : ℝ) =
      ((∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)).re - E₀) /
        (Nat.totient d : ℝ) := by
  intro P A θ E₀
  let S_NP : ℂ :=
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
      χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)
  change A - θ / (Nat.totient d : ℝ) = (S_NP.re - E₀) / (Nat.totient d : ℝ)
  have : NeZero d := ⟨by omega⟩
  have : NeZero (Monoid.exponent (ZMod d)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have ha : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hdn.symm
  have haInv : IsUnit ((n : ZMod d)⁻¹) :=
    IsUnit.of_mul_eq_one (n : ZMod d) (((ZMod.inv_mul_eq_one_of_isUnit ha) (n : ZMod d)).mpr rfl)
  have hOrtho : ∀ p ∈ P,
      (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * (χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ))) =
        if d ∣ n - p then (d.totient : ℂ) * (Real.log (p : ℝ) : ℂ) else 0 := by
    intro p hp
    have hpn : p ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hmul :
        (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * (χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ))) =
        (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * χ (p : ZMod d)) * (Real.log (p : ℝ) : ℂ) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro χ _; ring
    rw [hmul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (p : ZMod d)]
    simp only [zmod_eq_iff_dvd_sub hpn]
    split_ifs <;> ring
  have hSwap :
      (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)) =
        (d.totient : ℂ) * (A : ℂ) := by
    calc
      (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)) =
          ∑ p ∈ P, ∑ χ : DirichletCharacter ℂ d,
            χ (n : ZMod d)⁻¹ * (χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)) := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ = ∑ p ∈ P, if d ∣ n - p then (d.totient : ℂ) * (Real.log (p : ℝ) : ℂ) else 0 :=
        Finset.sum_congr rfl hOrtho
      _ = (d.totient : ℂ) * (A : ℂ) := by
        rw [← Finset.sum_filter]
        have hSet : P.filter (fun p => d ∣ n - p) =
            (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p) := by
          ext p; simp only [P, Finset.mem_filter, and_assoc]
        rw [hSet]; dsimp [A]; push_cast; rw [Finset.mul_sum]
  have hSplit1 :
      (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)) =
      ((1 : DirichletCharacter ℂ d) (n : ZMod d)⁻¹ *
        ∑ p ∈ P, (1 : DirichletCharacter ℂ d) (p : ZMod d) * (Real.log (p : ℝ) : ℂ)) + S_NP := by
    rw [(Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))).symm]
    congr 1
    dsimp [S_NP]
    congr 1
    congr 1
    exact Subsingleton.elim _ _
  have hPrin :
      ((1 : DirichletCharacter ℂ d) (n : ZMod d)⁻¹ *
        ∑ p ∈ P, (1 : DirichletCharacter ℂ d) (p : ZMod d) * (Real.log (p : ℝ) : ℂ)) =
      ((θ - E₀ : ℝ) : ℂ) := by
    rw [MulChar.one_apply haInv, one_mul]
    have hEach : ∀ p ∈ P,
        (1 : DirichletCharacter ℂ d) (p : ZMod d) * (Real.log (p : ℝ) : ℂ) =
          if p.Coprime d then (Real.log (p : ℝ) : ℂ) else 0 := by
      intro p _hp
      by_cases hpc : p.Coprime d
      · rw [if_pos hpc, MulChar.one_apply ((ZMod.isUnit_iff_coprime p d).mpr hpc), one_mul]
      · rw [if_neg hpc, MulChar.map_nonunit _ (fun hu => hpc ((ZMod.isUnit_iff_coprime p d).mp hu)), zero_mul]
    rw [Finset.sum_congr rfl hEach, ← Finset.sum_filter]
    have hPart := Finset.sum_filter_add_sum_filter_not P (fun p => p.Coprime d)
      (fun p => Real.log (p : ℝ))
    have hSubReal : ∑ p ∈ P.filter (fun p => p.Coprime d), Real.log (p : ℝ) = θ - E₀ := by
      dsimp [θ, E₀]; linarith
    push_cast [← hSubReal]
    rfl
  rw [hSplit1, hPrin] at hSwap
  have hRe := congrArg Complex.re hSwap
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero] at hRe
  have hPhiPos : (0 : ℝ) < (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  field_simp [hPhiPos.ne']
  linear_combination -hRe

/-- Principal-character prime-divisor coprimality error bound across `2 ≤ d ≤ D`. -/
def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let P := (Icc 1 n).filter Nat.Prime
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        ((∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)) / (Nat.totient d : ℝ))) ≤
      (n : ℝ) / 64

/-- Non-principal Dirichlet character Bombieri–Vinogradov variation bound at level `D ≈ n^{3/8}`. -/
def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let P := (Icc 1 n).filter Nat.Prime
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        (‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)‖ /
          (Nat.totient d : ℝ))) ≤
      (7 / 64 : ℝ) * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1 := by
  intro hPrin hNonPrin n hn he
  dsimp only
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let P := (Icc 1 n).filter Nat.Prime
  let W (d : ℕ) : ℝ := |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let A (d : ℕ) : ℝ := ∑ p ∈ (Icc 1 n).filter (fun p => Nat.Prime p ∧ d ∣ n - p), Real.log (p : ℝ)
  let θ : ℝ := ∑ p ∈ P, Real.log (p : ℝ)
  let E₀ (d : ℕ) : ℝ := ∑ p ∈ P.filter (fun p => ¬ p.Coprime d), Real.log (p : ℝ)
  let NP (d : ℕ) : ℂ :=
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
      χ (n : ZMod d)⁻¹ * ∑ p ∈ P, χ (p : ZMod d) * (Real.log (p : ℝ) : ℂ)
  have hPoint : ∀ d ∈ S,
      W d * |A d - θ / (Nat.totient d : ℝ)| ≤
        W d * (‖NP d‖ / (Nat.totient d : ℝ)) + W d * (E₀ d / (Nat.totient d : ℝ)) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hdn⟩
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hdIcc).1
    have hId := ap_minus_principal_eq_nonprincipal hd2 hdn
    dsimp only at hId
    have hPhiPos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hE₀NN : 0 ≤ E₀ d := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
    have hWNN : 0 ≤ W d := mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)
    have hAbs : |A d - θ / (Nat.totient d : ℝ)| ≤
        ‖NP d‖ / (Nat.totient d : ℝ) + E₀ d / (Nat.totient d : ℝ) := by
      rw [show A d - θ / (Nat.totient d : ℝ) = ((NP d).re - E₀ d) / (Nat.totient d : ℝ) from hId,
        abs_div, abs_of_pos hPhiPos]
      have htri : |(NP d).re - E₀ d| ≤ |(NP d).re| + |E₀ d| := by
        simpa [sub_eq_add_neg] using abs_add_le (NP d).re (-E₀ d)
      have hre : |(NP d).re| ≤ ‖NP d‖ := Complex.abs_re_le_norm (NP d)
      rw [abs_of_nonneg hE₀NN] at htri
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hPhiPos.le
    exact (mul_le_mul_of_nonneg_left hAbs hWNN).trans_eq (mul_add _ _ _)
  have h1 := hPrin n hn he
  have h2 := hNonPrin n hn he
  dsimp only at h1 h2
  have hSumLe := Finset.sum_le_sum hPoint
  rw [Finset.sum_add_distrib] at hSumLe
  change ∑ d ∈ S, W d * |A d - θ / (Nat.totient d : ℝ)| ≤ (n : ℝ) / 8
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R1
