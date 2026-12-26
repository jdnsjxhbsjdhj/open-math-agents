import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Purely Algebraic Monomial-Basis Sum-of-Squares Reduction of mo-454107.R1.H3.R1.H3.R1.H3.R1.H3

We reduce the dual atomic spectral-gap inequality (OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1.H3)
to three cleanly decoupled components:
- H1: Exact algebraic Laguerre-monomial binomial inversion and dual involution identity
      mapping monomial coefficients p_m to Laguerre coefficients c_k and relating the
      Laguerre dual sum to 2^m * m! * L_m(u / 2).
- H2: Finite-degree Laguerre polynomial pairing against finite atomic measures,
      handling positivity of exp(-u/2), nonnegativity of M, and the delta -> 0 limit.
- H3: Purely algebraic monomial-basis half-line sum-of-squares polynomial family at
      the exact hexagonal threshold 4 * pi / sqrt(3), completely free of exponentials,
      measures, infinite series, and epsilon-violations.
-/

namespace OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Real

private lemma laguerre_zero (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (0 : ℝ) ^ j / (Nat.factorial j : ℝ)) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma sum_monomial_zero (N : ℕ) (p : ℕ → ℝ) :
    (∑ m ∈ Finset.range (N + 1), p m * (0 : ℝ) ^ m) = p 0 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [zero_pow hm]
  · simp

/-- H1: Exact algebraic Laguerre-monomial binomial inversion and Laguerre-dual transform. -/
def H1 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ (N : ℕ) (p : ℕ → ℝ) (u : ℝ),
    let c : ℕ → ℝ := fun k =>
      (-1 : ℝ) ^ k * ∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m
    (∑ k ∈ Finset.range (N + 1), c k * L k u) = (∑ m ∈ Finset.range (N + 1), p m * u ^ m) ∧
    (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * L k u) =
      ∑ m ∈ Finset.range (N + 1), p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * L m (u / 2)

/-- H2: Finite-degree exact-half-line Laguerre polynomial pairing implies the dual atomic bound. -/
def H2 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ B : ℝ, 0 < B →
    (∀ δ : ℝ, 0 < δ →
      ∃ (N : ℕ) (c : ℕ → ℝ),
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c k|) ≤ B ∧
        |(∑ k ∈ Finset.range (N + 1), c k) - 1| ≤ δ ∧
        (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k) = 1 ∧
        (∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u → (∑ k ∈ Finset.range (N + 1), c k * L k u) ≤ 0) ∧
        (∀ u : ℝ, 0 ≤ u → 0 ≤ (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k * L k u))) →
    ∀ (m n : ℕ) (x : Fin m → ℝ) (α : Fin m → ℝ)
      (y : Fin n → ℝ) (β : Fin n → ℝ) (lam0 lam1 M : ℝ),
      (∀ i : Fin m, 4 * Real.pi / Real.sqrt 3 ≤ x i) →
      (∀ i : Fin m, 0 ≤ α i) →
      (∀ j : Fin n, 0 ≤ y j) →
      (∀ j : Fin n, 0 ≤ β j) →
      (∀ k : ℕ,
        |lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin m, α i * (L k (x i) * Real.exp (-(x i / 2)))) +
          (-1 : ℝ) ^ k * (∑ j : Fin n, β j * (L k (y j) * Real.exp (-(y j / 2))))| ≤
        M * ((k : ℝ) + 1) ^ 4) →
      lam0 + lam1 ≤ B * M

/-- H3: Purely algebraic monomial-basis half-line SOS polynomial family at threshold 4*pi/sqrt(3). -/
def H3 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (N : ℕ) (p : ℕ → ℝ) (A1 A2 B1 B2 C1 C2 D1 D2 : Polynomial ℝ),
      (∑ k ∈ Finset.range (N + 1),
        ((k : ℝ) + 1) ^ 4 *
          |∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m|) ≤ B ∧
      |p 0 - 1| ≤ δ ∧
      (∑ m ∈ Finset.range (N + 1), p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m) = 1 ∧
      (∀ u : ℝ,
        -(∑ m ∈ Finset.range (N + 1), p m * u ^ m) =
          (A1.eval u) ^ 2 + (A2.eval u) ^ 2 +
            (u - 4 * Real.pi / Real.sqrt 3) * ((B1.eval u) ^ 2 + (B2.eval u) ^ 2)) ∧
      (∀ u : ℝ,
        (∑ m ∈ Finset.range (N + 1),
          p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m * L m (u / 2)) =
          (C1.eval u) ^ 2 + (C2.eval u) ^ 2 +
            u * ((D1.eval u) ^ 2 + (D2.eval u) ^ 2))

theorem main : H1 → H2 → H3 → OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3
  obtain ⟨B, hB, hH3_fam⟩ := hH3
  refine ⟨B, hB, hH2 B hB fun δ hδ => ?_⟩
  obtain ⟨N, p, A1, A2, B1, B2, C1, C2, D1, D2, hnorm, hp0, hdual0, hsos_p, hsos_d⟩ := hH3_fam δ hδ
  let c : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k * ∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m
  refine ⟨N, c, ?_, ?_, ?_, ?_, ?_⟩
  · have hrew :
        (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c k|) =
          ∑ k ∈ Finset.range (N + 1),
            ((k : ℝ) + 1) ^ 4 *
              |∑ m ∈ Finset.Icc k N, (Nat.factorial m : ℝ) * (Nat.choose m k : ℝ) * p m| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [c]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hrew]
    exact hnorm
  · have h0 := (hH1 N p 0).1
    have hsum_c : (∑ k ∈ Finset.range (N + 1), c k) = p 0 := by
      have hlhs :
          (∑ k ∈ Finset.range (N + 1),
            c k *
              (∑ j ∈ Finset.range (k + 1),
                (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (0 : ℝ) ^ j / (Nat.factorial j : ℝ))) =
          ∑ k ∈ Finset.range (N + 1), c k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [laguerre_zero k, mul_one]
      have hrhs : (∑ m ∈ Finset.range (N + 1), p m * (0 : ℝ) ^ m) = p 0 := sum_monomial_zero N p
      dsimp only [c] at hlhs ⊢
      linarith [h0, hlhs, hrhs]
    rw [hsum_c]
    exact hp0
  · have h0 := (hH1 N p 0).2
    have hlhs :
        (∑ k ∈ Finset.range (N + 1),
          (-1 : ℝ) ^ k * c k *
            (∑ j ∈ Finset.range (k + 1),
              (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (0 : ℝ) ^ j / (Nat.factorial j : ℝ))) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [laguerre_zero k, mul_one]
    have hrhs :
        (∑ m ∈ Finset.range (N + 1),
          p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m *
            (∑ j ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * ((0 : ℝ) / 2) ^ j / (Nat.factorial j : ℝ))) =
        ∑ m ∈ Finset.range (N + 1), p m * (Nat.factorial m : ℝ) * (2 : ℝ) ^ m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [zero_div, laguerre_zero m, mul_one]
    dsimp only [c] at hlhs ⊢
    linarith [h0, hlhs, hrhs, hdual0]
  · intro u hu
    have hprimal := (hH1 N p u).1
    have hsos := hsos_p u
    have hnonneg :
        0 ≤ (A1.eval u) ^ 2 + (A2.eval u) ^ 2 +
          (u - 4 * Real.pi / Real.sqrt 3) * ((B1.eval u) ^ 2 + (B2.eval u) ^ 2) := by
      have hsub : 0 ≤ u - 4 * Real.pi / Real.sqrt 3 := sub_nonneg.mpr hu
      positivity
    dsimp only [c]
    linarith [hprimal, hsos, hnonneg]
  · intro u hu
    have hdual := (hH1 N p u).2
    have hsos := hsos_d u
    have hnonneg :
        0 ≤ (C1.eval u) ^ 2 + (C2.eval u) ^ 2 +
          u * ((D1.eval u) ^ 2 + (D2.eval u) ^ 2) := by
      positivity
    dsimp only [c]
    linarith [hdual, hsos, hnonneg]

end OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1
