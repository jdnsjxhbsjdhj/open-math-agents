import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the robust-ball equilibrium transfer H1 into three components:
1. H1: An unconditional quantitative Newton-Kantorovich persistence theorem:
   any finite well-separated, well-conditioned equilibrium sample of a configuration
   persists with the same cardinality across all site perturbations of radius
   rho = r / (C0 * M^2), staying inside ball 0 R.
2. H2: Unconditional affine and charge normalization together with finite sample
   extraction for any full-span Morse configuration.
3. H3: The purely static polynomial-bit-ratio well-conditioned witness transfer
   (eliminating the universal quantifier over perturbed site arrays).
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1

open Arxiv.«2607.27197»
open scoped BigOperators

/-- Unconditional quantitative persistence of well-separated, well-conditioned
equilibria under site perturbations of radius r / (C0 * M^2). -/
def H1 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧
    ∀ (n : ℕ), 0 < n →
      ∀ (q : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)) (R r M : ℝ)
        (S : Finset (EuclideanSpace ℝ (Fin 3))),
        (∀ j, q j ≠ 0) → 0 < R → 0 < r → 1 ≤ M →
        (∀ j, a₀ j ∈ Metric.ball 0 (R / 2)) →
        (∀ i j, i ≠ j → 2 * r ≤ dist (a₀ i) (a₀ j)) →
        (∀ x ∈ S, x ∈ equilibria q a₀ ∧ x ∈ Metric.ball 0 (R / 2) ∧ ∀ j, r ≤ dist x (a₀ j)) →
        (∀ x ∈ S,
          let F := fun y : EuclideanSpace ℝ (Fin 3) =>
            ∑ j, (q j / ‖y - a₀ j‖ ^ 3) • (y - a₀ j)
          let A := ∑ j, |q j| / ‖x - a₀ j‖ ^ 2
          ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
            A * ‖v‖ ≤ M * ‖x - a₀ j‖ * ‖fderiv ℝ F x v‖) →
        let ρ : ℝ := r / ((C₀ : ℝ) * M ^ 2)
        ∀ a : Fin n → EuclideanSpace ℝ (Fin 3),
          (∀ j, a j ∈ Metric.ball (a₀ j) ρ) →
          ∃ T : Finset (EuclideanSpace ℝ (Fin 3)),
            (∀ y ∈ T, y ∈ equilibria q a ∧ y ∈ Metric.ball 0 R) ∧
            T.card = S.card

/-- Unconditional affine and charge normalization with finite equilibrium sample
extraction for any full-span Morse configuration. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective b → (∀ j, p j ≠ 0) →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    affineSpan ℝ (Set.range b) = ⊤ →
    ∀ k : ℕ, (k : ℕ∞) ≤ (equilibria p b).encard →
    ∃ (p' : Fin n → ℝ) (b' : Fin n → EuclideanSpace ℝ (Fin 3))
      (S : Finset (EuclideanSpace ℝ (Fin 3))),
      Function.Injective b' ∧ affineSpan ℝ (Set.range b') = ⊤ ∧
      b' ⟨0, hn⟩ = 0 ∧ (∀ j, ‖b' j‖ ≤ 1) ∧ (∃ j, ‖b' j‖ = 1) ∧
      (∀ j, p' j ≠ 0) ∧ (∑ j, |p' j|) = 1 ∧
      (∀ x ∈ equilibria p' b', HasNondegenerateHessianAt (potential p' b') x) ∧
      (∀ x ∈ S, x ∈ equilibria p' b') ∧
      S.card = k

/-- Static polynomial-bit-ratio transfer: from any normalized full-span Morse
configuration and finite equilibrium sample S, obtain a single well-separated,
well-conditioned configuration whose equilibrium sample S' captures at least
a 1 / (B * n^d) fraction of S. -/
def H3 : Prop :=
  ∃ B d : ℕ, ∀ (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3))
    (S : Finset (EuclideanSpace ℝ (Fin 3))),
    Function.Injective b → affineSpan ℝ (Set.range b) = ⊤ →
    b ⟨0, hn⟩ = 0 → (∀ j, ‖b j‖ ≤ 1) → (∃ j, ‖b j‖ = 1) →
    (∀ j, p j ≠ 0) → (∑ j, |p j|) = 1 →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    (∀ x ∈ S, x ∈ equilibria p b) →
    ∃ (q : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)) (R r M : ℝ)
      (S' : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ j, q j ≠ 0) ∧ 0 < R ∧ 0 < r ∧ 1 ≤ M ∧
      R ≤ (2 : ℝ) ^ (B * n ^ d) * r ∧ M ≤ (2 : ℝ) ^ (B * n ^ d) ∧
      (∀ j, a₀ j ∈ Metric.ball 0 (R / 2)) ∧
      (∀ i j, i ≠ j → 2 * r ≤ dist (a₀ i) (a₀ j)) ∧
      (∀ x ∈ S', x ∈ equilibria q a₀ ∧ x ∈ Metric.ball 0 (R / 2) ∧ ∀ j, r ≤ dist x (a₀ j)) ∧
      (∀ x ∈ S',
        let F := fun y : EuclideanSpace ℝ (Fin 3) =>
          ∑ j, (q j / ‖y - a₀ j‖ ^ 3) • (y - a₀ j)
        let A := ∑ j, |q j| / ‖x - a₀ j‖ ^ 2
        ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
          A * ‖v‖ ≤ M * ‖x - a₀ j‖ * ‖fderiv ℝ F x v‖) ∧
      S.card ≤ (B * n ^ d) * S'.card

section Proof

private lemma nat_le_two_pow_self (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2.H1 := by
  rintro ⟨C₀, hC₀pos, hPersist⟩ hNorm ⟨B, d, hCore⟩
  let B' : ℕ := C₀ + 3 * B
  refine ⟨B', d, ?_⟩
  intro n hn p b hb hp hmorse hspan k hk
  obtain ⟨p', b', S, hb', hspan', hb0', hble', hbeq', hp', hpl1', hmorse', hS', hScard⟩ :=
    hNorm n hn p b hb hp hmorse hspan k hk
  obtain ⟨q, a₀, R, r, M, S', hq, hR, hr, hM1, hRr, hM2, ha₀half, hsepr, hS'eq, hS'cond, hcard⟩ :=
    hCore n hn p' b' S hb' hspan' hb0' hble' hbeq' hp' hpl1' hmorse' hS'
  let ρ : ℝ := r / ((C₀ : ℝ) * M ^ 2)
  have hC₀_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀pos
  have hC₀_pos : (0 : ℝ) < (C₀ : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < M := by linarith
  have hden_ge1 : (1 : ℝ) ≤ (C₀ : ℝ) * M ^ 2 := by nlinarith
  have hden_pos : (0 : ℝ) < (C₀ : ℝ) * M ^ 2 := by positivity
  have hρ_pos : 0 < ρ := div_pos hr hden_pos
  have hρ_le_r : ρ ≤ r := by
    dsimp only [ρ]
    exact div_le_self hr.le hden_ge1
  have hr_eq : r = ((C₀ : ℝ) * M ^ 2) * ρ := by
    dsimp only [ρ]
    field_simp [hden_pos.ne']
  have hnd_pos : 1 ≤ n ^ d := Nat.one_le_pow d n hn
  have hexp : C₀ + 3 * B * n ^ d ≤ B' * n ^ d := by
    have h1 : C₀ ≤ C₀ * n ^ d := Nat.le_mul_of_pos_right C₀ (Nat.pos_of_ne_zero (by omega))
    dsimp only [B']
    nlinarith
  have hRρ : R ≤ (2 : ℝ) ^ (B' * n ^ d) * ρ := by
    have hC₀2 : (C₀ : ℝ) ≤ (2 : ℝ) ^ C₀ := nat_le_two_pow_self C₀
    have hM2sq : M ^ 2 ≤ (2 : ℝ) ^ (2 * B * n ^ d) := by
      calc M ^ 2 ≤ ((2 : ℝ) ^ (B * n ^ d)) ^ 2 :=
            pow_le_pow_left₀ hM_pos.le hM2 2
        _ = (2 : ℝ) ^ (2 * B * n ^ d) := by rw [← pow_mul]; ring_nf
    calc R ≤ (2 : ℝ) ^ (B * n ^ d) * r := hRr
      _ = (2 : ℝ) ^ (B * n ^ d) * ((C₀ : ℝ) * M ^ 2) * ρ := by rw [hr_eq]; ring
      _ ≤ (2 : ℝ) ^ (B * n ^ d) * ((2 : ℝ) ^ C₀ * (2 : ℝ) ^ (2 * B * n ^ d)) * ρ := by
            gcongr
      _ = (2 : ℝ) ^ (C₀ + 3 * B * n ^ d) * ρ := by
            rw [mul_left_comm ((2 : ℝ) ^ (B * n ^ d)), ← pow_add, ← pow_add]
            congr 2
            ring
      _ ≤ (2 : ℝ) ^ (B' * n ^ d) * ρ := by
            gcongr
            norm_num
  have ha₀_ball : ∀ j, a₀ j ∈ Metric.ball 0 R := by
    intro j
    have hj : dist (a₀ j) 0 < R / 2 := Metric.mem_ball.mp (ha₀half j)
    exact Metric.mem_ball.mpr (by linarith)
  have hsepρ : ∀ i j, i ≠ j → 2 * ρ ≤ dist (a₀ i) (a₀ j) := by
    intro i j hij
    have h := hsepr i j hij
    linarith
  refine ⟨q, a₀, R, ρ, hq, hR, hρ_pos, hRρ, ha₀_ball, hsepρ, ?_⟩
  intro a hamem
  obtain ⟨T, hT, hTcard⟩ := hPersist n hn q a₀ R r M S' hq hR hr hM1 ha₀half hsepr hS'eq hS'cond a hamem
  refine ⟨T, hT, ?_⟩
  have hB_le : B * n ^ d ≤ B' * n ^ d := by
    apply Nat.mul_le_mul_right
    dsimp only [B']
    omega
  calc k = S.card := hScard.symm
    _ ≤ (B * n ^ d) * S'.card := hcard
    _ = (B * n ^ d) * T.card := by rw [hTcard]
    _ ≤ (B' * n ^ d) * T.card := Nat.mul_le_mul_right T.card hB_le

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1
