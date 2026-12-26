import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Smoothed conditioning reduction for Maxwell equilibria.

H1 transfers any finite lower bound on the nondegenerate equilibria of a
full-span configuration to a configuration whose equilibria persist stably
across pairwise-disjoint perturbation balls of radius rho inside a ball of
radius R with R / rho at most exponential in a polynomial in n.

H2 is an unconditional smoothed conditioning theorem: inside any family of
pairwise-disjoint perturbation balls of radius rho in ball 0 R, there exists
a site array a whose equilibria in ball 0 R all have dimensionless inverse
conditioning bounded by C * n^6 * (R / rho)^4.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2
open Arxiv.«2607.27197»

/-- Transfer any finite equilibrium count of a full-span Morse configuration to
a site array whose equilibria persist across disjoint balls of polynomial bit-ratio. -/
def H1 : Prop :=
  ∃ B d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective b → (∀ j, p j ≠ 0) →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    affineSpan ℝ (Set.range b) = ⊤ → ∀ k : ℕ, k ≤ (equilibria p b).encard →
    ∃ (q : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)) (R ρ : ℝ),
      (∀ j, q j ≠ 0) ∧ 0 < R ∧ 0 < ρ ∧ R ≤ (2 : ℝ) ^ (B * n ^ d) * ρ ∧
      (∀ j, a₀ j ∈ Metric.ball 0 R) ∧
      (∀ i j, i ≠ j → 2 * ρ ≤ dist (a₀ i) (a₀ j)) ∧
      (∀ a : Fin n → EuclideanSpace ℝ (Fin 3),
        (∀ j, a j ∈ Metric.ball (a₀ j) ρ) →
        ∃ T : Finset (EuclideanSpace ℝ (Fin 3)),
          (∀ x ∈ T, x ∈ equilibria q a ∧ x ∈ Metric.ball 0 R) ∧
          k ≤ (B * n ^ d) * T.card)

/-- Unconditional smoothed conditioning inside pairwise-disjoint site balls:
some perturbed site array makes every equilibrium in ball 0 R well-conditioned. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 2 ≤ n →
    ∀ (q : Fin n → ℝ) (a₀ : Fin n → EuclideanSpace ℝ (Fin 3)) (R ρ : ℝ),
      (∀ j, q j ≠ 0) → 0 < R → 0 < ρ →
      (∀ j, a₀ j ∈ Metric.ball 0 R) →
      (∀ i j, i ≠ j → 2 * ρ ≤ dist (a₀ i) (a₀ j)) →
      ∃ a : Fin n → EuclideanSpace ℝ (Fin 3),
        (∀ j, a j ∈ Metric.ball (a₀ j) ρ) ∧
        ∀ x ∈ equilibria q a, x ∈ Metric.ball 0 R →
          let F := fun y : EuclideanSpace ℝ (Fin 3) =>
            ∑ j, (q j / ‖y - a j‖ ^ 3) • (y - a j)
          let A := ∑ j, |q j| / ‖x - a j‖ ^ 2
          ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
            A * ‖v‖ ≤ (C : ℝ) * (n : ℝ) ^ 6 * (R / ρ) ^ 4 * ‖x - a j‖ * ‖fderiv ℝ F x v‖

section Proof

private lemma two_le_of_affineSpan_top {n : ℕ} (hn : 0 < n)
    (b : Fin n → EuclideanSpace ℝ (Fin 3)) (hspan : affineSpan ℝ (Set.range b) = ⊤) :
    2 ≤ n := by
  by_contra hlt
  have hn1 : n = 1 := by omega
  subst hn1
  have hrange : Set.range b = {b 0} := by
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [Fin.eq_zero i]
    · intro hx
      exact ⟨0, hx.symm⟩
  rw [hrange] at hspan
  have hdir : (affineSpan ℝ ({b 0} : Set (EuclideanSpace ℝ (Fin 3)))).direction = ⊥ := by
    simp [direction_affineSpan]
  have htop : (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))).direction = ⊤ :=
    AffineSubspace.direction_top ℝ _ _
  have hbot_eq_top : (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = ⊤ := by
    rw [← hdir, hspan, htop]
  have hdim : Module.finrank ℝ (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) =
      Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [hbot_eq_top]
  simp [finrank_top, finrank_euclideanSpace_fin] at hdim

private lemma injective_of_disjoint_balls {n : ℕ} {ρ : ℝ}
    {a₀ a : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hsep : ∀ i j, i ≠ j → 2 * ρ ≤ dist (a₀ i) (a₀ j))
    (hmem : ∀ j, a j ∈ Metric.ball (a₀ j) ρ) :
    Function.Injective a := by
  intro i j hij
  by_contra hne
  have h1 : dist (a i) (a₀ i) < ρ := Metric.mem_ball.mp (hmem i)
  have h2 : dist (a j) (a₀ j) < ρ := Metric.mem_ball.mp (hmem j)
  have htri : dist (a₀ i) (a₀ j) ≤ dist (a₀ i) (a i) + dist (a i) (a₀ j) := dist_triangle _ _ _
  rw [hij, dist_comm (a₀ i) (a j), ← hij] at htri
  have htri2 : dist (a₀ i) (a₀ j) ≤ dist (a i) (a₀ i) + dist (a j) (a₀ j) := by
    calc dist (a₀ i) (a₀ j) ≤ dist (a₀ i) (a i) + dist (a i) (a₀ j) := dist_triangle _ _ _
      _ = dist (a i) (a₀ i) + dist (a j) (a₀ j) := by rw [dist_comm (a₀ i) (a i), hij]
  have h2r := hsep i j hne
  linarith

private lemma nat_le_two_pow (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1.H2 := by
  rintro ⟨B, d, h1⟩ ⟨C, h2⟩
  let d' : ℕ := max d 1
  let B' : ℕ := C + 6 + 4 * B
  refine ⟨B', d', ?_⟩
  intro n hn p b hb hp hm hspan k hk
  have hn2 : 2 ≤ n := two_le_of_affineSpan_top hn b hspan
  obtain ⟨q, a₀, R, ρ, hq, hR, hρ, hratio, ha₀, hsep, hstab⟩ :=
    h1 n hn p b hb hp hm hspan k hk
  obtain ⟨a, hamem, hcond⟩ := h2 n hn2 q a₀ R ρ hq hR hρ ha₀ hsep
  obtain ⟨T, hT, hsize⟩ := hstab a hamem
  have hinj : Function.Injective a := injective_of_disjoint_balls hsep hamem
  have hnd : B * n ^ d ≤ B' * n ^ d' := by
    have hpow : n ^ d ≤ n ^ d' := Nat.pow_le_pow_right hn (le_max_left d 1)
    have hB : B ≤ B' := by omega
    exact Nat.mul_le_mul hB hpow
  have hexp : C + 6 * n + 4 * B * n ^ d ≤ B' * n ^ d' := by
    have h1n : 1 ≤ n ^ d' := Nat.one_le_pow d' n hn
    have hnle : n ≤ n ^ d' := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ d' := Nat.pow_le_pow_right hn (le_max_right d 1)
    have hndle : n ^ d ≤ n ^ d' := Nat.pow_le_pow_right hn (le_max_left d 1)
    calc C + 6 * n + 4 * B * n ^ d
        ≤ C * n ^ d' + 6 * n ^ d' + 4 * B * n ^ d' := by
          apply Nat.add_le_add
          · apply Nat.add_le_add
            · exact Nat.le_mul_of_pos_right C (Nat.pos_of_ne_zero (by omega))
            · exact Nat.mul_le_mul_left 6 hnle
          · exact Nat.mul_le_mul_left (4 * B) hndle
      _ = B' * n ^ d' := by dsimp [B']; ring
  have hcoef : (C : ℝ) * (n : ℝ) ^ 6 * (R / ρ) ^ 4 ≤ (2 : ℝ) ^ (B' * n ^ d') := by
    have hRρ : R / ρ ≤ (2 : ℝ) ^ (B * n ^ d) := (div_le_iff₀ hρ).mpr hratio
    have hRρ_nonneg : 0 ≤ R / ρ := div_nonneg hR.le hρ.le
    have hC2 : (C : ℝ) ≤ (2 : ℝ) ^ C := nat_le_two_pow C
    have hn2p : (n : ℝ) ^ 6 ≤ (2 : ℝ) ^ (6 * n) := by
      calc (n : ℝ) ^ 6 ≤ ((2 : ℝ) ^ n) ^ 6 :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) (nat_le_two_pow n) 6
        _ = (2 : ℝ) ^ (6 * n) := by rw [← pow_mul, mul_comm]
    have hR4 : (R / ρ) ^ 4 ≤ (2 : ℝ) ^ (4 * B * n ^ d) := by
      calc (R / ρ) ^ 4 ≤ ((2 : ℝ) ^ (B * n ^ d)) ^ 4 :=
            pow_le_pow_left₀ hRρ_nonneg hRρ 4
        _ = (2 : ℝ) ^ (4 * B * n ^ d) := by rw [← pow_mul]; ring_nf
    calc (C : ℝ) * (n : ℝ) ^ 6 * (R / ρ) ^ 4
        ≤ (2 : ℝ) ^ C * (2 : ℝ) ^ (6 * n) * (2 : ℝ) ^ (4 * B * n ^ d) := by
          gcongr
      _ = (2 : ℝ) ^ (C + 6 * n + 4 * B * n ^ d) := by
          rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ (B' * n ^ d') :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  refine ⟨q, a, T, hinj, hq, fun x hx => (hT x hx).1, ?_, ?_⟩
  · intro x hx
    dsimp only
    intro v j
    have hcx := hcond x (hT x hx).1 (hT x hx).2 v j
    exact hcx.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)) (norm_nonneg _))
  · exact hsize.trans (Nat.mul_le_mul_right T.card hnd)

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2
