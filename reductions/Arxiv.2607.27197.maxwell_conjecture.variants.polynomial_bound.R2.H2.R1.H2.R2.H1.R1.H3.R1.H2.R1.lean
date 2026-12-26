import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Factor the integral polynomial-bit-size well-conditioned transfer H2 into two
components:
1. H1: Unbounded integerization of normalized full-span Morse configurations:
   any finite equilibrium sample S persists with the same cardinality as a
   finite sample of nondegenerate equilibria for some nonzero, non-neutral,
   injective integer configuration (with no bit-size bound).
2. H2: Purely discrete integer-to-integer bit-size compression and conditioning
   for n >= 4: removing all real-parameter normalization, full-span, and global
   Morse hypotheses from the transfer target.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

open Arxiv.«2607.27197»
open scoped BigOperators

/-- Unbounded integerization: any finite equilibrium sample of a normalized
full-span Morse configuration persists with equal cardinality as a sample of
nondegenerate equilibria of some nonzero, non-neutral, injective integer
configuration. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (b : Fin n → EuclideanSpace ℝ (Fin 3))
    (S : Finset (EuclideanSpace ℝ (Fin 3))),
    Function.Injective b → affineSpan ℝ (Set.range b) = ⊤ →
    b ⟨0, hn⟩ = 0 → (∀ j, ‖b j‖ ≤ 1) → (∃ j, ‖b j‖ = 1) →
    (∀ j, p j ≠ 0) → (∑ j, |p j|) = 1 →
    (∀ x ∈ equilibria p b, HasNondegenerateHessianAt (potential p b) x) →
    (∀ x ∈ S, x ∈ equilibria p b) →
    ∃ (p₀ : Fin n → ℤ) (b₀ : Fin n → Fin 3 → ℤ) (S₀ : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ j, p₀ j ≠ 0) ∧ (∑ j, p₀ j) ≠ 0 ∧ Function.Injective b₀ ∧
      (let pR : Fin n → ℝ := fun j => (p₀ j : ℝ)
       let bR : Fin n → EuclideanSpace ℝ (Fin 3) :=
         fun j => WithLp.toLp 2 (fun k => (b₀ j k : ℝ))
       ∀ x ∈ S₀, x ∈ nondegenerateEquilibria pR bR) ∧
      S₀.card = S.card

/-- Purely discrete integer-to-integer bit-size compression and conditioning
transfer for n >= 4 nonzero, non-neutral, injective integer configurations. -/
def H2 : Prop :=
  ∃ B d : ℕ, ∀ (n : ℕ), 4 ≤ n →
    ∀ (p₀ : Fin n → ℤ) (b₀ : Fin n → Fin 3 → ℤ)
      (S₀ : Finset (EuclideanSpace ℝ (Fin 3))),
      (∀ j, p₀ j ≠ 0) → (∑ j, p₀ j) ≠ 0 → Function.Injective b₀ →
      (let pR : Fin n → ℝ := fun j => (p₀ j : ℝ)
       let bR : Fin n → EuclideanSpace ℝ (Fin 3) :=
         fun j => WithLp.toLp 2 (fun k => (b₀ j k : ℝ))
       ∀ x ∈ S₀, x ∈ nondegenerateEquilibria pR bR) →
      ∃ (q : Fin n → ℤ) (a₀ : Fin n → Fin 3 → ℤ) (S' : Finset (EuclideanSpace ℝ (Fin 3))),
        (∀ j, q j ≠ 0) ∧ (∑ j, q j) ≠ 0 ∧ Function.Injective a₀ ∧
        (∀ j, (|q j| : ℝ) ≤ (2 : ℝ) ^ (B * n ^ d)) ∧
        (∀ j k, (|a₀ j k| : ℝ) ≤ (2 : ℝ) ^ (B * n ^ d)) ∧
        (let qR : Fin n → ℝ := fun j => (q j : ℝ)
         let aR : Fin n → EuclideanSpace ℝ (Fin 3) :=
           fun j => WithLp.toLp 2 (fun k => (a₀ j k : ℝ))
         (∀ x ∈ S', x ∈ equilibria qR aR) ∧
         (∀ x ∈ S',
           let F := fun y : EuclideanSpace ℝ (Fin 3) =>
             ∑ j, (qR j / ‖y - aR j‖ ^ 3) • (y - aR j)
           let A := ∑ j, |qR j| / ‖x - aR j‖ ^ 2
           ∀ (v : EuclideanSpace ℝ (Fin 3)) (j : Fin n),
             A * ‖v‖ ≤ (2 : ℝ) ^ (B * n ^ d) * ‖x - aR j‖ * ‖fderiv ℝ F x v‖)) ∧
        S₀.card ≤ (B * n ^ d) * S'.card

section Proof

private lemma four_le_of_affineSpan_top {n : ℕ} (hn : 0 < n)
    (b : Fin n → EuclideanSpace ℝ (Fin 3)) (hspan : affineSpan ℝ (Set.range b) = ⊤) :
    4 ≤ n := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  let T : Finset (EuclideanSpace ℝ (Fin 3)) :=
    (Finset.univ.erase j₀).image (fun j => b j - b j₀)
  have hT_card : T.card ≤ n - 1 := by
    calc T.card ≤ (Finset.univ.erase j₀).card := Finset.card_image_le
      _ = (Finset.univ : Finset (Fin n)).card - 1 := Finset.card_erase_of_mem (Finset.mem_univ j₀)
      _ = n - 1 := by simp
  have hvec_le : vectorSpan ℝ (Set.range b) ≤ Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    have hmem : ∀ k : Fin n, b k - b j₀ ∈ Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro k
      by_cases hk : k = j₀
      · subst hk
        simp
      · apply Submodule.subset_span
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩)
    have hdiff : b i -ᵥ b j = (b i - b j₀) - (b j - b j₀) := by
      simp [vsub_eq_sub]
    change b i -ᵥ b j ∈ Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))
    rw [hdiff]
    exact Submodule.sub_mem _ (hmem i) (hmem j)
  have hdir_top : vectorSpan ℝ (Set.range b) = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  have hspan_top : Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin 3))) = ⊤ :=
    top_unique (hdir_top ▸ hvec_le)
  have hdim_le : Module.finrank ℝ (Submodule.span ℝ (T : Set (EuclideanSpace ℝ (Fin 3)))) ≤ T.card :=
    finrank_span_finset_le_card (R := ℝ) T
  rw [hspan_top, finrank_top, finrank_euclideanSpace_fin] at hdim_le
  omega

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  rintro hInt ⟨B, d, hComp⟩
  refine ⟨B, d, ?_⟩
  intro n hn p b S hb hspan hb0 hble hbeq hp hpl1 hmorse hS
  have hn4 : 4 ≤ n := four_le_of_affineSpan_top hn b hspan
  obtain ⟨p₀, b₀, S₀, hp₀, hsum₀, hb₀, hS₀, hcard₀⟩ :=
    hInt n hn p b S hb hspan hb0 hble hbeq hp hpl1 hmorse hS
  obtain ⟨q, a₀, S', hq, hqsum, hainj, hqbd, habd, hS', hcard'⟩ :=
    hComp n hn4 p₀ b₀ S₀ hp₀ hsum₀ hb₀ hS₀
  refine ⟨q, a₀, S', hq, hqsum, hainj, hqbd, habd, hS', ?_⟩
  rw [← hcard₀]
  exact hcard'

end Proof

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
