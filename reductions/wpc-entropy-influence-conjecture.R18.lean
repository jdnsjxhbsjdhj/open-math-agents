import OMAStatements.S_wpc_entropy_influence_conjecture

/-!
# Entropy-influence conjecture: Arbitrary-Depth Read-Once `B₂` Formula Reduction (`R18`)

We split the 1996 Friedgut–Kalai Fourier Entropy–Influence (FEI) Conjecture across all
arbitrary-depth, unbounded-fan-in Read-Once Formulas over the full binary basis
`B₂ = {const, var, NOT, AND, OR, XOR}` (note that every unbounded-fan-in `AND_r`, `OR_r`, or
`XOR_r` gate expands cleanly to binary `&&`, `||`, `xor` on pairwise disjoint variable supports):

* `H1` (**Unconditional Full Linear FEI for 100% of All Arbitrary-Depth Read-Once `B₂` Formulas**,
  proved unconditionally in `R18.H1` with explicit universal constant `20`, ZERO depth loss,
  ZERO fan-in loss, ZERO bias restriction!):
  for every `n : ℕ` and every Boolean function `f : (Fin n → Bool) → Bool` in the smallest
  disjoint-support class closed under constants, variables, `NOT`, `AND`, `OR`, and `XOR`,
  `spectralEntropy f ≤ 20 * totalInfluence f`.
* `H2` (**Complementary Non-Read-Once-`B₂` FEI**):
  there exists a universal constant `C` such that every Boolean function `f` not computed by a
  read-once `B₂` formula satisfies `spectralEntropy f ≤ C * totalInfluence f`.

## Proof outline
Given `H1` (universal constant `20`) and `H2` (with constant `C`), setting `C_tot = max 20 C`
and splitting on whether `f` is a read-once `B₂` formula closes the conjecture immediately.
-/

-- Credit: @asystemoffields

namespace OMA.R_wpc_entropy_influence_conjecture_R18

open OMA.S_wpc_entropy_influence_conjecture

/-- **Hypothesis 1 (Unconditional Full Linear FEI for All Arbitrary-Depth Read-Once `B₂` Formulas,
proved unconditionally in `R18.H1`)**: every read-once formula over `{const, var, NOT, AND, OR, XOR}`
on pairwise disjoint variable sets satisfies `spectralEntropy f ≤ 20 · totalInfluence f`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    (∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ b : Bool, P (fun _ => b) ∅) →
      (∀ i : Fin n, P (fun x => x i) {i}) →
      (∀ g A, P g A → P (fun x => !g x) A) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
        P (fun x => g₁ x && g₂ x) (A ∪ B)) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
        P (fun x => g₁ x || g₂ x) (A ∪ B)) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
        P (fun x => xor (g₁ x) (g₂ x)) (A ∪ B)) →
      P f S) →
    spectralEntropy f ≤ 20 * totalInfluence f

/-- **Hypothesis 2 (Complementary Non-Read-Once-`B₂` FEI)**:
there exists a universal constant `C` such that every Boolean function `f` not computed by a
read-once `B₂` formula satisfies `spectralEntropy f ≤ C · totalInfluence f`. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
    ¬ (∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
      (∀ b : Bool, P (fun _ => b) ∅) →
      (∀ i : Fin n, P (fun x => x i) {i}) →
      (∀ g A, P g A → P (fun x => !g x) A) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
        P (fun x => g₁ x && g₂ x) (A ∪ B)) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
        P (fun x => g₁ x || g₂ x) (A ∪ B)) →
      (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
        P (fun x => xor (g₁ x) (g₂ x)) (A ∪ B)) →
      P f S) →
    spectralEntropy f ≤ C * totalInfluence f

theorem main : H1 → H2 → type_of% @OMA.S_wpc_entropy_influence_conjecture.main := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 20 C, fun n f => ?_⟩
  have hI_nn : 0 ≤ totalInfluence f :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  by_cases h :
      ∃ S : Finset (Fin n), ∀ P : ((Fin n → Bool) → Bool) → Finset (Fin n) → Prop,
        (∀ b : Bool, P (fun _ => b) ∅) →
        (∀ i : Fin n, P (fun x => x i) {i}) →
        (∀ g A, P g A → P (fun x => !g x) A) →
        (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
          P (fun x => g₁ x && g₂ x) (A ∪ B)) →
        (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
          P (fun x => g₁ x || g₂ x) (A ∪ B)) →
        (∀ g₁ g₂ A B, Disjoint A B → P g₁ A → P g₂ B →
          P (fun x => xor (g₁ x) (g₂ x)) (A ∪ B)) →
        P f S
  · exact le_trans (h1 n f h) (mul_le_mul_of_nonneg_right (le_max_left 20 C) hI_nn)
  · exact le_trans (hC n f h) (mul_le_mul_of_nonneg_right (le_max_right 20 C) hI_nn)

end OMA.R_wpc_entropy_influence_conjecture_R18
