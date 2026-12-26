import OMAReductions.R_arxiv_2506_22564_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2506_22564_R1_H1_R1

open OMA.S_arxiv_2506_22564 Matrix
open scoped BigOperators

def H1 : Prop :=
  ∀ n c : ℕ, n ≤ 300 → 1 ≤ c → ∀ hcn : c ≤ n, momentCount n c ≤ rowCount n c →
    (∀ m : ℕ, c ≤ m → m < n → rowCount m c < momentCount m c) →
    ∃ (z : Fin (blockRank n c) → Fin n → ℂ) (w : Fin (blockRank n c) → ℂ) (p : Fin (c + 1) → Fin (blockRank n c)),
    (∀ k, w k ≠ 0) ∧ (basisMatrix (r := blockRank n c) (moment z w)).det ≠ 0 ∧
    (∀ y : Exponents n → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank n c) γ → y γ = 0) →
      SatisfiesE1 (blockRank n c) (moment z w) y → y = 0) ∧
    (Matrix.of fun k i : Fin (c + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i).det ≠ 0 ∧
    ∀ cc : Exponents n → Exponents n → ℂ,
      (∀ θ k, ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, cc θ b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) →
    ∀ a : Fin n → Fin (c + 1) → ℂ, (∀ j k, z (p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i) →
    ∀ u : Exponents n → ℂ,
      (∀ δ, (degree δ = 4 → (∑ i : Fin n, if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
      (∀ η (j : Fin n), degree η = 3 → 2 ≤ (∑ i : Fin n, if (i : ℕ) < c then η i else 0) → c ≤ (j : ℕ) →
        u (η + variableExponent j) = ∑ i : Fin c, a j i.succ * u (η + variableExponent (Fin.castLE hcn i))) →
      (∀ q θ, degree q = 2 → (∑ i : Fin n, if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin n, if (i : ℕ) < c then θ i else 0) = 0 →
        u (q + θ) = ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
      u = 0

def H2 : Prop :=
  ∀ n c : ℕ, 300 < n → 1 ≤ c → ∀ hcn : c ≤ n, momentCount n c ≤ rowCount n c →
    (∀ m : ℕ, c ≤ m → m < n → rowCount m c < momentCount m c) →
    ∃ (z : Fin (blockRank n c) → Fin n → ℂ) (w : Fin (blockRank n c) → ℂ) (p : Fin (c + 1) → Fin (blockRank n c)),
    (∀ k, w k ≠ 0) ∧ (basisMatrix (r := blockRank n c) (moment z w)).det ≠ 0 ∧
    (∀ y : Exponents n → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank n c) γ → y γ = 0) →
      SatisfiesE1 (blockRank n c) (moment z w) y → y = 0) ∧
    (Matrix.of fun k i : Fin (c + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i).det ≠ 0 ∧
    ∀ cc : Exponents n → Exponents n → ℂ,
      (∀ θ k, ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, cc θ b * ∏ i, z k i ^ b i = ∏ i, z k i ^ θ i) →
    ∀ a : Fin n → Fin (c + 1) → ℂ, (∀ j k, z (p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin c => z (p k) (Fin.castLE hcn i')) : Fin (c + 1) → ℂ) i) →
    ∀ u : Exponents n → ℂ,
      (∀ δ, (degree δ = 4 → (∑ i : Fin n, if (i : ℕ) < c then δ i else 0) < 2) → u δ = 0) →
      (∀ η (j : Fin n), degree η = 3 → 2 ≤ (∑ i : Fin n, if (i : ℕ) < c then η i else 0) → c ≤ (j : ℕ) →
        u (η + variableExponent j) = ∑ i : Fin c, a j i.succ * u (η + variableExponent (Fin.castLE hcn i))) →
      (∀ q θ, degree q = 2 → (∑ i : Fin n, if (i : ℕ) < c then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin n, if (i : ℕ) < c then θ i else 0) = 0 →
        u (q + θ) = ∑ b ∈ (monomialBasis n (blockRank n c)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
      u = 0

theorem main : H1 → H2 → OMA.R_arxiv_2506_22564_R1.H1 := by
  intro h1 h2 n c
  by_cases hle : n ≤ 300
  · exact h1 n c hle
  · exact h2 n c (by omega)

end OMA.R_arxiv_2506_22564_R1_H1_R1
