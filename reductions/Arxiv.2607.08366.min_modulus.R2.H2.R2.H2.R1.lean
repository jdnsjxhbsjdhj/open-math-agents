import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2_H2_R1

open Finset Arxiv.«2607.08366»
open scoped Pointwise

def H1 : Prop :=
  ∀ n M : ℕ, n ≤ 300 → 7 ≤ n → minModulus (n-1) ≤ M → 2*M < minModulus n →
    ∀ A : Finset (ZMod (2*M)), A.card = n → 0 ∈ A → (M : ZMod (2*M)) ∈ A →
      AddSubgroup.closure (A : Set (ZMod (2*M))) = ⊤ →
      (∀ u ∈ A.erase 0, ∀ v ∈ A.erase 0, ∀ k : ℕ,
        (k : ZMod (2*M))*(v-u) = M → ∀ P : Multiset (ZMod (2*M)),
        (∀ x ∈ P, x ∈ A.erase 0) → P.card+k = n →
        2*(P.sum+(k : ZMod (2*M))*u) ≠ 2*(∑ x ∈ A,x)) →
      (∀ m s a c : ℕ, n = m+1 → 2 ≤ s → 2^s ≤ m → n < 2^(s+1) →
        M+2^s = 2^m → a < m → Odd c → ∀ f : ℕ → ZMod (2*M), f a = 0 →
        (∀ i < m, i ≠ a → f i ∈ A.erase 0) →
        A.val = (M : ZMod (2*M)) ::ₘ (↑((List.range m).map f) : Multiset (ZMod (2*M))) →
        (∀ i < m, 2*f i = 2*(c : ZMod (2*M))*((2 : ZMod (2*M))^i-2^a)) → False) →
      ¬ IsValidMod A

def H2 : Prop :=
  ∀ n M : ℕ, 300 < n → 7 ≤ n → minModulus (n-1) ≤ M → 2*M < minModulus n →
    ∀ A : Finset (ZMod (2*M)), A.card = n → 0 ∈ A → (M : ZMod (2*M)) ∈ A →
      AddSubgroup.closure (A : Set (ZMod (2*M))) = ⊤ →
      (∀ u ∈ A.erase 0, ∀ v ∈ A.erase 0, ∀ k : ℕ,
        (k : ZMod (2*M))*(v-u) = M → ∀ P : Multiset (ZMod (2*M)),
        (∀ x ∈ P, x ∈ A.erase 0) → P.card+k = n →
        2*(P.sum+(k : ZMod (2*M))*u) ≠ 2*(∑ x ∈ A,x)) →
      (∀ m s a c : ℕ, n = m+1 → 2 ≤ s → 2^s ≤ m → n < 2^(s+1) →
        M+2^s = 2^m → a < m → Odd c → ∀ f : ℕ → ZMod (2*M), f a = 0 →
        (∀ i < m, i ≠ a → f i ∈ A.erase 0) →
        A.val = (M : ZMod (2*M)) ::ₘ (↑((List.range m).map f) : Multiset (ZMod (2*M))) →
        (∀ i < m, 2*f i = 2*(c : ZMod (2*M))*((2 : ZMod (2*M))^i-2^a)) → False) →
      ¬ IsValidMod A

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2.H2 := by
  intro h1 h2 n M
  by_cases hle : n ≤ 300
  · exact h1 n M hle
  · exact h2 n M (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R2_H2_R1
