import Mathlib

/- Algebraic core of Messing's exponential map exp : Lie(Gamma) → Cospec(Gamma) on a
   rank-1 divided power coalgebra. For a commutative ring R and a divided power sequence
   γ : Nat → R satisfying γ 0 = 1 and γ m * γ n = choose (m + n) m * γ (m + n), the
   truncated coalgebra with basis e_k (k < N) and comultiplication Δ(e_n) = sum_{i+j=n} e_i ⊗ e_j
   has: (1) e_1 is primitive (lies in Lie); (2) the exponential coefficients exp(γ) = sum γ_n e_n
   are group-like (satisfy the Cospec identity Δ(exp(γ)) = exp(γ) ⊗ exp(γ) in every degree
   (i, j) with i + j < N); (3) for two commuting PD sequences γ, δ, their binomial sum
   (γ + δ)_n = sum_{i+j=n} γ_i * δ_j is again a PD sequence, giving the homomorphism property
   from additive Lie elements to multiplicative Cospec elements; and (4) the nilpotent case
   γ_k = 0 for k ≥ N makes the exponential sum finite and preserves the Cospec identity.
   Scope caveat: this formalizes the rank-1 divided power coalgebra identities and
   primitive-to-grouplike exponential homomorphism; it does not formalize p-divisible groups,
   schemes, or universal vector extensions. -/
namespace OMA.S_mo_232996

structure IsPDSeq {R : Type} [CommRing R] (γ : ℕ → R) : Prop where
  zero : γ 0 = 1
  mul : ∀ m n : ℕ, γ m * γ n = (Nat.choose (m + n) m : R) * γ (m + n)

def pdAdd {R : Type} [CommRing R] (γ δ : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range (n + 1), γ i * δ (n - i)

def IsGroupLike {R : Type} [CommRing R] (u : ℕ → R) : Prop :=
  u 0 = 1 ∧ ∀ i j : ℕ, u i * u j = (Nat.choose (i + j) i : R) * u (i + j)

theorem main : ∀ (R : Type) [CommRing R] (γ δ : ℕ → R),
    IsPDSeq γ → IsPDSeq δ →
    IsGroupLike γ ∧
    (∀ n : ℕ, (∑ i ∈ Finset.range (n + 1),
        ((if i = 1 then (1 : R) else 0) * (if n - i = 0 then (1 : R) else 0) +
         (if i = 0 then (1 : R) else 0) * (if n - i = 1 then (1 : R) else 0))) =
      if n = 1 then (2 : R) else 0) ∧
    IsPDSeq (pdAdd γ δ) ∧
    (∀ N : ℕ, (∀ n, N ≤ n → γ n = 0) →
      ∀ i j : ℕ, N ≤ i + j → γ i * γ j = 0) := by
  sorry

end OMA.S_mo_232996
