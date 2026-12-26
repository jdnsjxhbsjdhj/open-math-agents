import Mathlib

/-!
# Continuity of the constructible derived category over a finite field: the point case

For X_0 = Spec F_q the category D^b_c(X_n, F_l) is controlled by finite modules with a Frobenius
automorphism s, base change to F_{q^(n m)} replaces s by s^m, and Ext^1 classes are cocycle values c
modulo s c - c, restricted by c -> c + s c + ... + s^(k-1) c.

Source: https://mathoverflow.net/questions/140650
Credit: @Kay0k1
-/

namespace OMA.S_mo_140650

theorem main :
    (∀ (M : Type) [AddCommGroup M] [Finite M] (s : M ≃+ M),
      (∃ k : ℕ, 0 < k ∧ ∀ x : M, (⇑s)^[k] x = x)) ∧
    (∀ (M N : Type) [AddCommGroup M] [Finite M] [AddCommGroup N] [Finite N]
      (s : M ≃+ M) (t : N ≃+ N),
      ∃ k : ℕ, 0 < k ∧ ∀ (f : M →+ N) (j : ℕ) (x : M),
        f ((⇑s)^[k * j] x) = (⇑t)^[k * j] (f x)) ∧
    (∀ (M : Type) [AddCommGroup M] [Finite M] (s : M ≃+ M) (m : ℕ), 0 < m →
      ∃ k : ℕ, 0 < k ∧ ∀ c : M, ∑ i ∈ Finset.range k, (⇑s)^[m * i] c = 0) ∧
    (∀ m k : ℕ, 0 < k → ∀ c : ℚ, c ≠ 0 →
      ∑ i ∈ Finset.range k, (⇑(AddEquiv.refl ℚ))^[m * i] c ≠ 0) := by
  sorry

end OMA.S_mo_140650
