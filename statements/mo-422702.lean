import Mathlib

/- The colimit step in the computation of the motivic nearby cycles of the unit along the
Kummer tower. Index the tower by positive integers ordered by divisibility; for n dividing m
the transition on the twisted summand is multiplication by m/n. Part 1: with integer
coefficients the system n maps to Z, transition multiplication by m/n, has colimit Q, with
legs k maps to k/n; this is the universal property in an arbitrary abelian group B.
Part 2: these legs are compatible. Part 3: with torsion coefficients Z/N the colimit is zero,
every compatible family out of the system vanishes, matching the etale case. Part 4: the
colimit Q admits no nonzero map to Z, so the twisted summand Q(-1)[-1] is not Z(-1)[-1]. -/
namespace OMA.S_mo_422702

theorem main :
    (∀ (B : Type) [AddCommGroup B] (g : ℕ → ℤ →+ B),
      (∀ n m : ℕ, 0 < n → n ∣ m → 0 < m → ∀ k : ℤ, g m (((m / n : ℕ) : ℤ) * k) = g n k) →
      ∃! h : ℚ →+ B, ∀ n : ℕ, 0 < n → ∀ k : ℤ, h ((k : ℚ) / (n : ℚ)) = g n k) ∧
    (∀ n m : ℕ, 0 < n → n ∣ m → 0 < m → ∀ k : ℤ,
      ((((m / n : ℕ) : ℤ) * k : ℤ) : ℚ) / (m : ℚ) = (k : ℚ) / (n : ℚ)) ∧
    (∀ N : ℕ, 0 < N → ∀ (B : Type) [AddCommGroup B] (g : ℕ → ZMod N →+ B),
      (∀ n m : ℕ, 0 < n → n ∣ m → 0 < m → ∀ x : ZMod N,
        g m (((m / n : ℕ) : ZMod N) * x) = g n x) →
      ∀ n : ℕ, 0 < n → g n = 0) ∧
    (∀ e : ℚ →+ ℤ, e = 0) := by
  sorry

end OMA.S_mo_422702
