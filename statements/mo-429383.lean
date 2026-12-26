import Mathlib

/-!
Source: https://mathoverflow.net/questions/429383
Credit: @Kay0k1

Rank one model (G = SL2). H_*(Gr) is a polynomial algebra on one primitive class x (the homology of the loop space of S^3), so the cup product on the dual is binomial convolution of the values on the powers x^n. With d_n the basis dual to x^n: d_a d_b = binom(a+b, a) d_(a+b), the n-th power of e = d_1 equals n! d_n, hence the pairing of e^n with x^m is n! when n = m and zero otherwise. Over the integers no integer multiple of e^n equals d_n for n >= 2, so integrally the cohomology is the divided power algebra and not Z[e].

Caveats: rank one only. The identifications of x^n with Schubert classes and of e with the principal nilpotent of the dual Lie algebra are topological and representation theoretic inputs that are not formalized.
-/

namespace OMA.S_mo_429383

theorem main :
  ∀ cv : (R : Type) → [CommRing R] → (ℕ → R) → (ℕ → R) → ℕ → R,
  (∀ (R : Type) [CommRing R] (f g : ℕ → R) (n : ℕ),
    cv R f g n = ∑ k ∈ Finset.range (n + 1), (n.choose k) * (f k * g (n - k))) →
  (∀ (R : Type) [CommRing R] (a b : ℕ),
    cv R (Pi.single a 1) (Pi.single b 1) = ((a + b).choose a) • Pi.single (a + b) 1) ∧
  (∀ (R : Type) [CommRing R] (n m : ℕ),
    ((cv R (Pi.single 1 1))^[n] (Pi.single 0 1)) m = if m = n then (n.factorial : R) else 0) ∧
  (∀ n : ℕ, 2 ≤ n → ∀ c : ℤ,
    c • ((cv ℤ (Pi.single 1 1))^[n] (Pi.single 0 1)) ≠ Pi.single n 1) := by
  sorry

end OMA.S_mo_429383
