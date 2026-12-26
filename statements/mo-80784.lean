import Mathlib

/-!
# Belyi maps: the rational step behind the Grothendieck-Teichmuller picture

Source: https://mathoverflow.net/questions/80784

The post asks whether the Grothendieck-Teichmuller philosophy says something about how Gal(Q) acts on varieties over Q,
beyond describing Gal(Q) itself. The bridge is the theorem of Belyi: a curve over the algebraic numbers is defined over
the algebraic numbers if and only if it is a cover of the projective line unramified outside 0, 1 and infinity. So the
outer action of Gal(Q) on the profinite fundamental group of P^1 minus 0, 1, infinity controls its action on all such
covers (dessins), and Belyi derived the faithfulness of that action from it.

This file states the explicit step of the proof of Belyi that moves rational branch points into 0, 1, infinity.
`belyi K m n` is the polynomial c X^m (1 - X)^n with c = (m + n)^(m + n) / (m^m n^n). `main` states:
1. for every field K of characteristic zero and all m, n at least 1: the polynomial sends 0 and 1 to 0 and the point
   m / (m + n) to 1, every critical point lies in the set of these three points, and so every critical value is 0 or 1;
2. every rational number different from 0 and 1 is moved into the open interval (0, 1) by one of the maps
   x, 1 / x, x / (x - 1), which permute 0, 1 and infinity;
3. every rational number in (0, 1) has the form m / (m + n) with m, n at least 1.
-/

namespace OMA.S_mo_80784

/-- The Belyi polynomial c X^m (1 - X)^n with c = (m + n)^(m + n) / (m^m n^n). -/
noncomputable def belyi (K : Type) [Field K] (m n : ℕ) : Polynomial K :=
  Polynomial.C (((m + n : ℕ) : K) ^ (m + n) / ((m : K) ^ m * (n : K) ^ n)) * Polynomial.X ^ m *
    (1 - Polynomial.X) ^ n

theorem main :
    (∀ (K : Type) [Field K] [CharZero K] (m n : ℕ), 0 < m → 0 < n →
      (belyi K m n).eval 0 = 0 ∧ (belyi K m n).eval 1 = 0 ∧
      (belyi K m n).eval ((m : K) / ((m + n : ℕ) : K)) = 1 ∧
      (∀ x : K, (Polynomial.derivative (belyi K m n)).eval x = 0 →
        x = 0 ∨ x = 1 ∨ x = (m : K) / ((m + n : ℕ) : K)) ∧
      (∀ x : K, (Polynomial.derivative (belyi K m n)).eval x = 0 →
        (belyi K m n).eval x = 0 ∨ (belyi K m n).eval x = 1)) ∧
    (∀ q : ℚ, q ≠ 0 → q ≠ 1 →
      (0 < q ∧ q < 1) ∨ (0 < 1 / q ∧ 1 / q < 1) ∨ (0 < q / (q - 1) ∧ q / (q - 1) < 1)) ∧
    (∀ q : ℚ, 0 < q → q < 1 → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ q = (m : ℚ) / ((m + n : ℕ) : ℚ)) := by
  sorry

end OMA.S_mo_80784
