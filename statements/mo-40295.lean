import Mathlib

/-!
# Reduced Binary Quadratic Forms of Discriminant -4p (p ≡ 1 mod 4) and Parity of h(-4p)

Source: https://mathoverflow.net/q/40295 (question body and comments C0–C2).

For a prime `p ≡ 1 (mod 4)`, the question considers the set `Q` of positive definite
primitive binary quadratic forms `a X² + b X Y + c Y²` over `ℤ` with `a > 0` and
discriminant `b² - 4 a c = -4 p`, whose `SL(2, ℤ)`-equivalence classes correspond to the
ideal class group of `ℤ[√(-p)]` and act torsor-like on supersingular elliptic curves over
`𝔽_p` with `𝔽_p`-rational endomorphism ring `ℤ[√(-p)]`.

We formalize the classical Gauss reduction and 2-torsion (ambiguous form) structure of `Q`:
1. A triple `(a, b, c) ∈ ℤ³` is a *reduced form of discriminant `-4p`* (`IsReduced4p p a b c`) iff:
   - `a > 0`, `c > 0`, `b² - 4 a c = -4 p`, `Int.gcd a (Int.gcd b c) = 1`,
   - `|b| ≤ a ≤ c`, and if `|b| = a` or `a = c`, then `b ≥ 0`.
2. **Gauss reduction bound:** every reduced form satisfies `3 a² ≤ 4 p` (in particular the set
   of reduced forms `reducedSet p : Finset (ℤ × ℤ × ℤ)` is finite and explicitly bounded!).
3. **Inverse involution:** for any reduced form `(a, b, c)` with `0 < |b| < a < c`, its
   opposite `(a, -b, c)` is also reduced and strictly distinct from `(a, b, c)`.
4. **Exact classification of ambiguous (self-inverse) reduced forms:** for EVERY prime
   `p ≡ 1 (mod 4)`, a reduced form satisfies `b = 0 ∨ |b| = a ∨ a = c` if and only if
   `(a, b, c) = (1, 0, p)` (the principal form `X² + p Y²`) OR
   `(a, b, c) = (2, 2, (p + 1) / 2)` (the unique nontrivial 2-torsion form!).
5. **Exact parity theorem:** for EVERY prime `p ≡ 1 (mod 4)`, the class number
   `h(-4p) := (reducedSet p).card` is **even** (`Even (reducedSet p).card`) and `≥ 2`!
6. **Concrete checks:** `h(-20) = 2` (`p = 5`), `h(-52) = 2` (`p = 13`), `h(-68) = 4` (`p = 17`),
   and the root-in-`ℍ` property: for any `(a, b, c)` with `a > 0` and `b² - 4 a c = -4 p`,
   `τ = (-b + i √(4p)) / (2a) ∈ ℂ` satisfies `a τ² + b τ + c = 0` and `τ.im > 0`!

Not formalized: the `SL(2, ℤ)`-equivalence proof that each class contains a unique reduced
form, or the class-group torsor action on supersingular elliptic curves over `𝔽_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_40295

/-- Predicate that `(a, b, c)` is a reduced primitive positive definite binary quadratic form
of discriminant `-4p`. -/
def IsReduced4p (p : ℕ) (a b c : ℤ) : Prop :=
  0 < a ∧ 0 < c ∧ b ^ 2 - 4 * a * c = -(4 * (p : ℤ)) ∧
  Int.gcd a (Int.gcd b c) = 1 ∧
  |b| ≤ a ∧ a ≤ c ∧ (|b| = a ∨ a = c → 0 ≤ b)

/-- Decidable instance for `IsReduced4p`. -/
instance instDecidableIsReduced4p (p : ℕ) (a b c : ℤ) : Decidable (IsReduced4p p a b c) := by
  unfold IsReduced4p; infer_instance

/-- Finite set containing all reduced forms of discriminant `-4p` (using `a ≤ 2p`, `|b| ≤ a`,
`c ≤ p + 1` — actually `a ≤ p` and `c = (b² + 4p) / (4a) ≤ 2p`!). -/
noncomputable def reducedSet (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (((Finset.Icc (1 : ℤ) (p : ℤ)).product
    ((Finset.Icc (-(p : ℤ)) (p : ℤ)).product (Finset.Icc (1 : ℤ) (2 * (p : ℤ))))).filter
      fun t => IsReduced4p p t.1 t.2.1 t.2.2)

theorem main : ∀ (p : ℕ), Nat.Prime p → p % 4 = 1 → (∀ a b c : ℤ, IsReduced4p p a b c → 3 * a ^ 2 ≤ 4 * (p : ℤ)) ∧ (∀ a b c : ℤ, IsReduced4p p a b c → (a, b, c) ∈ reducedSet p) ∧ (∀ a b c : ℤ, IsReduced4p p a b c → (b = 0 ∨ |b| = a ∨ a = c ↔ (a, b, c) = (1, 0, (p : ℤ)) ∨ (a, b, c) = (2, 2, ((p : ℤ) + 1) / 2))) ∧ (∀ a b c : ℤ, IsReduced4p p a b c → ¬(b = 0 ∨ |b| = a ∨ a = c) → IsReduced4p p a (-b) c ∧ (a, -b, c) ≠ (a, b, c)) ∧ (2 ≤ (reducedSet p).card ∧ Even (reducedSet p).card) ∧ ((reducedSet 5).card = 2 ∧ (reducedSet 13).card = 2 ∧ (reducedSet 17).card = 4) ∧ (∀ a b c : ℤ, 0 < a → b ^ 2 - 4 * a * c = -(4 * (p : ℤ)) → let τ : ℂ := ((-(b : ℝ) : ℂ) + Complex.I * (Real.sqrt (4 * (p : ℝ)) : ℂ)) / (2 * (a : ℂ)); (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 ∧ 0 < τ.im) := by sorry

end OMA.S_mo_40295
