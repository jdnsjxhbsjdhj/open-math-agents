import Mathlib

/-!
# Periodic Degreewise-Finite Graded-Commutative Rings Are Noetherian

Source: https://mathoverflow.net/questions/429001

In MathOverflow question 429001 ("Are telescopes Noetherian?"), the author asks
whether there exists a compact `T(h)`-local ring spectrum `A` with Noetherian
homotopy ring `π_* A`, and notes for `h = 1`:
- `π_*(S/p)` is periodic (of order `8` or `2(p-1)`) and finite in each degree.
- These properties are generic (closed under extensions and retracts).
- They imply Noetherianness when the spectrum in question is a ring.

This statement formalizes those two algebraic theorems in full generality:
1. For any period `d : ℕ` and `ℤ`-graded abelian groups:
   - Extensions: given exact sequences `0 → A_n → B_n → C_n → 0` with `A, C`
     degreewise finite, `B` is degreewise finite with `|B_n| = |A_n| · |C_n|`,
     and inherits `d`-periodicity if `B` carries a compatible `d`-shift.
   - Retracts: given `i_n : A_n →+ B_n`, `r_n : B_n →+ A_n` with `r_n ∘ i_n = id`,
     if `B` is degreewise finite then `A` is degreewise finite; if moreover `B` is
     `d`-periodic via a shift commuting with the idempotent `i_n ∘ r_n`, then `A`
     is `d`-periodic.
2. Let `R` be a ring equipped with a `ℤ`-grading `A : ℤ → AddSubgroup R` spanning
   `R` (`⨆ n : ℤ, A n = ⊤`) that is graded-commutative (`a * b = (-1)^(i * j) •
   (b * a)` for `a ∈ A i`, `b ∈ A j`), degreewise finite (`∀ n : ℤ, Finite (A n)`),
   and `d`-periodic for some `d > 0` (there exists a unit `u : Rˣ` with
   `(u : R) ∈ A d` and `(↑u⁻¹ : R) ∈ A (-d)`). Then `R` is both left- and
   right-Noetherian (`IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ`).

Note: the hypothesis `⨆ n : ℤ, A n = ⊤` is strictly weaker than requiring a
direct-sum decomposition, so the theorem covers all `ℤ`-graded rings. In
particular `u^2` is a central unit of degree `2d` and `A 0` is a finite central
commutative subring, so `R` is a finitely generated module over the commutative
Noetherian ring `MvPolynomial (Fin 2) (A 0)`.

What is not stated: the question's open research questions about `T(h)`-local
spectra for `h ≥ 2`, and the explicit calculation of `π_*(S/p)`.

Credit: @yhay81
-/

namespace OMA.S_mo_429001

universe u

/-- A `ℤ`-graded family of abelian groups. -/
structure GradedAb where
  G : ℤ → Type u
  [inst : ∀ n, AddCommGroup (G n)]

instance gradedAbInst (M : GradedAb.{u}) (n : ℤ) : AddCommGroup (M.G n) := M.inst n

/-- A `d`-periodicity structure on a `ℤ`-graded abelian group. -/
structure Periodicity (M : GradedAb.{u}) (d : ℕ) where
  shift : ∀ n : ℤ, M.G n ≃+ M.G (n + d)

/-- Degreewise finiteness of a `ℤ`-graded abelian group. -/
def DegFinite (M : GradedAb.{u}) : Prop := ∀ n : ℤ, Finite (M.G n)

/-- A degreewise-finite, `d`-periodic graded-commutative ring (internal `ℤ`-grading). -/
structure IsPeriodicFiniteGradedComm {R : Type u} [Ring R] (A : ℤ → AddSubgroup R)
    (d : ℕ) : Prop where
  pos_d : 0 < d
  graded_one : (1 : R) ∈ A 0
  graded_mul : ∀ {i j : ℤ} {a b : R}, a ∈ A i → b ∈ A j → a * b ∈ A (i + j)
  graded_comm : ∀ {i j : ℤ} {a b : R}, a ∈ A i → b ∈ A j → a * b = ((-1 : ℤ) ^ (i * j).natAbs) • (b * a)
  graded_span : ⨆ n : ℤ, A n = ⊤
  deg_finite : ∀ n : ℤ, Finite (A n)
  period_unit : ∃ u : Rˣ, (u : R) ∈ A (d : ℤ) ∧ ((u⁻¹ : Rˣ) : R) ∈ A (-(d : ℤ))

theorem main : (∀ (A B C : GradedAb.{u}) (f : ∀ n, A.G n →+ B.G n) (g : ∀ n, B.G n →+ C.G n), (∀ n, Function.Injective (f n)) → (∀ n, Function.Surjective (g n)) → (∀ n, (g n).ker = (f n).range) → DegFinite A → DegFinite C → DegFinite B ∧ (∀ n, Nat.card (B.G n) = Nat.card (A.G n) * Nat.card (C.G n))) ∧ (∀ (d : ℕ) (A B : GradedAb.{u}) (i : ∀ n, A.G n →+ B.G n) (r : ∀ n, B.G n →+ A.G n) (pB : Periodicity B d), (∀ n a, r n (i n a) = a) → (∀ n b, pB.shift n (i n (r n b)) = i (n + d) (r (n + d) (pB.shift n b))) → DegFinite B → DegFinite A ∧ Nonempty (Periodicity A d)) ∧ (∀ {R : Type u} [Ring R] (A : ℤ → AddSubgroup R) (d : ℕ), IsPeriodicFiniteGradedComm A d → IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ) := by sorry

end OMA.S_mo_429001
