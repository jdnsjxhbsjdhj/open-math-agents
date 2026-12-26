import Mathlib

/-!
# Topological obstructions to subcritical fillings of unit cotangent bundles

Source: https://mathoverflow.net/questions/432850

Given a closed orientable manifold `M` of dimension `n = m + 1`, under which conditions does its unit
cotangent bundle `ST*M` admit a subcritical Weinstein filling `W`?

`main` gives necessary conditions, from cohomology with coefficients in all fields:
either the Euler characteristic of `M` is `1` or `-1`, or it is `0`, `n` is odd and `M` has the
cohomology of a sphere over every field.  In particular (second part) the unit cotangent bundle of a
closed orientable surface never has a subcritical filling.

For each field `F` the structure `FillingCohomology` records
* `A`, `B`, `C`: the cohomology rings of `M`, `ST*M`, `W` with their cup products;
* Poincare duality for `M`, and the Gysin sequence of the sphere bundle `ST*M → M`, with Euler class
  equal to the Euler characteristic `χ` times the generator;
* for the filling: `W` has real dimension `2n` and is built from handles of index less than `n`, so
  its cohomology vanishes from degree `n` on, and restriction to the boundary is an isomorphism in
  degrees less than `n`.  The Euler characteristics `χ` of `M` and `χW` of `W` are the same for all
  fields.
These are the standard facts about such a filling and are the only input; contact topology (which
gives further restrictions) is not used, and sufficiency is not claimed.
-/

namespace OMA.S_mo_432850

/-- Cohomology over `F` of a closed oriented connected manifold `M` of dimension `m + 1`, of its unit
cotangent bundle, and of a subcritical filling `W` of the latter. -/
structure FillingCohomology (F : Type) [Field F] (m : ℕ) (χ χW : ℤ) where
  (A B C : ℕ → Type)
  [groupA : ∀ k, AddCommGroup (A k)] [groupB : ∀ k, AddCommGroup (B k)]
  [groupC : ∀ k, AddCommGroup (C k)]
  [moduleA : ∀ k, Module F (A k)] [moduleB : ∀ k, Module F (B k)] [moduleC : ∀ k, Module F (C k)]
  [finA : ∀ k, FiniteDimensional F (A k)] [finB : ∀ k, FiniteDimensional F (B k)]
  [finC : ∀ k, FiniteDimensional F (C k)]
  /-- cup products -/
  cupA : ∀ {i j k : ℕ}, i + j = k → A i →ₗ[F] A j →ₗ[F] A k
  cupB : ∀ {i j k : ℕ}, i + j = k → B i →ₗ[F] B j →ₗ[F] B k
  cupC : ∀ {i j k : ℕ}, i + j = k → C i →ₗ[F] C j →ₗ[F] C k
  cupA_comm : ∀ {i j k : ℕ} (h : i + j = k) (a : A i) (b : A j),
    cupA h a b = (-1 : F) ^ (i * j) • cupA ((add_comm j i).trans h) b a
  /-- `M` is a closed connected oriented manifold -/
  dimA_zero : Module.finrank F (A 0) = 1
  dimA_top : Module.finrank F (A (m + 1)) = 1
  dimA_above : ∀ k, m + 1 < k → Subsingleton (A k)
  duality : ∀ {i j : ℕ} (h : i + j = m + 1) (a : A i), a ≠ 0 → ∃ b : A j, cupA h a b ≠ 0
  euler : χ = ∑ k ∈ Finset.range (m + 2), (-1) ^ k * (Module.finrank F (A k) : ℤ)
  /-- the bundle projection and the Gysin sequence
  `A k --e--> A (k + n) --π--> B (k + n) --fib--> A (k + 1) --e--> ...`, with `n = m + 1` -/
  π : ∀ k, A k →ₗ[F] B k
  π_cup : ∀ {i j k : ℕ} (h : i + j = k) (a : A i) (b : A j), π k (cupA h a b) = cupB h (π i a) (π j b)
  e : ∀ {k l : ℕ}, l = k + (m + 1) → A k →ₗ[F] A l
  fib : ∀ {k l : ℕ}, l = k + m → B l →ₗ[F] A k
  gysin_A : ∀ {k l : ℕ} (h : l = k + (m + 1)), LinearMap.ker (π l) = LinearMap.range (e h)
  gysin_A_low : ∀ k, k < m + 1 → LinearMap.ker (π k) = ⊥
  gysin_B : ∀ {k l : ℕ} (h : l = k + m), LinearMap.ker (fib h) = LinearMap.range (π l)
  gysin_B_low : ∀ k, k < m → LinearMap.range (π k) = ⊤
  gysin_fib : ∀ {k l l' : ℕ} (h : l = k + m) (h' : l' = k + (m + 1)),
    LinearMap.range (fib h) = LinearMap.ker (e h')
  /-- the Euler class is `χ` times a generator of the top cohomology -/
  euler_class : ∀ h : m + 1 = 0 + (m + 1), e h = 0 ↔ (χ : F) = 0
  /-- `W` is a subcritical filling -/
  subcritical : ∀ k, m < k → Subsingleton (C k)
  eulerW : χW = ∑ k ∈ Finset.range (m + 1), (-1) ^ k * (Module.finrank F (C k) : ℤ)
  res : ∀ k, C k →ₗ[F] B k
  res_cup : ∀ {i j k : ℕ} (h : i + j = k) (a : C i) (b : C j),
    res k (cupC h a b) = cupB h (res i a) (res j b)
  res_bijective : ∀ k, k < m + 1 → Function.Bijective (res k)

theorem main :
    (∀ (m : ℕ) (χ χW : ℤ), 1 ≤ m →
      ∀ H : ∀ (F : Type) [Field F], FillingCohomology F m χ χW,
      (χ = 1 ∨ χ = -1) ∨
      (χ = 0 ∧ Odd (m + 1) ∧ ∀ (F : Type) [Field F], ∀ k, 0 < k → k < m + 1 →
        Subsingleton ((H F).A k))) ∧
    (∀ χ χW : ℤ, IsEmpty (∀ (F : Type) [Field F], FillingCohomology F 1 χ χW)) := by
  sorry

end OMA.S_mo_432850
