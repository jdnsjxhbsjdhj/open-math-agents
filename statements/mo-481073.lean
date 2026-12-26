import Mathlib

/-!
# The Bott Element `H - 1` in `K⁰(S²)`, Group Completion, and Periodic Multiplication by `β`

Source: https://mathoverflow.net/questions/481073
Where the claim lives: question body (identifying the Bott element generating `K̃(S²)` explicitly
as `β = H - 1` where `H` is the tautological line bundle on `ℂP¹ ≅ S²`, constructing periodic
`K`-theory from connective `K`-theory via multiplication by `β`, and Bruno Harris's proof of
Bott periodicity from group completion).

Formalized here (universe-polymorphic in `u`):
1. **The ring `K⁰(S²) = ℤ[H] / ((H - 1)²)` and the Bott element `β = H - 1`:**
   - `K0S2 ≃+* DualNumber ℤ` (`TrivSqZeroExt ℤ ℤ`), sending `H ↦ 1 + ε` and `β ↦ ε`.
   - `β² = 0`, `H` is a unit with inverse `H⁻¹ = 1 - β`, and `H^n = 1 + n • β` for all `n : ℕ`.
   - The reduced group `K̃⁰(S²) := ker (rank : K0S2 →+* ℤ)` is freely generated over `ℤ` by `β`
     (`∀ x ∈ ker rank, ∃! n : ℤ, x = n • β`).
2. **External Bott multiplication:**
   - For every abelian group `M`, tensoring with the Bott element `β` yields a `ℤ`-linear
     isomorphism `M ≃ₗ[ℤ] M ⊗[ℤ] (ker rank)`.
   - On the periodic ring `KU_* = LaurentPolynomial ℤ`, multiplication by the Bott element `T 1`
     gives an additive automorphism shifting degree by `+2` (with inverse `· * T (-1)`), and
     for every `n : ℤ`, `KU_n ≃+ KU_{n+2}`.
3. **Grothendieck group completion of a commutative monoid (`Groth M`):**
   - Construct `Groth M` as the quotient of `M × M` by `(a, b) ~ (c, d) ↔ ∃ e, a + d + e = b + c + e`.
   - Prove `Groth M` carries an `AddCommGroup` structure with canonical additive homomorphism
     `toGroth : M →+ Groth M`, universal property (`∀ G [AddCommGroup G] (f : M →+ G), ∃! Φ : Groth M →+ G, Φ.comp toGroth = f`),
     injectivity of `toGroth` when `M` is cancellative, and `Groth ℕ ≃+ ℤ`.

What is not stated: `BU × ℤ`, topological `K`-theory of finite CW complexes, Atiyah's proof,
Harris's homotopy-theoretic group-completion map `B(BU × ℤ) → U`, or spectra.

Credit: @yhay81
-/

namespace OMA.S_mo_481073

universe u

/-- Model of `K⁰(S²) ≅ ℤ[H] / ((H - 1)²)`. -/
abbrev K0S2 : Type := Polynomial ℤ ⧸ Ideal.span {(Polynomial.X - 1 : Polynomial ℤ) ^ 2}

/-- Class of the tautological line bundle `H` in `K⁰(S²)`. -/
noncomputable def Hclass : K0S2 :=
  Ideal.Quotient.mk _ Polynomial.X

/-- The Bott element `β = H - 1 ∈ K⁰(S²)`. -/
noncomputable def bottEl : K0S2 := Hclass - 1

/-- Virtual rank homomorphism `K⁰(S²) →+* ℤ`, sending `H ↦ 1` (`β ↦ 0`). -/
noncomputable def rankHom : K0S2 →+* ℤ :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X - 1 : Polynomial ℤ) ^ 2})
    (Polynomial.evalRingHom 1) (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp)

/-- Equivalence relation defining the group completion of an `AddCommMonoid`. -/
def grothSetoid (M : Type u) [AddCommMonoid M] : Setoid (M × M) where
  r p q := ∃ e : M, p.1 + q.2 + e = p.2 + q.1 + e
  iseqv :=
    ⟨fun p => ⟨0, by simp [add_comm]⟩,
     fun ⟨e, h⟩ => ⟨e, by simpa [add_comm] using h.symm⟩,
     fun {p q r} ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨q.1 + q.2 + e₁ + e₂, by
       have hL : (p.1 + r.2) + (q.1 + q.2 + e₁ + e₂) =
           (p.1 + q.2 + e₁) + (q.1 + r.2 + e₂) := by abel
       have hR : (p.2 + r.1) + (q.1 + q.2 + e₁ + e₂) =
           (p.2 + q.1 + e₁) + (q.2 + r.1 + e₂) := by abel
       rw [hL, h₁, h₂, hR]⟩⟩

/-- Group completion `K₀(M)` of an `AddCommMonoid`. -/
def Groth (M : Type u) [AddCommMonoid M] : Type u := Quotient (grothSetoid M)

theorem main : (∃ (e : K0S2 ≃+* DualNumber ℤ), e Hclass = 1 + DualNumber.eps ∧ e bottEl = DualNumber.eps) ∧ bottEl ^ 2 = 0 ∧ (∀ n : ℕ, Hclass ^ n = 1 + n • bottEl) ∧ Hclass * (1 - bottEl) = 1 ∧ (∀ x : K0S2, rankHom x = 0 ↔ ∃ n : ℤ, x = n • bottEl) ∧ (∀ (x : K0S2) (n₁ n₂ : ℤ), n₁ • bottEl = n₂ • bottEl → n₁ = n₂) ∧ (∀ (M : Type u) [AddCommGroup M], Nonempty (M ≃ₗ[ℤ] TensorProduct ℤ M (LinearMap.ker rankHom.toAddMonoidHom.toIntLinearMap))) ∧ (∃ (shift : LaurentPolynomial ℤ ≃+ LaurentPolynomial ℤ), (∀ x, shift x = x * LaurentPolynomial.T 1) ∧ (∀ x, shift.symm x = x * LaurentPolynomial.T (-1))) ∧ (∀ (M : Type u) [AddCommMonoid M], ∃ (gM : AddCommGroup (Groth M)) (ι : @AddMonoidHom M (Groth M) _ gM.toAddZero), (∀ m : M, ι m = Quotient.mk (grothSetoid M) (m, 0)) ∧ (∀ (G : Type u) [AddCommGroup G] (f : M →+ G), ∃! Φ : @AddMonoidHom (Groth M) G gM.toAddZero _, ∀ m : M, Φ (ι m) = f m) ∧ ((∀ a b c : M, a + c = b + c → a = b) → Function.Injective ι)) ∧ (∃ (gN : AddCommGroup (Groth.{0} ℕ)) (eN : @AddEquiv (Groth.{0} ℕ) ℤ gN.toAdd _), ∀ n : ℕ, eN (Quotient.mk (grothSetoid.{0} ℕ) (n, 0)) = n) := by sorry

end OMA.S_mo_481073
