import Mathlib

/-!
# Jouanolou's Affine Smooth Cover of `ℙ¹_k` (MO 377014)

Source: https://mathoverflow.net/q/377014
Claims live in Comment C[1]:
- Question asks: "If `|X|` is connected, does that imply there exists a smooth map `V → X` from a
  connected scheme `V`?"
- Comment C[1] remarks: "It's a bit similar to asking: if `X` is a connected scheme, does it admit
  a (smooth) surjection from a connected affine scheme? True if `X` is qcqs with an ample family
  of line bundles, by Thomason's version of the Jouanolou trick."

Conventions mapped to Mathlib:
- Over any field `k : Type u`, we construct the explicit Jouanolou torsor of `ℙ¹_k` as the
  affine scheme `Spec J` where `J := k[x, y, z] ⧸ (x(1 - x) - yz)` (parametrizing rank-1
  idempotent `2 × 2` matrices `[[x, y], [z, 1 - x]]`).
- We prove:
  1. `J` is an integral domain (`IsDomain J`), so `Spec J = PrimeSpectrum J` is a nonempty,
     irreducible, connected affine scheme (`ConnectedSpace (PrimeSpectrum J)`).
  2. The two open subsets `U₀ = D(x) ∪ D(z)` and `U₁ = D(y) ∪ D(1 - x)` cover `PrimeSpectrum J`.
  3. There exist `k`-algebra homomorphisms `φ₀ : J →ₐ[k] k[t, z]` (`x ↦ 1 - tz`, `y ↦ t(1 - tz)`,
     `z ↦ z`) and `φ₁ : J →ₐ[k] k[s, y]` (`x ↦ sy`, `y ↦ y`, `z ↦ s(1 - sy)`) whose induced maps on
     `PrimeSpectrum` are homeomorphisms onto `U₀` and `U₁` respectively (realizing `U₀ ≅ 𝔸²_k`
     and `U₁ ≅ 𝔸²_k`), with `φ₀` and `φ₁` identifying the overlap `U₀ ∩ U₁` with `D(t) ⊆ Spec k[t, z]`
     and `D(s) ⊆ Spec k[s, y]`.
  4. The transition isomorphism `k[t, t⁻¹, z] ≃ₐ[k] k[s, s⁻¹, y]` (`t ↦ s⁻¹`, `z ↦ s(1 - sy)`)
     commutes with `φ₀`, `φ₁` and restricts to the `ℙ¹_k` gluing map `k[t, t⁻¹] ≃ₐ[k] k[s, s⁻¹]`
     (`t ↦ s⁻¹`), exhibiting `Spec J → ℙ¹_k` as a Zariski-locally trivial `𝔸¹`-bundle whose
     chart inclusions `k[t] → k[t, z]` and `k[s] → k[s, y]` are faithfully flat, free, and induce
     surjective maps on `PrimeSpectrum` (hence a connected affine smooth/flat cover of `ℙ¹_k`).

What is not stated: the general Jouanolou–Thomason theorem for arbitrary qcqs schemes with an
ample family of line bundles, nor the open question for arbitrary connected algebraic stacks.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_377014

/-- Coordinate ring `k[x, y, z] / (x(1 - x) - yz)` of the Jouanolou torsor of `ℙ¹_k`. -/
abbrev JouanolouRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 3) k ⧸
    Ideal.span ({MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2} :
      Set (MvPolynomial (Fin 3) k))

/-- Chart map `φ₀ : J →ₐ[k] k[t, z]` sending `x ↦ 1 - tz`, `y ↦ t(1 - tz)`, `z ↦ z`. -/
noncomputable def jouanolouPhi0 (k : Type u) [Field k] :
    JouanolouRing k →ₐ[k] MvPolynomial (Fin 2) k :=
  Ideal.Quotient.liftₐ
    (Ideal.span ({MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2} :
      Set (MvPolynomial (Fin 3) k)))
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => 1 - MvPolynomial.X 0 * MvPolynomial.X 1
      | 1 => MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1)
      | 2 => MvPolynomial.X 1)
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X]
      ring)

/-- Chart map `φ₁ : J →ₐ[k] k[s, y]` sending `x ↦ sy`, `y ↦ y`, `z ↦ s(1 - sy)`. -/
noncomputable def jouanolouPhi1 (k : Type u) [Field k] :
    JouanolouRing k →ₐ[k] MvPolynomial (Fin 2) k :=
  Ideal.Quotient.liftₐ
    (Ideal.span ({MvPolynomial.X 0 * (1 - MvPolynomial.X 0) - MvPolynomial.X 1 * MvPolynomial.X 2} :
      Set (MvPolynomial (Fin 3) k)))
    (MvPolynomial.aeval fun i : Fin 3 =>
      match i with
      | 0 => MvPolynomial.X 0 * MvPolynomial.X 1
      | 1 => MvPolynomial.X 1
      | 2 => MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1))
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X]
      ring)

/-- The Jouanolou affine scheme `Spec(k[x, y, z]/(x(1 - x) - yz))` is an integral connected affine
scheme covered by two `𝔸²_k` charts gluing as a Zariski-locally trivial `𝔸¹`-bundle over `ℙ¹_k`. -/
theorem main : ∀ (k : Type u) [Field k], IsDomain (JouanolouRing k) ∧ ConnectedSpace (PrimeSpectrum (JouanolouRing k)) ∧ (∀ p : PrimeSpectrum (JouanolouRing k), p ∈ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ (PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k))) ∧ (∃ (_h0 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom)) (_h1 : Function.Injective (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom)), Set.range (PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom) = ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set (PrimeSpectrum (JouanolouRing k))) ∧ Set.range (PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom) = ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set (PrimeSpectrum (JouanolouRing k))) ∧ PrimeSpectrum.comap (jouanolouPhi0 k).toRingHom ⁻¹' ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 1 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (1 - MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set (PrimeSpectrum (JouanolouRing k))) = (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) : Set (PrimeSpectrum (MvPolynomial (Fin 2) k))) ∧ PrimeSpectrum.comap (jouanolouPhi1 k).toRingHom ⁻¹' ((PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 0 : MvPolynomial (Fin 3) k) : JouanolouRing k) ⊔ PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (MvPolynomial.X 2 : MvPolynomial (Fin 3) k) : JouanolouRing k)) : Set (PrimeSpectrum (JouanolouRing k))) = (PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) : Set (PrimeSpectrum (MvPolynomial (Fin 2) k)))) ∧ (∃ e : Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ≃ₐ[k] Localization.Away (MvPolynomial.X 0 : MvPolynomial (Fin 2) k), e (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0)) = IsLocalization.Away.invSelf (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∧ e (algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 1)) = algebraMap (MvPolynomial (Fin 2) k) _ (MvPolynomial.X 0 * (1 - MvPolynomial.X 0 * MvPolynomial.X 1) : MvPolynomial (Fin 2) k) ∧ (∀ x : JouanolouRing k, e (algebraMap (MvPolynomial (Fin 2) k) _ (jouanolouPhi0 k x)) = algebraMap (MvPolynomial (Fin 2) k) _ (jouanolouPhi1 k x))) ∧ (∀ [Algebra (Polynomial k) (MvPolynomial (Fin 2) k)], algebraMap (Polynomial k) (MvPolynomial (Fin 2) k) = (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)).toRingHom → Module.Free (Polynomial k) (MvPolynomial (Fin 2) k) ∧ Module.Flat (Polynomial k) (MvPolynomial (Fin 2) k) ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap (Polynomial k) (MvPolynomial (Fin 2) k)))) := by sorry

end OMA.S_mo_377014
