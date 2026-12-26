import Mathlib

/-!
# Reconstruction of modules from their adeles

Source: https://mathoverflow.net/questions/260101
Credit: @Kay0k1

The post defines, for a chain of points `x₀, ..., x_n` with `x_{i+1}` in the closure of `x_i`, a completed
localization `M_ξ` of a coherent sheaf `M`, and asks whether the functor from coherent sheaves to
modules over the (co)simplicial ring of adeles is faithful, full, and whether the scheme can be
reconstructed.

The theorem answers this for affine schemes `Spec R`, with the points that matter for reconstruction:
closed points `p` and, if `R` is a domain, the generic point and the chains (generic, `p`).  If `R` has
dimension one, these are all points and all nondegenerate chains.

* `Stalk p M` is the localization at `p`.
* `MixedTerm p q M j` is the `j`-th term of the limit in the post for the chain `(p, q)`: take the quotient of the
  stalk at the special point `q` by the power `j + 1` of the maximal ideal, then localize at `p`.
* `AdicCompletion p M` is the limit of `M / p^j M`.  By (2) it is the completed stalk at the closed point `p`.
* `Gen M` is the stalk at the generic point.
* `Mix p M` is the localization of the completion at `p` at the generic point.  This is the value at the chain
  (generic, `p`) if the localization at the generic point is done first, as in the definition of Beilinson.

(1) With the order as written in the post, `M_ξ = 0` for a chain of two different points: every term of the
    limit vanishes.
(2) For a closed point `p` the stalk at `p` and `M` have the same quotients by powers of `p`.
(3) The functor is faithful for noetherian `R`: a map that vanishes on all completions at closed points is zero.
(4) Let `R` be a noetherian domain and `N` finitely generated and torsion free.  Then `N` is the module of
    all families in `Gen N` and the completions which agree in `Mix p N` for all `p`.
    For `N = R` this reconstructs the ring `R`, so the scheme `Spec R`.
(5) With the order of Beilinson the functor is full and faithful on such modules: every compatible system of maps
    between the adeles comes from exactly one map of modules.
(6) With the order as written the functor is not full, if `R` is not a field.  By (1) there are no
    conditions that link different points, so the identity at the generic point and zero at all closed points is
    an endomorphism of the adeles of `R`; it does not come from a map `R → R`.

Caveats: a linear map between products over a product ring is a family of linear maps, so (5) and
(6) are written for families.  Schemes that are not affine, chains with intermediate points in dimension at
least two, modules with torsion in (4) and (5), and the restricted products of Beilinson are not treated.  The
essential image is not described: the functor is not claimed to be an equivalence.  The second question of the
post, on residue complexes, is not treated.
-/

namespace OMA.S_mo_260101

open nonZeroDivisors

variable {R : Type} [CommRing R]

/-- The stalk at the point `p`. -/
abbrev Stalk (p : PrimeSpectrum R) (M : Type) [AddCommGroup M] [Module R M] : Type :=
  LocalizedModule p.asIdeal.primeCompl M

/-- The `j`-th term of the limit for the chain `(p, q)`, with the order as in the post. -/
abbrev MixedTerm (p q : PrimeSpectrum R) (M : Type) [AddCommGroup M] [Module R M] (j : ℕ) : Type :=
  Stalk p (Stalk q M ⧸ (q.asIdeal ^ (j + 1) • ⊤ : Submodule R (Stalk q M)))

/-- The stalk at the generic point of a domain. -/
abbrev Gen (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] : Type :=
  LocalizedModule R⁰ M

/-- The map of generic stalks given by a linear map. -/
noncomputable abbrev genMap {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : Gen R M →ₗ[R] Gen R N :=
  IsLocalizedModule.map R⁰ (LocalizedModule.mkLinearMap R⁰ M) (LocalizedModule.mkLinearMap R⁰ N) f

/-- The value at the chain (generic point, `p`). -/
abbrev Mix (p : Ideal R) (M : Type) [AddCommGroup M] [Module R M] : Type :=
  Gen R (AdicCompletion p M)

/-- The face map from the generic point. -/
noncomputable abbrev faceGen (p : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :
    Gen R M →ₗ[R] Mix p M :=
  genMap (AdicCompletion.of p M)

/-- The face map from the closed point `p`. -/
noncomputable abbrev faceClosed (p : Ideal R) (M : Type) [AddCommGroup M] [Module R M] :
    AdicCompletion p M →ₗ[R] Mix p M :=
  LocalizedModule.mkLinearMap R⁰ (AdicCompletion p M)

theorem main :
    -- (1)
    (∀ (R : Type) [CommRing R] (p q : PrimeSpectrum R), p < q →
      ∀ (M : Type) [AddCommGroup M] [Module R M] (j : ℕ), Subsingleton (MixedTerm p q M j)) ∧
    -- (2)
    (∀ (R : Type) [CommRing R] (p : PrimeSpectrum R), p.asIdeal.IsMaximal →
      ∀ (M : Type) [AddCommGroup M] [Module R M] (j : ℕ),
        (∀ m : M, LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m ∈
          (p.asIdeal ^ j • ⊤ : Submodule R (Stalk p M)) ↔ m ∈ (p.asIdeal ^ j • ⊤ : Submodule R M)) ∧
        ∀ x : Stalk p M, ∃ m : M, x - LocalizedModule.mkLinearMap p.asIdeal.primeCompl M m ∈
          (p.asIdeal ^ j • ⊤ : Submodule R (Stalk p M))) ∧
    -- (3)
    (∀ (R : Type) [CommRing R] [IsNoetherianRing R] (M N : Type) [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] [Module.Finite R N] (f : M →ₗ[R] N),
        (∀ p : Ideal R, p.IsMaximal → AdicCompletion.map p f = 0) → f = 0) ∧
    -- (4)
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (N : Type) [AddCommGroup N] [Module R N]
      [Module.Finite R N], (∀ (t : R) (n : N), t ≠ 0 → t • n = 0 → n = 0) →
        ∀ (a : Gen R N) (b : ∀ p : MaximalSpectrum R, AdicCompletion p.asIdeal N),
          (∀ p : MaximalSpectrum R, faceGen p.asIdeal N a = faceClosed p.asIdeal N (b p)) →
            ∃! n : N, LocalizedModule.mkLinearMap R⁰ N n = a ∧
              ∀ p : MaximalSpectrum R, AdicCompletion.of p.asIdeal N n = b p) ∧
    -- (5)
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (M N : Type) [AddCommGroup M] [Module R M]
      [Module.Finite R M] [AddCommGroup N] [Module R N] [Module.Finite R N],
      (∀ (t : R) (n : N), t ≠ 0 → t • n = 0 → n = 0) →
        ∀ (φ₀ : Gen R M →ₗ[R] Gen R N)
          (φ : ∀ p : MaximalSpectrum R,
            AdicCompletion p.asIdeal M →ₗ[AdicCompletion p.asIdeal R] AdicCompletion p.asIdeal N)
          (ψ : ∀ p : MaximalSpectrum R, Mix p.asIdeal M →ₗ[R] Mix p.asIdeal N),
          (∀ (p : MaximalSpectrum R) a, ψ p (faceGen p.asIdeal M a) = faceGen p.asIdeal N (φ₀ a)) →
          (∀ (p : MaximalSpectrum R) b, ψ p (faceClosed p.asIdeal M b) = faceClosed p.asIdeal N (φ p b)) →
            ∃! f : M →ₗ[R] N, genMap f = φ₀ ∧ ∀ p : MaximalSpectrum R, AdicCompletion.map p.asIdeal f = φ p) ∧
    -- (6)
    (∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R], ¬ IsField R →
      (∀ p : MaximalSpectrum R, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) < p.toPrimeSpectrum) ∧
      ¬ ∃ f : R →ₗ[R] R, genMap f = LinearMap.id ∧
        ∀ p : MaximalSpectrum R, AdicCompletion.map p.asIdeal f = 0) := by
  sorry

end OMA.S_mo_260101
