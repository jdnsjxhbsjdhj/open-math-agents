import Mathlib

/-!
# Keel Blow-Up Chow Ring Presentation, Pullback Injectivity Criterion, and Concrete Models

Source: https://mathoverflow.net/questions/301327 (question body and comments C4, C8).

For a regular embedding `i : Y ↪ X` whose pullback `i* : A*(X) → A*(Y)` is surjective, Keel's
theorem (1992, Trans. Amer. Math. Soc., Appendix) presents the operational Chow ring of the
blow-up `Bl_Y X` as `A*(X)[T] / (P(T), T · ker(i*))`, where `P(T)` is a monic lift of the
Chern polynomial of the normal bundle `N_Y X` with constant term `P(0) = [Y]`. The comments also
note that for singular blow-ups pullback `A*(X) → A*(Bl_Y X)` can fail to be injective, and the
question asks about replacing Chern classes by Segre classes.

We formalize the complete algebraic core of Keel's presentation over arbitrary commutative rings
`R : Type u`, `S : Type v`:
1. **Pullback injectivity iff projection formula**: for any monic polynomial `P ∈ R[T]` of degree
   `d ≥ 1` and ring homomorphism `i* : R →+* S`, the canonical map `R → R[T] / (P, T · ker(i*))`
   is injective **if and only if** `P(0) · ker(i*) = 0` (the projection formula `r · [Y] = 0` for
   `r ∈ ker(i*)`).
2. **Keel direct-sum splitting**: when `i*` is surjective, `P` is monic of degree `d ≥ 1`, and
   `P(0) · ker(i*) = 0`, the quotient map `R[T] / (P, T · ker(i*)) → R × (Fin (d - 1) → S)` sending
   `f` to `(r₀, j ↦ i*(r_{j+1}))` (where `r = f mod_m P`) is well-defined, bijective, and
   `R`-linear — giving `A*(Bl_Y X) ≅ A*(X) ⊕ ⨁_{j=1}^{d-1} A*(Y) · T^j` as an `R`-module.
3. **Blow-up of `ℙ²` at a point**: `R = ℤ[H]/(H³)`, `S = ℤ`, `i*(H) = 0`, `P(T) = T² + H²`,
   satisfying `P(0) · ker(i*) = 0`, with `H² ≠ 0`, `H * T = 0`, and `T² = -H²` (intersection matrix
   `diag(1, -1)` on `(H, T)`).
4. **Blow-up of a line in `ℙ³`**: `R = ℤ[H]/(H⁴)`, `S = ℤ[h]/(h²)`, `i*(H) = h`,
   `P(T) = T² + 2HT + H²`, satisfying `P(0) · ker(i*) = 0`, with `H³ ≠ 0`, `H² * T = 0`,
   `H * T² = -H³`, and `T³ = 2H³` (matching `s₁(N) = -2`, `E³ = (-T)³ = -2H³`).
5. **Truncated Segre-Chern inversion**: in any commutative ring `R` and any `n : ℕ`, every
   polynomial `c ∈ R[t]` with `c(0) = 1` has a unique multiplicative inverse `s` in `R[t] / (tⁿ)`.

Not formalized: operational Chow groups of general schemes, normal cones, or the geometric
isomorphism `A*(Bl_Y X) ≅ R[T] / (P, T · ker(i*))`.

Credit: @yhay81
-/

universe u v

namespace OMA.S_mo_301327

/-- The Keel ideal `(P(T), T · ker(i*))` in `R[T]`. -/
noncomputable def keelIdeal {R : Type u} {S : Type v} [CommRing R] [CommRing S] (iStar : R →+* S)
    (P : Polynomial R) : Ideal (Polynomial R) :=
  Ideal.span ({P} ∪ {q | ∃ r : R, iStar r = 0 ∧ q = Polynomial.X * Polynomial.C r})

/-- The Keel blow-up algebra `R[T] / (P(T), T · ker(i*))`. -/
abbrev KeelAlg {R : Type u} {S : Type v} [CommRing R] [CommRing S] (iStar : R →+* S)
    (P : Polynomial R) :=
  Polynomial R ⧸ keelIdeal iStar P

/-- The canonical pullback map `R → R[T] / (P, T · ker(i*))`. -/
noncomputable def keelPullback {R : Type u} {S : Type v} [CommRing R] [CommRing S] (iStar : R →+* S)
    (P : Polynomial R) : R →+* KeelAlg iStar P :=
  (Ideal.Quotient.mk (keelIdeal iStar P)).comp Polynomial.C

/-- Evaluation of the remainder modulo monic `P` into `R × (Fin (deg P - 1) → S)`. -/
noncomputable def keelRawMap {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (iStar : R →+* S) (P : Polynomial R) (f : Polynomial R) :
    R × (Fin (P.natDegree - 1) → S) :=
  let r := Polynomial.modByMonic f P
  (r.coeff 0, fun j => iStar (r.coeff (j.val + 1)))

/-- Truncated integer polynomial ring `ℤ[t] / (tⁿ)`. -/
abbrev TruncInt (n : ℕ) :=
  Polynomial ℤ ⧸ Ideal.span {(Polynomial.X : Polynomial ℤ) ^ n}

/-- Generator `t mod tⁿ` in `ℤ[t] / (tⁿ)`. -/
noncomputable def truncGen (n : ℕ) : TruncInt n :=
  Ideal.Quotient.mk _ Polynomial.X

/-- Restriction map `ℤ[H]/(H³) → ℤ` sending `H ↦ 0` for a point in `ℙ²`. -/
noncomputable def p2PtPullback : TruncInt 3 →+* ℤ :=
  Ideal.Quotient.lift _ (Polynomial.evalRingHom 0) (by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    rcases hf with ⟨q, rfl⟩
    simp)

/-- Restriction map `ℤ[H]/(H⁴) → ℤ[h]/(h²)` sending `H ↦ h` for a line in `ℙ³`. -/
noncomputable def p3LinePullback : TruncInt 4 →+* TruncInt 2 :=
  Ideal.Quotient.lift _ (Ideal.Quotient.mk _) (by
    intro f hf
    rw [Ideal.mem_span_singleton] at hf
    rcases hf with ⟨q, rfl⟩
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X ^ 2 * q, by ring⟩)

/-- Keel polynomial `P(T) = T² + H²` for `Bl_pt ℙ²`. -/
noncomputable def p2PtPoly : Polynomial (TruncInt 3) :=
  Polynomial.X ^ 2 + Polynomial.C (truncGen 3 ^ 2)

/-- Keel polynomial `P(T) = T² + 2HT + H²` for `Bl_L ℙ³`. -/
noncomputable def p3LinePoly : Polynomial (TruncInt 4) :=
  Polynomial.X ^ 2 + Polynomial.C (2 * truncGen 4) * Polynomial.X + Polynomial.C (truncGen 4 ^ 2)

theorem main : (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (iStar : R →+* S) (P : Polynomial R), P.Monic → 1 ≤ P.natDegree → (Function.Injective (keelPullback iStar P) ↔ ∀ r : R, iStar r = 0 → r * P.coeff 0 = 0)) ∧ (∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] (iStar : R →+* S) (P : Polynomial R), Function.Surjective iStar → P.Monic → 1 ≤ P.natDegree → (∀ r : R, iStar r = 0 → r * P.coeff 0 = 0) → ∃ φ : KeelAlg iStar P →+ R × (Fin (P.natDegree - 1) → S), (∀ f : Polynomial R, φ (Ideal.Quotient.mk (keelIdeal iStar P) f) = keelRawMap iStar P f) ∧ Function.Bijective φ ∧ (∀ (r : R) (x : KeelAlg iStar P), φ (keelPullback iStar P r * x) = (r * (φ x).1, fun j => iStar r * (φ x).2 j))) ∧ (let h := keelPullback p2PtPullback p2PtPoly (truncGen 3); let t := Ideal.Quotient.mk (keelIdeal p2PtPullback p2PtPoly) Polynomial.X; (∀ r : TruncInt 3, p2PtPullback r = 0 → r * p2PtPoly.coeff 0 = 0) ∧ h ^ 2 ≠ 0 ∧ h * t = 0 ∧ t ^ 2 = -h ^ 2) ∧ (let h := keelPullback p3LinePullback p3LinePoly (truncGen 4); let t := Ideal.Quotient.mk (keelIdeal p3LinePullback p3LinePoly) Polynomial.X; (∀ r : TruncInt 4, p3LinePullback r = 0 → r * p3LinePoly.coeff 0 = 0) ∧ h ^ 3 ≠ 0 ∧ h ^ 2 * t = 0 ∧ h * t ^ 2 = -h ^ 3 ∧ t ^ 3 = 2 * h ^ 3) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (c : Polynomial R), c.coeff 0 = 1 → ∃! s : Polynomial R ⧸ Ideal.span {(Polynomial.X : Polynomial R) ^ n}, Ideal.Quotient.mk _ c * s = 1) := by sorry

end OMA.S_mo_301327
