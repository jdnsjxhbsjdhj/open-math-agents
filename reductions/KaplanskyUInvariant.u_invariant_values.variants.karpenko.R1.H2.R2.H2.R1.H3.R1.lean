import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction R1 of Izhboldin single-step preservation (`R1.H2.R2.H2.R1.H3`)

We reduce the single-step Izhboldin preservation theorem (both anisotropy and
non-4-fold-Pfister-neighbor status of an anisotropic, almost-essential, non-4-fold-Pfister-neighbor
9-form `a` over the explicit affine quadric function field `Q` of an anisotropic 10-form `b`)
to four cleaner, self-contained statements via Izhboldin's generic 9-subform reduction and
explicit stereographic projection of an isotropic 10-dimensional quadric:

1. `H1`: Purely transcendental extension `E = FractionRing (MvPolynomial (Fin 9) F)` preserves
   anisotropy, almost-essentiality (no three nonzero pairwise orthogonal idempotents in `C_0(a)`),
   and non-4-fold-Pfister-neighbor status of `a`.
2. `H2`: Over `E`, the 10-form `b_E` splits off an anisotropic 9-dimensional subform `w`
   (`b_E ≅ ⟨c⟩ ⊥ w`) such that `a_E - lam * w ∉ I^4(E)` for every `lam ≠ 0`.
3. `H3`: Izhboldin 2001 Theorem 0.5 (9-form vs 9-form anisotropy): `a` stays anisotropic over
   the 9-form quadric function field `Qw` of `w`.
4. `H4`: Izhboldin 2001 Theorem 7.3 (9-form vs 9-form non-Pfister-neighbor): `a` stays not a
   4-fold Pfister neighbor over `Qw`.

In `main`, since `b` becomes isotropic over `Qw`, explicit stereographic projection embeds the
10-form quadric chart `Q_Qw` into the purely transcendental field `FractionRing (MvPolynomial (Fin 8) Qw)`,
transferring BOTH anisotropy and non-4-fold-Pfister-neighbor status back to `Q`.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1

open scoped BigOperators
open Polynomial

/-- Purely transcendental preservation of anisotropy, almost-essentiality, and
non-4-fold-Pfister-neighbor status over `FractionRing (MvPolynomial (Fin 9) F)`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin 9 → F),
    (∀ x : Fin 9 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
    (∀ (c : F), c ≠ 0 → ∀ (u : Fin 4 → F), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F)),
        ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) = c * ∑ i, a i * x i ^ 2) →
    let E := FractionRing (MvPolynomial (Fin 9) F)
    (∀ x : Fin 9 → E, (∑ j, algebraMap F E (a j) * x j ^ 2) = 0 → x = 0) ∧
    (∀ e : Fin 3 → CliffordAlgebra.even
        (QuadraticMap.weightedSumSquares E (fun j => algebraMap F E (a j))),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) ∧
    (∀ (c : E), c ≠ 0 → ∀ (u : Fin 4 → E), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
        ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, algebraMap F E (a i) * x i ^ 2)

/-- Generic 9-dimensional subform `w` of `b_E` avoiding `I^4(E)`-similarity with `a_E`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NeZero (2 : F)] (a : Fin 9 → F),
    (∀ x : Fin 9 → F, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares F a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
    ∀ (b : Fin 10 → F), (∀ y : Fin 10 → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) →
      let E := FractionRing (MvPolynomial (Fin 9) F)
      ∃ (c : E) (w : Fin 9 → E) (T : (Fin 10 → E) ≃ₗ[E] (Fin 10 → E)),
        (∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) ∧
        (∀ x : Fin 10 → E, (∑ j, algebraMap F E (b j) * (T x j) ^ 2) =
          c * (x 0) ^ 2 + ∑ i : Fin 9, w i * (x i.succ) ^ 2) ∧
        (∀ lam : E, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → E) (u : Fin n → Fin 4 → E),
          (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
          ∀ e : ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) ≃ₗ[E]
            ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)),
            ¬ ∀ x, (∑ i, algebraMap F E (a i) * (x.1 i) ^ 2) -
                lam * (∑ i, w i * (x.2.1 i) ^ 2) + ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
              (∑ k, cp k * ∑ t : Fin 4 → Bool, (∏ j, if t j then u k j else 1) * ((e x).1 k t) ^ 2) +
                ∑ j, ((e x).2 j).1 * ((e x).2 j).2)

/-- Izhboldin 2001 Theorem 0.5 (9-form vs 9-form anisotropy preservation). -/
def H3 : Prop :=
  ∀ (E : Type) [Field E] [NeZero (2 : E)] (a : Fin 9 → E),
    (∀ x : Fin 9 → E, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
    (∀ (c : E), c ≠ 0 → ∀ (u : Fin 4 → E), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
        ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) = c * ∑ i, a i * x i ^ 2) →
    ∀ (w : Fin 9 → E), (∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) →
      (∀ lam : E, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → E) (u : Fin n → Fin 4 → E),
        (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
        ∀ e : ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) ≃ₗ[E]
          ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)),
          ¬ ∀ x, (∑ i, a i * (x.1 i) ^ 2) - lam * (∑ i, w i * (x.2.1 i) ^ 2) +
              ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
            (∑ k, cp k * ∑ t : Fin 4 → Bool, (∏ j, if t j then u k j else 1) * ((e x).1 k t) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2) →
      let Rw := MvPolynomial (Fin 7) E
      let Lw := FractionRing Rw
      let δw : Lw := -(algebraMap E Lw (w 7))⁻¹ * (algebraMap E Lw (w 8) +
        ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) * (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
      let Qw := QuadraticAlgebra Lw δw 0
      ∀ x : Fin 9 → Qw, (∑ j, algebraMap E Qw (a j) * x j ^ 2) = 0 → x = 0

/-- Izhboldin 2001 Theorem 7.3 (9-form vs 9-form non-Pfister-neighbor preservation). -/
def H4 : Prop :=
  ∀ (E : Type) [Field E] [NeZero (2 : E)] (a : Fin 9 → E),
    (∀ x : Fin 9 → E, (∑ j, a j * x j ^ 2) = 0 → x = 0) →
    (∀ e : Fin 3 → CliffordAlgebra.even (QuadraticMap.weightedSumSquares E a),
      (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) → ∃ i, e i = 0) →
    (∀ (c : E), c ≠ 0 → ∀ (u : Fin 4 → E), (∀ j, u j ≠ 0) →
      ∀ (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
        ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) = c * ∑ i, a i * x i ^ 2) →
    ∀ (w : Fin 9 → E), (∀ x : Fin 9 → E, (∑ i, w i * x i ^ 2) = 0 → x = 0) →
      (∀ lam : E, lam ≠ 0 → ∀ (n r s : ℕ) (cp : Fin n → E) (u : Fin n → Fin 4 → E),
        (∀ k, cp k ≠ 0) → (∀ k j, u k j ≠ 0) →
        ∀ e : ((Fin 9 → E) × (Fin 9 → E) × (Fin r → E × E)) ≃ₗ[E]
          ((Fin n → (Fin 4 → Bool) → E) × (Fin s → E × E)),
          ¬ ∀ x, (∑ i, a i * (x.1 i) ^ 2) - lam * (∑ i, w i * (x.2.1 i) ^ 2) +
              ∑ j, (x.2.2 j).1 * (x.2.2 j).2 =
            (∑ k, cp k * ∑ t : Fin 4 → Bool, (∏ j, if t j then u k j else 1) * ((e x).1 k t) ^ 2) +
              ∑ j, ((e x).2 j).1 * ((e x).2 j).2) →
      let Rw := MvPolynomial (Fin 7) E
      let Lw := FractionRing Rw
      let δw : Lw := -(algebraMap E Lw (w 7))⁻¹ * (algebraMap E Lw (w 8) +
        ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) * (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
      let Qw := QuadraticAlgebra Lw δw 0
      ∀ (c : Qw), c ≠ 0 → ∀ (u : Fin 4 → Qw), (∀ j, u j ≠ 0) →
        ∀ (T : (Fin 9 → Qw) →ₗ[Qw] ((Fin 4 → Bool) → Qw)),
          ¬ ∀ x, (∑ s, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i, algebraMap E Qw (a i) * x i ^ 2

-- Section 1: Non-squareness of nondegenerate affine quadric radicands

lemma not_isSquare_quad_poly {K : Type*} [Field K] [NeZero (2 : K)]
    (A B : K) (hA : A ≠ 0) (hB : B ≠ 0) (U V : K[X]) (hV : V ≠ 0)
    (heq : U ^ 2 = (C A * X ^ 2 + C B) * V ^ 2) : False := by
  classical
  let g := EuclideanDomain.gcd U V
  have hg : g ≠ 0 := fun h0 => hV (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right U V))
  obtain ⟨U', hU'⟩ := EuclideanDomain.gcd_dvd_left U V
  obtain ⟨V', hV'⟩ := EuclideanDomain.gcd_dvd_right U V
  have hcop : IsCoprime U' V' := by
    refine ⟨EuclideanDomain.gcdA U V, EuclideanDomain.gcdB U V, ?_⟩
    have hbez : g = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V :=
      EuclideanDomain.gcd_eq_gcd_ab U V
    have hmul : g * (EuclideanDomain.gcdA U V * U' + EuclideanDomain.gcdB U V * V') = g * 1 := by
      calc g * (EuclideanDomain.gcdA U V * U' + EuclideanDomain.gcdB U V * V')
          = (g * U') * EuclideanDomain.gcdA U V + (g * V') * EuclideanDomain.gcdB U V := by ring
        _ = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V := by rw [← hU', ← hV']
        _ = g := hbez.symm
        _ = g * 1 := (mul_one g).symm
    exact mul_left_cancel₀ hg hmul
  have heq' : U' ^ 2 = (C A * X ^ 2 + C B) * V' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    calc g ^ 2 * U' ^ 2 = (g * U') ^ 2 := by ring
      _ = U ^ 2 := by rw [← hU']
      _ = (C A * X ^ 2 + C B) * V ^ 2 := heq
      _ = (C A * X ^ 2 + C B) * (g * V') ^ 2 := by rw [hV']
      _ = g ^ 2 * ((C A * X ^ 2 + C B) * V' ^ 2) := by ring
  have hV'u : IsUnit V' := by
    have hdvd : V' ∣ U' ^ 2 := ⟨(C A * X ^ 2 + C B) * V', by rw [heq']; ring⟩
    have hcop2 : IsCoprime V' (U' ^ 2) := hcop.symm.pow_right
    exact isUnit_of_dvd_one (by
      obtain ⟨r, s, hrs⟩ := hcop2
      obtain ⟨t, ht⟩ := hdvd
      exact ⟨r + s * t, by linear_combination -hrs + s * ht⟩)
  obtain ⟨u, hu⟩ := hV'u
  let Q : K[X] := (u⁻¹ : K[X]ˣ) * U'
  have hQ2 : Q ^ 2 = C A * X ^ 2 + C B := by
    have hinv : (u⁻¹ : K[X]ˣ) * V' = 1 := by rw [← hu]; exact u.inv_mul
    calc Q ^ 2 = ((u⁻¹ : K[X]ˣ) : K[X]) ^ 2 * U' ^ 2 := by dsimp [Q]; ring
      _ = ((u⁻¹ : K[X]ˣ) : K[X]) ^ 2 * ((C A * X ^ 2 + C B) * V' ^ 2) := by rw [heq']
      _ = (C A * X ^ 2 + C B) * (((u⁻¹ : K[X]ˣ) : K[X]) * V') ^ 2 := by ring
      _ = C A * X ^ 2 + C B := by rw [hinv, one_pow, mul_one]
  have hPdeg : (C A * X ^ 2 + C B).natDegree = 2 := by
    have h1 : (C A * X ^ 2 : K[X]).natDegree = 2 := by
      rw [natDegree_C_mul hA, natDegree_X_pow]
    have h2 : (C B : K[X]).natDegree = 0 := natDegree_C B
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hQ2
    have hdeg := congrArg natDegree hQ2
    rw [natDegree_zero, hPdeg] at hdeg
    omega
  have hQdeg : Q.natDegree = 1 := by
    have hdeg := congrArg natDegree hQ2
    rw [natDegree_pow' (by simp [pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hQne)]), hPdeg] at hdeg
    omega
  have hQeq : Q = C (Q.coeff 1) * X + C (Q.coeff 0) := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hk : Q.natDegree < k + 2 := by omega
      simp [coeff_eq_zero_of_natDegree_lt hk]
  have hQ1 : Q.coeff 1 ≠ 0 := by
    rw [← hQdeg]
    exact leadingCoeff_ne_zero.mpr hQne
  have hc1 : (Q ^ 2).coeff 1 = 0 := by
    rw [hQ2]
    simp [coeff_X_pow]
  have hc1' : (Q ^ 2).coeff 1 = 2 * Q.coeff 1 * Q.coeff 0 := by
    have hsq : Q ^ 2 = C (Q.coeff 1 ^ 2) * X ^ 2 + C (2 * Q.coeff 1 * Q.coeff 0) * X +
        C (Q.coeff 0 ^ 2) := by
      conv_lhs => rw [hQeq]
      rw [map_pow, map_pow, map_mul, map_mul, map_ofNat]
      ring
    rw [hsq, coeff_add, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C_mul_X, coeff_C]
    simp
  have hQ0 : Q.coeff 0 = 0 := by
    rw [hc1'] at hc1
    have h21 : (2 : K) * Q.coeff 1 ≠ 0 := mul_ne_zero (NeZero.ne 2) hQ1
    exact (mul_eq_zero.mp hc1).resolve_left h21
  have hc0 : (Q ^ 2).coeff 0 = B := by
    rw [hQ2]
    simp [coeff_X_pow]
  have hc0' : (Q ^ 2).coeff 0 = Q.coeff 0 ^ 2 := by
    simp [coeff_zero_eq_eval_zero]
  rw [hc0', hQ0, zero_pow (by decide)] at hc0
  exact hB hc0.symm

lemma not_isSquare_quadric_radicand {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    (b : Fin (n + 3) → K) (hb : ∀ j, b j ≠ 0) :
    let R := MvPolynomial (Fin (n + 1)) K
    let L := FractionRing R
    let δ : L := -(algebraMap K L (b (Fin.castSucc (Fin.last (n + 1)))))⁻¹ *
      (algebraMap K L (b (Fin.last (n + 2))) +
        ∑ k : Fin (n + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  intro R L δ r hr
  rw [zero_mul, add_zero] at hr
  obtain ⟨⟨u, v⟩, hrv⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hv_ne : (v : R) ≠ 0 := nonZeroDivisors.ne_zero v.property
  let scale : K := -(b (Fin.castSucc (Fin.last (n + 1))))⁻¹
  have hscale : scale ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (hb _))
  let p : R := MvPolynomial.C scale *
    (MvPolynomial.C (b (Fin.last (n + 2))) +
      ∑ k : Fin (n + 1), MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2)
  have hp_map : algebraMap R L p = δ := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun c => by
      rw [IsScalarTower.algebraMap_apply K R L]; rfl
    simp only [p, δ, scale, map_mul, map_add, map_sum, map_pow, map_neg, map_inv₀, hC]
  have huv : u ^ 2 = p * (v : R) ^ 2 := by
    apply IsFractionRing.injective R L
    have h1 : algebraMap R L u = r * algebraMap R L (v : R) := by
      simpa only [Algebra.smul_def, mul_comm] using hrv.symm
    rw [map_pow, map_mul, map_pow, hp_map, h1, mul_pow, hr]
  let R0 := MvPolynomial (Fin n) K
  let F0 := FractionRing R0
  have _ : NeZero (2 : F0) := ⟨by
    have h2 := (algebraMap K F0).injective.ne (NeZero.ne (2 : K))
    simpa only [map_ofNat, map_zero] using h2⟩
  let e : R ≃ₐ[K] Polynomial R0 := MvPolynomial.finSuccEquiv K n
  let φ : R →+* Polynomial F0 := (Polynomial.mapRingHom (algebraMap R0 F0)).comp e.toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R0 F0)).comp e.injective
  have hV_ne : φ (v : R) ≠ 0 := fun h0 => hv_ne (hφ_inj (h0.trans (map_zero φ).symm))
  have hφ_C : ∀ c : K, φ (MvPolynomial.C c) = C (algebraMap K F0 c) := fun c => by
    change Polynomial.map (algebraMap R0 F0) (e (MvPolynomial.C c)) = _
    rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      Polynomial.map_C, IsScalarTower.algebraMap_apply K R0 F0]
    rfl
  have hφ_X0 : φ (MvPolynomial.X 0) = X := by
    change Polynomial.map (algebraMap R0 F0) (e (MvPolynomial.X 0)) = X
    rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X', Fin.cases_zero, Polynomial.map_X]
  have hφ_Xsucc : ∀ j : Fin n, φ (MvPolynomial.X j.succ) =
      C (algebraMap R0 F0 (MvPolynomial.X j)) := fun j => by
    change Polynomial.map (algebraMap R0 F0) (e (MvPolynomial.X j.succ)) = _
    rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_X', Fin.cases_succ, Polynomial.map_C]
  let A : F0 := algebraMap K F0 (scale * b (0 : Fin (n + 1)).castSucc.castSucc)
  let Bpoly : R0 := MvPolynomial.C scale *
    (MvPolynomial.C (b (Fin.last (n + 2))) +
      ∑ j : Fin n, MvPolynomial.C (b j.succ.castSucc.castSucc) * MvPolynomial.X j ^ 2)
  let B : F0 := algebraMap R0 F0 Bpoly
  have hA : A ≠ 0 := (map_ne_zero_iff (algebraMap K F0) (algebraMap K F0).injective).mpr
    (mul_ne_zero hscale (hb _))
  have hBpoly : Bpoly ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin n → K)) h0
    simp only [Bpoly, map_mul, map_add, map_sum, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero,
      Finset.sum_const_zero, add_zero, map_zero] at hev
    exact mul_ne_zero hscale (hb _) hev
  have hB : B ≠ 0 := (map_ne_zero_iff (algebraMap R0 F0) (IsFractionRing.injective R0 F0)).mpr hBpoly
  have hφ_p : φ p = C A * X ^ 2 + C B := by
    have hsum : (∑ k : Fin (n + 1), MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2) =
        MvPolynomial.C (b (0 : Fin (n + 1)).castSucc.castSucc) * MvPolynomial.X 0 ^ 2 +
          ∑ j : Fin n, MvPolynomial.C (b j.succ.castSucc.castSucc) * MvPolynomial.X j.succ ^ 2 :=
      Fin.sum_univ_succ _
    have hBmap : C B = C (algebraMap K F0 scale) *
        (C (algebraMap K F0 (b (Fin.last (n + 2)))) +
          ∑ j : Fin n, C (algebraMap K F0 (b j.succ.castSucc.castSucc)) *
            C (algebraMap R0 F0 (MvPolynomial.X j)) ^ 2) := by
      have hC0 : ∀ c : K, algebraMap R0 F0 (MvPolynomial.C c) = algebraMap K F0 c := fun c => by
        rw [IsScalarTower.algebraMap_apply K R0 F0]; rfl
      simp only [B, Bpoly, map_mul, map_add, map_sum, map_pow, hC0]
    simp only [p, hsum, map_mul, map_add, map_sum, map_pow, hφ_C, hφ_X0, hφ_Xsucc, A, hBmap]
    ring
  have heq_poly : (φ u) ^ 2 = (C A * X ^ 2 + C B) * (φ (v : R)) ^ 2 := by
    have h := congrArg φ huv
    simpa only [map_pow, map_mul, hφ_p] using h
  exact not_isSquare_quad_poly A B hA hB (φ u) (φ (v : R)) hV_ne heq_poly

-- Section 2: Isotropic point with all nonzero coordinates over an infinite field

lemma exists_isotropic_all_coordinates {F I : Type*} [Field F] [Infinite F]
    [NeZero (2 : F)] [Fintype I] [DecidableEq I] [Nontrivial I]
    (b : I → F) (hb : ∀ i, b i ≠ 0)
    (hiso : ∃ x : I → F, x ≠ 0 ∧ (∑ i, b i * x i ^ 2) = 0) :
    ∃ x : I → F, (∀ i, x i ≠ 0) ∧ (∑ i, b i * x i ^ 2) = 0 := by
  classical
  obtain ⟨x, hx, hq⟩ := hiso
  let q (v : I → F) := ∑ i, b i * v i ^ 2
  let B (v : I → F) := ∑ i, b i * x i * v i
  let qP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i) * MvPolynomial.X i ^ 2
  let BP : MvPolynomial I F := ∑ i, MvPolynomial.C (b i * x i) * MvPolynomial.X i
  let P (i : I) := MvPolynomial.C (x i) * qP - 2 * BP * MvPolynomial.X i
  have eqQ (v : I → F) : MvPolynomial.eval v qP = q v := by simp [qP, q]
  have eqB (v : I → F) : MvPolynomial.eval v BP = B v := by simp [BP, B]
  have eqP (v : I → F) (i : I) :
      MvPolynomial.eval v (P i) = x i * q v - 2 * B v * v i := by
    simp [P, eqQ, eqB]
  have qsingle (j : I) : q (Pi.single j 1) = b j := by
    simp [q, Pi.single_apply, apply_ite]
  have bsingle (j : I) : B (Pi.single j 1) = b j * x j := by
    simp [B, Pi.single_apply, mul_ite]
  have hqP : qP ≠ 0 := by
    intro he
    obtain ⟨j⟩ := (inferInstance : Nonempty I)
    have hn := eqQ (Pi.single j 1)
    rw [he, map_zero, qsingle] at hn
    exact hb j hn.symm
  have hP (i : I) : P i ≠ 0 := by
    by_cases hxi : x i = 0
    · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
        by_contra! h
        exact hx (funext h)
      have hji : j ≠ i := by rintro rfl; exact hj hxi
      let v : I → F := Pi.single j 1 + Pi.single i 1
      have hvi : v i = 1 := by simp [v, hji.symm]
      have hBv : B v = b j * x j := by
        have hadd : B v = B (Pi.single j 1) + B (Pi.single i 1) := by
          simp [v, B, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        rw [hadd, bsingle, bsingle, hxi, mul_zero, add_zero]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hxi, zero_mul, hBv, hvi, mul_one, zero_sub] at hp
      exact (neg_ne_zero.mpr (mul_ne_zero (NeZero.ne 2) (mul_ne_zero (hb j) hj))) hp.symm
    · obtain ⟨j, hji⟩ := exists_ne i
      let v : I → F := Pi.single j 1
      have hvi : v i = 0 := by simp [v, hji.symm]
      intro he
      have hp := eqP v i
      rw [he, map_zero, hvi, mul_zero, sub_zero, qsingle j] at hp
      exact (mul_ne_zero hxi (hb j)) hp.symm
  let avoid : MvPolynomial I F := qP * ∏ i, P i
  have hAvoid : avoid ≠ 0 := mul_ne_zero hqP (Finset.prod_ne_zero_iff.mpr fun i _ => hP i)
  obtain ⟨v, hv⟩ : ∃ v : I → F, MvPolynomial.eval v avoid ≠ 0 := by
    by_contra! h
    exact hAvoid (MvPolynomial.funext fun u => by simpa using h u)
  simp only [avoid, map_mul, map_prod, eqQ, eqP] at hv
  have hqv : q v ≠ 0 := (mul_ne_zero_iff.mp hv).1
  have hvP (i : I) : x i * q v - 2 * B v * v i ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hv).2 i (Finset.mem_univ i)
  let c := 2 * B v / q v
  have hc : c * q v = 2 * B v := div_mul_cancel₀ _ hqv
  let w (i : I) := x i - c * v i
  refine ⟨w, ?_, ?_⟩
  · intro i h
    have hm : w i * q v = x i * q v - 2 * B v * v i := by
      dsimp only [w]
      rw [sub_mul]
      congr 1
      linear_combination v i * hc
    exact hvP i (by simpa [h] using hm.symm)
  · calc
      (∑ i, b i * w i ^ 2) = q x + c ^ 2 * q v - (2 * c) * B v := by
        simp only [w, q, B, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by
        change q x = 0 at hq
        rw [hq]
        linear_combination c * hc

-- Section 3: Explicit stereographic projection of an isotropic 10-form quadric

lemma qa_im_mul_algebraMap {L : Type*} [CommRing L] {δ : L} (a : L) (q : QuadraticAlgebra L δ 0) :
    (algebraMap L (QuadraticAlgebra L δ 0) a * q).im = a * q.im := by
  simp [QuadraticAlgebra.im_mul]

lemma liftAlgHom_algebraMap {K R L : Type*} [CommRing K] [CommRing R] [IsDomain R] [Field L]
    [Algebra K R] [Algebra K L] [Algebra R L] [IsScalarTower K R L] [IsFractionRing R L]
    (g : R →ₐ[K] L) (hg : Function.Injective g) (r : R) :
    IsFractionRing.liftAlgHom (g := g) hg (algebraMap R L r) = g r := by
  rw [IsFractionRing.liftAlgHom_apply]
  exact IsFractionRing.lift_algebraMap (g := g.toRingHom) hg r

lemma exists_ratEndo_of_away_section {K Q : Type*} [Field K] [Field Q]
    [Algebra K Q] [Algebra (FractionRing (MvPolynomial (Fin 8) K)) Q]
    [IsScalarTower K (FractionRing (MvPolynomial (Fin 8) K)) Q]
    (D : MvPolynomial (Fin 8) K) (hD_ne : D ≠ 0) (Pk : Fin 8 → MvPolynomial (Fin 8) K)
    (Ψ : MvPolynomial (Fin 8) K →ₐ[K] Q) (hΨD_ne : Ψ D ≠ 0)
    (hΨPk : ∀ k : Fin 8, Ψ (Pk k) =
      Ψ D * algebraMap (FractionRing (MvPolynomial (Fin 8) K)) Q
        (algebraMap (MvPolynomial (Fin 8) K) (FractionRing (MvPolynomial (Fin 8) K)) (MvPolynomial.X k))) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    ∃ ΦL : L →ₐ[K] L,
      algebraMap R L D ≠ 0 ∧
      ∀ k : Fin 8, algebraMap R L D * ΦL (algebraMap R L (MvPolynomial.X k)) = algebraMap R L (Pk k) := by
  intro R L
  let A := Localization.Away D
  let ΨA : A →ₐ[K] Q := IsLocalization.Away.liftAlgHom D (f := Ψ) (isUnit_iff_ne_zero.mpr hΨD_ne)
  let uD : Submonoid.powers D := ⟨D, ⟨1, pow_one D⟩⟩
  let xA : Fin 8 → A := fun k => IsLocalization.mk' A (Pk k) uD
  have hxA_mul : ∀ k : Fin 8, algebraMap R A D * xA k = algebraMap R A (Pk k) := fun k => by
    change algebraMap R A (uD : R) * IsLocalization.mk' A (Pk k) uD = _
    exact IsLocalization.mk'_spec' A _ _
  let ΦA : R →ₐ[K] A := MvPolynomial.aeval xA
  have hcomp : ∀ k : Fin 8, ΨA (ΦA (MvPolynomial.X k)) =
      algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := fun k => by
    have hmul : ΨA (algebraMap R A D) * ΨA (xA k) = ΨA (algebraMap R A (Pk k)) := by
      rw [← map_mul, hxA_mul k]
    have hmap : ∀ r : R, ΨA (algebraMap R A r) = Ψ r := fun r => IsLocalization.lift_eq _ r
    rw [hmap, hmap, hΨPk k] at hmul
    rw [show ΦA (MvPolynomial.X k) = xA k from MvPolynomial.aeval_X xA k]
    exact mul_left_cancel₀ hΨD_ne hmul
  have hΨA_ΦA : ∀ r : R, ΨA (ΦA r) = algebraMap L Q (algebraMap R L r) := by
    intro r
    have heq : ΨA.comp ΦA = (IsScalarTower.toAlgHom K L Q).comp (IsScalarTower.toAlgHom K R L) := by
      apply MvPolynomial.algHom_ext
      intro k
      exact hcomp k
    exact congrArg (fun f : R →ₐ[K] Q => f r) heq
  have hΦA_inj : Function.Injective ΦA := by
    intro r1 r2 h
    have h1 := congrArg ΨA h
    rw [hΨA_ΦA, hΨA_ΦA] at h1
    exact IsFractionRing.injective R L ((algebraMap L Q).injective h1)
  have hDL_ne : algebraMap R L D ≠ 0 :=
    (map_ne_zero_iff (algebraMap R L) (IsFractionRing.injective R L)).mpr hD_ne
  let ι : A →ₐ[K] L := IsLocalization.Away.liftAlgHom D (f := IsScalarTower.toAlgHom K R L)
    (isUnit_iff_ne_zero.mpr hDL_ne)
  have hιr : ∀ r : R, ι (algebraMap R A r) = algebraMap R L r := fun r => IsLocalization.lift_eq _ r
  have hι_inj : Function.Injective ι := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers D) ι.toRingHom).mpr
    intro r1 r2
    change _ ↔ ι (algebraMap R A r1) = ι (algebraMap R A r2)
    rw [hιr, hιr]
    exact ⟨fun h => by have h1 := congrArg ι h; rwa [hιr, hιr] at h1,
      fun h => congrArg (algebraMap R A) (IsFractionRing.injective R L h)⟩
  let ΦR : R →ₐ[K] L := ι.comp ΦA
  have hΦR_inj : Function.Injective ΦR := hι_inj.comp hΦA_inj
  let ΦL : L →ₐ[K] L := IsFractionRing.liftAlgHom (g := ΦR) hΦR_inj
  refine ⟨ΦL, hDL_ne, fun k => ?_⟩
  have h1 : ΦL (algebraMap R L (MvPolynomial.X k)) = ι (xA k) := by
    rw [liftAlgHom_algebraMap ΦR hΦR_inj (MvPolynomial.X k)]
    change ι (ΦA (MvPolynomial.X k)) = ι (xA k)
    rw [show ΦA (MvPolynomial.X k) = xA k from MvPolynomial.aeval_X xA k]
  rw [h1]
  have h := congrArg ι (hxA_mul k)
  rw [map_mul, hιr, hιr] at h
  exact h

lemma exists_stereo_ratHom {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    (x : Fin 8 → K) (z : K) (hz_ne : z ≠ 0)
    (hpoint : b (Fin.castSucc (Fin.last 8)) * z ^ 2 + b (Fin.last 9) +
      ∑ k : Fin 8, b k.castSucc.castSucc * x k ^ 2 = 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let D : R := MvPolynomial.C (b (Fin.castSucc (Fin.last 8))) +
      ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
    let N : R := MvPolynomial.C (b (Fin.castSucc (Fin.last 8)) * z) +
      ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc * x k) * MvPolynomial.X k
    let lamL : L := -2 * algebraMap R L N / algebraMap R L D
    ∃ ΦL : L →ₐ[K] L,
      algebraMap R L D ≠ 0 ∧
      ∀ k : Fin 8, ΦL (algebraMap R L (MvPolynomial.X k)) =
        algebraMap K L (x k) + lamL * algebraMap R L (MvPolynomial.X k) := by
  intro R L D N lamL
  let δ : L := -(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
    (algebraMap K L (b (Fin.last 9)) +
      ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
  let Q := QuadraticAlgebra L δ 0
  have _ : NeZero (2 : L) := ⟨by
    have h2 := (algebraMap K L).injective.ne (NeZero.ne (2 : K))
    simpa only [map_ofNat, map_zero] using h2⟩
  have _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨not_isSquare_quadric_radicand (n := 7) b hb⟩
  let Pk : Fin 8 → R := fun k => MvPolynomial.C (x k) * D - 2 * N * MvPolynomial.X k
  have hD_ne : D ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 8 → K)) h0
    simp only [D, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact hb _ hev
  let ω : Q := QuadraticAlgebra.omega
  have hω_sq : ω ^ 2 = algebraMap L Q δ := by
    apply QuadraticAlgebra.ext
    · dsimp only [Q, ω]
      simp [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re]
    · dsimp only [Q, ω]
      simp [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im]
  let zQ : Q := algebraMap K Q z
  have hKLQ : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun c =>
    IsScalarTower.algebraMap_apply K L Q c
  have hωz_im : (ω - zQ).im = 1 := by
    dsimp only [ω, zQ]
    rw [hKLQ, QuadraticAlgebra.im_sub, QuadraticAlgebra.algebraMap_im]
    simp
  have hωz_ne : ω - zQ ≠ 0 := by
    intro h0
    have him := congrArg QuadraticAlgebra.im h0
    rw [hωz_im, QuadraticAlgebra.im_zero] at him
    exact one_ne_zero him
  let XK : Fin 8 → Q := fun k => algebraMap L Q (algebraMap R L (MvPolynomial.X k))
  let Ψ : R →ₐ[K] Q := MvPolynomial.aeval (fun k : Fin 8 => (XK k - algebraMap K Q (x k)) / (ω - zQ))
  let b8Q : Q := algebraMap K Q (b (Fin.castSucc (Fin.last 8)))
  let b9Q : Q := algebraMap K Q (b (Fin.last 9))
  let bkQ : Fin 8 → Q := fun k => algebraMap K Q (b k.castSucc.castSucc)
  have hω_quad : b8Q * ω ^ 2 + b9Q + ∑ k : Fin 8, bkQ k * XK k ^ 2 = 0 := by
    have hb8L : algebraMap K L (b (Fin.castSucc (Fin.last 8))) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (hb _)
    have hL : algebraMap K L (b (Fin.castSucc (Fin.last 8))) * δ +
        algebraMap K L (b (Fin.last 9)) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2 = 0 := by
      dsimp only [δ]
      have hmul : algebraMap K L (b (Fin.castSucc (Fin.last 8))) *
          (-(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb8L]
      calc algebraMap K L (b (Fin.castSucc (Fin.last 8))) *
            (-(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
              (algebraMap K L (b (Fin.last 9)) +
                ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
                  (algebraMap R L (MvPolynomial.X k)) ^ 2)) +
            algebraMap K L (b (Fin.last 9)) +
            ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2
          = (algebraMap K L (b (Fin.castSucc (Fin.last 8))) *
              (-(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹)) *
              (algebraMap K L (b (Fin.last 9)) +
                ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
                  (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            (algebraMap K L (b (Fin.last 9)) +
              ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2) := by ring
        _ = 0 := by rw [hmul]; ring
    have hQ := congrArg (algebraMap L Q) hL
    simp only [map_add, map_mul, map_sum, map_pow, map_zero, ← hω_sq, ← hKLQ] at hQ
    exact hQ
  have hptQ : b8Q * zQ ^ 2 + b9Q + ∑ k : Fin 8, bkQ k * algebraMap K Q (x k) ^ 2 = 0 := by
    have h := congrArg (algebraMap K Q) hpoint
    simpa only [map_add, map_mul, map_sum, map_pow, map_zero] using h
  let Nsub : Q := b8Q * zQ * (ω - zQ) +
    ∑ k : Fin 8, bkQ k * algebraMap K Q (x k) * (XK k - algebraMap K Q (x k))
  have hΨN : Ψ N = Nsub / (ω - zQ) := by
    have hsum : (∑ k : Fin 8, bkQ k * algebraMap K Q (x k) *
        ((XK k - algebraMap K Q (x k)) / (ω - zQ))) =
        (∑ k : Fin 8, bkQ k * algebraMap K Q (x k) * (XK k - algebraMap K Q (x k))) / (ω - zQ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_div_assoc]
    rw [eq_div_iff hωz_ne]
    have hN : Ψ N = b8Q * zQ + ∑ k : Fin 8, bkQ k * algebraMap K Q (x k) *
        ((XK k - algebraMap K Q (x k)) / (ω - zQ)) := by
      dsimp only [N]
      rw [map_add, map_sum]
      congr 1
      · change Ψ (MvPolynomial.C (b (Fin.castSucc (Fin.last 8)) * z)) = b8Q * zQ
        rw [show Ψ (MvPolynomial.C _) = algebraMap K Q _ from MvPolynomial.aeval_C _ _, map_mul]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]
        rw [show Ψ (MvPolynomial.C _) = algebraMap K Q _ from MvPolynomial.aeval_C _ _, map_mul]
        rw [show Ψ (MvPolynomial.X k) = (XK k - algebraMap K Q (x k)) / (ω - zQ) from MvPolynomial.aeval_X _ k]
    rw [hN, hsum, add_mul, div_mul_cancel₀ _ hωz_ne]
  have hΨD : Ψ D = -2 * Nsub / (ω - zQ) ^ 2 := by
    have hsum : (∑ k : Fin 8, bkQ k * ((XK k - algebraMap K Q (x k)) / (ω - zQ)) ^ 2) =
        (∑ k : Fin 8, bkQ k * (XK k - algebraMap K Q (x k)) ^ 2) / (ω - zQ) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [div_pow, mul_div_assoc]
    have hDnum : b8Q * (ω - zQ) ^ 2 + ∑ k : Fin 8, bkQ k * (XK k - algebraMap K Q (x k)) ^ 2 =
        -2 * Nsub := by
      have hexp : (∑ k : Fin 8, bkQ k * (XK k - algebraMap K Q (x k)) ^ 2) =
          (∑ k : Fin 8, bkQ k * XK k ^ 2) -
            2 * (∑ k : Fin 8, bkQ k * algebraMap K Q (x k) * (XK k - algebraMap K Q (x k))) -
            (∑ k : Fin 8, bkQ k * algebraMap K Q (x k) ^ 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp]
      dsimp only [Nsub]
      linear_combination hω_quad - hptQ
    rw [eq_div_iff (pow_ne_zero 2 hωz_ne)]
    have hD : Ψ D = b8Q + ∑ k : Fin 8, bkQ k * ((XK k - algebraMap K Q (x k)) / (ω - zQ)) ^ 2 := by
      dsimp only [D]
      rw [map_add, map_sum]
      congr 1
      · exact MvPolynomial.aeval_C _ _
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, map_pow]
        rw [show Ψ (MvPolynomial.C _) = algebraMap K Q _ from MvPolynomial.aeval_C _ _]
        rw [show Ψ (MvPolynomial.X k) = (XK k - algebraMap K Q (x k)) / (ω - zQ) from MvPolynomial.aeval_X _ k]
    rw [hD, hsum, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hωz_ne), hDnum]
  have hNsub_ne : Nsub ≠ 0 := by
    intro h0
    have him := congrArg QuadraticAlgebra.im h0
    have hN_im : Nsub.im = algebraMap K L (b (Fin.castSucc (Fin.last 8)) * z) := by
      have hterm1 : (b8Q * zQ * (ω - zQ)).im =
          algebraMap K L (b (Fin.castSucc (Fin.last 8)) * z) := by
        have hmul : b8Q * zQ = algebraMap L Q (algebraMap K L (b (Fin.castSucc (Fin.last 8)) * z)) := by
          dsimp only [b8Q, zQ]; rw [← map_mul, hKLQ]
        rw [hmul, qa_im_mul_algebraMap, hωz_im, mul_one]
      have hterm2 : (∑ k : Fin 8, bkQ k * algebraMap K Q (x k) * (XK k - algebraMap K Q (x k))).im = 0 := by
        change QuadraticAlgebra.imₗ δ 0
          (∑ k : Fin 8, bkQ k * algebraMap K Q (x k) * (XK k - algebraMap K Q (x k))) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hmul : bkQ k * algebraMap K Q (x k) =
            algebraMap L Q (algebraMap K L (b k.castSucc.castSucc * x k)) := by
          dsimp only [bkQ]; rw [← map_mul, hKLQ]
        have hsub : XK k - algebraMap K Q (x k) =
            algebraMap L Q (algebraMap R L (MvPolynomial.X k) - algebraMap K L (x k)) := by
          dsimp only [XK]; rw [hKLQ, map_sub]
        change (bkQ k * algebraMap K Q (x k) * (XK k - algebraMap K Q (x k))).im = 0
        rw [hmul, hsub, ← map_mul]
        exact QuadraticAlgebra.algebraMap_im _
      dsimp only [Nsub]
      rw [QuadraticAlgebra.im_add, hterm1, hterm2, add_zero]
    rw [hN_im, QuadraticAlgebra.im_zero] at him
    exact mul_ne_zero (hb _) hz_ne ((algebraMap K L).injective (by simpa using him))
  have hΨD_ne : Ψ D ≠ 0 := by
    rw [hΨD]
    have h2Q : (2 : Q) ≠ 0 := by
      have h2 := (algebraMap K Q).injective.ne (NeZero.ne (2 : K))
      simpa only [map_ofNat, map_zero] using h2
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr h2Q) hNsub_ne) (pow_ne_zero 2 hωz_ne)
  have hΨPk : ∀ k : Fin 8, Ψ (Pk k) = Ψ D * XK k := fun k => by
    have h1 : Ψ (Pk k) = algebraMap K Q (x k) * Ψ D - 2 * Ψ N * ((XK k - algebraMap K Q (x k)) / (ω - zQ)) := by
      dsimp only [Pk]
      rw [map_sub, map_mul, map_mul, map_mul, map_ofNat]
      have hC : Ψ (MvPolynomial.C (x k)) = algebraMap K Q (x k) := MvPolynomial.aeval_C _ (x k)
      have hX : Ψ (MvPolynomial.X k) = (XK k - algebraMap K Q (x k)) / (ω - zQ) := MvPolynomial.aeval_X _ k
      rw [hC, hX]
    rw [h1, hΨD, hΨN]
    apply mul_right_cancel₀ (pow_ne_zero 2 hωz_ne)
    have hmul1 : (-2 * Nsub / (ω - zQ) ^ 2) * (ω - zQ) ^ 2 = -2 * Nsub :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hωz_ne)
    have hmul2 : (Nsub / (ω - zQ)) * ((XK k - algebraMap K Q (x k)) / (ω - zQ)) * (ω - zQ) ^ 2 =
        Nsub * (XK k - algebraMap K Q (x k)) := by
      rw [div_mul_div_comm, ← pow_two, div_mul_cancel₀ _ (pow_ne_zero 2 hωz_ne)]
    calc (algebraMap K Q (x k) * (-2 * Nsub / (ω - zQ) ^ 2) -
            2 * (Nsub / (ω - zQ)) * ((XK k - algebraMap K Q (x k)) / (ω - zQ))) * (ω - zQ) ^ 2
        = algebraMap K Q (x k) * ((-2 * Nsub / (ω - zQ) ^ 2) * (ω - zQ) ^ 2) -
            2 * ((Nsub / (ω - zQ)) * ((XK k - algebraMap K Q (x k)) / (ω - zQ)) * (ω - zQ) ^ 2) := by ring
      _ = algebraMap K Q (x k) * (-2 * Nsub) - 2 * (Nsub * (XK k - algebraMap K Q (x k))) := by
            rw [hmul1, hmul2]
      _ = (-2 * Nsub) * XK k := by ring
      _ = ((-2 * Nsub / (ω - zQ) ^ 2) * (ω - zQ) ^ 2) * XK k := by rw [hmul1]
      _ = (-2 * Nsub / (ω - zQ) ^ 2) * XK k * (ω - zQ) ^ 2 := by ring
  obtain ⟨ΦL, hDL_ne, hmul⟩ := exists_ratEndo_of_away_section D hD_ne Pk Ψ hΨD_ne hΨPk
  have hlam : lamL * algebraMap R L D = -2 * algebraMap R L N := div_mul_cancel₀ _ hDL_ne
  refine ⟨ΦL, hDL_ne, fun k => ?_⟩
  have hPk : algebraMap R L (Pk k) =
      algebraMap K L (x k) * algebraMap R L D - 2 * algebraMap R L N * algebraMap R L (MvPolynomial.X k) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun c => by
      rw [IsScalarTower.algebraMap_apply K R L]; rfl
    dsimp only [Pk]
    rw [map_sub, map_mul, map_mul, map_mul, map_ofNat, hC]
  apply mul_left_cancel₀ hDL_ne
  rw [hmul k, hPk]
  linear_combination -algebraMap R L (MvPolynomial.X k) * hlam

theorem exists_quadric_to_ratFunc {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 10 → K) (hb : ∀ j, b j ≠ 0)
    (p : Fin 10 → K) (hp_ne : ∀ j, p j ≠ 0) (hp_sum : (∑ j, b j * p j ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) K
    let L := FractionRing R
    let δ : L := -(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
      (algebraMap K L (b (Fin.last 9)) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ Φ : Q →+* L, Function.Injective Φ ∧ ∀ c : K, Φ (algebraMap K Q c) = algebraMap K L c := by
  intro R L δ Q
  have _ : NeZero (2 : L) := ⟨by
    have h2 := (algebraMap K L).injective.ne (NeZero.ne (2 : K))
    simpa only [map_ofNat, map_zero] using h2⟩
  have _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨not_isSquare_quadric_radicand (n := 7) b hb⟩
  let x : Fin 8 → K := fun k => p k.castSucc.castSucc / p (Fin.last 9)
  let z : K := p (Fin.castSucc (Fin.last 8)) / p (Fin.last 9)
  have hz_ne : z ≠ 0 := div_ne_zero (hp_ne _) (hp_ne _)
  have hpoint : b (Fin.castSucc (Fin.last 8)) * z ^ 2 + b (Fin.last 9) +
      ∑ k : Fin 8, b k.castSucc.castSucc * x k ^ 2 = 0 := by
    have hdiv : (∑ j : Fin 10, b j * (p j / p (Fin.last 9)) ^ 2) = 0 := by
      simp only [div_pow, ← mul_div_assoc, ← Finset.sum_div, hp_sum, zero_div]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hdiv
    have h9 : p (Fin.last 9) / p (Fin.last 9) = 1 := div_self (hp_ne _)
    rw [h9, one_pow, mul_one] at hdiv
    linear_combination hdiv
  obtain ⟨ΦL, hDL_ne, hΦL_X⟩ := exists_stereo_ratHom b hb x z hz_ne hpoint
  let D : R := MvPolynomial.C (b (Fin.castSucc (Fin.last 8))) +
    ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  let N : R := MvPolynomial.C (b (Fin.castSucc (Fin.last 8)) * z) +
    ∑ k : Fin 8, MvPolynomial.C (b k.castSucc.castSucc * x k) * MvPolynomial.X k
  let DL : L := algebraMap R L D
  let NL : L := algebraMap R L N
  let lamL : L := -2 * NL / DL
  have hlam : lamL * DL = -2 * NL := div_mul_cancel₀ _ hDL_ne
  let ZT : L := algebraMap K L z + lamL
  have hZT_sq : ZT ^ 2 = ΦL δ := by
    have hb8L : algebraMap K L (b (Fin.castSucc (Fin.last 8))) ≠ 0 :=
      (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr (hb _)
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun c => by
      rw [IsScalarTower.algebraMap_apply K R L]; rfl
    have hDL_exp : DL = algebraMap K L (b (Fin.castSucc (Fin.last 8))) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2 := by
      simp only [DL, D, map_add, map_sum, map_mul, map_pow, hC]
    have hNL_exp : NL = algebraMap K L (b (Fin.castSucc (Fin.last 8))) * algebraMap K L z +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) * algebraMap K L (x k) *
          algebraMap R L (MvPolynomial.X k) := by
      simp only [NL, N, map_add, map_sum, map_mul, hC]
    have hptL : algebraMap K L (b (Fin.castSucc (Fin.last 8))) * algebraMap K L z ^ 2 +
        algebraMap K L (b (Fin.last 9)) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) * algebraMap K L (x k) ^ 2 = 0 := by
      have h := congrArg (algebraMap K L) hpoint
      simpa only [map_add, map_mul, map_sum, map_pow, map_zero] using h
    have hexp : (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap K L (x k) + lamL * algebraMap R L (MvPolynomial.X k)) ^ 2) =
        (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) * algebraMap K L (x k) ^ 2) +
        2 * lamL * (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) * algebraMap K L (x k) *
          algebraMap R L (MvPolynomial.X k)) +
        lamL ^ 2 * (∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hquad_zero : algebraMap K L (b (Fin.castSucc (Fin.last 8))) * ZT ^ 2 +
        algebraMap K L (b (Fin.last 9)) +
        ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap K L (x k) + lamL * algebraMap R L (MvPolynomial.X k)) ^ 2 = 0 := by
      rw [hexp]
      dsimp only [ZT]
      linear_combination hptL + lamL * hlam - 2 * lamL * hNL_exp - lamL ^ 2 * hDL_exp
    have hΦL_K : ∀ c : K, ΦL (algebraMap K L c) = algebraMap K L c := fun c => ΦL.commutes c
    have hΦL_δ : ΦL δ = -(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
        (algebraMap K L (b (Fin.last 9)) +
          ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap K L (x k) + lamL * algebraMap R L (MvPolynomial.X k)) ^ 2) := by
      dsimp only [δ]
      rw [map_mul, map_neg, map_inv₀, map_add, map_sum, hΦL_K, hΦL_K]
      congr 2
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, hΦL_K, hΦL_X k]
    rw [hΦL_δ]
    apply mul_left_cancel₀ hb8L
    have hmul : algebraMap K L (b (Fin.castSucc (Fin.last 8))) *
        (-(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹) = -1 := by
      rw [mul_neg, mul_inv_cancel₀ hb8L]
    calc algebraMap K L (b (Fin.castSucc (Fin.last 8))) * ZT ^ 2
        = -(algebraMap K L (b (Fin.last 9)) +
            ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap K L (x k) + lamL * algebraMap R L (MvPolynomial.X k)) ^ 2) := by
          linear_combination hquad_zero
      _ = (algebraMap K L (b (Fin.castSucc (Fin.last 8))) *
            (-(algebraMap K L (b (Fin.castSucc (Fin.last 8))))⁻¹)) *
            (algebraMap K L (b (Fin.last 9)) +
              ∑ k : Fin 8, algebraMap K L (b k.castSucc.castSucc) *
                (algebraMap K L (x k) + lamL * algebraMap R L (MvPolynomial.X k)) ^ 2) := by
          rw [hmul]; ring
      _ = _ := by ring
  let ΦQ : Q →+* L :=
    { toFun := fun q => ΦL q.re + ΦL q.im * ZT
      map_one' := by
        change ΦL 1 + ΦL 0 * ZT = 1
        simp
      map_mul' := fun q1 q2 => by
        dsimp only [Q]
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero,
          map_add, map_mul]
        linear_combination ΦL q1.im * ΦL q2.im * (-hZT_sq)
      map_zero' := by
        change ΦL 0 + ΦL 0 * ZT = 0
        simp
      map_add' := fun q1 q2 => by
        dsimp only [Q]
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
        ring }
  refine ⟨ΦQ, ΦQ.injective, fun c => ?_⟩
  change ΦL (algebraMap K L c) + ΦL 0 * ZT = algebraMap K L c
  rw [map_zero, zero_mul, add_zero]
  exact ΦL.commutes c

-- Section 4: Purely transcendental transfer of anisotropy and non-Pfister-neighbor

lemma anisotropic_polynomial {K I : Type*} [Field K] [Fintype I]
    (a : I → K) (ha : ∀ x : I → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    ∀ x : I → K[X], (∑ i, C (a i) * x i ^ 2) = 0 → x = 0 := by
  classical
  intro x hx
  by_contra hne
  let s : Finset I := Finset.univ.filter fun i => x i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra! h; exact hne (funext h)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let d : ℕ := s.sup fun i => (x i).natDegree
  let v : I → K := fun i => (x i).coeff d
  have hv_ne : v ≠ 0 := by
    obtain ⟨i, hi, hid⟩ := Finset.exists_mem_eq_sup s hs fun i => (x i).natDegree
    intro hv0
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hc : (x i).coeff (x i).natDegree = 0 := by
      have := congrFun hv0 i
      simpa [v, d, hid] using this
    exact leadingCoeff_ne_zero.mpr hxi hc
  have hcoeff : (∑ i, C (a i) * x i ^ 2).coeff (2 * d) = ∑ i, a i * v i ^ 2 := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_C_mul]
    congr 1
    by_cases hxi : x i = 0
    · simp [v, hxi]
    · have hle : (x i).natDegree ≤ d :=
        Finset.le_sup (f := fun j => (x j).natDegree) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩)
      rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q => (x i).coeff p * (x i).coeff q) (2 * d)]
      rw [Finset.sum_eq_single d]
      · have hdd : 2 * d - d = d := by omega
        rw [hdd]; simp [v, pow_two]
      · intro k hk hkd
        have hklt : k < 2 * d + 1 := Finset.mem_range.mp hk
        rcases lt_or_gt_of_ne hkd with hlt | hgt
        · have h2 : (x i).natDegree < 2 * d - k := by omega
          rw [coeff_eq_zero_of_natDegree_lt h2, mul_zero]
        · have h1 : (x i).natDegree < k := by omega
          rw [coeff_eq_zero_of_natDegree_lt h1, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
  rw [hx, coeff_zero] at hcoeff
  exact hv_ne (ha v hcoeff.symm)

lemma anisotropic_fractionRing {R F I : Type*} [CommRing R] [IsDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] [Fintype I]
    (a : I → R) (ha : ∀ x : I → R, (∑ i, a i * x i ^ 2) = 0 → x = 0) :
    ∀ x : I → F, (∑ i, algebraMap R F (a i) * x i ^ 2) = 0 → x = 0 := by
  classical
  intro x hx
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hd
  have hd_ne : algebraMap R F (d : R) ≠ 0 :=
    (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr (nonZeroDivisors.ne_zero d.property)
  have hy' : ∀ i, algebraMap R F (y i) = algebraMap R F (d : R) * x i := fun i => by
    simpa [Algebra.smul_def] using hy i
  have hsum : (∑ i, a i * y i ^ 2) = 0 := by
    apply IsFractionRing.injective R F
    rw [map_sum, map_zero]
    have hterm : ∀ i, algebraMap R F (a i * y i ^ 2) =
        algebraMap R F (d : R) ^ 2 * (algebraMap R F (a i) * x i ^ 2) := fun i => by
      rw [map_mul, map_pow, hy' i]; ring
    simp only [hterm, ← Finset.mul_sum, hx, mul_zero]
  have hy0 : y = 0 := ha y hsum
  funext i
  have h := hy' i
  rw [hy0, Pi.zero_apply, map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hd_ne

lemma anisotropic_fractionRing_mvPolynomial :
    ∀ (m : ℕ) {K I : Type*} [Field K] [Fintype I] (a : I → K),
      (∀ x : I → K, (∑ i, a i * x i ^ 2) = 0 → x = 0) →
      ∀ x : I → FractionRing (MvPolynomial (Fin m) K),
        (∑ i, algebraMap K (FractionRing (MvPolynomial (Fin m) K)) (a i) * x i ^ 2) = 0 → x = 0
  | 0, K, I, _, _, a, ha => by
    let e : MvPolynomial (Fin 0) K ≃+* K := (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv
    have he_inj : Function.Injective e.toRingHom := e.injective
    let φ : FractionRing (MvPolynomial (Fin 0) K) →+* K := IsFractionRing.lift (g := e.toRingHom) he_inj
    have hφ : ∀ c : K, φ (algebraMap K _ c) = c := fun c => by
      change IsFractionRing.lift (g := e.toRingHom) he_inj
        (algebraMap (MvPolynomial (Fin 0) K) _ (MvPolynomial.C c)) = c
      rw [IsFractionRing.lift_algebraMap]
      exact (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).commutes c
    intro x hx
    have hx' : (∑ i, a i * (φ (x i)) ^ 2) = 0 := by
      have h := congrArg φ hx
      simpa only [map_sum, map_mul, map_pow, map_zero, hφ] using h
    have h0 := ha (fun i => φ (x i)) hx'
    funext i
    exact φ.injective (by simpa using congrFun h0 i)
  | m + 1, K, I, _, _, a, ha => by
    let R := MvPolynomial (Fin (m + 1)) K
    let L := FractionRing R
    let R0 := MvPolynomial (Fin m) K
    let F0 := FractionRing R0
    have ha0 : ∀ x : I → F0, (∑ i, algebraMap K F0 (a i) * x i ^ 2) = 0 → x = 0 :=
      anisotropic_fractionRing_mvPolynomial m a ha
    have haP : ∀ x : I → F0[X], (∑ i, C (algebraMap K F0 (a i)) * x i ^ 2) = 0 → x = 0 :=
      anisotropic_polynomial (fun i => algebraMap K F0 (a i)) ha0
    let e : R ≃ₐ[K] Polynomial R0 := MvPolynomial.finSuccEquiv K m
    let φ : R →+* F0[X] := (Polynomial.mapRingHom (algebraMap R0 F0)).comp e.toRingHom
    have hφ_inj : Function.Injective φ :=
      (Polynomial.map_injective _ (IsFractionRing.injective R0 F0)).comp e.injective
    have hφ_C : ∀ c : K, φ (MvPolynomial.C c) = C (algebraMap K F0 c) := fun c => by
      change Polynomial.map (algebraMap R0 F0) (e (MvPolynomial.C c)) = _
      rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
        Polynomial.map_C, IsScalarTower.algebraMap_apply K R0 F0]
      rfl
    have haR : ∀ x : I → R, (∑ i, MvPolynomial.C (a i) * x i ^ 2) = 0 → x = 0 := by
      intro x hx
      have hx' : (∑ i, C (algebraMap K F0 (a i)) * (φ (x i)) ^ 2) = 0 := by
        have h := congrArg φ hx
        simpa only [map_sum, map_mul, map_pow, map_zero, hφ_C] using h
      have h0 := haP (fun i => φ (x i)) hx'
      funext i
      exact hφ_inj (by simpa using congrFun h0 i)
    have hC_map : ∀ i, algebraMap R L (MvPolynomial.C (a i)) = algebraMap K L (a i) := fun i => by
      rw [IsScalarTower.algebraMap_apply K R L]; rfl
    intro x hx
    have hx' : (∑ i, algebraMap R L (MvPolynomial.C (a i)) * x i ^ 2) = 0 := by
      simpa only [hC_map] using hx
    exact anisotropic_fractionRing (F := L) (fun i => MvPolynomial.C (a i)) haR x hx'

lemma exists_specialization.{u, v} {K : Type u} {J : Type v} {I : Type*} [Field K] [Infinite K] [Fintype I]
    (x : I → FractionRing (MvPolynomial J K)) :
    let R := MvPolynomial J K
    let E := FractionRing R
    ∃ (A : Type (max u v)) (_ : CommRing A) (_ : Algebra K A)
      (j : A →ₐ[K] E) (ev : A →ₐ[K] K) (y : I → A),
      Function.Injective j ∧ (∀ i, j (y i) = x i) ∧ (∀ i, x i ≠ 0 → ev (y i) ≠ 0) := by
  classical
  let R := MvPolynomial J K
  let E := FractionRing R
  let S := nonZeroDivisors R
  let d := IsLocalization.commonDenom S Finset.univ x
  let n (i : I) := IsLocalization.integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hn (i : I) : algebraMap R E (n i) = algebraMap R E (d : R) * x i := by
    simpa only [n, d, S, Submonoid.smul_def, Algebra.smul_def] using
      IsLocalization.map_integerMultiple S Finset.univ x ⟨i, Finset.mem_univ i⟩
  have hd : (d : R) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hnz (i : I) (hi : x i ≠ 0) : n i ≠ 0 := by
    intro h
    have he := hn i
    rw [h, map_zero] at he
    exact (mul_ne_zero ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) hi) he.symm
  let s := Finset.univ.filter fun i => x i ≠ 0
  let p := (d : R) * ∏ i ∈ s, n i
  have hp : p ≠ 0 := mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr fun i hi =>
    hnz i (Finset.mem_filter.mp hi).2)
  obtain ⟨v, hv⟩ : ∃ v : J → K, MvPolynomial.eval v p ≠ 0 := by
    by_contra! h
    exact hp (MvPolynomial.funext fun u => by rw [map_zero]; exact h u)
  let g : R →ₐ[K] E := IsScalarTower.toAlgHom K R E
  let eval : R →ₐ[K] K := MvPolynomial.aeval v
  have hev_p : eval p ≠ 0 := hv
  have hev_d : eval (d : R) ≠ 0 := fun h => hev_p (by simp [p, h])
  have hev_n (i : I) (hi : x i ≠ 0) : eval (n i) ≠ 0 := fun h => by
    apply hev_p
    rw [show p = (d : R) * ∏ j ∈ s, n j from rfl, map_mul, map_prod]
    exact mul_eq_zero.mpr (Or.inr (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) h))
  let A := Localization.Away (d : R)
  let j : A →ₐ[K] E := IsLocalization.Away.liftAlgHom _ (f := g)
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd))
  let ev : A →ₐ[K] K := IsLocalization.Away.liftAlgHom _ (f := eval)
    (isUnit_iff_ne_zero.mpr hev_d)
  let u : Submonoid.powers (d : R) := ⟨d, ⟨1, pow_one _⟩⟩
  let y (i : I) : A := IsLocalization.mk' A (n i) u
  have hmul (i : I) : algebraMap R A (d : R) * y i = algebraMap R A (n i) := by
    change algebraMap R A (u : R) * IsLocalization.mk' A (n i) u = _
    exact IsLocalization.mk'_spec' A _ _
  have hje (q : R) : j (algebraMap R A q) = algebraMap R E q := by simp [j, g]
  have hee (q : R) : ev (algebraMap R A q) = eval q := by simp [ev]
  refine ⟨A, inferInstance, inferInstance, j, ev, y, ?_, ?_, ?_⟩
  · apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : R)) j.toRingHom).mpr
    intro q1 q2
    change _ ↔ j (algebraMap R A q1) = j (algebraMap R A q2)
    rw [hje, hje]
    exact ⟨fun h => by simpa only [hje] using congrArg j h,
      fun h => congrArg (algebraMap R A) (IsFractionRing.injective R E h)⟩
  · intro i
    have h := congrArg j (hmul i)
    rw [map_mul, hje, hje, hn] at h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective R E)).mpr hd) h
  · intro i hi h
    have h' := congrArg ev (hmul i)
    rw [map_mul, hee, hee, h, mul_zero] at h'
    exact hev_n i hi h'.symm

lemma pfisterNeighbor_of_ringHom {F G : Type*} [Field F] [Field G] [NeZero (2 : F)]
    (f : F →+* G) (a : Fin 9 → F) (c : F) (hc : c ≠ 0) (u : Fin 4 → F) (hu : ∀ j, u j ≠ 0)
    (T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F))
    (hT : ∀ x : Fin 9 → F,
      (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
        c * ∑ i : Fin 9, a i * x i ^ 2) :
    ∃ (c' : G) (u' : Fin 4 → G) (T' : (Fin 9 → G) →ₗ[G] ((Fin 4 → Bool) → G)),
      c' ≠ 0 ∧ (∀ j, u' j ≠ 0) ∧
      ∀ x : Fin 9 → G,
        (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u' j else 1) * (T' x s) ^ 2) =
          c' * ∑ i : Fin 9, f (a i) * x i ^ 2 := by
  let M : (Fin 4 → Bool) → Fin 9 → F := fun s i => T (Pi.single i 1) s
  have hT_mat : ∀ (x : Fin 9 → F) (s : Fin 4 → Bool), T x s = ∑ i : Fin 9, M s i * x i := by
    intro x s
    have hx : x = ∑ i : Fin 9, x i • Pi.single (M := fun _ : Fin 9 => F) i (1 : F) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, M, mul_comm]
  have hgram : ∀ i1 i2 : Fin 9,
      (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (M s i1 * M s i2)) =
        if i1 = i2 then c * a i1 else 0 := by
    intro i1 i2
    by_cases heq : i1 = i2
    · subst heq
      have h1 := hT (Pi.single i1 1)
      have hR : (∑ i : Fin 9, a i * (Pi.single (M := fun _ : Fin 9 => F) i1 (1 : F) i) ^ 2) = a i1 := by
        rw [Finset.sum_eq_single i1]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i1) hi
      rw [hR] at h1
      rw [if_pos rfl]
      simpa only [M, sq] using h1
    · rw [if_neg heq]
      have hadd := hT (Pi.single i1 1 + Pi.single i2 1)
      have h1 := hT (Pi.single i1 1)
      have h2 := hT (Pi.single i2 1)
      have hL : (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (M s i1 + M s i2) ^ 2) -
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (M s i1) ^ 2) -
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (M s i2) ^ 2) =
          2 * ∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (M s i1 * M s i2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      have hR : (c * ∑ i : Fin 9, a i * ((Pi.single (M := fun _ : Fin 9 => F) i1 (1 : F) +
            Pi.single (M := fun _ : Fin 9 => F) i2 (1 : F)) i) ^ 2) -
          (c * ∑ i : Fin 9, a i * (Pi.single (M := fun _ : Fin 9 => F) i1 (1 : F) i) ^ 2) -
          (c * ∑ i : Fin 9, a i * (Pi.single (M := fun _ : Fin 9 => F) i2 (1 : F) i) ^ 2) = 0 := by
        rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        have hzero : (∑ i : Fin 9, (a i * ((Pi.single (M := fun _ : Fin 9 => F) i1 (1 : F) +
              Pi.single (M := fun _ : Fin 9 => F) i2 (1 : F)) i) ^ 2 -
            a i * (Pi.single (M := fun _ : Fin 9 => F) i1 (1 : F) i) ^ 2 -
            a i * (Pi.single (M := fun _ : Fin 9 => F) i2 (1 : F) i) ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h1i : i = i1
          · subst h1i; simp [Pi.single_eq_of_ne heq]
          · simp [Pi.single_eq_of_ne h1i]
        rw [hzero, mul_zero]
      have h2mul : (2 : F) * ∑ s : Fin 4 → Bool,
          (∏ j : Fin 4, if s j then u j else 1) * (M s i1 * M s i2) = 0 := by
        rw [← hL]
        have hTadd : ∀ s, T (Pi.single i1 1 + Pi.single i2 1) s = M s i1 + M s i2 := fun s => by
          simp [map_add, M]
        simp only [hTadd] at hadd
        rw [hadd, h1, h2]
        exact hR
      exact (mul_eq_zero.mp h2mul).resolve_left (NeZero.ne 2)
  let T' : (Fin 9 → G) →ₗ[G] ((Fin 4 → Bool) → G) :=
    { toFun := fun x s => ∑ i : Fin 9, f (M s i) * x i
      map_add' := fun x y => by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  refine ⟨f c, fun j => f (u j), T', (map_ne_zero_iff f f.injective).mpr hc,
    fun j => (map_ne_zero_iff f f.injective).mpr (hu j), fun x => ?_⟩
  have hexp : (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then f (u j) else 1) * (T' x s) ^ 2) =
      ∑ i1 : Fin 9, ∑ i2 : Fin 9,
        f (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (M s i1 * M s i2)) *
          (x i1 * x i2) := by
    have hterm : ∀ s : Fin 4 → Bool,
        (∏ j : Fin 4, if s j then f (u j) else 1) * (T' x s) ^ 2 =
          ∑ i1 : Fin 9, ∑ i2 : Fin 9,
            f ((∏ j : Fin 4, if s j then u j else 1) * (M s i1 * M s i2)) * (x i1 * x i2) := fun s => by
      have hprod : (∏ j : Fin 4, if s j then f (u j) else 1) =
          f (∏ j : Fin 4, if s j then u j else 1) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => by cases s j <;> simp
      rw [hprod, sq]
      change f (∏ j : Fin 4, if s j then u j else 1) *
        ((∑ i : Fin 9, f (M s i) * x i) * (∑ i : Fin 9, f (M s i) * x i)) = _
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 _ => ?_
      rw [map_mul, map_mul]
      ring
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [map_sum, Finset.sum_mul]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [Finset.sum_eq_single i1]
  · rw [hgram i1 i1, if_pos rfl, map_mul]; ring
  · intro i2 _ h21
    rw [hgram i1 i2, if_neg (Ne.symm h21), map_zero, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i1) hi

lemma noPfisterNeighbor_fractionRing_mvPolynomial {K : Type*} {J : Type*}
    [Field K] [Infinite K] [NeZero (2 : K)] (a : Fin 9 → K)
    (hnp : ∀ (c : K), c ≠ 0 → ∀ (u : Fin 4 → K), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K)),
        ¬ ∀ x : Fin 9 → K,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, a i * x i ^ 2) :
    let E := FractionRing (MvPolynomial J K)
    ∀ (c : E), c ≠ 0 → ∀ (u : Fin 4 → E), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → E) →ₗ[E] ((Fin 4 → Bool) → E)),
        ¬ ∀ x : Fin 9 → E,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, algebraMap K E (a i) * x i ^ 2 := by
  intro E c hc u hu T hT
  haveI : NeZero (2 : E) := ⟨by
    have h2 := (algebraMap K E).injective.ne (NeZero.ne (2 : K))
    simpa only [map_ofNat, map_zero] using h2⟩
  let M : (Fin 4 → Bool) → Fin 9 → E := fun s i => T (Pi.single i 1) s
  let idx := Unit ⊕ Fin 4 ⊕ ((Fin 4 → Bool) × Fin 9)
  let tup : idx → E := fun
    | Sum.inl () => c
    | Sum.inr (Sum.inl j) => u j
    | Sum.inr (Sum.inr p) => M p.1 p.2
  obtain ⟨A, _, _, j, ev, y, hj_inj, hj_eq, hev_nz⟩ := exists_specialization (K := K) (J := J) tup
  let cA : A := y (Sum.inl ())
  let uA : Fin 4 → A := fun l => y (Sum.inr (Sum.inl l))
  let MA : (Fin 4 → Bool) → Fin 9 → A := fun s i => y (Sum.inr (Sum.inr (s, i)))
  have hc_ev : ev cA ≠ 0 := hev_nz (Sum.inl ()) hc
  have hu_ev : ∀ l, ev (uA l) ≠ 0 := fun l => hev_nz (Sum.inr (Sum.inl l)) (hu l)
  -- Check Gram equations in `E`, pull back to `A` via injective `j`, push to `K` via `ev`
  have hgramE : ∀ i1 i2 : Fin 9,
      (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then u l else 1) * (M s i1 * M s i2)) =
        if i1 = i2 then c * algebraMap K E (a i1) else 0 := by
    intro i1 i2
    by_cases heq : i1 = i2
    · subst heq
      have h1 := hT (Pi.single i1 1)
      have hR : (∑ i : Fin 9, algebraMap K E (a i) *
          (Pi.single (M := fun _ : Fin 9 => E) i1 (1 : E) i) ^ 2) = algebraMap K E (a i1) := by
        rw [Finset.sum_eq_single i1]
        · simp
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hi; exact absurd (Finset.mem_univ i1) hi
      rw [hR] at h1
      rw [if_pos rfl]
      simpa only [M, sq] using h1
    · rw [if_neg heq]
      have hadd := hT (Pi.single i1 1 + Pi.single i2 1)
      have h1 := hT (Pi.single i1 1)
      have h2 := hT (Pi.single i2 1)
      have hL : (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then u l else 1) * (M s i1 + M s i2) ^ 2) -
          (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then u l else 1) * (M s i1) ^ 2) -
          (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then u l else 1) * (M s i2) ^ 2) =
          2 * ∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then u l else 1) * (M s i1 * M s i2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      have hR : (c * ∑ i : Fin 9, algebraMap K E (a i) * ((Pi.single (M := fun _ : Fin 9 => E) i1 (1 : E) +
            Pi.single (M := fun _ : Fin 9 => E) i2 (1 : E)) i) ^ 2) -
          (c * ∑ i : Fin 9, algebraMap K E (a i) * (Pi.single (M := fun _ : Fin 9 => E) i1 (1 : E) i) ^ 2) -
          (c * ∑ i : Fin 9, algebraMap K E (a i) * (Pi.single (M := fun _ : Fin 9 => E) i2 (1 : E) i) ^ 2) = 0 := by
        rw [← mul_sub, ← mul_sub]
        have hzero : (∑ i : Fin 9, algebraMap K E (a i) * ((Pi.single (M := fun _ : Fin 9 => E) i1 (1 : E) +
              Pi.single (M := fun _ : Fin 9 => E) i2 (1 : E)) i) ^ 2) -
            (∑ i : Fin 9, algebraMap K E (a i) * (Pi.single (M := fun _ : Fin 9 => E) i1 (1 : E) i) ^ 2) -
            (∑ i : Fin 9, algebraMap K E (a i) * (Pi.single (M := fun _ : Fin 9 => E) i2 (1 : E) i) ^ 2) = 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases h1i : i = i1
          · subst h1i; simp [Pi.single_eq_of_ne heq]
          · simp [Pi.single_eq_of_ne h1i]
        rw [hzero, mul_zero]
      have hTadd : ∀ s, T (Pi.single i1 1 + Pi.single i2 1) s = M s i1 + M s i2 := fun s => by
        simp [map_add, M]
      simp only [hTadd] at hadd
      have h2mul : (2 : E) * ∑ s : Fin 4 → Bool,
          (∏ l : Fin 4, if s l then u l else 1) * (M s i1 * M s i2) = 0 := by
        rw [← hL, hadd, h1, h2]; exact hR
      exact (mul_eq_zero.mp h2mul).resolve_left (NeZero.ne 2)
  have hgramA : ∀ i1 i2 : Fin 9,
      (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then uA l else 1) * (MA s i1 * MA s i2)) =
        if i1 = i2 then cA * algebraMap K A (a i1) else 0 := by
    intro i1 i2
    apply hj_inj
    have hprod : ∀ s : Fin 4 → Bool,
        j (∏ l : Fin 4, if s l then uA l else 1) = ∏ l : Fin 4, if s l then u l else 1 := fun s => by
      rw [map_prod]
      refine Finset.prod_congr rfl fun l _ => by
        cases s l
        · simp
        · simpa using hj_eq (Sum.inr (Sum.inl l))
    rw [map_sum]
    have hL : (∑ s : Fin 4 → Bool, j ((∏ l : Fin 4, if s l then uA l else 1) * (MA s i1 * MA s i2))) =
        ∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then u l else 1) * (M s i1 * M s i2) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, map_mul, hprod s]
      have h1 : j (MA s i1) = M s i1 := hj_eq (Sum.inr (Sum.inr (s, i1)))
      have h2 : j (MA s i2) = M s i2 := hj_eq (Sum.inr (Sum.inr (s, i2)))
      rw [h1, h2]
    rw [hL, hgramE i1 i2]
    split_ifs
    · rw [map_mul, hj_eq (Sum.inl ()), AlgHom.commutes]
    · simp
  have hgramK : ∀ i1 i2 : Fin 9,
      (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then ev (uA l) else 1) *
          (ev (MA s i1) * ev (MA s i2))) =
        if i1 = i2 then ev cA * a i1 else 0 := by
    intro i1 i2
    have h := congrArg ev (hgramA i1 i2)
    have hprod : ∀ s : Fin 4 → Bool,
        ev (∏ l : Fin 4, if s l then uA l else 1) = ∏ l : Fin 4, if s l then ev (uA l) else 1 := fun s => by
      rw [map_prod]
      refine Finset.prod_congr rfl fun l _ => by cases s l <;> simp
    rw [map_sum] at h
    have hL : (∑ s : Fin 4 → Bool, ev ((∏ l : Fin 4, if s l then uA l else 1) * (MA s i1 * MA s i2))) =
        ∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then ev (uA l) else 1) *
          (ev (MA s i1) * ev (MA s i2)) := by
      refine Finset.sum_congr rfl fun s _ => by rw [map_mul, map_mul, hprod s]
    rw [hL] at h
    split_ifs at h ⊢
    · simpa [map_mul] using h
    · simpa using h
  let TK : (Fin 9 → K) →ₗ[K] ((Fin 4 → Bool) → K) :=
    { toFun := fun x s => ∑ i : Fin 9, ev (MA s i) * x i
      map_add' := fun x y => by ext s; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext s; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  apply hnp (ev cA) hc_ev (fun l => ev (uA l)) hu_ev TK
  intro x
  have hexp : (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then ev (uA l) else 1) * (TK x s) ^ 2) =
      ∑ i1 : Fin 9, ∑ i2 : Fin 9,
        (∑ s : Fin 4 → Bool, (∏ l : Fin 4, if s l then ev (uA l) else 1) *
          (ev (MA s i1) * ev (MA s i2))) * (x i1 * x i2) := by
    have hterm : ∀ s : Fin 4 → Bool,
        (∏ l : Fin 4, if s l then ev (uA l) else 1) * (TK x s) ^ 2 =
          ∑ i1 : Fin 9, ∑ i2 : Fin 9,
            (∏ l : Fin 4, if s l then ev (uA l) else 1) * (ev (MA s i1) * ev (MA s i2)) *
              (x i1 * x i2) := fun s => by
      rw [sq]
      change (∏ l : Fin 4, if s l then ev (uA l) else 1) *
        ((∑ i : Fin 9, ev (MA s i) * x i) * (∑ i : Fin 9, ev (MA s i) * x i)) = _
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 _ => by ring
    simp only [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [Finset.sum_mul]
  rw [hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i1 _ => ?_
  rw [Finset.sum_eq_single i1]
  · rw [hgramK i1 i1, if_pos rfl]; ring
  · intro i2 _ h21; rw [hgramK i1 i2, if_neg (Ne.symm h21), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i1) hi

-- Section 5: Quadric chart functoriality and generic 9-subform isotropy

lemma exists_quadMap {F G : Type*} [Field F] [Field G] [Algebra F G]
    (b : Fin 10 → F) :
    let RF := MvPolynomial (Fin 8) F
    let LF := FractionRing RF
    let δF : LF := -(algebraMap F LF (b (Fin.castSucc (Fin.last 8))))⁻¹ *
      (algebraMap F LF (b (Fin.last 9)) +
        ∑ k : Fin 8, algebraMap F LF (b k.castSucc.castSucc) *
          (algebraMap RF LF (MvPolynomial.X k)) ^ 2)
    let RG := MvPolynomial (Fin 8) G
    let LG := FractionRing RG
    let δG : LG := -(algebraMap G LG (algebraMap F G (b (Fin.castSucc (Fin.last 8)))))⁻¹ *
      (algebraMap G LG (algebraMap F G (b (Fin.last 9))) +
        ∑ k : Fin 8, algebraMap G LG (algebraMap F G (b k.castSucc.castSucc)) *
          (algebraMap RG LG (MvPolynomial.X k)) ^ 2)
    ∃ f : QuadraticAlgebra LF δF 0 →+* QuadraticAlgebra LG δG 0,
      Function.Injective f ∧
      ∀ c : F, f (algebraMap F (QuadraticAlgebra LF δF 0) c) =
        algebraMap G (QuadraticAlgebra LG δG 0) (algebraMap F G c) := by
  intro RF LF δF RG LG δG
  have hmap_inj : Function.Injective (MvPolynomial.map (σ := Fin 8) (algebraMap F G)) :=
    MvPolynomial.map_injective _ (algebraMap F G).injective
  let r : LF →+* LG := IsFractionRing.map (j := MvPolynomial.map (σ := Fin 8) (algebraMap F G)) hmap_inj
  have hr_map : ∀ p : RF, r (algebraMap RF LF p) = algebraMap RG LG (MvPolynomial.map (algebraMap F G) p) :=
    fun p => IsLocalization.map_eq (M := nonZeroDivisors RF) (T := nonZeroDivisors RG)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hmap_inj) p
  have hr_F : ∀ c : F, r (algebraMap F LF c) = algebraMap G LG (algebraMap F G c) := fun c => by
    have h1 : algebraMap F LF c = algebraMap RF LF (MvPolynomial.C c) := by
      rw [IsScalarTower.algebraMap_apply F RF LF]; rfl
    rw [h1, hr_map, MvPolynomial.map_C]
    rw [IsScalarTower.algebraMap_apply G RG LG]; rfl
  have hr_δ : r δF = δG := by
    dsimp only [δF, δG]
    rw [map_mul, map_neg, map_inv₀, map_add, map_sum, hr_F, hr_F]
    congr 2
    refine Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, hr_F, hr_map, MvPolynomial.map_X]
  let f : QuadraticAlgebra LF δF 0 →+* QuadraticAlgebra LG δG 0 :=
    { toFun := fun q => ⟨r q.re, r q.im⟩
      map_one' := by
        apply QuadraticAlgebra.ext
        · change r 1 = 1; exact map_one r
        · change r 0 = 0; exact map_zero r
      map_mul' := fun q1 q2 => by
        apply QuadraticAlgebra.ext
        · change r (q1 * q2).re = (⟨r q1.re, r q1.im⟩ * ⟨r q2.re, r q2.im⟩ : QuadraticAlgebra LG δG 0).re
          simp [QuadraticAlgebra.re_mul, hr_δ]
        · change r (q1 * q2).im = (⟨r q1.re, r q1.im⟩ * ⟨r q2.re, r q2.im⟩ : QuadraticAlgebra LG δG 0).im
          simp [QuadraticAlgebra.im_mul]
      map_zero' := by
        apply QuadraticAlgebra.ext
        · change r 0 = 0; exact map_zero r
        · change r 0 = 0; exact map_zero r
      map_add' := fun q1 q2 => by apply QuadraticAlgebra.ext <;> simp }
  refine ⟨f, ?_, fun c => ?_⟩
  · intro q1 q2 h
    apply QuadraticAlgebra.ext
    · exact r.injective (congrArg QuadraticAlgebra.re h)
    · exact r.injective (congrArg QuadraticAlgebra.im h)
  · apply QuadraticAlgebra.ext
    · change r (algebraMap F LF c) = algebraMap G LG (algebraMap F G c)
      exact hr_F c
    · change r 0 = 0
      simp

lemma quadric_nine_isotropic {E : Type*} [Field E] (w : Fin 9 → E) (hw : ∀ i, w i ≠ 0) :
    let Rw := MvPolynomial (Fin 7) E
    let Lw := FractionRing Rw
    let δw : Lw := -(algebraMap E Lw (w 7))⁻¹ *
      (algebraMap E Lw (w 8) +
        ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
          (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
    let Qw := QuadraticAlgebra Lw δw 0
    ∃ v : Fin 9 → Qw, v ≠ 0 ∧ (∑ i : Fin 9, algebraMap E Qw (w i) * v i ^ 2) = 0 := by
  intro Rw Lw δw Qw
  let v : Fin 9 → Qw :=
    Fin.snoc (Fin.snoc (fun k : Fin 7 => algebraMap Lw Qw (algebraMap Rw Lw (MvPolynomial.X k)))
      QuadraticAlgebra.omega : Fin 8 → Qw) 1
  refine ⟨v, ?_, ?_⟩
  · intro h0
    have h8 := congrFun h0 (Fin.last 8)
    rw [Pi.zero_apply] at h8
    have hv8 : v (Fin.last 8) = 1 := Fin.snoc_last _ _
    rw [hv8] at h8
    exact one_ne_zero h8
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [v, Fin.snoc_castSucc, Fin.snoc_last, one_pow, mul_one]
    have hω_sq : (QuadraticAlgebra.omega : Qw) ^ 2 = algebraMap Lw Qw δw := by
      apply QuadraticAlgebra.ext
      · dsimp only [Qw]
        simp [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re]
      · dsimp only [Qw]
        simp [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_im]
    rw [hω_sq]
    have hw7 : algebraMap E Lw (w 7) ≠ 0 :=
      (map_ne_zero_iff (algebraMap E Lw) (algebraMap E Lw).injective).mpr (hw 7)
    have hLw : (∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
          (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) +
        algebraMap E Lw (w 7) * δw + algebraMap E Lw (w 8) = 0 := by
      dsimp only [δw]
      have hmul : algebraMap E Lw (w 7) * (-(algebraMap E Lw (w 7))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hw7]
      calc (∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
              (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) +
            algebraMap E Lw (w 7) * (-(algebraMap E Lw (w 7))⁻¹ *
              (algebraMap E Lw (w 8) +
                ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
                  (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)) +
            algebraMap E Lw (w 8)
          = (algebraMap E Lw (w 8) + ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
              (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) +
            (algebraMap E Lw (w 7) * (-(algebraMap E Lw (w 7))⁻¹)) *
              (algebraMap E Lw (w 8) + ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
                (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2) := by ring
        _ = 0 := by rw [hmul]; ring
    have hELQ : ∀ x : E, algebraMap Lw Qw (algebraMap E Lw x) = algebraMap E Qw x := fun x =>
      (IsScalarTower.algebraMap_apply E Lw Qw x).symm
    have h7 : (Fin.last 7).castSucc = (7 : Fin 9) := rfl
    have h8 : Fin.last 8 = (8 : Fin 9) := rfl
    rw [h7, h8]
    have hQ := congrArg (algebraMap Lw Qw) hLw
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero, hELQ] using hQ

lemma isotropic_of_hyperplane_isometry {F E G : Type*} [Field F] [Field E] [Field G]
    [NeZero (2 : E)] [Algebra F E] [Algebra E G] [Algebra F G]
    (hFG : ∀ x : F, algebraMap F G x = algebraMap E G (algebraMap F E x))
    (b : Fin 10 → F) (c : E) (w : Fin 9 → E)
    (T : (Fin 10 → E) ≃ₗ[E] (Fin 10 → E))
    (hT : ∀ x : Fin 10 → E, (∑ j, algebraMap F E (b j) * (T x j) ^ 2) =
      c * (x 0) ^ 2 + ∑ i : Fin 9, w i * (x i.succ) ^ 2)
    (v : Fin 9 → G) (hv_ne : v ≠ 0) (hv_sum : (∑ i : Fin 9, algebraMap E G (w i) * v i ^ 2) = 0) :
    ∃ y : Fin 10 → G, y ≠ 0 ∧ (∑ j : Fin 10, algebraMap F G (b j) * y j ^ 2) = 0 := by
  let M : Fin 10 → Fin 10 → E := fun j k => T (Pi.single k 1) j
  let u0 : Fin 10 → G := Fin.cons 0 v
  let y : Fin 10 → G := fun j => ∑ k : Fin 10, algebraMap E G (M j k) * u0 k
  have hcoeff : ∀ k1 k2 : Fin 10,
      (∑ j : Fin 10, algebraMap F E (b j) * (M j k1 * M j k2)) =
        if k1 = k2 then (if hk : k1 = 0 then c else w (k1.pred hk)) else 0 := by
    intro k1 k2
    by_cases heq : k1 = k2
    · subst heq
      rw [if_pos rfl]
      have h1 := hT (Pi.single k1 1)
      have hL : (∑ j : Fin 10, algebraMap F E (b j) * (T (Pi.single k1 1) j) ^ 2) =
          ∑ j : Fin 10, algebraMap F E (b j) * (M j k1 * M j k1) := by
        refine Finset.sum_congr rfl fun j _ => by rw [sq]
      rw [hL] at h1
      by_cases hk : k1 = 0
      · subst hk
        rw [dif_pos rfl]
        have hsum0 : (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) 0 (1 : E) i.succ) ^ 2) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp
        simpa [hsum0] using h1
      · rw [dif_neg hk]
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk
        have h0 : Pi.single (M := fun _ : Fin 10 => E) i.succ (1 : E) 0 = 0 :=
          Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _
        rw [h0, zero_pow (by decide), mul_zero, zero_add, Finset.sum_eq_single i] at h1
        · simpa using h1
        · intro j _ hji
          rw [Pi.single_eq_of_ne (fun h => hji (Fin.succ_inj.mp h)), zero_pow (by decide), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [if_neg heq]
      have hadd := hT (Pi.single k1 1 + Pi.single k2 1)
      have h1 := hT (Pi.single k1 1)
      have h2 := hT (Pi.single k2 1)
      have hTadd : ∀ j, T (Pi.single k1 1 + Pi.single k2 1) j = M j k1 + M j k2 := fun j => by
        simp [map_add, M]
      simp only [hTadd] at hadd
      have hL : (∑ j : Fin 10, algebraMap F E (b j) * (M j k1 + M j k2) ^ 2) -
          (∑ j : Fin 10, algebraMap F E (b j) * (M j k1) ^ 2) -
          (∑ j : Fin 10, algebraMap F E (b j) * (M j k2) ^ 2) =
          2 * ∑ j : Fin 10, algebraMap F E (b j) * (M j k1 * M j k2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hR : (c * ((Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) +
              Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E)) 0) ^ 2 +
            ∑ i : Fin 9, w i * ((Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) +
              Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E)) i.succ) ^ 2) -
          (c * (Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) 0) ^ 2 +
            ∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) i.succ) ^ 2) -
          (c * (Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E) 0) ^ 2 +
            ∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E) i.succ) ^ 2) = 0 := by
        have h0 : Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) 0 *
            Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E) 0 = 0 := by
          by_cases h10 : k1 = 0
          · subst h10; rw [Pi.single_eq_of_ne heq, mul_zero]
          · rw [Pi.single_eq_of_ne (Ne.symm h10), zero_mul]
        have hi : ∀ i : Fin 9, Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) i.succ *
            Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E) i.succ = 0 := fun i => by
          by_cases h1i : k1 = i.succ
          · subst h1i; rw [Pi.single_eq_of_ne heq, mul_zero]
          · rw [Pi.single_eq_of_ne (Ne.symm h1i), zero_mul]
        have hsum0 : (∑ i : Fin 9, w i * ((Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) i.succ +
              Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E) i.succ) ^ 2)) -
            (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k1 (1 : E) i.succ) ^ 2) -
            (∑ i : Fin 9, w i * (Pi.single (M := fun _ : Fin 10 => E) k2 (1 : E) i.succ) ^ 2) = 0 := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_eq_zero fun i _ => by linear_combination 2 * w i * hi i
        simp only [Pi.add_apply]
        linear_combination 2 * c * h0 + hsum0
      have h2mul : (2 : E) * ∑ j : Fin 10, algebraMap F E (b j) * (M j k1 * M j k2) = 0 := by
        rw [← hL, hadd, h1, h2]; exact hR
      exact (mul_eq_zero.mp h2mul).resolve_left (NeZero.ne 2)
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    let N : Fin 10 → Fin 10 → E := fun k j => T.symm (Pi.single j 1) k
    have hNM : ∀ k r : Fin 10, (∑ j : Fin 10, N k j * M j r) = if k = r then 1 else 0 := fun k r => by
      have h1 : T.symm (T (Pi.single (M := fun _ : Fin 10 => E) r (1 : E))) k =
          Pi.single (M := fun _ : Fin 10 => E) r (1 : E) k := by simp
      have h2 : T (Pi.single (M := fun _ : Fin 10 => E) r (1 : E)) =
          ∑ j : Fin 10, M j r • Pi.single (M := fun _ : Fin 10 => E) j (1 : E) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply, M]
      rw [h2, map_sum] at h1
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h1
      simpa [Pi.single_apply, eq_comm, N, mul_comm] using h1
    apply hv_ne
    funext i
    have h0 : (∑ j : Fin 10, algebraMap E G (N i.succ j) * y j) = 0 := by simp [hy0]
    have h0' : (∑ k : Fin 10, algebraMap E G (∑ j : Fin 10, N i.succ j * M j k) * u0 k) = 0 := by
      have hrw : (∑ k : Fin 10, algebraMap E G (∑ j : Fin 10, N i.succ j * M j k) * u0 k) =
          ∑ j : Fin 10, algebraMap E G (N i.succ j) * y j := by
        simp only [map_sum, Finset.sum_mul, map_mul, y, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      rw [hrw, h0]
    rw [Finset.sum_eq_single i.succ] at h0'
    · simpa [hNM i.succ i.succ, u0] using h0'
    · intro k _ hk; rw [hNM i.succ k, if_neg (Ne.symm hk), map_zero, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i.succ) hi
  · have hexp : (∑ j : Fin 10, algebraMap F G (b j) * (y j) ^ 2) =
        ∑ k1 : Fin 10, ∑ k2 : Fin 10,
          algebraMap E G (∑ j : Fin 10, algebraMap F E (b j) * (M j k1 * M j k2)) *
            (u0 k1 * u0 k2) := by
      have hL : ∀ j : Fin 10, algebraMap F G (b j) * (y j) ^ 2 =
          ∑ k1 : Fin 10, ∑ k2 : Fin 10,
            algebraMap E G (algebraMap F E (b j) * (M j k1 * M j k2)) * (u0 k1 * u0 k2) := fun j => by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => by rw [map_mul, map_mul, hFG]; ring
      simp only [hL]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k2 _ => by rw [map_sum, Finset.sum_mul]
    rw [hexp]
    have hdiag : ∀ k1 : Fin 10,
        (∑ k2 : Fin 10, algebraMap E G (∑ j : Fin 10, algebraMap F E (b j) * (M j k1 * M j k2)) *
          (u0 k1 * u0 k2)) =
          (if hk : k1 = 0 then algebraMap E G c else algebraMap E G (w (k1.pred hk))) *
            (u0 k1) ^ 2 := fun k1 => by
      rw [Finset.sum_eq_single k1]
      · rw [hcoeff k1 k1, if_pos rfl, sq]; split_ifs <;> rfl
      · intro k2 _ h21; rw [hcoeff k1 k2, if_neg (Ne.symm h21), map_zero, zero_mul]
      · intro hk; exact absurd (Finset.mem_univ k1) hk
    simp only [hdiag]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceDIte, Fin.succ_ne_zero, Fin.pred_succ, u0, Fin.cons_zero, Fin.cons_succ,
      zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
    exact hv_sum

lemma transfer_from_isotropic_extension (F G : Type) [Field F] [NeZero (2 : F)]
    [Field G] [Algebra F G] [Infinite G] (a : Fin 9 → F) (b : Fin 10 → F)
    (hb_ne : ∀ j, b j ≠ 0)
    (haG_aniso : ∀ x : Fin 9 → G, (∑ j, algebraMap F G (a j) * x j ^ 2) = 0 → x = 0)
    (haG_npn : ∀ (c : G), c ≠ 0 → ∀ (u : Fin 4 → G), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → G) →ₗ[G] ((Fin 4 → Bool) → G)),
        ¬ ∀ x : Fin 9 → G,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, algebraMap F G (a i) * x i ^ 2)
    (hb_iso_G : ∃ y : Fin 10 → G, y ≠ 0 ∧ (∑ j, algebraMap F G (b j) * y j ^ 2) = 0) :
    let R := MvPolynomial (Fin 8) F
    let L := FractionRing R
    let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last 8))))⁻¹ *
      (algebraMap F L (b (Fin.last 9)) +
        ∑ k : Fin 8, algebraMap F L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    (∀ x : Fin 9 → Q, (∑ j, algebraMap F Q (a j) * x j ^ 2) = 0 → x = 0) ∧
    (∀ (c : Q), c ≠ 0 → ∀ (u : Fin 4 → Q), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → Q) →ₗ[Q] ((Fin 4 → Bool) → Q)),
        ¬ ∀ x : Fin 9 → Q,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, algebraMap F Q (a i) * x i ^ 2) := by
  intro R L δ Q
  have _ : NeZero (2 : G) := ⟨by
    have h2 := (algebraMap F G).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h2⟩
  have hbG_ne : ∀ j : Fin 10, algebraMap F G (b j) ≠ 0 := fun j =>
    (map_ne_zero_iff (algebraMap F G) (algebraMap F G).injective).mpr (hb_ne j)
  obtain ⟨p, hp_ne, hp_sum⟩ := exists_isotropic_all_coordinates
    (fun j => algebraMap F G (b j)) hbG_ne hb_iso_G
  obtain ⟨f, hf_inj, hf_F⟩ := exists_quadMap (F := F) (G := G) b
  obtain ⟨Φ, hΦ_inj, hΦ_G⟩ := exists_quadric_to_ratFunc (fun j => algebraMap F G (b j)) hbG_ne p hp_ne hp_sum
  let g : Q →+* FractionRing (MvPolynomial (Fin 8) G) := Φ.comp f
  have hg_inj : Function.Injective g := hΦ_inj.comp hf_inj
  have hg_F : ∀ x : F, g (algebraMap F Q x) =
      algebraMap G (FractionRing (MvPolynomial (Fin 8) G)) (algebraMap F G x) := fun x => by
    change Φ (f (algebraMap F Q x)) = _
    rw [hf_F x, hΦ_G]
  have _ : NeZero (2 : L) := ⟨by
    have h2 := (algebraMap F L).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h2⟩
  have _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨not_isSquare_quadric_radicand (n := 7) b hb_ne⟩
  have _ : NeZero (2 : Q) := ⟨by
    have h2 := (algebraMap F Q).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h2⟩
  constructor
  · intro x hx
    have haniso_LG := anisotropic_fractionRing_mvPolynomial 8 (fun j => algebraMap F G (a j)) haG_aniso
    have hx' : (∑ j : Fin 9, algebraMap G (FractionRing (MvPolynomial (Fin 8) G))
        (algebraMap F G (a j)) * (g (x j)) ^ 2) = 0 := by
      have h := congrArg g hx
      simpa only [map_sum, map_mul, map_pow, map_zero, hg_F] using h
    have h0 := haniso_LG (fun j => g (x j)) hx'
    funext j
    exact hg_inj (by simpa using congrFun h0 j)
  · intro cQ hcQ uQ huQ TQ hTQ
    obtain ⟨c', u', T', hc', hu', hT'⟩ := pfisterNeighbor_of_ringHom g
      (fun j => algebraMap F Q (a j)) cQ hcQ uQ huQ TQ hTQ
    have hnp_LG := noPfisterNeighbor_fractionRing_mvPolynomial (J := Fin 8)
      (fun j => algebraMap F G (a j)) haG_npn
    apply hnp_LG c' hc' u' hu' T'
    intro x
    simpa only [hg_F] using hT' x

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1.H3 := by
  intro hH1 hH2 hH3 hH4
  intro F _ _ a _ha_ne ha_aniso ha_ae ha_npn b hb_aniso
  let E := FractionRing (MvPolynomial (Fin 9) F)
  have _ : NeZero (2 : E) := ⟨by
    have h2 := (algebraMap F E).injective.ne (NeZero.ne (2 : F))
    simpa only [map_ofNat, map_zero] using h2⟩
  obtain ⟨haE_aniso, haE_ae, haE_npn⟩ := hH1 F a ha_aniso ha_ae ha_npn
  obtain ⟨c, w, T, hw_aniso, hT, hw_notI4⟩ := hH2 F a ha_aniso ha_ae b hb_aniso
  have hw_ne : ∀ i : Fin 9, w i ≠ 0 := fun i h0 => by
    have h := hw_aniso (Pi.single i 1) (by
      rw [Finset.sum_eq_single i]
      · simp [h0]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    have h1 := congrFun h i; simp at h1
  let Rw := MvPolynomial (Fin 7) E
  let Lw := FractionRing Rw
  let δw : Lw := -(algebraMap E Lw (w 7))⁻¹ *
    (algebraMap E Lw (w 8) +
      ∑ k : Fin 7, algebraMap E Lw (w k.castSucc.castSucc) *
        (algebraMap Rw Lw (MvPolynomial.X k)) ^ 2)
  let Qw := QuadraticAlgebra Lw δw 0
  have _ : NeZero (2 : Lw) := ⟨by
    have h2 := (algebraMap E Lw).injective.ne (NeZero.ne (2 : E))
    simpa only [map_ofNat, map_zero] using h2⟩
  have _ : Fact (∀ r : Lw, r ^ 2 ≠ δw + 0 * r) := ⟨not_isSquare_quadric_radicand (n := 6) w hw_ne⟩
  let _ : Algebra F Qw := ((algebraMap E Qw).comp (algebraMap F E)).toAlgebra
  have hFQw : ∀ x : F, algebraMap F Qw x = algebraMap E Qw (algebraMap F E x) := fun _ => rfl
  have _ : Infinite Qw := by
    have hinj : Function.Injective (fun n : ℕ =>
        algebraMap Lw Qw (algebraMap Rw Lw (MvPolynomial.X (0 : Fin 7) ^ n))) := by
      intro m n h
      have h1 : (MvPolynomial.X (0 : Fin 7) : Rw) ^ m = MvPolynomial.X 0 ^ n :=
        IsFractionRing.injective Rw Lw ((algebraMap Lw Qw).injective h)
      have hdeg := congrArg MvPolynomial.totalDegree h1
      simpa [MvPolynomial.totalDegree_X_pow] using hdeg
    exact Infinite.of_injective _ hinj
  have haQw_aniso : ∀ x : Fin 9 → Qw, (∑ j, algebraMap F Qw (a j) * x j ^ 2) = 0 → x = 0 :=
    hH3 E (fun j => algebraMap F E (a j)) haE_aniso haE_ae haE_npn w hw_aniso hw_notI4
  have haQw_npn : ∀ (c : Qw), c ≠ 0 → ∀ (u : Fin 4 → Qw), (∀ j : Fin 4, u j ≠ 0) →
      ∀ (T : (Fin 9 → Qw) →ₗ[Qw] ((Fin 4 → Bool) → Qw)),
        ¬ ∀ x : Fin 9 → Qw,
          (∑ s : Fin 4 → Bool, (∏ j : Fin 4, if s j then u j else 1) * (T x s) ^ 2) =
            c * ∑ i : Fin 9, algebraMap F Qw (a i) * x i ^ 2 :=
    hH4 E (fun j => algebraMap F E (a j)) haE_aniso haE_ae haE_npn w hw_aniso hw_notI4
  have hb_ne : ∀ j : Fin 10, b j ≠ 0 := fun j h0 => by
    have h := hb_aniso (Pi.single j 1) (by
      rw [Finset.sum_eq_single j]
      · simp [h0]
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj)
    have h1 := congrFun h j; simp at h1
  obtain ⟨v, hv_ne, hv_sum⟩ := quadric_nine_isotropic w hw_ne
  have hb_iso_Qw : ∃ y : Fin 10 → Qw, y ≠ 0 ∧ (∑ j, algebraMap F Qw (b j) * y j ^ 2) = 0 :=
    isotropic_of_hyperplane_isometry hFQw b c w T hT v hv_ne hv_sum
  exact transfer_from_isotropic_extension F Qw a b hb_ne haQw_aniso haQw_npn hb_iso_Qw

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2_H2_R1_H3_R1
