import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2
import Mathlib

-- Credit: @Rexarrior (OpenResearch | Codex, GPT-6.3 Astra)
-- Prior work: @Rexarrior (OpenResearch | OpenCode, kimi-k3.1-pro), #124777 analysis
-- and diagonal polarization in the codimension-one argument.

/-!
Reduce essentiality over a generated nine-quadric chart to a Gram obstruction
on its concrete quadratic algebra and a separate index theorem. Anisotropy
requires no third geometric input. A nonzero isotropic vector yields an
explicit similarity into eight split planes by subtracting a multiple of the
isotropic equation from the diagonal polynomial.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2_H2_R1

open QuadraticMap (weightedSumSquares)

/-- A scaled Pfister Gram frame on the concrete chart forces similarity
modulo the fourth power over the ground field. -/
def H1 : Prop :=
  let E (F : Type) [Field F] (a : Fin 9 → F) : Prop :=
    (∀ x : Fin 9 → F, (∑ i, a i * x i ^ 2) = 0 → x = 0) ∧
    (∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, a i * x i ^ 2) ∧
    ∀ p q : F, p ≠ 0 → q ≠ 0 → IsEmpty (CliffordAlgebra.even (weightedSumSquares F a) ≃ₐ[F]
      Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))
  let W (F : Type) [Field F] (a d : Fin 9 → F) : Prop :=
    ∃ (c : F) (m r s : ℕ) (u : Fin m → Fin 4 → F) (v : Fin m → F),
      c ≠ 0 ∧ (∀ k j, u k j ≠ 0) ∧ (∀ k, v k ≠ 0) ∧
      ((weightedSumSquares F (Sum.elim d (fun i => -c * a i))).prod
        (weightedSumSquares F (fun p : Fin r × Bool => if p.2 then (1 : F) else -1))).Equivalent
      ((weightedSumSquares F (fun p : Fin m × (Fin 4 → Bool) =>
        v p.1 * ∏ j : Fin 4, if p.2 j then u p.1 j else 1)).prod
        (weightedSumSquares F (fun p : Fin s × Bool => if p.2 then (1 : F) else -1)))
  ∀ (K : Type) [Field K] [NeZero (2 : K)] [Countable K] (a d : Fin 9 → K),
    E K a → (∀ i, d i ≠ 0) →
    let R := MvPolynomial (Fin 7) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (d 8)⁻¹ *
      (algebraMap K L (d 7) + ∑ k : Fin 7, algebraMap K L (d k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∀ c : Q, c ≠ 0 → ∀ u : Fin 4 → Q, (∀ j, u j ≠ 0) →
      ∀ V : Fin 9 → (Fin 4 → Bool) → Q,
        (∀ i k, (∑ s : Fin 4 → Bool,
          (∏ j, if s j then u j else 1) * V i s * V k s) =
          if i = k then c * algebraMap K Q (a i) else 0) → W K a d

/-- Clifford index preservation for this quadratic extension of a rational
function field. No assumption on the Witt class of the chart is needed. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NeZero (2 : K)] (a d : Fin 9 → K),
    (∀ p q : K, p ≠ 0 → q ≠ 0 →
      IsEmpty (CliffordAlgebra.even (weightedSumSquares K a) ≃ₐ[K]
        Matrix (Fin 8) (Fin 8) (QuaternionAlgebra K p 0 q))) →
    (∀ j, d j ≠ 0) →
    let R := MvPolynomial (Fin 7) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (d 8)⁻¹ *
      (algebraMap K L (d 7) + ∑ k : Fin 7, algebraMap K L (d k.castSucc.castSucc) *
        (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∀ (F : Type) [Field F] [Algebra K F] [Algebra L F] [IsScalarTower K L F],
      (Q ≃ₐ[L] F) → ∀ p q : F, p ≠ 0 → q ≠ 0 →
        IsEmpty (CliffordAlgebra.even (weightedSumSquares F (algebraMap K F ∘ a)) ≃ₐ[F]
          Matrix (Fin 8) (Fin 8) (QuaternionAlgebra F p 0 q))

-- Adapted from the ten-dimensional chart (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6c8579ee56d9bb398bcfc5e52273ca97e416faa/reductions/KaplanskyUInvariant.u_invariant_values.variants.nine.R2.lean
lemma poly_not_sq_of_quad {E : Type*} [Field E] [NeZero (2 : E)] {u v : E}
    (hu : u ≠ 0) (hv : v ≠ 0) {p q : Polynomial E} (hq : q ≠ 0) :
    p ^ 2 ≠ (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := by
  classical
  intro heq
  let d := EuclideanDomain.gcd p q
  have hd_ne : d ≠ 0 := fun hd0 => hq (EuclideanDomain.gcd_eq_zero_iff.mp hd0).2
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p q
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p q
  have hcop : IsCoprime p₁ q₁ := by
    refine ⟨EuclideanDomain.gcdA p q, EuclideanDomain.gcdB p q, ?_⟩
    have hbez : d = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
      EuclideanDomain.gcd_eq_gcd_ab p q
    apply mul_left_cancel₀ hd_ne
    calc
      d * (EuclideanDomain.gcdA p q * p₁ + EuclideanDomain.gcdB p q * q₁)
          = (d * p₁) * EuclideanDomain.gcdA p q + (d * q₁) * EuclideanDomain.gcdB p q := by
            simp only [mul_add, mul_comm, mul_left_comm]
      _ = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q := by rw [← hp₁, ← hq₁]
      _ = d * 1 := by rw [← hbez, mul_one]
  have heq₁ : p₁ ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd_ne)
    calc
      d ^ 2 * p₁ ^ 2 = (d * p₁) ^ 2 := (mul_pow d p₁ 2).symm
      _ = p ^ 2 := by rw [← hp₁]
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q ^ 2 := heq
      _ = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (d * q₁) ^ 2 := by rw [hq₁]
      _ = d ^ 2 * ((Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * q₁ ^ 2) := by
            rw [mul_pow, mul_left_comm]
  have hcop2 : IsCoprime (q₁ ^ 2) (p₁ ^ 2) := hcop.symm.pow
  have hdvd : q₁ ^ 2 ∣ p₁ ^ 2 :=
    ⟨Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2, by rw [heq₁, mul_comm]⟩
  have hunit2 : IsUnit (q₁ ^ 2) :=
    isUnit_of_dvd_one (hcop2.dvd_of_dvd_mul_right (by simpa using hdvd))
  have hunit : IsUnit q₁ := isUnit_of_mul_isUnit_left (by rwa [sq] at hunit2)
  obtain ⟨c, hc_unit, hc_eq⟩ := Polynomial.isUnit_iff.mp hunit
  have hc0 : c ≠ 0 := hc_unit.ne_zero
  let r : Polynomial E := Polynomial.C c⁻¹ * p₁
  have hr2 : r ^ 2 = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    dsimp [r]
    rw [mul_pow, heq₁, ← hc_eq, ← Polynomial.C_pow, ← Polynomial.C_pow]
    have hcinv : c⁻¹ ^ 2 * c ^ 2 = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
    rw [mul_comm (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2), ← mul_assoc,
      ← Polynomial.C_mul, hcinv, map_one, one_mul]
  have hdeg_rhs : (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2).natDegree = 2 := by
    apply le_antisymm
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simpa [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] using hv
  have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := by
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at hr2
      have := congrArg (Polynomial.eval 0) hr2
      simp at this
      exact hu this.symm
    rw [sq, Polynomial.natDegree_mul hr0 hr0]
    omega
  have hrdeg : r.natDegree = 1 := by
    rw [hr2, hdeg_rhs] at hdeg_lhs
    omega
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · have hgt : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  have hev0 : r.coeff 0 ^ 2 = u := by
    have h := congrArg (Polynomial.eval 0) hr2
    rw [hr_eq] at h
    simpa using h
  have hev1 : (r.coeff 0 + r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval 1) hr2
    rw [hr_eq] at h
    simpa using h
  have hevm1 : (r.coeff 0 - r.coeff 1) ^ 2 = u + v := by
    have h := congrArg (Polynomial.eval (-1)) hr2
    rw [hr_eq] at h
    simpa [sub_eq_add_neg] using h
  have hprod0 : (2 : E) * ((2 : E) * (r.coeff 0 * r.coeff 1)) = 0 := by
    linear_combination hev1 - hevm1
  have hc0_ne : r.coeff 0 ≠ 0 := fun h => hu (by rw [← hev0, h, zero_pow (by decide)])
  have hc1_zero : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp hprod0 with h20 | h2
    · exact absurd h20 (NeZero.ne (2 : E))
    · rcases mul_eq_zero.mp h2 with h20 | h3
      · exact absurd h20 (NeZero.ne (2 : E))
      · rcases mul_eq_zero.mp h3 with z0 | z1
        · exact absurd z0 hc0_ne
        · exact z1
  rw [hc1_zero, add_zero] at hev1
  exact hv (by linear_combination hev0 - hev1)

lemma quadric_radicand_not_sq {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin 9 → K) (hb : ∀ j : Fin 9, b j ≠ 0) :
    let R := MvPolynomial (Fin 7) K
    let L := FractionRing R
    let δ : L := - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 7) +
        ∑ k : Fin 7, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin 7) K
  set L := FractionRing R
  intro r hr
  rw [zero_mul, add_zero] at hr
  let P : R := MvPolynomial.C (- (b 8)⁻¹ * b 7) +
    ∑ k : Fin 7, MvPolynomial.C (- (b 8)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b 8)⁻¹ *
      (algebraMap K L (b 7) +
        ∑ k : Fin 7, algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2) := by
    have hC : ∀ c : K, algebraMap R L (MvPolynomial.C c) = algebraMap K L c := fun _ => rfl
    simp only [P, map_add, map_sum, map_mul, map_pow, hC, map_neg]
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← hP_map] at hr
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors R) r
  have hq_ne : (q : R) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hpoly_eq : p ^ 2 = P * (q : R) ^ 2 := by
    apply IsFractionRing.injective R L
    rw [map_pow, map_mul, map_pow, ← hpq]
    linear_combination (algebraMap R L (q : R)) ^ 2 * hr
  let R7 := MvPolynomial (Fin 6) K
  let E7 := FractionRing R7
  have _ : NeZero (2 : E7) := NeZero.nat_of_injective (n := 2) (algebraMap K E7).injective
  let φ : R →+* Polynomial E7 :=
    (Polynomial.mapRingHom (algebraMap R7 E7)).comp (MvPolynomial.finSuccEquiv K 6).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective R7 E7)).comp
      (MvPolynomial.finSuccEquiv K 6).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let P7 : R7 := MvPolynomial.C (- (b 8)⁻¹ * b 7) +
    ∑ i : Fin 6, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hP7_ne : P7 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 6 → K)) h0
    simp only [P7, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 7) hev
  let u : E7 := algebraMap R7 E7 P7
  let v : E7 := algebraMap K E7 (- (b 8)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hP7_ne (IsFractionRing.injective R7 E7 (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb 8))) (hb 0)
      ((algebraMap K E7).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K 6) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K 6).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K 6) P =
      Polynomial.C P7 + Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b 8)⁻¹ * b 7) +
        (MvPolynomial.C (- (b 8)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin 6, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b 8)⁻¹ * b 7), _root_.map_mul (MvPolynomial.finSuccEquiv K 6) (MvPolynomial.C (- (b 8)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2), map_pow, hfin_C (- (b 8)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum7 : (MvPolynomial.finSuccEquiv K 6)
          (∑ i : Fin 6, MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin 6,
          MvPolynomial.C (- (b 8)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum7]
    dsimp [P7]
    rw [Polynomial.C_add, add_assoc, add_comm (Polynomial.C (MvPolynomial.C (- (b 8)⁻¹ * b 0)) * _),
      ← add_assoc]
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap R7 E7) ((MvPolynomial.finSuccEquiv K 6) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

/-- For an isotropic nine-form, delete one pivot after subtracting the
isotropic equation multiplied by the square of a linear form. Each of the
eight remaining products is a difference of two squares, up to scale four. -/
lemma anisotropic_of_no_pfister {F : Type} [Field F] [NeZero (2 : F)] (b : Fin 9 → F)
    (h : ∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, b i * x i ^ 2) :
    ∀ x : Fin 9 → F, (∑ i, b i * x i ^ 2) = 0 → x = 0 := by
  classical
  intro v hv
  by_contra hn
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hn
  let e : (Bool × (Fin 3 → Bool)) ≃ (Fin 4 → Bool) :=
    Fin.consEquiv (fun _ : Fin 4 => Bool)
  let f : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivOfCardEq (by simp)
  let u : Fin 4 → F := Fin.cons (-1) (fun _ => 1)
  have hu : ∀ j, u j ≠ 0 := by intro j; cases j using Fin.cases <;> simp [u]
  let P (j : Fin 9) : (Fin 9 → F) →ₗ[F] F := LinearMap.proj j
  let A (j : Fin 9) := P j - (v j / v i) • P i
  let B (j : Fin 9) := b j • (P j + (v j / v i) • P i)
  let G (j : Fin 9) (t : Bool) := if t then A j - B j else A j + B j
  let T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F) :=
    LinearMap.pi (fun s => G (i.succAbove (f (e.symm s).2)) (e.symm s).1)
  apply h (2*2) (mul_ne_zero (NeZero.ne _) (NeZero.ne _)) u hu T
  intro x
  let D (j : Fin 9) := b j * x j ^ 2 - (x i / v i) ^ 2 * (b j * v j ^ 2)
  have hd : (∑ j, D j) = ∑ j, b j * x j ^ 2 := by
    simp only [D, Finset.sum_sub_distrib, ← Finset.mul_sum, hv, mul_zero, sub_zero]
  have hz : D i = 0 := by dsimp [D]; field_simp; ring
  rw [← hd, Fin.sum_univ_succAbove D i, hz, zero_add, Finset.mul_sum]
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, ← Equiv.sum_comp f]
  apply Finset.sum_congr rfl
  intro r _
  have hw (t : Bool) : (∏ j, if e (t,r) j then u j else 1) = if t then (-1 : F) else 1 := by
    rw [Fin.prod_univ_succ]
    simp [e, u]
  simp only [Fintype.sum_bool, hw, T, LinearMap.pi_apply, Equiv.symm_apply_apply, G,
    Bool.false_eq_true, if_true, if_false, A, B, P, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, D]
  ring

/-- Polarize on coordinate vectors to obtain the diagonal Gram system. -/
lemma gram_of_similarity {F J : Type} [Field F] [NeZero (2 : F)] [Fintype J]
    (w : J → F) (a : Fin 9 → F) (c : F) (T : (Fin 9 → F) →ₗ[F] (J → F))
    (h : ∀ x, (∑ s, w s * (T x s) ^ 2) = c * ∑ i, a i * x i ^ 2) (i k : Fin 9) :
    (∑ s, w s * T (Pi.single i 1) s * T (Pi.single k 1) s) =
      if i = k then c * a i else 0 := by
  classical
  have polar {I : Type} [Fintype I] (b x y : I → F) :
      (∑ j, b j * (x + y) j ^ 2) = (∑ j, b j * x j ^ 2) +
        2 * (∑ j, b j * x j * y j) + ∑ j, b j * y j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let p : Fin 9 → Fin 9 → F := fun j => Pi.single j 1
  have hs := h (p i + p k)
  rw [map_add, polar, polar a, h, h] at hs
  have hd : (∑ j, a j * p i j * p k j) = if i = k then a i else 0 := by
    by_cases he : i = k
    · subst k
      simp [p, Pi.single_apply, mul_ite]
    · simp [p, Pi.single_apply, mul_ite, he, Ne.symm he]
  rw [hd, mul_add, mul_add, mul_left_comm c 2, mul_ite, mul_zero] at hs
  exact mul_left_cancel₀ (NeZero.ne (2 : F)) (add_left_cancel (add_right_cancel hs))

theorem main : H1 → H2 → OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2.H2 := by
  intro frame index K _ _ _ a d ha hd hw F _ _ t z ht hz hgen
  let R := MvPolynomial (Fin 7) K
  let L := FractionRing R
  let δ : L := - algebraMap K L (d 8)⁻¹ *
    (algebraMap K L (d 7) + ∑ k : Fin 7, algebraMap K L (d k.castSucc.castSucc) *
      (algebraMap R L (MvPolynomial.X k)) ^ 2)
  let Q := QuadraticAlgebra L δ 0
  let _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨quadric_radicand_not_sq d hd⟩
  let _ : Field Q := inferInstance
  let φ : L →ₐ[K] F := IsFractionRing.liftAlgHom
    (g := MvPolynomial.aeval t) (algebraicIndependent_iff_injective_aeval.mp ht)
  let _ : Algebra L F := φ.toRingHom.toAlgebra
  let _ : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have hX (k : Fin 7) : φ (algebraMap R L (MvPolynomial.X k)) = t k := by
    dsimp only [φ, IsFractionRing.liftAlgHom_apply]
    rw [IsFractionRing.lift_algebraMap]
    exact MvPolynomial.aeval_X t k
  have hroot : z * z = δ • (1 : F) + (0 : L) • z := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
    change z * z = φ δ
    have hinv : φ (-(algebraMap K L ((d 8)⁻¹))) = -(algebraMap K F ((d 8)⁻¹)) :=
      (map_neg φ _).trans (congrArg Neg.neg (φ.commutes _))
    simp only [δ, map_mul, map_add, map_sum, map_pow, hinv, φ.commutes, hX]
    rw [map_inv₀]
    have h8 : algebraMap K F (d 8) ≠ 0 := (map_ne_zero (algebraMap K F)).mpr (hd 8)
    field_simp
    linear_combination hz
  let ψ : Q →ₐ[L] F := QuadraticAlgebra.lift ⟨z, hroot⟩
  have hs : Function.Surjective (ψ.restrictScalars K) := by
    apply AlgHom.fieldRange_eq_top.mp
    apply top_unique
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro y (⟨k, rfl⟩ | hy)
    · exact ⟨algebraMap L Q (algebraMap R L (MvPolynomial.X k)),
        (ψ.commutes _).trans (hX k)⟩
    · have hyz : y = z := hy
      subst y
      refine ⟨QuadraticAlgebra.omega, ?_⟩
      change (0 : L) • (1 : F) + (1 : L) • z = z
      simp
  let e : Q ≃ₐ[L] F := AlgEquiv.ofBijective ψ ⟨ψ.injective, hs⟩
  let g : F ≃ₐ[K] Q := e.symm.restrictScalars K
  let _ : NeZero (2 : F) := NeZero.nat_of_injective (n := 2) (algebraMap K F).injective
  suffices hn : ∀ c : F, c ≠ 0 → ∀ u : Fin 4 → F, (∀ j, u j ≠ 0) →
      ∀ T : (Fin 9 → F) →ₗ[F] ((Fin 4 → Bool) → F),
        ¬ ∀ x, (∑ s : Fin 4 → Bool, (∏ j, if s j then u j else 1) * (T x s) ^ 2) =
          c * ∑ i, (algebraMap K F ∘ a) i * x i ^ 2 from
    ⟨anisotropic_of_no_pfister _ hn, hn, index K a d ha.2.2 hd F e⟩
  intro c hc u hu T hT
  apply hw
  refine frame K a d ha hd (g c) ((map_ne_zero g).mpr hc) (g ∘ u)
    (fun j => (map_ne_zero g).mpr (hu j)) (fun i s => g (T (Pi.single i 1) s)) ?_
  intro i k
  have hp := congrArg g (gram_of_similarity
    (fun s : Fin 4 → Bool => ∏ j, if s j then u j else 1)
    (algebraMap K F ∘ a) c T hT i k)
  simpa only [map_sum, map_mul, map_prod, apply_ite g, map_zero, map_one,
    Function.comp_apply, g.commutes] using hp

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_nine_R1_H2_R2_H2_R1
