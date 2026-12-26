import OMAReductions.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction R2 of the odd branch of Karpenko's theorem on the u-invariant

We eliminate all infinite field towers, Cantor dovetailing, direct limits, orthogonal
diagonalization, countability assumptions in the geometric step, bijective dummy steps,
and higher-order existential predicates from
`OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1.H2`.

We reduce the odd case `n = 2 * d + 1 >= 9` (with `2 ^ r != n + 1` and `2 ^ r != n + 3`)
to two self-contained algebraic statements:
1. `H1`: existence of a countable field `K` of characteristic not `2` carrying a
   nondegenerate anisotropic diagonal `(2 * d + 1)`-form whose even Clifford algebra has
   no zero divisors (maximal Schur index).
2. `H2`: along any finite chain of explicit affine quadric function fields of anisotropic
   diagonal `(2 * d + 2)`-forms starting from a maximal-index diagonal `(2 * d + 1)`-form,
   the initial form remains anisotropic.
-/

namespace OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2

open KaplanskyUInvariant QuadraticForm
open scoped BigOperators

/-- Countable maximal-index diagonal odd-dimensional seed for every admissible odd dimension
`2 * d + 1 >= 9`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → (∀ r : ℕ, 2 ^ r ≠ 2 * d + 2) → (∀ r : ℕ, 2 ^ r ≠ 2 * d + 4) →
    ∃ (K : Type) (_ : Field K) (_ : NeZero (2 : K)) (_ : Countable K)
      (a : Fin (2 * d + 1) → K),
      (∀ i : Fin (2 * d + 1), a i ≠ 0) ∧
      (∀ x : Fin (2 * d + 1) → K, (∑ i : Fin (2 * d + 1), a i * x i ^ 2) = 0 → x = 0) ∧
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares K a))

/-- Finite explicit quadric-tower anisotropy preservation starting from any maximal-index
diagonal `(2 * d + 1)`-form over a field of characteristic not `2`, for every `d >= 4` with
`2 * d + 2` and `2 * d + 4` not powers of `2`. Every step is an explicit affine quadric
function field of an anisotropic diagonal `(2 * d + 2)`-form. -/
def H2 : Prop :=
  ∀ d, 4 ≤ d → (∀ r, 2 ^ r ≠ 2 * d + 2) → (∀ r, 2 ^ r ≠ 2 * d + 4) →
    ∀ (s : ℕ) (K : Fin (s + 1) → Type) [∀ i, Field (K i)] [NeZero (2 : K 0)]
      (f : ∀ t : Fin s, K t.castSucc →+* K t.succ)
      (a : ∀ i, Fin (2 * d + 1) → K i),
      (∀ j, a 0 j ≠ 0) →
      (∀ x : Fin (2 * d + 1) → K 0, (∑ j, a 0 j * x j ^ 2) = 0 → x = 0) →
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (K 0) (a 0))) →
      (∀ (t : Fin s) j, a t.succ j = f t (a t.castSucc j)) →
      (∀ t : Fin s,
        let F := K t.castSucc
        ∃ b : Fin (2 * d + 2) → F,
          (∀ y : Fin (2 * d + 2) → F, (∑ j, b j * y j ^ 2) = 0 → y = 0) ∧
          let R := MvPolynomial (Fin (2 * d)) F
          let L := FractionRing R
          let δ : L := -(algebraMap F L (b (Fin.castSucc (Fin.last (2 * d)))))⁻¹ *
            (algebraMap F L (b (Fin.last (2 * d + 1))) +
              ∑ k : Fin (2 * d), algebraMap F L (b k.castSucc.castSucc) *
                (algebraMap R L (MvPolynomial.X k)) ^ 2)
          let Q := QuadraticAlgebra L δ 0
          ∃ e : K t.succ ≃+* Q, ∀ x : F, e (f t x) = algebraMap F Q x) →
      ∀ x : Fin (2 * d + 1) → K (Fin.last s), (∑ j, a (Fin.last s) j * x j ^ 2) = 0 → x = 0

lemma countable_polynomial (R : Type*) [Semiring R] [Countable R] :
    Countable (Polynomial R) := by
  let g : Polynomial R → List R :=
    fun p => (List.range (p.natDegree + 1)).map (fun k => p.coeff k)
  have hg : Function.Injective g := by
    intro p q h
    have hlen : p.natDegree + 1 = q.natDegree + 1 := by
      have := congrArg List.length h
      simpa [g] using this
    ext k
    by_cases hk : k < p.natDegree + 1
    · have hk' : k < q.natDegree + 1 := by omega
      have hget := congrArg (fun l : List R => l[k]?) h
      simpa [g, hk, hk'] using hget
    · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, hq0]
  exact hg.countable

lemma countable_mvPolynomial_fin : ∀ (n : ℕ) (K : Type*) [CommSemiring K] [Countable K],
    Countable (MvPolynomial (Fin n) K)
  | 0, K, _, _ => (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toEquiv.injective.countable
  | n + 1, K, _, _ => by
      have _ : Countable (MvPolynomial (Fin n) K) := countable_mvPolynomial_fin n K
      have _ : Countable (Polynomial (MvPolynomial (Fin n) K)) :=
        countable_polynomial (MvPolynomial (Fin n) K)
      exact (MvPolynomial.finSuccEquiv K n).toEquiv.injective.countable

lemma countable_fractionRing (R : Type*) [CommRing R] [IsDomain R] [Countable R] :
    Countable (FractionRing R) := by
  let f : R × nonZeroDivisors R → FractionRing R :=
    fun p => IsLocalization.mk' (FractionRing R) p.1 p.2
  have hf : Function.Surjective f := fun z => by
    obtain ⟨p, hp⟩ := IsLocalization.surj (nonZeroDivisors R) z
    refine ⟨p, ?_⟩
    dsimp [f]
    rw [IsLocalization.mk'_eq_iff_eq_mul, hp]
  exact hf.countable

lemma countable_quadraticAlgebra (L : Type*) [CommRing L] [Countable L] (a b : L) :
    Countable (QuadraticAlgebra L a b) := by
  have hinj : Function.Injective (fun x : QuadraticAlgebra L a b => (x.re, x.im)) := by
    intro x y h
    ext
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  exact hinj.countable

lemma anisotropic_coeff_ne_zero {d : ℕ} {K : Type*} [Field K] (b : Fin d → K)
    (hb : ∀ y : Fin d → K, (∑ j : Fin d, b j * y j ^ 2) = 0 → y = 0) :
    ∀ j : Fin d, b j ≠ 0 := by
  classical
  intro j₀ hj₀
  let e0 : Fin d → K := Pi.single j₀ 1
  have hsum : (∑ j : Fin d, b j * (e0 j) ^ 2) = 0 := by
    rw [Finset.sum_eq_single j₀]
    · simp [e0, hj₀]
    · intro j _ hne
      simp [e0, Pi.single_eq_of_ne hne]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h0 := congrFun (hb e0 hsum) j₀
  simp [e0] at h0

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

lemma quadric_radicand_not_sq_gen (m : ℕ) {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin (m + 3) → K) (hb : ∀ j : Fin (m + 3), b j ≠ 0) :
    let R := MvPolynomial (Fin (m + 1)) K
    let L := FractionRing R
    let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K L (b (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    ∀ r : L, r ^ 2 ≠ δ + 0 * r := by
  dsimp only
  set R := MvPolynomial (Fin (m + 1)) K
  set L := FractionRing R
  let idx1 : Fin (m + 3) := Fin.castSucc (Fin.last (m + 1))
  let idx2 : Fin (m + 3) := Fin.last (m + 2)
  intro r hr
  rw [zero_mul, add_zero, ← map_inv₀] at hr
  let P : R := MvPolynomial.C (- (b idx1)⁻¹ * b idx2) +
    ∑ k : Fin (m + 1), MvPolynomial.C (- (b idx1)⁻¹ * b k.castSucc.castSucc) * MvPolynomial.X k ^ 2
  have hP_map : algebraMap R L P = - algebraMap K L (b idx1)⁻¹ *
      (algebraMap K L (b idx2) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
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
  let Rm := MvPolynomial (Fin m) K
  let Em := FractionRing Rm
  have _ : NeZero (2 : Em) := NeZero.nat_of_injective (n := 2) (algebraMap K Em).injective
  let φ : R →+* Polynomial Em :=
    (Polynomial.mapRingHom (algebraMap Rm Em)).comp (MvPolynomial.finSuccEquiv K m).toRingHom
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ (IsFractionRing.injective Rm Em)).comp
      (MvPolynomial.finSuccEquiv K m).injective
  have hq'_ne : φ (q : R) ≠ 0 := fun h => hq_ne (hφ_inj (h.trans (map_zero φ).symm))
  let Pm : Rm := MvPolynomial.C (- (b idx1)⁻¹ * b idx2) +
    ∑ i : Fin m, MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2
  have hPm_ne : Pm ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin m → K)) h0
    simp only [Pm, map_add, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero, Finset.sum_const_zero, add_zero,
      map_zero] at hev
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb idx1))) (hb idx2) hev
  let u : Em := algebraMap Rm Em Pm
  let v : Em := algebraMap K Em (- (b idx1)⁻¹ * b 0)
  have hu : u ≠ 0 := fun h => hPm_ne (IsFractionRing.injective Rm Em (h.trans (map_zero _).symm))
  have hv : v ≠ 0 := fun h =>
    mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hb idx1))) (hb 0)
      ((algebraMap K Em).injective (h.trans (map_zero _).symm))
  have hfin_C : ∀ c : K, (MvPolynomial.finSuccEquiv K m) (MvPolynomial.C c) =
      Polynomial.C (MvPolynomial.C c) := fun c => (MvPolynomial.finSuccEquiv K m).commutes c
  have hfin : (MvPolynomial.finSuccEquiv K m) P =
      Polynomial.C Pm + Polynomial.C (MvPolynomial.C (- (b idx1)⁻¹ * b 0)) * Polynomial.X ^ 2 := by
    have hsplit : P = MvPolynomial.C (- (b idx1)⁻¹ * b idx2) +
        (MvPolynomial.C (- (b idx1)⁻¹ * b 0) * MvPolynomial.X 0 ^ 2 +
          ∑ i : Fin m, MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) := by
      dsimp [P]
      rw [Fin.sum_univ_succ]
      rfl
    rw [hsplit, map_add, map_add, hfin_C (- (b idx1)⁻¹ * b idx2),
      _root_.map_mul (MvPolynomial.finSuccEquiv K m)
        (MvPolynomial.C (- (b idx1)⁻¹ * b 0)) (MvPolynomial.X 0 ^ 2),
      map_pow, hfin_C (- (b idx1)⁻¹ * b 0), MvPolynomial.finSuccEquiv_X_zero]
    have hsum_m : (MvPolynomial.finSuccEquiv K m)
          (∑ i : Fin m, MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) *
            MvPolynomial.X i.succ ^ 2) =
        Polynomial.C (∑ i : Fin m,
          MvPolynomial.C (- (b idx1)⁻¹ * b i.succ.castSucc.castSucc) * MvPolynomial.X i ^ 2) := by
      rw [map_sum, map_sum Polynomial.C]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hfin_C, MvPolynomial.finSuccEquiv_X_succ, ← Polynomial.C_pow,
        ← Polynomial.C_mul]
    rw [hsum_m]
    dsimp [Pm]
    rw [Polynomial.C_add]
    ring
  have hφP : φ P = Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2 := by
    change Polynomial.map (algebraMap Rm Em) ((MvPolynomial.finSuccEquiv K m) P) = _
    rw [hfin]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X]
    rfl
  have hφ_eq : (φ p) ^ 2 = (Polynomial.C u + Polynomial.C v * Polynomial.X ^ 2) * (φ (q : R)) ^ 2 := by
    have := congrArg φ hpoly_eq
    simpa only [map_pow, map_mul, hφP] using this
  exact poly_not_sq_of_quad hu hv hq'_ne hφ_eq

lemma quadric_isotropic_point_gen (m : ℕ) {K : Type*} [Field K] [NeZero (2 : K)]
    (b : Fin (m + 3) → K) (hb : ∀ j : Fin (m + 3), b j ≠ 0) :
    let R := MvPolynomial (Fin (m + 1)) K
    let L := FractionRing R
    let δ : L := - (algebraMap K L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K L (b (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    ∃ y : Fin (m + 3) → Q, y ≠ 0 ∧ (∑ j : Fin (m + 3), algebraMap K Q (b j) * y j ^ 2) = 0 := by
  dsimp only
  set R := MvPolynomial (Fin (m + 1)) K
  set L := FractionRing R
  let idx1 : Fin (m + 3) := Fin.castSucc (Fin.last (m + 1))
  let idx2 : Fin (m + 3) := Fin.last (m + 2)
  set δ : L := - (algebraMap K L (b idx1))⁻¹ *
      (algebraMap K L (b idx2) +
        ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  let y : Fin (m + 3) → Q := fun j =>
    if hm : j.val < m + 1 then
      algebraMap L Q (algebraMap R L (MvPolynomial.X ⟨j.val, hm⟩))
    else if j.val = m + 1 then
      QuadraticAlgebra.omega
    else
      1
  have hy1 : y idx1 = QuadraticAlgebra.omega := by
    dsimp [y, idx1]
    rw [dif_neg (Nat.lt_irrefl (m + 1)), if_pos rfl]
  have hy2 : y idx2 = 1 := by
    dsimp [y, idx2]
    rw [dif_neg (by omega), if_neg (by omega)]
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    exact one_ne_zero (hy2.symm.trans (congrFun hy0 idx2))
  · have hsum_split : (∑ j : Fin (m + 3), algebraMap K Q (b j) * y j ^ 2) =
        (∑ k : Fin (m + 1), algebraMap K Q (b k.castSucc.castSucc) * y k.castSucc.castSucc ^ 2) +
          algebraMap K Q (b idx1) * y idx1 ^ 2 + algebraMap K Q (b idx2) * y idx2 ^ 2 := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [hsum_split]
    have hyk : ∀ k : Fin (m + 1), y k.castSucc.castSucc =
        algebraMap L Q (algebraMap R L (MvPolynomial.X k)) := by
      intro k
      dsimp [y]
      rw [if_pos k.isLt]
    have homega_sq : (QuadraticAlgebra.omega : Q) ^ 2 = algebraMap L Q δ := by
      simpa [sq] using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := δ) (b := (0 : L)))
    have halg : ∀ c : K, algebraMap K Q c = algebraMap L Q (algebraMap K L c) := fun _ => rfl
    simp only [hy1, hy2, hyk, homega_sq, one_pow, mul_one, halg]
    have hpull :
        (∑ k : Fin (m + 1), algebraMap L Q (algebraMap K L (b k.castSucc.castSucc)) *
            algebraMap L Q (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap L Q (algebraMap K L (b idx1)) * algebraMap L Q δ +
          algebraMap L Q (algebraMap K L (b idx2)) =
        algebraMap L Q
          ((∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2) +
            algebraMap K L (b idx1) * δ + algebraMap K L (b idx2)) := by
      simp only [map_add, map_sum, map_mul, map_pow]
    rw [hpull]
    have hb1_ne : algebraMap K L (b idx1) ≠ 0 :=
      fun h => hb idx1 ((algebraMap K L).injective (h.trans (map_zero _).symm))
    have hinner :
        (∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2) +
          algebraMap K L (b idx1) * δ + algebraMap K L (b idx2) = 0 := by
      dsimp [δ]
      have hmul : algebraMap K L (b idx1) * (- (algebraMap K L (b idx1))⁻¹) = -1 := by
        rw [mul_neg, mul_inv_cancel₀ hb1_ne]
      linear_combination
        ((algebraMap K L (b idx2) +
          ∑ k : Fin (m + 1), algebraMap K L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)) * hmul
    rw [hinner, map_zero]

lemma quadric_ringEquiv_of_ringEquiv {m : ℕ} {K₁ K₂ : Type} [Field K₁] [Field K₂]
    (φ : K₁ ≃+* K₂) (b₁ : Fin (m + 3) → K₁) (b₂ : Fin (m + 3) → K₂)
    (hb : ∀ j : Fin (m + 3), b₂ j = φ (b₁ j)) :
    let R₁ := MvPolynomial (Fin (m + 1)) K₁
    let L₁ := FractionRing R₁
    let δ₁ : L₁ := - (algebraMap K₁ L₁ (b₁ (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K₁ L₁ (b₁ (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K₁ L₁ (b₁ k.castSucc.castSucc) *
          (algebraMap R₁ L₁ (MvPolynomial.X k)) ^ 2)
    let Q₁ := QuadraticAlgebra L₁ δ₁ 0
    let R₂ := MvPolynomial (Fin (m + 1)) K₂
    let L₂ := FractionRing R₂
    let δ₂ : L₂ := - (algebraMap K₂ L₂ (b₂ (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K₂ L₂ (b₂ (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K₂ L₂ (b₂ k.castSucc.castSucc) *
          (algebraMap R₂ L₂ (MvPolynomial.X k)) ^ 2)
    let Q₂ := QuadraticAlgebra L₂ δ₂ 0
    ∃ e : Q₂ ≃+* Q₁, ∀ x : K₁, e (algebraMap K₂ Q₂ (φ x)) = algebraMap K₁ Q₁ x := by
  dsimp only
  set R₁ := MvPolynomial (Fin (m + 1)) K₁
  set L₁ := FractionRing R₁
  set δ₁ : L₁ := - (algebraMap K₁ L₁ (b₁ (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K₁ L₁ (b₁ (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K₁ L₁ (b₁ k.castSucc.castSucc) *
          (algebraMap R₁ L₁ (MvPolynomial.X k)) ^ 2)
  set Q₁ := QuadraticAlgebra L₁ δ₁ 0
  set R₂ := MvPolynomial (Fin (m + 1)) K₂
  set L₂ := FractionRing R₂
  set δ₂ : L₂ := - (algebraMap K₂ L₂ (b₂ (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap K₂ L₂ (b₂ (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap K₂ L₂ (b₂ k.castSucc.castSucc) *
          (algebraMap R₂ L₂ (MvPolynomial.X k)) ^ 2)
  set Q₂ := QuadraticAlgebra L₂ δ₂ 0
  let eR : R₂ ≃+* R₁ := MvPolynomial.mapEquiv (Fin (m + 1)) φ.symm
  let eL : L₂ ≃+* L₁ := IsFractionRing.ringEquivOfRingEquiv eR
  have heL_base : ∀ c : K₂, eL (algebraMap K₂ L₂ c) = algebraMap K₁ L₁ (φ.symm c) := by
    intro c
    change eL (algebraMap R₂ L₂ (MvPolynomial.C c)) = algebraMap R₁ L₁ (MvPolynomial.C (φ.symm c))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    exact MvPolynomial.map_C φ.symm.toRingHom c
  have heL_X : ∀ k : Fin (m + 1),
      eL (algebraMap R₂ L₂ (MvPolynomial.X k)) = algebraMap R₁ L₁ (MvPolynomial.X k) := by
    intro k
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    congr 1
    exact MvPolynomial.map_X φ.symm.toRingHom k
  have hδ : eL δ₂ = δ₁ := by
    dsimp [δ₂, δ₁]
    rw [map_mul, map_neg, map_inv₀, map_add, map_sum, heL_base, heL_base, hb, hb,
      RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, heL_base, heL_X, hb, RingEquiv.symm_apply_apply]
  let eQ : Q₂ ≃+* Q₁ :=
    { toFun := fun z => ⟨eL z.re, eL z.im⟩
      invFun := fun z => ⟨eL.symm z.re, eL.symm z.im⟩
      left_inv := fun z => by
        apply QuadraticAlgebra.ext <;> simp
      right_inv := fun z => by
        apply QuadraticAlgebra.ext <;> simp
      map_mul' := fun z w => by
        apply QuadraticAlgebra.ext
        · simp only [Q₁, Q₂, QuadraticAlgebra.re_mul, map_add, map_mul, hδ]
        · simp only [Q₁, Q₂, QuadraticAlgebra.im_mul, zero_mul, add_zero, map_add, map_mul]
      map_add' := fun z w => by
        apply QuadraticAlgebra.ext
        · simp only [Q₁, Q₂, QuadraticAlgebra.re_add, map_add]
        · simp only [Q₁, Q₂, QuadraticAlgebra.im_add, map_add] }
  refine ⟨eQ, fun x => ?_⟩
  apply QuadraticAlgebra.ext
  · change eL (algebraMap K₂ L₂ (φ x)) = algebraMap K₁ L₁ x
    rw [heL_base, RingEquiv.symm_apply_apply]
  · change eL 0 = 0
    exact map_zero eL

lemma not_mem_anisotropicDims_of_ge {F : Type} [Field F] [NeZero (2 : F)] {k n : ℕ}
    (split : ∀ w : Fin k → F, ∃ v : Fin k → F, v ≠ 0 ∧ (∑ i, w i * v i ^ 2) = 0)
    (hn : k ≤ n) : n ∉ anisotropicDims F := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hn
  rintro hmem
  obtain ⟨Q, hQ⟩ := mem_anisotropicDims_iff.mp hmem
  have := invertibleOfNonzero (two_ne_zero : (2 : F) ≠ 0)
  obtain ⟨w, ⟨e⟩⟩ := Q.equivalent_weightedSumSquares
  have hW : (QuadraticMap.weightedSumSquares F w).Anisotropic := by
    intro v hv
    have h0 : Q (e.symm v) = 0 := by
      rw [← e.map_app (e.symm v)]
      simpa using hv
    simpa using hQ _ h0
  have hm : Module.finrank F (Fin (k + s) → F) = k + s := by simp
  generalize Module.finrank F (Fin (k + s) → F) = N at w hW hm
  subst N
  obtain ⟨v, hne, hz⟩ := split (fun i => w (i.castAdd s))
  let u : Fin (k + s) → F := Fin.append v (fun _ : Fin s => 0)
  have hu : QuadraticMap.weightedSumSquares F w u = 0 := by
    simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Fin.sum_univ_add,
      u, Fin.append_left, Fin.append_right, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, ← _root_.sq] using hz
  have zero := hW u hu
  apply hne
  funext i
  simpa [u] using congr_fun zero (i.castAdd s)

lemma isGreatest_anisotropicDims_of_forms {d : ℕ} (F : Type) [Field F] [NeZero (2 : F)]
    (a : Fin d → F)
    (ha : ∀ x : Fin d → F, (∑ i : Fin d, a i * x i ^ 2) = 0 → x = 0)
    (hb : ∀ b : Fin (d + 1) → F, ∃ y : Fin (d + 1) → F, y ≠ 0 ∧ (∑ j : Fin (d + 1), b j * y j ^ 2) = 0) :
    IsGreatest (anisotropicDims F) d := by
  refine ⟨?_, ?_⟩
  · refine mem_anisotropicDims_iff.mpr ⟨QuadraticMap.weightedSumSquares F a, ?_⟩
    intro x hx
    exact ha x (by simpa only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, ← _root_.sq] using hx)
  · intro s hs
    by_contra hlt
    exact not_mem_anisotropicDims_of_ge hb (by omega : d + 1 ≤ s) hs

lemma exists_trans_maps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n,
      (∀ (m : ℕ) (x : K m), trans m m le_rfl x = x) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (x : K m),
        trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x)) ∧
      (∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
        trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x) := by
  let trans : ∀ (m n : ℕ), m ≤ n → K m →+* K n := fun m =>
    Nat.rec
      (fun h => by
        have hm : m = 0 := Nat.eq_zero_of_le_zero h
        subst hm
        exact RingHom.id (K 0))
      (fun n ih h =>
        if hlt : m ≤ n then (step n).comp (ih hlt)
        else by
          have hm : m = n + 1 := by omega
          subst hm
          exact RingHom.id (K (n + 1)))
  have trans_self : ∀ (m : ℕ) (x : K m), trans m m le_rfl x = x := by
    intro m x
    cases m with
    | zero => rfl
    | succ n =>
      dsimp only [trans]
      split_ifs with hlt
      · exact absurd hlt (Nat.not_succ_le_self n)
      · rfl
  have trans_succ : ∀ {m n : ℕ} (h : m ≤ n) (x : K m),
      trans m (n + 1) (Nat.le_succ_of_le h) x = step n (trans m n h x) := by
    intro m n h x
    dsimp only [trans]
    split_ifs
    rfl
  have trans_comp : ∀ {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) (x : K l),
      trans m n h₂ (trans l m h₁ x) = trans l n (le_trans h₁ h₂) x := by
    intro l m n
    induction n with
    | zero =>
      intro h₁ h₂ x
      obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h₂
      obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h₁
      rfl
    | succ n ih =>
      intro h₁ h₂ x
      by_cases hmn : m ≤ n
      · have hln : l ≤ n := le_trans h₁ hmn
        rw [trans_succ hmn, trans_succ hln, ih h₁ hmn x]
      · have hm : m = n + 1 := by omega
        subst hm
        exact trans_self (n + 1) (trans l (n + 1) h₁ x)
  exact ⟨trans, trans_self, trans_succ, trans_comp⟩

lemma exists_direct_limit_of_steps (K : ℕ → Type) [∀ n, Field (K n)]
    (step : ∀ n, K n →+* K (n + 1)) :
    ∃ (F : Type) (_ : Field F) (emb : ∀ n, K n →+* F),
      (∀ n (x : K n), emb (n + 1) (step n x) = emb n x) ∧
      (∀ (d : ℕ) (v : Fin d → F), ∃ (N : ℕ) (w : Fin d → K N), ∀ i : Fin d, v i = emb N (w i)) := by
  obtain ⟨trans, trans_self, trans_succ, trans_comp⟩ := exists_trans_maps K step
  let _ : DirectedSystem K (fun i j h => trans i j h) :=
    { map_self := fun i x => trans_self i x
      map_map := fun i j k hij hjk x => trans_comp hij hjk x }
  let F : Type := DirectLimit K trans
  let emb : ∀ n, K n →+* F := fun n => DirectLimit.Ring.of K trans n
  refine ⟨F, inferInstance, emb, ?_, ?_⟩
  · intro n x
    have h1 : emb (n + 1) (trans n (n + 1) (Nat.le_succ n) x) = emb n x :=
      DirectLimit.Ring.of_f (G := K) (f := trans) (Nat.le_succ n) x
    rwa [trans_succ le_rfl x, trans_self n x] at h1
  · intro d v
    choose j w hw using fun r : Fin d => DirectLimit.exists_eq_mk trans (v r)
    let N : ℕ := Finset.univ.sup j
    refine ⟨N, fun r => trans (j r) N (Finset.le_sup (Finset.mem_univ r)) (w r), ?_⟩
    intro r
    symm
    change DirectLimit.Ring.of K trans N _ = v r
    rw [DirectLimit.Ring.of_f]
    exact (hw r).symm

lemma extend_quadric_chain {m : ℕ}
    {s : ℕ} (Kc : Fin (s + 1) → Type) (hFc : ∀ i, Field (Kc i))
    [h2c : NeZero (2 : Kc 0)]
    (fc : ∀ t : Fin s, Kc t.castSucc →+* Kc t.succ)
    (ac : ∀ i : Fin (s + 1), Fin (m + 2) → Kc i)
    (hac0_nz : ∀ j : Fin (m + 2), ac 0 j ≠ 0)
    (hac0_an : ∀ x : Fin (m + 2) → Kc 0, (∑ j, ac 0 j * x j ^ 2) = 0 → x = 0)
    (hac0_cl : NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (Kc 0) (ac 0))))
    (hac_step : ∀ (t : Fin s) (j : Fin (m + 2)), ac t.succ j = fc t (ac t.castSucc j))
    (hquad : ∀ t : Fin s,
      ∃ (b : Fin (m + 3) → Kc t.castSucc),
        (∀ y : Fin (m + 3) → Kc t.castSucc,
          (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0) ∧
        let R := MvPolynomial (Fin (m + 1)) (Kc t.castSucc)
        let L := FractionRing R
        let δ : L := - (algebraMap (Kc t.castSucc) L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
          (algebraMap (Kc t.castSucc) L (b (Fin.last (m + 2))) +
            ∑ k : Fin (m + 1), algebraMap (Kc t.castSucc) L (b k.castSucc.castSucc) *
              (algebraMap R L (MvPolynomial.X k)) ^ 2)
        let Q := QuadraticAlgebra L δ 0
        ∃ e : Kc t.succ ≃+* Q, ∀ x : Kc t.castSucc, e (fc t x) = algebraMap (Kc t.castSucc) Q x)
    {Kt : Type} [hFt : Field Kt] [NeZero (2 : Kt)]
    (φ : Kc (Fin.last s) ≃+* Kt)
    (b : Fin (m + 3) → Kt)
    (hb_an : ∀ y : Fin (m + 3) → Kt, (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0) :
    let R := MvPolynomial (Fin (m + 1)) Kt
    let L := FractionRing R
    let δ : L := - (algebraMap Kt L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap Kt L (b (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap Kt L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
    let Q := QuadraticAlgebra L δ 0
    haveI : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
      ⟨quadric_radicand_not_sq_gen m b (anisotropic_coeff_ne_zero b hb_an)⟩
    ∃ (Kc' : Fin (s + 2) → Type) (hFc' : ∀ i, Field (Kc' i))
      (h2c' : NeZero (2 : Kc' 0))
      (fc' : ∀ t : Fin (s + 1), Kc' t.castSucc →+* Kc' t.succ)
      (ac' : ∀ i : Fin (s + 2), Fin (m + 2) → Kc' i)
      (φlast : Kc' (Fin.last (s + 1)) ≃+* Q),
      (∀ j : Fin (m + 2), ac' 0 j ≠ 0) ∧
      (∀ x : Fin (m + 2) → Kc' 0, (∑ j, ac' 0 j * x j ^ 2) = 0 → x = 0) ∧
      NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (Kc' 0) (ac' 0))) ∧
      (∀ (t : Fin (s + 1)) (j : Fin (m + 2)), ac' t.succ j = fc' t (ac' t.castSucc j)) ∧
      (∀ t : Fin (s + 1),
        ∃ (b' : Fin (m + 3) → Kc' t.castSucc),
          (∀ y : Fin (m + 3) → Kc' t.castSucc,
            (∑ j : Fin (m + 3), b' j * y j ^ 2) = 0 → y = 0) ∧
          let R' := MvPolynomial (Fin (m + 1)) (Kc' t.castSucc)
          let L' := FractionRing R'
          let δ' : L' := - (algebraMap (Kc' t.castSucc) L' (b' (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
            (algebraMap (Kc' t.castSucc) L' (b' (Fin.last (m + 2))) +
              ∑ k : Fin (m + 1), algebraMap (Kc' t.castSucc) L' (b' k.castSucc.castSucc) *
                (algebraMap R' L' (MvPolynomial.X k)) ^ 2)
          let Q' := QuadraticAlgebra L' δ' 0
          ∃ e : Kc' t.succ ≃+* Q',
            ∀ x : Kc' t.castSucc, e (fc' t x) = algebraMap (Kc' t.castSucc) Q' x) ∧
      (∀ j, φlast (ac' (Fin.last (s + 1)) j) = algebraMap Kt Q (φ (ac (Fin.last s) j))) := by
  dsimp only
  set R := MvPolynomial (Fin (m + 1)) Kt
  set L := FractionRing R
  set δ : L := - (algebraMap Kt L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
      (algebraMap Kt L (b (Fin.last (m + 2))) +
        ∑ k : Fin (m + 1), algebraMap Kt L (b k.castSucc.castSucc) *
          (algebraMap R L (MvPolynomial.X k)) ^ 2)
  set Q := QuadraticAlgebra L δ 0
  have _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) :=
    ⟨quadric_radicand_not_sq_gen m b (anisotropic_coeff_ne_zero b hb_an)⟩
  let hFQ : Field Q := inferInstance
  let _ : ∀ i, Field (Kc i) := hFc
  have hex_ext : ∃ (Kc' : Fin (s + 2) → Type) (hFc' : ∀ i, Field (Kc' i)),
      let _ : ∀ i, Field (Kc' i) := hFc'
      ∃ (_ : NeZero (2 : Kc' 0))
        (eqCS : ∀ i : Fin (s + 1), Kc' i.castSucc ≃+* Kc i)
        (eqLast : Kc' (Fin.last (s + 1)) ≃+* Q),
        ∀ a0 : Fin (m + 2) → Kc' 0, (∀ j, eqCS 0 (a0 j) = ac 0 j) →
          (∀ j, a0 j ≠ 0) ∧
          (∀ x : Fin (m + 2) → Kc' 0, (∑ j, a0 j * x j ^ 2) = 0 → x = 0) ∧
          NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (Kc' 0) a0)) := by
    let pair : Fin (s + 2) → Σ T : Type, Field T := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨Kc 0, hFc 0⟩
      | ⟨k + 1, _⟩ =>
        if h : k < s then ⟨Kc ⟨k + 1, Nat.succ_lt_succ h⟩, hFc ⟨k + 1, Nat.succ_lt_succ h⟩⟩
        else ⟨Q, hFQ⟩
    let Kc' : Fin (s + 2) → Type := fun i => (pair i).1
    let hFc' : ∀ i, Field (Kc' i) := fun i => (pair i).2
    let _ : ∀ i, Field (Kc' i) := hFc'
    have hpair_cs : ∀ i : Fin (s + 1), pair i.castSucc = ⟨Kc i, hFc i⟩ := by
      intro ⟨v, hv⟩
      cases v with
      | zero => rfl
      | succ k =>
        have hk : k < s := Nat.lt_of_succ_lt_succ hv
        change (if h : k < s then _ else _) = _
        rw [dif_pos hk]
    have hpair_last : pair (Fin.last (s + 1)) = ⟨Q, hFQ⟩ := by
      change (if h : s < s then _ else _) = _
      rw [dif_neg (Nat.lt_irrefl s)]
    let ringEquivOfEq : ∀ {p q : Σ T : Type, Field T}, p = q →
        @RingEquiv p.1 q.1 p.2.toMul q.2.toMul p.2.toAdd q.2.toAdd :=
      fun {p _} h => match h with | rfl => @RingEquiv.refl p.1 p.2.toMul p.2.toAdd
    let eqCS : ∀ i : Fin (s + 1), Kc' i.castSucc ≃+* Kc i :=
      fun i => ringEquivOfEq (hpair_cs i)
    let eqLast : Kc' (Fin.last (s + 1)) ≃+* Q :=
      ringEquivOfEq hpair_last
    refine ⟨Kc', hFc', h2c, eqCS, eqLast, fun a0 ha0 => ?_⟩
    have ha0_eq : (a0 : Fin (m + 2) → Kc 0) = ac 0 := funext ha0
    exact ⟨ha0_eq.symm ▸ hac0_nz, ha0_eq.symm ▸ hac0_an, ha0_eq.symm ▸ hac0_cl⟩
  obtain ⟨Kc', hFc', h2c', eqCS, eqLast, hbase0⟩ := hex_ext
  let _ : ∀ i, Field (Kc' i) := hFc'
  let fc' : ∀ t : Fin (s + 1), Kc' t.castSucc →+* Kc' t.succ := fun t =>
    if h : t.val < s then
      let u : Fin s := ⟨t.val, h⟩
      have hu_c : t.castSucc = u.castSucc.castSucc := Fin.ext rfl
      have hu_s : t.succ = u.succ.castSucc := Fin.ext rfl
      let e1 : Kc' t.castSucc ≃+* Kc u.castSucc := hu_c ▸ eqCS u.castSucc
      let e2 : Kc' t.succ ≃+* Kc u.succ := hu_s ▸ eqCS u.succ
      e2.symm.toRingHom.comp ((fc u).comp e1.toRingHom)
    else
      have ht : t = Fin.last s := Fin.ext (by simp [Fin.val_last]; omega)
      have ht_c : t.castSucc = (Fin.last s).castSucc := by rw [ht]
      have ht_s : t.succ = Fin.last (s + 1) := by rw [ht]; exact Fin.ext rfl
      let e1 : Kc' t.castSucc ≃+* Kc (Fin.last s) := ht_c ▸ eqCS (Fin.last s)
      let e2 : Kc' t.succ ≃+* Q := ht_s ▸ eqLast
      e2.symm.toRingHom.comp ((algebraMap Kt Q).comp (φ.toRingHom.comp e1.toRingHom))
  let ac' : ∀ i : Fin (s + 2), Fin (m + 2) → Kc' i := fun i =>
    if h : i.val < s + 1 then
      let u : Fin (s + 1) := ⟨i.val, h⟩
      have hu : i = u.castSucc := Fin.ext rfl
      fun j => (hu ▸ (eqCS u).symm) (ac u j)
    else
      have hi : i = Fin.last (s + 1) := Fin.ext (by simp [Fin.val_last]; omega)
      fun j => (hi ▸ eqLast.symm) (algebraMap Kt Q (φ (ac (Fin.last s) j)))
  have hac'_castSucc : ∀ (u : Fin (s + 1)) (j : Fin (m + 2)),
      eqCS u (ac' u.castSucc j) = ac u j := by
    intro u j
    dsimp only [ac']
    rw [dif_pos (by simp [u.isLt])]
    exact (eqCS u).apply_symm_apply (ac u j)
  have hac'_last : ∀ j : Fin (m + 2),
      eqLast (ac' (Fin.last (s + 1)) j) = algebraMap Kt Q (φ (ac (Fin.last s) j)) := by
    intro j
    dsimp only [ac']
    rw [dif_neg (by simp)]
    exact eqLast.apply_symm_apply _
  obtain ⟨hac0'_nz, hac0'_an, hac0'_cl⟩ := hbase0 (ac' 0) (fun j => hac'_castSucc 0 j)
  refine ⟨Kc', hFc', h2c', fc', ac', eqLast, hac0'_nz, hac0'_an, hac0'_cl, ?_, ?_, hac'_last⟩
  · intro t j
    by_cases ht : t.val < s
    · let u : Fin s := ⟨t.val, ht⟩
      have hu_c : t.castSucc = u.castSucc.castSucc := Fin.ext rfl
      have hu_s : t.succ = u.succ.castSucc := Fin.ext rfl
      apply (hu_s ▸ eqCS u.succ).injective
      have h1 : (hu_s ▸ eqCS u.succ) (ac' t.succ j) = ac u.succ j := by
        cases hu_s
        exact hac'_castSucc u.succ j
      have h2 : (hu_c ▸ eqCS u.castSucc) (ac' t.castSucc j) = ac u.castSucc j := by
        cases hu_c
        exact hac'_castSucc u.castSucc j
      rw [h1]
      dsimp only [fc']
      rw [dif_pos ht]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      have h3 : (hu_s ▸ eqCS u.succ) ((hu_s ▸ eqCS u.succ).symm (fc u ((hu_c ▸ eqCS u.castSucc) (ac' t.castSucc j)))) =
          fc u ((hu_c ▸ eqCS u.castSucc) (ac' t.castSucc j)) := RingEquiv.apply_symm_apply _ _
      rw [h3, h2, hac_step u j]
    · have ht_eq : t = Fin.last s := Fin.ext (by simp [Fin.val_last]; omega)
      subst ht_eq
      apply eqLast.injective
      have h1 : eqLast (ac' (Fin.last s).succ j) =
          algebraMap Kt Q (φ (ac (Fin.last s) j)) := hac'_last j
      rw [h1]
      dsimp only [fc']
      rw [dif_neg (by simp)]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingEquiv.apply_symm_apply, hac'_castSucc]
  · intro t
    by_cases ht : t.val < s
    · let u : Fin s := ⟨t.val, ht⟩
      have hu_c : t.castSucc = u.castSucc.castSucc := Fin.ext rfl
      have hu_s : t.succ = u.succ.castSucc := Fin.ext rfl
      obtain ⟨bu, hbu_an, eu, heu⟩ := hquad u
      let e1 : Kc' t.castSucc ≃+* Kc u.castSucc := hu_c ▸ eqCS u.castSucc
      let e2 : Kc' t.succ ≃+* Kc u.succ := hu_s ▸ eqCS u.succ
      let b' : Fin (m + 3) → Kc' t.castSucc := fun j => e1.symm (bu j)
      have hb'_an : ∀ y : Fin (m + 3) → Kc' t.castSucc,
          (∑ j : Fin (m + 3), b' j * y j ^ 2) = 0 → y = 0 := by
        intro y hy
        have hmap : (∑ j : Fin (m + 3), bu j * (e1 (y j)) ^ 2) = 0 := by
          have := congrArg e1 hy
          simp only [map_sum, map_mul, map_pow, map_zero, b', RingEquiv.apply_symm_apply] at this
          exact this
        have h0 := hbu_an (fun j => e1 (y j)) hmap
        funext j
        exact e1.injective ((congrFun h0 j).trans (map_zero e1).symm)
      obtain ⟨eQ, heQ⟩ := quadric_ringEquiv_of_ringEquiv (m := m) e1 b' bu
        (fun j => (e1.apply_symm_apply (bu j)).symm)
      refine ⟨b', hb'_an, (e2.trans eu).trans eQ, fun x => ?_⟩
      change eQ (eu (e2 (fc' t x))) = _
      have hfc_eq : e2 (fc' t x) = fc u (e1 x) := by
        dsimp only [fc']
        rw [dif_pos ht]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply, e1, e2, u]
      rw [hfc_eq, heu (e1 x), heQ x]
    · have ht_eq : t = Fin.last s := Fin.ext (by simp [Fin.val_last]; omega)
      subst ht_eq
      let e1 : Kc' (Fin.last s).castSucc ≃+* Kt := (eqCS (Fin.last s)).trans φ
      let b' : Fin (m + 3) → Kc' (Fin.last s).castSucc := fun j => e1.symm (b j)
      have hb'_an : ∀ y : Fin (m + 3) → Kc' (Fin.last s).castSucc,
          (∑ j : Fin (m + 3), b' j * y j ^ 2) = 0 → y = 0 := by
        intro y hy
        have hmap : (∑ j : Fin (m + 3), b j * (e1 (y j)) ^ 2) = 0 := by
          have := congrArg e1 hy
          simp only [map_sum, map_mul, map_pow, map_zero, b', RingEquiv.apply_symm_apply] at this
          exact this
        have h0 := hb_an (fun j => e1 (y j)) hmap
        funext j
        exact e1.injective ((congrFun h0 j).trans (map_zero e1).symm)
      obtain ⟨eQ, heQ⟩ := quadric_ringEquiv_of_ringEquiv (m := m) e1 b' b
        (fun j => (e1.apply_symm_apply (b j)).symm)
      refine ⟨b', hb'_an, eqLast.trans eQ, fun x => ?_⟩
      change eQ (eqLast (fc' (Fin.last s) x)) = _
      have hfc_eq : eqLast (fc' (Fin.last s) x) = algebraMap Kt Q (e1 x) := by
        dsimp only [fc']
        rw [dif_neg (by simp)]
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.apply_symm_apply, e1, RingEquiv.trans_apply]
      exact (congrArg eQ hfc_eq).trans (heQ x)

theorem main : H1 → H2 →
    OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1.H2 := by
  intro hH1 hH2 n hodd h9 hn1 hn3
  classical
  rcases hodd with ⟨d, rfl⟩
  have hd4 : 4 ≤ d := by omega
  have h2d2 : ∀ r : ℕ, 2 ^ r ≠ 2 * d + 2 := fun r hr => hn1 r (by omega)
  have h2d4 : ∀ r : ℕ, 2 ^ r ≠ 2 * d + 4 := fun r hr => hn3 r (by omega)
  obtain ⟨K₀, hF₀, h2₀, hC₀, a₀, ha₀_nz, ha₀_an, ha₀_cl⟩ := hH1 d hd4 h2d2 h2d4
  let _ : Field K₀ := hF₀
  have _ : NeZero (2 : K₀) := h2₀
  have _ : Countable K₀ := hC₀
  obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  subst hd'
  set m : ℕ := 2 * d' + 1
  have hm_eq1 : m + 1 = 2 * (d' + 1) := by dsimp [m]; omega
  have hm_eq2 : m + 2 = 2 * (d' + 1) + 1 := by dsimp [m]; omega
  have hm_eq3 : m + 3 = 2 * (d' + 1) + 2 := by dsimp [m]; omega
  let Reachable : ∀ (Kt : Type) [Field Kt], (Fin (m + 2) → Kt) → Prop :=
    fun Kt _ at_ =>
      ∃ (s : ℕ) (Kc : Fin (s + 1) → Type) (_ : ∀ i, Field (Kc i))
        (_ : NeZero (2 : Kc 0))
        (fc : ∀ t : Fin s, Kc t.castSucc →+* Kc t.succ)
        (ac : ∀ i : Fin (s + 1), Fin (m + 2) → Kc i)
        (φ : Kc (Fin.last s) ≃+* Kt),
        (∀ j, ac 0 j ≠ 0) ∧
        (∀ x : Fin (m + 2) → Kc 0, (∑ j, ac 0 j * x j ^ 2) = 0 → x = 0) ∧
        NoZeroDivisors (CliffordAlgebra.even (QuadraticMap.weightedSumSquares (Kc 0) (ac 0))) ∧
        (∀ (t : Fin s) (j : Fin (m + 2)), ac t.succ j = fc t (ac t.castSucc j)) ∧
        (∀ t : Fin s,
          ∃ (b : Fin (m + 3) → Kc t.castSucc),
            (∀ y : Fin (m + 3) → Kc t.castSucc,
              (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0) ∧
            let R := MvPolynomial (Fin (m + 1)) (Kc t.castSucc)
            let L := FractionRing R
            let δ : L := - (algebraMap (Kc t.castSucc) L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
              (algebraMap (Kc t.castSucc) L (b (Fin.last (m + 2))) +
                ∑ k : Fin (m + 1), algebraMap (Kc t.castSucc) L (b k.castSucc.castSucc) *
                  (algebraMap R L (MvPolynomial.X k)) ^ 2)
            let Q := QuadraticAlgebra L δ 0
            ∃ e : Kc t.succ ≃+* Q,
              ∀ x : Kc t.castSucc, e (fc t x) = algebraMap (Kc t.castSucc) Q x) ∧
        (∀ j, φ (ac (Fin.last s) j) = at_ j)
  have hReach_aniso : ∀ (Kt : Type) [Field Kt] (at_ : Fin (m + 2) → Kt),
      Reachable Kt at_ →
      ∀ x : Fin (m + 2) → Kt, (∑ j : Fin (m + 2), at_ j * x j ^ 2) = 0 → x = 0 := by
    intro Kt _ at_ hR x hx
    rcases hR with ⟨s, Kc, hFc, h2c, fc, ac, φ, hac0_nz, hac0_an, hac0_cl, hac_step, hquad, hφ⟩
    let _ : ∀ i, Field (Kc i) := hFc
    have _ : NeZero (2 : Kc 0) := h2c
    have hKc_an : ∀ y : Fin (m + 2) → Kc (Fin.last s),
        (∑ j : Fin (m + 2), ac (Fin.last s) j * y j ^ 2) = 0 → y = 0 :=
      hH2 (d' + 1) hd4 h2d2 h2d4 s Kc fc ac hac0_nz hac0_an hac0_cl hac_step hquad
    have hsum_pre : (∑ j : Fin (m + 2), ac (Fin.last s) j * (φ.symm (x j)) ^ 2) = 0 := by
      apply φ.injective
      simp only [map_sum, map_mul, map_pow, map_zero, hφ, RingEquiv.apply_symm_apply]
      exact hx
    have h0 := hKc_an (fun j => φ.symm (x j)) hsum_pre
    funext j
    exact φ.symm.injective ((congrFun h0 j).trans (map_zero φ.symm).symm)
  have hReach0 : Reachable K₀ a₀ := by
    refine ⟨0, fun _ => K₀, fun _ => hF₀, h2₀, fun t => Fin.elim0 t, fun _ => a₀,
      RingEquiv.refl K₀, ha₀_nz, ha₀_an, ha₀_cl, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
      fun _ => rfl⟩
  let Stage : Type 1 :=
    Σ (Kt : Type) (hF : Field Kt),
      let _ : Field Kt := hF
      Σ (at_ : Fin (m + 2) → Kt),
        PLift (NeZero (2 : Kt) ∧ Countable Kt ∧ @Reachable Kt hF at_) ×
          (ℕ → ℕ → (Fin (m + 3) → Kt))
  have hex_enum : ∀ (Kt : Type) [Field Kt] [Countable Kt],
      ∃ e : ℕ → (Fin (m + 3) → Kt), Function.Surjective e := by
    intro Kt _ _
    have : Nonempty (Fin (m + 3) → Kt) := ⟨0⟩
    exact exists_surjective_nat (Fin (m + 3) → Kt)
  let enum₀ : ℕ → (Fin (m + 3) → K₀) := Classical.choose (hex_enum K₀)
  have henum₀ : Function.Surjective enum₀ := Classical.choose_spec (hex_enum K₀)
  let base : Stage := ⟨K₀, hF₀, a₀, ⟨⟨h2₀, hC₀, hReach0⟩⟩, fun _ idx => enum₀ idx⟩
  have hadv : ∀ (t : ℕ) (st : Stage),
      let _ : Field st.1 := st.2.1
      ∃ (st' : Stage),
        let _ : Field st'.1 := st'.2.1
        ∃ (f : st.1 →+* st'.1),
          (∀ j : Fin (m + 2), st'.2.2.1 j = f (st.2.2.1 j)) ∧
          (∃ y : Fin (m + 3) → st'.1, y ≠ 0 ∧
            (∑ j : Fin (m + 3),
              f (st.2.2.2.2 (Nat.unpair t).1 (Nat.unpair t).2 j) * y j ^ 2) = 0) ∧
          Function.Surjective (st'.2.2.2.2 (t + 1)) ∧
          (∀ r idx j, r ≠ t + 1 → st'.2.2.2.2 r idx j = f (st.2.2.2.2 r idx j)) := by
    intro t ⟨Kt, hF, at_, ⟨⟨h2, hC, hR⟩⟩, S⟩
    let _ : Field Kt := hF
    have _ : NeZero (2 : Kt) := h2
    have _ : Countable Kt := hC
    let b : Fin (m + 3) → Kt := S (Nat.unpair t).1 (Nat.unpair t).2
    by_cases hb_an : ∀ y : Fin (m + 3) → Kt, (∑ j : Fin (m + 3), b j * y j ^ 2) = 0 → y = 0
    · have hb_nz : ∀ j : Fin (m + 3), b j ≠ 0 := anisotropic_coeff_ne_zero b hb_an
      let R := MvPolynomial (Fin (m + 1)) Kt
      let L := FractionRing R
      let δ : L := - (algebraMap Kt L (b (Fin.castSucc (Fin.last (m + 1)))))⁻¹ *
        (algebraMap Kt L (b (Fin.last (m + 2))) +
          ∑ k : Fin (m + 1), algebraMap Kt L (b k.castSucc.castSucc) *
            (algebraMap R L (MvPolynomial.X k)) ^ 2)
      let Q := QuadraticAlgebra L δ 0
      have _ : Countable R := countable_mvPolynomial_fin (m + 1) Kt
      have _ : Countable L := countable_fractionRing R
      have hCQ : Countable Q := countable_quadraticAlgebra L δ 0
      have _ : Fact (∀ r : L, r ^ 2 ≠ δ + 0 * r) := ⟨quadric_radicand_not_sq_gen m b hb_nz⟩
      let hFQ : Field Q := inferInstance
      let f : Kt →+* Q := algebraMap Kt Q
      have h2Q : NeZero (2 : Q) := NeZero.nat_of_injective (n := 2) f.injective
      have hRQ : @Reachable Q hFQ (fun j => f (at_ j)) := by
        rcases hR with ⟨s, Kc, hFc, h2c, fc, ac, φ, hac0_nz, hac0_an, hac0_cl, hac_step, hquad, hφ⟩
        let _ : ∀ i, Field (Kc i) := hFc
        have _ : NeZero (2 : Kc 0) := h2c
        obtain ⟨Kc', hFc', h2c', fc', ac', φlast, hac0'_nz, hac0'_an, hac0'_cl, hac'_step, hquad', hφlast⟩ :=
          extend_quadric_chain Kc hFc fc ac hac0_nz hac0_an hac0_cl hac_step hquad φ b hb_an
        let _ : ∀ i, Field (Kc' i) := hFc'
        have _ : NeZero (2 : Kc' 0) := h2c'
        refine ⟨s + 1, Kc', hFc', h2c', fc', ac', φlast, hac0'_nz, hac0'_an, hac0'_cl, hac'_step, hquad', ?_⟩
        intro j
        rw [hφlast j, hφ j]
      obtain ⟨e', he'⟩ := hex_enum Q
      let S' : ℕ → ℕ → (Fin (m + 3) → Q) := fun r idx =>
        if r = t + 1 then e' idx else fun j => f (S r idx j)
      let st' : Stage := ⟨Q, hFQ, fun j => f (at_ j), ⟨⟨h2Q, hCQ, hRQ⟩⟩, S'⟩
      refine ⟨st', f, fun _ => rfl, quadric_isotropic_point_gen m b hb_nz, ?_, ?_⟩
      · intro w
        obtain ⟨idx, hidx⟩ := he' w
        exact ⟨idx, by change S' (t + 1) idx = w; simp [S', hidx]⟩
      · intro r idx j hr
        change S' r idx j = f (S r idx j)
        simp [S', hr]
    · push Not at hb_an
      obtain ⟨y, hy_eq, hy_ne⟩ := hb_an
      obtain ⟨e', he'⟩ := hex_enum Kt
      let S' : ℕ → ℕ → (Fin (m + 3) → Kt) := fun r idx =>
        if r = t + 1 then e' idx else S r idx
      let st' : Stage := ⟨Kt, hF, at_, ⟨⟨h2, hC, hR⟩⟩, S'⟩
      refine ⟨st', RingHom.id Kt, fun _ => rfl, ⟨y, hy_ne, hy_eq⟩, ?_, ?_⟩
      · intro w
        obtain ⟨idx, hidx⟩ := he' w
        exact ⟨idx, by change S' (t + 1) idx = w; simp [S', hidx]⟩
      · intro r idx j hr
        change S' r idx j = S r idx j
        simp [S', hr]
  have htower_ex : ∃ (tower : ℕ → Stage),
      Function.Surjective ((tower 0).2.2.2.2 0) ∧
      ∀ t : ℕ,
        let _ : Field (tower t).1 := (tower t).2.1
        let _ : Field (tower (t + 1)).1 := (tower (t + 1)).2.1
        ∃ f : (tower t).1 →+* (tower (t + 1)).1,
          (∀ j : Fin (m + 2), (tower (t + 1)).2.2.1 j = f ((tower t).2.2.1 j)) ∧
          (∃ y : Fin (m + 3) → (tower (t + 1)).1, y ≠ 0 ∧
            (∑ j : Fin (m + 3),
              f ((tower t).2.2.2.2 (Nat.unpair t).1 (Nat.unpair t).2 j) * y j ^ 2) = 0) ∧
          Function.Surjective ((tower (t + 1)).2.2.2.2 (t + 1)) ∧
          (∀ r idx j, r ≠ t + 1 → (tower (t + 1)).2.2.2.2 r idx j =
            f ((tower t).2.2.2.2 r idx j)) :=
    ⟨Nat.rec base fun t st => Classical.choose (hadv t st), henum₀,
      fun t => Classical.choose_spec (hadv t _)⟩
  obtain ⟨tower, hsurj0, hstep_ex⟩ := htower_ex
  let K : ℕ → Type := fun t => (tower t).1
  let hFK : ∀ t, Field (K t) := fun t => (tower t).2.1
  let _ : ∀ t, Field (K t) := hFK
  let step : ∀ t, K t →+* K (t + 1) := fun t => Classical.choose (hstep_ex t)
  have hstep_a : ∀ t (j : Fin (m + 2)), (tower (t + 1)).2.2.1 j = step t ((tower t).2.2.1 j) :=
    fun t => (Classical.choose_spec (hstep_ex t)).1
  have hstep_kill : ∀ t, ∃ y : Fin (m + 3) → K (t + 1), y ≠ 0 ∧
      (∑ j : Fin (m + 3),
        step t ((tower t).2.2.2.2 (Nat.unpair t).1 (Nat.unpair t).2 j) * y j ^ 2) = 0 :=
    fun t => (Classical.choose_spec (hstep_ex t)).2.1
  have hstep_surj : ∀ r : ℕ, Function.Surjective ((tower r).2.2.2.2 r) := by
    intro r
    cases r with
    | zero => exact hsurj0
    | succ t => exact (Classical.choose_spec (hstep_ex t)).2.2.1
  have hstep_S : ∀ t r idx j, r ≠ t + 1 →
      (tower (t + 1)).2.2.2.2 r idx j = step t ((tower t).2.2.2.2 r idx j) :=
    fun t => (Classical.choose_spec (hstep_ex t)).2.2.2
  obtain ⟨F, hFieldF, emb, hemb_step, hlift⟩ := exists_direct_limit_of_steps K step
  let _ : Field F := hFieldF
  have _ : NeZero (2 : K 0) := (tower 0).2.2.2.1.down.1
  have _ : NeZero (2 : F) :=
    NeZero.nat_of_injective (n := 2) (emb 0).injective
  have hemb_a : ∀ t (j : Fin (m + 2)), emb t ((tower t).2.2.1 j) = emb 0 ((tower 0).2.2.1 j) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro j
      rw [hstep_a t j, hemb_step t, ih j]
  have hemb_S : ∀ {r t : ℕ} (h : r ≤ t) (idx : ℕ) (j : Fin (m + 3)),
      emb t ((tower t).2.2.2.2 r idx j) = emb r ((tower r).2.2.2.2 r idx j) := by
    intro r t
    induction t with
    | zero =>
      intro h idx j
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      rfl
    | succ t ih =>
      intro h idx j
      by_cases hrt : r ≤ t
      · have hne : r ≠ t + 1 := by omega
        rw [hstep_S t r idx j hne, hemb_step t, ih hrt idx j]
      · have hr : r = t + 1 := by omega
        subst hr
        rfl
  let aF : Fin (m + 2) → F := fun j => emb 0 ((tower 0).2.2.1 j)
  have haF : ∀ x : Fin (m + 2) → F, (∑ j : Fin (m + 2), aF j * x j ^ 2) = 0 → x = 0 := by
    intro x hx
    obtain ⟨N, w, hw⟩ := hlift (m + 2) x
    have hsumN : (∑ j : Fin (m + 2), (tower N).2.2.1 j * w j ^ 2) = 0 := by
      apply (emb N).injective
      rw [map_sum, map_zero]
      have hterm : ∀ j : Fin (m + 2),
          emb N ((tower N).2.2.1 j * w j ^ 2) = aF j * x j ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_a N j, ← hw j]
      simpa only [hterm] using hx
    have hw0 : w = 0 := hReach_aniso (K N) (tower N).2.2.1 (tower N).2.2.2.1.down.2.2 w hsumN
    funext j
    simp [hw j, hw0]
  have hbF : ∀ w : Fin (m + 3) → F, ∃ y : Fin (m + 3) → F,
      y ≠ 0 ∧ (∑ j : Fin (m + 3), w j * y j ^ 2) = 0 := by
    intro w
    obtain ⟨r, wr, hwr⟩ := hlift (m + 3) w
    obtain ⟨idx, hidx⟩ := hstep_surj r wr
    let k := Nat.pair r idx
    have hunp : Nat.unpair k = (r, idx) := Nat.unpair_pair r idx
    have hrk : r ≤ k := Nat.left_le_pair r idx
    obtain ⟨y, hy_ne, hy_eq⟩ := hstep_kill k
    refine ⟨fun j => emb (k + 1) (y j), ?_, ?_⟩
    · intro hy0
      apply hy_ne
      funext j
      exact (emb (k + 1)).injective (by simpa using congrFun hy0 j)
    · have hmap := congrArg (emb (k + 1)) hy_eq
      rw [map_sum, map_zero] at hmap
      have hterm : ∀ j : Fin (m + 3),
          emb (k + 1) (step k ((tower k).2.2.2.2 (Nat.unpair k).1 (Nat.unpair k).2 j) * y j ^ 2) =
            w j * (emb (k + 1) (y j)) ^ 2 := by
        intro j
        rw [map_mul, map_pow, hemb_step k, hunp, hemb_S hrk idx j]
        have hj : (tower r).2.2.2.2 r idx j = wr j := congrFun hidx j
        rw [hj, ← hwr j]
      simpa only [hterm] using hmap
  exact ⟨F, hFieldF, inferInstance, isGreatest_anisotropicDims_of_forms F aF haF hbF⟩

end OMA.R_KaplanskyUInvariant_u_invariant_values_variants_karpenko_R1_H2_R2
