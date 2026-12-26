import OMAStatements.S_mo_336729

open OMA.S_mo_336729
open scoped LaurentPolynomial Polynomial

namespace OMA.P336729

variable {K : Type} [Field K]

noncomputable local instance : DecidableEq K[X] := Classical.decEq _

/-- The monomial `t ^ n`. -/
noncomputable abbrev tt (n : ℤ) : K[T;T⁻¹] := LaurentPolynomial.T n

theorem tt_mul (m n : ℤ) : (tt m : K[T;T⁻¹]) * tt n = tt (m + n) := (LaurentPolynomial.T_add m n).symm

theorem tt_zero : (tt 0 : K[T;T⁻¹]) = 1 := LaurentPolynomial.T_zero

theorem pos_X (n : ℕ) : pos K (Polynomial.X ^ n) = tt n := Polynomial.toLaurent_X_pow n

theorem pos_C (r : K) : pos K (Polynomial.C r) = LaurentPolynomial.C r := Polynomial.toLaurent_C r

theorem neg_eq (p : K[X]) : neg K p = LaurentPolynomial.invert (pos K p) := rfl

theorem neg_X (n : ℕ) : neg K (Polynomial.X ^ n) = tt (-n) := by
  rw [neg_eq, pos_X]; exact LaurentPolynomial.invert_T _

theorem neg_C (r : K) : neg K (Polynomial.C r) = LaurentPolynomial.C r := by
  rw [neg_eq, pos_C]; exact LaurentPolynomial.invert_C _

theorem pos_inj : Function.Injective (pos K) := Polynomial.toLaurent_injective

theorem neg_inj : Function.Injective (neg K) := fun p q h => by
  rw [neg_eq, neg_eq] at h
  exact pos_inj (LaurentPolynomial.invert.injective h)

theorem CC (r : K) (h : r ≠ 0) : (LaurentPolynomial.C r : K[T;T⁻¹]) * LaurentPolynomial.C r⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ h, map_one]

/-! ### Isomorphisms -/

theorem iso_symm {G G' : M2 K[T;T⁻¹]} (h : Iso G G') : Iso G' G := by
  obtain ⟨P, Q, ⟨p, rfl⟩, ⟨q, rfl⟩, h⟩ := h
  refine ⟨↑p⁻¹, ↑q⁻¹, p⁻¹.isUnit, q⁻¹.isUnit, ?_⟩
  unfold IsHom at h ⊢
  have hp : (p : M2 K[X]).map (pos K) * ((p⁻¹ : (M2 K[X])ˣ) : M2 K[X]).map (pos K) = 1 := by
    rw [← Matrix.map_mul, Units.mul_inv]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have hq : ((q⁻¹ : (M2 K[X])ˣ) : M2 K[X]).map (neg K) * (q : M2 K[X]).map (neg K) = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul]; exact Matrix.map_one _ (map_zero _) (map_one _)
  calc _ = ((q⁻¹ : (M2 K[X])ˣ) : M2 K[X]).map (neg K) * (G' * ((p : M2 K[X]).map (pos K) *
        ((p⁻¹ : (M2 K[X])ˣ) : M2 K[X]).map (pos K))) := by rw [hp, mul_one]
    _ = (((q⁻¹ : (M2 K[X])ˣ) : M2 K[X]).map (neg K) * (q : M2 K[X]).map (neg K)) * G *
        ((p⁻¹ : (M2 K[X])ˣ) : M2 K[X]).map (pos K) := by
        rw [← mul_assoc G', ← h]; simp only [mul_assoc]
    _ = _ := by rw [hq, one_mul]

theorem iso_trans {G G' G'' : M2 K[T;T⁻¹]} (h : Iso G G') (h' : Iso G' G'') : Iso G G'' := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  obtain ⟨P', Q', hP', hQ', h'⟩ := h'
  refine ⟨P' * P, Q' * Q, hP'.mul hP, hQ'.mul hQ, ?_⟩
  unfold IsHom at h h' ⊢
  rw [Matrix.map_mul, Matrix.map_mul, mul_assoc, h, ← mul_assoc, h', mul_assoc]

theorem iso_unit {G G' : M2 K[T;T⁻¹]} (h : Iso G G') (hG : IsUnit G) : IsUnit G' := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  have h1 : IsUnit (G' * P.map (pos K)) := by
    rw [← show Q.map (neg K) * G = G' * P.map (pos K) from h]
    exact (hQ.map (neg K).mapMatrix).mul hG
  exact ((hP.map (pos K).mapMatrix).mul_right_iff (a := G')).1 h1

theorem mat_ext {R : Type} {x y z w x' y' z' w' : R} (h1 : x = x') (h2 : y = y') (h3 : z = z') (h4 : w = w') :
    (!![x, y; z, w] : M2 R) = !![x', y'; z', w'] := by rw [h1, h2, h3, h4]

theorem map2 {R S : Type} (f : R → S) (x y z w : R) :
    (!![x, y; z, w] : M2 R).map f = !![f x, f y; f z, f w] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem unit2 {R : Type} [CommRing R] {x y z w : R} (h : IsUnit (x * w - y * z)) : IsUnit (!![x, y; z, w] : M2 R) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]; exact h

/-- Column operations. -/
theorem col {x y z w x' y' z' w' : K[T;T⁻¹]} (p q r s : K[X]) (h : IsUnit (p * s - q * r))
    (h1 : x * pos K p + y * pos K r = x') (h2 : x * pos K q + y * pos K s = y')
    (h3 : z * pos K p + w * pos K r = z') (h4 : z * pos K q + w * pos K s = w') :
    Iso !![x, y; z, w] !![x', y'; z', w'] := by
  apply iso_symm
  refine ⟨!![p, q; r, s], 1, unit2 h, isUnit_one, ?_⟩
  unfold IsHom
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, map2, Matrix.mul_fin_two]
  exact mat_ext h1.symm h2.symm h3.symm h4.symm

/-- Row operations. -/
theorem row {x y z w x' y' z' w' : K[T;T⁻¹]} (p q r s : K[X]) (h : IsUnit (p * s - q * r))
    (h1 : neg K p * x + neg K q * z = x') (h2 : neg K p * y + neg K q * w = y')
    (h3 : neg K r * x + neg K s * z = z') (h4 : neg K r * y + neg K s * w = w') :
    Iso !![x, y; z, w] !![x', y'; z', w'] := by
  refine ⟨1, !![p, q; r, s], isUnit_one, unit2 h, ?_⟩
  unfold IsHom
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, map2, Matrix.mul_fin_two]
  exact mat_ext h1 h2 h3 h4

theorem iso_swap (x y z w : K[T;T⁻¹]) : Iso !![x, y; z, w] !![w, z; y, x] := by
  have h : IsUnit ((0 : K[X]) * 0 - 1 * 1) := by
    rw [show (0 : K[X]) * 0 - 1 * 1 = -1 by ring]; exact isUnit_one.neg
  exact iso_trans (row (x' := z) (y' := w) (z' := x) (w' := y) 0 1 1 0 h (by simp) (by simp) (by simp) (by simp))
    (col 0 1 1 0 h (by simp) (by simp) (by simp) (by simp))

/-! ### Laurent polynomials -/

theorem dec (f : K[T;T⁻¹]) : ∃ p q : K[X], f = pos K p + tt (-1) * neg K q := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨p, q, h⟩ := hf
    obtain ⟨p', q', h'⟩ := hg
    exact ⟨p + p', q + q', by rw [h, h', map_add, map_add]; ring⟩
  | C_mul_T n a =>
    rcases le_or_gt 0 n with hn | hn
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      exact ⟨Polynomial.C a * Polynomial.X ^ m, 0, by rw [map_mul, pos_X, pos_C, map_zero, mul_zero, add_zero]⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
      refine ⟨0, Polynomial.C a * Polynomial.X ^ m, ?_⟩
      rw [map_mul, neg_X, neg_C, map_zero, zero_add, mul_left_comm, tt_mul, show (-1 : ℤ) + -(m : ℤ) = n by omega]

theorem unitA {x : K[T;T⁻¹]} (hx : IsUnit x) : ∃ (r : K) (n : ℤ), r ≠ 0 ∧ x = LaurentPolynomial.C r * tt n := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  obtain ⟨n, x', hx'⟩ := LaurentPolynomial.exists_T_pow x
  obtain ⟨m, y', hy'⟩ := LaurentPolynomial.exists_T_pow y
  have h1 : x' * y' = Polynomial.X ^ (n + m) := by
    apply pos_inj
    rw [map_mul, pos_X]
    show Polynomial.toLaurent x' * Polynomial.toLaurent y' = _
    rw [hx', hy']
    calc x * tt n * (y * tt m) = (x * y) * (tt n * tt m) := by ring
      _ = _ := by rw [hy, one_mul, tt_mul]; push_cast; rfl
  obtain ⟨i, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 (Dvd.intro _ h1)
  obtain ⟨r, hr, hr'⟩ := Polynomial.isUnit_iff.1 u.isUnit
  have hr0 : r ≠ 0 := hr.ne_zero
  refine ⟨r⁻¹, i - n, inv_ne_zero hr0, ?_⟩
  have h2 : (x * tt n) * LaurentPolynomial.C r = tt i := by
    rw [← pos_X i, ← hu, map_mul, ← hr', pos_C]
    exact congrArg (· * LaurentPolynomial.C r) hx'.symm
  have h3 := CC r hr0
  have h4 : (tt n : K[T;T⁻¹]) * tt (-n) = 1 := by rw [tt_mul, add_neg_cancel, tt_zero]
  have h5 : (tt i : K[T;T⁻¹]) * tt (-n) = tt (i - n) := by rw [tt_mul, sub_eq_add_neg]
  rw [← h5, ← h2]
  linear_combination (-x * tt n * tt (-n)) * h3 - x * h4

/-! ### Existence of the splitting -/

theorem low (N : ℕ) : ∀ (a b : ℤ) (h : K[T;T⁻¹]), (b - a).toNat ≤ N → ∃ a' b', Iso !![tt a, 0; h, tt b] (D K a' b') := by
  induction N with
  | zero | succ N ih =>
    intro a b h hN
    obtain ⟨p, q, hpq⟩ := dec (tt (-(a + 1)) * h)
    have hh : h = tt (a + 1) * pos K p + tt a * neg K q := by
      have h1 : (tt (a + 1) : K[T;T⁻¹]) * tt (-(a + 1)) = 1 := by rw [tt_mul, add_neg_cancel, tt_zero]
      have h2 : (tt (a + 1) : K[T;T⁻¹]) * tt (-1) = tt a := by rw [tt_mul]; congr 1; ring
      linear_combination -h * h1 + tt (a + 1) * hpq + neg K q * h2
    have s1 : Iso !![tt a, 0; h, tt b] !![tt a, 0; tt (a + 1) * pos K p, tt b] := by
      refine row 1 0 (-q) 1 (by simp) (by simp) (by simp) ?_ (by simp)
      rw [map_neg, map_one, hh]; ring
    by_cases hp : p = 0
    · refine ⟨a, b, iso_trans s1 ?_⟩
      rw [hp, map_zero, mul_zero]
      exact ⟨1, 1, isUnit_one, isUnit_one, by
        unfold IsHom D
        rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]⟩
    obtain ⟨p', hp1, hp2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
    rw [Polynomial.C_0, sub_zero] at hp1 hp2
    generalize Polynomial.rootMultiplicity 0 p = k at hp1
    have s2 : (tt (a + 1) * pos K p : K[T;T⁻¹]) = tt (a + 1 + k) * pos K p' := by
      rw [hp1, map_mul, pos_X, ← mul_assoc, tt_mul]
    rw [s2] at s1
    by_cases hc : b ≤ a + 1 + k
    · refine ⟨a, b, iso_trans s1 (col 1 0 (-(Polynomial.X ^ (a + 1 + k - b).toNat * p')) 1 (by simp) (by simp) (by simp)
        ?_ (by simp))⟩
      have h1 : (tt b : K[T;T⁻¹]) * tt ((a + 1 + k - b).toNat : ℤ) = tt (a + 1 + k) := by
        rw [tt_mul]; congr 1; omega
      rw [map_one, map_neg, map_mul, pos_X]
      linear_combination -pos K p' * h1
    · first
        | (exfalso; omega)
        | skip
      all_goals
        set c := a + 1 + (k : ℤ) with hcdef
        set m := (b - c).toNat with hm
        have hcop : IsCoprime p' (Polynomial.X ^ m) :=
          ((Polynomial.irreducible_X.coprime_iff_not_dvd.2 hp2).pow_left).symm
        obtain ⟨u, v, huv⟩ := hcop
        have huv' : pos K u * pos K p' + pos K v * tt m = 1 := by
          rw [← pos_X, ← map_mul, ← map_mul, ← map_add, huv, map_one]
        have h1 : (tt c : K[T;T⁻¹]) * tt m = tt b := by rw [tt_mul]; congr 1; omega
        have s3 : Iso !![tt a, 0; tt c * pos K p', tt b] !![tt (a + m), tt a * pos K u; 0, tt c] := by
          refine col (Polynomial.X ^ m) u (-p') v ?_ ?_ (by simp) ?_ ?_
          · rw [show Polynomial.X ^ m * v - u * -p' = u * p' + v * Polynomial.X ^ m by ring, huv]; exact isUnit_one
          · rw [pos_X, tt_mul, zero_mul, add_zero]
          · rw [pos_X, map_neg]; linear_combination pos K p' * h1
          · linear_combination tt c * huv' - pos K v * h1
        obtain ⟨a', b', h2⟩ := ih c (a + m) (tt a * pos K u) (by omega)
        exact ⟨a', b', iso_trans s1 (iso_trans s3 (iso_trans (iso_swap _ _ _ _) h2))⟩

theorem split {G : M2 K[T;T⁻¹]} (hG : IsUnit G) : ∃ a b, Iso G (D K a b) := by
  obtain ⟨x, y, z, w, rfl⟩ : ∃ x y z w, G = !![x, y; z, w] := ⟨_, _, _, _, Matrix.eta_fin_two G⟩
  obtain ⟨n, z', hz⟩ := LaurentPolynomial.exists_T_pow z
  obtain ⟨m, w', hw⟩ := LaurentPolynomial.exists_T_pow w
  have hz0 : pos K (z' * Polynomial.X ^ m) = z * tt (n + m) := by
    rw [map_mul, pos_X, ← tt_mul, ← mul_assoc]; exact congrArg (· * tt (m : ℤ)) hz
  have hw0 : pos K (w' * Polynomial.X ^ n) = w * tt (n + m) := by
    rw [map_mul, pos_X, add_comm, ← tt_mul, ← mul_assoc]; exact congrArg (· * tt (n : ℤ)) hw
  set z0 := z' * Polynomial.X ^ m with hz0d
  set w0 := w' * Polynomial.X ^ n with hw0d
  have hT : (tt (n + m) : K[T;T⁻¹]) * tt (-(n + m)) = 1 := by rw [tt_mul, add_neg_cancel, tt_zero]
  have hdet : IsUnit (x * w - y * z) := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 hG
    rwa [Matrix.det_fin_two_of] at this
  have hg0 : EuclideanDomain.gcd z0 w0 ≠ 0 := by
    intro h
    obtain ⟨h1, h2⟩ := EuclideanDomain.gcd_eq_zero_iff.1 h
    rw [h1, map_zero] at hz0
    rw [h2, map_zero] at hw0
    have h3 : z = 0 := by linear_combination -z * hT - tt (-(n + m)) * hz0
    have h4 : w = 0 := by linear_combination -w * hT - tt (-(n + m)) * hw0
    rw [h3, h4] at hdet
    simp at hdet
  obtain ⟨p', hp'⟩ := EuclideanDomain.gcd_dvd_left z0 w0
  obtain ⟨q', hq'⟩ := EuclideanDomain.gcd_dvd_right z0 w0
  have hbz := EuclideanDomain.gcd_eq_gcd_ab z0 w0
  set g := EuclideanDomain.gcd z0 w0 with hgd
  set u := EuclideanDomain.gcdA z0 w0 with hud
  set v := EuclideanDomain.gcdB z0 w0 with hvd
  have huv : p' * u + q' * v = 1 := by
    apply mul_left_cancel₀ hg0
    linear_combination -hbz - u * hp' - v * hq'
  have s1 : Iso !![x, y; z, w] !![x * pos K q' + y * pos K (-p'), x * pos K u + y * pos K v; 0,
      z * pos K u + w * pos K v] := by
    refine col q' u (-p') v ?_ rfl rfl ?_ rfl
    · rw [show q' * v - u * -p' = p' * u + q' * v by ring, huv]; exact isUnit_one
    · have h1 : pos K z0 * pos K q' - pos K w0 * pos K p' = 0 := by
        rw [← map_mul, ← map_mul, ← map_sub, show z0 * q' - w0 * p' = 0 by linear_combination q' * hp' - p' * hq', map_zero]
      rw [hz0, hw0] at h1
      rw [map_neg]
      linear_combination tt (-(n + m)) * h1 - (z * pos K q' - w * pos K p') * hT
  have hU := iso_unit s1 hG
  generalize x * pos K q' + y * pos K (-p') = x1 at s1 hU
  generalize x * pos K u + y * pos K v = y1 at s1 hU
  generalize z * pos K u + w * pos K v = w1 at s1 hU
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of, mul_zero, sub_zero] at hU
  obtain ⟨r, i, hr, hx1⟩ := unitA (isUnit_of_mul_isUnit_left hU)
  obtain ⟨s, j, hs, hw1⟩ := unitA (isUnit_of_mul_isUnit_right hU)
  have s2 : Iso !![x1, y1; 0, w1] !![tt i, y1 * LaurentPolynomial.C s⁻¹; 0, tt j] := by
    refine col (Polynomial.C r⁻¹) 0 0 (Polynomial.C s⁻¹) ?_ ?_ ?_ (by simp) ?_
    · rw [mul_zero, sub_zero, ← map_mul]
      exact Polynomial.isUnit_C.2 (mul_ne_zero (inv_ne_zero hr) (inv_ne_zero hs)).isUnit
    · rw [pos_C, hx1, map_zero]; linear_combination tt i * CC r hr
    · rw [pos_C, map_zero]; ring
    · rw [pos_C, hw1, map_zero]; linear_combination tt j * CC s hs
  obtain ⟨a, b, h⟩ := low (i - j).toNat j i (y1 * LaurentPolynomial.C s⁻¹) le_rfl
  exact ⟨a, b, iso_trans s1 (iso_trans s2 (iso_trans (iso_swap _ _ _ _) h))⟩

/-! ### Morphisms between sums of line bundles -/

theorem neg_reverse (q : K[X]) : neg K q * tt q.natDegree = pos K q.reverse :=
  (LaurentPolynomial.toLaurent_reverse q).symm

theorem ent {p q : K[X]} {m n : ℤ} (h : neg K q * tt m = tt n * pos K p) (hp : p ≠ 0) : (p.natDegree : ℤ) ≤ m - n := by
  set d := q.natDegree with hd
  set M : ℤ := |m| + |n| with hM
  have hm := neg_abs_le m
  have hn := neg_abs_le n
  have hm' := abs_nonneg m
  have hn' := abs_nonneg n
  have h1 : Polynomial.X ^ (m + M).toNat * q.reverse = Polynomial.X ^ (n + d + M).toNat * p := by
    apply pos_inj
    rw [map_mul, map_mul, pos_X, pos_X, ← neg_reverse, ← hd]
    have e1 : (tt ((m + M).toNat : ℤ) : K[T;T⁻¹]) = tt m * tt M := by rw [tt_mul]; congr 1; omega
    have e2 : (tt ((n + d + M).toNat : ℤ) : K[T;T⁻¹]) = tt n * tt d * tt M := by
      rw [tt_mul, tt_mul]; congr 1; omega
    rw [e1, e2]
    linear_combination tt d * tt M * h
  have hq : q.reverse ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp h1.symm
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq,
    Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hp, Polynomial.natDegree_X_pow,
    Polynomial.natDegree_X_pow] at h2
  have h3 := Polynomial.reverse_natDegree_le q
  omega

theorem ent_conv {p : K[X]} {m n : ℤ} (h : (p.natDegree : ℤ) ≤ m - n) : ∃ q, neg K q * tt m = tt n * pos K p := by
  set N := (m - n - p.natDegree).toNat with hN
  refine ⟨Polynomial.X ^ N * p.reverse, ?_⟩
  have h1 : neg K p.reverse = pos K p * tt (-(p.natDegree : ℤ)) := by
    have h2 := congrArg LaurentPolynomial.invert (neg_reverse p)
    rw [neg_eq, map_mul] at h2
    have h3 : LaurentPolynomial.invert (LaurentPolynomial.invert (pos K p)) = pos K p :=
      LaurentPolynomial.involutive_invert _
    rw [h3] at h2
    rw [neg_eq, ← h2]
    exact congrArg (pos K p * ·) (LaurentPolynomial.invert_T _)
  rw [map_mul, neg_X, h1]
  have h4 : (tt (-(N : ℤ)) : K[T;T⁻¹]) * tt (-(p.natDegree : ℤ)) * tt m = tt n := by
    rw [tt_mul, tt_mul]; congr 1; omega
  linear_combination pos K p * h4

theorem isHom_D {a b a' b' : ℤ} {P Q : M2 K[X]} : IsHom (D K a b) (D K a' b') P Q ↔
    (neg K (Q 0 0) * tt a = tt a' * pos K (P 0 0) ∧ neg K (Q 0 1) * tt b = tt a' * pos K (P 0 1)) ∧
    (neg K (Q 1 0) * tt a = tt b' * pos K (P 1 0) ∧ neg K (Q 1 1) * tt b = tt b' * pos K (P 1 1)) := by
  unfold IsHom D
  rw [Matrix.eta_fin_two (Q.map (neg K)), Matrix.eta_fin_two (P.map (pos K)), Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp only [mul_zero, zero_mul, add_zero, zero_add, Matrix.map_apply]
  constructor
  · intro h
    exact ⟨⟨congrFun (congrFun h 0) 0, congrFun (congrFun h 0) 1⟩, congrFun (congrFun h 1) 0, congrFun (congrFun h 1) 1⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact mat_ext h1 h2 h3 h4

theorem det_ne {P : M2 K[X]} (hP : IsUnit P) : P 0 0 * P 1 1 - P 0 1 * P 1 0 ≠ 0 := by
  have h := (Matrix.isUnit_iff_isUnit_det _).1 hP
  rw [Matrix.det_fin_two] at h
  exact h.ne_zero

theorem ent0 {p q : K[X]} {m n : ℤ} (h : neg K q * tt m = tt n * pos K p) (hmn : m < n) : p = 0 := by
  by_contra hp
  have := ent h hp
  omega

theorem uq {a b a' b' : ℤ} (h1 : b ≤ a) (h2 : b' ≤ a') (h : Iso (D K a b) (D K a' b')) : a' ≤ a ∧ b' ≤ b := by
  obtain ⟨P, Q, hP, -, h⟩ := h
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := isHom_D.1 h
  have hd := det_ne hP
  constructor
  · by_contra hlt
    apply hd
    rw [ent0 e1 (by omega), ent0 e2 (by omega)]; ring
  · by_contra hlt
    apply hd
    rw [ent0 e2 (by omega), ent0 e4 (by omega)]; ring

theorem const_of {p q : K[X]} {n : ℤ} (h : neg K q * tt n = tt n * pos K p) : ∃ r, p = Polynomial.C r := by
  by_cases hp : p = 0
  · exact ⟨0, by rw [hp, map_zero]⟩
  · have := ent h hp
    exact ⟨_, Polynomial.eq_C_of_natDegree_le_zero (by omega)⟩

theorem iso_refl (G : M2 K[T;T⁻¹]) : Iso G G := ⟨1, 1, isUnit_one, isUnit_one, by
  unfold IsHom
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]⟩

/-! ### The family -/

theorem fam_iso (a b j : ℤ) (h1 : 1 ≤ j) (h2 : 2 * j ≤ a - b) (s : K) (hs : s ≠ 0) :
    Iso (fam a b j s) (D K (a - j) (b + j)) := by
  have hC := CC s hs
  have hj : ((j.toNat : ℕ) : ℤ) = j := by omega
  have hE : (((a - b - j).toNat : ℕ) : ℤ) = a - b - j := by omega
  have t1 : (tt (a - j) : K[T;T⁻¹]) * tt j = tt a := by rw [tt_mul]; congr 1; ring
  have t2 : (tt b : K[T;T⁻¹]) * tt j = tt (b + j) := tt_mul _ _
  have t3 : (tt (-(a - b - j)) : K[T;T⁻¹]) * tt (a - j) = tt b := by rw [tt_mul]; congr 1; ring
  have s1 : Iso (fam a b j s) !![0, LaurentPolynomial.C s * tt (a - j);
      -(LaurentPolynomial.C s⁻¹ * tt (b + j)), tt b] := by
    refine col 1 0 (-(Polynomial.C s⁻¹ * Polynomial.X ^ j.toNat)) 1 (by simp) ?_ (by simp) ?_ (by simp)
    · rw [map_neg, map_mul, pos_C, pos_X, hj, map_one]
      linear_combination -tt (a - j) * tt j * hC - t1
    · rw [map_neg, map_mul, pos_C, pos_X, hj, map_one]
      linear_combination -LaurentPolynomial.C s⁻¹ * t2
  have s2 : Iso !![0, LaurentPolynomial.C s * tt (a - j); -(LaurentPolynomial.C s⁻¹ * tt (b + j)), tt b]
      !![0, LaurentPolynomial.C s * tt (a - j); -(LaurentPolynomial.C s⁻¹ * tt (b + j)), 0] := by
    refine row 1 0 (-(Polynomial.C s⁻¹ * Polynomial.X ^ (a - b - j).toNat)) 1 (by simp) (by simp) (by simp) (by simp) ?_
    rw [map_neg, map_mul, neg_C, neg_X, hE, map_one]
    linear_combination -tt (-(a - b - j)) * tt (a - j) * hC - t3
  have s3 : Iso !![0, LaurentPolynomial.C s * tt (a - j); -(LaurentPolynomial.C s⁻¹ * tt (b + j)), 0]
      (D K (a - j) (b + j)) := by
    refine col 0 (-Polynomial.C s) (Polynomial.C s⁻¹) 0 ?_ ?_ (by simp) (by simp) ?_
    · rw [show (0 : K[X]) * 0 - -Polynomial.C s * Polynomial.C s⁻¹ = Polynomial.C s * Polynomial.C s⁻¹ by ring,
        ← map_mul, mul_inv_cancel₀ hs, map_one]
      exact isUnit_one
    · rw [pos_C, map_zero]; linear_combination tt (a - j) * hC
    · rw [map_neg, pos_C, map_zero]; linear_combination tt (b + j) * hC
  exact iso_trans s1 (iso_trans s2 s3)

end OMA.P336729

open OMA.P336729

theorem OMA.solution : type_of% @OMA.S_mo_336729.main := by
  intro K _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G hG
    have hex : ∃ a b : ℤ, b ≤ a ∧ Iso G (D K a b) := by
      obtain ⟨a, b, h⟩ := split hG
      rcases le_total b a with hab | hab
      · exact ⟨a, b, hab, h⟩
      · exact ⟨b, a, hab, iso_trans h (iso_swap _ _ _ _)⟩
    obtain ⟨a, b, hab, h⟩ := hex
    refine ⟨(a, b), ⟨hab, h⟩, ?_⟩
    rintro ⟨a', b'⟩ ⟨hab', h'⟩
    simp only at hab' h'
    have h1 := uq hab hab' (iso_trans (iso_symm h) h')
    have h2 := uq hab' hab (iso_trans (iso_symm h') h)
    exact Prod.ext (le_antisymm h1.1 h2.1) (le_antisymm h1.2 h2.2)
  · intro G G' P Q Q' hG h h'
    unfold IsHom at h h'
    exact Matrix.map_injective neg_inj (hG.mul_right_cancel (h.trans h'.symm))
  · intro a P
    constructor
    · rintro ⟨hP, Q, -, h⟩
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := isHom_D.1 h
      obtain ⟨r1, h1⟩ := const_of e1
      obtain ⟨r2, h2⟩ := const_of e2
      obtain ⟨r3, h3⟩ := const_of e3
      obtain ⟨r4, h4⟩ := const_of e4
      have hPe : P = (!![r1, r2; r3, r4] : M2 K).map Polynomial.C := by
        rw [map2, Matrix.eta_fin_two P, h1, h2, h3, h4]
      refine ⟨!![r1, r2; r3, r4], unit2 ?_, hPe⟩
      have h5 := (Matrix.isUnit_iff_isUnit_det _).1 hP
      rw [Matrix.det_fin_two, h1, h2, h3, h4, ← map_mul, ← map_mul, ← map_sub] at h5
      exact Polynomial.isUnit_C.1 h5
    · rintro ⟨M, hM, rfl⟩
      have hU : IsUnit (M.map Polynomial.C : M2 K[X]) := hM.map (Polynomial.C : K →+* K[X]).mapMatrix
      refine ⟨hU, M.map Polynomial.C, hU, isHom_D.2 ?_⟩
      simp only [Matrix.map_apply, neg_C, pos_C]
      exact ⟨⟨mul_comm _ _, mul_comm _ _⟩, mul_comm _ _, mul_comm _ _⟩
  · intro a b P hab
    constructor
    · rintro ⟨hP, Q, -, h⟩
      obtain ⟨⟨e1, e2⟩, e3, e4⟩ := isHom_D.1 h
      obtain ⟨α, h1⟩ := const_of e1
      obtain ⟨β, h4⟩ := const_of e4
      have h2 := ent0 e2 hab
      have hd := det_ne hP
      rw [h1, h2, h4, zero_mul, sub_zero] at hd
      refine ⟨α, β, P 1 0, ?_, ?_, ?_, ?_⟩
      · rintro rfl; apply hd; rw [map_zero, zero_mul]
      · rintro rfl; apply hd; rw [map_zero, mul_zero]
      · by_cases h3 : P 1 0 = 0
        · rw [h3, Polynomial.natDegree_zero]; push_cast; omega
        · exact ent e3 h3
      · rw [← h1, ← h4, ← h2]; exact Matrix.eta_fin_two P
    · rintro ⟨α, β, f, hα, hβ, hf, rfl⟩
      obtain ⟨q, hq⟩ := ent_conv hf
      have hu : IsUnit (Polynomial.C α * Polynomial.C β : K[X]) := by
        rw [← map_mul]; exact Polynomial.isUnit_C.2 (mul_ne_zero hα hβ).isUnit
      refine ⟨unit2 (by rw [zero_mul, sub_zero]; exact hu), !![Polynomial.C α, 0; q, Polynomial.C β],
        unit2 (by rw [zero_mul, sub_zero]; exact hu), isHom_D.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
      · show neg K (Polynomial.C α) * _ = _ * pos K (Polynomial.C α)
        rw [neg_C, pos_C, mul_comm]
      · show neg K 0 * _ = _ * pos K 0
        rw [map_zero, map_zero, zero_mul, mul_zero]
      · exact hq
      · show neg K (Polynomial.C β) * _ = _ * pos K (Polynomial.C β)
        rw [neg_C, pos_C, mul_comm]
  · intro a b j h1 h2
    refine ⟨?_, fun s => ⟨?_, fam_iso a b j h1 h2 s⟩⟩
    · unfold fam D
      rw [map_zero, zero_mul]
    · refine unit2 ?_
      rw [mul_zero, sub_zero]
      exact (LaurentPolynomial.isUnit_T a).mul (LaurentPolynomial.isUnit_T b)
