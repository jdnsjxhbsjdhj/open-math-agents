import OMAStatements.S_mo_127789

/-!
Source: https://mathoverflow.net/questions/127789
Credit: @Kay0k1

Normality: trace and norm of an integral element over K[T][x], followed by a divisibility argument.
Obstruction: an equation of the ruling near the vertex has a lowest homogeneous part, which is a
function on the elliptic curve vanishing only at (t, w). Its divisor is a multiple of this point,
so the point would be torsion. Doubling sends x to x² + x⁻², which doubles the degree in t, so the
multiples of (t, w) are infinitely many.
-/

namespace OMA.P_mo_127789

open Polynomial OMA.S_mo_127789

section normal
variable {K : Type} [Field K] [CharP K 2]

lemma arith {e c n : K[X][X]}
    (h : e ^ 2 + e * c * (C X * X) + c ^ 2 * (X ^ 3 + C X ^ 6) = n * (C X * X) ^ 2) :
    (∃ e', e = C X * X * e') ∧ ∃ c', c = C X * X * c' := by
  have t0 : (2 : K[X][X]) = 0 := CharTwo.two_eq_zero
  have nX : ¬ (X : K[X][X]) ∣ C X := by
    rw [X_dvd_iff]; simp
  have pT : Prime (C X : K[X][X]) := prime_C_iff.2 prime_X
  have nT : ¬ (C X : K[X][X]) ∣ X := by
    rw [C_dvd_iff_dvd_coeff]
    intro h
    have := h 1
    rw [coeff_X_one] at this
    exact not_isUnit_X (isUnit_of_dvd_one this)
  have h1 : (X : K[X][X]) ∣ e + c * C X ^ 3 := by
    refine prime_X.dvd_of_dvd_pow (n := 2) ⟨n * C X ^ 2 * X - e * c * C X - c ^ 2 * X ^ 2, ?_⟩
    linear_combination h + e * c * C X ^ 3 * t0
  obtain ⟨g, hg⟩ := h1
  have he : e = X * g - c * C X ^ 3 := by linear_combination hg
  have h2 : (X : K[X][X]) ∣ c ^ 2 * C X ^ 4 := by
    refine ⟨-(n * C X ^ 2 - g ^ 2 - g * c * C X - c ^ 2 * X) - g * c * C X ^ 3 * 0, ?_⟩
    have hx : (X : K[X][X]) ≠ 0 := X_ne_zero
    apply mul_left_cancel₀ hx
    subst he
    linear_combination -h + (c ^ 2 * C X ^ 6 - X * g * c * C X ^ 3) * t0
  have xc : (X : K[X][X]) ∣ c := by
    rcases prime_X.dvd_or_dvd h2 with h | h
    · exact prime_X.dvd_of_dvd_pow h
    · exact absurd (prime_X.dvd_of_dvd_pow h) nX
  have xe : (X : K[X][X]) ∣ e := by
    rw [he]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left xc _)
  have key (p : K[X][X]) : (C X : K[X][X]) ∣ p ↔ p.map (evalRingHom 0) = 0 := by
    rw [C_dvd_iff_dvd_coeff, Polynomial.ext_iff]
    refine forall_congr' fun i => ?_
    rw [X_dvd_iff, coeff_map, coeff_zero_eq_eval_zero]
    simp
  have m := congrArg (Polynomial.map (evalRingHom (0 : K))) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
    coe_evalRingHom, eval_X, C_0, zero_mul, mul_zero] at m
  set e₀ := e.map (evalRingHom (0 : K))
  set c₀ := c.map (evalRingHom (0 : K))
  have t1 : (2 : K[X]) = 0 := CharTwo.two_eq_zero
  have m' : e₀ ^ 2 = c₀ ^ 2 * X ^ 3 := by linear_combination m - c₀ ^ 2 * X ^ 3 * t1
  have c0 : c₀ = 0 := by
    by_contra hc
    have := congrArg natDegree m'
    rw [natDegree_mul (pow_ne_zero 2 hc) (pow_ne_zero 3 X_ne_zero), natDegree_pow, natDegree_pow,
      natDegree_pow, natDegree_X] at this
    omega
  have e0 : e₀ = 0 := by
    rw [c0] at m'
    simpa using m'
  have fin (p : K[X][X]) (hx : X ∣ p) (hT : C X ∣ p) : ∃ p', p = C X * X * p' := by
    obtain ⟨q, rfl⟩ := hx
    rcases pT.dvd_or_dvd hT with h | ⟨r, rfl⟩
    · exact absurd h nT
    · exact ⟨r, by ring⟩
  exact ⟨fin e xe ((key e).2 e0), fin c xc ((key c).2 c0)⟩

/-- The constants K[T][x] in the coordinate ring. -/
noncomputable abbrev o (K : Type) [Field K] : K[X][X] →+* R K := AdjoinRoot.of _

omit [CharP K 2] in
lemma o_eq (p : K[X][X]) : o K p = algebraMap K[X][X] (R K) p := rfl

lemma rel : y K ^ 2 + T K * x K * y K = x K ^ 3 + T K ^ 6 := by
  have h : AdjoinRoot.mk (surf K).polynomial (surf K).polynomial = 0 := AdjoinRoot.mk_self
  have e : (surf K).polynomial = X ^ 2 + C (C X * X) * X - C (X ^ 3 + C (X ^ 6)) := by
    simp [WeierstrassCurve.Affine.polynomial, surf]
  rw [← sub_eq_zero]
  have h' : AdjoinRoot.mk (surf K).polynomial
      (X ^ 2 + C (C X * X) * X - C (X ^ 3 + C (X ^ 6))) = 0 := e ▸ h
  simp only [map_sub, map_add, map_mul, map_pow] at h'
  exact h'

lemma relo : y K ^ 2 + o K (C X * X) * y K = o K (X ^ 3 + C X ^ 6) := by
  have := rel (K := K)
  simp only [map_mul, map_add, map_pow]
  exact this

lemma two0R : (2 : R K) = 0 := by
  rw [← map_ofNat (algebraMap K (R K)) 2, CharTwo.two_eq_zero, map_zero]

/-- The involution y ↦ y + T x. -/
noncomputable def conj (K : Type) [Field K] [CharP K 2] : R K →+* R K :=
  AdjoinRoot.lift (o K) (y K + o K (C X * X)) (by
    have e : (surf K).polynomial = X ^ 2 + C (C X * X) * X - C (X ^ 3 + C (X ^ 6)) := by
      simp [WeierstrassCurve.Affine.polynomial, surf]
    suffices ∀ f : K[X][X][X], f = X ^ 2 + C (C X * X) * X - C (X ^ 3 + C (X ^ 6)) →
      eval₂ (o K) (y K + o K (C X * X)) f = 0 from this _ e
    rintro f rfl
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    have r := relo (K := K)
    simp only [map_pow] at r ⊢
    linear_combination r + (o K (C X * X) * y K + o K (C X * X) ^ 2) * two0R (K := K))

lemma conj_o (p : K[X][X]) : conj K (o K p) = o K p := AdjoinRoot.lift_of _
lemma conj_y : conj K (y K) = y K + o K (C X * X) := AdjoinRoot.lift_root _

omit [CharP K 2] in
lemma form (r : R K) : ∃ p q, r = o K p + o K q * y K := by
  obtain ⟨p, q, h⟩ := WeierstrassCurve.Affine.CoordinateRing.exists_smul_basis_eq (W' := surf K) r
  refine ⟨p, q, ?_⟩
  rw [← h, Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

lemma conj_conj (r : R K) : conj K (conj K r) = r := by
  obtain ⟨p, q, rfl⟩ := form r
  simp only [map_add, map_mul, conj_o, conj_y]
  linear_combination (o K q * (o K (C X) * o K X)) * two0R (K := K)

lemma norm_form (p q : K[X][X]) : (o K p + o K q * y K) * conj K (o K p + o K q * y K) =
    o K (p ^ 2 + p * q * (C X * X) + q ^ 2 * (X ^ 3 + C X ^ 6)) := by
  have r := relo (K := K)
  simp only [map_add, map_mul, conj_o, conj_y, map_pow] at r ⊢
  linear_combination o K q ^ 2 * r + o K p * o K q * y K * two0R (K := K)

lemma o_inj : Function.Injective (o K) :=
  FaithfulSMul.algebraMap_injective K[X][X] (R K)

/-- Integral quotients of constants are constants. -/
lemma integral_const {c d : K[X][X]} (hd : d ≠ 0)
    (h : IsIntegral K[X][X] (algebraMap K[X][X] (FractionRing K[X][X]) c / algebraMap _ _ d)) :
    ∃ e, e * d = c := by
  obtain ⟨e, he⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  refine ⟨e, IsFractionRing.injective K[X][X] (FractionRing K[X][X]) ?_⟩
  have : algebraMap K[X][X] (FractionRing K[X][X]) d ≠ 0 := by
    simpa using hd
  rw [map_mul, he, div_mul_cancel₀ _ this]

lemma integral_const' {c d : K[X][X]} (hd : d ≠ 0) (z : FractionRing (R K))
    (hz : IsIntegral K[X][X] z)
    (h : z * algebraMap (R K) _ (o K d) = algebraMap (R K) _ (o K c)) : ∃ e, e * d = c := by
  apply integral_const hd
  have inj : Function.Injective (Algebra.ofId K[X][X] (FractionRing (R K))) := by
    intro a b hab
    apply o_inj
    apply IsFractionRing.injective (R K) (FractionRing (R K))
    exact hab
  let f : FractionRing K[X][X] →ₐ[K[X][X]] FractionRing (R K) := IsFractionRing.liftAlgHom inj
  rw [← isIntegral_algHom_iff f f.toRingHom.injective]
  convert! hz using 1
  rw [map_div₀, f.commutes, f.commutes, div_eq_iff]
  · exact h.symm
  · rw [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
    exact hd

omit [CharP K 2] in
lemma quad_zero {F : Type} [Field F] {D c n P Q v k : F} (hD : D ≠ 0) (h1 : c * D = Q * v)
    (h2 : n * D ^ 2 = P ^ 2 + P * Q * v + Q ^ 2 * k) :
    (P * v / D) ^ 2 + c * v * (P * v / D) + (c ^ 2 * k - n * v ^ 2) = 0 := by
  have s : P * v / D * D = P * v := div_mul_cancel₀ _ hD
  apply mul_right_cancel₀ (pow_ne_zero 2 hD)
  linear_combination (P * v / D * D + P * v) * s + c * v * D * s + v * (P * v) * h1 +
    k * (c * D + Q * v) * h1 - v ^ 2 * h2

lemma normal : IsIntegrallyClosed (R K) := by
  rw [isIntegrallyClosed_iff (FractionRing (R K))]
  intro z hz
  have inj := IsFractionRing.injective (R K) (FractionRing (R K))
  have ci : Function.Injective (conj K) := fun a b h => by
    rw [← conj_conj a, h, conj_conj]
  have hfin : Module.Finite K[X][X] (R K) :=
    .of_basis (WeierstrassCurve.Affine.CoordinateRing.basis (surf K))
  have hz1 : IsIntegral K[X][X] z := isIntegral_trans z hz
  obtain ⟨r, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R K) z
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  set z : FractionRing (R K) := algebraMap _ _ r / algebraMap _ _ s with hzdef
  obtain ⟨p, q, hsf⟩ := form s
  obtain ⟨d, hd⟩ : ∃ d, s * conj K s = o K d := ⟨_, by rw [hsf]; exact norm_form p q⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_eq_zero] at hd
    rcases hd with h | h
    · exact hs0 h
    · exact hs0 (ci (by rw [h, map_zero]))
  obtain ⟨P, Q, hr⟩ := form (r * conj K s)
  let i := algebraMap (R K) (FractionRing (R K))
  have hi : ∀ a, a ≠ 0 → i a ≠ 0 := fun a ha h => ha (inj (by rw [map_zero]; exact h))
  have e1 : z * i (o K d) = i (o K P + o K Q * y K) := by
    rw [← hr, ← hd, map_mul, map_mul]
    change i r / i s * (i s * i (conj K s)) = i r * i (conj K s)
    rw [div_mul_eq_mul_div, div_eq_iff (hi s hs0)]
    ring
  let cL : FractionRing (R K) →+* FractionRing (R K) := IsFractionRing.map ci
  have hcL (a : R K) : cL (i a) = i (conj K a) := IsLocalization.map_eq _ _
  have hz2 : IsIntegral K[X][X] (cL z) := by
    refine IsIntegral.map_of_comp_eq (RingHom.id _) cL ?_ hz1
    refine RingHom.ext fun a => ?_
    change i (o K a) = cL (i (o K a))
    rw [hcL, conj_o]
  have e2 : cL z * i (o K d) = i (o K P + o K Q * (y K + o K (C X * X))) := by
    have := congrArg cL e1
    rw [map_mul, hcL, hcL, conj_o] at this
    rw [this]
    simp only [map_add, map_mul, conj_o, conj_y]
  obtain ⟨c, hc⟩ := integral_const' (c := Q * (C X * X)) hd0 (z + cL z) (hz1.add hz2) (by
    change _ * i _ = i _
    rw [add_mul, e1, e2, ← map_add]
    congr 1
    simp only [map_mul]
    linear_combination (o K P + o K Q * y K) * two0R (K := K))
  obtain ⟨n, hn⟩ := integral_const' (c := P ^ 2 + P * Q * (C X * X) + Q ^ 2 * (X ^ 3 + C X ^ 6))
    (pow_ne_zero 2 hd0) (z * cL z) (hz1.mul hz2) (by
    change _ * i _ = i _
    rw [← norm_form]
    simp only [map_add, map_mul, map_pow, conj_o, conj_y] at e1 e2 ⊢
    linear_combination e1 * (cL z * i (o K d)) + (i (o K P) + i (o K Q) * i (y K)) * e2)
  obtain ⟨e, he⟩ : ∃ e, e * d = P * (C X * X) := by
    apply integral_const hd0
    refine ⟨X ^ 2 + C (c * (C X * X)) * X + C (c ^ 2 * (X ^ 3 + C X ^ 6) - n * (C X * X) ^ 2),
      ?_, ?_⟩
    · have : (X ^ 2 + C (c * (C X * X)) * X + C (c ^ 2 * (X ^ 3 + C X ^ 6) - n * (C X * X) ^ 2) :
          K[X][X][X]) = X ^ (1 + 1) + (C (c * (C X * X)) * X +
            C (c ^ 2 * (X ^ 3 + C X ^ 6) - n * (C X * X) ^ 2)) := by ring
      rw [this]
      exact monic_X_pow_add (lt_of_le_of_lt degree_linear_le (by norm_num))
    · have hne : algebraMap K[X][X] (FractionRing K[X][X]) d ≠ 0 := by simpa using hd0
      have h1 := congrArg (algebraMap K[X][X] (FractionRing K[X][X])) hc
      have h2 := congrArg (algebraMap K[X][X] (FractionRing K[X][X])) hn
      simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      rw [map_sub]
      simp only [map_mul, map_pow, map_add] at h1 h2 ⊢
      exact quad_zero hne h1 h2
  obtain ⟨⟨e', rfl⟩, c', rfl⟩ := arith (e := e) (c := c) (n := n) (by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd0)
    linear_combination (e * d + P * (C X * X)) * he + (C X * X) * (c * d) * he +
      (C X * X) * (P * (C X * X)) * hc + (X ^ 3 + C X ^ 6) * (c * d + Q * (C X * X)) * hc -
      (C X * X) ^ 2 * hn)
  have hv : (C X * X : K[X][X]) ≠ 0 := mul_ne_zero (C_ne_zero.2 X_ne_zero) X_ne_zero
  have hP : P = e' * d := mul_right_cancel₀ hv (by linear_combination -he)
  have hQ : Q = c' * d := mul_right_cancel₀ hv (by linear_combination -hc)
  refine ⟨o K e' + o K c' * y K, ?_⟩
  have hod : i (o K d) ≠ 0 := hi _ fun h => hd0 (o_inj (by rw [h, map_zero]))
  apply mul_right_cancel₀ hod
  rw [e1, hP, hQ]
  change i _ * i _ = i _
  rw [← map_mul, map_mul (o K), map_mul (o K)]
  congr 1
  ring
end normal

/-- The elliptic curve y² + x y = x³ + 1. -/
noncomputable def ell (K : Type) [Field K] : WeierstrassCurve.Affine K :=
  { a₁ := 1, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 1 }

section torsion
variable {K : Type} [Field K] [CharP K 2]

lemma two0 : (2 : K) = 0 := CharTwo.two_eq_zero

lemma ell_eq (a b : K) : (ell K).Equation a b ↔ b ^ 2 + a * b = a ^ 3 + 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [ell]

lemma ell_ns {a b : K} (h : b ^ 2 + a * b = a ^ 3 + 1) (ha : a ≠ 0) :
    (ell K).Nonsingular a b := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨(ell_eq a b).2 h, Or.inr ?_⟩
  simp only [ell, one_mul, sub_zero]
  intro h'
  apply ha
  linear_combination h' - b * two0 (K := K)

open WeierstrassCurve.Affine in
lemma dbl [DecidableEq K] {a b : K} (h : (ell K).Nonsingular a b) (ha : a ≠ 0) :
    ∃ b', ∃ h' : (ell K).Nonsingular (a ^ 2 + (a ^ 2)⁻¹) b',
      Point.some _ _ h + Point.some _ _ h = Point.some _ _ h' := by
  have hy : b ≠ (ell K).negY a b := by
    simp only [negY, ell, one_mul, sub_zero]
    intro h'
    apply ha
    linear_combination h' - b * two0 (K := K)
  have e := (ell_eq a b).1 h.1
  have hs : (ell K).addX a a ((ell K).slope a a b b) = a ^ 2 + (a ^ 2)⁻¹ := by
    rw [slope_of_Y_ne rfl hy]
    have hd : b - (ell K).negY a b = a := by
      simp only [negY, ell, one_mul, sub_zero]
      linear_combination b * two0 (K := K)
    rw [hd]
    simp only [addX, ell]
    field_simp
    linear_combination e + (4 * a ^ 4 - 3 * a ^ 2 * b + a ^ 3 - b * a - a ^ 3 - 1 + (1 + a ^ 3)) * two0 (K := K)
  rw [Point.add_self_of_Y_ne hy]
  have : ∀ (c d : K) (hc : (ell K).Nonsingular c d), c = a ^ 2 + (a ^ 2)⁻¹ →
      ∃ b', ∃ h' : (ell K).Nonsingular (a ^ 2 + (a ^ 2)⁻¹) b', Point.some _ _ hc = Point.some _ _ h' := by
    rintro c d hc rfl
    exact ⟨d, hc, rfl⟩
  exact this _ _ _ hs

variable (t w : K)
  (ht : ∀ p : (ZMod 2)[X], p ≠ 0 → p.eval₂ (ZMod.castHom (dvd_refl 2) K) t ≠ 0)

/-- a is a rational function of t with pole order m at infinity. -/
def Pole (m : ℕ) (a : K) : Prop :=
  ∃ n d : (ZMod 2)[X], n ≠ 0 ∧ d ≠ 0 ∧ n.natDegree = d.natDegree + m ∧
    a * d.eval₂ (ZMod.castHom (dvd_refl 2) K) t = n.eval₂ (ZMod.castHom (dvd_refl 2) K) t

include ht in
lemma pole_ne {m : ℕ} {a : K} (h : Pole t m a) : a ≠ 0 := by
  obtain ⟨n, d, hn, hd, -, e⟩ := h
  rintro rfl
  rw [zero_mul] at e
  exact ht n hn e.symm

include ht in
lemma pole_unique {m m' : ℕ} {a : K} (h : Pole t m a) (h' : Pole t m' a) : m = m' := by
  obtain ⟨n, d, hn, hd, e1, e⟩ := h
  obtain ⟨n', d', hn', hd', e1', e'⟩ := h'
  have : n * d' = n' * d := by
    by_contra hne
    refine ht _ (sub_ne_zero.2 hne) ?_
    rw [eval₂_sub, eval₂_mul, eval₂_mul, ← e, ← e']
    ring
  have := congrArg natDegree this
  rw [natDegree_mul hn hd', natDegree_mul hn' hd] at this
  omega

include ht in
lemma pole_dbl {m : ℕ} (hm : 0 < m) {a : K} (h : Pole t m a) :
    Pole t (2 * m) (a ^ 2 + (a ^ 2)⁻¹) := by
  have ha := pole_ne t ht h
  obtain ⟨n, d, hn, hd, e1, e⟩ := h
  have hlt : (d ^ 4).natDegree < (n ^ 4).natDegree := by
    rw [natDegree_pow, natDegree_pow]; omega
  have hdeg : (n ^ 4 + d ^ 4).natDegree = 4 * n.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow]
  refine ⟨n ^ 4 + d ^ 4, n ^ 2 * d ^ 2, ?_, by positivity, ?_, ?_⟩
  · intro h0
    rw [h0, natDegree_zero] at hdeg
    omega
  · rw [hdeg, natDegree_mul (by positivity) (by positivity), natDegree_pow, natDegree_pow]
    omega
  · simp only [eval₂_add, eval₂_mul, eval₂_pow, ← e]
    field_simp

open WeierstrassCurve.Affine in
include ht in
lemma iter [DecidableEq K] (h : (ell K).Nonsingular t w) (j : ℕ) :
    ∃ a b, ∃ h' : (ell K).Nonsingular a b, Pole t (2 ^ j) a ∧
      (2 ^ j) • Point.some _ _ h = Point.some _ _ h' := by
  induction j with
  | zero =>
    refine ⟨t, w, h, ⟨X, 1, X_ne_zero, one_ne_zero, by simp, by simp⟩, by simp⟩
  | succ j ih =>
    obtain ⟨a, b, h', hp, e⟩ := ih
    obtain ⟨b', h'', e'⟩ := dbl h' (pole_ne t ht hp)
    refine ⟨_, b', h'', ?_, ?_⟩
    · rw [pow_succ, mul_comm]
      exact pole_dbl t ht (by positivity) hp
    · rw [pow_succ, mul_smul, two_smul, smul_add, e, e']

open WeierstrassCurve.Affine in
include ht in
lemma nontorsion [DecidableEq K] (h : (ell K).Nonsingular t w) (n : ℕ) (hn : 0 < n) :
    n • Point.some _ _ h ≠ 0 := by
  intro h0
  have fin : IsOfFinAddOrder (Point.some _ _ h) := isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, h0⟩
  have ninj : ¬ Function.Injective fun k : ℕ => k • Point.some _ _ h :=
    fun hi => (injective_nsmul_iff_not_isOfFinAddOrder.1 hi) fin
  have fs : (Set.range fun k : ℕ => k • Point.some _ _ h).Finite := by
    have := fin.finite_multiples
    refine this.subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, rfl⟩
  have : Function.Injective fun j : ℕ => (2 ^ j) • Point.some _ _ h := by
    intro i j hij
    obtain ⟨a, b, h', hp, e⟩ := iter t w ht h i
    obtain ⟨a', b', h'', hp', e'⟩ := iter t w ht h j
    have hij' : (2 ^ i) • Point.some _ _ h = (2 ^ j) • Point.some _ _ h := hij
    rw [e, e', Point.some.injEq] at hij'
    rw [hij'.1] at hp
    exact Nat.pow_right_injective le_rfl (pole_unique t ht hp hp')
  exact Set.infinite_range_of_injective this (fs.subset (by
    rintro _ ⟨j, rfl⟩
    exact ⟨2 ^ j, rfl⟩))
end torsion

section powers
/-- Overideals of powers of an invertible maximal ideal are powers. -/
lemma over_pow {A : Type} [CommRing A] [IsDomain A] {M M' : Ideal A} {a : A} (ha : a ≠ 0)
    (h : M' * M = Ideal.span {a}) (hM : M.IsMaximal) (n : ℕ) :
    ∀ I : Ideal A, M ^ n ≤ I → ∃ k, I = M ^ k := by
  have canc {I J : Ideal A} (hh : Ideal.span {a} * I ≤ Ideal.span {a} * J) : I ≤ J :=
    (Ideal.span_singleton_mul_right_mono ha).1 hh
  induction n with
  | zero => exact fun I hI => ⟨0, le_antisymm (by simp) hI⟩
  | succ n ih =>
    intro I hI
    by_cases ht : I = ⊤
    · exact ⟨0, by simpa using ht⟩
    obtain ⟨M₁, hM₁, hle⟩ := Ideal.exists_le_maximal I ht
    have : M ≤ M₁ := hM₁.isPrime.le_of_pow_le (hI.trans hle)
    have e : M = M₁ := hM.eq_of_le hM₁.ne_top this
    subst e
    have hdiv : M' * I ≤ Ideal.span {a} := h ▸ Ideal.mul_mono_right hle
    obtain ⟨J, hJ⟩ : ∃ J, M' * I = Ideal.span {a} * J :=
      ⟨Submodule.comap (LinearMap.mulLeft A a) (M' * I), by
        rw [Ideal.eq_span_singleton_mul]
        refine ⟨fun z hz => ?_, fun z hz => hz⟩
        obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 (hdiv hz)
        have hz' : a * w ∈ M' * I := by rw [mul_comm a w]; exact hz
        exact ⟨w, hz', mul_comm _ _⟩⟩
    have e1 : I = M * J := by
      have : Ideal.span {a} * I = Ideal.span {a} * (M * J) := by
        calc _ = M * (M' * I) := by rw [← h]; ac_rfl
          _ = _ := by rw [hJ]; ac_rfl
      exact le_antisymm (canc this.le) (canc this.ge)
    obtain ⟨k, hk⟩ := ih J (canc (by
      calc _ = M' * M ^ (n + 1) := by rw [← h, pow_succ]; ac_rfl
        _ ≤ M' * I := Ideal.mul_mono_right hI
        _ = _ := hJ))
    exact ⟨k + 1, by rw [e1, hk, pow_succ']⟩

open WeierstrassCurve.Affine CoordinateRing in
/-- A nontorsion point is not cut out set-theoretically by one function. -/
lemma not_principal {F : Type} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F} {a b : F}
    (h : W.Nonsingular a b) (nt : ∀ n : ℕ, 0 < n → n • Point.some _ _ h ≠ 0)
    (g : W.CoordinateRing) (hg : g ∈ XYIdeal W a (C b)) (n n' : ℕ)
    (h1 : XClass W a ^ n ∈ Ideal.span {g}) (h2 : YClass W (C b) ^ n' ∈ Ideal.span {g}) : False := by
  have hq := quotientXYIdealEquiv (W' := W) (x := a) (y := C b) h.1
  have hM : (XYIdeal W a (C b)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (hq.toMulEquiv.isField (Field.toIsField F))
  obtain ⟨m, hm⟩ : ∃ m, XYIdeal W a (C b) ^ m ≤ Ideal.span {g} := by
    apply Ideal.exists_pow_le_of_le_radical_of_fg
    · rw [XYIdeal, Ideal.span_le]
      rintro z (rfl | rfl)
      · exact ⟨n, h1⟩
      · exact ⟨n', h2⟩
    · exact ⟨{XClass W a, YClass W (C b)}, by simp [XYIdeal]⟩
  obtain ⟨k, hk⟩ := over_pow (XClass_ne_zero a) (XYIdeal_neg_mul h) hM m _ hm
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero, Ideal.mem_bot] at h1
    exact pow_ne_zero n (XClass_ne_zero a) h1
  have hk0 : 0 < k := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    rw [pow_zero, Ideal.one_eq_top] at hk
    exact hM.ne_top (top_le_iff.1 (hk ▸ (Ideal.span_singleton_le_iff_mem _).2 hg))
  refine nt k hk0 ((Point.toClass_eq_zero _).1 ?_)
  rw [map_nsmul, Point.toClass_some]
  have : ClassGroup.mk W.FunctionField (XYIdeal' (W := W) h ^ k) = 1 := by
    refine (ClassGroup.mk_eq_one_of_coe_ideal (I' := XYIdeal W a (C b) ^ k) ?_).2 ⟨g, hg0, hk.symm⟩
    rw [Units.val_pow_eq_pow_val, XYIdeal'_eq, FractionalIdeal.coeIdeal_pow]
  rw [map_pow] at this
  exact this
end powers

section local_part
variable {K : Type} [Field K] [CharP K 2]

/-- Evaluation at the vertex. -/
noncomputable def nu (K : Type) [Field K] : R K →+* K :=
  AdjoinRoot.lift (eval₂RingHom (evalRingHom 0) 0) 0 (by
    have e : (surf K).polynomial = X ^ 2 + C (C X * X) * X - C (X ^ 3 + C (X ^ 6)) := by
      simp [WeierstrassCurve.Affine.polynomial, surf]
    rw [e]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom,
      coe_evalRingHom, eval_X, eval_pow]
    simp)

omit [CharP K 2] in
lemma near_vertex (s : R K) : s - algebraMap K (R K) (nu K s) ∈ vertex K := by
  have hT : T K ∈ vertex K := Ideal.subset_span (by simp)
  have hx : x K ∈ vertex K := Ideal.subset_span (by simp)
  have hy : y K ∈ vertex K := Ideal.subset_span (by simp)
  have key : ∀ s : R K, ∃ c : K, s - algebraMap K (R K) c ∈ vertex K := by
    intro s
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
    refine ⟨((p.coeff 0).coeff 0).coeff 0, ?_⟩
    have pe : p - C (C (C (((p.coeff 0).coeff 0).coeff 0))) = divX p * X +
        (C (divX (p.coeff 0)) * C X + C (C (divX ((p.coeff 0).coeff 0))) * C (C X)) := by
      conv_lhs => rw [← divX_mul_X_add p, ← divX_mul_X_add (p.coeff 0),
        ← divX_mul_X_add ((p.coeff 0).coeff 0)]
      simp
      ring
    have e : AdjoinRoot.mk (surf K).polynomial p - algebraMap K (R K) (((p.coeff 0).coeff 0).coeff 0) =
        AdjoinRoot.mk _ (divX p) * y K +
          (AdjoinRoot.mk _ (C (divX (p.coeff 0))) * x K +
            AdjoinRoot.mk _ (C (C (divX ((p.coeff 0).coeff 0)))) * T K) := by
      have := congrArg (AdjoinRoot.mk (surf K).polynomial) pe
      rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul] at this
      exact this
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ hy)
      (add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hT))
  obtain ⟨c, hc⟩ := key s
  have hle : vertex K ≤ RingHom.ker (nu K) := by
    rw [vertex, Ideal.span_le]
    rintro z (rfl | rfl | rfl) <;> simp [nu, T, x, y, RingHom.mem_ker]
  have h0 : nu K (s - algebraMap K (R K) c) = 0 := hle hc
  have h1 : nu K (algebraMap K (R K) c) = c := by
    have : algebraMap K (R K) c = AdjoinRoot.mk (surf K).polynomial (C (C (C c))) := rfl
    rw [this]
    simp [nu]
  rw [map_sub, h1, sub_eq_zero] at h0
  rwa [h0]

omit [CharP K 2] in
lemma vertex_ker : vertex K = RingHom.ker (nu K) := by
  apply le_antisymm
  · rw [vertex, Ideal.span_le]
    rintro z (rfl | rfl | rfl) <;> simp [nu, T, x, y, RingHom.mem_ker]
  · intro s hs
    have := near_vertex s
    rw [(RingHom.mem_ker).1 hs, map_zero, sub_zero] at this
    exact this

omit [CharP K 2] in
lemma vertex_max : (vertex K).IsMaximal := by
  rw [vertex_ker]
  refine RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap K (R K) c, ?_⟩
  have : algebraMap K (R K) c = AdjoinRoot.mk (surf K).polynomial (C (C (C c))) := rfl
  rw [this]
  simp [nu]

/-- The coordinate ring of the elliptic curve. -/
abbrev A (K : Type) [Field K] : Type := (ell K).CoordinateRing

/-- x-coordinate on the elliptic curve. -/
noncomputable def xA (K : Type) [Field K] : A K := AdjoinRoot.mk _ (C X)
/-- y-coordinate on the elliptic curve. -/
noncomputable def yA (K : Type) [Field K] : A K := AdjoinRoot.mk _ X

omit [CharP K 2] in
lemma relA : yA K ^ 2 + xA K * yA K = xA K ^ 3 + 1 := by
  have h : AdjoinRoot.mk (ell K).polynomial (ell K).polynomial = 0 := AdjoinRoot.mk_self
  have e : (ell K).polynomial = X ^ 2 + C X * X - C (X ^ 3 + 1) := by
    simp [WeierstrassCurve.Affine.polynomial, ell]
  have h' : AdjoinRoot.mk (ell K).polynomial (X ^ 2 + C X * X - C (X ^ 3 + 1)) = 0 := e ▸ h
  simp only [map_sub, map_add, map_mul, map_pow, map_one] at h'
  rw [← sub_eq_zero]
  exact h'

/-- The cone structure: x ↦ x T², y ↦ y T³. -/
noncomputable def theta (K : Type) [Field K] : R K →+* (A K)[X] :=
  AdjoinRoot.lift (eval₂RingHom (mapRingHom (algebraMap K (A K))) (C (xA K) * X ^ 2))
    (C (yA K) * X ^ 3) (by
    have e : (surf K).polynomial = X ^ 2 + C (C X * X) * X - C (X ^ 3 + C (X ^ 6)) := by
      simp [WeierstrassCurve.Affine.polynomial, surf]
    rw [e]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_pow]
    have := congrArg (C : A K → (A K)[X]) (relA (K := K))
    simp only [map_add, map_mul, map_pow, map_one] at this
    linear_combination X ^ 6 * this)

omit [CharP K 2] in
lemma theta_T : theta K (T K) = X := by simp [theta, T]
omit [CharP K 2] in
lemma theta_x : theta K (x K) = C (xA K) * X ^ 2 := by simp [theta, x]
omit [CharP K 2] in
lemma theta_y : theta K (y K) = C (yA K) * X ^ 3 := by simp [theta, y]
omit [CharP K 2] in
lemma theta_c (c : K) : theta K (algebraMap K (R K) c) = C (algebraMap K (A K) c) := by
  have : algebraMap K (R K) c = AdjoinRoot.mk (surf K).polynomial (C (C (C c))) := rfl
  rw [this]
  simp [theta]

omit [CharP K 2] in
lemma theta_coeff (s : R K) : (theta K s).coeff 0 = algebraMap K (A K) (nu K s) := by
  have h : vertex K ≤ RingHom.ker ((constantCoeff (R := A K)).comp (theta K)) := by
    rw [vertex, Ideal.span_le]
    rintro z (rfl | rfl | rfl)
    · simp [RingHom.mem_ker, theta_T]
    · simp [RingHom.mem_ker, theta_x]
    · simp [RingHom.mem_ker, theta_y]
  have := h (near_vertex s)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at this
  simpa [theta_c] using this

omit [CharP K 2] in
lemma trail (s : R K) (hs : nu K s ≠ 0) :
    (theta K s).trailingCoeff = algebraMap K (A K) (nu K s) := by
  have h0 : (theta K s).coeff 0 ≠ 0 := by
    rw [theta_coeff]
    simpa using hs
  rw [trailingCoeff, Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero h0), theta_coeff]

omit [CharP K 2] in
lemma trail_mono (a : A K) (n : ℕ) : (C a * X ^ n).trailingCoeff = a := by
  rw [C_mul_X_pow_eq_monomial]
  by_cases h : a = 0
  · simp [h]
  · rw [trailingCoeff, natTrailingDegree_monomial h, coeff_monomial, if_pos rfl]

variable (t w : K) (hw : w ^ 2 + t * w = t ^ 3 + 1)

/-- The ideal of the point (t, w) on the elliptic curve. -/
noncomputable def pt : Ideal (A K) :=
  Ideal.span {xA K - algebraMap K (A K) t, yA K - algebraMap K (A K) w}

omit [CharP K 2] in
lemma theta_ruling : ruling K t w ≤ ((pt t w).map (C : A K →+* (A K)[X])).comap (theta K) := by
  rw [ruling, Ideal.span_le]
  rintro z (rfl | rfl)
  · change theta K _ ∈ (pt t w).map (C : A K →+* (A K)[X])
    rw [map_sub, map_mul, map_pow, theta_x, theta_T, theta_c, ← sub_mul, ← C_sub]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))
  · change theta K _ ∈ (pt t w).map (C : A K →+* (A K)[X])
    rw [map_sub, map_mul, map_pow, theta_y, theta_T, theta_c, ← sub_mul, ← C_sub]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (by simp)))

omit [CharP K 2] in
include hw in
lemma ruling_quot : Nonempty ((R K ⧸ ruling K t w) ≃ₐ[K] K[X]) := by
  have e : ruling K t w = WeierstrassCurve.Affine.CoordinateRing.XYIdeal (surf K)
      (C t * X ^ 2) (C (C w * X ^ 3)) := by
    rw [ruling, WeierstrassCurve.Affine.CoordinateRing.XYIdeal]
    have h1 : x K - algebraMap K (R K) t * T K ^ 2 =
        WeierstrassCurve.Affine.CoordinateRing.XClass (surf K) (C t * X ^ 2) := by
      rw [WeierstrassCurve.Affine.CoordinateRing.XClass]
      simp only [map_sub, map_mul, map_pow]
      rfl
    have h2 : y K - algebraMap K (R K) w * T K ^ 3 =
        WeierstrassCurve.Affine.CoordinateRing.YClass (surf K) (C (C w * X ^ 3)) := by
      rw [WeierstrassCurve.Affine.CoordinateRing.YClass]
      simp only [map_sub, map_mul, map_pow]
      rfl
    rw [h1, h2]
  have h : ((surf K).polynomial.eval (C (C w * X ^ 3))).eval (C t * X ^ 2) = 0 := by
    have := congrArg (C : K → K[X]) hw
    simp only [map_add, map_mul, map_pow, map_one] at this
    simp only [WeierstrassCurve.Affine.polynomial, surf]
    simp
    linear_combination X ^ 6 * this
  have f := WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv h
  rw [e]
  exact ⟨f.restrictScalars K⟩

omit [CharP K 2] in
lemma ruling_le : ruling K t w ≤ vertex K := by
  have hT : T K ∈ vertex K := Ideal.subset_span (by simp)
  have hx : x K ∈ vertex K := Ideal.subset_span (by simp)
  have hy : y K ∈ vertex K := Ideal.subset_span (by simp)
  rw [ruling, Ideal.span_le]
  rintro z (rfl | rfl)
  · exact sub_mem hx (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hT 2 (by norm_num)))
  · exact sub_mem hy (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hT 3 (by norm_num)))

omit [CharP K 2] in
/-- Lowest homogeneous parts: a local set-theoretic equation gives one on the curve. -/
lemma lowest {α s g h : R K} {a : A K} {n m : ℕ} (hα : theta K α = C a * X ^ m)
    (hs : nu K s ≠ 0) (e : α ^ n * s = g * h) :
    a ^ n ∈ Ideal.span {(theta K g).trailingCoeff} := by
  have hp : (theta K α) ^ n = C (a ^ n) * X ^ (m * n) := by
    rw [hα, mul_pow, ← C_pow, ← pow_mul]
  have := congrArg (fun z => (theta K z).trailingCoeff) e
  simp only [map_mul, map_pow (theta K), hp] at this
  rw [trailingCoeff_mul (C (a ^ n) * X ^ (m * n)), trail_mono, trailingCoeff_mul (theta K g),
    trail s hs] at this
  have u : IsUnit (algebraMap K (A K) (nu K s)) := (IsUnit.mk0 _ hs).map _
  rw [Ideal.mem_span_singleton]
  exact (u.dvd_mul_right).1 ⟨_, this⟩

omit [CharP K 2] in
include hw in
lemma local_part (nt : ∀ g ∈ pt t w, ∀ n n', (xA K - algebraMap K (A K) t) ^ n ∈ Ideal.span {g} →
      (yA K - algebraMap K (A K) w) ^ n' ∈ Ideal.span {g} → False)
    (hm : (vertex K).IsMaximal) (g : Localization.AtPrime (vertex K)) :
    (Ideal.span {g}).radical ≠
      (ruling K t w).map (algebraMap (R K) (Localization.AtPrime (vertex K))) := by
  intro hrad
  have hP : (ruling K t w).IsPrime := by
    obtain ⟨f⟩ := ruling_quot t w hw
    have : IsDomain (R K ⧸ ruling K t w) := f.toMulEquiv.isDomain _
    exact (Ideal.Quotient.isDomain_iff_prime _).1 this
  have hle := ruling_le t w
  have inj : Function.Injective (algebraMap (R K) (Localization.AtPrime (vertex K))) :=
    IsLocalization.injective _ (vertex K).primeCompl_le_nonZeroDivisors
  have nuc (s : (vertex K).primeCompl) : nu K s ≠ 0 := fun h => s.2 (by
    exact (vertex_ker (K := K)).ge h)
  obtain ⟨⟨g₀, s₀⟩, hg⟩ := IsLocalization.surj (vertex K).primeCompl g
  have hg0 : g₀ ∈ ruling K t w := by
    have h1 : algebraMap (R K) (Localization.AtPrime (vertex K)) g₀ ∈
        (ruling K t w).map (algebraMap (R K) (Localization.AtPrime (vertex K))) := by
      rw [← hrad, ← hg]
      exact Ideal.mul_mem_right _ _ (Ideal.le_radical (Ideal.mem_span_singleton_self g))
    obtain ⟨⟨⟨a, ha⟩, s⟩, h2⟩ := (IsLocalization.mem_map_algebraMap_iff (vertex K).primeCompl _).1 h1
    rw [← map_mul] at h2
    have h3 : g₀ * s = a := inj h2
    refine (hP.mem_or_mem (h3 ▸ ha : g₀ * (s : R K) ∈ ruling K t w)).resolve_right fun h => ?_
    exact s.2 (hle h)
  have down (α : R K) (hα : α ∈ ruling K t w) :
      ∃ n, ∃ s h : R K, nu K s ≠ 0 ∧ α ^ n * s = g₀ * h := by
    have h1 : algebraMap (R K) (Localization.AtPrime (vertex K)) α ∈ (Ideal.span {g}).radical := by
      rw [hrad]; exact Ideal.mem_map_of_mem _ hα
    obtain ⟨n, hn⟩ := h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 hn
    obtain ⟨⟨b₀, s₁⟩, hb'⟩ := IsLocalization.surj (vertex K).primeCompl b
    refine ⟨n, s₀ * s₁, b₀, ?_, inj ?_⟩
    · rw [map_mul]
      exact mul_ne_zero (nuc s₀) (nuc s₁)
    · simp only [map_mul, map_pow]
      rw [hb, ← hg, ← hb']
      ring
  obtain ⟨n, s, h, hs, e⟩ := down (x K - algebraMap K (R K) t * T K ^ 2)
    (Ideal.subset_span (by simp))
  obtain ⟨n', s', h', hs', e'⟩ := down (y K - algebraMap K (R K) w * T K ^ 3)
    (Ideal.subset_span (by simp))
  refine nt (theta K g₀).trailingCoeff ?_ n n' (lowest (m := 2) ?_ hs e) (lowest (m := 3) ?_ hs' e')
  · exact Ideal.mem_map_C_iff.1 (theta_ruling t w hg0) _
  · rw [map_sub, map_mul, map_pow, theta_x, theta_T, theta_c, ← sub_mul, ← C_sub]
  · rw [map_sub, map_mul, map_pow, theta_y, theta_T, theta_c, ← sub_mul, ← C_sub]
end local_part

section final
open WeierstrassCurve.Affine CoordinateRing in
lemma no_equation {K : Type} [Field K] [CharP K 2] (t w : K)
    (ht : ∀ p : (ZMod 2)[X], p ≠ 0 → p.eval₂ (ZMod.castHom (dvd_refl 2) K) t ≠ 0)
    (hw : w ^ 2 + t * w = t ^ 3 + 1) :
    ∀ g ∈ pt t w, ∀ n n', (xA K - algebraMap K (A K) t) ^ n ∈ Ideal.span {g} →
      (yA K - algebraMap K (A K) w) ^ n' ∈ Ideal.span {g} → False := by
  classical
  have t0 : t ≠ 0 := by
    have := ht X X_ne_zero
    rwa [eval₂_X] at this
  have h := ell_ns hw t0
  have e1 : XClass (ell K) t = xA K - algebraMap K (A K) t := by
    rw [XClass]
    simp only [map_sub]
    rfl
  have e2 : YClass (ell K) (C w) = yA K - algebraMap K (A K) w := by
    rw [YClass]
    simp only [map_sub]
    rfl
  intro g hg n n' h1 h2
  refine not_principal h (nontorsion t w ht h) g ?_ n n' ?_ ?_
  · rw [XYIdeal, e1, e2]; exact hg
  · rw [e1]; exact h1
  · rw [e2]; exact h2

lemma exists_field : ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : IsAlgClosed K) (t w : K),
    (∀ p : (ZMod 2)[X], p ≠ 0 → p.eval₂ (ZMod.castHom (dvd_refl 2) K) t ≠ 0) ∧
      w ^ 2 + t * w = t ^ 3 + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := RatFunc (ZMod 2)
  let K := AlgebraicClosure F
  let j : (ZMod 2)[X] →+* K := (algebraMap F K).comp (algebraMap (ZMod 2)[X] F)
  have hj : Function.Injective j :=
    (algebraMap F K).injective.comp (IsFractionRing.injective (ZMod 2)[X] F)
  have cp : CharP K 2 := charP_of_injective_ringHom (f := j.comp C) (by
    rw [RingHom.coe_comp]; exact hj.comp C_injective) 2
  let t : K := j X
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (X ^ 2 + C t * X + C (-(t ^ 3 + 1)) : K[X]) (by
    have : (X ^ 2 + C t * X + C (-(t ^ 3 + 1)) : K[X]) = C 1 * X ^ 2 + C t * X + C (-(t ^ 3 + 1)) := by
      simp
    rw [this, degree_quadratic one_ne_zero]
    norm_num)
  refine ⟨K, inferInstance, cp, inferInstance, t, w, ?_, ?_⟩
  · intro p hp h
    have e : eval₂RingHom (ZMod.castHom (dvd_refl 2) K) t = j := by
      apply Polynomial.ringHom_ext'
      · exact Subsingleton.elim _ _
      · simp [t]
    apply hp
    apply hj
    rw [← e, map_zero]
    exact h
  · simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hw
    linear_combination hw
end final

end OMA.P_mo_127789

open Polynomial OMA.S_mo_127789 OMA.P_mo_127789 in
theorem OMA.solution : type_of% @OMA.S_mo_127789.main := by
  refine ⟨exists_field, ?_⟩
  intro K _ _ t w ht hw
  exact ⟨rel, inferInstance, normal, ruling_quot t w hw, ruling_le t w, vertex_max,
    local_part t w hw (no_equation t w ht hw) vertex_max⟩
