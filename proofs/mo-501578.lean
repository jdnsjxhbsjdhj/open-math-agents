import OMAStatements.S_mo_501578

/-!
# Disproof of mo-501578: Representability criterion for functors coarsely represented

We construct a counterexample over `S₀ = Spec(k₀)` where `k₀ = AlgebraicClosure (ZMod 2)`:
a Zariski sheaf `F : (Over S₀)ᵒᵖ ⥤ Type 0` (the affine line with countably many origins `0ₙ`
glued along `𝔾ₘ` via the `2^(n+1)`-power Frobenius `aₙ|_V = b^(2^(n+1))`) admitting a Zariski
open covering by subfunctors `Fₙ` each coarsely represented by `𝔸¹_{k₀}`, yet `F` itself is not
coarsely representable by any scheme over `S₀`.
-/

namespace OMA_mo_501578_Proof

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial OMA.S_mo_501578

/-! ### Part 1: Characteristic-2 polynomial and Frobenius helpers -/

private def qpow (n : ℕ) : ℕ := 2 ^ (n + 1)

private lemma qpow_pos (n : ℕ) : 0 < qpow n := by
  unfold qpow; positivity

private lemma pow_two_pow_add {R : Type*} [CommRing R] [CharP R 2] (m : ℕ) (x y : R) :
    (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_mul, ih, sq, mul_add, add_mul, add_mul]
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hmid : x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m = 0 := by
      have : x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m =
          (2 : R) * (x ^ 2 ^ m * y ^ 2 ^ m) := by ring
      rw [this, h2, zero_mul]
    calc
      x ^ 2 ^ m * x ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m +
          (x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * y ^ 2 ^ m)
        = (x ^ 2 ^ m * x ^ 2 ^ m + y ^ 2 ^ m * y ^ 2 ^ m) +
            (x ^ 2 ^ m * y ^ 2 ^ m + y ^ 2 ^ m * x ^ 2 ^ m) := by ring
      _ = x ^ 2 ^ m * x ^ 2 ^ m + y ^ 2 ^ m * y ^ 2 ^ m := by rw [hmid, add_zero]
      _ = (x ^ 2 ^ m) ^ 2 + (y ^ 2 ^ m) ^ 2 := by rw [sq, sq]
      _ = x ^ (2 ^ m * 2) + y ^ (2 ^ m * 2) := by rw [← pow_mul, ← pow_mul]

private lemma pow_two_pow_sum {R : Type*} [CommRing R] [CharP R 2] {ι : Type*}
    (s : Finset ι) (f : ι → R) (m : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ m) = ∑ i ∈ s, (f i) ^ (2 ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero m (by norm_num : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pow_two_pow_add, ih, Finset.sum_insert ha]

private lemma pow_two_pow_inj {K : Type*} [Field K] [CharP K 2] (m : ℕ) {x y : K}
    (h : x ^ (2 ^ m) = y ^ (2 ^ m)) : x = y := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ z : K, -z = z := fun z => by
    have : z + z = 0 := by
      have : z + z = (2 : K) * z := by ring
      rw [this, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  have hsub : (x - y) ^ (2 ^ m) = 0 := by
    rw [sub_eq_add_neg, hneg, pow_two_pow_add, h]
    have : y ^ 2 ^ m + y ^ 2 ^ m = (2 : K) * y ^ 2 ^ m := by ring
    rw [this, h2, zero_mul]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

/-- The `qpow n`-th Frobenius endomorphism `a ↦ t^(2^(n+1))` on `K[X]`. -/
private def frobPoly {K : Type*} [Field K] (n : ℕ) : K[X] →+* K[X] :=
  Polynomial.eval₂RingHom C (X ^ qpow n)

private lemma frobPoly_C {K : Type*} [Field K] (n : ℕ) (c : K) :
    frobPoly n (C c) = C c := by
  simp [frobPoly]

private lemma frobPoly_X {K : Type*} [Field K] (n : ℕ) :
    frobPoly (K := K) n X = X ^ qpow n := by
  simp [frobPoly]

private lemma frobPoly_eq_sum {K : Type*} [Field K] (n : ℕ) (p : K[X]) :
    frobPoly n p = ∑ i ∈ p.support, C (p.coeff i) * X ^ (qpow n * i) := by
  conv_lhs => rw [p.as_sum_support]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, frobPoly_C, frobPoly_X, ← pow_mul]

private lemma coeff_frobPoly {K : Type*} [Field K] (n : ℕ) (p : K[X]) (j : ℕ) :
    (frobPoly n p).coeff j = if qpow n ∣ j then p.coeff (j / qpow n) else 0 := by
  rw [frobPoly_eq_sum, finsetSum_coeff]
  have hq : 0 < qpow n := qpow_pos n
  by_cases hd : qpow n ∣ j
  · rcases hd with ⟨m, rfl⟩
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hq]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp [coeff_C_mul]
      · intro i _ him
        have hne : qpow n * m ≠ qpow n * i := fun h => him (Nat.eq_of_mul_eq_mul_left hq h.symm)
        rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
      · intro h; exact absurd hm h
    · rw [notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : qpow n * m ≠ qpow n * i := fun h =>
        hm (Nat.eq_of_mul_eq_mul_left hq h.symm ▸ hi)
      rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : j ≠ qpow n * i := fun h => hd ⟨i, h⟩
    rw [coeff_C_mul, coeff_X_pow, if_neg hne, mul_zero]

private lemma frobPoly_injective {K : Type*} [Field K] (n : ℕ) :
    Function.Injective (frobPoly (K := K) n) := by
  intro p₁ p₂ h
  ext m
  have hc := congrArg (fun r : K[X] => r.coeff (qpow n * m)) h
  simp only [coeff_frobPoly, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_cancel_left _ (qpow_pos n)] at hc
  exact hc

private lemma natDegree_frobPoly {K : Type*} [Field K] (n : ℕ) (p : K[X]) :
    (frobPoly n p).natDegree = qpow n * p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · refine le_antisymm ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [coeff_frobPoly]
      split_ifs with hd
      · apply coeff_eq_zero_of_natDegree_lt
        rcases hd with ⟨m, rfl⟩
        rw [Nat.mul_div_cancel_left _ (qpow_pos n)]
        exact lt_of_mul_lt_mul_left hj (Nat.zero_le _)
      · rfl
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_frobPoly, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (qpow_pos n)]
      exact leadingCoeff_ne_zero.mpr hp

private lemma pow_qpow_mem_range_frobPoly {K : Type*} [Field K] [CharP K 2]
    (n : ℕ) (f : K[X]) :
    ∃ F : K[X], frobPoly n F = f ^ qpow n := by
  refine ⟨∑ i ∈ f.support, C (f.coeff i ^ qpow n) * X ^ i, ?_⟩
  conv_rhs => rw [f.as_sum_support]
  have hsum : (∑ i ∈ f.support, monomial i (f.coeff i)) ^ qpow n =
      ∑ i ∈ f.support, (monomial i (f.coeff i)) ^ qpow n := by
    unfold qpow; exact pow_two_pow_sum _ _ _
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial, mul_pow, map_mul, frobPoly_C,
    RingHom.map_pow (frobPoly n), frobPoly_X, C_pow, ← pow_mul, ← pow_mul, mul_comm i]

private lemma mem_range_frobPoly_of_dvd_sub {K : Type*} [Field K] (n r : ℕ) (P R : K[X])
    (hr : P.natDegree < qpow n * r)
    (hdvd : X ^ (qpow n * r) ∣ (P - frobPoly n R)) :
    ∃ P0 : K[X], frobPoly n P0 = P := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), C (P.coeff (qpow n * i)) * X ^ i, ?_⟩
  ext j
  rw [coeff_frobPoly]
  have hcoeff : ∀ m < qpow n * r, P.coeff m = (frobPoly n R).coeff m := by
    intro m hm
    rcases hdvd with ⟨Q, hQ⟩
    have h0 : (P - frobPoly n R).coeff m = 0 := by
      rw [hQ, coeff_X_pow_mul']
      exact if_neg (not_le.mpr hm)
    exact sub_eq_zero.mp (by simpa [coeff_sub] using h0)
  by_cases hd : qpow n ∣ j
  · rw [if_pos hd]
    rcases hd with ⟨m, rfl⟩
    rw [Nat.mul_div_cancel_left _ (qpow_pos n), finsetSum_coeff]
    by_cases hm : m < P.natDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp [coeff_C_mul]
      · intro i _ him
        rw [coeff_C_mul, coeff_X_pow, if_neg him.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr hm) h
    · rw [Finset.sum_eq_zero]
      · symm
        apply coeff_eq_zero_of_natDegree_lt
        have hle : P.natDegree + 1 ≤ m := Nat.le_of_not_lt hm
        have hq1 : 1 ≤ qpow n := qpow_pos n
        nlinarith
      · intro i hi
        have him : m ≠ i := ne_of_gt (lt_of_lt_of_le (Finset.mem_range.mp hi)
          (Nat.le_of_not_lt hm))
        rw [coeff_C_mul, coeff_X_pow, if_neg him, mul_zero]
  · rw [if_neg hd]
    by_cases hj : j ≤ P.natDegree
    · have hlt : j < qpow n * r := lt_of_le_of_lt hj hr
      rw [hcoeff j hlt, coeff_frobPoly, if_neg hd]
    · exact (coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hj)).symm

private lemma mem_range_frobPoly_of_mul {K : Type*} [Field K] (n : ℕ)
    (V P U : K[X]) (hV : V ≠ 0) (h : frobPoly n V * P = frobPoly n U) :
    ∃ P0 : K[X], frobPoly n P0 = P := by
  suffices ∀ d : ℕ, ∀ P U : K[X], P.natDegree ≤ d →
      frobPoly n V * P = frobPoly n U → ∃ P0, frobPoly n P0 = P by
    exact this P.natDegree P U le_rfl h
  intro d
  induction d with
  | zero =>
    intro P U hdeg _
    refine ⟨C (P.coeff 0), ?_⟩
    rw [frobPoly_C]
    exact (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)).symm
  | succ d ih =>
    intro P U hdeg hmul
    by_cases hP0 : P = 0
    · exact ⟨0, by simp [hP0]⟩
    · by_cases hlt : P.natDegree ≤ d
      · exact ih P U hlt hmul
      · have hPdeg : P.natDegree = d + 1 := Nat.le_antisymm hdeg (Nat.lt_of_not_le hlt)
        have hfv0 : frobPoly n V ≠ 0 := fun hfv =>
          hV (frobPoly_injective n (by simpa using hfv))
        have hdeg_eq : (frobPoly n V).natDegree + P.natDegree = (frobPoly n U).natDegree := by
          rw [← natDegree_mul hfv0 hP0, hmul]
        rw [natDegree_frobPoly, natDegree_frobPoly] at hdeg_eq
        have hdvd : qpow n ∣ P.natDegree := by
          refine ⟨U.natDegree - V.natDegree, ?_⟩
          have hle : V.natDegree ≤ U.natDegree := by
            have : qpow n * V.natDegree ≤ qpow n * U.natDegree := by omega
            exact Nat.le_of_mul_le_mul_left this (qpow_pos n)
          rw [Nat.mul_sub]
          omega
        rcases hdvd with ⟨m, hm⟩
        let lead : K[X] := C P.leadingCoeff * X ^ m
        have hlead : frobPoly n lead = C P.leadingCoeff * X ^ P.natDegree := by
          dsimp only [lead]
          rw [map_mul, map_pow, frobPoly_C, frobPoly_X, ← pow_mul, ← hm]
        let P' : K[X] := P - frobPoly n lead
        have hP'deg : P'.natDegree ≤ d := by
          have hlt' : P'.natDegree < P.natDegree := by
            by_cases hP'0 : P' = 0
            · rw [hP'0, natDegree_zero]; omega
            · refine lt_of_le_of_ne ?_ ?_
              · refine le_trans (natDegree_sub_le P (frobPoly n lead)) (max_le le_rfl ?_)
                rw [hlead]
                exact natDegree_C_mul_X_pow_le _ _
              · intro heq
                have hc : P'.coeff P.natDegree = 0 := by
                  dsimp only [P']
                  rw [coeff_sub, hlead, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one,
                    coeff_natDegree, sub_self]
                have hne : P'.coeff P'.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hP'0
                rw [heq] at hne
                exact hne hc
          omega
        have hmul' : frobPoly n V * P' = frobPoly n (U - V * lead) := by
          dsimp only [P']
          rw [mul_sub, hmul, ← map_mul, ← map_sub]
        rcases ih P' (U - V * lead) hP'deg hmul' with ⟨P0', hP0'⟩
        refine ⟨P0' + lead, ?_⟩
        rw [map_add, hP0']
        dsimp only [P']
        ring

private lemma const_of_mem_all_frob_fields {K : Type*} [Field K]
    (P Q : K[X]) (hQ : Q ≠ 0)
    (h : ∀ n : ℕ, ∃ U V : K[X], V ≠ 0 ∧ frobPoly n V * P = frobPoly n U * Q) :
    ∃ c : K, P = C c * Q := by
  classical
  let g := EuclideanDomain.gcd P Q
  have hg0 : g ≠ 0 := fun hg => hQ (zero_dvd_iff.mp (hg ▸ EuclideanDomain.gcd_dvd_right P Q))
  rcases EuclideanDomain.gcd_dvd_left P Q with ⟨P1, hP1⟩
  rcases EuclideanDomain.gcd_dvd_right P Q with ⟨Q1, hQ1⟩
  have hP1' : P = g * P1 := hP1
  have hQ1' : Q = g * Q1 := hQ1
  have hQ10 : Q1 ≠ 0 := fun h0 => hQ (by rw [hQ1', h0, mul_zero])
  let n := P.natDegree + Q.natDegree
  have hqn : P.natDegree + Q.natDegree < qpow n := by
    unfold qpow
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ]; omega
    omega
  rcases h n with ⟨U, V, hV0, hUV⟩
  let h_g := EuclideanDomain.gcd U V
  have hhg0 : h_g ≠ 0 := fun hg => hV0 (zero_dvd_iff.mp (hg ▸ EuclideanDomain.gcd_dvd_right U V))
  rcases EuclideanDomain.gcd_dvd_left U V with ⟨U1, hU1⟩
  rcases EuclideanDomain.gcd_dvd_right U V with ⟨V1, hV1⟩
  have hU1' : U = h_g * U1 := hU1
  have hV1' : V = h_g * V1 := hV1
  have hV10 : V1 ≠ 0 := fun h0 => hV0 (by rw [hV1', h0, mul_zero])
  have hcop2 : IsCoprime U1 V1 := by
    refine ⟨EuclideanDomain.gcdA U V, EuclideanDomain.gcdB U V, ?_⟩
    have hbez : h_g = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V :=
      EuclideanDomain.gcd_eq_gcd_ab U V
    have hmul : h_g * (EuclideanDomain.gcdA U V * U1 + EuclideanDomain.gcdB U V * V1) =
      h_g * 1 := by
      calc h_g * (EuclideanDomain.gcdA U V * U1 + EuclideanDomain.gcdB U V * V1)
        _ = (h_g * U1) * EuclideanDomain.gcdA U V + (h_g * V1) * EuclideanDomain.gcdB U V := by ring
        _ = U * EuclideanDomain.gcdA U V + V * EuclideanDomain.gcdB U V := by rw [← hU1', ← hV1']
        _ = h_g := hbez.symm
        _ = h_g * 1 := (mul_one h_g).symm
    exact mul_left_cancel₀ hhg0 hmul
  have hcop2f : IsCoprime (frobPoly n U1) (frobPoly n V1) := hcop2.map (frobPoly n)
  have hrel : frobPoly n V1 * P1 = frobPoly n U1 * Q1 := by
    have hfh0 : frobPoly n h_g ≠ 0 := fun h0 => hhg0 (frobPoly_injective n (by simpa using h0))
    have hbig : (frobPoly n h_g * g) * (frobPoly n V1 * P1) =
        (frobPoly n h_g * g) * (frobPoly n U1 * Q1) := by
      calc (frobPoly n h_g * g) * (frobPoly n V1 * P1)
        _ = (frobPoly n h_g * frobPoly n V1) * (g * P1) := by ring
        _ = frobPoly n (h_g * V1) * P := by rw [← map_mul, ← hP1']
        _ = frobPoly n V * P := by rw [← hV1']
        _ = frobPoly n U * Q := hUV
        _ = frobPoly n (h_g * U1) * (g * Q1) := by rw [hU1', hQ1']
        _ = (frobPoly n h_g * g) * (frobPoly n U1 * Q1) := by rw [map_mul]; ring
    exact mul_left_cancel₀ (mul_ne_zero hfh0 hg0) hbig
  have hdvd_Q1 : frobPoly n V1 ∣ Q1 :=
    hcop2f.symm.dvd_of_dvd_mul_left ⟨P1, hrel.symm⟩
  have hV1deg0 : V1.natDegree = 0 := by
    have hle1 : (frobPoly n V1).natDegree ≤ Q1.natDegree :=
      natDegree_le_of_dvd hdvd_Q1 hQ10
    have hle2 : Q1.natDegree ≤ Q.natDegree := by
      rw [hQ1', natDegree_mul hg0 hQ10]; omega
    rw [natDegree_frobPoly] at hle1
    by_contra hne
    have h1 : 1 ≤ V1.natDegree := Nat.pos_of_ne_zero hne
    have h2 : qpow n ≤ qpow n * V1.natDegree := Nat.le_mul_of_pos_right _ h1
    omega
  have hU1deg0 : U1.natDegree = 0 := by
    by_cases hU10 : U1 = 0
    · simp [hU10]
    · have hP10 : P1 ≠ 0 := by
        intro h0
        have : frobPoly n U1 * Q1 = 0 := by rw [← hrel, h0, mul_zero]
        rcases mul_eq_zero.mp this with hfu | hq1
        · exact hU10 (frobPoly_injective n (by simpa using hfu))
        · exact hQ10 hq1
      have hdvd_P1 : frobPoly n U1 ∣ P1 :=
        hcop2f.dvd_of_dvd_mul_left ⟨Q1, hrel⟩
      have hle1 : (frobPoly n U1).natDegree ≤ P1.natDegree :=
        natDegree_le_of_dvd hdvd_P1 hP10
      have hle2 : P1.natDegree ≤ P.natDegree := by
        rw [hP1', natDegree_mul hg0 hP10]; omega
      rw [natDegree_frobPoly] at hle1
      by_contra hne
      have h1 : 1 ≤ U1.natDegree := Nat.pos_of_ne_zero hne
      have h2 : qpow n ≤ qpow n * U1.natDegree := Nat.le_mul_of_pos_right _ h1
      omega
  have hU1C : U1 = C (U1.coeff 0) := eq_C_of_natDegree_eq_zero hU1deg0
  have hV1C : V1 = C (V1.coeff 0) := eq_C_of_natDegree_eq_zero hV1deg0
  have hv0 : V1.coeff 0 ≠ 0 := fun h0 => hV10 (by rw [hV1C, h0, map_zero])
  refine ⟨U1.coeff 0 * (V1.coeff 0)⁻¹, ?_⟩
  rw [hU1C, hV1C, frobPoly_C, frobPoly_C] at hrel
  have hP1eq : P1 = C (U1.coeff 0 * (V1.coeff 0)⁻¹) * Q1 := by
    have hmul : C (V1.coeff 0) * P1 =
        C (V1.coeff 0) * (C (U1.coeff 0 * (V1.coeff 0)⁻¹) * Q1) := by
      rw [hrel, ← mul_assoc, ← map_mul]
      have : V1.coeff 0 * (U1.coeff 0 * (V1.coeff 0)⁻¹) = U1.coeff 0 := by field_simp [hv0]
      rw [this]
    exact mul_left_cancel₀ (C_ne_zero.mpr hv0) hmul
  calc P = g * P1 := hP1'
    _ = g * (C (U1.coeff 0 * (V1.coeff 0)⁻¹) * Q1) := by rw [hP1eq]
    _ = C (U1.coeff 0 * (V1.coeff 0)⁻¹) * (g * Q1) := by ring
    _ = C (U1.coeff 0 * (V1.coeff 0)⁻¹) * Q := by rw [← hQ1']

/-! ### Part 2: The counterexample functor `F`, open cover `Fₙ`, and sheafiness -/

def k0 : Type 0 := AlgebraicClosure (ZMod 2)
instance : Field k0 := inferInstanceAs (Field (AlgebraicClosure (ZMod 2)))
instance : IsAlgClosed k0 := inferInstanceAs (IsAlgClosed (AlgebraicClosure (ZMod 2)))
instance : CharP k0 2 := inferInstanceAs (CharP (AlgebraicClosure (ZMod 2)) 2)

abbrev kRing : CommRingCat.{0} := CommRingCat.of k0
abbrev S0 : Scheme.{0} := Spec kRing

/-- Sections of our counterexample functor `F` over an `S0`-scheme `T`. -/
structure FObj (T : Over S0) where
  V : T.left.Opens
  b : Γ(T.left, V)
  U : ℕ → T.left.Opens
  hcov : ⨆ n, U n = ⊤
  hV_le : ∀ n, V ≤ U n
  hdisj : ∀ n m, n ≠ m → U n ⊓ U m = V
  a : ∀ n, Γ(T.left, U n)
  hbasic : ∀ n, T.left.basicOpen (a n) = V
  hpow : ∀ n, T.left.presheaf.map (homOfLE (hV_le n)).op (a n) = b ^ qpow n

private lemma FObj.ext' {T : Over S0} {x y : FObj T}
    (hV : x.V = y.V) (hU : x.U = y.U)
    (hb : T.left.presheaf.map (eqToHom hV.symm).op x.b = y.b)
    (ha : ∀ n, T.left.presheaf.map (eqToHom (congrFun hU.symm n)).op (x.a n) = y.a n) :
    x = y := by
  cases x with
  | mk V b U hcov hV_le hdisj a hbasic hpow =>
    cases y with
    | mk V' b' U' hcov' hV_le' hdisj' a' hbasic' hpow' =>
      dsimp only at hV hU hb ha
      subst hV
      subst hU
      have hb' : b = b' := by simpa using hb
      have ha' : a = a' := funext fun n => by simpa using ha n
      subst hb'
      subst ha'
      rfl

private lemma FObj.b_eq {T : Over S0} {x y : FObj T} (h : x = y) :
    T.left.presheaf.map (eqToHom (congrArg FObj.V h).symm).op x.b = y.b := by
  subst h; simp

private lemma FObj.a_eq {T : Over S0} {x y : FObj T} (h : x = y) (n : ℕ) :
    T.left.presheaf.map (eqToHom (congrArg (fun z : FObj T => z.U n) h).symm).op (x.a n) =
      y.a n := by
  subst h; simp

private lemma presheaf_map_eqToHom_rfl {X : Scheme.{0}} {U : X.Opens} (s : Γ(X, U)) :
    X.presheaf.map (eqToHom (rfl : U = U)).op s = s := by
  simp

private def FMap {T' T : Over S0} (f : T' ⟶ T) (x : FObj T) : FObj T' where
  V := f.left ⁻¹ᵁ x.V
  b := f.left.app x.V x.b
  U n := f.left ⁻¹ᵁ x.U n
  hcov := by rw [← Scheme.Hom.preimage_iSup, x.hcov, Scheme.Hom.preimage_top]
  hV_le n := fun _ hp => x.hV_le n hp
  hdisj n m hnm := by rw [← Scheme.Hom.preimage_inf, x.hdisj n m hnm]
  a n := f.left.app (x.U n) (x.a n)
  hbasic n := by rw [← Scheme.preimage_basicOpen, x.hbasic n]
  hpow n := by
    have hnat := ConcreteCategory.congr_hom
      (f.left.naturality (homOfLE (x.hV_le n)).op) (x.a n)
    simp only [ConcreteCategory.comp_apply] at hnat
    have heq : T'.left.presheaf.map
        ((TopologicalSpace.Opens.map f.left.base).map (homOfLE (x.hV_le n)).op.unop).op =
        T'.left.presheaf.map (homOfLE (fun _ hp => x.hV_le n hp)).op := rfl
    rw [heq] at hnat
    rw [← hnat, x.hpow n, map_pow]

private lemma FObj.ext_heq {T : Over S0} {x y : FObj T}
    (hV : x.V = y.V) (hU : x.U = y.U)
    (hb : HEq x.b y.b) (ha : ∀ n, HEq (x.a n) (y.a n)) : x = y := by
  cases x with
  | mk V b U hcov hV_le hdisj a hbasic hpow =>
    cases y with
    | mk V' b' U' hcov' hV_le' hdisj' a' hbasic' hpow' =>
      dsimp only at hV hU hb ha
      subst hV
      subst hU
      have hb' : b = b' := eq_of_heq hb
      have ha' : a = a' := funext fun n => eq_of_heq (ha n)
      subst hb'
      subst ha'
      rfl

private lemma FMap_id {T : Over S0} (x : FObj T) : FMap (𝟙 T) x = x := by
  refine FObj.ext_heq rfl rfl ?_ ?_
  · refine heq_of_eq ?_
    change (Scheme.Hom.app (𝟙 T.left) x.V) x.b = x.b
    rw [Scheme.Hom.id_app]; rfl
  · intro n
    refine heq_of_eq ?_
    change (Scheme.Hom.app (𝟙 T.left) (x.U n)) (x.a n) = x.a n
    rw [Scheme.Hom.id_app]; rfl

private lemma FMap_comp {T'' T' T : Over S0} (g : T'' ⟶ T') (f : T' ⟶ T) (x : FObj T) :
    FMap (g ≫ f) x = FMap g (FMap f x) := by
  refine FObj.ext_heq rfl rfl ?_ ?_
  · refine heq_of_eq ?_
    change (Scheme.Hom.app (g.left ≫ f.left) x.V) x.b =
      g.left.app (f.left ⁻¹ᵁ x.V) (f.left.app x.V x.b)
    rw [Scheme.Hom.comp_app]; rfl
  · intro n
    refine heq_of_eq ?_
    change (Scheme.Hom.app (g.left ≫ f.left) (x.U n)) (x.a n) =
      g.left.app (f.left ⁻¹ᵁ x.U n) (f.left.app (x.U n) (x.a n))
    rw [Scheme.Hom.comp_app]; rfl

private def FFunctor : (Over S0)ᵒᵖ ⥤ Type 0 where
  obj T := FObj T.unop
  map f := TypeCat.ofHom (FMap f.unop)
  map_id T := by ext x; exact FMap_id x
  map_comp f g := by ext x; exact FMap_comp g.unop f.unop x

/-- The `n`-th open subfunctor `Fₙ ↪ F` selecting sections with `U n = ⊤`. -/
private def FnFunctor (n : ℕ) : (Over S0)ᵒᵖ ⥤ Type 0 where
  obj T := {x : FObj T.unop // x.U n = ⊤}
  map f := TypeCat.ofHom fun y => ⟨FMap f.unop y.val, by
    change f.unop.left ⁻¹ᵁ y.val.U n = ⊤
    rw [y.prop, Scheme.Hom.preimage_top]⟩
  map_id T := by
    ext y
    exact FMap_id y.val
  map_comp f g := by
    ext y
    exact FMap_comp g.unop f.unop y.val

private def fnIncl (n : ℕ) : FnFunctor n ⟶ FFunctor where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := by ext y; rfl

private lemma isZariskiOpenCovering_fn : IsZariskiOpenCovering S0 fnIncl := by
  refine ⟨fun n T y₁ y₂ h => Subtype.ext h, fun T x => ?_⟩
  refine ⟨x.U, x.hcov, fun n T' g => ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    change y.val = FMap g x at hy
    have hU := congrArg (fun z : FObj T' => z.U n) hy
    change y.val.U n = g.left ⁻¹ᵁ x.U n at hU
    rw [y.prop] at hU
    exact hU.symm
  · intro hpre
    exact ⟨⟨FMap g x, hpre⟩, rfl⟩

/-! #### Sheaf property of `FFunctor` -/

private lemma opens_ι_image_preimage_eq {X : Scheme.{0}} (W : X.Opens) (O : W.toScheme.Opens) :
    W.ι ⁻¹ᵁ (W.ι ''ᵁ O) = O :=
  Scheme.Hom.preimage_image_eq W.ι O

private lemma homOfLE_base_val {X : Scheme.{0}} {W₁ W₂ : X.Opens} (e : W₁ ≤ W₂)
    (r : W₁.toScheme) : W₂.ι.base ((X.homOfLE e).base r) = W₁.ι.base r := by
  have h := congrArg (fun f : W₁.toScheme ⟶ X => f.base r) (X.homOfLE_ι e)
  exact h

private lemma opens_ι_image_inf_eq {X : Scheme.{0}} (W₁ W₂ : X.Opens)
    (O₁ : W₁.toScheme.Opens) (O₂ : W₂.toScheme.Opens)
    (h : X.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁) ⁻¹ᵁ O₁ =
      X.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ⁻¹ᵁ O₂) :
    W₁.ι ⁻¹ᵁ (W₂.ι ''ᵁ O₂) ≤ O₁ := by
  intro p hp
  rcases hp with ⟨q, hq, hqp⟩
  have hmem : (W₁.ι.base p : X) ∈ W₁ ⊓ W₂ := ⟨p.2, hqp ▸ q.2⟩
  let r : (W₁ ⊓ W₂).toScheme := ⟨W₁.ι.base p, hmem⟩
  have hr1 : (X.homOfLE (inf_le_left : W₁ ⊓ W₂ ≤ W₁)).base r = p := by
    apply Subtype.ext
    exact homOfLE_base_val (inf_le_left : W₁ ⊓ W₂ ≤ W₁) r
  have hr2 : (X.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂)).base r = q := by
    apply Subtype.ext
    exact (homOfLE_base_val (inf_le_right : W₁ ⊓ W₂ ≤ W₂) r).trans hqp.symm
  have hr_in_O2 : r ∈ X.homOfLE (inf_le_right : W₁ ⊓ W₂ ≤ W₂) ⁻¹ᵁ O₂ := by
    change (X.homOfLE inf_le_right).base r ∈ O₂
    rw [hr2]; exact hq
  rw [← h] at hr_in_O2
  change (X.homOfLE inf_le_left).base r ∈ O₁ at hr_in_O2
  rwa [hr1] at hr_in_O2

/-- Transport a section from `Γ(X, W.ι ''ᵁ O)` to `Γ(↑W, O)` is an isomorphism. -/
private def openSecIso {X : Scheme.{0}} (W : X.Opens) (O : W.toScheme.Opens) :
    Γ(X, W.ι ''ᵁ O) ≅ Γ(W.toScheme, O) where
  hom := W.ι.appLE (W.ι ''ᵁ O) O (by rw [opens_ι_image_preimage_eq])
  inv := X.presheaf.map (homOfLE (le_rfl : W.ι ''ᵁ O ≤ W.ι ''ᵁ O)).op
  hom_inv_id := by
    rw [Scheme.Opens.ι_appLE]
    exact (X.presheaf.map_comp _ _).symm.trans (X.presheaf.map_id _)
  inv_hom_id := by
    rw [Scheme.Opens.ι_appLE]
    exact (X.presheaf.map_comp _ _).symm.trans (X.presheaf.map_id _)

private lemma openSecIso_hom_eq {X : Scheme.{0}} (W : X.Opens) (O : W.toScheme.Opens) :
    (openSecIso W O).hom = W.ι.appLE (W.ι ''ᵁ O) O (by rw [opens_ι_image_preimage_eq]) :=
  rfl

private lemma presheaf_map_comp_eq {X : Scheme.{0}} {U V W : X.Opens}
    (f : op U ⟶ op V) (g : op V ⟶ op W) (h : op U ⟶ op W) :
    X.presheaf.map f ≫ X.presheaf.map g = X.presheaf.map h := by
  rw [← X.presheaf.map_comp]
  congr 1

private lemma appLE_congr {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    (U : Y.Opens) (V : X.Opens) (h1 : V ≤ f₁ ⁻¹ᵁ U) (h2 : V ≤ f₂ ⁻¹ᵁ U) :
    f₁.appLE U V h1 = f₂.appLE U V h2 := by
  subst hf; rfl

private lemma homOfLE_app_openSecIso {X : Scheme.{0}} {W₁ W₂ : X.Opens} (e : W₁ ≤ W₂)
    (O : W₂.toScheme.Opens) (s : Γ(W₂.toScheme, O)) :
    (openSecIso W₁ (X.homOfLE e ⁻¹ᵁ O)).inv ((X.homOfLE e).app O s) =
      X.presheaf.map (homOfLE (by
        rintro _ ⟨r, hr, rfl⟩
        exact ⟨(X.homOfLE e).base r, hr, homOfLE_base_val e r⟩ :
          W₁.ι ''ᵁ (X.homOfLE e ⁻¹ᵁ O) ≤ W₂.ι ''ᵁ O)).op ((openSecIso W₂ O).inv s) := by
  have hle1 : X.homOfLE e ⁻¹ᵁ O ≤ (X.homOfLE e ≫ W₂.ι) ⁻¹ᵁ (W₂.ι ''ᵁ O) := by
    intro r hr
    change W₂.ι.base ((X.homOfLE e).base r) ∈ W₂.ι ''ᵁ O
    exact ⟨(X.homOfLE e).base r, hr, rfl⟩
  have hle2 : X.homOfLE e ⁻¹ᵁ O ≤ W₁.ι ⁻¹ᵁ (W₂.ι ''ᵁ O) := by
    rw [← X.homOfLE_ι e]; exact hle1
  have hcomp := appLE_congr (X.homOfLE_ι e) (W₂.ι ''ᵁ O) (X.homOfLE e ⁻¹ᵁ O) hle1 hle2
  have hL : (openSecIso W₂ O).hom ≫ (X.homOfLE e).app O =
      (X.homOfLE e ≫ W₂.ι).appLE (W₂.ι ''ᵁ O) (X.homOfLE e ⁻¹ᵁ O) hle1 := by
    have h := Scheme.Hom.appLE_comp_appLE (X.homOfLE e) W₂.ι (W₂.ι ''ᵁ O) O (X.homOfLE e ⁻¹ᵁ O)
      (by rw [opens_ι_image_preimage_eq]) le_rfl
    have hself : (X.homOfLE e).appLE O (X.homOfLE e ⁻¹ᵁ O) le_rfl = (X.homOfLE e).app O := by
      rw [Scheme.Hom.appLE]
      change (X.homOfLE e).app O ≫ (W₁.toScheme).presheaf.map (𝟙 _) = (X.homOfLE e).app O
      rw [(W₁.toScheme).presheaf.map_id, Category.comp_id]
    rw [hself] at h
    exact h
  rw [← hL] at hcomp
  have happ := ConcreteCategory.congr_hom hcomp ((openSecIso W₂ O).inv s)
  have hinv := ConcreteCategory.congr_hom (openSecIso W₂ O).inv_hom_id s
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at happ hinv
  rw [hinv] at happ
  rw [happ, Scheme.Opens.ι_appLE]
  dsimp only [openSecIso]
  have hle_im : W₁.ι ''ᵁ (X.homOfLE e ⁻¹ᵁ O) ≤ W₂.ι ''ᵁ O := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨(X.homOfLE e).base r, hr, homOfLE_base_val e r⟩
  exact ConcreteCategory.congr_hom
    (presheaf_map_comp_eq (homOfLE hle_im).op (homOfLE le_rfl).op (homOfLE hle_im).op)
    ((openSecIso W₂ O).inv s)

/-- Reusable helper: glue compatible open subsets `O i ⊆ W i` and sections `sec i ∈ Γ(W i, O i)`
along a Zariski open cover `W : ι → X.Opens`. -/
private lemma glueOpenSection {X : Scheme.{0}} {ι : Type 0} (W : ι → X.Opens)
    (O : ∀ i, (W i).toScheme.Opens)
    (sec : ∀ i, Γ((W i).toScheme, O i))
    (hO : ∀ i j, X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i) ⁻¹ᵁ O i =
      X.homOfLE (inf_le_right : W i ⊓ W j ≤ W j) ⁻¹ᵁ O j)
    (hsec : ∀ i j,
      (W i ⊓ W j).toScheme.presheaf.map (eqToHom (hO i j).symm).op
        ((X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).app (O i) (sec i)) =
      (X.homOfLE (inf_le_right : W i ⊓ W j ≤ W j)).app (O j) (sec j)) :
    let U : X.Opens := ⨆ i, (W i).ι ''ᵁ O i
    ∃ (hpre : ∀ i, (W i).ι ⁻¹ᵁ U = O i) (t : Γ(X, U)),
      ∀ i, (W i).toScheme.presheaf.map (eqToHom (hpre i).symm).op
        ((W i).ι.app U t) = sec i := by
  intro U
  have hpre : ∀ i, (W i).ι ⁻¹ᵁ U = O i := by
    intro i
    apply le_antisymm
    · rw [Scheme.Hom.preimage_iSup, iSup_le_iff]
      intro j
      exact opens_ι_image_inf_eq (W i) (W j) (O i) (O j) (hO i j)
    · rw [← opens_ι_image_preimage_eq (W i) (O i)]
      exact fun _ hp => le_iSup (fun j => (W j).ι ''ᵁ O j) i hp
  let Ufam : ι → X.Opens := fun i => (W i).ι ''ᵁ O i
  let sfam : ∀ i, Γ(X, Ufam i) := fun i => (openSecIso (W i) (O i)).inv (sec i)
  have hinf_eq : ∀ i j,
      Ufam i ⊓ Ufam j = (W i ⊓ W j).ι ''ᵁ (X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i) ⁻¹ᵁ O i) := by
    intro i j
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      have hmem : (W i).ι.base p ∈ W i ⊓ W j := ⟨p.2, hqp ▸ q.2⟩
      refine ⟨⟨(W i).ι.base p, hmem⟩, ?_, rfl⟩
      have : (X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).base ⟨(W i).ι.base p, hmem⟩ = p :=
        Subtype.ext (homOfLE_base_val _ _)
      change (X.homOfLE inf_le_left).base ⟨(W i).ι.base p, hmem⟩ ∈ O i
      rw [this]; exact hp
    · rintro ⟨r, hr, rfl⟩
      have hr2 : r ∈ X.homOfLE (inf_le_right : W i ⊓ W j ≤ W j) ⁻¹ᵁ O j := by
        rw [← hO i j]; exact hr
      exact ⟨⟨(X.homOfLE inf_le_left).base r, hr, homOfLE_base_val _ r⟩,
        ⟨(X.homOfLE inf_le_right).base r, hr2, homOfLE_base_val _ r⟩⟩
  have hcompat : X.presheaf.IsCompatible Ufam sfam := by
    intro i j
    have hinf_r : Ufam i ⊓ Ufam j =
        (W i ⊓ W j).ι ''ᵁ (X.homOfLE (inf_le_right : W i ⊓ W j ≤ W j) ⁻¹ᵁ O j) := by
      rw [hinf_eq i j, hO i j]
    have h1 := homOfLE_app_openSecIso (inf_le_left : W i ⊓ W j ≤ W i) (O i) (sec i)
    have h2 := homOfLE_app_openSecIso (inf_le_right : W i ⊓ W j ≤ W j) (O j) (sec j)
    have h3 := congrArg (openSecIso (W i ⊓ W j) _).inv (hsec i j)
    rw [h2] at h3
    have hL : (openSecIso (W i ⊓ W j) _).inv
        ((W i ⊓ W j).toScheme.presheaf.map (eqToHom (hO i j).symm).op
          ((X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).app (O i) (sec i))) =
        X.presheaf.map (eqToHom (congrArg ((W i ⊓ W j).ι ''ᵁ ·) (hO i j).symm)).op
          ((openSecIso (W i ⊓ W j) _).inv
            ((X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i)).app (O i) (sec i))) := by
      dsimp only [openSecIso]
      have hl : (X.presheaf.map ((Scheme.Hom.opensFunctor (W i ⊓ W j).ι).map (eqToHom (hO i
        j).symm)).op ≫
            X.presheaf.map (homOfLE le_rfl).op) =
          X.presheaf.map (eqToHom (congrArg ((W i ⊓ W j).ι ''ᵁ ·) (hO i j).symm)).op :=
        presheaf_map_comp_eq _ _ _
      have hr : (X.presheaf.map (homOfLE le_rfl).op ≫
            X.presheaf.map (eqToHom (congrArg ((W i ⊓ W j).ι ''ᵁ ·) (hO i j).symm)).op) =
          X.presheaf.map (eqToHom (congrArg ((W i ⊓ W j).ι ''ᵁ ·) (hO i j).symm)).op :=
        presheaf_map_comp_eq _ _ _
      exact ConcreteCategory.congr_hom (hl.trans hr.symm) _
    rw [hL, h1] at h3
    have hle_li : (W i ⊓ W j).ι ''ᵁ (X.homOfLE (inf_le_left : W i ⊓ W j ≤ W i) ⁻¹ᵁ O i) ≤
      Ufam i := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨(X.homOfLE inf_le_left).base r, hr, homOfLE_base_val _ r⟩
    have hle_rj : (W i ⊓ W j).ι ''ᵁ (X.homOfLE (inf_le_right : W i ⊓ W j ≤ W j) ⁻¹ᵁ O j) ≤
      Ufam j := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨(X.homOfLE inf_le_right).base r, hr, homOfLE_base_val _ r⟩
    have h3' := congrArg (X.presheaf.map (eqToHom hinf_r).op) h3
    have hL' : (X.presheaf.map (homOfLE hle_li).op ≫
          X.presheaf.map (eqToHom (congrArg ((W i ⊓ W j).ι ''ᵁ ·) (hO i j).symm)).op) ≫
          X.presheaf.map (eqToHom hinf_r).op =
        X.presheaf.map (TopologicalSpace.Opens.infLELeft (Ufam i) (Ufam j)).op := by
      rw [← X.presheaf.map_comp, ← X.presheaf.map_comp]; congr 1
    have hR' : X.presheaf.map (homOfLE hle_rj).op ≫ X.presheaf.map (eqToHom hinf_r).op =
        X.presheaf.map (TopologicalSpace.Opens.infLERight (Ufam i) (Ufam j)).op := by
      rw [← X.presheaf.map_comp]; congr 1
    exact (ConcreteCategory.congr_hom hL'.symm (sfam i)).trans
      (h3'.trans (ConcreteCategory.congr_hom hR' (sfam j)))
  have hsheaf : X.presheaf.IsSheaf := X.sheaf.property
  rcases hsheaf.isSheafUniqueGluing Ufam sfam hcompat with ⟨t, ht, _⟩
  refine ⟨hpre, t, fun i => ?_⟩
  have hti : X.presheaf.map (homOfLE (le_iSup Ufam i)).op t = sfam i := ht i
  have happ : (W i).toScheme.presheaf.map (eqToHom (hpre i).symm).op ((W i).ι.app U t) =
      (openSecIso (W i) (O i)).hom (X.presheaf.map (homOfLE (le_iSup Ufam i)).op t) := by
    rw [Scheme.Opens.ι_app, openSecIso_hom_eq, Scheme.Opens.ι_appLE]
    have hle_pre : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ U) ≤ U := by
      rw [hpre i]; exact le_iSup Ufam i
    have hl : X.presheaf.map (homOfLE hle_pre).op ≫
        X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map (eqToHom (hpre i).symm)).op =
        X.presheaf.map (homOfLE (le_iSup Ufam i)).op := presheaf_map_comp_eq _ _ _
    have hr : X.presheaf.map (homOfLE (le_iSup Ufam i)).op ≫ X.presheaf.map (homOfLE le_rfl).op =
        X.presheaf.map (homOfLE (le_iSup Ufam i)).op := presheaf_map_comp_eq _ _ _
    exact ConcreteCategory.congr_hom (hl.trans hr.symm) t
  rw [happ, hti]
  exact ConcreteCategory.congr_hom (openSecIso (W i) (O i)).inv_hom_id (sec i)

private lemma isZariskiSheaf_F : IsZariskiSheaf S0 FFunctor := by
  intro T ι W hW s_raw hcompat
  let s : ∀ i, FObj (openSubscheme T (W i)) := s_raw
  let X := T.left
  rcases glueOpenSection W (fun i => (s i).V) (fun i => (s i).b)
      (fun i j => congrArg FObj.V (hcompat i j))
      (fun i j => FObj.b_eq (hcompat i j)) with ⟨hV_pre, b, hb_res⟩
  let V : X.Opens := ⨆ i, (W i).ι ''ᵁ (s i).V
  have hglue_a : ∀ n, ∃ (hU_pre : ∀ i, (W i).ι ⁻¹ᵁ (⨆ j, (W j).ι ''ᵁ (s j).U n) = (s i).U n)
      (an : Γ(X, ⨆ j, (W j).ι ''ᵁ (s j).U n)),
      ∀ i, (W i).toScheme.presheaf.map (eqToHom (hU_pre i).symm).op
        ((W i).ι.app _ an) = (s i).a n := fun n =>
    glueOpenSection W (fun i => (s i).U n) (fun i => (s i).a n)
      (fun i j => congrArg (fun z : FObj _ => z.U n) (hcompat i j))
      (fun i j => FObj.a_eq (hcompat i j) n)
  let U : ℕ → X.Opens := fun n => ⨆ i, (W i).ι ''ᵁ (s i).U n
  let hU_pre : ∀ n i, (W i).ι ⁻¹ᵁ U n = (s i).U n := fun n => (hglue_a n).choose
  let a : ∀ n, Γ(X, U n) := fun n => (hglue_a n).choose_spec.choose
  have ha_res : ∀ n i,
      (W i).toScheme.presheaf.map (eqToHom (hU_pre n i).symm).op ((W i).ι.app (U n) (a n)) =
        (s i).a n := fun n => (hglue_a n).choose_spec.choose_spec
  have hcov : ⨆ n, U n = ⊤ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : x ∈ ⨆ i, W i := hW ▸ trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hx
      rcases hx with ⟨i, hxi⟩
      let p : (W i).toScheme := ⟨x, hxi⟩
      have hp : p ∈ ⨆ n, (s i).U n := (s i).hcov ▸ trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hp
      rcases hp with ⟨n, hpn⟩
      change x ∈ ⨆ n, U n
      rw [TopologicalSpace.Opens.mem_iSup]
      refine ⟨n, ?_⟩
      rw [TopologicalSpace.Opens.mem_iSup]
      exact ⟨i, ⟨p, hpn, rfl⟩⟩
  have hV_le : ∀ n, V ≤ U n := by
    intro n
    refine iSup_le fun i => le_trans ?_ (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, (s i).hV_le n hp, rfl⟩
  have hdisj : ∀ n m, n ≠ m → U n ⊓ U m = V := by
    intro n m hnm
    ext x
    have hx : x ∈ ⨆ i, W i := hW ▸ trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hx
    rcases hx with ⟨i, hxi⟩
    let p : (W i).toScheme := ⟨x, hxi⟩
    have h1 : x ∈ U n ↔ p ∈ (s i).U n := by
      have := SetLike.ext_iff.mp (hU_pre n i) p
      exact this
    have h2 : x ∈ U m ↔ p ∈ (s i).U m := by
      have := SetLike.ext_iff.mp (hU_pre m i) p
      exact this
    have h3 : x ∈ V ↔ p ∈ (s i).V := by
      have := SetLike.ext_iff.mp (hV_pre i) p
      exact this
    change (x ∈ U n ∧ x ∈ U m) ↔ x ∈ V
    rw [h1, h2, h3, ← (s i).hdisj n m hnm]
    rfl
  have hbasic : ∀ n, X.basicOpen (a n) = V := by
    intro n
    ext x
    have hx : x ∈ ⨆ i, W i := hW ▸ trivial
    rw [TopologicalSpace.Opens.mem_iSup] at hx
    rcases hx with ⟨i, hxi⟩
    let p : (W i).toScheme := ⟨x, hxi⟩
    have h1 : x ∈ X.basicOpen (a n) ↔ p ∈ (W i).toScheme.basicOpen ((W i).ι.app (U n) (a n)) := by
      rw [← Scheme.preimage_basicOpen]
      rfl
    have h2 : (W i).toScheme.basicOpen ((W i).ι.app (U n) (a n)) =
        (W i).toScheme.basicOpen ((s i).a n) := by
      rw [← ha_res n i, Scheme.basicOpen_res]
      exact (inf_eq_right.mpr (le_trans (Scheme.basicOpen_le _ _) (le_of_eq (hU_pre n i)))).symm
    have hbi : (W i).toScheme.basicOpen ((s i).a n) = (s i).V := (s i).hbasic n
    have h3 : x ∈ V ↔ p ∈ (s i).V := SetLike.ext_iff.mp (hV_pre i) p
    change x ∈ X.basicOpen (a n) ↔ x ∈ V
    rw [h1, h2, hbi, h3]
  have hsheaf : X.presheaf.IsSheaf := X.sheaf.property
  have hpow : ∀ n, X.presheaf.map (homOfLE (hV_le n)).op (a n) = b ^ qpow n := by
    intro n
    refine hsheaf.section_ext fun x hxV => ?_
    rw [TopologicalSpace.Opens.mem_iSup] at hxV
    rcases hxV with ⟨i, hxi⟩
    refine ⟨(W i).ι ''ᵁ (s i).V, le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i, hxi, ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (openSecIso (W i) (s i).V).hom).1
    have hpow_i := (s i).hpow n
    rw [← ha_res n i, ← hb_res i] at hpow_i
    have hL : (openSecIso (W i) (s i).V).hom
        (X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op
          (X.presheaf.map (homOfLE (hV_le n)).op (a n))) =
        (W i).toScheme.presheaf.map (homOfLE ((s i).hV_le n)).op
          ((W i).toScheme.presheaf.map (eqToHom (hU_pre n i).symm).op
            ((W i).ι.app (U n) (a n))) := by
      rw [openSecIso_hom_eq, Scheme.Opens.ι_appLE, Scheme.Opens.ι_app]
      have hl : (X.presheaf.map (homOfLE (hV_le n)).op ≫
            X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op) ≫
            X.presheaf.map (homOfLE le_rfl).op =
          X.presheaf.map (homOfLE (le_trans (le_iSup _ i) (hV_le n))).op := by
        rw [presheaf_map_comp_eq _ _ (homOfLE (le_trans (le_iSup _ i) (hV_le n))).op,
          presheaf_map_comp_eq]
      have hleU : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ U n) ≤ U n := by
        rw [hU_pre n i]
        exact le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i
      have hr : (X.presheaf.map (homOfLE hleU).op ≫
            X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map (eqToHom (hU_pre n i).symm)).op) ≫
            X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map (homOfLE ((s i).hV_le n))).op =
          X.presheaf.map (homOfLE (le_trans (le_iSup _ i) (hV_le n))).op := by
        rw [presheaf_map_comp_eq _ _ (homOfLE (le_iSup _ i)).op, presheaf_map_comp_eq]
      exact ConcreteCategory.congr_hom (hl.trans hr.symm) (a n)
    have hR : (openSecIso (W i) (s i).V).hom
        (X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op (b ^ qpow n)) =
        ((W i).toScheme.presheaf.map (eqToHom (hV_pre i).symm).op ((W i).ι.app V b)) ^ qpow n := by
      rw [map_pow, map_pow, openSecIso_hom_eq, Scheme.Opens.ι_appLE, Scheme.Opens.ι_app]
      congr 1
      have hl : X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op ≫
            X.presheaf.map (homOfLE le_rfl).op =
          X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op :=
        presheaf_map_comp_eq _ _ _
      have hleV : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ V) ≤ V := by
        rw [hV_pre i]
        exact le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i
      have hr : X.presheaf.map (homOfLE hleV).op ≫
            X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map (eqToHom (hV_pre i).symm)).op =
          X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op :=
        presheaf_map_comp_eq _ _ _
      exact ConcreteCategory.congr_hom (hl.trans hr.symm) b
    exact hL.trans (hpow_i.trans hR.symm)
  let t : FObj T := ⟨V, b, U, hcov, hV_le, hdisj, a, hbasic, hpow⟩
  refine ⟨t, fun i => ?_, fun t'_raw ht'_raw => ?_⟩
  · refine FObj.ext' (hV_pre i) (funext fun n => hU_pre n i) (hb_res i) (fun n => ha_res n i)
  · let t' : FObj T := t'_raw
    have ht' : ∀ i, FMap (openIncl T (W i)) t' = s i := ht'_raw
    have hV' : t'.V = t.V := by
      ext x
      have hx : x ∈ ⨆ i, W i := hW ▸ trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hx
      rcases hx with ⟨i, hxi⟩
      let p : (W i).toScheme := ⟨x, hxi⟩
      have h1 : p ∈ (W i).ι ⁻¹ᵁ t'.V ↔ p ∈ (s i).V := by
        rw [show (W i).ι ⁻¹ᵁ t'.V = (s i).V from congrArg FObj.V (ht' i)]
      have h2 : p ∈ (W i).ι ⁻¹ᵁ V ↔ p ∈ (s i).V := by rw [hV_pre i]
      exact h1.trans h2.symm
    have hU' : t'.U = t.U := by
      funext n
      ext x
      have hx : x ∈ ⨆ i, W i := hW ▸ trivial
      rw [TopologicalSpace.Opens.mem_iSup] at hx
      rcases hx with ⟨i, hxi⟩
      let p : (W i).toScheme := ⟨x, hxi⟩
      have h1 : p ∈ (W i).ι ⁻¹ᵁ t'.U n ↔ p ∈ (s i).U n := by
        rw [show (W i).ι ⁻¹ᵁ t'.U n = (s i).U n from
          congrArg (fun z : FObj _ => z.U n) (ht' i)]
      have h2 : p ∈ (W i).ι ⁻¹ᵁ U n ↔ p ∈ (s i).U n := by rw [hU_pre n i]
      exact h1.trans h2.symm
    refine FObj.ext' hV' hU' ?_ ?_
    · refine hsheaf.section_ext fun x hxV => ?_
      rw [TopologicalSpace.Opens.mem_iSup] at hxV
      rcases hxV with ⟨i, hxi⟩
      refine ⟨(W i).ι ''ᵁ (s i).V, le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i, hxi, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso (openSecIso (W i) (s i).V).hom).1
      have hbi := FObj.b_eq (ht' i)
      have hL : (openSecIso (W i) (s i).V).hom
          (X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op
            (X.presheaf.map (eqToHom hV'.symm).op t'.b)) =
          (W i).toScheme.presheaf.map (eqToHom (congrArg FObj.V (ht' i)).symm).op
            ((W i).ι.app t'.V t'.b) := by
        rw [openSecIso_hom_eq, Scheme.Opens.ι_appLE, Scheme.Opens.ι_app]
        have hle_t' : (W i).ι ''ᵁ (s i).V ≤ t'.V :=
          le_trans (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i) (le_of_eq hV'.symm)
        have hle_pre' : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ t'.V) ≤ t'.V := by
          rw [show (W i).ι ⁻¹ᵁ t'.V = (s i).V from congrArg FObj.V (ht' i)]; exact hle_t'
        have hl : (X.presheaf.map (eqToHom hV'.symm).op ≫
              X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op) ≫
              X.presheaf.map (homOfLE le_rfl).op =
            X.presheaf.map (homOfLE hle_t').op := by
          rw [presheaf_map_comp_eq _ _ (homOfLE hle_t').op, presheaf_map_comp_eq]
        have hr : X.presheaf.map (homOfLE hle_pre').op ≫
              X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map
                (eqToHom (congrArg FObj.V (ht' i)).symm)).op =
            X.presheaf.map (homOfLE hle_t').op :=
          presheaf_map_comp_eq _ _ _
        exact ConcreteCategory.congr_hom (hl.trans hr.symm) t'.b
      have hR : (openSecIso (W i) (s i).V).hom
          (X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op b) =
          (W i).toScheme.presheaf.map (eqToHom (hV_pre i).symm).op ((W i).ι.app V b) := by
        rw [openSecIso_hom_eq, Scheme.Opens.ι_appLE, Scheme.Opens.ι_app]
        have hle_preV : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ V) ≤ V := by
          rw [hV_pre i]; exact le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i
        have hl : X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op ≫
              X.presheaf.map (homOfLE le_rfl).op =
            X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op :=
          presheaf_map_comp_eq _ _ _
        have hr : X.presheaf.map (homOfLE hle_preV).op ≫
              X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map (eqToHom (hV_pre i).symm)).op =
            X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).V) i)).op :=
          presheaf_map_comp_eq _ _ _
        exact ConcreteCategory.congr_hom (hl.trans hr.symm) b
      exact hL.trans (hbi.trans ((hb_res i).symm.trans hR.symm))
    · intro n
      refine hsheaf.section_ext fun x hxU => ?_
      rw [TopologicalSpace.Opens.mem_iSup] at hxU
      rcases hxU with ⟨i, hxi⟩
      refine ⟨(W i).ι ''ᵁ (s i).U n, le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i, hxi, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso (openSecIso (W i) ((s i).U n)).hom).1
      have hai := FObj.a_eq (ht' i) n
      have hL : (openSecIso (W i) ((s i).U n)).hom
          (X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)).op
            (X.presheaf.map (eqToHom (congrFun hU'.symm n)).op (t'.a n))) =
          (W i).toScheme.presheaf.map (eqToHom (congrArg (fun z : FObj _ => z.U n) (ht' i)).symm).op
            ((W i).ι.app (t'.U n) (t'.a n)) := by
        rw [openSecIso_hom_eq, Scheme.Opens.ι_appLE, Scheme.Opens.ι_app]
        have hle_t' : (W i).ι ''ᵁ (s i).U n ≤ t'.U n :=
          le_trans (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i) (le_of_eq (congrFun hU'.symm n))
        have hle_pre' : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ t'.U n) ≤ t'.U n := by
          rw [show (W i).ι ⁻¹ᵁ t'.U n = (s i).U n from
            congrArg (fun z : FObj _ => z.U n) (ht' i)]
          exact hle_t'
        have hl : (X.presheaf.map (eqToHom (congrFun hU'.symm n)).op ≫
              X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)).op) ≫
              X.presheaf.map (homOfLE le_rfl).op =
            X.presheaf.map (homOfLE hle_t').op := by
          rw [presheaf_map_comp_eq _ _ (homOfLE hle_t').op, presheaf_map_comp_eq]
        have hr : X.presheaf.map (homOfLE hle_pre').op ≫
              X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map
                (eqToHom (congrArg (fun z : FObj _ => z.U n) (ht' i)).symm)).op =
            X.presheaf.map (homOfLE hle_t').op :=
          presheaf_map_comp_eq _ _ _
        exact ConcreteCategory.congr_hom (hl.trans hr.symm) (t'.a n)
      have hR : (openSecIso (W i) ((s i).U n)).hom
          (X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)).op (a n)) =
          (W i).toScheme.presheaf.map (eqToHom (hU_pre n i).symm).op ((W i).ι.app (U n) (a n)) := by
        rw [openSecIso_hom_eq, Scheme.Opens.ι_appLE, Scheme.Opens.ι_app]
        have hle_preU : (W i).ι ''ᵁ ((W i).ι ⁻¹ᵁ U n) ≤ U n := by
          rw [hU_pre n i]; exact le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i
        have hl : X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)).op ≫
              X.presheaf.map (homOfLE le_rfl).op =
            X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)).op :=
          presheaf_map_comp_eq _ _ _
        have hr : X.presheaf.map (homOfLE hle_preU).op ≫
              X.presheaf.map ((Scheme.Hom.opensFunctor (W i).ι).map (eqToHom (hU_pre n
                i).symm)).op =
            X.presheaf.map (homOfLE (le_iSup (fun j => (W j).ι ''ᵁ (s j).U n) i)).op :=
          presheaf_map_comp_eq _ _ _
        exact ConcreteCategory.congr_hom (hl.trans hr.symm) (a n)
      exact hL.trans (hai.trans ((ha_res n i).symm.trans hR.symm))

/-! ### Part 3a: Affine line `A1`, `phiFn n`, and bijection on algebraically closed fields -/

private def homToSpec {X : Scheme.{0}} {R : CommRingCat.{0}} (φ : R ⟶ Γ(X, ⊤)) :
    X ⟶ Spec R :=
  (ΓSpec.adjunction.homEquiv X (op R)) φ.op

private def homFromSpec {X : Scheme.{0}} {R : CommRingCat.{0}} (f : X ⟶ Spec R) :
    R ⟶ Γ(X, ⊤) :=
  ((ΓSpec.adjunction.homEquiv X (op R)).symm f).unop

private lemma homFromSpec_toSpec {X : Scheme.{0}} {R : CommRingCat.{0}} (φ : R ⟶ Γ(X, ⊤)) :
    homFromSpec (homToSpec φ) = φ :=
  congrArg Quiver.Hom.unop ((ΓSpec.adjunction.homEquiv X (op R)).symm_apply_apply φ.op)

private lemma homToSpec_fromSpec {X : Scheme.{0}} {R : CommRingCat.{0}} (f : X ⟶ Spec R) :
    homToSpec (homFromSpec f) = f :=
  (ΓSpec.adjunction.homEquiv X (op R)).apply_symm_apply f

private lemma homFromSpec_injective {X : Scheme.{0}} {R : CommRingCat.{0}} :
    Function.Injective (homFromSpec (X := X) (R := R)) := by
  intro f₁ f₂ h
  rw [← homToSpec_fromSpec f₁, ← homToSpec_fromSpec f₂, h]

private lemma homFromSpec_comp {Y X : Scheme.{0}} {R : CommRingCat.{0}}
    (g : Y ⟶ X) (f : X ⟶ Spec R) :
    homFromSpec (g ≫ f) = homFromSpec f ≫ g.appTop := by
  dsimp only [homFromSpec]
  rw [ΓSpec.adjunction.homEquiv_naturality_left_symm]
  rfl

private lemma homFromSpec_comp_Spec_map {X : Scheme.{0}} {R₁ R₂ : CommRingCat.{0}}
    (f : X ⟶ Spec R₂) (r : R₁ ⟶ R₂) :
    homFromSpec (f ≫ Spec.map r) = r ≫ homFromSpec f := by
  dsimp only [homFromSpec]
  have h := ΓSpec.adjunction.homEquiv_naturality_right_symm f r.op
  exact congrArg Quiver.Hom.unop h

private lemma homFromSpec_id (R : CommRingCat.{0}) :
    homFromSpec (𝟙 (Spec R)) = (Scheme.ΓSpecIso R).inv := by
  dsimp only [homFromSpec]
  have h := ΓSpec.adjunction.homEquiv_symm_id (op R)
  exact congrArg Quiver.Hom.unop h

private lemma homFromSpec_Spec_map {R₁ R₂ : CommRingCat.{0}} (r : R₁ ⟶ R₂) :
    homFromSpec (Spec.map r) = r ≫ (Scheme.ΓSpecIso R₂).inv := by
  have h := homFromSpec_comp_Spec_map (𝟙 (Spec R₂)) r
  rwa [Category.id_comp, homFromSpec_id] at h

private abbrev polyRing : CommRingCat.{0} := CommRingCat.of (k0[X])

private abbrev A1 : Over S0 :=
  Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X])))

private def kHomOfOver (T : Over S0) : k0 →+* Γ(T.left, ⊤) :=
  (homFromSpec T.hom).hom

private def mkA1Hom (T : Over S0) (a : Γ(T.left, ⊤)) : T ⟶ A1 :=
  Over.homMk
    (homToSpec (CommRingCat.ofHom (Polynomial.eval₂RingHom (kHomOfOver T) a)))
    (by
      apply homFromSpec_injective
      change homFromSpec (homToSpec (CommRingCat.ofHom (Polynomial.eval₂RingHom (kHomOfOver T) a)) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X]))) = homFromSpec T.hom
      rw [homFromSpec_comp_Spec_map, homFromSpec_toSpec]
      ext c
      change (Polynomial.eval₂RingHom (kHomOfOver T) a) (Polynomial.C c) = (kHomOfOver T) c
      simp)

private def evalA1Hom {T : Over S0} (f : T ⟶ A1) : Γ(T.left, ⊤) :=
  (homFromSpec f.left).hom Polynomial.X

private lemma evalA1Hom_mkA1Hom (T : Over S0) (a : Γ(T.left, ⊤)) :
    evalA1Hom (mkA1Hom T a) = a := by
  change (homFromSpec (homToSpec (CommRingCat.ofHom (Polynomial.eval₂RingHom (kHomOfOver T)
    a)))).hom
    Polynomial.X = a
  rw [homFromSpec_toSpec]
  simp

private lemma mkA1Hom_evalA1Hom {T : Over S0} (f : T ⟶ A1) :
    mkA1Hom T (evalA1Hom f) = f := by
  apply Over.OverMorphism.ext
  apply homFromSpec_injective
  change homFromSpec (homToSpec (CommRingCat.ofHom
      (Polynomial.eval₂RingHom (kHomOfOver T) (evalA1Hom f)))) = homFromSpec f.left
  rw [homFromSpec_toSpec]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    have hw := congrArg homFromSpec (Over.w f)
    change homFromSpec (f.left ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X]))) =
      homFromSpec T.hom at hw
    rw [homFromSpec_comp_Spec_map] at hw
    have hc := ConcreteCategory.congr_hom hw c
    simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    exact hc.symm
  · simp [evalA1Hom]

private lemma mkA1Hom_comp {T' T : Over S0} (g : T' ⟶ T) (a : Γ(T.left, ⊤)) :
    g ≫ mkA1Hom T a = mkA1Hom T' (g.left.appTop a) := by
  rw [← mkA1Hom_evalA1Hom (g ≫ mkA1Hom T a)]
  congr 1
  dsimp only [evalA1Hom, Over.comp_left]
  rw [homFromSpec_comp]
  exact congrArg (g.left.appTop) (evalA1Hom_mkA1Hom T a)

/-- Construct a section of `FnFunctor n` on `T` from `a : Γ(T, ⊤)` and `b : Γ(T, D(a))`
satisfying `b^(2^(n+1)) = a|_{D(a)}`. -/
private def mkFnObj (n : ℕ) (T : Over S0) (a : Γ(T.left, ⊤))
    (b : Γ(T.left, T.left.basicOpen a))
    (hb : T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a = b ^ qpow n) :
    {z : FObj T // z.U n = ⊤} := by
  classical
  let V := T.left.basicOpen a
  have hbasic_b : ∀ m, T.left.basicOpen (b ^ qpow m) = V := fun m => by
    rw [Scheme.basicOpen_pow _ _ (qpow_pos m), ← Scheme.basicOpen_pow _ _ (qpow_pos n), ← hb,
      Scheme.basicOpen_res, inf_idem]
  refine ⟨{
    V := V
    b := b
    U := fun m => if m = n then ⊤ else V
    hcov := by
      apply top_unique
      exact le_iSup_of_le n (by simp)
    hV_le := fun m => by
      split_ifs
      · exact le_top
      · exact le_rfl
    hdisj := fun m₁ m₂ hne => by
      by_cases h1 : m₁ = n
      · subst h1; simp [hne.symm]
      · by_cases h2 : m₂ = n
        · subst h2; simp [h1]
        · simp [h1, h2]
    a := fun m => if h : m = n then
        T.left.presheaf.map (eqToHom (by simp [h])).op a
      else
        T.left.presheaf.map (eqToHom (by simp [h, V])).op (b ^ qpow m)
    hbasic := fun m => by
      by_cases h : m = n
      · simp only [h, ↓reduceDIte]
        rw [Scheme.basicOpen_res]
        exact inf_eq_right.mpr (by rw [if_pos h]; exact le_top)
      · simp only [h, ↓reduceDIte]
        rw [Scheme.basicOpen_res, hbasic_b m]
        exact inf_eq_right.mpr (by simp [h])
    hpow := fun m => by
      by_cases h : m = n
      · subst h
        simp only [↓reduceDIte]
        rw [← ConcreteCategory.comp_apply,
          presheaf_map_comp_eq _ _ (homOfLE (Scheme.basicOpen_le _ a)).op]
        exact hb
      · simp only [h, ↓reduceDIte]
        rw [← ConcreteCategory.comp_apply, presheaf_map_comp_eq _ _ (𝟙 (op V)),
          T.left.presheaf.map_id, ConcreteCategory.id_apply]
  }, by simp⟩

private def phiFn (n : ℕ) : FnFunctor n ⟶ yoneda.obj A1 where
  app T := TypeCat.ofHom fun y =>
    mkA1Hom T.unop (T.unop.left.presheaf.map (eqToHom y.prop.symm).op (y.val.a n))
  naturality T₁ T₂ f := by
    ext y
    change mkA1Hom T₂.unop _ = f.unop ≫ mkA1Hom T₁.unop _
    rw [mkA1Hom_comp]
    congr 1
    have hnat := ConcreteCategory.congr_hom
      (f.unop.left.naturality (eqToHom y.prop.symm).op) (y.val.a n)
    simp only [ConcreteCategory.comp_apply] at hnat
    have heq : T₂.unop.left.presheaf.map
        ((TopologicalSpace.Opens.map f.unop.left.base).map (eqToHom y.prop.symm).op.unop).op =
        T₂.unop.left.presheaf.map (eqToHom (by
          change (⊤ : T₂.unop.left.Opens) = f.unop.left ⁻¹ᵁ y.val.U n
          rw [y.prop, Scheme.Hom.preimage_top])).op := by
      congr 1
    rw [heq] at hnat
    exact hnat.symm

private lemma phiFn_mkFnObj (n : ℕ) (T : Over S0) (a : Γ(T.left, ⊤))
    (b : Γ(T.left, T.left.basicOpen a))
    (hb : T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a = b ^ qpow n) :
    (phiFn n).app (op T) (mkFnObj n T a b hb) = mkA1Hom T a := by
  change mkA1Hom T _ = mkA1Hom T a
  congr 1
  simp only [mkFnObj, ↓reduceDIte]
  change (T.left.presheaf.map (eqToHom _).op ≫ T.left.presheaf.map (eqToHom _).op) a = a
  rw [presheaf_map_comp_eq _ _ (𝟙 (op (⊤ : T.left.Opens))),
    T.left.presheaf.map_id, ConcreteCategory.id_apply]

private lemma phiFn_bijective_algClosed (n : ℕ) (K : Type 0) [Field K] [IsAlgClosed K]
    (x : Spec (CommRingCat.of K) ⟶ S0) :
    Function.Bijective ((phiFn n).app (op (Over.mk x))) := by
  let T := Over.mk x
  let eK : Γ(Spec (CommRingCat.of K), ⊤) ≃+* K :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  have hcharK : CharP K 2 := by
    have hk2 : (2 : k0) = 0 := CharP.cast_eq_zero k0 2
    have h2 : (2 : K) = 0 := by
      have := congrArg (eK.toRingHom.comp (kHomOfOver T)) hk2
      rw [map_ofNat, map_zero] at this
      exact this
    exact (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr h2
  have hbasic_eq : ∀ a : Γ(T.left, ⊤),
      (a = 0 → T.left.basicOpen a = ⊥) ∧ (a ≠ 0 → T.left.basicOpen a = ⊤) := by
    intro a
    constructor
    · intro ha; subst ha; exact Scheme.basicOpen_zero _ _
    · intro ha
      have haK : eK a ≠ 0 := fun h => ha (eK.injective (by simpa using h))
      have hunit : IsUnit (eK a) := isUnit_iff_ne_zero.mpr haK
      have heq_a : a = (Scheme.ΓSpecIso (CommRingCat.of K)).inv (eK a) := by
        have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id a
        exact this.symm
      change (Spec (CommRingCat.of K)).basicOpen a = ⊤
      rw [heq_a, basicOpen_eq_of_affine]
      ext p
      exact ⟨fun _ => trivial,
        fun _ hm => p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hunit)⟩
  constructor
  · intro y₁_raw y₂_raw h
    let y₁ : {z : FObj T // z.U n = ⊤} := y₁_raw
    let y₂ : {z : FObj T // z.U n = ⊤} := y₂_raw
    have ha_eq : T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n) =
        T.left.presheaf.map (eqToHom y₂.prop.symm).op (y₂.val.a n) := by
      have h' := congrArg evalA1Hom h
      change evalA1Hom (mkA1Hom T (T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n))) =
        evalA1Hom (mkA1Hom T (T.left.presheaf.map (eqToHom y₂.prop.symm).op (y₂.val.a n))) at h'
      rwa [evalA1Hom_mkA1Hom, evalA1Hom_mkA1Hom] at h'
    let a0 : Γ(T.left, ⊤) := T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n)
    have hV1 : y₁.val.V = T.left.basicOpen a0 := by
      dsimp only [a0]
      rw [Scheme.basicOpen_res, y₁.val.hbasic n, inf_eq_right.mpr le_top]
    have hV2 : y₂.val.V = T.left.basicOpen a0 := by
      dsimp only [a0]
      rw [ha_eq, Scheme.basicOpen_res, y₂.val.hbasic n, inf_eq_right.mpr le_top]
    have hVeq : y₁.val.V = y₂.val.V := hV1.trans hV2.symm
    have hUeq : y₁.val.U = y₂.val.U := by
      funext m
      by_cases hmn : m = n
      · subst hmn; exact y₁.prop.trans y₂.prop.symm
      · have hm1 : y₁.val.U m = y₁.val.V := by
          rw [← y₁.val.hdisj n m (Ne.symm hmn), y₁.prop, top_inf_eq]
        have hm2 : y₂.val.U m = y₂.val.V := by
          rw [← y₂.val.hdisj n m (Ne.symm hmn), y₂.prop, top_inf_eq]
        exact hm1.trans (hVeq.trans hm2.symm)
    have hb_eq : T.left.presheaf.map (eqToHom hVeq.symm).op y₁.val.b = y₂.val.b := by
      by_cases ha0 : a0 = 0
      · have hVbot : y₂.val.V = ⊥ := hV2.trans ((hbasic_eq a0).1 ha0)
        have : Subsingleton Γ(T.left, y₂.val.V) := hVbot ▸ inferInstance
        exact Subsingleton.elim _ _
      · have hVtop : y₂.val.V = ⊤ := hV2.trans ((hbasic_eq a0).2 ha0)
        let eV : Γ(T.left, y₂.val.V) ≃+* K :=
          (T.left.presheaf.mapIso (eqToIso hVtop.symm).op).commRingCatIsoToRingEquiv.trans eK
        apply eV.injective
        apply pow_two_pow_inj (n + 1)
        rw [← map_pow eV, ← map_pow eV]
        congr 1
        change (T.left.presheaf.map (eqToHom hVeq.symm).op y₁.val.b) ^ qpow n = y₂.val.b ^ qpow n
        rw [← map_pow, ← y₁.val.hpow n, ← y₂.val.hpow n]
        have hl : T.left.presheaf.map (homOfLE (y₁.val.hV_le n)).op ≫
              T.left.presheaf.map (eqToHom hVeq.symm).op =
            T.left.presheaf.map (eqToHom y₁.prop.symm).op ≫
              T.left.presheaf.map (homOfLE (le_top : y₂.val.V ≤ ⊤)).op := by
          rw [← T.left.presheaf.map_comp, ← T.left.presheaf.map_comp]; congr 1
        have hr : T.left.presheaf.map (homOfLE (y₂.val.hV_le n)).op =
            T.left.presheaf.map (eqToHom y₂.prop.symm).op ≫
              T.left.presheaf.map (homOfLE (le_top : y₂.val.V ≤ ⊤)).op := by
          rw [← T.left.presheaf.map_comp]; congr 1
        rw [← ConcreteCategory.comp_apply, hl, hr, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply, ha_eq]
    refine Subtype.ext (FObj.ext' hVeq hUeq hb_eq fun m => ?_)
    by_cases hmn : m = n
    · subst hmn
      have hl : T.left.presheaf.map (eqToHom (congrFun hUeq.symm m)).op =
          T.left.presheaf.map (eqToHom y₁.prop.symm).op ≫
            T.left.presheaf.map (eqToHom y₂.prop).op := by
        rw [← T.left.presheaf.map_comp]; congr 1
      rw [hl, ConcreteCategory.comp_apply, ha_eq, ← ConcreteCategory.comp_apply,
        ← T.left.presheaf.map_comp]
      have hid : (eqToHom y₂.prop.symm).op ≫ (eqToHom y₂.prop).op = 𝟙 _ := Subsingleton.elim _ _
      rw [hid, T.left.presheaf.map_id, ConcreteCategory.id_apply]
    · have hm1 : y₁.val.U m = y₁.val.V := by
        rw [← y₁.val.hdisj n m (Ne.symm hmn), y₁.prop, top_inf_eq]
      have hm2 : y₂.val.U m = y₂.val.V := by
        rw [← y₂.val.hdisj n m (Ne.symm hmn), y₂.prop, top_inf_eq]
      have h1 : y₁.val.a m = T.left.presheaf.map (eqToHom hm1).op (y₁.val.b ^ qpow m) := by
        rw [← y₁.val.hpow m, ← ConcreteCategory.comp_apply, ← T.left.presheaf.map_comp]
        have hid : (homOfLE (y₁.val.hV_le m)).op ≫ (eqToHom hm1).op = 𝟙 _ := Subsingleton.elim _ _
        rw [hid, T.left.presheaf.map_id, ConcreteCategory.id_apply]
      have h2 : y₂.val.a m = T.left.presheaf.map (eqToHom hm2).op (y₂.val.b ^ qpow m) := by
        rw [← y₂.val.hpow m, ← ConcreteCategory.comp_apply, ← T.left.presheaf.map_comp]
        have hid : (homOfLE (y₂.val.hV_le m)).op ≫ (eqToHom hm2).op = 𝟙 _ := Subsingleton.elim _ _
        rw [hid, T.left.presheaf.map_id, ConcreteCategory.id_apply]
      rw [h1, h2, ← hb_eq, map_pow]
      have hcomp_eq : T.left.presheaf.map (eqToHom hm1).op ≫
            T.left.presheaf.map (eqToHom (congrFun hUeq.symm m)).op =
          T.left.presheaf.map (eqToHom hVeq.symm).op ≫
            T.left.presheaf.map (eqToHom hm2).op := by
        rw [← T.left.presheaf.map_comp, ← T.left.presheaf.map_comp]; congr 1
      exact ConcreteCategory.congr_hom hcomp_eq (y₁.val.b ^ qpow m)
  · intro f
    let a := evalA1Hom f
    by_cases ha : a = 0
    · have hbot : T.left.basicOpen a = ⊥ := (hbasic_eq a).1 ha
      have : Subsingleton Γ(T.left, T.left.basicOpen a) := hbot ▸ inferInstance
      refine ⟨mkFnObj n T a 0 (Subsingleton.elim _ _), ?_⟩
      exact (phiFn_mkFnObj n T a 0 (Subsingleton.elim _ _)).trans (mkA1Hom_evalA1Hom f)
    · have htop : T.left.basicOpen a = ⊤ := (hbasic_eq a).2 ha
      rcases IsAlgClosed.exists_pow_nat_eq (eK a) (qpow_pos n) with ⟨bK, hbK⟩
      let b : Γ(T.left, T.left.basicOpen a) :=
        T.left.presheaf.map (eqToHom htop).op (eK.symm bK)
      have hb : T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a = b ^ qpow n := by
        dsimp only [b]
        rw [← map_pow, ← map_pow, hbK, eK.symm_apply_apply]
        congr 2
      refine ⟨mkFnObj n T a b hb, ?_⟩
      exact (phiFn_mkFnObj n T a b hb).trans (mkA1Hom_evalA1Hom f)

/-! ### Part 3b: Localization on `A1`, Frobenius epimorphism, and universal property -/

private def polyToΓ (p : k0[X]) : Γ(A1.left, ⊤) :=
  (Scheme.ΓSpecIso polyRing).inv p

private lemma polyToΓ_zero : polyToΓ 0 = 0 := map_zero _

private lemma polyToΓ_hom_inv (rΓ : Γ(A1.left, ⊤)) :
    polyToΓ ((Scheme.ΓSpecIso polyRing).hom rΓ) = rΓ := by
  dsimp only [polyToΓ]
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso polyRing).hom_inv_id rΓ
  simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

private lemma polyToΓ_injective : Function.Injective polyToΓ :=
  (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso polyRing).inv).1

private lemma polyToΓ_mul (p q : k0[X]) : polyToΓ (p * q) = polyToΓ p * polyToΓ q :=
  map_mul _ _ _

private lemma polyToΓ_pow (p : k0[X]) (d : ℕ) : polyToΓ (p ^ d) = polyToΓ p ^ d :=
  map_pow _ _ _

private abbrev Dpoly (p : k0[X]) : A1.left.Opens :=
  A1.left.basicOpen (polyToΓ p)

private lemma Dpoly_eq (p : k0[X]) : Dpoly p = PrimeSpectrum.basicOpen p :=
  basicOpen_eq_of_affine (R := polyRing) p

private lemma Dpoly_pow (p : k0[X]) {d : ℕ} (hd : 0 < d) : Dpoly (p ^ d) = Dpoly p := by
  dsimp only [Dpoly]
  rw [polyToΓ_pow, Scheme.basicOpen_pow _ _ hd]

private lemma Dpoly_mul (p q : k0[X]) : Dpoly (p * q) = Dpoly p ⊓ Dpoly q := by
  dsimp only [Dpoly]
  rw [polyToΓ_mul, Scheme.basicOpen_mul]

private def locPoly (p : k0[X]) : k0[X] →+* Γ(A1.left, Dpoly p) :=
  (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ p))).op).hom.comp
    (Scheme.ΓSpecIso polyRing).inv.hom

private lemma exists_locPoly_mul_eq (p : k0[X]) (s : Γ(A1.left, Dpoly p)) :
    ∃ (u : k0[X]) (d : ℕ), locPoly p p ^ d * s = locPoly p u := by
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  let _ := Scheme.algebra_section_section_basicOpen (polyToΓ p)
  have : IsLocalization.Away (polyToΓ p) Γ(A1.left, Dpoly p) :=
    (isAffineOpen_top A1.left).isLocalization_basicOpen (polyToΓ p)
  rcases IsLocalization.surj (Submonoid.powers (polyToΓ p)) s with ⟨⟨uΓ, ⟨_, ⟨d, rfl⟩⟩⟩, hs⟩
  refine ⟨(Scheme.ΓSpecIso polyRing).hom uΓ, d, ?_⟩
  have hu : polyToΓ ((Scheme.ΓSpecIso polyRing).hom uΓ) = uΓ :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso polyRing).hom_inv_id uΓ
  have h1 : algebraMap (Γ(A1.left, ⊤)) (Γ(A1.left, Dpoly p)) (polyToΓ p ^ d) =
      locPoly p p ^ d := by
    rw [map_pow]; rfl
  have h2 : algebraMap (Γ(A1.left, ⊤)) (Γ(A1.left, Dpoly p)) uΓ =
      locPoly p ((Scheme.ΓSpecIso polyRing).hom uΓ) := by
    change A1.left.presheaf.map _ uΓ = A1.left.presheaf.map _ (polyToΓ _)
    rw [hu]
  rw [h1, h2] at hs
  rw [mul_comm, hs]

private lemma locPoly_injective {p : k0[X]} (hp : p ≠ 0) : Function.Injective (locPoly p) := by
  intro u v huv
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  let _ := Scheme.algebra_section_section_basicOpen (polyToΓ p)
  have : IsLocalization.Away (polyToΓ p) Γ(A1.left, Dpoly p) :=
    (isAffineOpen_top A1.left).isLocalization_basicOpen (polyToΓ p)
  have h : algebraMap (Γ(A1.left, ⊤)) (Γ(A1.left, Dpoly p)) (polyToΓ u) =
      algebraMap (Γ(A1.left, ⊤)) (Γ(A1.left, Dpoly p)) (polyToΓ v) := huv
  rcases (IsLocalization.eq_iff_exists (Submonoid.powers (polyToΓ p)) _).mp h with ⟨⟨_, ⟨d, rfl⟩⟩,
    hd⟩
  have hd' := congrArg (Scheme.ΓSpecIso polyRing).hom hd
  have hinv : ∀ r : k0[X], (Scheme.ΓSpecIso polyRing).hom (polyToΓ r) = r := fun r =>
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso polyRing).inv_hom_id r
  simp only [map_mul, map_pow, hinv] at hd'
  exact mul_left_cancel₀ (pow_ne_zero d hp) hd'

private lemma locPoly_isUnit (p : k0[X]) : IsUnit (locPoly p p) := by
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  let _ := Scheme.algebra_section_section_basicOpen (polyToΓ p)
  have : IsLocalization.Away (polyToΓ p) Γ(A1.left, Dpoly p) :=
    (isAffineOpen_top A1.left).isLocalization_basicOpen (polyToΓ p)
  exact IsLocalization.Away.algebraMap_isUnit (polyToΓ p)

private lemma locPoly_comp_res {p₁ p₂ : k0[X]} (h : Dpoly p₁ ≤ Dpoly p₂) (u : k0[X]) :
    A1.left.presheaf.map (homOfLE h).op (locPoly p₂ u) = locPoly p₁ u := by
  dsimp only [locPoly, RingHom.comp_apply]
  change (A1.left.presheaf.map _ ≫ A1.left.presheaf.map (homOfLE h).op) (polyToΓ u) = _
  rw [presheaf_map_comp_eq _ _ (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ p₁))).op]
  rfl

/-- Frobenius endomorphism `frobHom n : A1 ⟶ A1` corresponding to `frobPoly n : a ↦ t^(2^(n+1))`. -/
private def frobHom (n : ℕ) : A1 ⟶ A1 :=
  Over.homMk (Spec.map (CommRingCat.ofHom (frobPoly n))) (by
    change Spec.map (CommRingCat.ofHom (frobPoly (K := k0) n)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X])) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X]))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    exact frobPoly_C n c)

private lemma frobHom_appTop_polyToΓ (n : ℕ) (p : k0[X]) :
    (frobHom n).left.appTop (polyToΓ p) = polyToΓ (frobPoly n p) := by
  dsimp only [frobHom, Over.homMk_left, polyToΓ]
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (frobPoly (K := k0) n))
  have h1 := ConcreteCategory.congr_hom
    (congrArg (fun g => (Scheme.ΓSpecIso polyRing).inv ≫ g ≫ (Scheme.ΓSpecIso polyRing).inv) h) p
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
    ConcreteCategory.comp_apply] at h1
  exact h1

private lemma frobHom_preimage_Dpoly (n : ℕ) (p : k0[X]) :
    (frobHom n).left ⁻¹ᵁ Dpoly p = Dpoly (frobPoly n p) := by
  dsimp only [Dpoly]
  rw [Scheme.preimage_basicOpen]
  exact congrArg A1.left.basicOpen (frobHom_appTop_polyToΓ n p)

private def frobAppLE (n : ℕ) (p : k0[X]) :
    Γ(A1.left, Dpoly p) ⟶ Γ(A1.left, Dpoly (frobPoly n p)) :=
  (frobHom n).left.appLE (Dpoly p) (Dpoly (frobPoly n p)) (by rw [frobHom_preimage_Dpoly])

private lemma frobAppLE_locPoly (n : ℕ) (p u : k0[X]) :
    frobAppLE n p (locPoly p u) = locPoly (frobPoly n p) (frobPoly n u) := by
  have h1 : (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ p))).op ≫
        frobAppLE n p) (polyToΓ u) =
      ((frobHom n).left.appLE ⊤ (Dpoly (frobPoly n p))
        (by rw [Scheme.Hom.preimage_top]; exact le_top)) (polyToΓ u) := by
    dsimp only [frobAppLE]
    rw [Scheme.Hom.map_appLE]
  have h2 : (frobHom n).left.appLE ⊤ (Dpoly (frobPoly n p))
        (by rw [Scheme.Hom.preimage_top]; exact le_top) =
      (frobHom n).left.appTop ≫
        A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ (frobPoly n p)))).op
          := by
    rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
    congr 1
  change (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ p))).op ≫
      frobAppLE n p) (polyToΓ u) = _
  rw [h1, h2, ConcreteCategory.comp_apply, frobHom_appTop_polyToΓ]
  rfl

private lemma frobAppLE_injective (n : ℕ) {p : k0[X]} (hp : p ≠ 0) :
    Function.Injective (frobAppLE n p) := by
  intro s₁ s₂ hs
  rcases exists_locPoly_mul_eq p s₁ with ⟨u₁, d₁, h₁⟩
  rcases exists_locPoly_mul_eq p s₂ with ⟨u₂, d₂, h₂⟩
  have heq1 : locPoly p p ^ (d₁ + d₂) * s₁ = locPoly p (p ^ d₂ * u₁) := by
    rw [map_mul, map_pow, ← h₁]; ring
  have heq2 : locPoly p p ^ (d₁ + d₂) * s₂ = locPoly p (p ^ d₁ * u₂) := by
    rw [map_mul, map_pow, ← h₂]; ring
  have hfeq : locPoly (frobPoly n p) (frobPoly n (p ^ d₂ * u₁)) =
      locPoly (frobPoly n p) (frobPoly n (p ^ d₁ * u₂)) := by
    rw [← frobAppLE_locPoly, ← frobAppLE_locPoly, ← heq1, ← heq2, map_mul, map_mul, hs]
  have hfp0 : frobPoly n p ≠ 0 := fun h0 => hp (frobPoly_injective n (by simpa using h0))
  have hu : p ^ d₂ * u₁ = p ^ d₁ * u₂ :=
    frobPoly_injective n (locPoly_injective hfp0 hfeq)
  have hmul : locPoly p p ^ (d₁ + d₂) * s₁ = locPoly p p ^ (d₁ + d₂) * s₂ := by
    rw [heq1, heq2, hu]
  exact ((locPoly_isUnit p).pow (d₁ + d₂)).mul_left_cancel hmul

private lemma frobHom_surjective (n : ℕ) : Function.Surjective (frobHom n).left.base := by
  intro y
  let I : Ideal (k0[X]) := {
    carrier := {f : k0[X] | ∃ F ∈ y.asIdeal, frobPoly n F = f ^ qpow n}
    add_mem' := by
      rintro f₁ f₂ ⟨F₁, hF₁, hf₁⟩ ⟨F₂, hF₂, hf₂⟩
      refine ⟨F₁ + F₂, y.asIdeal.add_mem hF₁ hF₂, ?_⟩
      rw [map_add, hf₁, hf₂]
      unfold qpow
      exact (pow_two_pow_add _ _ _).symm
    zero_mem' := ⟨0, y.asIdeal.zero_mem, by rw [map_zero, zero_pow (qpow_pos n).ne']⟩
    smul_mem' := by
      rintro r f ⟨F, hF, hf⟩
      rcases pow_qpow_mem_range_frobPoly n r with ⟨R, hR⟩
      refine ⟨R * F, y.asIdeal.mul_mem_left R hF, ?_⟩
      rw [map_mul, hR, hf, ← mul_pow]
      rfl
  }
  have hIprime : I.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : k0[X]) ∈ I := htop ▸ Submodule.mem_top
      rcases h1 with ⟨F, hF, hF1⟩
      rw [one_pow] at hF1
      have : F = 1 := frobPoly_injective n (hF1.trans (map_one _).symm)
      exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (this ▸ hF) isUnit_one)
    · rintro f₁ f₂ ⟨F, hF, hf⟩
      rcases pow_qpow_mem_range_frobPoly n f₁ with ⟨F₁, hF₁⟩
      rcases pow_qpow_mem_range_frobPoly n f₂ with ⟨F₂, hF₂⟩
      have hFeq : F = F₁ * F₂ := frobPoly_injective n (by
        rw [hf, map_mul, hF₁, hF₂, mul_pow])
      rw [hFeq] at hF
      rcases y.isPrime.mem_or_mem hF with h1 | h2
      · exact Or.inl ⟨F₁, h1, hF₁⟩
      · exact Or.inr ⟨F₂, h2, hF₂⟩
  refine ⟨⟨I, hIprime⟩, ?_⟩
  apply PrimeSpectrum.ext
  ext F
  change frobPoly n F ∈ I ↔ F ∈ y.asIdeal
  constructor
  · rintro ⟨G, hG, hGF⟩
    have : G = F ^ qpow n := frobPoly_injective n (hGF.trans (map_pow _ _ _).symm)
    rw [this] at hG
    exact y.isPrime.mem_of_pow_mem _ hG
  · intro hF
    exact ⟨F ^ qpow n, y.asIdeal.pow_mem_of_mem hF _ (qpow_pos n), map_pow _ _ _⟩

/-- Build a scheme morphism `U.toScheme ⟶ N` from a ring hom `Γ(N, W) ⟶ Γ(X, U)` into an
affine open `W` of `N`. -/
private def mkOpenToScheme {X N : Scheme.{0}} (U : X.Opens) {W : N.Opens} (hW : IsAffineOpen W)
    (γ : Γ(N, W) ⟶ Γ(X, U)) : U.toScheme ⟶ N :=
  homToSpec (γ ≫ (Scheme.Opens.topIso U).inv) ≫ hW.isoSpec.inv ≫ W.ι

private lemma homFromSpec_eq_inv_comp_appTop {X : Scheme.{0}} {R : CommRingCat.{0}}
    (f : X ⟶ Spec R) :
    homFromSpec f = (Scheme.ΓSpecIso R).inv ≫ f.appTop := by
  have h := homFromSpec_comp f (𝟙 (Spec R))
  rwa [Category.comp_id, homFromSpec_id] at h

private lemma topIso_inv_eq_ι_appLE {X : Scheme.{0}} (U : X.Opens) :
    (Scheme.Opens.topIso U).inv = U.ι.appLE U ⊤ (by rw [Scheme.Opens.ι_preimage_self]) := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appLE]
  congr 1

private lemma appLE_top_top_eq_appTop {X Y : Scheme.{0}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ h = f.appTop := by
  rw [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have h1 : X.presheaf.map (homOfLE h).op = 𝟙 Γ(X, ⊤) := by
    rw [← X.presheaf.map_id (op (⊤ : X.Opens))]
    congr 1
  exact (congrArg (fun g : Γ(X, ⊤) ⟶ Γ(X, ⊤) => f.app ⊤ ≫ g) h1).trans (Category.comp_id _)

private lemma topIso_inv_comp_resLE_appTop {X Y : Scheme.{0}} (f : X ⟶ Y)
    (W : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) :
    (Scheme.Opens.topIso W).inv ≫ (f.resLE W U hU).appTop =
      f.appLE W U hU ≫ (Scheme.Opens.topIso U).inv := by
  have hpreL : (⊤ : U.toScheme.Opens) ≤ (f.resLE W U hU ≫ W.ι) ⁻¹ᵁ W := by
    intro x _
    change W.ι.base ((f.resLE W U hU).base x) ∈ W
    exact ((f.resLE W U hU).base x).2
  have hpreR : (⊤ : U.toScheme.Opens) ≤ (U.ι ≫ f) ⁻¹ᵁ W := by
    intro x _
    change f.base (U.ι.base x) ∈ W
    exact hU x.2
  have hL : (f.resLE W U hU ≫ W.ι).appLE W ⊤ hpreL =
      (Scheme.Opens.topIso W).inv ≫ (f.resLE W U hU).appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE (f.resLE W U hU) W.ι W ⊤ ⊤
      (by rw [Scheme.Opens.ι_preimage_self]) (by rw [Scheme.Hom.preimage_top]),
      ← topIso_inv_eq_ι_appLE, appLE_top_top_eq_appTop]
  have hR : (U.ι ≫ f).appLE W ⊤ hpreR =
      f.appLE W U hU ≫ (Scheme.Opens.topIso U).inv := by
    rw [← Scheme.Hom.appLE_comp_appLE U.ι f W U ⊤ hU (by rw [Scheme.Opens.ι_preimage_self]),
      ← topIso_inv_eq_ι_appLE]
  exact hL.symm.trans ((appLE_congr (Scheme.Hom.resLE_comp_ι f hU) W ⊤ _ _).trans hR)

private lemma homFromSpec_resLE_isoSpec {X N : Scheme.{0}} (f : X ⟶ N)
    {W : N.Opens} (hW : IsAffineOpen W) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) :
    homFromSpec (f.resLE W U hU ≫ hW.isoSpec.hom) =
      f.appLE W U hU ≫ (Scheme.Opens.topIso U).inv := by
  rw [homFromSpec_comp, homFromSpec_eq_inv_comp_appTop, hW.isoSpec_hom,
    Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc, topIso_inv_comp_resLE_appTop]

private lemma eq_mkOpenToScheme_of_resLE {X N : Scheme.{0}} (f : X ⟶ N)
    {W : N.Opens} (hW : IsAffineOpen W) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ W) :
    U.ι ≫ f = mkOpenToScheme U hW (f.appLE W U hU) := by
  dsimp only [mkOpenToScheme]
  rw [← homFromSpec_resLE_isoSpec f hW U hU, homToSpec_fromSpec, Category.assoc,
    Iso.hom_inv_id_assoc, Scheme.Hom.resLE_comp_ι]

private lemma eq_homToSpec_of_top_le {X N : Scheme.{0}} (f : X ⟶ N)
    {W : N.Opens} (hW : IsAffineOpen W) (hpre : (⊤ : X.Opens) ≤ f ⁻¹ᵁ W) :
    f = homToSpec (f.appLE W ⊤ hpre) ≫ hW.isoSpec.inv ≫ W.ι := by
  have hrange : Set.range f.base ⊆ Set.range W.ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hpre (trivial : x ∈ (⊤ : X.Opens))
  let l := IsOpenImmersion.lift W.ι f hrange
  have hl : l ≫ W.ι = f := IsOpenImmersion.lift_fac W.ι f hrange
  have hfrom : homFromSpec (l ≫ hW.isoSpec.hom) = f.appLE W ⊤ hpre := by
    rw [homFromSpec_comp, homFromSpec_eq_inv_comp_appTop, hW.isoSpec_hom,
      Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc, topIso_inv_eq_ι_appLE]
    have hcomp := Scheme.Hom.appLE_comp_appLE l W.ι W ⊤ ⊤
      (by rw [Scheme.Opens.ι_preimage_self]) (by rw [Scheme.Hom.preimage_top])
    rw [← appLE_top_top_eq_appTop l (by rw [Scheme.Hom.preimage_top]), hcomp]
    exact appLE_congr hl W ⊤ _ _
  rw [← hfrom, homToSpec_fromSpec, Category.assoc, Iso.hom_inv_id_assoc, hl]

private lemma resLE_comp_mkOpenToScheme {X Y N : Scheme.{0}} (f : X ⟶ Y)
    (U' : Y.Opens) (U : X.Opens) (hU : U ≤ f ⁻¹ᵁ U')
    {W : N.Opens} (hW : IsAffineOpen W) (γ : Γ(N, W) ⟶ Γ(Y, U')) :
    f.resLE U' U hU ≫ mkOpenToScheme U' hW γ =
      mkOpenToScheme U hW (γ ≫ f.appLE U' U hU) := by
  dsimp only [mkOpenToScheme]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (hW.isoSpec.inv ≫ W.ι)) ?_
  apply homFromSpec_injective
  rw [homFromSpec_comp, homFromSpec_toSpec, homFromSpec_toSpec, Category.assoc,
    topIso_inv_comp_resLE_appTop, Category.assoc]

private lemma homOfLE_comp_mkOpenToScheme {X N : Scheme.{0}} {U V : X.Opens} (hle : U ≤ V)
    {W : N.Opens} (hW : IsAffineOpen W) (γ : Γ(N, W) ⟶ Γ(X, V)) :
    X.homOfLE hle ≫ mkOpenToScheme V hW γ =
      mkOpenToScheme U hW (γ ≫ X.presheaf.map (homOfLE hle).op) := by
  have heq : X.homOfLE hle = Scheme.Hom.resLE (𝟙 X) V U (by simpa using hle) := by
    rw [← cancel_mono V.ι, Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι, Category.comp_id]
  rw [heq, resLE_comp_mkOpenToScheme]
  congr 2

private noncomputable def glueOpenMorphisms {X N : Scheme.{0}} {ι : Type*}
    (Ufam : ι → X.Opens) (hUcov : TopologicalSpace.IsOpenCover Ufam)
    (f : (i : ι) → (Ufam i).toScheme ⟶ N)
    (hagree : ∀ i j, X.homOfLE (inf_le_left : Ufam i ⊓ Ufam j ≤ Ufam i) ≫ f i =
      X.homOfLE (inf_le_right : Ufam i ⊓ Ufam j ≤ Ufam j) ≫ f j) :
    {g : X ⟶ N // ∀ i, (Ufam i).ι ≫ g = f i} := by
  have hf_compat : ∀ i j : (X.openCoverOfIsOpenCover Ufam hUcov).I₀,
      Limits.pullback.fst ((X.openCoverOfIsOpenCover Ufam hUcov).f i)
          ((X.openCoverOfIsOpenCover Ufam hUcov).f j) ≫ f i =
        Limits.pullback.snd ((X.openCoverOfIsOpenCover Ufam hUcov).f i)
          ((X.openCoverOfIsOpenCover Ufam hUcov).f j) ≫ f j := by
    intro i j
    change Limits.pullback.fst (Ufam i).ι (Ufam j).ι ≫ f i =
      Limits.pullback.snd (Ufam i).ι (Ufam j).ι ≫ f j
    let p₁ : Limits.pullback (Ufam i).ι (Ufam j).ι ⟶ (Ufam i).toScheme :=
      Limits.pullback.fst (Ufam i).ι (Ufam j).ι
    let p₂ : Limits.pullback (Ufam i).ι (Ufam j).ι ⟶ (Ufam j).toScheme :=
      Limits.pullback.snd (Ufam i).ι (Ufam j).ι
    have hcond : p₁ ≫ (Ufam i).ι = p₂ ≫ (Ufam j).ι :=
      Limits.pullback.condition (f := (Ufam i).ι) (g := (Ufam j).ι)
    have hrange : Set.range (p₁ ≫ (Ufam i).ι).base ⊆ Set.range (Ufam i ⊓ Ufam j).ι.base := by
      rintro _ ⟨z, rfl⟩
      have hi : (p₁ ≫ (Ufam i).ι).base z ∈ (Ufam i : Set X) := by
        rw [← Scheme.Opens.range_ι (Ufam i)]
        exact ⟨p₁.base z, rfl⟩
      have hj : (p₁ ≫ (Ufam i).ι).base z ∈ (Ufam j : Set X) := by
        rw [hcond, ← Scheme.Opens.range_ι (Ufam j)]
        exact ⟨p₂.base z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact ⟨hi, hj⟩
    let k := IsOpenImmersion.lift (Ufam i ⊓ Ufam j).ι (p₁ ≫ (Ufam i).ι) hrange
    have hk : k ≫ (Ufam i ⊓ Ufam j).ι = p₁ ≫ (Ufam i).ι :=
      IsOpenImmersion.lift_fac (Ufam i ⊓ Ufam j).ι (p₁ ≫ (Ufam i).ι) hrange
    have hp1 : p₁ = k ≫ X.homOfLE inf_le_left := by
      rw [← cancel_mono (Ufam i).ι, Category.assoc, Scheme.homOfLE_ι, hk]
    have hp2 : p₂ = k ≫ X.homOfLE inf_le_right := by
      rw [← cancel_mono (Ufam j).ι, Category.assoc, Scheme.homOfLE_ι, hk, hcond]
    change p₁ ≫ f i = p₂ ≫ f j
    rw [hp1, hp2, Category.assoc, Category.assoc, hagree i j]
  refine ⟨(X.openCoverOfIsOpenCover Ufam hUcov).glueMorphisms f hf_compat, fun i => ?_⟩
  exact (X.openCoverOfIsOpenCover Ufam hUcov).ι_glueMorphisms f hf_compat i

private noncomputable def liftRingHomOfInjective {R A B : CommRingCat.{0}}
    (f : A ⟶ B) (hf : Function.Injective f)
    (g : R ⟶ B) (hmem : ∀ r, ∃ a, f a = g r) : R ⟶ A :=
  CommRingCat.ofHom {
    toFun := fun r => (hmem r).choose
    map_one' := hf (by rw [(hmem 1).choose_spec, map_one, map_one])
    map_mul' := fun x y => hf (by
      rw [(hmem (x * y)).choose_spec, map_mul, map_mul, (hmem x).choose_spec, (hmem y).choose_spec])
    map_zero' := hf (by rw [(hmem 0).choose_spec, map_zero, map_zero])
    map_add' := fun x y => hf (by
      rw [(hmem (x + y)).choose_spec, map_add, map_add, (hmem x).choose_spec, (hmem y).choose_spec])
  }

private lemma frobHom_resLE_epi (n : ℕ) (p : k0[X]) (hp : p ≠ 0) {Z : Scheme.{0}}
    {u₁ u₂ : (Dpoly p).toScheme ⟶ Z}
    (h : (frobHom n).left.resLE (Dpoly p) (Dpoly (frobPoly n p)) (by rw [frobHom_preimage_Dpoly])
      ≫ u₁ =
      (frobHom n).left.resLE (Dpoly p) (Dpoly (frobPoly n p)) (by rw [frobHom_preimage_Dpoly]) ≫
        u₂) :
    u₁ = u₂ := by
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  let fp := (frobHom n).left.resLE (Dpoly p) (Dpoly (frobPoly n p)) (by rw [frobHom_preimage_Dpoly])
  have hfp_surj : Function.Surjective fp.base := by
    intro z
    rcases frobHom_surjective n ((Dpoly p).ι.base z) with ⟨x, hx⟩
    have hx_mem : x ∈ Dpoly (frobPoly n p) := by
      rw [← frobHom_preimage_Dpoly]
      change (frobHom n).left.base x ∈ Dpoly p
      rw [hx]
      exact z.2
    refine ⟨⟨x, hx_mem⟩, ?_⟩
    have hcomp := Scheme.Hom.resLE_comp_ι (frobHom n).left
      (by rw [frobHom_preimage_Dpoly] : Dpoly (frobPoly n p) ≤ (frobHom n).left ⁻¹ᵁ Dpoly p)
    apply Subtype.ext
    change (fp ≫ (Dpoly p).ι).base ⟨x, hx_mem⟩ = (Dpoly p).ι.base z
    rw [hcomp]
    exact hx
  have hbase : u₁.base = u₂.base := by
    ext z
    rcases hfp_surj z with ⟨w, rfl⟩
    exact congrArg (fun f : (Dpoly (frobPoly n p)).toScheme ⟶ Z => f.base w) h
  have hcov : ∀ z : (Dpoly p).toScheme, ∃ R : k0[X],
      (Dpoly p).ι.base z ∈ Dpoly R ∧
      A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left : Dpoly (p * R) ≤ Dpoly p) ≫ u₁ =
      A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left : Dpoly (p * R) ≤ Dpoly p) ≫ u₂ := by
    intro z
    let j := Z.affineCover.idx (u₁.base z)
    let W := (Z.affineCover.f j).opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange (Z.affineCover.f j)
    have hzW : u₁.base z ∈ W := by
      change u₁.base z ∈ Set.range (Z.affineCover.f j).base
      exact Z.affineCover.covers (u₁.base z)
    let Vopen : A1.left.Opens := (Dpoly p).ι ''ᵁ (u₁ ⁻¹ᵁ W)
    have hzV : (Dpoly p).ι.base z ∈ Vopen := ⟨z, hzW, rfl⟩
    rcases (isAffineOpen_top A1.left).exists_basicOpen_le ⟨(Dpoly p).ι.base z, hzV⟩
        (trivial : (Dpoly p).ι.base z ∈ (⊤ : A1.left.Opens)) with ⟨rΓ, hrle, hzr⟩
    let R : k0[X] := (Scheme.ΓSpecIso polyRing).hom rΓ
    have hr_eq : A1.left.basicOpen rΓ = Dpoly R := by
      dsimp only [Dpoly, R]
      rw [polyToΓ_hom_inv]
    rw [hr_eq] at hrle hzr
    have hR0 : R ≠ 0 := by
      intro h0
      rw [h0, Dpoly, polyToΓ_zero, Scheme.basicOpen_zero] at hzr
      exact hzr
    have hpR0 : p * R ≠ 0 := mul_ne_zero hp hR0
    have hle_p : Dpoly (p * R) ≤ Dpoly p := by rw [Dpoly_mul]; exact inf_le_left
    have hle_fp : Dpoly (frobPoly n (p * R)) ≤ Dpoly (frobPoly n p) := by
      rw [map_mul, Dpoly_mul]; exact inf_le_left
    let hinc := A1.left.homOfLE hle_p
    have hpre1 : (⊤ : (Dpoly (p * R)).toScheme.Opens) ≤ (hinc ≫ u₁) ⁻¹ᵁ W := by
      intro w _
      change u₁.base (hinc.base w) ∈ W
      have hwR : (Dpoly (p * R)).ι.base w ∈ Dpoly R := by
        have hleR : Dpoly (p * R) ≤ Dpoly R := by rw [Dpoly_mul]; exact inf_le_right
        exact hleR w.2
      rcases hrle hwR with ⟨z', hz'W, hz'eq⟩
      have heq_z : hinc.base w = z' := by
        apply Subtype.ext
        change (hinc ≫ (Dpoly p).ι).base w = (Dpoly p).ι.base z'
        rw [Scheme.homOfLE_ι]
        exact hz'eq.symm
      rwa [heq_z]
    have hpre2 : (⊤ : (Dpoly (p * R)).toScheme.Opens) ≤ (hinc ≫ u₂) ⁻¹ᵁ W := by
      intro w hw
      have h1 : u₁.base (hinc.base w) ∈ W := hpre1 hw
      change u₂.base (hinc.base w) ∈ W
      rwa [← hbase]
    have hcomm_fp :
        (frobHom n).left.resLE (Dpoly (p * R)) (Dpoly (frobPoly n (p * R)))
            (by rw [frobHom_preimage_Dpoly]) ≫ hinc =
          A1.left.homOfLE hle_fp ≫ fp := by
      rw [← cancel_mono (Dpoly p).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    refine ⟨R, hzr, ?_⟩
    rw [eq_homToSpec_of_top_le (hinc ≫ u₁) hW hpre1, eq_homToSpec_of_top_le (hinc ≫ u₂) hW hpre2]
    congr 2
    apply CommRingCat.hom_ext
    ext s
    have hres_eq :
        (frobHom n).left.resLE (Dpoly (p * R)) (Dpoly (frobPoly n (p * R)))
            (by rw [frobHom_preimage_Dpoly]) ≫ (hinc ≫ u₁) =
          (frobHom n).left.resLE (Dpoly (p * R)) (Dpoly (frobPoly n (p * R)))
            (by rw [frobHom_preimage_Dpoly]) ≫ (hinc ≫ u₂) := by
      rw [← Category.assoc, ← Category.assoc, hcomm_fp, Category.assoc, Category.assoc, h]
    let fr := (frobHom n).left.resLE (Dpoly (p * R)) (Dpoly (frobPoly n (p * R)))
      (by rw [frobHom_preimage_Dpoly])
    have htop1 : (Scheme.Opens.topIso (Dpoly (p * R))).hom ≫ frobAppLE n (p * R) =
        fr.appTop ≫ (Scheme.Opens.topIso (Dpoly (frobPoly n (p * R)))).hom := by
      have ht := topIso_inv_comp_resLE_appTop (frobHom n).left (Dpoly (p * R))
        (Dpoly (frobPoly n (p * R))) (by rw [frobHom_preimage_Dpoly])
      calc (Scheme.Opens.topIso (Dpoly (p * R))).hom ≫ frobAppLE n (p * R)
        _ = (Scheme.Opens.topIso (Dpoly (p * R))).hom ≫
            (frobAppLE n (p * R) ≫ (Scheme.Opens.topIso (Dpoly (frobPoly n (p * R)))).inv) ≫
            (Scheme.Opens.topIso (Dpoly (frobPoly n (p * R)))).hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = (Scheme.Opens.topIso (Dpoly (p * R))).hom ≫
            ((Scheme.Opens.topIso (Dpoly (p * R))).inv ≫ fr.appTop) ≫
            (Scheme.Opens.topIso (Dpoly (frobPoly n (p * R)))).hom := by
          dsimp only [frobAppLE]; rw [← ht]
        _ = fr.appTop ≫ (Scheme.Opens.topIso (Dpoly (frobPoly n (p * R)))).hom := by
          rw [← Category.assoc, Iso.hom_inv_id_assoc]
    apply (ConcreteCategory.bijective_of_isIso (Scheme.Opens.topIso (Dpoly (p * R))).hom).1
    apply frobAppLE_injective n hpR0
    change ((hinc ≫ u₁).appLE W ⊤ hpre1 ≫
        ((Scheme.Opens.topIso (Dpoly (p * R))).hom ≫ frobAppLE n (p * R))) s =
      ((hinc ≫ u₂).appLE W ⊤ hpre2 ≫
        ((Scheme.Opens.topIso (Dpoly (p * R))).hom ≫ frobAppLE n (p * R))) s
    rw [htop1, ← Category.assoc, ← Category.assoc]
    simp only [ConcreteCategory.comp_apply]
    congr 1
    have hpre_fr1 : (⊤ : (Dpoly (frobPoly n (p * R))).toScheme.Opens) ≤
      (fr ≫ (hinc ≫ u₁)) ⁻¹ᵁ W := by
      intro w _
      exact hpre1 (trivial : fr.base w ∈ ⊤)
    have hpre_fr2 : (⊤ : (Dpoly (frobPoly n (p * R))).toScheme.Opens) ≤
      (fr ≫ (hinc ≫ u₂)) ⁻¹ᵁ W := by
      intro w _
      exact hpre2 (trivial : fr.base w ∈ ⊤)
    have hc1 : (hinc ≫ u₁).appLE W ⊤ hpre1 ≫ fr.appTop = (fr ≫ (hinc ≫ u₁)).appLE W ⊤ hpre_fr1 := by
      rw [← appLE_top_top_eq_appTop fr (by rw [Scheme.Hom.preimage_top]),
        Scheme.Hom.appLE_comp_appLE fr (hinc ≫ u₁) W ⊤ ⊤ hpre1 (by rw [Scheme.Hom.preimage_top])]
    have hc2 : (hinc ≫ u₂).appLE W ⊤ hpre2 ≫ fr.appTop = (fr ≫ (hinc ≫ u₂)).appLE W ⊤ hpre_fr2 := by
      rw [← appLE_top_top_eq_appTop fr (by rw [Scheme.Hom.preimage_top]),
        Scheme.Hom.appLE_comp_appLE fr (hinc ≫ u₂) W ⊤ ⊤ hpre2 (by rw [Scheme.Hom.preimage_top])]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, hc1, hc2]
    exact ConcreteCategory.congr_hom (appLE_congr hres_eq W ⊤ _ _) s
  let Rof : (Dpoly p).toScheme → k0[X] := fun z => (hcov z).choose
  let Ufam : (Dpoly p).toScheme → (Dpoly p).toScheme.Opens :=
    fun z => (Dpoly p).ι ⁻¹ᵁ Dpoly (p * Rof z)
  have hUcov : TopologicalSpace.IsOpenCover Ufam := by
    rw [TopologicalSpace.IsOpenCover]
    apply top_unique
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    refine ⟨z, ?_⟩
    change (Dpoly p).ι.base z ∈ Dpoly (p * Rof z)
    rw [Dpoly_mul]
    exact ⟨z.2, (hcov z).choose_spec.1⟩
  refine ((Dpoly p).toScheme.openCoverOfIsOpenCover Ufam hUcov).hom_ext u₁ u₂ fun z => ?_
  change (Ufam z).ι ≫ u₁ = (Ufam z).ι ≫ u₂
  have hle_p : Dpoly (p * Rof z) ≤ Dpoly p := by rw [Dpoly_mul]; exact inf_le_left
  have hrange : Set.range ((Ufam z).ι ≫ (Dpoly p).ι).base ⊆
    Set.range (Dpoly (p * Rof z)).ι.base := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact w.2
  let k := IsOpenImmersion.lift (Dpoly (p * Rof z)).ι ((Ufam z).ι ≫ (Dpoly p).ι) hrange
  have hk : k ≫ (Dpoly (p * Rof z)).ι = (Ufam z).ι ≫ (Dpoly p).ι :=
    IsOpenImmersion.lift_fac _ _ hrange
  have hu : (Ufam z).ι = k ≫ A1.left.homOfLE hle_p := by
    rw [← cancel_mono (Dpoly p).ι, Category.assoc, Scheme.homOfLE_ι, hk]
  rw [hu, Category.assoc, Category.assoc, (hcov z).choose_spec.2]

private lemma frobHom_epi_scheme (n : ℕ) {Z : Scheme.{0}} {h₁ h₂ : A1.left ⟶ Z}
    (h : (frobHom n).left ≫ h₁ = (frobHom n).left ≫ h₂) : h₁ = h₂ := by
  have hD1 : Dpoly (1 : k0[X]) = ⊤ := by
    rw [Dpoly_eq]; ext q
    exact ⟨fun _ => trivial,
      fun _ hm => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm isUnit_one)⟩
  have hUcov : TopologicalSpace.IsOpenCover (fun _ : Unit => Dpoly (1 : k0[X])) := by
    rw [TopologicalSpace.IsOpenCover, hD1]; simp
  refine (A1.left.openCoverOfIsOpenCover (fun _ : Unit => Dpoly (1 : k0[X])) hUcov).hom_ext
    h₁ h₂ fun _ => ?_
  change (Dpoly (1 : k0[X])).ι ≫ h₁ = (Dpoly (1 : k0[X])).ι ≫ h₂
  apply frobHom_resLE_epi n 1 one_ne_zero
  rw [← Category.assoc, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc,
    h]

private lemma frobHom_epi (n : ℕ) {N : Over S0} {h₁ h₂ : A1 ⟶ N}
    (h : frobHom n ≫ h₁ = frobHom n ≫ h₂) : h₁ = h₂ :=
  Over.OverMorphism.ext (frobHom_epi_scheme n (congrArg Over.Hom.left h))

/-! ### Part 3c: Test objects `eFrob`, `Tnil`, and lifting `ψ (eFrob n)` through `frobHom n` -/

private lemma fnObj_ext_of_basicOpen_eq_bot (n : ℕ) {T : Over S0}
    (y₁ y₂ : {z : FObj T // z.U n = ⊤})
    (ha : T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n) =
      T.left.presheaf.map (eqToHom y₂.prop.symm).op (y₂.val.a n))
    (hbot : T.left.basicOpen (T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n)) = ⊥) :
    y₁ = y₂ := by
  let a0 := T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n)
  have hV1 : y₁.val.V = ⊥ := by
    have : y₁.val.V = T.left.basicOpen a0 := by
      dsimp only [a0]
      rw [Scheme.basicOpen_res, y₁.val.hbasic n, inf_eq_right.mpr le_top]
    exact this.trans hbot
  have hV2 : y₂.val.V = ⊥ := by
    have : y₂.val.V = T.left.basicOpen a0 := by
      dsimp only [a0]
      rw [ha, Scheme.basicOpen_res, y₂.val.hbasic n, inf_eq_right.mpr le_top]
    exact this.trans hbot
  have hVeq : y₁.val.V = y₂.val.V := hV1.trans hV2.symm
  have hUeq : y₁.val.U = y₂.val.U := by
    funext m
    by_cases hmn : m = n
    · subst hmn; exact y₁.prop.trans y₂.prop.symm
    · have hm1 : y₁.val.U m = y₁.val.V := by
        rw [← y₁.val.hdisj n m (Ne.symm hmn), y₁.prop, top_inf_eq]
      have hm2 : y₂.val.U m = y₂.val.V := by
        rw [← y₂.val.hdisj n m (Ne.symm hmn), y₂.prop, top_inf_eq]
      exact hm1.trans (hVeq.trans hm2.symm)
  have hsub : Subsingleton Γ(T.left, y₂.val.V) := hV2 ▸ inferInstance
  have hb_eq : T.left.presheaf.map (eqToHom hVeq.symm).op y₁.val.b = y₂.val.b :=
    Subsingleton.elim _ _
  refine Subtype.ext (FObj.ext' hVeq hUeq hb_eq fun m => ?_)
  by_cases hmn : m = n
  · subst hmn
    have hl : T.left.presheaf.map (eqToHom (congrFun hUeq.symm m)).op =
        T.left.presheaf.map (eqToHom y₁.prop.symm).op ≫
          T.left.presheaf.map (eqToHom y₂.prop).op := by
      rw [← T.left.presheaf.map_comp]; congr 1
    rw [hl, ConcreteCategory.comp_apply, ha, ← ConcreteCategory.comp_apply,
      presheaf_map_comp_eq _ _ (𝟙 _), T.left.presheaf.map_id, ConcreteCategory.id_apply]
  · have hm2 : y₂.val.U m = ⊥ := by
      have hdis := y₂.val.hdisj n m (Ne.symm hmn)
      rw [y₂.prop, top_inf_eq, hV2] at hdis
      exact hdis
    have : Subsingleton Γ(T.left, y₂.val.U m) := hm2 ▸ inferInstance
    exact Subsingleton.elim _ _

private def eFrob (n : ℕ) : {z : FObj A1 // z.U n = ⊤} :=
  mkFnObj n A1 (polyToΓ (Polynomial.X ^ qpow n))
    (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ _)).op (polyToΓ Polynomial.X))
    (by rw [← map_pow, ← polyToΓ_pow])

private lemma eFrob_a (n : ℕ) :
    A1.left.presheaf.map (eqToHom (eFrob n).prop.symm).op ((eFrob n).val.a n) =
      polyToΓ (Polynomial.X ^ qpow n) := by
  have h := congrArg evalA1Hom (phiFn_mkFnObj n A1 (polyToΓ (Polynomial.X ^ qpow n))
    (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ _)).op (polyToΓ Polynomial.X))
    (by rw [← map_pow, ← polyToΓ_pow]))
  change evalA1Hom (mkA1Hom A1 (A1.left.presheaf.map (eqToHom (eFrob n).prop.symm).op ((eFrob
    n).val.a n))) =
    evalA1Hom (mkA1Hom A1 (polyToΓ (Polynomial.X ^ qpow n))) at h
  rwa [evalA1Hom_mkA1Hom, evalA1Hom_mkA1Hom] at h

private lemma phiFn_eFrob (n : ℕ) :
    (phiFn n).app (op A1) (eFrob n) = frobHom n := by
  rw [eFrob, phiFn_mkFnObj]
  apply Over.OverMorphism.ext
  apply homFromSpec_injective
  change homFromSpec (homToSpec (CommRingCat.ofHom
      (Polynomial.eval₂RingHom (kHomOfOver A1) (polyToΓ (Polynomial.X ^ qpow n))))) =
    homFromSpec (Spec.map (CommRingCat.ofHom (frobPoly (K := k0) n)))
  rw [homFromSpec_toSpec, homFromSpec_Spec_map]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have h := homFromSpec_Spec_map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X]))
    have hc := ConcreteCategory.congr_hom h c
    change (homFromSpec (Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X])))).hom c =
      (Scheme.ΓSpecIso polyRing).inv (frobPoly n (Polynomial.C c))
    rw [frobPoly_C]
    exact hc
  · simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change polyToΓ (Polynomial.X ^ qpow n) =
      (Scheme.ΓSpecIso polyRing).inv (frobPoly n Polynomial.X)
    rw [frobPoly_X]
    rfl

private abbrev nilRing (r : ℕ) : CommRingCat.{0} :=
  CommRingCat.of (k0[X] ⧸ Ideal.span {(Polynomial.X : k0[X]) ^ r})

private def nilMk (r : ℕ) : k0[X] →+* nilRing r :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : k0[X]) ^ r})

private lemma nilMk_eq_zero_iff (r : ℕ) (p : k0[X]) :
    nilMk r p = 0 ↔ (Polynomial.X : k0[X]) ^ r ∣ p := by
  dsimp only [nilMk]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private abbrev Tnil (r : ℕ) : Over S0 :=
  Over.mk (Spec.map (CommRingCat.ofHom ((nilMk r).comp Polynomial.C)))

private def TnilIncl (r : ℕ) : Tnil r ⟶ A1 :=
  Over.homMk (Spec.map (CommRingCat.ofHom (nilMk r))) (by
    change Spec.map (CommRingCat.ofHom (nilMk r)) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X])) =
      Spec.map (CommRingCat.ofHom ((nilMk r).comp Polynomial.C))
    rw [← Spec.map_comp]
    rfl)

private def aNil (r : ℕ) : Γ((Tnil r).left, ⊤) :=
  (Scheme.ΓSpecIso (nilRing r)).inv (nilMk r Polynomial.X)

private lemma basicOpen_aNil_eq_bot {r : ℕ} (hr : 0 < r) :
    (Tnil r).left.basicOpen (aNil r) = ⊥ := by
  rw [← Scheme.basicOpen_pow _ _ hr]
  have h0 : aNil r ^ r = 0 := by
    dsimp only [aNil]
    rw [← map_pow, ← map_pow, (nilMk_eq_zero_iff r _).mpr dvd_rfl, map_zero]
  rw [h0, Scheme.basicOpen_zero]

private def eNil (n r : ℕ) (hr : 0 < r) : {z : FObj (Tnil r) // z.U n = ⊤} :=
  mkFnObj n (Tnil r) (aNil r) 0 (by
    have : Subsingleton Γ((Tnil r).left, (Tnil r).left.basicOpen (aNil r)) :=
      basicOpen_aNil_eq_bot hr ▸ inferInstance
    exact Subsingleton.elim _ _)

private lemma phiFn_eNil (n r : ℕ) (hr : 0 < r) :
    (phiFn n).app (op (Tnil r)) (eNil n r hr) = TnilIncl r := by
  rw [eNil, phiFn_mkFnObj]
  apply Over.OverMorphism.ext
  apply homFromSpec_injective
  change homFromSpec (homToSpec (CommRingCat.ofHom
      (Polynomial.eval₂RingHom (kHomOfOver (Tnil r)) (aNil r)))) =
    homFromSpec (Spec.map (CommRingCat.ofHom (nilMk r)))
  rw [homFromSpec_toSpec, homFromSpec_Spec_map]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro c
    simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    have h :=
      homFromSpec_Spec_map (CommRingCat.ofHom ((nilMk r).comp (Polynomial.C : k0 →+* k0[X])))
    exact ConcreteCategory.congr_hom h c
  · simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rfl

private def frobNilRingHom (n r : ℕ) : nilRing r →+* nilRing (qpow n * r) :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : k0[X]) ^ r})
    ((nilMk (qpow n * r)).comp (frobPoly n)) (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      change nilMk (qpow n * r) (frobPoly n (Polynomial.X ^ r * q)) = 0
      rw [nilMk_eq_zero_iff, map_mul, map_pow, frobPoly_X, ← pow_mul]
      exact dvd_mul_right _ _)

private lemma frobNilRingHom_nilMk (n r : ℕ) (p : k0[X]) :
    frobNilRingHom n r (nilMk r p) = nilMk (qpow n * r) (frobPoly n p) := rfl

private lemma frobNilRingHom_injective (n r : ℕ) : Function.Injective (frobNilRingHom n r) := by
  intro x y hxy
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  rcases Ideal.Quotient.mk_surjective y with ⟨q, rfl⟩
  change nilMk r p = nilMk r q
  rw [← sub_eq_zero, ← map_sub, nilMk_eq_zero_iff, Polynomial.X_pow_dvd_iff]
  have h0 : nilMk (qpow n * r) (frobPoly n (p - q)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact hxy
  rw [nilMk_eq_zero_iff, Polynomial.X_pow_dvd_iff] at h0
  intro j hj
  have hlt : qpow n * j < qpow n * r := Nat.mul_lt_mul_of_pos_left hj (qpow_pos n)
  have hc := h0 (qpow n * j) hlt
  rw [coeff_frobPoly, if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (qpow_pos n)] at hc
  exact hc

private def frobNilHom (n r : ℕ) : Tnil (qpow n * r) ⟶ Tnil r :=
  Over.homMk (Spec.map (CommRingCat.ofHom (frobNilRingHom n r))) (by
    change Spec.map (CommRingCat.ofHom (frobNilRingHom n r)) ≫
      Spec.map (CommRingCat.ofHom ((nilMk r).comp Polynomial.C)) =
      Spec.map (CommRingCat.ofHom ((nilMk (qpow n * r)).comp Polynomial.C))
    rw [← Spec.map_comp]
    congr 1
    ext c
    change frobNilRingHom n r (nilMk r (Polynomial.C c)) = nilMk (qpow n * r) (Polynomial.C c)
    rw [frobNilRingHom_nilMk, frobPoly_C])

private lemma frobNilHom_comp_TnilIncl (n r : ℕ) :
    frobNilHom n r ≫ TnilIncl r = TnilIncl (qpow n * r) ≫ frobHom n := by
  apply Over.OverMorphism.ext
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

private lemma nilMk_isUnit_of_eval_zero_ne_zero {r : ℕ} (_hr : 0 < r) {H : k0[X]}
    (hH : H.eval 0 ≠ 0) : IsUnit (nilMk r H) := by
  have hdvd : (Polynomial.X : k0[X]) ∣ H - Polynomial.C (H.eval 0) :=
    Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_zero_eq_eval_zero, sub_self])
  rcases hdvd with ⟨Q, hQ⟩
  have hH_eq : H =
    Polynomial.C (H.eval 0) * (1 + Polynomial.C (H.eval 0)⁻¹ * Polynomial.X * Q) := by
    calc H = Polynomial.C (H.eval 0) + Polynomial.X * Q := eq_add_of_sub_eq' hQ
      _ = Polynomial.C (H.eval 0) * 1 +
          (Polynomial.C (H.eval 0) * Polynomial.C (H.eval 0)⁻¹) * Polynomial.X * Q := by
        rw [mul_one, ← map_mul, mul_inv_cancel₀ hH, map_one, one_mul]
      _ = Polynomial.C (H.eval 0) * (1 + Polynomial.C (H.eval 0)⁻¹ * Polynomial.X * Q) := by ring
  rw [hH_eq, map_mul]
  have hu1 : IsUnit (nilMk r (Polynomial.C (H.eval 0))) :=
    (isUnit_iff_ne_zero.mpr hH).map ((nilMk r).comp Polynomial.C)
  have hnil : IsNilpotent (nilMk r (Polynomial.C (H.eval 0)⁻¹ * Polynomial.X * Q)) := by
    refine ⟨r, ?_⟩
    rw [← map_pow, nilMk_eq_zero_iff]
    refine ⟨(Polynomial.C (H.eval 0)⁻¹ * Q) ^ r, ?_⟩
    ring
  exact hu1.mul (by rw [map_add, map_one]; exact hnil.isUnit_one_add)

private def nilEval0 (r : ℕ) (hr : 0 < r) : nilRing r →+* k0 :=
  Ideal.Quotient.lift (Ideal.span {(Polynomial.X : k0[X]) ^ r}) (Polynomial.evalRingHom 0)
    (fun p hp => by
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp [zero_pow hr.ne'])

private lemma Tnil_subsingleton {r : ℕ} (hr : 0 < r) : Subsingleton (Tnil r).left := by
  refine ⟨fun P₁ P₂ => ?_⟩
  have hmem : ∀ (P : (Tnil r).left) (p : k0[X]), nilMk r p ∈ P.asIdeal ↔ p.eval 0 = 0 := by
    intro P p
    constructor
    · intro hp
      by_contra hne
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp (nilMk_isUnit_of_eval_zero_ne_zero
        hr hne))
    · intro h0
      have hdvd : (Polynomial.X : k0[X]) ∣ p :=
        Polynomial.X_dvd_iff.mpr (by rwa [Polynomial.coeff_zero_eq_eval_zero])
      rcases hdvd with ⟨q, rfl⟩
      have hx : nilMk r Polynomial.X ∈ P.asIdeal := by
        apply P.isPrime.mem_of_pow_mem r
        rw [← map_pow, (nilMk_eq_zero_iff r _).mpr dvd_rfl]
        exact P.asIdeal.zero_mem
      rw [map_mul]
      exact P.asIdeal.mul_mem_right _ hx
  apply PrimeSpectrum.ext
  ext x
  rcases Ideal.Quotient.mk_surjective x with ⟨p, rfl⟩
  exact (hmem P₁ p).trans (hmem P₂ p).symm

private def TnilPt (r : ℕ) (hr : 0 < r) : (Tnil r).left :=
  ⟨RingHom.ker (nilEval0 r hr), RingHom.ker_isPrime (nilEval0 r hr)⟩

private def ptZeroA1 : A1.left :=
  ⟨RingHom.ker (Polynomial.evalRingHom (0 : k0)), RingHom.ker_isPrime _⟩

private lemma TnilIncl_base_eq_ptZeroA1 (r : ℕ) (hr : 0 < r) (x : (Tnil r).left) :
    (TnilIncl r).left.base x = ptZeroA1 := by
  have hx : x = TnilPt r hr := @Subsingleton.elim _ (Tnil_subsingleton hr) x (TnilPt r hr)
  subst hx
  apply PrimeSpectrum.ext
  ext p
  rfl

private lemma mem_Dpoly_ptZeroA1_iff (p : k0[X]) :
    ptZeroA1 ∈ Dpoly p ↔ p.eval 0 ≠ 0 := by
  rw [Dpoly_eq]
  rfl

private lemma frobNilHom_map_eNil (n r : ℕ) (hr : 0 < r) :
    (FnFunctor n).map (frobNilHom n r).op (eNil n r hr) =
      (FnFunctor n).map (TnilIncl (qpow n * r)).op (eFrob n) := by
  have hqr : 0 < qpow n * r := Nat.mul_pos (qpow_pos n) hr
  let y₁ : {z : FObj (Tnil (qpow n * r)) // z.U n = ⊤} :=
    (FnFunctor n).map (frobNilHom n r).op (eNil n r hr)
  let y₂ : {z : FObj (Tnil (qpow n * r)) // z.U n = ⊤} :=
    (FnFunctor n).map (TnilIncl (qpow n * r)).op (eFrob n)
  have hphi : (phiFn n).app (op (Tnil (qpow n * r))) y₁ =
      (phiFn n).app (op (Tnil (qpow n * r))) y₂ := by
    have h1 := ConcreteCategory.congr_hom ((phiFn n).naturality (frobNilHom n r).op) (eNil n r hr)
    have h2 :=
      ConcreteCategory.congr_hom ((phiFn n).naturality (TnilIncl (qpow n * r)).op) (eFrob n)
    change (phiFn n).app (op (Tnil (qpow n * r))) y₁ =
      frobNilHom n r ≫ (phiFn n).app (op (Tnil r)) (eNil n r hr) at h1
    change (phiFn n).app (op (Tnil (qpow n * r))) y₂ =
      TnilIncl (qpow n * r) ≫ (phiFn n).app (op A1) (eFrob n) at h2
    rw [h1, h2, phiFn_eNil, phiFn_eFrob, frobNilHom_comp_TnilIncl]
  have ha : (Tnil (qpow n * r)).left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n) =
      (Tnil (qpow n * r)).left.presheaf.map (eqToHom y₂.prop.symm).op (y₂.val.a n) := by
    have h' := congrArg evalA1Hom hphi
    change evalA1Hom (mkA1Hom _ _) = evalA1Hom (mkA1Hom _ _) at h'
    rwa [evalA1Hom_mkA1Hom, evalA1Hom_mkA1Hom] at h'
  apply fnObj_ext_of_basicOpen_eq_bot n y₁ y₂ ha
  have hval : (Tnil (qpow n * r)).left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n) =
      aNil (qpow n * r) ^ qpow n := by
    have h1 := ConcreteCategory.congr_hom ((phiFn n).naturality (frobNilHom n r).op) (eNil n r hr)
    have h1' := congrArg evalA1Hom h1
    change evalA1Hom (mkA1Hom _ _) =
      evalA1Hom (frobNilHom n r ≫ (phiFn n).app (op (Tnil r)) (eNil n r hr)) at h1'
    rw [evalA1Hom_mkA1Hom, phiFn_eNil, frobNilHom_comp_TnilIncl] at h1'
    refine h1'.trans ?_
    dsimp only [evalA1Hom, Over.comp_left]
    rw [homFromSpec_comp]
    simp only [frobHom, Over.homMk_left]
    rw [homFromSpec_Spec_map]
    change (TnilIncl (qpow n * r)).left.appTop (polyToΓ (frobPoly n Polynomial.X)) = _
    rw [frobPoly_X]
    simp only [TnilIncl, Over.homMk_left, polyToΓ, aNil]
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (nilMk (qpow n * r)))
    have hn1 := ConcreteCategory.congr_hom
      (congrArg (fun g => (Scheme.ΓSpecIso polyRing).inv ≫ g ≫
        (Scheme.ΓSpecIso (nilRing (qpow n * r))).inv) hn)
      (Polynomial.X ^ qpow n)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc,
      ConcreteCategory.comp_apply] at hn1
    rw [hn1, map_pow, map_pow]
    rfl
  rw [hval, Scheme.basicOpen_pow _ _ (qpow_pos n), basicOpen_aNil_eq_bot hqr]

private lemma frobNilHom_epi (n r : ℕ) (hr : 0 < r) {N : Over S0} {h₁ h₂ : Tnil r ⟶ N}
    (h : frobNilHom n r ≫ h₁ = frobNilHom n r ≫ h₂) : h₁ = h₂ := by
  apply Over.OverMorphism.ext
  have hqr : 0 < qpow n * r := Nat.mul_pos (qpow_pos n) hr
  have : Subsingleton (Tnil r).left := Tnil_subsingleton hr
  let p0 := TnilPt r hr
  let q0 := TnilPt (qpow n * r) hqr
  have hmap : (frobNilHom n r).left.base q0 = p0 := Subsingleton.elim _ _
  have hbase_pt : h₁.left.base p0 = h₂.left.base p0 := by
    rw [← hmap]
    exact congrArg (fun f : Tnil (qpow n * r) ⟶ N => f.left.base q0) h
  let j := N.left.affineCover.idx (h₁.left.base p0)
  let W := (N.left.affineCover.f j).opensRange
  have hW : IsAffineOpen W := isAffineOpen_opensRange (N.left.affineCover.f j)
  have hpW : h₁.left.base p0 ∈ W := by
    change h₁.left.base p0 ∈ Set.range (N.left.affineCover.f j).base
    exact N.left.affineCover.covers (h₁.left.base p0)
  have hpre1 : (⊤ : (Tnil r).left.Opens) ≤ h₁.left ⁻¹ᵁ W := by
    intro x _; rw [Subsingleton.elim x p0]; exact hpW
  have hpre2 : (⊤ : (Tnil r).left.Opens) ≤ h₂.left ⁻¹ᵁ W := by
    intro x _; rw [Subsingleton.elim x p0]; change h₂.left.base p0 ∈ W; rwa [← hbase_pt]
  rw [eq_homToSpec_of_top_le h₁.left hW hpre1, eq_homToSpec_of_top_le h₂.left hW hpre2]
  congr 2
  apply CommRingCat.hom_ext
  ext s
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (frobNilRingHom n r))
  have hinj : Function.Injective (frobNilHom n r).left.appTop := by
    intro x y hxy
    have hx := ConcreteCategory.congr_hom hnat x
    have hy := ConcreteCategory.congr_hom hnat y
    simp only [ConcreteCategory.comp_apply] at hx hy
    have hEq : frobNilRingHom n r ((Scheme.ΓSpecIso (nilRing r)).hom x) =
        frobNilRingHom n r ((Scheme.ΓSpecIso (nilRing r)).hom y) := by
      simp only [frobNilHom, Over.homMk_left] at hxy
      change (CommRingCat.ofHom (frobNilRingHom n r)) ((Scheme.ΓSpecIso (nilRing r)).hom x) =
        (CommRingCat.ofHom (frobNilRingHom n r)) ((Scheme.ΓSpecIso (nilRing r)).hom y)
      rw [← hx, ← hy, hxy]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (nilRing r)).hom).1
      (frobNilRingHom_injective n r hEq)
  apply hinj
  have hpre_c1 : (⊤ : (Tnil (qpow n * r)).left.Opens) ≤ ((frobNilHom n r).left ≫ h₁.left) ⁻¹ᵁ W :=
    fun x _ => hpre1 (trivial : (frobNilHom n r).left.base x ∈ ⊤)
  have hpre_c2 : (⊤ : (Tnil (qpow n * r)).left.Opens) ≤ ((frobNilHom n r).left ≫ h₂.left) ⁻¹ᵁ W :=
    fun x _ => hpre2 (trivial : (frobNilHom n r).left.base x ∈ ⊤)
  have hc1 : h₁.left.appLE W ⊤ hpre1 ≫ (frobNilHom n r).left.appTop =
      ((frobNilHom n r).left ≫ h₁.left).appLE W ⊤ hpre_c1 := by
    rw [← appLE_top_top_eq_appTop (frobNilHom n r).left (by rw [Scheme.Hom.preimage_top]),
      Scheme.Hom.appLE_comp_appLE (frobNilHom n r).left h₁.left W ⊤ ⊤ hpre1
        (by rw [Scheme.Hom.preimage_top])]
  have hc2 : h₂.left.appLE W ⊤ hpre2 ≫ (frobNilHom n r).left.appTop =
      ((frobNilHom n r).left ≫ h₂.left).appLE W ⊤ hpre_c2 := by
    rw [← appLE_top_top_eq_appTop (frobNilHom n r).left (by rw [Scheme.Hom.preimage_top]),
      Scheme.Hom.appLE_comp_appLE (frobNilHom n r).left h₂.left W ⊤ ⊤ hpre2
        (by rw [Scheme.Hom.preimage_top])]
  change (h₁.left.appLE W ⊤ hpre1 ≫ (frobNilHom n r).left.appTop) s =
    (h₂.left.appLE W ⊤ hpre2 ≫ (frobNilHom n r).left.appTop) s
  rw [hc1, hc2]
  exact ConcreteCategory.congr_hom (appLE_congr (congrArg Over.Hom.left h) W ⊤ _ _) s

private lemma TnilIncl_appTop_polyToΓ (r : ℕ) (p : k0[X]) :
    (Scheme.ΓSpecIso (nilRing r)).hom ((TnilIncl r).left.appTop (polyToΓ p)) = nilMk r p := by
  dsimp only [TnilIncl, Over.homMk_left, polyToΓ]
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (nilMk r))
  have h1 := ConcreteCategory.congr_hom
    (congrArg (fun g => (Scheme.ΓSpecIso polyRing).inv ≫ g) h) p
  simp only [Iso.inv_hom_id_assoc, ConcreteCategory.comp_apply] at h1
  exact h1

private lemma TnilIncl_preimage_Dpoly_eq_top {r : ℕ} (hr : 0 < r) {H : k0[X]} (hH : H.eval 0 ≠ 0) :
    (⊤ : (Tnil r).left.Opens) ≤ (TnilIncl r).left ⁻¹ᵁ Dpoly H := by
  intro x _
  change (TnilIncl r).left.base x ∈ Dpoly H
  rw [TnilIncl_base_eq_ptZeroA1 r hr x, mem_Dpoly_ptZeroA1_iff]
  exact hH

private lemma TnilIncl_appLE_locPoly {r : ℕ} (hr : 0 < r) {H : k0[X]} (hH : H.eval 0 ≠ 0)
    (u : k0[X]) :
    (Scheme.ΓSpecIso (nilRing r)).hom
      ((TnilIncl r).left.appLE (Dpoly H) ⊤ (TnilIncl_preimage_Dpoly_eq_top hr hH) (locPoly H u)) =
    nilMk r u := by
  have hstep : (TnilIncl r).left.appLE (Dpoly H) ⊤ (TnilIncl_preimage_Dpoly_eq_top hr hH)
        (locPoly H u) = (TnilIncl r).left.appTop (polyToΓ u) := by
    change (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ H))).op ≫
      (TnilIncl r).left.appLE (Dpoly H) ⊤ (TnilIncl_preimage_Dpoly_eq_top hr hH)) (polyToΓ u) = _
    rw [Scheme.Hom.map_appLE, appLE_top_top_eq_appTop]
  rw [hstep]
  exact TnilIncl_appTop_polyToΓ r u

private lemma factor_through_frobHom (n : ℕ) (N : Over S0)
    (ψ : FnFunctor n ⟶ yoneda.obj N) :
    ∃ h : A1 ⟶ N,
      frobHom n ≫ h = ψ.app (op A1) (eFrob n) ∧
      ∀ (r : ℕ) (hr : 0 < r), TnilIncl r ≫ h = ψ.app (op (Tnil r)) (eNil n r hr) := by
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  let g : A1 ⟶ N := ψ.app (op A1) (eFrob n)
  let uOf : (r : ℕ) → 0 < r → (Tnil r ⟶ N) := fun r hr => ψ.app (op (Tnil r)) (eNil n r hr)
  have hu_compat : ∀ (r : ℕ) (hr : 0 < r),
      frobNilHom n r ≫ uOf r hr = TnilIncl (qpow n * r) ≫ g := by
    intro r hr
    have h1 := ConcreteCategory.congr_hom (ψ.naturality (frobNilHom n r).op) (eNil n r hr)
    have h2 := ConcreteCategory.congr_hom (ψ.naturality (TnilIncl (qpow n * r)).op) (eFrob n)
    change ψ.app _ ((FnFunctor n).map (frobNilHom n r).op (eNil n r hr)) =
      frobNilHom n r ≫ uOf r hr at h1
    change ψ.app _ ((FnFunctor n).map (TnilIncl (qpow n * r)).op (eFrob n)) =
      TnilIncl (qpow n * r) ≫ g at h2
    rw [← h1, ← h2, frobNilHom_map_eNil n r hr]
  -- Step A: Lift `g` locally around `ptZeroA1`
  let j0 := N.left.affineCover.idx (g.left.base ptZeroA1)
  let W0 := (N.left.affineCover.f j0).opensRange
  have hW0 : IsAffineOpen W0 := isAffineOpen_opensRange (N.left.affineCover.f j0)
  have hp0W0 : g.left.base ptZeroA1 ∈ W0 := by
    change g.left.base ptZeroA1 ∈ Set.range (N.left.affineCover.f j0).base
    exact N.left.affineCover.covers (g.left.base ptZeroA1)
  rcases (isAffineOpen_top A1.left).exists_basicOpen_le (V := g.left ⁻¹ᵁ W0) ⟨ptZeroA1, hp0W0⟩
      (trivial : ptZeroA1 ∈ (⊤ : A1.left.Opens)) with ⟨f0Γ, hf0le, hp0f0⟩
  let f0 : k0[X] := (Scheme.ΓSpecIso polyRing).hom f0Γ
  have hf0_eq : A1.left.basicOpen f0Γ = Dpoly f0 := by
    dsimp only [Dpoly, f0]
    rw [polyToΓ_hom_inv]
  rw [hf0_eq] at hf0le hp0f0
  rcases pow_qpow_mem_range_frobPoly n f0 with ⟨H, hH_eq⟩
  have hDH : Dpoly (frobPoly n H) = Dpoly f0 := by
    rw [hH_eq, Dpoly_pow f0 (qpow_pos n)]
  have hH_le : Dpoly (frobPoly n H) ≤ g.left ⁻¹ᵁ W0 := hDH.symm ▸ hf0le
  have hH_eval0 : H.eval 0 ≠ 0 := by
    have hf0_eval0 : f0.eval 0 ≠ 0 := (mem_Dpoly_ptZeroA1_iff f0).mp hp0f0
    have hev : (frobPoly n H).eval 0 = H.eval 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_frobPoly, if_pos (dvd_zero _),
        Nat.zero_div, Polynomial.coeff_zero_eq_eval_zero]
    rw [← hev, hH_eq, Polynomial.eval_pow]
    exact pow_ne_zero _ hf0_eval0
  have hH0 : H ≠ 0 := fun h0 => hH_eval0 (by simp [h0])
  have hfH_eval0 : (frobPoly n H).eval 0 ≠ 0 := by
    rw [hH_eq, Polynomial.eval_pow]
    exact pow_ne_zero _ ((mem_Dpoly_ptZeroA1_iff f0).mp hp0f0)
  let γ0 : Γ(N.left, W0) ⟶ Γ(A1.left, Dpoly (frobPoly n H)) :=
    g.left.appLE W0 (Dpoly (frobPoly n H)) hH_le
  have hγ0_mem : ∀ s : Γ(N.left, W0), ∃ s' : Γ(A1.left, Dpoly H), frobAppLE n H s' = γ0 s := by
    intro s
    rcases exists_locPoly_mul_eq (frobPoly n H) (γ0 s) with ⟨P, d, hP⟩
    let r := P.natDegree + 1
    have hr : 0 < r := Nat.succ_pos _
    have hqr : 0 < qpow n * r := Nat.mul_pos (qpow_pos n) hr
    have hdeg_lt : P.natDegree < qpow n * r := by
      have hq2 : 2 ≤ qpow n := by unfold qpow; exact Nat.le_self_pow (Nat.succ_ne_zero n) 2
      dsimp only [r]; nlinarith
    have : Subsingleton (Tnil r).left := Tnil_subsingleton hr
    have hu_pre : (⊤ : (Tnil r).left.Opens) ≤ (uOf r hr).left ⁻¹ᵁ W0 := by
      intro x _
      have hx : x = (frobNilHom n r).left.base (TnilPt (qpow n * r) hqr) := Subsingleton.elim _ _
      rw [hx]
      change (frobNilHom n r ≫ uOf r hr).left.base (TnilPt (qpow n * r) hqr) ∈ W0
      rw [hu_compat r hr]
      change g.left.base ((TnilIncl (qpow n * r)).left.base (TnilPt (qpow n * r) hqr)) ∈ W0
      rw [TnilIncl_base_eq_ptZeroA1 _ hqr]
      exact hp0W0
    let b_nil : nilRing r :=
      (Scheme.ΓSpecIso (nilRing r)).hom ((uOf r hr).left.appLE W0 ⊤ hu_pre s)
    rcases Ideal.Quotient.mk_surjective b_nil with ⟨B, hB⟩
    have hcomp_s : (Scheme.ΓSpecIso (nilRing (qpow n * r))).hom
        ((TnilIncl (qpow n * r)).left.appLE (Dpoly (frobPoly n H)) ⊤
          (TnilIncl_preimage_Dpoly_eq_top hqr hfH_eval0) (γ0 s)) =
        nilMk (qpow n * r) (frobPoly n B) := by
      have hpre_c1 : (⊤ : (Tnil (qpow n * r)).left.Opens) ≤
          ((TnilIncl (qpow n * r)).left ≫ g.left) ⁻¹ᵁ W0 :=
        fun x _ => hH_le (TnilIncl_preimage_Dpoly_eq_top hqr hfH_eval0 (trivial : x ∈ ⊤))
      have hpre_c2 : (⊤ : (Tnil (qpow n * r)).left.Opens) ≤
          ((frobNilHom n r).left ≫ (uOf r hr).left) ⁻¹ᵁ W0 :=
        fun x _ => hu_pre (trivial : (frobNilHom n r).left.base x ∈ ⊤)
      have hL := Scheme.Hom.appLE_comp_appLE (TnilIncl (qpow n * r)).left g.left
        W0 (Dpoly (frobPoly n H)) ⊤ hH_le (TnilIncl_preimage_Dpoly_eq_top hqr hfH_eval0)
      have hR := Scheme.Hom.appLE_comp_appLE (frobNilHom n r).left (uOf r hr).left
        W0 ⊤ ⊤ hu_pre (by rw [Scheme.Hom.preimage_top])
      have hstep : (TnilIncl (qpow n * r)).left.appLE (Dpoly (frobPoly n H)) ⊤
            (TnilIncl_preimage_Dpoly_eq_top hqr hfH_eval0) (γ0 s) =
          (frobNilHom n r).left.appTop ((uOf r hr).left.appLE W0 ⊤ hu_pre s) := by
        have heq_l : (TnilIncl (qpow n * r)).left ≫ g.left =
            (frobNilHom n r).left ≫ (uOf r hr).left :=
          congrArg Over.Hom.left (hu_compat r hr).symm
        change (γ0 ≫ (TnilIncl (qpow n * r)).left.appLE (Dpoly (frobPoly n H)) ⊤
          (TnilIncl_preimage_Dpoly_eq_top hqr hfH_eval0)) s = _
        rw [hL, appLE_congr heq_l W0 ⊤ _ hpre_c2,
          ← hR, appLE_top_top_eq_appTop, ConcreteCategory.comp_apply]
      rw [hstep]
      have hnat := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (frobNilRingHom n r)))
        ((uOf r hr).left.appLE W0 ⊤ hu_pre s)
      simp only [ConcreteCategory.comp_apply] at hnat
      simp only [frobNilHom, Over.homMk_left]
      rw [hnat]
      change frobNilRingHom n r b_nil = nilMk (qpow n * r) (frobPoly n B)
      rw [← hB]
      exact frobNilRingHom_nilMk n r B
    have hP_mod : (Polynomial.X : k0[X]) ^ (qpow n * r) ∣ P - frobPoly n (H ^ d * B) := by
      rw [← nilMk_eq_zero_iff, map_sub, sub_eq_zero]
      have hφ := congrArg
        ((Scheme.ΓSpecIso (nilRing (qpow n * r))).hom.hom.comp
          ((TnilIncl (qpow n * r)).left.appLE (Dpoly (frobPoly n H)) ⊤
            (TnilIncl_preimage_Dpoly_eq_top hqr hfH_eval0)).hom) hP
      simp only [RingHom.comp_apply, map_mul, map_pow] at hφ
      change (Scheme.ΓSpecIso _).hom ((TnilIncl _).left.appLE _ _ _ (locPoly _ (frobPoly n H))) ^
        d *
          (Scheme.ΓSpecIso _).hom ((TnilIncl _).left.appLE _ _ _ (γ0 s)) =
        (Scheme.ΓSpecIso _).hom ((TnilIncl _).left.appLE _ _ _ (locPoly _ P)) at hφ
      rw [TnilIncl_appLE_locPoly hqr hfH_eval0, TnilIncl_appLE_locPoly hqr hfH_eval0, hcomp_s] at hφ
      rw [← hφ, map_mul, map_pow, map_mul, map_pow]
    rcases mem_range_frobPoly_of_dvd_sub n r P (H ^ d * B) hdeg_lt hP_mod with ⟨P0, hP0⟩
    let uH := (locPoly_isUnit H).unit
    refine ⟨((uH⁻¹ : Γ(A1.left, Dpoly H)ˣ) : Γ(A1.left, Dpoly H)) ^ d * locPoly H P0, ?_⟩
    have hu_cancel : locPoly (frobPoly n H) (frobPoly n H) ^ d *
        frobAppLE n H (((uH⁻¹ : Γ(A1.left, Dpoly H)ˣ) : Γ(A1.left, Dpoly H)) ^ d * locPoly H P0) =
        locPoly (frobPoly n H) (frobPoly n H) ^ d * γ0 s := by
      rw [hP, ← hP0, ← frobAppLE_locPoly, map_mul, map_pow, ← mul_assoc, ← mul_pow,
        ← frobAppLE_locPoly, ← map_mul, show locPoly H H = (uH : Γ(A1.left, Dpoly H)) from rfl,
        Units.mul_inv, map_one, one_pow, one_mul]
    exact ((locPoly_isUnit (frobPoly n H)).pow d).mul_left_cancel hu_cancel
  let γ0' : Γ(N.left, W0) ⟶ Γ(A1.left, Dpoly H) :=
    liftRingHomOfInjective (frobAppLE n H) (frobAppLE_injective n hH0) γ0 hγ0_mem
  have hγ0'_spec : γ0' ≫ frobAppLE n H = γ0 := by
    apply CommRingCat.hom_ext
    ext s
    exact (hγ0_mem s).choose_spec
  -- Step B: Lift `g` locally around EVERY point `y : A1.left` using generic point `η`
  let η : A1.left := ⟨⊥, Ideal.isPrime_bot⟩
  have hη_mem : ∀ p : k0[X], p ≠ 0 → η ∈ Dpoly p := fun p hp => by
    rw [Dpoly_eq]
    exact hp
  have hfpH0 : frobPoly n H ≠ 0 := fun h0 => hH0 (frobPoly_injective n (by simpa using h0))
  have hηW0 : g.left.base η ∈ W0 := hH_le (hη_mem _ hfpH0)
  have hlocal : ∀ y : A1.left, ∃ (Q : k0[X]) (hQ : Q ≠ 0) (hy : y ∈ Dpoly Q)
      (h_y : (Dpoly Q).toScheme ⟶ N.left),
      (frobHom n).left.resLE (Dpoly Q) (Dpoly (frobPoly n Q)) (by rw [frobHom_preimage_Dpoly]) ≫
        h_y =
        (Dpoly (frobPoly n Q)).ι ≫ g.left := by
    intro y
    rcases frobHom_surjective n y with ⟨x, hx⟩
    let j := N.left.affineCover.idx (g.left.base x)
    let W := (N.left.affineCover.f j).opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange (N.left.affineCover.f j)
    have hxW : g.left.base x ∈ W := by
      change g.left.base x ∈ Set.range (N.left.affineCover.f j).base
      exact N.left.affineCover.covers (g.left.base x)
    rcases (isAffineOpen_top A1.left).exists_basicOpen_le (V := g.left ⁻¹ᵁ W) ⟨x, hxW⟩
        (trivial : x ∈ (⊤ : A1.left.Opens)) with ⟨fΓ, hfle, hxf⟩
    let f : k0[X] := (Scheme.ΓSpecIso polyRing).hom fΓ
    have hf_eq : A1.left.basicOpen fΓ = Dpoly f := by
      dsimp only [Dpoly, f]
      rw [polyToΓ_hom_inv]
    rw [hf_eq] at hfle hxf
    rcases pow_qpow_mem_range_frobPoly n f with ⟨Q, hQ_eq⟩
    have hDQ : Dpoly (frobPoly n Q) = Dpoly f := by
      rw [hQ_eq, Dpoly_pow f (qpow_pos n)]
    have hQ_le : Dpoly (frobPoly n Q) ≤ g.left ⁻¹ᵁ W := hDQ.symm ▸ hfle
    have hxQ : x ∈ Dpoly (frobPoly n Q) := hDQ.symm ▸ hxf
    have hyQ : y ∈ Dpoly Q := by
      rw [← hx]
      change x ∈ (frobHom n).left ⁻¹ᵁ Dpoly Q
      rwa [frobHom_preimage_Dpoly]
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, Dpoly, polyToΓ_zero, Scheme.basicOpen_zero] at hyQ
      exact hyQ
    have hfpQ0 : frobPoly n Q ≠ 0 := fun h0 => hQ0 (frobPoly_injective n (by simpa using h0))
    have hηW : g.left.base η ∈ W := hQ_le (hη_mem _ hfpQ0)
    -- Pick `d₀ : Γ(N, W0)` with `g(η) ∈ N.basicOpen d₀ ≤ W ⊓ W0`
    rcases hW0.exists_basicOpen_le (V := W ⊓ W0) ⟨g.left.base η, ⟨hηW, hηW0⟩⟩ hηW0
      with ⟨d0, hd0_le, hη_d0⟩
    let U0 := N.left.basicOpen d0
    have hU0_le_W : U0 ≤ W := le_trans hd0_le inf_le_left
    have hU0_le_W0 : U0 ≤ W0 := le_trans hd0_le inf_le_right
    have hη_U0 : η ∈ g.left ⁻¹ᵁ U0 := hη_d0
    rcases (isAffineOpen_top A1.left).exists_basicOpen_le (V := g.left ⁻¹ᵁ U0) ⟨η, hη_U0⟩
        (trivial : η ∈ (⊤ : A1.left.Opens)) with ⟨eΓ, hele, hηe⟩
    let e : k0[X] := (Scheme.ΓSpecIso polyRing).hom eΓ
    have he_eq : A1.left.basicOpen eΓ = Dpoly e := by
      dsimp only [Dpoly, e]
      rw [polyToΓ_hom_inv]
    rw [he_eq] at hele hηe
    have he0 : e ≠ 0 := by
      intro h0; rw [h0, Dpoly, polyToΓ_zero, Scheme.basicOpen_zero] at hηe; exact hηe
    rcases pow_qpow_mem_range_frobPoly n e with ⟨E, hE_eq⟩
    have hDE : Dpoly (frobPoly n E) = Dpoly e := by rw [hE_eq, Dpoly_pow e (qpow_pos n)]
    have hE_le : Dpoly (frobPoly n E) ≤ g.left ⁻¹ᵁ U0 := hDE.symm ▸ hele
    have hE0 : E ≠ 0 := fun h0 => pow_ne_zero (qpow n) he0 (by rw [← hE_eq, h0, map_zero])
    let M : k0[X] := H * Q * E
    have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero hH0 hQ0) hE0
    have hfpM0 : frobPoly n M ≠ 0 := fun h0 => hM0 (frobPoly_injective n (by simpa using h0))
    have hM_le_H : Dpoly (frobPoly n M) ≤ Dpoly (frobPoly n H) := by
      dsimp only [M]; rw [map_mul, map_mul, Dpoly_mul, Dpoly_mul]
      exact le_trans inf_le_left inf_le_left
    have hM_le_Q : Dpoly (frobPoly n M) ≤ Dpoly (frobPoly n Q) := by
      dsimp only [M]; rw [map_mul, map_mul, Dpoly_mul, Dpoly_mul]
      exact le_trans inf_le_left inf_le_right
    have hM_le_E : Dpoly (frobPoly n M) ≤ Dpoly (frobPoly n E) := by
      dsimp only [M]; rw [map_mul, map_mul, Dpoly_mul, Dpoly_mul]
      exact inf_le_right
    have hM_le_U0 : Dpoly (frobPoly n M) ≤ g.left ⁻¹ᵁ U0 := le_trans hM_le_E hE_le
    let γ : Γ(N.left, W) ⟶ Γ(A1.left, Dpoly (frobPoly n Q)) :=
      g.left.appLE W (Dpoly (frobPoly n Q)) hQ_le
    have hγ_mem : ∀ s : Γ(N.left, W), ∃ s' : Γ(A1.left, Dpoly Q), frobAppLE n Q s' = γ s := by
      intro s
      let _ := Scheme.algebra_section_section_basicOpen d0
      have : IsLocalization.Away d0 Γ(N.left, U0) := hW0.isLocalization_basicOpen d0
      let sU0 : Γ(N.left, U0) := N.left.presheaf.map (homOfLE hU0_le_W).op s
      rcases IsLocalization.surj (Submonoid.powers d0) sU0 with ⟨⟨r0, ⟨_, ⟨k, rfl⟩⟩⟩, hr0⟩
      -- Pull back `(d0|_{U0})^k * sU0 = r0|_{U0}` to `Dpoly (frobPoly n M)`
      let gM := g.left.appLE U0 (Dpoly (frobPoly n M)) hM_le_U0
      have hrelM : (g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0) ^ k *
          (A1.left.presheaf.map (homOfLE hM_le_Q).op (γ s)) =
          g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) r0 := by
        have h1 : gM (algebraMap (Γ(N.left, W0)) (Γ(N.left, U0)) (d0 ^ k)) =
            (g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0) ^ k := by
          rw [map_pow, map_pow]
          congr 1
          change (N.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ d0)).op ≫ gM) d0 = _
          rw [Scheme.Hom.map_appLE]
        have h2 : gM sU0 = A1.left.presheaf.map (homOfLE hM_le_Q).op (γ s) := by
          change (N.left.presheaf.map (homOfLE hU0_le_W).op ≫ gM) s =
            (γ ≫ A1.left.presheaf.map (homOfLE hM_le_Q).op) s
          rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
        have h3 : gM (algebraMap (Γ(N.left, W0)) (Γ(N.left, U0)) r0) =
            g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) r0 := by
          change (N.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ d0)).op ≫ gM) r0 = _
          rw [Scheme.Hom.map_appLE]
        dsimp only at hr0
        have hmul := congrArg gM hr0
        rw [map_mul gM.hom] at hmul
        rw [h1, h2, h3] at hmul
        rw [mul_comm]
        exact hmul
      -- Relate `g.appLE W0 (Dpoly (frobPoly n M))` to `γ0`
      have hresW0 : ∀ t : Γ(N.left, W0),
          g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) t =
          A1.left.presheaf.map (homOfLE hM_le_H).op (γ0 t) := fun t => by
        change _ = (γ0 ≫ A1.left.presheaf.map (homOfLE hM_le_H).op) t
        rw [Scheme.Hom.appLE_map]
      rcases exists_locPoly_mul_eq (frobPoly n Q) (γ s) with ⟨P, d, hP⟩
      rcases exists_locPoly_mul_eq H (γ0' d0) with ⟨Ad, d1, hAd⟩
      rcases exists_locPoly_mul_eq H (γ0' r0) with ⟨Ar, d2, hAr⟩
      have hAd0 : Ad ≠ 0 := by
        intro h0
        have hu_d0 : IsUnit (g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0)
          := by
          have hu0 : IsUnit (algebraMap (Γ(N.left, W0)) (Γ(N.left, U0)) d0) :=
            IsLocalization.Away.algebraMap_isUnit d0
          have heq : gM (algebraMap (Γ(N.left, W0)) (Γ(N.left, U0)) d0) =
              g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0 := by
            change (N.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ d0)).op ≫ gM) d0 = _
            rw [Scheme.Hom.map_appLE]
          rw [← heq]
          exact hu0.map gM.hom
        have hzero : γ0' d0 = 0 := by
          rw [h0, map_zero] at hAd
          exact ((locPoly_isUnit H).pow d1).mul_left_cancel (by rw [hAd, mul_zero])
        have hg0 : g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0 = 0 := by
          rw [hresW0, ← hγ0'_spec, ConcreteCategory.comp_apply, hzero, map_zero, map_zero]
        rw [hg0] at hu_d0
        have h10 : (1 : Γ(A1.left, Dpoly (frobPoly n M))) = 0 := (isUnit_zero_iff.mp hu_d0).symm
        exact one_ne_zero (locPoly_injective hfpM0 (by rw [map_one, map_zero, h10]))
      have hAdM : locPoly (frobPoly n M) (frobPoly n H) ^ d1 *
          g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0 =
          locPoly (frobPoly n M) (frobPoly n Ad) := by
        have h1 := congrArg (A1.left.presheaf.map (homOfLE hM_le_H).op)
          (congrArg (frobAppLE n H) hAd)
        simp only [map_mul, map_pow, frobAppLE_locPoly, locPoly_comp_res] at h1
        rw [hresW0, ← hγ0'_spec]
        exact h1
      have hArM : locPoly (frobPoly n M) (frobPoly n H) ^ d2 *
          g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) r0 =
          locPoly (frobPoly n M) (frobPoly n Ar) := by
        have h1 := congrArg (A1.left.presheaf.map (homOfLE hM_le_H).op)
          (congrArg (frobAppLE n H) hAr)
        simp only [map_mul, map_pow, frobAppLE_locPoly, locPoly_comp_res] at h1
        rw [hresW0, ← hγ0'_spec]
        exact h1
      have hPM : locPoly (frobPoly n M) (frobPoly n Q) ^ d *
          A1.left.presheaf.map (homOfLE hM_le_Q).op (γ s) =
          locPoly (frobPoly n M) P := by
        have h1 := congrArg (A1.left.presheaf.map (homOfLE hM_le_Q).op) hP
        simp only [map_mul, map_pow, locPoly_comp_res] at h1
        exact h1
      have hpoly_eq : frobPoly n (H ^ d2 * Ad ^ k) * P =
          frobPoly n (H ^ (k * d1) * Q ^ d * Ar) := by
        apply locPoly_injective hfpM0
        simp only [map_mul, map_pow]
        calc locPoly (frobPoly n M) (frobPoly n H) ^ d2 *
              locPoly (frobPoly n M) (frobPoly n Ad) ^ k * locPoly (frobPoly n M) P
          _ = locPoly (frobPoly n M) (frobPoly n H) ^ d2 *
              (locPoly (frobPoly n M) (frobPoly n H) ^ d1 *
                g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0) ^ k *
              (locPoly (frobPoly n M) (frobPoly n Q) ^ d *
                A1.left.presheaf.map (homOfLE hM_le_Q).op (γ s)) := by rw [hAdM, hPM]
          _ = locPoly (frobPoly n M) (frobPoly n H) ^ (k * d1) *
              locPoly (frobPoly n M) (frobPoly n Q) ^ d *
              (locPoly (frobPoly n M) (frobPoly n H) ^ d2 *
                ((g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) d0) ^ k *
                  A1.left.presheaf.map (homOfLE hM_le_Q).op (γ s))) := by
            rw [mul_pow, ← pow_mul, mul_comm d1 k]; ring
          _ = locPoly (frobPoly n M) (frobPoly n H) ^ (k * d1) *
              locPoly (frobPoly n M) (frobPoly n Q) ^ d *
              (locPoly (frobPoly n M) (frobPoly n H) ^ d2 *
                g.left.appLE W0 (Dpoly (frobPoly n M)) (le_trans hM_le_H hH_le) r0) := by
            rw [hrelM]
          _ = locPoly (frobPoly n M) (frobPoly n H) ^ (k * d1) *
              locPoly (frobPoly n M) (frobPoly n Q) ^ d *
              locPoly (frobPoly n M) (frobPoly n Ar) := by rw [hArM]
      rcases mem_range_frobPoly_of_mul n (H ^ d2 * Ad ^ k) P (H ^ (k * d1) * Q ^ d * Ar)
        (mul_ne_zero (pow_ne_zero d2 hH0) (pow_ne_zero k hAd0)) hpoly_eq with ⟨P0, hP0⟩
      let uQ := (locPoly_isUnit Q).unit
      refine ⟨((uQ⁻¹ : Γ(A1.left, Dpoly Q)ˣ) : Γ(A1.left, Dpoly Q)) ^ d * locPoly Q P0, ?_⟩
      have hu_cancel : locPoly (frobPoly n Q) (frobPoly n Q) ^ d *
          frobAppLE n Q (((uQ⁻¹ : Γ(A1.left, Dpoly Q)ˣ) : Γ(A1.left, Dpoly Q)) ^ d * locPoly Q P0) =
          locPoly (frobPoly n Q) (frobPoly n Q) ^ d * γ s := by
        rw [hP, ← hP0, ← frobAppLE_locPoly, map_mul, map_pow, ← mul_assoc, ← mul_pow,
          ← frobAppLE_locPoly, ← map_mul, show locPoly Q Q = (uQ : Γ(A1.left, Dpoly Q)) from rfl,
          Units.mul_inv, map_one, one_pow, one_mul]
      exact ((locPoly_isUnit (frobPoly n Q)).pow d).mul_left_cancel hu_cancel
    let γ' : Γ(N.left, W) ⟶ Γ(A1.left, Dpoly Q) :=
      liftRingHomOfInjective (frobAppLE n Q) (frobAppLE_injective n hQ0) γ hγ_mem
    have hγ'_spec : γ' ≫ frobAppLE n Q = γ := by
      apply CommRingCat.hom_ext; ext s; exact (hγ_mem s).choose_spec
    refine ⟨Q, hQ0, hyQ, mkOpenToScheme (Dpoly Q) hW γ', ?_⟩
    rw [resLE_comp_mkOpenToScheme, show (frobHom n).left.appLE (Dpoly Q) (Dpoly (frobPoly n Q)) _ =
        frobAppLE n Q from rfl, hγ'_spec, ← eq_mkOpenToScheme_of_resLE g.left hW _ hQ_le]
  -- Step C: Glue `{h_y}` across `A1.left`
  let Qof : A1.left → k0[X] := fun y => (hlocal y).choose
  have hQ0of : ∀ y, Qof y ≠ 0 := fun y => (hlocal y).choose_spec.choose
  have hyQof : ∀ y, y ∈ Dpoly (Qof y) := fun y => (hlocal y).choose_spec.choose_spec.choose
  let hof : (y : A1.left) → (Dpoly (Qof y)).toScheme ⟶ N.left :=
    fun y => (hlocal y).choose_spec.choose_spec.choose_spec.choose
  have hof_spec : ∀ y,
      (frobHom n).left.resLE (Dpoly (Qof y)) (Dpoly (frobPoly n (Qof y)))
          (by rw [frobHom_preimage_Dpoly]) ≫ hof y =
        (Dpoly (frobPoly n (Qof y))).ι ≫ g.left :=
    fun y => (hlocal y).choose_spec.choose_spec.choose_spec.choose_spec
  let Ufam : A1.left → A1.left.Opens := fun y => Dpoly (Qof y)
  have hUcov : TopologicalSpace.IsOpenCover Ufam := by
    rw [TopologicalSpace.IsOpenCover]
    apply top_unique
    intro y _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨y, hyQof y⟩
  have hagree : ∀ y₁ y₂ : A1.left,
      A1.left.homOfLE (inf_le_left : Ufam y₁ ⊓ Ufam y₂ ≤ Ufam y₁) ≫ hof y₁ =
      A1.left.homOfLE (inf_le_right : Ufam y₁ ⊓ Ufam y₂ ≤ Ufam y₂) ≫ hof y₂ := by
    intro y₁ y₂
    have heq_inf : Ufam y₁ ⊓ Ufam y₂ = Dpoly (Qof y₁ * Qof y₂) := (Dpoly_mul _ _).symm
    have hmul0 : Qof y₁ * Qof y₂ ≠ 0 := mul_ne_zero (hQ0of y₁) (hQ0of y₂)
    have hle1 : Dpoly (Qof y₁ * Qof y₂) ≤ Ufam y₁ := by
      dsimp only [Ufam]; rw [Dpoly_mul]; exact inf_le_left
    have hle2 : Dpoly (Qof y₁ * Qof y₂) ≤ Ufam y₂ := by
      dsimp only [Ufam]; rw [Dpoly_mul]; exact inf_le_right
    have hle_eq : A1.left.homOfLE (inf_le_left : Ufam y₁ ⊓ Ufam y₂ ≤ Ufam y₁) ≫ hof y₁ =
        A1.left.homOfLE (inf_le_right : Ufam y₁ ⊓ Ufam y₂ ≤ Ufam y₂) ≫ hof y₂ ↔
        A1.left.homOfLE hle1 ≫ hof y₁ = A1.left.homOfLE hle2 ≫ hof y₂ := by
      let e := A1.left.homOfLE (le_of_eq heq_inf)
      let e' := A1.left.homOfLE (le_of_eq heq_inf.symm)
      have he1 : e' ≫ A1.left.homOfLE (inf_le_left : Ufam y₁ ⊓ Ufam y₂ ≤ Ufam y₁) =
        A1.left.homOfLE hle1 := by
        rw [← cancel_mono (Ufam y₁).ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι]
      have he2 : e' ≫ A1.left.homOfLE (inf_le_right : Ufam y₁ ⊓ Ufam y₂ ≤ Ufam y₂) =
        A1.left.homOfLE hle2 := by
        rw [← cancel_mono (Ufam y₂).ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι]
      have hee' : e ≫ e' = 𝟙 _ := by
        rw [← cancel_mono (Ufam y₁ ⊓ Ufam y₂).ι, Category.assoc, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Category.id_comp]
      constructor
      · intro h; rw [← he1, ← he2, Category.assoc, Category.assoc, h]
      · intro h
        calc A1.left.homOfLE inf_le_left ≫ hof y₁
          _ = (e ≫ e') ≫ A1.left.homOfLE inf_le_left ≫ hof y₁ := by rw [hee', Category.id_comp]
          _ = e ≫ (e' ≫ A1.left.homOfLE inf_le_left) ≫ hof y₁ := by simp only [Category.assoc]
          _ = e ≫ A1.left.homOfLE hle1 ≫ hof y₁ := by rw [he1]
          _ = e ≫ A1.left.homOfLE hle2 ≫ hof y₂ := by rw [h]
          _ = e ≫ (e' ≫ A1.left.homOfLE inf_le_right) ≫ hof y₂ := by rw [he2]
          _ = (e ≫ e') ≫ A1.left.homOfLE inf_le_right ≫ hof y₂ := by simp only [Category.assoc]
          _ = A1.left.homOfLE inf_le_right ≫ hof y₂ := by rw [hee', Category.id_comp]
    rw [hle_eq]
    apply frobHom_resLE_epi n (Qof y₁ * Qof y₂) hmul0
    have hcomm1 : (frobHom n).left.resLE (Dpoly (Qof y₁ * Qof y₂)) (Dpoly (frobPoly n (Qof y₁ *
      Qof y₂)))
        (by rw [frobHom_preimage_Dpoly]) ≫ A1.left.homOfLE hle1 =
        A1.left.homOfLE (by rw [map_mul, Dpoly_mul]; exact inf_le_left) ≫
        (frobHom n).left.resLE (Dpoly (Qof y₁)) (Dpoly (frobPoly n (Qof y₁)))
          (by rw [frobHom_preimage_Dpoly]) := by
      rw [← cancel_mono (Ufam y₁).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    have hcomm2 : (frobHom n).left.resLE (Dpoly (Qof y₁ * Qof y₂)) (Dpoly (frobPoly n (Qof y₁ *
      Qof y₂)))
        (by rw [frobHom_preimage_Dpoly]) ≫ A1.left.homOfLE hle2 =
        A1.left.homOfLE (by rw [map_mul, Dpoly_mul]; exact inf_le_right) ≫
        (frobHom n).left.resLE (Dpoly (Qof y₂)) (Dpoly (frobPoly n (Qof y₂)))
          (by rw [frobHom_preimage_Dpoly]) := by
      rw [← cancel_mono (Ufam y₂).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    rw [← Category.assoc, hcomm1, Category.assoc, hof_spec y₁, ← Category.assoc, Scheme.homOfLE_ι]
    rw [← Category.assoc, hcomm2, Category.assoc, hof_spec y₂, ← Category.assoc, Scheme.homOfLE_ι]
  rcases glueOpenMorphisms Ufam hUcov hof hagree with ⟨hLeft, hhLeft⟩
  have hcomp_g : (frobHom n).left ≫ hLeft = g.left := by
    let Vfam : A1.left → A1.left.Opens := fun y => Dpoly (frobPoly n (Qof y))
    have hVcov : TopologicalSpace.IsOpenCover Vfam := by
      rw [TopologicalSpace.IsOpenCover]
      apply top_unique
      intro x _
      rw [TopologicalSpace.Opens.mem_iSup]
      refine ⟨(frobHom n).left.base x, ?_⟩
      change x ∈ Dpoly (frobPoly n (Qof ((frobHom n).left.base x)))
      rw [← frobHom_preimage_Dpoly]
      exact hyQof ((frobHom n).left.base x)
    refine (A1.left.openCoverOfIsOpenCover Vfam hVcov).hom_ext _ _ fun y => ?_
    change (Dpoly (frobPoly n (Qof y))).ι ≫ (frobHom n).left ≫ hLeft =
      (Dpoly (frobPoly n (Qof y))).ι ≫ g.left
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι (frobHom n).left
      (by rw [frobHom_preimage_Dpoly] : Dpoly (frobPoly n (Qof y)) ≤
        (frobHom n).left ⁻¹ᵁ Dpoly (Qof y)),
      Category.assoc, hhLeft y, hof_spec y]
  have hOver : hLeft ≫ N.hom = A1.hom := by
    apply frobHom_epi_scheme n
    rw [← Category.assoc, hcomp_g, Over.w g, Over.w (frobHom n)]
  let h : A1 ⟶ N := Over.homMk hLeft hOver
  have hh_g : frobHom n ≫ h = g := Over.OverMorphism.ext hcomp_g
  refine ⟨h, hh_g, fun r hr => ?_⟩
  apply frobNilHom_epi n r hr
  rw [← Category.assoc, frobNilHom_comp_TnilIncl, Category.assoc, hh_g, hu_compat r hr]

/-! ### Part 3d: Universal scheme `Tuniv` and `isCoarseModuliSpace_fn` -/

private def univPoly (n m r : ℕ) : (k0[X])[X] :=
  Polynomial.C ((Polynomial.X : k0[X]) ^ r) *
    (Polynomial.X ^ qpow n - Polynomial.C ((Polynomial.X : k0[X]) ^ (qpow n * m + 1)))

private abbrev univRing (n m r : ℕ) : CommRingCat.{0} :=
  CommRingCat.of ((k0[X])[X] ⧸ Ideal.span {univPoly n m r})

private def univMk (n m r : ℕ) : (k0[X])[X] →+* univRing n m r :=
  Ideal.Quotient.mk (Ideal.span {univPoly n m r})

private lemma univMk_eq_zero_iff (n m r : ℕ) (F : (k0[X])[X]) :
    univMk n m r F = 0 ↔ univPoly n m r ∣ F := by
  dsimp only [univMk]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private abbrev Tuniv (n m r : ℕ) : Over S0 :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := kRing) (S := univRing n m r)
    ((univMk n m r).comp (Polynomial.C.comp (Polynomial.C : k0 →+* k0[X])))))

private abbrev nilPolyRing (r : ℕ) : CommRingCat.{0} :=
  CommRingCat.of ((nilRing r)[X])

private abbrev TnilPoly (r : ℕ) : Over S0 :=
  Over.mk (Spec.map (CommRingCat.ofHom (R := kRing) (S := nilPolyRing r)
    (Polynomial.C.comp ((nilMk r).comp (Polynomial.C : k0 →+* k0[X])))))

private def TnilPolyProj (r : ℕ) : TnilPoly r ⟶ Tnil r :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.C : nilRing r →+* (nilRing r)[X]))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)

private def piNil (n m r : ℕ) : univRing n m r →+* nilPolyRing r :=
  Ideal.Quotient.lift (Ideal.span {univPoly n m r}) (Polynomial.mapRingHom (nilMk r)) (fun F hF =>
    by
    rw [Ideal.mem_span_singleton] at hF
    rcases hF with ⟨Q, rfl⟩
    change Polynomial.map (nilMk r) (univPoly n m r * Q) = 0
    rw [Polynomial.map_mul, univPoly, Polynomial.map_mul, Polynomial.map_C,
      (nilMk_eq_zero_iff r _).mpr dvd_rfl, map_zero, zero_mul, zero_mul])

private def piFrob (n m r : ℕ) : univRing n m r →+* polyRing :=
  Ideal.Quotient.lift (Ideal.span {univPoly n m r})
    (Polynomial.eval₂RingHom (frobPoly n) (Polynomial.X ^ (qpow n * m + 1))) (fun F hF => by
      rw [Ideal.mem_span_singleton] at hF
      rcases hF with ⟨Q, rfl⟩
      simp only [univPoly, map_mul, map_sub, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C, frobPoly_X, ← pow_mul]
      rw [mul_comm (qpow n * m + 1) (qpow n), sub_self, mul_zero, zero_mul])

private def iotaNil (n m r : ℕ) : TnilPoly r ⟶ Tuniv n m r :=
  Over.homMk (Spec.map (CommRingCat.ofHom (piNil n m r))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    change piNil n m r (univMk n m r (Polynomial.C (Polynomial.C c))) = _
    dsimp only [piNil, univMk]
    simp [nilMk])

private def iotaFrob (n m r : ℕ) : A1 ⟶ Tuniv n m r :=
  Over.homMk (Spec.map (CommRingCat.ofHom (piFrob n m r))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    dsimp only [piFrob, univMk]
    rw [Ideal.Quotient.lift_mk]
    simp [frobPoly_C])

private lemma piNil_eq_zero_iff (n m r : ℕ) (F : (k0[X])[X]) :
    piNil n m r (univMk n m r F) = 0 ↔ Polynomial.C ((Polynomial.X : k0[X]) ^ r) ∣ F := by
  constructor
  · intro h0
    have hcoeff : ∀ j, (Polynomial.X : k0[X]) ^ r ∣ F.coeff j := fun j => by
      rw [← nilMk_eq_zero_iff]
      have hj := congrArg (fun p : (nilRing r)[X] => p.coeff j) h0
      simpa [piNil, univMk] using hj
    refine ⟨∑ j ∈ F.support,
      Polynomial.C (F.coeff j /ₘ ((Polynomial.X : k0[X]) ^ r)) * Polynomial.X ^ j, ?_⟩
    ext j
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    by_cases hj : j ∈ F.support
    · rw [Finset.sum_eq_single j]
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one]
        rcases hcoeff j with ⟨q, hq⟩
        rw [hq, Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_pow r)]
      · intro i _ hij
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hij.symm, mul_zero]
      · intro h'; exact absurd hj h'
    · have hFj : F.coeff j = 0 := Polynomial.notMem_support_iff.mp hj
      rw [hFj, Finset.sum_eq_zero, mul_zero]
      intro i hi
      have hij : j ≠ i := fun heq => hj (heq ▸ hi)
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hij, mul_zero]
  · rintro ⟨G, rfl⟩
    change Polynomial.map (nilMk r) (Polynomial.C (Polynomial.X ^ r) * G) = 0
    rw [Polynomial.map_mul, Polynomial.map_C, (nilMk_eq_zero_iff r _).mpr dvd_rfl, map_zero,
      zero_mul]

private lemma eval₂_frobPoly_dvd {K : Type*} [Field K] (n m : ℕ) (G : (K[X])[X])
    (hG_frob : Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1)) G = 0) :
    (Polynomial.X ^ qpow n - Polynomial.C ((Polynomial.X : K[X]) ^ (qpow n * m + 1))) ∣ G := by
  let P : (K[X])[X] :=
    Polynomial.X ^ qpow n - Polynomial.C ((Polynomial.X : K[X]) ^ (qpow n * m + 1))
  have hPmonic : P.Monic := Polynomial.monic_X_pow_sub_C _ (qpow_pos n).ne'
  have hPdeg : P.natDegree = qpow n := Polynomial.natDegree_X_pow_sub_C
  let R : (K[X])[X] := G %ₘ P
  have hG_eq : R + P * (G /ₘ P) = G := Polynomial.modByMonic_add_div G P
  have hR_frob : Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1)) R = 0 := by
    have hP0 : Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1)) P = 0 := by
      dsimp only [P]
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_pow, frobPoly_X,
        ← pow_mul, ← pow_mul, mul_comm (qpow n * m + 1) (qpow n), sub_self]
    have := congrArg (Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1))) hG_eq
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, zero_mul, add_zero, hG_frob] at this
    exact this
  have hR_coeff_hi : ∀ i ≥ qpow n, R.coeff i = 0 := by
    intro i hi
    by_cases hR0 : R = 0
    · simp [hR0]
    · apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hlt : R.degree < P.degree := Polynomial.degree_modByMonic_lt G hPmonic
      have hnat : R.natDegree < P.natDegree :=
        (Polynomial.natDegree_lt_natDegree_iff hR0).mpr hlt
      omega
  have hR0 : R = 0 := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < qpow n
    · apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      let N := qpow n * k + j * (qpow n * m + 1)
      have hsum : Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1)) R =
          ∑ i ∈ Finset.range (qpow n),
            frobPoly n (R.coeff i) * Polynomial.X ^ (i * (qpow n * m + 1)) := by
        rw [Polynomial.eval₂_eq_sum_range' (n := qpow n)]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← pow_mul, mul_comm i]
        · by_cases hR0' : R = 0
          · rw [hR0', Polynomial.natDegree_zero]; exact qpow_pos n
          · have hlt : R.degree < P.degree := Polynomial.degree_modByMonic_lt G hPmonic
            have hnat : R.natDegree < P.natDegree :=
              (Polynomial.natDegree_lt_natDegree_iff hR0').mpr hlt
            omega
      have hcN := congrArg (fun p : K[X] => p.coeff N) hR_frob
      rw [hsum, Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hcN
      rw [Finset.sum_eq_single j] at hcN
      · rw [Polynomial.coeff_mul_X_pow, coeff_frobPoly, if_pos (dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ (qpow_pos n)] at hcN
        exact hcN
      · intro i hi hij
        have hi_lt : i < qpow n := Finset.mem_range.mp hi
        rw [mul_comm, Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · rw [coeff_frobPoly]
          rw [if_neg]
          intro hdvd
          rcases hdvd with ⟨t, ht⟩
          have hmod1 : N % qpow n = j := by
            dsimp only [N]
            have : qpow n * k + j * (qpow n * m + 1) = j + qpow n * (k + j * m) := by ring
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
          have hmod2 : N % qpow n = i := by
            have hN_eq : N = i + qpow n * (t + i * m) := by
              have hsub : N - i * (qpow n * m + 1) + i * (qpow n * m + 1) = N :=
                Nat.sub_add_cancel hle
              rw [ht] at hsub
              calc N = qpow n * t + i * (qpow n * m + 1) := hsub.symm
                _ = i + qpow n * (t + i * m) := by ring
            rw [hN_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi_lt]
          exact hij (hmod2.symm.trans hmod1)
        · rfl
      · intro h'; exact absurd (Finset.mem_range.mpr hj) h'
    · exact hR_coeff_hi j (Nat.le_of_not_lt hj)
  rw [hR0, zero_add] at hG_eq
  exact ⟨G /ₘ P, hG_eq.symm⟩

private lemma univ_joint_injective (n m r : ℕ) (u : univRing n m r)
    (h1 : piNil n m r u = 0) (h2 : piFrob n m r u = 0) : u = 0 := by
  rcases Ideal.Quotient.mk_surjective u with ⟨F, rfl⟩
  change univMk n m r F = 0
  rw [univMk_eq_zero_iff]
  rcases (piNil_eq_zero_iff n m r F).mp h1 with ⟨G, rfl⟩
  have hG_frob : Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1)) G = 0 := by
    have hmul : Polynomial.X ^ (qpow n * r) *
        Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1)) G = 0 := by
      have h2' : Polynomial.eval₂ (frobPoly n) (Polynomial.X ^ (qpow n * m + 1))
          (Polynomial.C (Polynomial.X ^ r) * G) = 0 := h2
      rwa [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_pow, frobPoly_X, ← pow_mul] at h2'
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)
  rcases eval₂_frobPoly_dvd n m G hG_frob with ⟨Q, hQ⟩
  refine ⟨Q, ?_⟩
  rw [univPoly, mul_assoc, ← hQ]

private lemma univ_joint_epi (n m r : ℕ) (hr : 0 < r) {Z : Scheme.{0}}
    {f₁ f₂ : (Tuniv n m r).left ⟶ Z}
    (h1 : (iotaNil n m r).left ≫ f₁ = (iotaNil n m r).left ≫ f₂)
    (h2 : (iotaFrob n m r).left ≫ f₁ = (iotaFrob n m r).left ≫ f₂) : f₁ = f₂ := by
  have : IsAffine (Tuniv n m r).left := inferInstanceAs (IsAffine (Spec (univRing n m r)))
  have : IsAffine (TnilPoly r).left := inferInstanceAs (IsAffine (Spec (nilPolyRing r)))
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  have hbase : f₁.base = f₂.base := by
    ext P
    by_cases ha : univMk n m r (Polynomial.C Polynomial.X) ∈ P.asIdeal
    · have har : univMk n m r (Polynomial.C (Polynomial.X ^ r)) ∈ P.asIdeal := by
        rw [map_pow, map_pow]
        exact P.asIdeal.pow_mem_of_mem ha r hr
      have hsurj : Function.Surjective (piNil n m r) := by
        intro q
        rcases Polynomial.map_surjective (nilMk r) Ideal.Quotient.mk_surjective q with ⟨F, rfl⟩
        exact ⟨univMk n m r F, rfl⟩
      have hker : RingHom.ker (piNil n m r) ≤ P.asIdeal := by
        intro u hu
        rcases Ideal.Quotient.mk_surjective u with ⟨F, rfl⟩
        rcases (piNil_eq_zero_iff n m r F).mp hu with ⟨G, rfl⟩
        change univMk n m r (Polynomial.C (Polynomial.X ^ r) * G) ∈ P.asIdeal
        rw [map_mul]
        exact P.asIdeal.mul_mem_right _ har
      let Q : Ideal (nilPolyRing r) := P.asIdeal.map (piNil n m r)
      have : P.asIdeal.IsPrime := P.isPrime
      have hQprime : Q.IsPrime := Ideal.map_isPrime_of_surjective hsurj hker
      have hQP : (iotaNil n m r).left.base ⟨Q, hQprime⟩ = P := by
        apply PrimeSpectrum.ext
        change Q.comap (piNil n m r) = P.asIdeal
        have hker' : Ideal.comap (piNil n m r) ⊥ ≤ P.asIdeal := hker
        rw [Ideal.comap_map_of_surjective _ hsurj, sup_eq_left.mpr hker']
      rw [← hQP]
      exact congrArg (fun g : (TnilPoly r).left ⟶ Z => g.base ⟨Q, hQprime⟩) h1
    · have hpiFrob_C : ∀ p : k0[X], piFrob n m r (univMk n m r (Polynomial.C p)) = frobPoly n p :=
        fun p => by dsimp only [piFrob, univMk]; simp
      let I : Ideal (k0[X]) := {
        carrier := {p : k0[X] | ∃ u ∈ P.asIdeal, piFrob n m r u = p ^ qpow n}
        add_mem' := by
          rintro p₁ p₂ ⟨u₁, hu₁, hp₁⟩ ⟨u₂, hu₂, hp₂⟩
          refine ⟨u₁ + u₂, P.asIdeal.add_mem hu₁ hu₂, ?_⟩
          rw [map_add, hp₁, hp₂]
          unfold qpow
          exact (pow_two_pow_add _ _ _).symm
        zero_mem' := ⟨0, P.asIdeal.zero_mem, by rw [map_zero, zero_pow (qpow_pos n).ne']⟩
        smul_mem' := by
          rintro s p ⟨u, hu, hp⟩
          rcases pow_qpow_mem_range_frobPoly n s with ⟨S, hS⟩
          refine ⟨univMk n m r (Polynomial.C S) * u, P.asIdeal.mul_mem_left _ hu, ?_⟩
          rw [map_mul, hp, hpiFrob_C, smul_eq_mul, hS, mul_pow]
      }
      have hker_frob : ∀ w : univRing n m r, piFrob n m r w = 0 → w ∈ P.asIdeal := by
        intro w hw
        have hzero : univMk n m r (Polynomial.C (Polynomial.X ^ r)) * w = 0 := by
          apply univ_joint_injective n m r
          · rw [map_mul, (piNil_eq_zero_iff n m r _).mpr dvd_rfl, zero_mul]
          · rw [map_mul, hw, mul_zero]
        have hmem0 : univMk n m r (Polynomial.C Polynomial.X) ^ r * w ∈ P.asIdeal := by
          rw [← map_pow, ← map_pow, hzero]
          exact P.asIdeal.zero_mem
        rcases P.isPrime.mem_or_mem hmem0 with hpow | hwP
        · exact absurd (P.isPrime.mem_of_pow_mem r hpow) ha
        · exact hwP
      have hIprime : I.IsPrime := by
        refine ⟨?_, ?_⟩
        · intro htop
          have h1' : (1 : k0[X]) ∈ I := htop ▸ Submodule.mem_top
          rcases h1' with ⟨u, hu, hu1⟩
          rw [one_pow] at hu1
          have hsub : u - 1 ∈ P.asIdeal :=
            hker_frob (u - 1) (by rw [map_sub, hu1, map_one, sub_self])
          have h1P : (1 : univRing n m r) ∈ P.asIdeal := by
            have := P.asIdeal.sub_mem hu hsub
            rwa [sub_sub_cancel] at this
          exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1P isUnit_one)
        · rintro p₁ p₂ ⟨u, hu, hup⟩
          rcases pow_qpow_mem_range_frobPoly n p₁ with ⟨P₁, hP₁⟩
          rcases pow_qpow_mem_range_frobPoly n p₂ with ⟨P₂, hP₂⟩
          have hsub : u - univMk n m r (Polynomial.C P₁) * univMk n m r (Polynomial.C P₂) ∈
            P.asIdeal :=
            hker_frob _ (by
              rw [map_sub, map_mul, hup, hpiFrob_C, hpiFrob_C, hP₁, hP₂, mul_pow, sub_self])
          have hprod : univMk n m r (Polynomial.C P₁) * univMk n m r (Polynomial.C P₂) ∈ P.asIdeal
            := by
            have := P.asIdeal.sub_mem hu hsub
            rwa [sub_sub_cancel] at this
          rcases P.isPrime.mem_or_mem hprod with h1' | h2'
          · exact Or.inl ⟨univMk n m r (Polynomial.C P₁), h1', (hpiFrob_C P₁).trans hP₁⟩
          · exact Or.inr ⟨univMk n m r (Polynomial.C P₂), h2', (hpiFrob_C P₂).trans hP₂⟩
      have hIP : (iotaFrob n m r).left.base ⟨I, hIprime⟩ = P := by
        apply PrimeSpectrum.ext
        ext v
        change piFrob n m r v ∈ I ↔ v ∈ P.asIdeal
        constructor
        · rintro ⟨u, hu, huv⟩
          have hsub : u - v ^ qpow n ∈ P.asIdeal :=
            hker_frob _ (by rw [map_sub, map_pow, huv, sub_self])
          have hvpow : v ^ qpow n ∈ P.asIdeal := by
            have := P.asIdeal.sub_mem hu hsub
            rwa [sub_sub_cancel] at this
          exact P.isPrime.mem_of_pow_mem _ hvpow
        · intro hv
          exact ⟨v ^ qpow n, P.asIdeal.pow_mem_of_mem hv _ (qpow_pos n), map_pow _ _ _⟩
      rw [← hIP]
      exact congrArg (fun g : A1.left ⟶ Z => g.base ⟨I, hIprime⟩) h2
  -- Local agreement on every basic open of `Spec (univRing n m r)`
  have hcov : ∀ x : (Tuniv n m r).left, ∃ sΓ : Γ((Tuniv n m r).left, ⊤),
      x ∈ (Tuniv n m r).left.basicOpen sΓ ∧
      ((Tuniv n m r).left.basicOpen sΓ).ι ≫ f₁ = ((Tuniv n m r).left.basicOpen sΓ).ι ≫ f₂ := by
    intro x
    let j := Z.affineCover.idx (f₁.base x)
    let W := (Z.affineCover.f j).opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange (Z.affineCover.f j)
    have hxW : f₁.base x ∈ W := by
      change f₁.base x ∈ Set.range (Z.affineCover.f j).base
      exact Z.affineCover.covers (f₁.base x)
    rcases (isAffineOpen_top (Tuniv n m r).left).exists_basicOpen_le (V := f₁ ⁻¹ᵁ W) ⟨x, hxW⟩
        (trivial : x ∈ (⊤ : (Tuniv n m r).left.Opens)) with ⟨sΓ, hsle, hxs⟩
    have hsle2 : (Tuniv n m r).left.basicOpen sΓ ≤ f₂ ⁻¹ᵁ W := by
      intro z hz; change f₂.base z ∈ W; rw [← hbase]; exact hsle hz
    refine ⟨sΓ, hxs, ?_⟩
    rw [eq_mkOpenToScheme_of_resLE f₁ hW _ hsle, eq_mkOpenToScheme_of_resLE f₂ hW _ hsle2]
    congr 1
    apply CommRingCat.hom_ext
    ext t
    let U := (Tuniv n m r).left.basicOpen sΓ
    let _ := Scheme.algebra_section_section_basicOpen sΓ
    have : IsLocalization.Away sΓ Γ((Tuniv n m r).left, U) :=
      (isAffineOpen_top (Tuniv n m r).left).isLocalization_basicOpen sΓ
    let δ : Γ((Tuniv n m r).left, U) := f₁.appLE W U hsle t - f₂.appLE W U hsle2 t
    suffices hδ : δ = 0 from sub_eq_zero.mp hδ
    rcases IsLocalization.surj (Submonoid.powers sΓ) δ with ⟨⟨wΓ, ⟨_, ⟨d, rfl⟩⟩⟩, hw⟩
    dsimp only at hw
    let s : univRing n m r := (Scheme.ΓSpecIso (univRing n m r)).hom sΓ
    let w : univRing n m r := (Scheme.ΓSpecIso (univRing n m r)).hom wΓ
    -- Pull back `δ` along `iotaNil`
    have hδ_nil : (iotaNil n m r).left.appLE U ((iotaNil n m r).left ⁻¹ᵁ U) le_rfl δ = 0 := by
      rw [map_sub, sub_eq_zero]
      have hL1 := Scheme.Hom.appLE_comp_appLE (iotaNil n m r).left f₁ W U
        ((iotaNil n m r).left ⁻¹ᵁ U) hsle le_rfl
      have hL2 := Scheme.Hom.appLE_comp_appLE (iotaNil n m r).left f₂ W U
        ((iotaNil n m r).left ⁻¹ᵁ U) hsle2 le_rfl
      change (f₁.appLE W U hsle ≫ (iotaNil n m r).left.appLE U _ le_rfl) t =
        (f₂.appLE W U hsle2 ≫ (iotaNil n m r).left.appLE U _ le_rfl) t
      rw [hL1, hL2]
      exact ConcreteCategory.congr_hom (appLE_congr h1 W _ _ _) t
    -- Pull back `δ` along `iotaFrob`
    have hδ_frob : (iotaFrob n m r).left.appLE U ((iotaFrob n m r).left ⁻¹ᵁ U) le_rfl δ = 0 := by
      rw [map_sub, sub_eq_zero]
      have hL1 := Scheme.Hom.appLE_comp_appLE (iotaFrob n m r).left f₁ W U
        ((iotaFrob n m r).left ⁻¹ᵁ U) hsle le_rfl
      have hL2 := Scheme.Hom.appLE_comp_appLE (iotaFrob n m r).left f₂ W U
        ((iotaFrob n m r).left ⁻¹ᵁ U) hsle2 le_rfl
      change (f₁.appLE W U hsle ≫ (iotaFrob n m r).left.appLE U _ le_rfl) t =
        (f₂.appLE W U hsle2 ≫ (iotaFrob n m r).left.appLE U _ le_rfl) t
      rw [hL1, hL2]
      exact ConcreteCategory.congr_hom (appLE_congr h2 W _ _ _) t
    -- Deduce `∃ k₁, piNil (s ^ k₁ * w) = 0`
    have hk1 : ∃ k₁ : ℕ, piNil n m r (s ^ k₁ * w) = 0 := by
      let s1Γ := (iotaNil n m r).left.appTop sΓ
      let w1Γ := (iotaNil n m r).left.appTop wΓ
      have hpre1 : (iotaNil n m r).left ⁻¹ᵁ U = (TnilPoly r).left.basicOpen s1Γ :=
        Scheme.preimage_basicOpen (iotaNil n m r).left sΓ
      have hw1 : (TnilPoly r).left.presheaf.map
            (homOfLE (Scheme.basicOpen_le _ s1Γ)).op w1Γ = 0 := by
        have hstep := congrArg ((iotaNil n m r).left.appLE U ((TnilPoly r).left.basicOpen s1Γ)
          (by rw [hpre1])) hw
        rw [map_mul] at hstep
        have hδ1 : (iotaNil n m r).left.appLE U ((TnilPoly r).left.basicOpen s1Γ)
            (by rw [hpre1]) δ = 0 := by
          have := congrArg ((TnilPoly r).left.presheaf.map (eqToHom hpre1.symm).op) hδ_nil
          rw [map_zero] at this
          rw [← this]
          change _ = ((iotaNil n m r).left.appLE U _ le_rfl ≫
            (TnilPoly r).left.presheaf.map (eqToHom hpre1.symm).op) δ
          rw [Scheme.Hom.appLE_map]
        rw [hδ1, zero_mul] at hstep
        have hw_app : (iotaNil n m r).left.appLE U ((TnilPoly r).left.basicOpen s1Γ) (by rw [hpre1])
            (algebraMap (Γ((Tuniv n m r).left, ⊤)) (Γ((Tuniv n m r).left, U)) wΓ) =
            (TnilPoly r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ s1Γ)).op w1Γ := by
          change ((Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ sΓ)).op ≫
            (iotaNil n m r).left.appLE U _ _) wΓ = _
          rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE]
          rfl
        rw [hw_app] at hstep
        exact hstep.symm
      let _ := Scheme.algebra_section_section_basicOpen s1Γ
      have : IsLocalization.Away s1Γ Γ((TnilPoly r).left, (TnilPoly r).left.basicOpen s1Γ) :=
        (isAffineOpen_top (TnilPoly r).left).isLocalization_basicOpen s1Γ
      have hw1' : algebraMap (Γ((TnilPoly r).left, ⊤))
          (Γ((TnilPoly r).left, (TnilPoly r).left.basicOpen s1Γ)) w1Γ =
          algebraMap (Γ((TnilPoly r).left, ⊤)) _ 0 := by rw [map_zero]; exact hw1
      rcases (IsLocalization.eq_iff_exists (Submonoid.powers s1Γ) _).mp hw1' with
        ⟨⟨_, ⟨k₁, rfl⟩⟩, hk₁⟩
      rw [mul_zero] at hk₁
      refine ⟨k₁, ?_⟩
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (R := univRing n m r) (S := nilPolyRing r) (piNil n m r))
      have hs1 : (Scheme.ΓSpecIso (nilPolyRing r)).hom s1Γ = piNil n m r s := by
        simp only [s1Γ, s, iotaNil, Over.homMk_left]
        have := ConcreteCategory.congr_hom hnat sΓ
        simp only [ConcreteCategory.comp_apply] at this
        exact this
      have hw1s : (Scheme.ΓSpecIso (nilPolyRing r)).hom w1Γ = piNil n m r w := by
        simp only [w1Γ, w, iotaNil, Over.homMk_left]
        have := ConcreteCategory.congr_hom hnat wΓ
        simp only [ConcreteCategory.comp_apply] at this
        exact this
      have h0 := congrArg (Scheme.ΓSpecIso (nilPolyRing r)).hom hk₁
      simp only [map_mul, map_pow, map_zero, hs1, hw1s] at h0
      rw [map_mul, map_pow]
      exact h0
    -- Deduce `∃ k₂, piFrob (s ^ k₂ * w) = 0`
    have hk2 : ∃ k₂ : ℕ, piFrob n m r (s ^ k₂ * w) = 0 := by
      let s2Γ := (iotaFrob n m r).left.appTop sΓ
      let w2Γ := (iotaFrob n m r).left.appTop wΓ
      have hpre2 : (iotaFrob n m r).left ⁻¹ᵁ U = A1.left.basicOpen s2Γ :=
        Scheme.preimage_basicOpen (iotaFrob n m r).left sΓ
      have hw2 : A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ s2Γ)).op w2Γ = 0 := by
        have hstep := congrArg ((iotaFrob n m r).left.appLE U (A1.left.basicOpen s2Γ)
          (by rw [hpre2])) hw
        rw [map_mul] at hstep
        have hδ2 : (iotaFrob n m r).left.appLE U (A1.left.basicOpen s2Γ) (by rw [hpre2]) δ = 0 := by
          have := congrArg (A1.left.presheaf.map (eqToHom hpre2.symm).op) hδ_frob
          rw [map_zero] at this
          rw [← this]
          change _ = ((iotaFrob n m r).left.appLE U _ le_rfl ≫
            A1.left.presheaf.map (eqToHom hpre2.symm).op) δ
          rw [Scheme.Hom.appLE_map]
        rw [hδ2, zero_mul] at hstep
        have hw_app : (iotaFrob n m r).left.appLE U (A1.left.basicOpen s2Γ) (by rw [hpre2])
            (algebraMap (Γ((Tuniv n m r).left, ⊤)) (Γ((Tuniv n m r).left, U)) wΓ) =
            A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ s2Γ)).op w2Γ := by
          change ((Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ sΓ)).op ≫
            (iotaFrob n m r).left.appLE U _ _) wΓ = _
          rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE]
          rfl
        rw [hw_app] at hstep
        exact hstep.symm
      let _ := Scheme.algebra_section_section_basicOpen s2Γ
      have : IsLocalization.Away s2Γ Γ(A1.left, A1.left.basicOpen s2Γ) :=
        (isAffineOpen_top A1.left).isLocalization_basicOpen s2Γ
      have hw2' : algebraMap (Γ(A1.left, ⊤)) (Γ(A1.left, A1.left.basicOpen s2Γ)) w2Γ =
          algebraMap (Γ(A1.left, ⊤)) _ 0 := by rw [map_zero]; exact hw2
      rcases (IsLocalization.eq_iff_exists (Submonoid.powers s2Γ) _).mp hw2' with
        ⟨⟨_, ⟨k₂, rfl⟩⟩, hk₂⟩
      rw [mul_zero] at hk₂
      refine ⟨k₂, ?_⟩
      have hnat := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom (R := univRing n m r) (S := polyRing) (piFrob n m r))
      have hs2 : (Scheme.ΓSpecIso polyRing).hom s2Γ = piFrob n m r s := by
        have h := ConcreteCategory.congr_hom hnat sΓ
        simp only [ConcreteCategory.comp_apply] at h
        dsimp only [s2Γ, s]
        simp only [iotaFrob, Over.homMk_left]
        exact h
      have hw2s : (Scheme.ΓSpecIso polyRing).hom w2Γ = piFrob n m r w := by
        have h := ConcreteCategory.congr_hom hnat wΓ
        simp only [ConcreteCategory.comp_apply] at h
        dsimp only [w2Γ, w]
        simp only [iotaFrob, Over.homMk_left]
        exact h
      have h0 := congrArg (Scheme.ΓSpecIso polyRing).hom hk₂
      simp only [map_mul, map_pow, map_zero, hs2, hw2s] at h0
      rw [map_mul, map_pow]
      exact h0
    rcases hk1 with ⟨k₁, hk₁⟩
    rcases hk2 with ⟨k₂, hk₂⟩
    let k := max k₁ k₂
    have hsw : s ^ k * w = 0 := by
      apply univ_joint_injective n m r
      · have hsplit : s ^ k * w = s ^ (k - k₁) * (s ^ k₁ * w) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left k₁ k₂)]
        rw [hsplit, map_mul, hk₁, mul_zero]
      · have hsplit : s ^ k * w = s ^ (k - k₂) * (s ^ k₂ * w) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right k₁ k₂)]
        rw [hsplit, map_mul, hk₂, mul_zero]
    have hswΓ : sΓ ^ k * wΓ = 0 := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (univRing n m r)).hom).1
      rw [map_mul, map_pow, map_zero]
      exact hsw
    have hmul0 : algebraMap (Γ((Tuniv n m r).left, ⊤)) (Γ((Tuniv n m r).left,
      U)) (sΓ ^ (k + d)) * δ = 0 := by
      rw [pow_add, map_mul, mul_assoc, mul_comm _ δ, hw, ← map_mul, hswΓ, map_zero]
    exact ((IsLocalization.Away.algebraMap_isUnit sΓ).pow (k + d)).mul_left_cancel
      (by rw [← map_pow, hmul0, mul_zero])
  let sOf : (Tuniv n m r).left → Γ((Tuniv n m r).left, ⊤) := fun x => (hcov x).choose
  let Ufam : (Tuniv n m r).left → (Tuniv n m r).left.Opens :=
    fun x => (Tuniv n m r).left.basicOpen (sOf x)
  have hUcov : TopologicalSpace.IsOpenCover Ufam := by
    rw [TopologicalSpace.IsOpenCover]
    apply top_unique
    intro x _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact ⟨x, (hcov x).choose_spec.1⟩
  exact ((Tuniv n m r).left.openCoverOfIsOpenCover Ufam hUcov).hom_ext f₁ f₂
    fun x => (hcov x).choose_spec.2

private def aUniv (n m r : ℕ) : Γ((Tuniv n m r).left, ⊤) :=
  (Scheme.ΓSpecIso (univRing n m r)).inv (univMk n m r (Polynomial.C Polynomial.X))

private def cUniv (n m r : ℕ) : Γ((Tuniv n m r).left, ⊤) :=
  (Scheme.ΓSpecIso (univRing n m r)).inv (univMk n m r Polynomial.X)

private noncomputable def bUniv (n m r : ℕ) :
    Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r)) := by
  have : IsAffine (Tuniv n m r).left := inferInstanceAs (IsAffine (Spec (univRing n m r)))
  let _ := Scheme.algebra_section_section_basicOpen (aUniv n m r)
  have : IsLocalization.Away (aUniv n m r)
      Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r)) :=
    (isAffineOpen_top (Tuniv n m r).left).isLocalization_basicOpen (aUniv n m r)
  let ua := (IsLocalization.Away.algebraMap_isUnit
    (S := Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r))) (aUniv n m r)).unit
  exact ((ua⁻¹ : Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r))ˣ) : _) ^ m *
    (Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op (cUniv n m r)

private lemma bUniv_rel (n m r : ℕ) :
    (Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op
        (aUniv n m r) ^ m * bUniv n m r =
      (Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op
        (cUniv n m r) := by
  dsimp only [bUniv]
  have : IsAffine (Tuniv n m r).left := inferInstanceAs (IsAffine (Spec (univRing n m r)))
  let _ := Scheme.algebra_section_section_basicOpen (aUniv n m r)
  have : IsLocalization.Away (aUniv n m r)
      Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r)) :=
    (isAffineOpen_top (Tuniv n m r).left).isLocalization_basicOpen (aUniv n m r)
  let ua := (IsLocalization.Away.algebraMap_isUnit
    (S := Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r))) (aUniv n m r)).unit
  rw [← mul_assoc, ← mul_pow,
    show (Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op
      (aUniv n m r) = (ua : _) from rfl,
    Units.mul_inv, one_pow, one_mul]

private lemma bUniv_pow (n m r : ℕ) :
    (Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op
      (aUniv n m r) = bUniv n m r ^ qpow n := by
  have : IsAffine (Tuniv n m r).left := inferInstanceAs (IsAffine (Spec (univRing n m r)))
  let _ := Scheme.algebra_section_section_basicOpen (aUniv n m r)
  have : IsLocalization.Away (aUniv n m r)
      Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r)) :=
    (isAffineOpen_top (Tuniv n m r).left).isLocalization_basicOpen (aUniv n m r)
  have hrel0 : aUniv n m r ^ r * (cUniv n m r ^ qpow n - aUniv n m r ^ (qpow n * m + 1)) = 0 := by
    have h0 : univMk n m r (Polynomial.C ((Polynomial.X : k0[X]) ^ r) *
        (Polynomial.X ^ qpow n - Polynomial.C ((Polynomial.X : k0[X]) ^ (qpow n * m + 1)))) = 0 :=
      (univMk_eq_zero_iff n m r _).mpr dvd_rfl
    have h1 : (Scheme.ΓSpecIso (univRing n m r)).inv
        (univMk n m r (Polynomial.C ((Polynomial.X : k0[X]) ^ r) *
          (Polynomial.X ^ qpow n - Polynomial.C ((Polynomial.X : k0[X]) ^ (qpow n * m + 1))))) =
            0 := by
      rw [h0, map_zero]
    simp only [map_mul, map_sub, map_pow] at h1
    exact h1
  have hrel_loc := congrArg (algebraMap (Γ((Tuniv n m r).left, ⊤))
    (Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r)))) hrel0
  simp only [map_mul, map_sub, map_pow, map_zero] at hrel_loc
  have hcancel : (algebraMap (Γ((Tuniv n m r).left, ⊤))
        (Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r))) (aUniv n m r)) ^
        (qpow n * m + r) *
      (algebraMap _ _ (aUniv n m r)) =
      (algebraMap _ _ (aUniv n m r)) ^ (qpow n * m + r) * bUniv n m r ^ qpow n := by
    have hc : (algebraMap (Γ((Tuniv n m r).left, ⊤))
          (Γ((Tuniv n m r).left, (Tuniv n m r).left.basicOpen (aUniv n m r))) (aUniv n m r)) ^
          (qpow n * m) * bUniv n m r ^ qpow n =
        (algebraMap _ _ (cUniv n m r)) ^ qpow n := by
      rw [mul_comm (qpow n) m, pow_mul, ← mul_pow]
      exact congrArg (· ^ qpow n) (bUniv_rel n m r)
    have h1 : (algebraMap _ _ (aUniv n m r)) ^ r * (algebraMap _ _ (cUniv n m r)) ^ qpow n =
        (algebraMap _ _ (aUniv n m r)) ^ r * (algebraMap _ _ (aUniv n m r)) ^ (qpow n * m + 1) :=
      sub_eq_zero.mp (by rwa [mul_sub] at hrel_loc)
    calc (algebraMap _ _ (aUniv n m r)) ^ (qpow n * m + r) * (algebraMap _ _ (aUniv n m r))
      _ = (algebraMap _ _ (aUniv n m r)) ^ r * (algebraMap _ _ (aUniv n m r)) ^ (qpow n * m + 1)
        := by
        ring
      _ = (algebraMap _ _ (aUniv n m r)) ^ r * (algebraMap _ _ (cUniv n m r)) ^ qpow n := h1.symm
      _ = (algebraMap _ _ (aUniv n m r)) ^ r *
          ((algebraMap _ _ (aUniv n m r)) ^ (qpow n * m) * bUniv n m r ^ qpow n) := by rw [← hc]
      _ = (algebraMap _ _ (aUniv n m r)) ^ (qpow n * m + r) * bUniv n m r ^ qpow n := by ring
  exact ((IsLocalization.Away.algebraMap_isUnit (aUniv n m r)).pow (qpow n * m + r)).mul_left_cancel
    hcancel

private noncomputable def eUniv (n m r : ℕ) : {z : FObj (Tuniv n m r) // z.U n = ⊤} :=
  mkFnObj n (Tuniv n m r) (aUniv n m r) (bUniv n m r) (bUniv_pow n m r)

private lemma phiFn_eUniv (n m r : ℕ) :
    (phiFn n).app (op (Tuniv n m r)) (eUniv n m r) = mkA1Hom (Tuniv n m r) (aUniv n m r) :=
  phiFn_mkFnObj n (Tuniv n m r) (aUniv n m r) (bUniv n m r) (bUniv_pow n m r)

private lemma fnObj_ext_of_isAffine (n : ℕ) {T : Over S0}
    (y₁ y₂ : {z : FObj T // z.U n = ⊤})
    (ha : T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n) =
      T.left.presheaf.map (eqToHom y₂.prop.symm).op (y₂.val.a n))
    (hb : ∀ (hV : y₁.val.V = y₂.val.V),
      T.left.presheaf.map (eqToHom hV.symm).op y₁.val.b = y₂.val.b) : y₁ = y₂ := by
  let a0 := T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n)
  have hV1 : y₁.val.V = T.left.basicOpen a0 := by
    dsimp only [a0]; rw [Scheme.basicOpen_res, y₁.val.hbasic n, inf_eq_right.mpr le_top]
  have hV2 : y₂.val.V = T.left.basicOpen a0 := by
    dsimp only [a0]; rw [ha, Scheme.basicOpen_res, y₂.val.hbasic n, inf_eq_right.mpr le_top]
  have hVeq : y₁.val.V = y₂.val.V := hV1.trans hV2.symm
  have hUeq : y₁.val.U = y₂.val.U := by
    funext k
    by_cases hkn : k = n
    · subst hkn; exact y₁.prop.trans y₂.prop.symm
    · have hk1 : y₁.val.U k = y₁.val.V := by
        have hdis := y₁.val.hdisj n k (Ne.symm hkn)
        rw [y₁.prop, top_inf_eq] at hdis; exact hdis
      have hk2 : y₂.val.U k = y₂.val.V := by
        have hdis := y₂.val.hdisj n k (Ne.symm hkn)
        rw [y₂.prop, top_inf_eq] at hdis; exact hdis
      exact hk1.trans (hVeq.trans hk2.symm)
  have hb_eq := hb hVeq
  refine Subtype.ext (FObj.ext' hVeq hUeq hb_eq fun k => ?_)
  by_cases hkn : k = n
  · subst hkn
    have hl : T.left.presheaf.map (eqToHom (congrFun hUeq.symm k)).op =
        T.left.presheaf.map (eqToHom y₁.prop.symm).op ≫
          T.left.presheaf.map (eqToHom y₂.prop).op := by
      rw [← T.left.presheaf.map_comp]; congr 1
    rw [hl, ConcreteCategory.comp_apply, ha, ← ConcreteCategory.comp_apply,
      presheaf_map_comp_eq _ _ (𝟙 _), T.left.presheaf.map_id, ConcreteCategory.id_apply]
  · have hk1 : y₁.val.U k = y₁.val.V := by
      have hdis := y₁.val.hdisj n k (Ne.symm hkn)
      rw [y₁.prop, top_inf_eq] at hdis; exact hdis
    have hk2 : y₂.val.U k = y₂.val.V := by
      have hdis := y₂.val.hdisj n k (Ne.symm hkn)
      rw [y₂.prop, top_inf_eq] at hdis; exact hdis
    have h1 : y₁.val.a k = T.left.presheaf.map (eqToHom hk1).op (y₁.val.b ^ qpow k) := by
      rw [← y₁.val.hpow k, ← ConcreteCategory.comp_apply, presheaf_map_comp_eq _ _ (𝟙 _),
        T.left.presheaf.map_id, ConcreteCategory.id_apply]
    have h2 : y₂.val.a k = T.left.presheaf.map (eqToHom hk2).op (y₂.val.b ^ qpow k) := by
      rw [← y₂.val.hpow k, ← ConcreteCategory.comp_apply, presheaf_map_comp_eq _ _ (𝟙 _),
        T.left.presheaf.map_id, ConcreteCategory.id_apply]
    rw [h1, h2, ← hb_eq, map_pow]
    have hcomp_eq : T.left.presheaf.map (eqToHom hk1).op ≫
          T.left.presheaf.map (eqToHom (congrFun hUeq.symm k)).op =
        T.left.presheaf.map (eqToHom hVeq.symm).op ≫
          T.left.presheaf.map (eqToHom hk2).op := by
      rw [← T.left.presheaf.map_comp, ← T.left.presheaf.map_comp]; congr 1
    rw [← map_pow, ← map_pow, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom hcomp_eq (y₁.val.b ^ qpow k)

private lemma map_eUniv_eq_of_ring_eq (n m r : ℕ) {T : Over S0} [IsAffine T.left]
    (κ : T ⟶ Tuniv n m r) (y : {z : FObj T // z.U n = ⊤})
    (a c : Γ(T.left, ⊤))
    (hκa : κ.left.appTop (aUniv n m r) = a)
    (hκc : κ.left.appTop (cUniv n m r) = c)
    (ha : a = T.left.presheaf.map (eqToHom y.prop.symm).op (y.val.a n))
    (hc : T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op c =
      (T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a) ^ m *
        T.left.presheaf.map (eqToHom (by
          rw [ha, Scheme.basicOpen_res, y.val.hbasic n, inf_eq_right.mpr le_top] :
          T.left.basicOpen a = y.val.V)).op y.val.b) :
    (FnFunctor n).map κ.op (eUniv n m r) = y := by
  let y₁ : {z : FObj T // z.U n = ⊤} := (FnFunctor n).map κ.op (eUniv n m r)
  have ha1 : T.left.presheaf.map (eqToHom y₁.prop.symm).op (y₁.val.a n) = a := by
    have h1 := ConcreteCategory.congr_hom ((phiFn n).naturality κ.op) (eUniv n m r)
    have h1' := congrArg evalA1Hom h1
    change evalA1Hom (mkA1Hom T _) =
      evalA1Hom (κ ≫ (phiFn n).app (op (Tuniv n m r)) (eUniv n m r)) at h1'
    rw [evalA1Hom_mkA1Hom, phiFn_eUniv, mkA1Hom_comp, evalA1Hom_mkA1Hom, hκa] at h1'
    exact h1'
  apply fnObj_ext_of_isAffine n y₁ y (ha1.trans ha)
  intro hV
  have hV_eq : y₁.val.V = T.left.basicOpen a := by
    rw [← ha1, Scheme.basicOpen_res, y₁.val.hbasic n, inf_eq_right.mpr le_top]
  let _ := Scheme.algebra_section_section_basicOpen a
  have : IsLocalization.Away a Γ(T.left, T.left.basicOpen a) :=
    (isAffineOpen_top T.left).isLocalization_basicOpen a
  have hunit : IsUnit (T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a) :=
    IsLocalization.Away.algebraMap_isUnit (S := Γ(T.left, T.left.basicOpen a)) a
  suffices htran : T.left.presheaf.map (eqToHom hV_eq.symm).op y₁.val.b =
      T.left.presheaf.map (eqToHom (hV_eq.symm.trans hV)).op y.val.b by
    have h2 := congrArg (T.left.presheaf.map (eqToHom (hV_eq.symm.trans hV).symm).op) htran
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      presheaf_map_comp_eq _ _ (eqToHom hV.symm).op,
      presheaf_map_comp_eq _ _ (𝟙 _), T.left.presheaf.map_id, ConcreteCategory.id_apply] at h2
    exact h2
  apply (hunit.pow m).mul_left_cancel
  have hL : (T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a) ^ m *
      T.left.presheaf.map (eqToHom hV_eq.symm).op y₁.val.b =
      T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op c := by
    have hpreU : κ.left ⁻¹ᵁ (Tuniv n m r).left.basicOpen (aUniv n m r) = T.left.basicOpen a := by
      rw [Scheme.preimage_basicOpen]
      exact congrArg T.left.basicOpen hκa
    have happ := congrArg (κ.left.appLE ((Tuniv n m r).left.basicOpen (aUniv n m r))
      (T.left.basicOpen a) (by rw [hpreU])) (bUniv_rel n m r)
    rw [map_mul, map_pow] at happ
    have ha_map : κ.left.appLE ((Tuniv n m r).left.basicOpen (aUniv n m r))
        (T.left.basicOpen a) (by rw [hpreU])
        ((Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op
          (aUniv n m r)) =
        T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a := by
      change ((Tuniv n m r).left.presheaf.map _ ≫ κ.left.appLE _ _ _) (aUniv n m r) = _
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, ConcreteCategory.comp_apply]
      exact congrArg (T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op) hκa
    have hc_map : κ.left.appLE ((Tuniv n m r).left.basicOpen (aUniv n m r))
        (T.left.basicOpen a) (by rw [hpreU])
        ((Tuniv n m r).left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (aUniv n m r))).op
          (cUniv n m r)) =
        T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op c := by
      change ((Tuniv n m r).left.presheaf.map _ ≫ κ.left.appLE _ _ _) (cUniv n m r) = _
      rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, ConcreteCategory.comp_apply]
      exact congrArg (T.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op) hκc
    have hb_map : κ.left.appLE ((Tuniv n m r).left.basicOpen (aUniv n m r))
        (T.left.basicOpen a) (by rw [hpreU]) (bUniv n m r) =
        T.left.presheaf.map (eqToHom hV_eq.symm).op y₁.val.b := by
      rw [Scheme.Hom.appLE, ConcreteCategory.comp_apply]
      change T.left.presheaf.map (homOfLE hV_eq.symm.le).op y₁.val.b =
        T.left.presheaf.map (eqToHom hV_eq.symm).op y₁.val.b
      congr 1
    rw [ha_map, hc_map, hb_map] at happ
    exact happ
  exact hL.trans hc

private lemma psi_eq_of_isAffine (n : ℕ) (N : Over S0)
    (ψ : FnFunctor n ⟶ yoneda.obj N) (h : A1 ⟶ N)
    (hh_frob : frobHom n ≫ h = ψ.app (op A1) (eFrob n))
    (hh_nil : ∀ (r : ℕ) (hr : 0 < r), TnilIncl r ≫ h = ψ.app (op (Tnil r)) (eNil n r hr))
    (Tj : Over S0) [IsAffine Tj.left] (yj : {z : FObj Tj // z.U n = ⊤}) :
    ψ.app (op Tj) yj = (phiFn n).app (op Tj) yj ≫ h := by
  let a : Γ(Tj.left, ⊤) := Tj.left.presheaf.map (eqToHom yj.prop.symm).op (yj.val.a n)
  have hVj : yj.val.V = Tj.left.basicOpen a := by
    dsimp only [a]; rw [Scheme.basicOpen_res, yj.val.hbasic n, inf_eq_right.mpr le_top]
  let b : Γ(Tj.left, Tj.left.basicOpen a) := Tj.left.presheaf.map (eqToHom hVj.symm).op yj.val.b
  have hb_pow : Tj.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ a)).op a = b ^ qpow n := by
    dsimp only [b, a]
    rw [← map_pow, ← yj.val.hpow n, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      presheaf_map_comp_eq _ _ (homOfLE (by rw [← hVj]; exact yj.val.hV_le n)).op,
      presheaf_map_comp_eq _ _ (homOfLE (by rw [← hVj]; exact yj.val.hV_le n)).op]
  let _ := Scheme.algebra_section_section_basicOpen a
  have : IsLocalization.Away a Γ(Tj.left, Tj.left.basicOpen a) :=
    (isAffineOpen_top Tj.left).isLocalization_basicOpen a
  rcases IsLocalization.surj (Submonoid.powers a) b with ⟨⟨c, ⟨_, ⟨m, rfl⟩⟩⟩, hc⟩
  dsimp only at hc
  have hpow_loc : algebraMap (Γ(Tj.left, ⊤)) (Γ(Tj.left, Tj.left.basicOpen a)) (c ^ qpow n) =
      algebraMap (Γ(Tj.left, ⊤)) (Γ(Tj.left, Tj.left.basicOpen a)) (a ^ (qpow n * m + 1)) := by
    rw [map_pow, ← hc, mul_pow, ← hb_pow,
      ← map_pow (algebraMap (Γ(Tj.left, ⊤)) (Γ(Tj.left, Tj.left.basicOpen a))),
      ← pow_mul, mul_comm m (qpow n)]
    change algebraMap (Γ(Tj.left, ⊤)) (Γ(Tj.left, Tj.left.basicOpen a)) a *
        algebraMap (Γ(Tj.left, ⊤)) (Γ(Tj.left, Tj.left.basicOpen a)) (a ^ (qpow n * m)) = _
    rw [← map_mul, pow_succ, mul_comm a]
  rcases (IsLocalization.eq_iff_exists (Submonoid.powers a) _).mp hpow_loc with
    ⟨⟨_, ⟨r0, rfl⟩⟩, hr0⟩
  let r := r0 + 1
  have hr : 0 < r := Nat.succ_pos r0
  have hrel_a : a ^ r * (c ^ qpow n - a ^ (qpow n * m + 1)) = 0 := by
    rw [mul_sub, sub_eq_zero, pow_succ', mul_assoc, mul_assoc, hr0]
  -- Build `κ : Tj ⟶ Tuniv n m r`
  let φ_base : (k0[X])[X] →+* Γ(Tj.left, ⊤) :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (kHomOfOver Tj) a) c
  let φ_univ : univRing n m r →+* Γ(Tj.left, ⊤) :=
    Ideal.Quotient.lift (Ideal.span {univPoly n m r}) φ_base (fun F hF => by
      rw [Ideal.mem_span_singleton] at hF
      rcases hF with ⟨Q, rfl⟩
      simp only [φ_base, univPoly, map_mul, map_sub, map_pow, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [hrel_a, zero_mul])
  let φ_hom : univRing n m r ⟶ Γ(Tj.left, ⊤) :=
    CommRingCat.ofHom (R := univRing n m r) (S := Γ(Tj.left, ⊤)) φ_univ
  let κ : Tj ⟶ Tuniv n m r := Over.homMk (homToSpec φ_hom) (by
    apply homFromSpec_injective
    change homFromSpec (homToSpec φ_hom ≫
      Spec.map (CommRingCat.ofHom (R := kRing) (S := univRing n m r)
        ((univMk n m r).comp (Polynomial.C.comp Polynomial.C)))) =
      homFromSpec Tj.hom
    rw [homFromSpec_comp_Spec_map, homFromSpec_toSpec]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro lam
    simp [φ_hom, φ_univ, φ_base, univMk, kHomOfOver])
  have hκ_a : κ.left.appTop (aUniv n m r) = a := by
    have h1 := homFromSpec_toSpec (X := Tj.left) (R := univRing n m r) φ_hom
    rw [homFromSpec_eq_inv_comp_appTop] at h1
    have h2 := ConcreteCategory.congr_hom h1 (univMk n m r (Polynomial.C Polynomial.X))
    simp only [ConcreteCategory.comp_apply] at h2
    change (homToSpec φ_hom).appTop ((Scheme.ΓSpecIso (univRing n m r)).inv
        (univMk n m r (Polynomial.C Polynomial.X))) = a
    rw [h2]
    change φ_base (Polynomial.C Polynomial.X) = a
    simp [φ_base]
  have hκ_c : κ.left.appTop (cUniv n m r) = c := by
    have h1 := homFromSpec_toSpec (X := Tj.left) (R := univRing n m r) φ_hom
    rw [homFromSpec_eq_inv_comp_appTop] at h1
    have h2 := ConcreteCategory.congr_hom h1 (univMk n m r Polynomial.X)
    simp only [ConcreteCategory.comp_apply] at h2
    change (homToSpec φ_hom).appTop ((Scheme.ΓSpecIso (univRing n m r)).inv
        (univMk n m r Polynomial.X)) = c
    rw [h2]
    change φ_base Polynomial.X = c
    simp [φ_base]
  have hκ_map : (FnFunctor n).map κ.op (eUniv n m r) = yj := by
    apply map_eUniv_eq_of_ring_eq n m r κ yj a c hκ_a hκ_c rfl
    have hmul : algebraMap (Γ(Tj.left, ⊤)) (Γ(Tj.left, Tj.left.basicOpen a)) (a ^ m) * b =
        algebraMap _ _ c := by rw [mul_comm, hc]
    rw [map_pow] at hmul
    exact hmul.symm
  -- Reduce to `Tuniv n m r`!
  have hU_eq : ψ.app (op (Tuniv n m r)) (eUniv n m r) =
      (phiFn n).app (op (Tuniv n m r)) (eUniv n m r) ≫ h := by
    apply Over.OverMorphism.ext
    apply univ_joint_epi n m r hr
    · -- Agreement after `iotaNil n m r`
      have hnil_map : (FnFunctor n).map (iotaNil n m r).op (eUniv n m r) =
          (FnFunctor n).map (TnilPolyProj r).op (eNil n r hr) := by
        let z1 : {z : FObj (TnilPoly r) // z.U n = ⊤} :=
          (FnFunctor n).map (iotaNil n m r).op (eUniv n m r)
        let z2 : {z : FObj (TnilPoly r) // z.U n = ⊤} :=
          (FnFunctor n).map (TnilPolyProj r).op (eNil n r hr)
        have h1 :=
          ConcreteCategory.congr_hom ((phiFn n).naturality (iotaNil n m r).op) (eUniv n m r)
        have h2 :=
          ConcreteCategory.congr_hom ((phiFn n).naturality (TnilPolyProj r).op) (eNil n r hr)
        have ha1 : (TnilPoly r).left.presheaf.map (eqToHom z1.prop.symm).op (z1.val.a n) =
            (iotaNil n m r).left.appTop (aUniv n m r) := by
          have := congrArg evalA1Hom h1
          change evalA1Hom (mkA1Hom _ _) =
            evalA1Hom (iotaNil n m r ≫ (phiFn n).app (op (Tuniv n m r)) (eUniv n m r)) at this
          rwa [evalA1Hom_mkA1Hom, eUniv, phiFn_mkFnObj, mkA1Hom_comp, evalA1Hom_mkA1Hom] at this
        have ha2 : (TnilPoly r).left.presheaf.map (eqToHom z2.prop.symm).op (z2.val.a n) =
            (TnilPolyProj r).left.appTop (aNil r) := by
          have := congrArg evalA1Hom h2
          change evalA1Hom (mkA1Hom _ _) =
            evalA1Hom (TnilPolyProj r ≫ (phiFn n).app (op (Tnil r)) (eNil n r hr)) at this
          rwa [evalA1Hom_mkA1Hom, eNil, phiFn_mkFnObj, mkA1Hom_comp, evalA1Hom_mkA1Hom] at this
        have ha12 : (iotaNil n m r).left.appTop (aUniv n m r) =
            (TnilPolyProj r).left.appTop (aNil r) := by
          apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (nilPolyRing r)).hom).1
          have hn1 := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (R := univRing n m r) (S :=
              nilPolyRing r)
              (piNil n m r))) (aUniv n m r)
          have hn2 := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (R := nilRing r) (S := nilPolyRing r)
              (Polynomial.C : nilRing r →+* (nilRing r)[X]))) (aNil r)
          simp only [ConcreteCategory.comp_apply] at hn1 hn2
          simp only [iotaNil, TnilPolyProj, Over.homMk_left]
          rw [hn1, hn2]
          have hinv1 : (Scheme.ΓSpecIso (univRing n m r)).hom (aUniv n m r) =
              univMk n m r (Polynomial.C Polynomial.X) := by
            dsimp only [aUniv]
            have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (univRing n m r)).inv_hom_id
              (univMk n m r (Polynomial.C Polynomial.X))
            simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
          have hinv2 : (Scheme.ΓSpecIso (nilRing r)).hom (aNil r) = nilMk r Polynomial.X := by
            dsimp only [aNil]
            have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (nilRing r)).inv_hom_id
              (nilMk r Polynomial.X)
            simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
          rw [hinv1, hinv2]
          change piNil n m r (univMk n m r (Polynomial.C Polynomial.X)) =
            Polynomial.C (nilMk r Polynomial.X)
          dsimp only [piNil, univMk]
          simp [nilMk]
        apply fnObj_ext_of_basicOpen_eq_bot n z1 z2 (ha1.trans (ha12.trans ha2.symm))
        rw [ha1, ha12, ← Scheme.basicOpen_pow _ _ hr, ← map_pow]
        have h0 : aNil r ^ r = 0 := by
          dsimp only [aNil]
          rw [← map_pow, ← map_pow, (nilMk_eq_zero_iff r _).mpr dvd_rfl, map_zero]
        rw [h0, map_zero, Scheme.basicOpen_zero]
      have hn1 := ConcreteCategory.congr_hom (ψ.naturality (iotaNil n m r).op) (eUniv n m r)
      have hn2 := ConcreteCategory.congr_hom (ψ.naturality (TnilPolyProj r).op) (eNil n r hr)
      have hn3 := ConcreteCategory.congr_hom ((phiFn n).naturality (iotaNil n m r).op) (eUniv n m r)
      have hn4 :=
        ConcreteCategory.congr_hom ((phiFn n).naturality (TnilPolyProj r).op) (eNil n r hr)
      have hEq : iotaNil n m r ≫ ψ.app (op (Tuniv n m r)) (eUniv n m r) =
          iotaNil n m r ≫ ((phiFn n).app (op (Tuniv n m r)) (eUniv n m r) ≫ h) := by
        change ψ.app (op (TnilPoly r)) ((FnFunctor n).map (iotaNil n m r).op (eUniv n m r)) =
          iotaNil n m r ≫ ψ.app (op (Tuniv n m r)) (eUniv n m r) at hn1
        change ψ.app (op (TnilPoly r)) ((FnFunctor n).map (TnilPolyProj r).op (eNil n r hr)) =
          TnilPolyProj r ≫ ψ.app (op (Tnil r)) (eNil n r hr) at hn2
        change (phiFn n).app (op (TnilPoly r)) ((FnFunctor n).map (iotaNil n m r).op (eUniv n m
          r)) =
          iotaNil n m r ≫ (phiFn n).app (op (Tuniv n m r)) (eUniv n m r) at hn3
        change (phiFn n).app (op (TnilPoly r)) ((FnFunctor n).map (TnilPolyProj r).op (eNil n r
          hr)) =
          TnilPolyProj r ≫ (phiFn n).app (op (Tnil r)) (eNil n r hr) at hn4
        rw [← hn1, hnil_map, hn2, ← hh_nil r hr, ← Category.assoc, ← phiFn_eNil n r hr,
          ← hn4, ← hnil_map, hn3, Category.assoc]
      exact congrArg Over.Hom.left hEq
    · -- Agreement after `iotaFrob n m r`
      have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
      have hfrob_map : (FnFunctor n).map (iotaFrob n m r).op (eUniv n m r) = eFrob n := by
        have ha_f : (iotaFrob n m r).left.appTop (aUniv n m r) =
            polyToΓ (Polynomial.X ^ qpow n) := by
          apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso polyRing).hom).1
          have hn := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (R := univRing n m r) (S := polyRing)
              (piFrob n m r))) (aUniv n m r)
          simp only [ConcreteCategory.comp_apply] at hn
          simp only [iotaFrob, Over.homMk_left]
          rw [hn]
          have hinv1 : (Scheme.ΓSpecIso (univRing n m r)).hom (aUniv n m r) =
              univMk n m r (Polynomial.C Polynomial.X) := by
            dsimp only [aUniv]
            have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (univRing n m r)).inv_hom_id
              (univMk n m r (Polynomial.C Polynomial.X))
            simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
          have hinv2 : (Scheme.ΓSpecIso polyRing).hom (polyToΓ (Polynomial.X ^ qpow n)) =
              Polynomial.X ^ qpow n := by
            dsimp only [polyToΓ]
            have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso polyRing).inv_hom_id
              (Polynomial.X ^ qpow n)
            simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
          rw [hinv1, hinv2]
          change piFrob n m r (univMk n m r (Polynomial.C Polynomial.X)) = Polynomial.X ^ qpow n
          dsimp only [piFrob, univMk]
          simp [frobPoly_X]
        have hc_f : (iotaFrob n m r).left.appTop (cUniv n m r) =
            polyToΓ (Polynomial.X ^ (qpow n * m + 1)) := by
          apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso polyRing).hom).1
          have hn := ConcreteCategory.congr_hom
            (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (R := univRing n m r) (S := polyRing)
              (piFrob n m r))) (cUniv n m r)
          simp only [ConcreteCategory.comp_apply] at hn
          simp only [iotaFrob, Over.homMk_left]
          rw [hn]
          have hinv1 : (Scheme.ΓSpecIso (univRing n m r)).hom (cUniv n m r) =
              univMk n m r Polynomial.X := by
            dsimp only [cUniv]
            have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso (univRing n m r)).inv_hom_id
              (univMk n m r Polynomial.X)
            simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
          have hinv2 : (Scheme.ΓSpecIso polyRing).hom (polyToΓ (Polynomial.X ^ (qpow n * m + 1))) =
              Polynomial.X ^ (qpow n * m + 1) := by
            dsimp only [polyToΓ]
            have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso polyRing).inv_hom_id
              (Polynomial.X ^ (qpow n * m + 1))
            simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
          rw [hinv1, hinv2]
          change piFrob n m r (univMk n m r Polynomial.X) = Polynomial.X ^ (qpow n * m + 1)
          dsimp only [piFrob, univMk]
          simp
        refine map_eUniv_eq_of_ring_eq n m r (iotaFrob n m r) (eFrob n)
          (polyToΓ (Polynomial.X ^ qpow n)) (polyToΓ (Polynomial.X ^ (qpow n * m + 1)))
          ha_f hc_f (eFrob_a n).symm ?_
        have hb_ef : A1.left.presheaf.map (eqToHom (by
            rw [(eFrob_a n).symm, Scheme.basicOpen_res, (eFrob n).val.hbasic n,
              inf_eq_right.mpr le_top] :
            A1.left.basicOpen (polyToΓ (Polynomial.X ^ qpow n)) = (eFrob n).val.V)).op
            (eFrob n).val.b =
          A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le _ (polyToΓ (Polynomial.X ^ qpow
            n)))).op
            (polyToΓ Polynomial.X) := by
          change (A1.left.presheaf.map (homOfLE _).op ≫ A1.left.presheaf.map (eqToHom _).op)
            (polyToΓ Polynomial.X) = _
          rw [presheaf_map_comp_eq _ _ (homOfLE _).op]
        rw [hb_ef, ← map_pow, ← map_mul, ← polyToΓ_pow, ← polyToΓ_mul, ← pow_mul, ← pow_succ]
      have hn1 := ConcreteCategory.congr_hom (ψ.naturality (iotaFrob n m r).op) (eUniv n m r)
      have hn2 :=
        ConcreteCategory.congr_hom ((phiFn n).naturality (iotaFrob n m r).op) (eUniv n m r)
      have hEq : iotaFrob n m r ≫ ψ.app (op (Tuniv n m r)) (eUniv n m r) =
          iotaFrob n m r ≫ ((phiFn n).app (op (Tuniv n m r)) (eUniv n m r) ≫ h) := by
        change ψ.app (op A1) ((FnFunctor n).map (iotaFrob n m r).op (eUniv n m r)) =
          iotaFrob n m r ≫ ψ.app (op (Tuniv n m r)) (eUniv n m r) at hn1
        change (phiFn n).app (op A1) ((FnFunctor n).map (iotaFrob n m r).op (eUniv n m r)) =
          iotaFrob n m r ≫ (phiFn n).app (op (Tuniv n m r)) (eUniv n m r) at hn2
        rw [← hn1, hfrob_map, ← hh_frob, ← phiFn_eFrob n, ← hfrob_map, hn2, Category.assoc]
      exact congrArg Over.Hom.left hEq
  -- Pull `hU_eq` back along `κ`
  have hn1 := ConcreteCategory.congr_hom (ψ.naturality κ.op) (eUniv n m r)
  have hn2 := ConcreteCategory.congr_hom ((phiFn n).naturality κ.op) (eUniv n m r)
  change ψ.app (op Tj) ((FnFunctor n).map κ.op (eUniv n m r)) =
    κ ≫ ψ.app (op (Tuniv n m r)) (eUniv n m r) at hn1
  change (phiFn n).app (op Tj) ((FnFunctor n).map κ.op (eUniv n m r)) =
    κ ≫ (phiFn n).app (op (Tuniv n m r)) (eUniv n m r) at hn2
  rw [← hκ_map, hn1, hU_eq, ← Category.assoc, ← hn2]

private lemma isCoarseModuliSpace_fn (n : ℕ) :
    IsCoarseModuliSpace S0 (FnFunctor n) A1 (phiFn n) := by
  refine ⟨fun K _ _ x => phiFn_bijective_algClosed n K x, fun N ψ => ?_⟩
  rcases factor_through_frobHom n N ψ with ⟨h, hh_frob, hh_nil⟩
  refine ⟨h, ?_, fun h' hh' => ?_⟩
  · -- Show `phiFn n ≫ yoneda.map h = ψ`
    apply NatTrans.ext
    funext T_op
    ext y_raw
    let T := T_op.unop
    let y : {z : FObj T // z.U n = ⊤} := y_raw
    change (phiFn n).app (op T) y ≫ h = ψ.app (op T) y
    symm
    apply Over.OverMorphism.ext
    refine T.left.affineCover.hom_ext _ _ fun j => ?_
    let Tj : Over S0 := Over.mk (T.left.affineCover.f j ≫ T.hom)
    let ιj : Tj ⟶ T := Over.homMk (T.left.affineCover.f j) rfl
    have hnat1 := ConcreteCategory.congr_hom (ψ.naturality ιj.op) y
    have hnat2 := ConcreteCategory.congr_hom ((phiFn n).naturality ιj.op) y
    change ψ.app (op Tj) ((FnFunctor n).map ιj.op y) = ιj ≫ ψ.app (op T) y at hnat1
    change (phiFn n).app (op Tj) ((FnFunctor n).map ιj.op y) = ιj ≫ (phiFn n).app (op T) y at hnat2
    have : IsAffine Tj.left := inferInstanceAs (IsAffine (T.left.affineCover.X j))
    have hTj := psi_eq_of_isAffine n N ψ h hh_frob hh_nil Tj ((FnFunctor n).map ιj.op y)
    have hEq : ιj ≫ ψ.app (op T) y = ιj ≫ ((phiFn n).app (op T) y ≫ h) := by
      rw [← hnat1, ← Category.assoc, ← hnat2, hTj]
    exact congrArg Over.Hom.left hEq
  · -- Uniqueness of `h'` via `frobHom_epi`
    apply frobHom_epi n
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun τ : FnFunctor n ⟶ yoneda.obj N => τ.app (op A1)) hh') (eFrob n)
    change (phiFn n).app (op A1) (eFrob n) ≫ h' = ψ.app (op A1) (eFrob n) at h1
    rw [phiFn_eFrob] at h1
    exact h1.trans hh_frob.symm

/-! ### Part 4: `F` is NOT coarsely representable, and `OMA.disproof` -/

private lemma basicOpen_of_isUnit {X : Scheme.{0}} {u : Γ(X, ⊤)} (hu : IsUnit u) :
    X.basicOpen u = ⊤ := by
  apply top_unique
  have h1 : (1 : Γ(X, ⊤)) = u * (hu.unit⁻¹ : Γ(X, ⊤)ˣ) := by
    change 1 = (hu.unit : Γ(X, ⊤)) * (hu.unit⁻¹ : Γ(X, ⊤)ˣ)
    exact (Units.mul_inv hu.unit).symm
  have htop : (⊤ : X.Opens) ≤ X.basicOpen (1 : Γ(X, ⊤)) := (Scheme.basicOpen_one X).symm.le
  refine le_trans htop ?_
  rw [h1, Scheme.basicOpen_mul]
  exact inf_le_left

private abbrev Gm : Over S0 := openSubscheme A1 (Dpoly Polynomial.X)

private def iotaGm : Gm ⟶ A1 := openIncl A1 (Dpoly Polynomial.X)

private def tGm : Γ(Gm.left, ⊤) :=
  (Scheme.Opens.topIso (Dpoly Polynomial.X)).inv (locPoly Polynomial.X Polynomial.X)

private lemma tGm_isUnit : IsUnit tGm :=
  (locPoly_isUnit Polynomial.X).map (Scheme.Opens.topIso (Dpoly Polynomial.X)).inv.hom

private def tauGm : FObj Gm where
  V := ⊤
  b := tGm
  U := fun _ => ⊤
  hcov := by simp
  hV_le := fun _ => le_rfl
  hdisj := fun _ _ _ => top_inf_eq ⊤
  a := fun m => tGm ^ qpow m
  hbasic := fun m => by
    rw [Scheme.basicOpen_pow _ _ (qpow_pos m)]
    exact basicOpen_of_isUnit tGm_isUnit
  hpow := fun m => by
    rw [show (homOfLE (le_rfl : (⊤ : Gm.left.Opens) ≤ ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
      Gm.left.presheaf.map_id, ConcreteCategory.id_apply]

private lemma phiFn_tauGm (n : ℕ) :
    (phiFn n).app (op Gm) ⟨tauGm, rfl⟩ = iotaGm ≫ frobHom n := by
  rw [← mkA1Hom_evalA1Hom (iotaGm ≫ frobHom n)]
  change mkA1Hom Gm (Gm.left.presheaf.map (eqToHom rfl).op (tGm ^ qpow n)) =
    mkA1Hom Gm (evalA1Hom (iotaGm ≫ frobHom n))
  congr 1
  rw [show (eqToHom (rfl : (⊤ : Gm.left.Opens) = ⊤)).op = 𝟙 _ from Subsingleton.elim _ _,
    Gm.left.presheaf.map_id, ConcreteCategory.id_apply]
  dsimp only [evalA1Hom, Over.comp_left]
  rw [homFromSpec_comp]
  simp only [frobHom, Over.homMk_left]
  rw [homFromSpec_Spec_map]
  change tGm ^ qpow n = iotaGm.left.appTop (polyToΓ (frobPoly n Polynomial.X))
  rw [frobPoly_X]
  dsimp only [tGm, iotaGm, openIncl, Over.homMk_left]
  rw [← map_pow, ← map_pow]
  have happ : (Dpoly Polynomial.X).ι.appTop (polyToΓ (Polynomial.X ^ qpow n)) =
      (Scheme.Opens.topIso (Dpoly Polynomial.X)).inv
        (locPoly Polynomial.X (Polynomial.X ^ qpow n)) := by
    have h1 : (Dpoly Polynomial.X).ι.appTop =
        A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ Polynomial.X))).op ≫
          (Scheme.Opens.topIso (Dpoly Polynomial.X)).inv := by
      rw [topIso_inv_eq_ι_appLE, Scheme.Hom.map_appLE, appLE_top_top_eq_appTop]
    rw [h1]
    rfl
  exact happ.symm

private def ptS0 : S0 := ⟨⊥, Ideal.isPrime_bot⟩

private lemma S0_subsingleton : Subsingleton S0 := by
  refine ⟨fun P₁ P₂ => ?_⟩
  have hbot : ∀ P : S0, P.asIdeal = ⊥ := fun P => by
    apply le_antisymm _ bot_le
    intro x hx
    by_contra hx0
    have hxne : x ≠ 0 := fun h0 => hx0 (h0 ▸ Submodule.zero_mem _)
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (isUnit_iff_ne_zero.mpr hxne))
  apply PrimeSpectrum.ext
  exact (hbot P₁).trans (hbot P₂).symm

private abbrev T0 : Over S0 := Over.mk (𝟙 S0)

private def ptA1 (lam : k0) : T0 ⟶ A1 :=
  Over.homMk (Spec.map (CommRingCat.ofHom (R := polyRing) (S := kRing)
      (Polynomial.evalRingHom lam))) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 S0
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro c
    simp)

private lemma ptA1_mem_Dpoly_iff (lam : k0) (p : k0[X]) :
    (ptA1 lam).left.base ptS0 ∈ Dpoly p ↔ p.eval lam ≠ 0 := by
  rw [Dpoly_eq]
  change Polynomial.evalRingHom lam p ∉ (⊥ : Ideal k0) ↔ p.eval lam ≠ 0
  simp

private def ptGm (lam : k0) (hlam : lam ≠ 0) : T0 ⟶ Gm :=
  have hrange : Set.range (ptA1 lam).left.base ⊆ Set.range (Dpoly Polynomial.X).ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, @Subsingleton.elim _ S0_subsingleton x ptS0]
    change (ptA1 lam).left.base ptS0 ∈ Dpoly Polynomial.X
    rw [ptA1_mem_Dpoly_iff]
    simpa using hlam
  Over.homMk (IsOpenImmersion.lift (Dpoly Polynomial.X).ι (ptA1 lam).left hrange) (by
    change IsOpenImmersion.lift (Dpoly Polynomial.X).ι (ptA1 lam).left hrange ≫
      ((Dpoly Polynomial.X).ι ≫ A1.hom) = 𝟙 S0
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
    exact Over.w (ptA1 lam))

private lemma ptGm_comp_iotaGm (lam : k0) (hlam : lam ≠ 0) :
    ptGm lam hlam ≫ iotaGm = ptA1 lam := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

private lemma ptGm_map_tauGm_b (lam : k0) (hlam : lam ≠ 0) :
    (Scheme.ΓSpecIso kRing).hom
      (T0.left.presheaf.map (eqToHom (Scheme.Hom.preimage_top (ptGm lam hlam).left).symm).op
        ((FFunctor.map (ptGm lam hlam).op tauGm).b)) = lam := by
  have hpre : (⊤ : T0.left.Opens) ≤ (ptA1 lam).left ⁻¹ᵁ Dpoly Polynomial.X := by
    intro x _
    rw [@Subsingleton.elim _ S0_subsingleton x ptS0]
    change (ptA1 lam).left.base ptS0 ∈ Dpoly Polynomial.X
    rw [ptA1_mem_Dpoly_iff]
    simpa using hlam
  have h1 : T0.left.presheaf.map (eqToHom (Scheme.Hom.preimage_top (ptGm lam hlam).left).symm).op
        ((FFunctor.map (ptGm lam hlam).op tauGm).b) =
      (ptGm lam hlam).left.appTop tGm := by
    change T0.left.presheaf.map _ ((ptGm lam hlam).left.app ⊤ tGm) = (ptGm lam hlam).left.app ⊤ tGm
    have hmap : T0.left.presheaf.map (eqToHom (Scheme.Hom.preimage_top (ptGm lam
      hlam).left).symm).op =
        𝟙 Γ(T0.left, ⊤) := by
      rw [← T0.left.presheaf.map_id (op (⊤ : T0.left.Opens))]; congr 1
    exact ConcreteCategory.congr_hom hmap ((ptGm lam hlam).left.app ⊤ tGm)
  rw [h1]
  have h2 : (ptGm lam hlam).left.appTop tGm = (ptA1 lam).left.appTop (polyToΓ Polynomial.X) := by
    dsimp only [tGm]
    have heq_l : (ptGm lam hlam).left ≫ (Dpoly Polynomial.X).ι = (ptA1 lam).left :=
      congrArg Over.Hom.left (ptGm_comp_iotaGm lam hlam)
    change ((Scheme.Opens.topIso (Dpoly Polynomial.X)).inv ≫ (ptGm lam hlam).left.appTop)
      (locPoly Polynomial.X Polynomial.X) = _
    rw [topIso_inv_eq_ι_appLE, ← appLE_top_top_eq_appTop (ptGm lam hlam).left
      (by rw [Scheme.Hom.preimage_top]),
      Scheme.Hom.appLE_comp_appLE (ptGm lam hlam).left (Dpoly Polynomial.X).ι
        (Dpoly Polynomial.X) ⊤ ⊤ (by rw [Scheme.Opens.ι_preimage_self]) (by rw
          [Scheme.Hom.preimage_top]),
      appLE_congr heq_l (Dpoly Polynomial.X) ⊤ _ hpre]
    change (A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ Polynomial.X))).op ≫
      (ptA1 lam).left.appLE (Dpoly Polynomial.X) ⊤ hpre) (polyToΓ Polynomial.X) = _
    rw [Scheme.Hom.map_appLE, appLE_top_top_eq_appTop]
  rw [h2]
  have hnat := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (R := polyRing) (S := kRing)
      (Polynomial.evalRingHom lam))) (polyToΓ Polynomial.X)
  simp only [ConcreteCategory.comp_apply] at hnat
  simp only [ptA1, Over.homMk_left]
  rw [hnat]
  have hinv : (Scheme.ΓSpecIso polyRing).hom (polyToΓ Polynomial.X) = Polynomial.X := by
    dsimp only [polyToΓ]
    have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso polyRing).inv_hom_id Polynomial.X
    simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
  rw [hinv]
  simp

private lemma not_isCoarselyRepresentable_F : ¬ IsCoarselyRepresentable S0 FFunctor := by
  rintro ⟨M, φ, hφ_bij, hφ_univ⟩
  have : IsAffine A1.left := inferInstanceAs (IsAffine (Spec polyRing))
  let g : Gm ⟶ M := φ.app (op Gm) tauGm
  -- Obtain `h_n : A1 ⟶ M` with `g = iotaGm ≫ frobHom n ≫ h_n` for every `n : ℕ`
  have hh : ∀ n : ℕ, ∃ h_n : A1 ⟶ M, g = iotaGm ≫ frobHom n ≫ h_n := by
    intro n
    rcases (isCoarseModuliSpace_fn n).2 M (fnIncl n ≫ φ) with ⟨h_n, hh_n, _⟩
    refine ⟨h_n, ?_⟩
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun τ : FnFunctor n ⟶ yoneda.obj M => τ.app (op Gm)) hh_n) ⟨tauGm, rfl⟩
    change (phiFn n).app (op Gm) ⟨tauGm, rfl⟩ ≫ h_n = g at h1
    rw [phiFn_tauGm n, Category.assoc] at h1
    exact h1.symm
  let hOf : ℕ → (A1 ⟶ M) := fun n => (hh n).choose
  have hhOf : ∀ n : ℕ, g = iotaGm ≫ frobHom n ≫ hOf n := fun n => (hh n).choose_spec
  -- Pick `c : k0` with `c ^ 2 + c + 1 = 0`, so `c ≠ 0` and `c ≠ 1`
  let p_c : k0[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hp_deg : p_c.degree ≠ 0 := by
    have hnat : p_c.natDegree = 2 := by
      dsimp only [p_c]
      have h1 : (Polynomial.X + 1 : k0[X]).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (by simp)
      have h2 : (Polynomial.X ^ 2 : k0[X]).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have hlt : (Polynomial.X + 1 : k0[X]).natDegree < (Polynomial.X ^ 2 : k0[X]).natDegree := by
        omega
      rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, h2]
    intro h0
    have hnat0 : p_c.natDegree = 0 := by rw [Polynomial.natDegree, h0]; rfl
    omega
  rcases IsAlgClosed.exists_root p_c hp_deg with ⟨c, hc⟩
  have hc_eq : c ^ 2 + c + 1 = 0 := by
    simpa [p_c, Polynomial.IsRoot] using hc
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hc_eq; simp at hc_eq
  have hc1 : c ≠ 1 := by
    intro h1
    rw [h1] at hc_eq
    have h2 : (1 : k0) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [one_pow, h2, zero_add] at hc_eq
    exact one_ne_zero hc_eq
  -- On a neighborhood of any nonzero `lam : k0`, `g` is constant!
  have hconst : ∀ (lam : k0) (hlam : lam ≠ 0),
      ∃ (Q : k0[X]) (hQ0 : Q ≠ 0) (hQlam : Q.eval lam ≠ 0) (s : S0 ⟶ M.left),
        A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left : Dpoly (Polynomial.X * Q) ≤
          Dpoly Polynomial.X) ≫ g.left =
          (Dpoly (Polynomial.X * Q)).ι ≫ A1.hom ≫ s := by
    intro lam hlam
    let x_lam := (ptGm lam hlam).left.base ptS0
    let j := M.left.affineCover.idx (g.left.base x_lam)
    let W := (M.left.affineCover.f j).opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange (M.left.affineCover.f j)
    have hxW : g.left.base x_lam ∈ W := by
      change g.left.base x_lam ∈ Set.range (M.left.affineCover.f j).base
      exact M.left.affineCover.covers (g.left.base x_lam)
    let Vopen : A1.left.Opens := (Dpoly Polynomial.X).ι ''ᵁ (g.left ⁻¹ᵁ W)
    have hpt_eq : (Dpoly Polynomial.X).ι.base x_lam = (ptA1 lam).left.base ptS0 := by
      change (ptGm lam hlam ≫ iotaGm).left.base ptS0 = _
      rw [ptGm_comp_iotaGm]
    have hxV : (ptA1 lam).left.base ptS0 ∈ Vopen := ⟨x_lam, hxW, hpt_eq⟩
    rcases (isAffineOpen_top A1.left).exists_basicOpen_le ⟨(ptA1 lam).left.base ptS0, hxV⟩
        (trivial : (ptA1 lam).left.base ptS0 ∈ (⊤ : A1.left.Opens)) with ⟨qΓ, hqle, hxq⟩
    let Q : k0[X] := (Scheme.ΓSpecIso polyRing).hom qΓ
    have hq_eq : A1.left.basicOpen qΓ = Dpoly Q := by
      dsimp only [Dpoly, Q]; rw [polyToΓ_hom_inv]
    rw [hq_eq] at hqle hxq
    have hQlam : Q.eval lam ≠ 0 := (ptA1_mem_Dpoly_iff lam Q).mp hxq
    have hQ0 : Q ≠ 0 := fun h0 => hQlam (by simp [h0])
    have hXQ0 : Polynomial.X * Q ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hQ0
    have hleX : Dpoly (Polynomial.X * Q) ≤ Dpoly Polynomial.X := by
      rw [Dpoly_mul]; exact inf_le_left
    have hleQ : Dpoly (Polynomial.X * Q) ≤ Dpoly Q := by rw [Dpoly_mul]; exact inf_le_right
    let gU : (Dpoly (Polynomial.X * Q)).toScheme ⟶ M.left := A1.left.homOfLE hleX ≫ g.left
    have hpreW : (⊤ : (Dpoly (Polynomial.X * Q)).toScheme.Opens) ≤ gU ⁻¹ᵁ W := by
      intro w _
      change g.left.base ((A1.left.homOfLE hleX).base w) ∈ W
      rcases hqle (hleQ w.2) with ⟨z, hzW, hzeq⟩
      have heq_z : (A1.left.homOfLE hleX).base w = z := by
        apply Subtype.ext
        change (A1.left.homOfLE hleX ≫ (Dpoly Polynomial.X).ι).base w =
          (Dpoly Polynomial.X).ι.base z
        rw [Scheme.homOfLE_ι]; exact hzeq.symm
      rwa [heq_z]
    let γ : Γ(M.left, W) ⟶ Γ(A1.left, Dpoly (Polynomial.X * Q)) :=
      gU.appLE W ⊤ hpreW ≫ (Scheme.Opens.topIso (Dpoly (Polynomial.X * Q))).hom
    -- Show every `γ r` is a constant polynomial in `k0`
    have hγ_const : ∀ r : Γ(M.left, W), ∃ c_r : k0,
        locPoly (Polynomial.X * Q) (Polynomial.C c_r) = γ r := by
      intro r
      rcases exists_locPoly_mul_eq (Polynomial.X * Q) (γ r) with ⟨P, d, hP⟩
      have hall : ∀ n : ℕ, ∃ U V : k0[X], V ≠ 0 ∧
          frobPoly n V * P = frobPoly n U * (Polynomial.X * Q) ^ d := by
        intro n
        let zn := (frobHom n).left.base ((ptA1 lam).left.base ptS0)
        have hznW : (hOf n).left.base zn ∈ W := by
          have : (hOf n).left.base zn = g.left.base x_lam := by
            have := congrArg (fun f : Gm ⟶ M => f.left.base x_lam) (hhOf n)
            change g.left.base x_lam =
              (hOf n).left.base ((frobHom n).left.base ((Dpoly Polynomial.X).ι.base x_lam)) at this
            rw [hpt_eq] at this
            exact this.symm
          rw [this]; exact hxW
        rcases (isAffineOpen_top A1.left).exists_basicOpen_le (V := (hOf n).left ⁻¹ᵁ W) ⟨zn, hznW⟩
            (trivial : zn ∈ (⊤ : A1.left.Opens)) with ⟨rΓ, hrle, hzr⟩
        let Rn : k0[X] := (Scheme.ΓSpecIso polyRing).hom rΓ
        have hr_eq : A1.left.basicOpen rΓ = Dpoly Rn := by
          dsimp only [Dpoly, Rn]; rw [polyToΓ_hom_inv]
        rw [hr_eq] at hrle hzr
        have hRn0 : Rn ≠ 0 := by
          intro h0; rw [h0, Dpoly, polyToΓ_zero, Scheme.basicOpen_zero] at hzr; exact hzr
        have hfpRn0 : frobPoly n Rn ≠ 0 := fun h0 => hRn0 (frobPoly_injective n (by simpa using h0))
        rcases exists_locPoly_mul_eq Rn ((hOf n).left.appLE W (Dpoly Rn) hrle r) with ⟨An, e, hAn⟩
        -- Compare `γ r` and `frobAppLE n Rn (hOf n appLE r)` on `Dpoly (X * Q * frobPoly n Rn)`
        let B := Polynomial.X * Q * frobPoly n Rn
        have hB0 : B ≠ 0 := mul_ne_zero hXQ0 hfpRn0
        have hBle1 : Dpoly B ≤ Dpoly (Polynomial.X * Q) := by
          dsimp only [B]; rw [Dpoly_mul]; exact inf_le_left
        have hBle2 : Dpoly B ≤ Dpoly (frobPoly n Rn) := by
          dsimp only [B]; rw [Dpoly_mul]; exact inf_le_right
        have hcomp_B : A1.left.homOfLE hBle1 ≫ gU =
            (Dpoly B).ι ≫ (frobHom n).left ≫ (hOf n).left := by
          dsimp only [gU]
          rw [← Category.assoc, show A1.left.homOfLE hBle1 ≫ A1.left.homOfLE hleX =
            A1.left.homOfLE (le_trans hBle1 hleX) from by
              rw [← cancel_mono (Dpoly Polynomial.X).ι, Category.assoc, Scheme.homOfLE_ι,
                Scheme.homOfLE_ι, Scheme.homOfLE_ι]]
          rw [congrArg Over.Hom.left (hhOf n)]
          simp only [iotaGm, openIncl, Over.comp_left, Over.homMk_left]
          rw [← Category.assoc, Scheme.homOfLE_ι]
        have hres_eq : A1.left.presheaf.map (homOfLE hBle1).op (γ r) =
            A1.left.presheaf.map (homOfLE hBle2).op
              (frobAppLE n Rn ((hOf n).left.appLE W (Dpoly Rn) hrle r)) := by
          have hL : (Dpoly B).ι ≫ (frobHom n).left ≫ (hOf n).left =
              mkOpenToScheme (Dpoly B) hW (γ ≫ A1.left.presheaf.map (homOfLE hBle1).op) := by
            rw [← hcomp_B]
            have h1 : gU = mkOpenToScheme (Dpoly (Polynomial.X * Q)) hW γ := by
              rw [eq_homToSpec_of_top_le gU hW hpreW]
              dsimp only [mkOpenToScheme, γ]
              rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
            rw [h1, homOfLE_comp_mkOpenToScheme]
          have hpreB : Dpoly B ≤ ((frobHom n).left ≫ (hOf n).left) ⁻¹ᵁ W := by
            refine le_trans hBle2 ?_
            rw [← frobHom_preimage_Dpoly]
            exact (TopologicalSpace.Opens.map (frobHom n).left.base).monotone hrle
          have hL' : (γ ≫ A1.left.presheaf.map (homOfLE hBle1).op) r =
              ((frobHom n).left ≫ (hOf n).left).appLE W (Dpoly B) hpreB r := by
            have hmk := hL.symm.trans
              (eq_mkOpenToScheme_of_resLE ((frobHom n).left ≫ (hOf n).left) hW (Dpoly B) hpreB)
            have hfac1 : (homToSpec ((γ ≫ A1.left.presheaf.map (homOfLE hBle1).op) ≫
                  (Scheme.Opens.topIso (Dpoly B)).inv)) ≫ hW.isoSpec.inv ≫ W.ι =
                (homToSpec (((frobHom n).left ≫ (hOf n).left).appLE W (Dpoly B) hpreB ≫
                  (Scheme.Opens.topIso (Dpoly B)).inv)) ≫ hW.isoSpec.inv ≫ W.ι := hmk
            have hfac2 : homToSpec ((γ ≫ A1.left.presheaf.map (homOfLE hBle1).op) ≫
                  (Scheme.Opens.topIso (Dpoly B)).inv) =
                homToSpec (((frobHom n).left ≫ (hOf n).left).appLE W (Dpoly B) hpreB ≫
                  (Scheme.Opens.topIso (Dpoly B)).inv) := by
              rw [← Category.assoc, ← Category.assoc] at hfac1
              have hfac1' := (cancel_mono W.ι).mp hfac1
              exact (cancel_mono hW.isoSpec.inv).mp hfac1'
            have hfac3 := congrArg homFromSpec hfac2
            rw [homFromSpec_toSpec, homFromSpec_toSpec] at hfac3
            exact (ConcreteCategory.bijective_of_isIso (Scheme.Opens.topIso (Dpoly B)).inv).1
              (ConcreteCategory.congr_hom hfac3 r)
          have hR' : (((hOf n).left.appLE W (Dpoly Rn) hrle ≫ frobAppLE n Rn) ≫
                A1.left.presheaf.map (homOfLE hBle2).op) r =
              ((frobHom n).left ≫ (hOf n).left).appLE W (Dpoly B) hpreB r := by
            dsimp only [frobAppLE]
            rw [Scheme.Hom.appLE_comp_appLE (frobHom n).left (hOf n).left W (Dpoly Rn)
              (Dpoly (frobPoly n Rn)) hrle (by rw [frobHom_preimage_Dpoly]), Scheme.Hom.appLE_map]
          exact hL'.trans hR'.symm
        refine ⟨An, Rn ^ e, pow_ne_zero e hRn0, ?_⟩
        apply locPoly_injective hB0
        have hP_B : locPoly B (Polynomial.X * Q) ^ d * A1.left.presheaf.map (homOfLE hBle1).op (γ
          r) =
            locPoly B P := by
          have := congrArg (A1.left.presheaf.map (homOfLE hBle1).op) hP
          simpa only [map_mul, map_pow, locPoly_comp_res] using this
        have hAn_B : locPoly B (frobPoly n Rn) ^ e *
              A1.left.presheaf.map (homOfLE hBle2).op
                (frobAppLE n Rn ((hOf n).left.appLE W (Dpoly Rn) hrle r)) =
            locPoly B (frobPoly n An) := by
          have := congrArg (A1.left.presheaf.map (homOfLE hBle2).op) (congrArg (frobAppLE n Rn) hAn)
          simpa only [map_mul, map_pow, frobAppLE_locPoly, locPoly_comp_res] using this
        simp only [map_mul, map_pow]
        calc locPoly B (frobPoly n Rn) ^ e * locPoly B P
          _ = locPoly B (frobPoly n Rn) ^ e *
              (locPoly B (Polynomial.X * Q) ^ d * A1.left.presheaf.map (homOfLE hBle1).op (γ r))
                := by
            rw [hP_B]
          _ = locPoly B (Polynomial.X * Q) ^ d *
              (locPoly B (frobPoly n Rn) ^ e *
                A1.left.presheaf.map (homOfLE hBle2).op
                  (frobAppLE n Rn ((hOf n).left.appLE W (Dpoly Rn) hrle r))) := by
            rw [hres_eq]; ring
          _ = locPoly B (Polynomial.X * Q) ^ d * locPoly B (frobPoly n An) := by rw [hAn_B]
          _ = locPoly B (frobPoly n An) * locPoly B (Polynomial.X * Q) ^ d := mul_comm _ _
          _ = locPoly B (frobPoly n An) * (locPoly B Polynomial.X * locPoly B Q) ^ d := by
            rw [map_mul]
      rcases const_of_mem_all_frob_fields P ((Polynomial.X * Q) ^ d) (pow_ne_zero d hXQ0) hall
        with ⟨c_r, hc_r⟩
      refine ⟨c_r, ?_⟩
      apply ((locPoly_isUnit (Polynomial.X * Q)).pow d).mul_left_cancel
      calc locPoly (Polynomial.X * Q) (Polynomial.X * Q) ^ d *
            locPoly (Polynomial.X * Q) (Polynomial.C c_r)
        _ = locPoly (Polynomial.X * Q) (Polynomial.C c_r * (Polynomial.X * Q) ^ d) := by
          rw [← map_pow, ← map_mul, mul_comm ((Polynomial.X * Q) ^ d)]
        _ = locPoly (Polynomial.X * Q) P := by rw [hc_r]
        _ = locPoly (Polynomial.X * Q) (Polynomial.X * Q) ^ d * γ r := hP.symm
    let constMap : kRing ⟶ Γ(A1.left, Dpoly (Polynomial.X * Q)) :=
      CommRingCat.ofHom (R := kRing) (S := polyRing) (Polynomial.C : k0 →+* k0[X]) ≫
        (Scheme.ΓSpecIso polyRing).inv ≫
        A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ (Polynomial.X * Q)))).op
    have hconst_inj : Function.Injective constMap := fun x y hxy =>
      Polynomial.C_injective (locPoly_injective hXQ0 hxy)
    let γ_const : Γ(M.left, W) ⟶ kRing :=
      liftRingHomOfInjective constMap hconst_inj γ hγ_const
    have hγ_const_spec : γ_const ≫ constMap = γ := by
      apply CommRingCat.hom_ext; ext r; exact (hγ_const r).choose_spec
    let s : S0 ⟶ M.left :=
      homToSpec (γ_const ≫ (Scheme.ΓSpecIso kRing).inv) ≫ hW.isoSpec.inv ≫ W.ι
    refine ⟨Q, hQ0, hQlam, s, ?_⟩
    have hconst_eq : (Scheme.ΓSpecIso kRing).inv ≫ ((Dpoly (Polynomial.X * Q)).ι ≫ A1.hom).appTop =
        constMap ≫ (Scheme.Opens.topIso (Dpoly (Polynomial.X * Q))).inv := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro lam0
      have h1 : (Dpoly (Polynomial.X * Q)).ι.appTop =
          A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ (Polynomial.X *
            Q)))).op ≫
            (Scheme.Opens.topIso (Dpoly (Polynomial.X * Q))).inv := by
        rw [topIso_inv_eq_ι_appLE, Scheme.Hom.map_appLE, appLE_top_top_eq_appTop]
      have h2 : (Scheme.ΓSpecIso kRing).inv ≫ A1.hom.appTop =
          CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X]) ≫ (Scheme.ΓSpecIso polyRing).inv := by
        rw [← homFromSpec_eq_inv_comp_appTop, show A1.hom =
          Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X])) from rfl,
          homFromSpec_Spec_map]
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, h2, Category.assoc, h1]
      rfl
    have hgU_eq : gU = mkOpenToScheme (Dpoly (Polynomial.X * Q)) hW γ := by
      rw [eq_homToSpec_of_top_le gU hW hpreW]
      dsimp only [mkOpenToScheme, γ]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [show A1.left.homOfLE hleX ≫ g.left = gU from rfl, hgU_eq]
    dsimp only [mkOpenToScheme, s]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (hW.isoSpec.inv ≫ W.ι)) ?_
    apply homFromSpec_injective
    rw [homFromSpec_comp, homFromSpec_toSpec, homFromSpec_toSpec]
    calc γ ≫ (Scheme.Opens.topIso (Dpoly (Polynomial.X * Q))).inv
      _ = (γ_const ≫ constMap) ≫ (Scheme.Opens.topIso (Dpoly (Polynomial.X * Q))).inv := by
        rw [hγ_const_spec]
      _ = γ_const ≫ constMap ≫ (Scheme.Opens.topIso (Dpoly (Polynomial.X * Q))).inv :=
        Category.assoc _ _ _
      _ = γ_const ≫ (Scheme.ΓSpecIso kRing).inv ≫ ((Dpoly (Polynomial.X * Q)).ι ≫
        A1.hom).appTop := by
        rw [hconst_eq]
      _ = (γ_const ≫ (Scheme.ΓSpecIso kRing).inv) ≫ ((Dpoly (Polynomial.X * Q)).ι ≫
        A1.hom).appTop :=
        (Category.assoc _ _ _).symm
  -- Apply `hconst` at `1` and `c`
  rcases hconst 1 one_ne_zero with ⟨Q1, hQ10, hQ1_1, s1, hs1⟩
  rcases hconst c hc0 with ⟨Q2, hQ20, hQ2_c, s2, hs2⟩
  -- Deduce `(ptGm 1).left ≫ g.left = s1` and `(ptGm c).left ≫ g.left = s2`
  have hpt_s1 : (ptGm 1 one_ne_zero).left ≫ g.left = s1 := by
    have hrange1 : Set.range (ptA1 1).left.base ⊆ Set.range (Dpoly (Polynomial.X * Q1)).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, @Subsingleton.elim _ S0_subsingleton x ptS0]
      change (ptA1 1).left.base ptS0 ∈ Dpoly (Polynomial.X * Q1)
      rw [ptA1_mem_Dpoly_iff, Polynomial.eval_mul, Polynomial.eval_X]
      exact mul_ne_zero one_ne_zero hQ1_1
    let l1 := IsOpenImmersion.lift (Dpoly (Polynomial.X * Q1)).ι (ptA1 1).left hrange1
    have hl1 : l1 ≫ (Dpoly (Polynomial.X * Q1)).ι = (ptA1 1).left :=
      IsOpenImmersion.lift_fac _ _ hrange1
    have hpt1 : (ptGm 1 one_ne_zero).left =
        l1 ≫ A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left) := by
      rw [← cancel_mono (Dpoly Polynomial.X).ι, Category.assoc, Scheme.homOfLE_ι, hl1]
      exact congrArg Over.Hom.left (ptGm_comp_iotaGm 1 one_ne_zero)
    rw [hpt1, Category.assoc, hs1, ← Category.assoc, hl1, ← Category.assoc, Over.w (ptA1 1)]
    exact Category.id_comp s1
  have hpt_s2 : (ptGm c hc0).left ≫ g.left = s2 := by
    have hrange2 : Set.range (ptA1 c).left.base ⊆ Set.range (Dpoly (Polynomial.X * Q2)).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, @Subsingleton.elim _ S0_subsingleton x ptS0]
      change (ptA1 c).left.base ptS0 ∈ Dpoly (Polynomial.X * Q2)
      rw [ptA1_mem_Dpoly_iff, Polynomial.eval_mul, Polynomial.eval_X]
      exact mul_ne_zero hc0 hQ2_c
    let l2 := IsOpenImmersion.lift (Dpoly (Polynomial.X * Q2)).ι (ptA1 c).left hrange2
    have hl2 : l2 ≫ (Dpoly (Polynomial.X * Q2)).ι = (ptA1 c).left :=
      IsOpenImmersion.lift_fac _ _ hrange2
    have hpt2 : (ptGm c hc0).left =
        l2 ≫ A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left) := by
      rw [← cancel_mono (Dpoly Polynomial.X).ι, Category.assoc, Scheme.homOfLE_ι, hl2]
      exact congrArg Over.Hom.left (ptGm_comp_iotaGm c hc0)
    rw [hpt2, Category.assoc, hs2, ← Category.assoc, hl2, ← Category.assoc, Over.w (ptA1 c)]
    exact Category.id_comp s2
  -- Compare `s1` and `s2` on `U12 := Dpoly (X * Q1 * Q2)`
  let U12 := Dpoly (Polynomial.X * Q1 * Q2)
  have hXQ12 : Polynomial.X * Q1 * Q2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero hQ10) hQ20
  have hU12_le1 : U12 ≤ Dpoly (Polynomial.X * Q1) := by
    dsimp only [U12]; rw [Dpoly_mul]; exact inf_le_left
  have hU12_le2 : U12 ≤ Dpoly (Polynomial.X * Q2) := by
    dsimp only [U12]
    rw [show Polynomial.X * Q1 * Q2 = Q1 * (Polynomial.X * Q2) by ring, Dpoly_mul]
    exact inf_le_right
  have hcomp_s12 : U12.ι ≫ A1.hom ≫ s1 = U12.ι ≫ A1.hom ≫ s2 := by
    have hL : U12.ι ≫ A1.hom ≫ s1 = A1.left.homOfLE hU12_le1 ≫
        (A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left) ≫ g.left) := by
      rw [hs1]; simp only [← Category.assoc, Scheme.homOfLE_ι]
    have hR : U12.ι ≫ A1.hom ≫ s2 = A1.left.homOfLE hU12_le2 ≫
        (A1.left.homOfLE (by rw [Dpoly_mul]; exact inf_le_left) ≫ g.left) := by
      rw [hs2]; simp only [← Category.assoc, Scheme.homOfLE_ι]
    rw [hL, hR, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (Dpoly Polynomial.X).ι, Category.assoc, Category.assoc,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hs12 : s1 = s2 := by
    let η : A1.left := ⟨⊥, Ideal.isPrime_bot⟩
    have hη12 : η ∈ U12 := by dsimp only [U12]; rw [Dpoly_eq]; exact hXQ12
    have hbase_s : s1.base ptS0 = s2.base ptS0 := by
      have hmap : (U12.ι ≫ A1.hom).base ⟨η, hη12⟩ = ptS0 := @Subsingleton.elim _ S0_subsingleton _ _
      rw [← hmap]
      exact congrArg (fun f : U12.toScheme ⟶ M.left => f.base ⟨η, hη12⟩) hcomp_s12
    let j := M.left.affineCover.idx (s1.base ptS0)
    let W := (M.left.affineCover.f j).opensRange
    have hW : IsAffineOpen W := isAffineOpen_opensRange (M.left.affineCover.f j)
    have hpW : s1.base ptS0 ∈ W := by
      change s1.base ptS0 ∈ Set.range (M.left.affineCover.f j).base
      exact M.left.affineCover.covers (s1.base ptS0)
    have hpre1 : (⊤ : S0.Opens) ≤ s1 ⁻¹ᵁ W := fun x _ => by
      rw [@Subsingleton.elim _ S0_subsingleton x ptS0]; exact hpW
    have hpre2 : (⊤ : S0.Opens) ≤ s2 ⁻¹ᵁ W := fun x _ => by
      rw [@Subsingleton.elim _ S0_subsingleton x ptS0]; change s2.base ptS0 ∈ W; rwa [← hbase_s]
    rw [eq_homToSpec_of_top_le s1 hW hpre1, eq_homToSpec_of_top_le s2 hW hpre2]
    congr 2
    apply CommRingCat.hom_ext
    ext r
    have hinj : Function.Injective (U12.ι ≫ A1.hom).appTop := by
      let constU12 : kRing ⟶ Γ(A1.left, U12) :=
        CommRingCat.ofHom (R := kRing) (S := polyRing) (Polynomial.C : k0 →+* k0[X]) ≫
          (Scheme.ΓSpecIso polyRing).inv ≫
          A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ (Polynomial.X * Q1 *
            Q2)))).op
      have hconst_eq : (Scheme.ΓSpecIso kRing).inv ≫ (U12.ι ≫ A1.hom).appTop =
          constU12 ≫ (Scheme.Opens.topIso U12).inv := by
        apply CommRingCat.hom_ext; apply RingHom.ext; intro lam0
        have h1 : U12.ι.appTop =
            A1.left.presheaf.map (homOfLE (Scheme.basicOpen_le A1.left (polyToΓ (Polynomial.X * Q1
              * Q2)))).op ≫
              (Scheme.Opens.topIso U12).inv := by
          rw [topIso_inv_eq_ι_appLE, Scheme.Hom.map_appLE, appLE_top_top_eq_appTop]
        have h2 : (Scheme.ΓSpecIso kRing).inv ≫ A1.hom.appTop =
            CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X]) ≫ (Scheme.ΓSpecIso polyRing).inv := by
          rw [← homFromSpec_eq_inv_comp_appTop,
            show A1.hom = Spec.map (CommRingCat.ofHom (Polynomial.C : k0 →+* k0[X])) from rfl,
            homFromSpec_Spec_map]
        rw [Scheme.Hom.comp_appTop, ← Category.assoc, h2, Category.assoc, h1]
        rfl
      intro a b hab
      have h0 : ((Scheme.ΓSpecIso kRing).inv ≫ (U12.ι ≫
        A1.hom).appTop) ((Scheme.ΓSpecIso kRing).hom a) =
          ((Scheme.ΓSpecIso kRing).inv ≫ (U12.ι ≫
            A1.hom).appTop) ((Scheme.ΓSpecIso kRing).hom b) := by
        have ha : (Scheme.ΓSpecIso kRing).inv ((Scheme.ΓSpecIso kRing).hom a) = a := by
          have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso kRing).hom_inv_id a
          simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
        have hb : (Scheme.ΓSpecIso kRing).inv ((Scheme.ΓSpecIso kRing).hom b) = b := by
          have := ConcreteCategory.congr_hom (Scheme.ΓSpecIso kRing).hom_inv_id b
          simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
        change (U12.ι ≫
          A1.hom).appTop ((Scheme.ΓSpecIso kRing).inv ((Scheme.ΓSpecIso kRing).hom a)) =
          (U12.ι ≫ A1.hom).appTop ((Scheme.ΓSpecIso kRing).inv ((Scheme.ΓSpecIso kRing).hom b))
        rw [ha, hb, hab]
      rw [hconst_eq] at h0
      have h1 := (ConcreteCategory.bijective_of_isIso (Scheme.Opens.topIso U12).inv).1 h0
      have h2 : (Scheme.ΓSpecIso kRing).hom a = (Scheme.ΓSpecIso kRing).hom b :=
        Polynomial.C_injective (locPoly_injective hXQ12 h1)
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso kRing).hom).1 h2
    apply hinj
    have hpre_c1 : (⊤ : U12.toScheme.Opens) ≤ ((U12.ι ≫ A1.hom) ≫ s1) ⁻¹ᵁ W :=
      fun x _ => hpre1 (trivial : (U12.ι ≫ A1.hom).base x ∈ ⊤)
    have hpre_c2 : (⊤ : U12.toScheme.Opens) ≤ ((U12.ι ≫ A1.hom) ≫ s2) ⁻¹ᵁ W :=
      fun x _ => hpre2 (trivial : (U12.ι ≫ A1.hom).base x ∈ ⊤)
    have hc1' : s1.appLE W ⊤ hpre1 ≫ (U12.ι ≫ A1.hom).appTop =
        ((U12.ι ≫ A1.hom) ≫ s1).appLE W ⊤ hpre_c1 := by
      rw [← appLE_top_top_eq_appTop (U12.ι ≫ A1.hom) (by rw [Scheme.Hom.preimage_top]),
        Scheme.Hom.appLE_comp_appLE (U12.ι ≫
          A1.hom) s1 W ⊤ ⊤ hpre1 (by rw [Scheme.Hom.preimage_top])]
    have hc2' : s2.appLE W ⊤ hpre2 ≫ (U12.ι ≫ A1.hom).appTop =
        ((U12.ι ≫ A1.hom) ≫ s2).appLE W ⊤ hpre_c2 := by
      rw [← appLE_top_top_eq_appTop (U12.ι ≫ A1.hom) (by rw [Scheme.Hom.preimage_top]),
        Scheme.Hom.appLE_comp_appLE (U12.ι ≫
          A1.hom) s2 W ⊤ ⊤ hpre2 (by rw [Scheme.Hom.preimage_top])]
    change (s1.appLE W ⊤ hpre1 ≫ (U12.ι ≫ A1.hom).appTop) r =
      (s2.appLE W ⊤ hpre2 ≫ (U12.ι ≫ A1.hom).appTop) r
    rw [hc1', hc2']
    exact ConcreteCategory.congr_hom
      (appLE_congr (by rw [Category.assoc, Category.assoc]; exact hcomp_s12) W ⊤ _ _) r
  -- Contradict bijectivity of `φ` on `Spec k0`!
  have hpt_eq_g : ptGm 1 one_ne_zero ≫ g = ptGm c hc0 ≫ g :=
    Over.OverMorphism.ext (hpt_s1.trans (hs12.trans hpt_s2.symm))
  have hnat1 := ConcreteCategory.congr_hom (φ.naturality (ptGm 1 one_ne_zero).op) tauGm
  have hnat2 := ConcreteCategory.congr_hom (φ.naturality (ptGm c hc0).op) tauGm
  change φ.app (op T0) (FFunctor.map (ptGm 1 one_ne_zero).op tauGm) =
    ptGm 1 one_ne_zero ≫ g at hnat1
  change φ.app (op T0) (FFunctor.map (ptGm c hc0).op tauGm) = ptGm c hc0 ≫ g at hnat2
  have hφ_eq : φ.app (op T0) (FFunctor.map (ptGm 1 one_ne_zero).op tauGm) =
      φ.app (op T0) (FFunctor.map (ptGm c hc0).op tauGm) := by
    rw [hnat1, hnat2, hpt_eq_g]
  have htau_eq : FFunctor.map (ptGm 1 one_ne_zero).op tauGm =
      FFunctor.map (ptGm c hc0).op tauGm :=
    (hφ_bij k0 (𝟙 S0)).1 hφ_eq
  have h1c : (1 : k0) = c := by
    rw [← ptGm_map_tauGm_b 1 one_ne_zero, ← ptGm_map_tauGm_b c hc0]
    have hfun : ∀ (z1 z2 : FObj T0) (_ : z1 = z2) (h1 : z1.V = ⊤) (h2 : z2.V = ⊤),
        T0.left.presheaf.map (eqToHom h1.symm).op z1.b =
          T0.left.presheaf.map (eqToHom h2.symm).op z2.b :=
      fun _ _ hz _ _ => by cases hz; rfl
    exact congrArg (Scheme.ΓSpecIso kRing).hom
      (hfun _ _ htau_eq (Scheme.Hom.preimage_top (ptGm 1 one_ne_zero).left)
        (Scheme.Hom.preimage_top (ptGm c hc0).left))
  exact hc1 h1c.symm

lemma main_disproof :
    ¬ (∀ (S : Scheme.{0}) (F : (Over S)ᵒᵖ ⥤ Type 0),
        IsZariskiSheaf S F →
        ∀ (I : Type 0) (Fi : I → (Over S)ᵒᵖ ⥤ Type 0) (f : ∀ i, Fi i ⟶ F),
          IsZariskiOpenCovering S f →
          (∀ i, IsCoarselyRepresentable S (Fi i)) →
          IsCoarselyRepresentable S F) := by
  intro hmain
  exact not_isCoarselyRepresentable_F
    (hmain S0 FFunctor isZariskiSheaf_F ℕ FnFunctor fnIncl isZariskiOpenCovering_fn
      (fun n => ⟨A1, phiFn n, isCoarseModuliSpace_fn n⟩))

end

end OMA_mo_501578_Proof
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_501578.main) :=
  OMA_mo_501578_Proof.main_disproof
