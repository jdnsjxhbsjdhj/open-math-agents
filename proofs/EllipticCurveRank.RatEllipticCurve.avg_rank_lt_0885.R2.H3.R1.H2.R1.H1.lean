import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1

-- Credit: @GusEllerm

/-!
Proof of `EllipticCurveRank.RatEllipticCurve.avg_rank_lt_0885.R2.H3.R1.H2.R1.H1`:
Pointwise polynomial bound on `|E(ℚ)/5E(ℚ)|` for the `j = 1728` family `E : y² = x³ + A x`
(`E.B = 0`):
  `|E(ℚ)/5E(ℚ)| ≤ C * (E.naiveHeight^(1/4) + 1)`.

Proof outline (completely self-contained):
1. Explicit 2-descent homomorphism `α_a : E_a(ℚ) →+ ℚˣ/(ℚˣ)²` (encoded via sign and mod-2
   prime valuations in `ZMod 2 × (ℕ → ZMod 2)`), whose image is supported on prime factors
   of `a` (`|im(α_a)| ≤ 2^(ω(a) + 1)`).
2. Explicit 2-isogeny `φ_a : E_a(ℚ) →+ E_{-4a}(ℚ)` and dual `φ̂_a : E_{-4a}(ℚ) →+ E_a(ℚ)`
   satisfying `φ̂_a ∘ φ_a = [2]` and `ker(α_a) ⊆ im(φ̂_a)`, yielding weak Mordell–Weil:
   `|E_a(ℚ)/2E_a(ℚ)| ≤ 2^(2 ω(a) + 3)`.
3. Multiplicative naive height `ptHeight (x, y) = max(|num x|, den x)` with:
   - Northcott finiteness `{P | ptHeight P ≤ B}.Finite`,
   - translation bound `ptHeight (P + Q) ≤ C(Q) * (ptHeight P)²`,
   - duplication bound `(ptHeight P)⁴ ≤ C₂ * ptHeight (P + P)` via exact integer Bézout
     identities,
   yielding `Module.Finite ℤ E_a(ℚ)` (Mordell–Weil for `y² = x³ + A x`).
4. Trivial 5-torsion `E_a(ℚ)[5] = 0` via the 5-division polynomial
   `5 u⁶ + 62 u⁵ - 105 u⁴ - 300 u³ - 125 u² - 50 u + 1` (`u = x² / a`).
5. Combining `finrank ℤ E_a(ℚ) ≤ 2 ω(A) + 3` with `|E_a(ℚ)/5E_a(ℚ)| = 5^(finrank ℤ E_a(ℚ))`
   and the elementary prime-factor bound `25^(ω(A)) ≤ 25^74 * |A|^(3/4) ≤ 25^74 * naiveHeight^(1/4)`.
-/

namespace OMA.P_EllipticCurveRank_H1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine

/- ### Part 1: Square classes of nonzero rationals in `ZMod 2 × (ℕ → ZMod 2)` -/

private abbrev SqClass : Type := ZMod 2 × (ℕ → ZMod 2)

private def sqClass (q : ℚ) : SqClass :=
  (if q < 0 then 1 else 0,
   fun p => ((q.num.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2)))

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma sqClass_add_self (c : SqClass) : c + c = 0 := by
  ext
  · exact zmod2_add_self c.1
  · exact zmod2_add_self (c.2 _)

private lemma sqClass_of_div (u : ℤ) (d : ℕ) (hu : u ≠ 0) (hd : d ≠ 0) :
    sqClass ((u : ℚ) / (d : ℚ)) =
      (if u < 0 then 1 else 0,
       fun p => ((u.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2))) := by
  set q : ℚ := (u : ℚ) / (d : ℚ)
  have hqd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hq_eq : q * (d : ℚ) = (u : ℚ) := div_mul_cancel₀ _ hqd
  have hden_ne : q.den ≠ 0 := q.den_ne_zero
  have hnum_ne : q.num ≠ 0 := by
    intro h0
    have hq0 : q = 0 := by rw [← q.num_div_den, h0]; simp
    rw [hq0, zero_mul] at hq_eq
    exact hu (Int.cast_eq_zero.mp hq_eq.symm)
  have hmulZ : q.num * (d : ℤ) = u * (q.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hqnd : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
    have hdenQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_ne
    rw [hqnd] at hq_eq
    field_simp [hdenQ] at hq_eq
    linarith
  have hmulN : q.num.natAbs * d = u.natAbs * q.den := by
    have := congrArg Int.natAbs hmulZ
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  ext
  · change (if q < 0 then (1 : ZMod 2) else 0) = if u < 0 then 1 else 0
    have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hlt : q < 0 ↔ u < 0 := by
      dsimp only [q]
      rw [div_lt_iff₀ hd_pos, zero_mul]
      exact Int.cast_lt_zero
    simp only [hlt]
  · rename_i p
    change ((q.num.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2)) =
      ((u.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2))
    have hfac := congrArg (fun n : ℕ => (n.factorization p : ZMod 2)) hmulN
    rw [Nat.factorization_mul (Int.natAbs_ne_zero.mpr hnum_ne) hd,
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr hu) hden_ne,
        Finsupp.add_apply, Finsupp.add_apply, Nat.cast_add, Nat.cast_add] at hfac
    have hadd :
        ((q.num.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) +
          ((q.den.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) =
        ((u.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2)) +
          ((q.den.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) := by
      rw [hfac]
    have hl :
        ((q.num.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) +
          ((q.den.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) =
        (q.num.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2) := by
      calc _ = (q.num.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2) +
                ((d.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) := by ring
        _ = (q.num.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2) := by
            rw [zmod2_add_self, add_zero]
    have hr :
        ((u.natAbs.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2)) +
          ((q.den.factorization p : ZMod 2) + (d.factorization p : ZMod 2)) =
        (u.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2) := by
      calc _ = (u.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2) +
                ((q.den.factorization p : ZMod 2) + (q.den.factorization p : ZMod 2)) := by ring
        _ = (u.natAbs.factorization p : ZMod 2) + (d.factorization p : ZMod 2) := by
            rw [zmod2_add_self, add_zero]
    rw [hl, hr] at hadd
    exact hadd

private lemma sqClass_mul {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass (x * y) = sqClass x + sqClass y := by
  have hxnum : x.num ≠ 0 := Rat.num_ne_zero.mpr hx
  have hynum : y.num ≠ 0 := Rat.num_ne_zero.mpr hy
  have hmul : x * y = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by
    calc x * y = ((x.num : ℚ) / (x.den : ℚ)) * ((y.num : ℚ) / (y.den : ℚ)) := by
          rw [x.num_div_den, y.num_div_den]
      _ = ((x.num * y.num : ℤ) : ℚ) / ((x.den * y.den : ℕ) : ℚ) := by push_cast; ring
  rw [hmul, sqClass_of_div _ _ (mul_ne_zero hxnum hynum) (mul_ne_zero x.den_ne_zero y.den_ne_zero)]
  ext
  · change (if x.num * y.num < 0 then (1 : ZMod 2) else 0) =
      (if x < 0 then (1 : ZMod 2) else 0) + (if y < 0 then (1 : ZMod 2) else 0)
    have hxs : x < 0 ↔ x.num < 0 := by
      have hd : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero x.den_ne_zero)
      conv_lhs => rw [← x.num_div_den]
      rw [div_lt_iff₀ hd, zero_mul]
      exact Int.cast_lt_zero
    have hys : y < 0 ↔ y.num < 0 := by
      have hd : (0 : ℚ) < (y.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero y.den_ne_zero)
      conv_lhs => rw [← y.num_div_den]
      rw [div_lt_iff₀ hd, zero_mul]
      exact Int.cast_lt_zero
    simp only [hxs, hys]
    by_cases h1 : x.num < 0 <;> by_cases h2 : y.num < 0
    · have hpos : 0 < x.num * y.num := mul_pos_of_neg_of_neg h1 h2
      simp [h1, h2, not_lt.mpr hpos.le, zmod2_add_self]
    · have h2' : 0 < y.num := lt_of_le_of_ne (not_lt.mp h2) hynum.symm
      have hneg : x.num * y.num < 0 := mul_neg_of_neg_of_pos h1 h2'
      simp [h1, h2, hneg]
    · have h1' : 0 < x.num := lt_of_le_of_ne (not_lt.mp h1) hxnum.symm
      have hneg : x.num * y.num < 0 := mul_neg_of_pos_of_neg h1' h2
      simp [h1, h2, hneg]
    · have h1' : 0 < x.num := lt_of_le_of_ne (not_lt.mp h1) hxnum.symm
      have h2' : 0 < y.num := lt_of_le_of_ne (not_lt.mp h2) hynum.symm
      have hpos : 0 < x.num * y.num := mul_pos h1' h2'
      simp [h1, h2, not_lt.mpr hpos.le]
  · rename_i p
    change (((x.num * y.num).natAbs.factorization p : ZMod 2) +
        ((x.den * y.den).factorization p : ZMod 2)) =
      ((x.num.natAbs.factorization p : ZMod 2) + (x.den.factorization p : ZMod 2)) +
      ((y.num.natAbs.factorization p : ZMod 2) + (y.den.factorization p : ZMod 2))
    rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hxnum) (Int.natAbs_ne_zero.mpr hynum),
        Nat.factorization_mul x.den_ne_zero y.den_ne_zero]
    simp only [Finsupp.add_apply, Nat.cast_add]
    ring

private lemma sqClass_sq {r : ℚ} (hr : r ≠ 0) : sqClass (r ^ 2) = 0 := by
  rw [sq, sqClass_mul hr hr, sqClass_add_self]

private lemma sqClass_div {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    sqClass (x / y) = sqClass x + sqClass y := by
  have h := sqClass_mul (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ _ hy] at h
  calc sqClass (x / y) = sqClass (x / y) + (sqClass y + sqClass y) := by rw [sqClass_add_self, add_zero]
    _ = (sqClass (x / y) + sqClass y) + sqClass y := by abel
    _ = sqClass x + sqClass y := by rw [← h]

private lemma exists_sq_of_even_factorization (n : ℕ) (hn : n ≠ 0)
    (heven : ∀ p : ℕ, Even (n.factorization p)) : ∃ m : ℕ, n = m ^ 2 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← pow_mul]
  rcases heven p with ⟨k, hk⟩
  congr 1
  omega

private lemma sqClass_eq_zero_iff {x : ℚ} (hx : x ≠ 0) :
    sqClass x = 0 ↔ ∃ r : ℚ, x = r ^ 2 := by
  constructor
  · intro h0
    have h1 : (if x < 0 then (1 : ZMod 2) else 0) = 0 := congrArg Prod.fst h0
    have hx_nonneg : 0 ≤ x := by
      by_contra hlt
      push Not at hlt
      simp [hlt] at h1
    have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg hx.symm
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx_pos
    have heven_both : ∀ p : ℕ, Even (x.num.natAbs.factorization p) ∧ Even (x.den.factorization p) := by
      intro p
      have hp : ((x.num.natAbs.factorization p : ZMod 2) + (x.den.factorization p : ZMod 2)) = 0 :=
        congrFun (congrArg Prod.snd h0) p
      have hp_sum : Even (x.num.natAbs.factorization p + x.den.factorization p) := by
        rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hp
        exact even_iff_two_dvd.mpr hp
      by_cases hprime : p.Prime
      · by_cases hdvd : p ∣ x.den
        · have hndvd : ¬ (p ∣ x.num.natAbs) := by
            intro h
            have h1 := Nat.dvd_gcd h hdvd
            rw [x.reduced.gcd_eq_one] at h1
            exact hprime.not_dvd_one h1
          have h0n : x.num.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
          rw [h0n, zero_add] at hp_sum
          exact ⟨by rw [h0n]; exact Even.zero, hp_sum⟩
        · have h0d : x.den.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdvd
          rw [h0d, add_zero] at hp_sum
          exact ⟨hp_sum, by rw [h0d]; exact Even.zero⟩
      · have h0n : x.num.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hprime
        have h0d : x.den.factorization p = 0 := Nat.factorization_eq_zero_of_not_prime _ hprime
        exact ⟨by rw [h0n]; exact Even.zero, by rw [h0d]; exact Even.zero⟩
    obtain ⟨u, hu⟩ := exists_sq_of_even_factorization x.num.natAbs
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)) (fun p => (heven_both p).1)
    obtain ⟨v, hv⟩ := exists_sq_of_even_factorization x.den x.den_ne_zero (fun p => (heven_both p).2)
    refine ⟨(u : ℚ) / (v : ℚ), ?_⟩
    have hnum_eq : x.num = (u ^ 2 : ℕ) := by
      have hpos : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg hnum_pos.le
      rw [← hpos, hu]
    rw [← x.num_div_den, hnum_eq, hv]
    push_cast
    ring
  · rintro ⟨r, rfl⟩
    exact sqClass_sq (fun hr => hx (by rw [hr]; norm_num))

/- ### Part 2: The `j = 1728` curve `y² = x³ + a x` and basic point formulas -/

private def curveA (a : ℤ) : WeierstrassCurve.Affine ℚ :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := (a : ℚ), a₆ := 0 }

private lemma curveA_isElliptic (a : ℤ) (ha : a ≠ 0) : (curveA a).IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by
    have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
    have hΔ : (curveA a).Δ = -64 * (a : ℚ) ^ 3 := by
      simp [curveA, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
      ring
    rw [hΔ]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 haQ)

private lemma curveA_eq {a : ℤ} {x y : ℚ} (hns : (curveA a).Nonsingular x y) :
    y ^ 2 = x ^ 3 + (a : ℚ) * x := by
  have h := hns.1
  rw [equation_iff] at h
  simp only [curveA] at h
  linarith

private lemma curveA_nonsingular {a : ℤ} (ha : a ≠ 0) {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x) : (curveA a).Nonsingular x y := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  refine ⟨?_, ?_⟩
  · rw [equation_iff]; simp only [curveA]; linarith
  · by_cases hy : y = 0
    · left
      rw [WeierstrassCurve.Affine.evalEval_polynomialX]
      simp only [curveA]
      rw [hy] at heq
      intro h0
      have hx3 : x * (x ^ 2 + (a : ℚ)) = 0 := by linarith
      rcases mul_eq_zero.mp hx3 with rfl | hx2
      · exact haQ (by linarith)
      · exact haQ (by linarith)
    · right
      rw [WeierstrassCurve.Affine.evalEval_polynomialY]
      simp only [curveA]
      intro h0
      exact hy (by linarith)

private lemma curveA_negY (a : ℤ) (x y : ℚ) : (curveA a).negY x y = -y := by
  simp [negY, curveA]

private def pointT (a : ℤ) (ha : a ≠ 0) : (curveA a).Point :=
  Point.some 0 0 (curveA_nonsingular ha (by ring))

private lemma pointT_add_self (a : ℤ) (ha : a ≠ 0) : pointT a ha + pointT a ha = 0 :=
  Point.add_self_of_Y_eq (by rw [curveA_negY]; ring)

private lemma curveA_x_eq_zero_iff {a : ℤ} {x y : ℚ} (hns : (curveA a).Nonsingular x y) :
    x = 0 → y = 0 := by
  intro hx
  have heq := curveA_eq hns
  rw [hx] at heq
  nlinarith

private lemma pointT_add_some {a : ℤ} (ha : a ≠ 0) {x y : ℚ}
    (hns : (curveA a).Nonsingular x y) (hx : x ≠ 0) :
    pointT a ha + Point.some x y hns =
      Point.some ((a : ℚ) / x) (-(a : ℚ) * y / x ^ 2)
        (curveA_nonsingular ha (by
          have heq := curveA_eq hns
          have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
          apply (mul_left_inj' hx4).mp
          have hl : (-(a : ℚ) * y / x ^ 2) ^ 2 * x ^ 4 = (a : ℚ) ^ 2 * y ^ 2 := by
            field_simp [hx]
          have hr : (((a : ℚ) / x) ^ 3 + (a : ℚ) * ((a : ℚ) / x)) * x ^ 4 =
              (a : ℚ) ^ 2 * (x ^ 3 + (a : ℚ) * x) := by
            field_simp [hx]; ring
          rw [hl, hr, heq])) := by
  have heq := curveA_eq hns
  have hxy : ¬ ((0 : ℚ) = x ∧ (0 : ℚ) = (curveA a).negY x y) := fun h => hx h.1.symm
  dsimp only [pointT]
  rw [Point.add_some hxy]
  have hslope : (curveA a).slope 0 x 0 y = y / x := by
    rw [slope_of_X_ne hx.symm]; field_simp [hx]; ring
  congr 1
  · rw [hslope]
    simp only [addX, curveA]
    have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    apply (mul_left_inj' hx2).mp
    have hl : ((y / x) ^ 2 + 0 * (y / x) - 0 - 0 - x) * x ^ 2 = y ^ 2 - x ^ 3 := by
      field_simp [hx]; ring
    have hr : (a : ℚ) / x * x ^ 2 = (a : ℚ) * x := by field_simp [hx]
    rw [hl, hr]; linarith
  · rw [hslope]
    simp only [addY, negAddY, addX]
    rw [curveA_negY]
    simp only [curveA]
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
    apply (mul_left_inj' hx3).mp
    have hl : -((y / x) * ((y / x) ^ 2 + 0 * (y / x) - 0 - 0 - x - 0) + 0) * x ^ 3 =
        -y * (y ^ 2 - x ^ 3) := by
      field_simp [hx]; ring
    have hr : -(a : ℚ) * y / x ^ 2 * x ^ 3 = -y * ((a : ℚ) * x) := by field_simp [hx]
    rw [hl, hr]; linear_combination -y * heq

private lemma curveA_collinear_prod {a : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂)
    (hx : x₁ ≠ x₂) :
    let ℓ := (y₁ - y₂) / (x₁ - x₂)
    let ν := y₁ - ℓ * x₁
    let x₃ := ℓ ^ 2 - x₁ - x₂
    x₁ * x₂ * x₃ = ν ^ 2 := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  dsimp only
  field_simp [hne]
  linear_combination (x₂ * (x₁ - x₂)) * h1 - (x₁ * (x₁ - x₂)) * h2

private lemma curveA_collinear_nu_zero {a : ℤ} {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : y₁ ^ 2 = x₁ ^ 3 + (a : ℚ) * x₁) (h2 : y₂ ^ 2 = x₂ ^ 3 + (a : ℚ) * x₂)
    (hx : x₁ ≠ x₂) (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0)
    (hν : y₁ - ((y₁ - y₂) / (x₁ - x₂)) * x₁ = 0) : x₁ * x₂ = (a : ℚ) := by
  have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hcross : x₁ * y₂ = x₂ * y₁ := by
    field_simp [hne] at hν
    linarith
  have hsq : x₁ ^ 2 * y₂ ^ 2 = x₂ ^ 2 * y₁ ^ 2 := by
    linear_combination (x₁ * y₂ + x₂ * y₁) * hcross
  rw [h1, h2] at hsq
  have hfac : x₁ * x₂ * (x₂ - x₁) * (x₁ * x₂ - (a : ℚ)) = 0 := by linarith
  have h12 : x₁ * x₂ * (x₂ - x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx1 hx2) (sub_ne_zero.mpr hx.symm)
  rcases mul_eq_zero.mp hfac with h0 | h0
  · exact absurd h0 h12
  · linarith

/- ### Part 3: The 2-descent homomorphism `α_a` and its image bound -/

private def alphaAFun (a : ℤ) : (curveA a).Point → SqClass
  | .zero => 0
  | .some x _ _ => if x = 0 then sqClass (a : ℚ) else sqClass x

private lemma alphaAFun_neg (a : ℤ) (P : (curveA a).Point) :
    alphaAFun a (-P) = alphaAFun a P := by
  cases P with
  | zero => change alphaAFun a (-0) = alphaAFun a 0; rw [neg_zero]
  | some x y hns => simp [Point.neg_some, alphaAFun]

private lemma alphaAFun_add (a : ℤ) (ha : a ≠ 0) (P Q : (curveA a).Point) :
    alphaAFun a (P + Q) = alphaAFun a P + alphaAFun a Q := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  cases P with
  | zero => change alphaAFun a (0 + Q) = 0 + alphaAFun a Q; simp
  | some x₁ y₁ h1 =>
    cases Q with
    | zero => change alphaAFun a (Point.some x₁ y₁ h1 + 0) = alphaAFun a _ + 0; simp
    | some x₂ y₂ h2 =>
      by_cases hx1 : x₁ = 0
      · have hy1 : y₁ = 0 := curveA_x_eq_zero_iff h1 hx1
        have hPeq : Point.some x₁ y₁ h1 = pointT a ha := by
          dsimp only [pointT]; congr 1
        rw [hPeq]
        by_cases hx2 : x₂ = 0
        · have hy2 : y₂ = 0 := curveA_x_eq_zero_iff h2 hx2
          have hQeq : Point.some x₂ y₂ h2 = pointT a ha := by
            dsimp only [pointT]; congr 1
          rw [hQeq, pointT_add_self]
          change (0 : SqClass) = alphaAFun a (pointT a ha) + alphaAFun a (pointT a ha)
          simp [pointT, alphaAFun, sqClass_add_self]
        · rw [pointT_add_some ha h2 hx2]
          simp only [alphaAFun, pointT, ↓reduceIte, hx2, div_eq_zero_iff, haQ, false_or]
          exact sqClass_div haQ hx2
      · by_cases hx2 : x₂ = 0
        · have hy2 : y₂ = 0 := curveA_x_eq_zero_iff h2 hx2
          have hQeq : Point.some x₂ y₂ h2 = pointT a ha := by
            dsimp only [pointT]; congr 1
          rw [add_comm (Point.some x₁ y₁ h1), hQeq, pointT_add_some ha h1 hx1, add_comm (alphaAFun a _)]
          simp only [alphaAFun, pointT, ↓reduceIte, hx1, div_eq_zero_iff, haQ, false_or]
          exact sqClass_div haQ hx1
        · by_cases hxeq : x₁ = x₂
          · subst hxeq
            by_cases hyneg : y₁ = (curveA a).negY x₁ y₂
            · rw [Point.add_of_Y_eq rfl hyneg]
              simp only [alphaAFun, hx1, ↓reduceIte, sqClass_add_self]
            · have hy12 : y₁ = y₂ := by
                have e1 := curveA_eq h1
                have e2 := curveA_eq h2
                have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linarith
                rcases mul_eq_zero.mp hsq with h | h
                · linarith
                · exfalso; apply hyneg; rw [curveA_negY]; linarith
              subst hy12
              have hyne : y₁ ≠ 0 := by
                intro h0; apply hyneg; rw [curveA_negY, h0]; ring
              have h2P := Point.add_self_of_Y_ne (h₁ := h1) hyneg
              rw [h2P]
              have hx3 : (curveA a).addX x₁ x₁ ((curveA a).slope x₁ x₁ y₁ y₁) =
                  ((x₁ ^ 2 - (a : ℚ)) / (2 * y₁)) ^ 2 := by
                have hslope : (curveA a).slope x₁ x₁ y₁ y₁ = (3 * x₁ ^ 2 + (a : ℚ)) / (2 * y₁) := by
                  rw [slope_of_Y_ne rfl hyneg, curveA_negY]; simp only [curveA]; ring
                rw [hslope]
                simp only [addX, curveA]
                have e1 := curveA_eq h1
                have h4y2 : (4 * y₁ ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hyne)
                apply (mul_left_inj' h4y2).mp
                have hl : (((3 * x₁ ^ 2 + (a : ℚ)) / (2 * y₁)) ^ 2 +
                    0 * ((3 * x₁ ^ 2 + (a : ℚ)) / (2 * y₁)) - 0 - x₁ - x₁) *
                    (4 * y₁ ^ 2) = (3 * x₁ ^ 2 + (a : ℚ)) ^ 2 - 8 * x₁ * y₁ ^ 2 := by
                  field_simp [hyne]; ring
                have hr : ((x₁ ^ 2 - (a : ℚ)) / (2 * y₁)) ^ 2 * (4 * y₁ ^ 2) = (x₁ ^ 2 - (a : ℚ)) ^ 2 := by
                  field_simp [hyne]; ring
                rw [hl, hr]; linear_combination -8 * x₁ * e1
              simp only [alphaAFun, hx1, ↓reduceIte, sqClass_add_self, hx3]
              by_cases hxa : x₁ ^ 2 - (a : ℚ) = 0
              · have ha_eq : (a : ℚ) = x₁ ^ 2 := by linarith
                have h0 : ((x₁ ^ 2 - (a : ℚ)) / (2 * y₁)) ^ 2 = 0 := by rw [hxa]; ring
                rw [if_pos h0, ha_eq, sqClass_sq hx1]
              · have hne0 : ((x₁ ^ 2 - (a : ℚ)) / (2 * y₁)) ^ 2 ≠ 0 :=
                  pow_ne_zero 2 (div_ne_zero hxa (mul_ne_zero (by norm_num) hyne))
                rw [if_neg hne0, sqClass_sq (div_ne_zero hxa (mul_ne_zero (by norm_num) hyne))]
          · have hxy : ¬ (x₁ = x₂ ∧ y₁ = (curveA a).negY x₂ y₂) := fun h => hxeq h.1
            rw [Point.add_some hxy]
            set ℓ := (y₁ - y₂) / (x₁ - x₂)
            set ν := y₁ - ℓ * x₁
            set x₃ := ℓ ^ 2 - x₁ - x₂
            have hx3_def : (curveA a).addX x₁ x₂ ((curveA a).slope x₁ x₂ y₁ y₂) = x₃ := by
              simp only [addX, slope_of_X_ne hxeq, curveA, x₃, ℓ]; ring
            have hprod : x₁ * x₂ * x₃ = ν ^ 2 :=
              curveA_collinear_prod (curveA_eq h1) (curveA_eq h2) hxeq
            simp only [alphaAFun, hx1, hx2, ↓reduceIte, hx3_def]
            by_cases hx3 : x₃ = 0
            · rw [if_pos hx3]
              rw [hx3, mul_zero] at hprod
              have hν0 : ν = 0 := eq_zero_of_pow_eq_zero hprod.symm
              have hmul_a : x₁ * x₂ = (a : ℚ) :=
                curveA_collinear_nu_zero (curveA_eq h1) (curveA_eq h2) hxeq hx1 hx2 hν0
              rw [← hmul_a, sqClass_mul hx1 hx2]
            · rw [if_neg hx3]
              have hν_ne : ν ≠ 0 := by
                intro h0
                rw [h0, zero_pow (by norm_num)] at hprod
                exact mul_ne_zero (mul_ne_zero hx1 hx2) hx3 hprod
              have h123 : sqClass x₁ + sqClass x₂ + sqClass x₃ = 0 := by
                rw [← sqClass_mul hx1 hx2, ← sqClass_mul (mul_ne_zero hx1 hx2) hx3, hprod,
                    sqClass_sq hν_ne]
              calc sqClass x₃ = (sqClass x₁ + sqClass x₂ + sqClass x₃) + (sqClass x₁ + sqClass x₂) := by
                    have h1s := sqClass_add_self (sqClass x₁)
                    have h2s := sqClass_add_self (sqClass x₂)
                    calc sqClass x₃ = 0 + 0 + sqClass x₃ := by abel
                      _ = (sqClass x₁ + sqClass x₁) + (sqClass x₂ + sqClass x₂) + sqClass x₃ := by rw [h1s, h2s]
                      _ = (sqClass x₁ + sqClass x₂ + sqClass x₃) + (sqClass x₁ + sqClass x₂) := by abel
                _ = sqClass x₁ + sqClass x₂ := by rw [h123, zero_add]

private def alphaA (a : ℤ) (ha : a ≠ 0) : (curveA a).Point →+ SqClass where
  toFun := alphaAFun a
  map_zero' := rfl
  map_add' := alphaAFun_add a ha

private lemma curveA_den_cube_eq_sq {a : ℤ} {x y : ℚ} (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x) :
    ∃ e : ℕ, 0 < e ∧ x.den = e ^ 2 ∧ y.den = e ^ 3 ∧
      y.num ^ 2 = x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2) := by
  have hx_den : x.den ≠ 0 := x.den_ne_zero
  have hy_den : y.den ≠ 0 := y.den_ne_zero
  have hint : y.num ^ 2 * (x.den : ℤ) ^ 3 =
      (y.den : ℤ) ^ 2 * (x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2)) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hx := x.num_div_den.symm
    have hy := y.num_div_den.symm
    rw [hx, hy] at heq
    have hxd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hx_den
    have hyd : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hy_den
    field_simp [hxd, hyd] at heq
    linarith
  have hnat : y.num.natAbs ^ 2 * x.den ^ 3 =
      y.den ^ 2 * (x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2)).natAbs := by
    have := congrArg Int.natAbs hint
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
  have hcop_y : Nat.Coprime (y.num.natAbs ^ 2) (y.den ^ 2) := y.reduced.pow 2 2
  have hdvd1 : y.den ^ 2 ∣ x.den ^ 3 :=
    hcop_y.symm.dvd_of_dvd_mul_left ⟨(x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2)).natAbs, hnat⟩
  have hcop_x : Nat.Coprime (x.den ^ 3) (x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2)).natAbs := by
    refine Nat.Coprime.pow_left 3 ?_
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_x : p ∣ x.den := hdvd.trans (Nat.gcd_dvd_left _ _)
    have hp_m : p ∣ (x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2)).natAbs :=
      hdvd.trans (Nat.gcd_dvd_right _ _)
    rw [Int.natAbs_mul] at hp_m
    have hp_num : p ∣ x.num.natAbs := by
      rcases hp.dvd_mul.mp hp_m with h | h
      · exact h
      · have hpZ : (p : ℤ) ∣ x.num ^ 2 + a * (x.den : ℤ) ^ 2 := Int.ofNat_dvd_left.mpr h
        have hp_dZ : (p : ℤ) ∣ (x.den : ℤ) := Int.ofNat_dvd.mpr hp_x
        have hp_num2 : (p : ℤ) ∣ x.num ^ 2 := by
          have : x.num ^ 2 = (x.num ^ 2 + a * (x.den : ℤ) ^ 2) - a * (x.den : ℤ) ^ 2 := by ring
          rw [this]
          exact dvd_sub hpZ (dvd_mul_of_dvd_right (dvd_pow hp_dZ (by norm_num)) a)
        exact hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hp_num2)
    have h1 := Nat.dvd_gcd hp_num hp_x
    rw [x.reduced.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  have hdvd2 : x.den ^ 3 ∣ y.den ^ 2 :=
    hcop_x.dvd_of_dvd_mul_right ⟨y.num.natAbs ^ 2, by linarith⟩
  have hdeq : x.den ^ 3 = y.den ^ 2 := Nat.dvd_antisymm hdvd2 hdvd1
  have hfac_eq : ∀ p : ℕ, 3 * x.den.factorization p = 2 * y.den.factorization p := by
    intro p
    have h := congrArg (fun n : ℕ => n.factorization p) hdeq
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨e, he_sq⟩ := exists_sq_of_even_factorization x.den hx_den (fun p => by
    have := hfac_eq p
    exact even_iff_two_dvd.mpr ⟨y.den.factorization p - x.den.factorization p, by omega⟩)
  have he_pos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with rfl | hp
    · simp [hx_den] at he_sq
    · exact hp
  have hy_cube : y.den = e ^ 3 := by
    have hsq : y.den ^ 2 = (e ^ 3) ^ 2 := by
      rw [← hdeq, he_sq]; ring
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq
  have hnum_eq : y.num ^ 2 = x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2) := by
    have hdeqZ : (x.den : ℤ) ^ 3 = (y.den : ℤ) ^ 2 := by exact_mod_cast hdeq
    rw [hdeqZ] at hint
    have hposZ : (y.den : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hy_den)
    exact mul_left_cancel₀ hposZ (by linarith)
  exact ⟨e, he_pos, he_sq, hy_cube, hnum_eq⟩

private lemma alphaA_support {a : ℤ} (ha : a ≠ 0) (P : (curveA a).Point) (p : ℕ)
    (hp : p ∉ a.natAbs.primeFactors) : (alphaA a ha P).2 p = 0 := by
  cases P with
  | zero => rfl
  | some x y hns =>
    change (alphaAFun a (Point.some x y hns)).2 p = 0
    simp only [alphaAFun]
    by_cases hx : x = 0
    · rw [if_pos hx]
      have ha_div : (a : ℚ) = (a : ℚ) / ((1 : ℕ) : ℚ) := by simp
      rw [ha_div, sqClass_of_div a 1 ha one_ne_zero]
      change ((a.natAbs.factorization p : ZMod 2) + ((1 : ℕ).factorization p : ZMod 2)) = 0
      have h0 : a.natAbs.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        by_cases hpr : p.Prime
        · right; left; intro hdvd
          exact hp (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, Int.natAbs_ne_zero.mpr ha⟩)
        · left; exact hpr
      simp [h0]
    · rw [if_neg hx]
      change ((x.num.natAbs.factorization p : ZMod 2) + (x.den.factorization p : ZMod 2)) = 0
      obtain ⟨e, _, hx_sq, _, hnum_eq⟩ := curveA_den_cube_eq_sq (curveA_eq hns)
      have hden_even : (x.den.factorization p : ZMod 2) = 0 := by
        rw [hx_sq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.cast_mul]
        have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      have hnum_even : (x.num.natAbs.factorization p : ZMod 2) = 0 := by
        by_cases hpr : p.Prime
        · by_cases hdvd : p ∣ x.num.natAbs
          · have hndvd_a : ¬ (p ∣ a.natAbs) := fun hd =>
              hp (Nat.mem_primeFactors.mpr ⟨hpr, hd, Int.natAbs_ne_zero.mpr ha⟩)
            have hndvd_den : ¬ (p ∣ x.den) := fun hd =>
              hpr.not_dvd_one (by rw [← x.reduced.gcd_eq_one]; exact Nat.dvd_gcd hdvd hd)
            have hndvd_fac : ¬ (p ∣ (x.num ^ 2 + a * (x.den : ℤ) ^ 2).natAbs) := by
              intro h
              have hpZ : (p : ℤ) ∣ x.num ^ 2 + a * (x.den : ℤ) ^ 2 := Int.ofNat_dvd_left.mpr h
              have hp_numZ : (p : ℤ) ∣ x.num := Int.ofNat_dvd_left.mpr hdvd
              have hp_ad : (p : ℤ) ∣ a * (x.den : ℤ) ^ 2 := by
                have : a * (x.den : ℤ) ^ 2 = (x.num ^ 2 + a * (x.den : ℤ) ^ 2) - x.num ^ 2 := by ring
                rw [this]; exact dvd_sub hpZ (dvd_pow hp_numZ (by norm_num))
              have hp_adN : p ∣ a.natAbs * x.den ^ 2 := by
                simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hp_ad
              rcases hpr.dvd_mul.mp hp_adN with h1 | h2
              · exact hndvd_a h1
              · exact hndvd_den (hpr.dvd_of_dvd_pow h2)
            have hfac_zero : (x.num ^ 2 + a * (x.den : ℤ) ^ 2).natAbs.factorization p = 0 :=
              Nat.factorization_eq_zero_of_not_dvd hndvd_fac
            have hprodN : y.num.natAbs ^ 2 = x.num.natAbs * (x.num ^ 2 + a * (x.den : ℤ) ^ 2).natAbs := by
              have := congrArg Int.natAbs hnum_eq
              simpa [Int.natAbs_pow, Int.natAbs_mul] using this
            have hxnum_ne : x.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx)
            have hother_ne : (x.num ^ 2 + a * (x.den : ℤ) ^ 2).natAbs ≠ 0 := by
              intro h0
              have h0' : x.num ^ 2 + a * (x.den : ℤ) ^ 2 = 0 := Int.natAbs_eq_zero.mp h0
              exact hndvd_fac (by rw [h0]; exact dvd_zero p)
            have hfac_prod := congrArg (fun n : ℕ => n.factorization p) hprodN
            rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                Nat.factorization_mul hxnum_ne hother_ne, Finsupp.add_apply, hfac_zero, add_zero] at hfac_prod
            rw [← hfac_prod, Nat.cast_mul]
            have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
            rw [h2, zero_mul]
          · simp [Nat.factorization_eq_zero_of_not_dvd hdvd]
        · simp [Nat.factorization_eq_zero_of_not_prime _ hpr]
      rw [hnum_even, hden_even, add_zero]

private lemma card_range_alphaA_le (a : ℤ) (ha : a ≠ 0) :
    Nat.card (alphaA a ha).range ≤ 2 ^ (a.natAbs.primeFactors.card + 1) := by
  classical
  let T := ZMod 2 × (a.natAbs.primeFactors → ZMod 2)
  let proj : (alphaA a ha).range → T := fun c => (c.1.1, fun p => c.1.2 p.1)
  have hinj : Function.Injective proj := by
    intro c₁ c₂ hEq
    dsimp only [proj] at hEq
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hEq
    apply Subtype.ext
    obtain ⟨P₁, hP₁⟩ := c₁.2
    obtain ⟨P₂, hP₂⟩ := c₂.2
    ext
    · exact hfst
    · rename_i p
      by_cases hp : p ∈ a.natAbs.primeFactors
      · exact congrFun hsnd ⟨p, hp⟩
      · rw [← hP₁, ← hP₂, alphaA_support ha P₁ p hp, alphaA_support ha P₂ p hp]
  have hle := Nat.card_le_card_of_injective proj hinj
  have hcardT : Nat.card T = 2 ^ (a.natAbs.primeFactors.card + 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
        Fintype.card_coe, pow_succ, mul_comm]
  rw [hcardT] at hle
  exact hle

/- ### Part 4: Explicit 2-isogeny `φ_a`, dual `φ̂_a`, and weak Mordell–Weil -/

private lemma phiAFun_nonsingular (a : ℤ) (ha : a ≠ 0) {x y : ℚ}
    (hns : (curveA a).Nonsingular x y) (hx : x ≠ 0) :
    (curveA (-4 * a)).Nonsingular (y ^ 2 / x ^ 2) (y * (x ^ 2 - (a : ℚ)) / x ^ 2) :=
  curveA_nonsingular (mul_ne_zero (by norm_num) ha) (by
    have heq := curveA_eq hns
    have hX : y ^ 2 / x ^ 2 = x + (a : ℚ) / x := by
      field_simp [hx]; linear_combination heq
    push_cast
    rw [hX]
    have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
    apply (mul_left_inj' hx4).mp
    have hl : (y * (x ^ 2 - (a : ℚ)) / x ^ 2) ^ 2 * x ^ 4 = y ^ 2 * (x ^ 2 - (a : ℚ)) ^ 2 := by
      field_simp [hx]
    have hr : ((x + (a : ℚ) / x) ^ 3 + -4 * (a : ℚ) * (x + (a : ℚ) / x)) * x ^ 4 =
        (x ^ 3 + (a : ℚ) * x) * (x ^ 2 - (a : ℚ)) ^ 2 := by
      field_simp [hx]; ring
    rw [hl, hr, heq])

private def phiAFun (a : ℤ) (ha : a ≠ 0) : (curveA a).Point → (curveA (-4 * a)).Point
  | .zero => 0
  | .some x y hns =>
    if hx : x = 0 then 0
    else
      Point.some (y ^ 2 / x ^ 2) (y * (x ^ 2 - (a : ℚ)) / x ^ 2)
        (phiAFun_nonsingular a ha hns hx)

private lemma phiAFun_some_ne (a : ℤ) (ha : a ≠ 0) {x y : ℚ}
    (hns : (curveA a).Nonsingular x y) (hx : x ≠ 0) :
    phiAFun a ha (Point.some x y hns) =
      Point.some (y ^ 2 / x ^ 2) (y * (x ^ 2 - (a : ℚ)) / x ^ 2)
        (phiAFun_nonsingular a ha hns hx) := by
  simp only [phiAFun, hx, ↓reduceDIte]

private lemma phiAFun_neg (a : ℤ) (ha : a ≠ 0) (P : (curveA a).Point) :
    phiAFun a ha (-P) = -phiAFun a ha P := by
  cases P with
  | zero => change phiAFun a ha (-0) = -phiAFun a ha 0; simp [phiAFun]
  | some x y hns =>
    by_cases hx : x = 0
    · simp [Point.neg_some, phiAFun, hx]
    · rw [Point.neg_some, phiAFun_some_ne a ha _ hx, phiAFun_some_ne a ha hns hx, Point.neg_some]
      congr 1
      · rw [curveA_negY]; ring
      · rw [curveA_negY, curveA_negY]; ring

private lemma phiAFun_add_T (a : ℤ) (ha : a ≠ 0) (P : (curveA a).Point) :
    phiAFun a ha (pointT a ha + P) = phiAFun a ha P := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  cases P with
  | zero => change phiAFun a ha (pointT a ha + 0) = phiAFun a ha 0; rw [add_zero]; simp [phiAFun, pointT]
  | some x y hns =>
    by_cases hx : x = 0
    · have hy : y = 0 := curveA_x_eq_zero_iff hns hx
      have hP : Point.some x y hns = pointT a ha := by dsimp only [pointT]; congr 1
      rw [hP, pointT_add_self]
      simp [phiAFun, pointT]
    · rw [pointT_add_some ha hns hx]
      have hax : (a : ℚ) / x ≠ 0 := div_ne_zero haQ hx
      simp only [phiAFun, hax, hx, ↓reduceDIte]
      congr 1
      · field_simp [haQ, hx]
      · field_simp [haQ, hx]; ring

private lemma phiA_line_eq {a : ℤ} {x y ℓ ν : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x) (hline : y = ℓ * x + ν)
    (hx : x ≠ 0) (hν : ν ≠ 0) :
    let X := y ^ 2 / x ^ 2
    let Y := y * (x ^ 2 - (a : ℚ)) / x ^ 2
    let L := ℓ - (a : ℚ) / ν
    let N := ν + (a : ℚ) * ℓ ^ 2 / ν
    Y = L * X + N := by
  have hX : y ^ 2 / x ^ 2 = x + (a : ℚ) / x := by
    field_simp [hx]; linear_combination heq
  dsimp only
  rw [hX, hline]
  rw [hline] at heq
  have hden : ν * x ^ 2 ≠ 0 := mul_ne_zero hν (pow_ne_zero 2 hx)
  apply (mul_left_inj' hden).mp
  have hl : ((ℓ * x + ν) * (x ^ 2 - (a : ℚ)) / x ^ 2) * (ν * x ^ 2) =
      ν * (ℓ * x + ν) * (x ^ 2 - (a : ℚ)) := by
    field_simp [hx, hν]
  have hr : ((ℓ - (a : ℚ) / ν) * (x + (a : ℚ) / x) + (ν + (a : ℚ) * ℓ ^ 2 / ν)) * (ν * x ^ 2) =
      (ℓ * ν - (a : ℚ)) * (x ^ 2 + (a : ℚ)) * x + (ν ^ 2 + (a : ℚ) * ℓ ^ 2) * x ^ 2 := by
    field_simp [hx, hν]
  rw [hl, hr]
  linear_combination -(a : ℚ) * heq

private lemma phiAFun_add_self (a : ℤ) (ha : a ≠ 0) (P : (curveA a).Point) :
    phiAFun a ha (P + P) = phiAFun a ha P + phiAFun a ha P := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  cases P with
  | zero => change phiAFun a ha (0 + 0) = phiAFun a ha 0 + phiAFun a ha 0; simp [phiAFun]
  | some x y hns =>
    by_cases hx : x = 0
    · have hy : y = 0 := curveA_x_eq_zero_iff hns hx
      have hP : Point.some x y hns = pointT a ha := by dsimp only [pointT]; congr 1
      rw [hP, pointT_add_self]; simp [phiAFun, pointT]
    · by_cases hy : y = 0
      · have h2P : Point.some x y hns + Point.some x y hns = 0 :=
          Point.add_self_of_Y_eq (by rw [curveA_negY, hy]; ring)
        rw [h2P]
        simp only [phiAFun, hx, ↓reduceDIte, hy, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul]
        exact (Point.add_self_of_Y_eq (by rw [curveA_negY]; ring)).symm
      · have hyneg : y ≠ (curveA a).negY x y := by rw [curveA_negY]; intro h; exact hy (by linarith)
        have heq := curveA_eq hns
        set ℓ := (3 * x ^ 2 + (a : ℚ)) / (2 * y)
        set ν := y - ℓ * x
        have hν_eq : ν = -x * (x ^ 2 - (a : ℚ)) / (2 * y) := by
          dsimp only [ν, ℓ]; field_simp [hy]; linear_combination 2 * heq
        have h2P := Point.add_self_of_Y_ne (h₁ := hns) hyneg
        have hslope : (curveA a).slope x x y y = ℓ := by
          rw [slope_of_Y_ne rfl hyneg, curveA_negY]; simp only [curveA, ℓ]; ring
        set x₃ := (curveA a).addX x x ℓ
        set y₃ := (curveA a).addY x x y ℓ
        have hx3_eq : x₃ = (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) := by
          dsimp only [x₃, addX, ℓ]; simp only [curveA]
          have h4y : (4 * y ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
          apply (mul_left_inj' h4y).mp
          have hl : (((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) -
              0 - x - x) * (4 * y ^ 2) = (3 * x ^ 2 + (a : ℚ)) ^ 2 - 8 * x * y ^ 2 := by
            field_simp [hy]; ring
          have hr : (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) * (4 * y ^ 2) = (x ^ 2 - (a : ℚ)) ^ 2 := by
            field_simp [hy]
          rw [hl, hr]; linear_combination -8 * x * heq
        have hy3_eq : y₃ = -(ℓ * x₃ + ν) := by
          dsimp only [y₃, addY, negAddY, ν]; rw [curveA_negY]; ring
        have hns3 : (curveA a).Nonsingular x₃ y₃ := by
          have h := nonsingular_add hns hns (fun hxy => hyneg hxy.2)
          rwa [hslope] at h
        have h2P_eq : Point.some x y hns + Point.some x y hns = Point.some x₃ y₃ hns3 := by
          rw [h2P]; congr 1 <;> rw [hslope]
        by_cases hxa : x ^ 2 - (a : ℚ) = 0
        · have hx3_0 : x₃ = 0 := by rw [hx3_eq, hxa]; ring
          rw [h2P_eq, phiAFun_some_ne a ha hns hx]
          have hphi3 : phiAFun a ha (Point.some x₃ y₃ hns3) = 0 := by simp [phiAFun, hx3_0]
          rw [hphi3]
          have hY0 : y * (x ^ 2 - (a : ℚ)) / x ^ 2 = 0 := by rw [hxa]; ring
          exact (Point.add_self_of_Y_eq (by rw [curveA_negY, hY0]; ring)).symm
        · have hν_ne : ν ≠ 0 := by
            rw [hν_eq]
            exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hx) hxa) (mul_ne_zero (by norm_num) hy)
          have hx3_ne : x₃ ≠ 0 := by
            rw [hx3_eq]
            exact div_ne_zero (pow_ne_zero 2 hxa) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy))
          set X := y ^ 2 / x ^ 2
          set Y := y * (x ^ 2 - (a : ℚ)) / x ^ 2
          have hY_ne : Y ≠ 0 := div_ne_zero (mul_ne_zero hy hxa) (pow_ne_zero 2 hx)
          have hYneg : Y ≠ (curveA (-4 * a)).negY X Y := by
            rw [curveA_negY]; intro h; exact hY_ne (by linarith)
          rw [h2P_eq, phiAFun_some_ne a ha hns3 hx3_ne, phiAFun_some_ne a ha hns hx]
          rw [Point.add_self_of_Y_ne hYneg]
          set L := ℓ - (a : ℚ) / ν
          have hL_slope : (curveA (-4 * a)).slope X X Y Y = L := by
            rw [slope_of_Y_ne rfl hYneg, curveA_negY]
            have hX_eq : X = x + (a : ℚ) / x := by
              dsimp only [X]; field_simp [hx]; linear_combination heq
            simp only [curveA, L, ℓ, hν_eq]
            rw [hX_eq]
            dsimp only [Y]
            push_cast
            have hden : 2 * x ^ 2 * y * (x ^ 2 - (a : ℚ)) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) hy) hxa
            apply (mul_left_inj' hden).mp
            have hl : ((3 * (x + (a : ℚ) / x) ^ 2 + 2 * 0 * (x + (a : ℚ) / x) + -4 * (a : ℚ) -
                0 * (y * (x ^ 2 - (a : ℚ)) / x ^ 2)) /
                (y * (x ^ 2 - (a : ℚ)) / x ^ 2 - -(y * (x ^ 2 - (a : ℚ)) / x ^ 2))) *
                (2 * x ^ 2 * y * (x ^ 2 - (a : ℚ))) =
                x ^ 2 * (3 * x ^ 4 + 2 * (a : ℚ) * x ^ 2 + 3 * (a : ℚ) ^ 2) := by
              field_simp [hx, hy, hxa]; ring
            have hr : ((3 * x ^ 2 + (a : ℚ)) / (2 * y) - (a : ℚ) / (-x * (x ^ 2 - (a : ℚ)) / (2 * y))) *
                (2 * x ^ 2 * y * (x ^ 2 - (a : ℚ))) =
                x ^ 2 * ((3 * x ^ 2 + (a : ℚ)) * (x ^ 2 - (a : ℚ))) + 4 * (a : ℚ) * x * y ^ 2 := by
              field_simp [hx, hy, hxa]; ring
            rw [hl, hr]; linear_combination -4 * (a : ℚ) * x * heq
          have hX3 : (curveA (-4 * a)).addX X X L = y₃ ^ 2 / x₃ ^ 2 := by
            have heq3 : y₃ ^ 2 = x₃ ^ 3 + (a : ℚ) * x₃ := curveA_eq hns3
            have hprod : x ^ 2 * x₃ = ν ^ 2 := by
              rw [hx3_eq, hν_eq]; field_simp [hy]; ring
            have hsum : 2 * x + x₃ = ℓ ^ 2 := by
              dsimp only [x₃, addX]; simp only [curveA]; ring
            have hX_eq : X = x + (a : ℚ) / x := by
              dsimp only [X]; field_simp [hx]; linear_combination heq
            have hX3_eq : y₃ ^ 2 / x₃ ^ 2 = x₃ + (a : ℚ) / x₃ := by
              field_simp [hx3_ne]; linear_combination heq3
            have hvieta : x ^ 2 + 2 * x * x₃ = (a : ℚ) - 2 * ℓ * ν := by
              have h4y : (4 * y ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
              apply (mul_left_inj' h4y).mp
              rw [hν_eq, hx3_eq]
              dsimp only [ℓ]
              have hl : (x ^ 2 + 2 * x * ((x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2))) * (4 * y ^ 2) =
                  4 * x ^ 2 * y ^ 2 + 2 * x * (x ^ 2 - (a : ℚ)) ^ 2 := by
                field_simp [hy]
              have hr : ((a : ℚ) - 2 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) * (-x * (x ^ 2 - (a : ℚ)) / (2 * y))) *
                  (4 * y ^ 2) =
                  4 * (a : ℚ) * y ^ 2 + 2 * x * (3 * x ^ 2 + (a : ℚ)) * (x ^ 2 - (a : ℚ)) := by
                field_simp [hy]; ring
              rw [hl, hr]
              linear_combination 4 * (x ^ 2 - (a : ℚ)) * heq
            have hinv : 2 / x + 1 / x₃ = ((a : ℚ) - 2 * ℓ * ν) / ν ^ 2 := by
              have hden : x ^ 2 * x₃ * ν ^ 2 ≠ 0 :=
                mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx) hx3_ne) (pow_ne_zero 2 hν_ne)
              apply (mul_left_inj' hden).mp
              have hl : (2 / x + 1 / x₃) * (x ^ 2 * x₃ * ν ^ 2) = (x ^ 2 + 2 * x * x₃) * ν ^ 2 := by
                field_simp [hx, hx3_ne]; ring
              have hr : (((a : ℚ) - 2 * ℓ * ν) / ν ^ 2) * (x ^ 2 * x₃ * ν ^ 2) =
                  ((a : ℚ) - 2 * ℓ * ν) * (x ^ 2 * x₃) := by
                field_simp [hν_ne]
              rw [hl, hr, hvieta, hprod]
            have h2X : 2 * X + (x₃ + (a : ℚ) / x₃) = (2 * x + x₃) + (a : ℚ) * (2 / x + 1 / x₃) := by
              rw [hX_eq]; ring
            have hL2 : L ^ 2 = ℓ ^ 2 + (a : ℚ) * (((a : ℚ) - 2 * ℓ * ν) / ν ^ 2) := by
              dsimp only [L]; field_simp [hν_ne]; ring
            have hfinal : L ^ 2 = 2 * X + (x₃ + (a : ℚ) / x₃) := by
              rw [hL2, ← hinv, ← hsum, ← h2X]
            simp only [addX, curveA]
            rw [hX3_eq]
            linarith [hfinal]
          congr 1
          · rw [hL_slope]; exact hX3.symm
          · rw [hL_slope]
            have hline1 : y = ℓ * x + ν := by dsimp only [ν]; ring
            have hline3 : -y₃ = ℓ * x₃ + ν := by rw [hy3_eq]; ring
            have heq3 : (-y₃) ^ 2 = x₃ ^ 3 + (a : ℚ) * x₃ := by
              linarith [curveA_eq hns3]
            have hY1 := phiA_line_eq heq hline1 hx hν_ne
            have hY3 := phiA_line_eq heq3 hline3 hx3_ne hν_ne
            simp only [addY, negAddY, curveA_negY]
            rw [hX3]
            dsimp only [X, Y, L] at hY1 hY3 ⊢
            have hneg_sq : (-y₃) ^ 2 / x₃ ^ 2 = y₃ ^ 2 / x₃ ^ 2 := by ring
            rw [hneg_sq, neg_mul, neg_div] at hY3
            rw [mul_sub (ℓ - (a : ℚ) / ν)]
            linarith

private lemma phiAFun_add_generic (a : ℤ) (ha : a ≠ 0) {x₁ y₁ x₂ y₂ : ℚ}
    (h1 : (curveA a).Nonsingular x₁ y₁) (h2 : (curveA a).Nonsingular x₂ y₂)
    (hx1 : x₁ ≠ 0) (hx2 : x₂ ≠ 0) (hxeq : x₁ ≠ x₂) (hprod_a : x₁ * x₂ ≠ (a : ℚ)) :
    phiAFun a ha (Point.some x₁ y₁ h1 + Point.some x₂ y₂ h2) =
      phiAFun a ha (Point.some x₁ y₁ h1) + phiAFun a ha (Point.some x₂ y₂ h2) := by
  have hxy : ¬ (x₁ = x₂ ∧ y₁ = (curveA a).negY x₂ y₂) := fun h => hxeq h.1
  have heq1 := curveA_eq h1
  have heq2 := curveA_eq h2
  set ℓ := (y₁ - y₂) / (x₁ - x₂)
  set ν := y₁ - ℓ * x₁
  set x₃ := ℓ ^ 2 - x₁ - x₂
  set y₃ := -(ℓ * x₃ + ν)
  have hslope : (curveA a).slope x₁ x₂ y₁ y₂ = ℓ := slope_of_X_ne hxeq
  have hx3_def : (curveA a).addX x₁ x₂ ℓ = x₃ := by simp only [addX, curveA, x₃]; ring
  have hy3_def : (curveA a).addY x₁ x₂ y₁ ℓ = y₃ := by
    simp only [addY, negAddY, curveA_negY, hx3_def, y₃, ν]; ring
  have hν_ne : ν ≠ 0 := fun hν =>
    hprod_a (curveA_collinear_nu_zero heq1 heq2 hxeq hx1 hx2 hν)
  have hprod : x₁ * x₂ * x₃ = ν ^ 2 := curveA_collinear_prod heq1 heq2 hxeq
  have hx3_ne : x₃ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod; exact hν_ne (eq_zero_of_pow_eq_zero hprod.symm)
  set X₁ := y₁ ^ 2 / x₁ ^ 2
  set Y₁ := y₁ * (x₁ ^ 2 - (a : ℚ)) / x₁ ^ 2
  set X₂ := y₂ ^ 2 / x₂ ^ 2
  set Y₂ := y₂ * (x₂ ^ 2 - (a : ℚ)) / x₂ ^ 2
  have hX1_eq : X₁ = x₁ + (a : ℚ) / x₁ := by
    dsimp only [X₁]; field_simp [hx1]; linear_combination heq1
  have hX2_eq : X₂ = x₂ + (a : ℚ) / x₂ := by
    dsimp only [X₂]; field_simp [hx2]; linear_combination heq2
  have hX_ne : X₁ ≠ X₂ := by
    intro hX
    rw [hX1_eq, hX2_eq] at hX
    have h0 : (x₁ - x₂) * (x₁ * x₂ - (a : ℚ)) = 0 := by
      field_simp [hx1, hx2] at hX; linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact hxeq (sub_eq_zero.mp h)
    · exact hprod_a (sub_eq_zero.mp h)
  have hXY : ¬ (X₁ = X₂ ∧ Y₁ = (curveA (-4 * a)).negY X₂ Y₂) := fun h => hX_ne h.1
  have hns3 : (curveA a).Nonsingular x₃ y₃ := by
    have h := nonsingular_add h1 h2 hxy
    rwa [hslope, hx3_def, hy3_def] at h
  have hadd_eq : Point.some x₁ y₁ h1 + Point.some x₂ y₂ h2 = Point.some x₃ y₃ hns3 := by
    rw [Point.add_some hxy]
    congr 1
    · rw [hslope, hx3_def]
    · rw [hslope, hy3_def]
  rw [hadd_eq, phiAFun_some_ne a ha hns3 hx3_ne, phiAFun_some_ne a ha h1 hx1, phiAFun_some_ne a ha h2 hx2]
  rw [Point.add_some hXY]
  set L := ℓ - (a : ℚ) / ν
  have hline1 : y₁ = ℓ * x₁ + ν := by dsimp only [ν]; ring
  have hline2 : y₂ = ℓ * x₂ + ν := by
    dsimp only [ν, ℓ]; field_simp [sub_ne_zero.mpr hxeq]; ring
  have hY1_line := phiA_line_eq heq1 hline1 hx1 hν_ne
  have hY2_line := phiA_line_eq heq2 hline2 hx2 hν_ne
  have hL_slope : (curveA (-4 * a)).slope X₁ X₂ Y₁ Y₂ = L := by
    rw [slope_of_X_ne hX_ne]
    have hdiff : Y₁ - Y₂ = L * (X₁ - X₂) := by
      dsimp only [X₁, Y₁, X₂, Y₂, L] at hY1_line hY2_line ⊢; linarith
    rw [hdiff, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hX_ne)]
  have heq3 : y₃ ^ 2 = x₃ ^ 3 + (a : ℚ) * x₃ := curveA_eq hns3
  have hX3 : (curveA (-4 * a)).addX X₁ X₂ L = y₃ ^ 2 / x₃ ^ 2 := by
    have hX3_eq : y₃ ^ 2 / x₃ ^ 2 = x₃ + (a : ℚ) / x₃ := by
      field_simp [hx3_ne]; linear_combination heq3
    have hsum : x₁ + x₂ + x₃ = ℓ ^ 2 := by dsimp only [x₃]; ring
    have hvieta : x₁ * x₂ + x₂ * x₃ + x₃ * x₁ = (a : ℚ) - 2 * ℓ * ν := by
      have h1' : x₁ ^ 3 - ℓ ^ 2 * x₁ ^ 2 + ((a : ℚ) - 2 * ℓ * ν) * x₁ - ν ^ 2 = 0 := by
        linear_combination -heq1 + (y₁ + ℓ * x₁ + ν) * hline1
      have h2' : x₂ ^ 3 - ℓ ^ 2 * x₂ ^ 2 + ((a : ℚ) - 2 * ℓ * ν) * x₂ - ν ^ 2 = 0 := by
        linear_combination -heq2 + (y₂ + ℓ * x₂ + ν) * hline2
      have hdiff : (x₁ - x₂) * ((x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) - ℓ ^ 2 * (x₁ + x₂) +
          ((a : ℚ) - 2 * ℓ * ν)) = 0 := by linarith
      have hq := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hxeq)
      dsimp only [x₃]; linarith
    have hinv : 1 / x₁ + 1 / x₂ + 1 / x₃ = ((a : ℚ) - 2 * ℓ * ν) / ν ^ 2 := by
      have hden : x₁ * x₂ * x₃ * ν ^ 2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hx1 hx2) hx3_ne) (pow_ne_zero 2 hν_ne)
      apply (mul_left_inj' hden).mp
      have hl : (1 / x₁ + 1 / x₂ + 1 / x₃) * (x₁ * x₂ * x₃ * ν ^ 2) =
          (x₁ * x₂ + x₂ * x₃ + x₃ * x₁) * ν ^ 2 := by field_simp [hx1, hx2, hx3_ne]; ring
      have hr : (((a : ℚ) - 2 * ℓ * ν) / ν ^ 2) * (x₁ * x₂ * x₃ * ν ^ 2) =
          ((a : ℚ) - 2 * ℓ * ν) * (x₁ * x₂ * x₃) := by field_simp [hν_ne]
      rw [hl, hr, hvieta, hprod]
    have h3X : X₁ + X₂ + (x₃ + (a : ℚ) / x₃) =
        (x₁ + x₂ + x₃) + (a : ℚ) * (1 / x₁ + 1 / x₂ + 1 / x₃) := by
      rw [hX1_eq, hX2_eq]; ring
    have hL2 : L ^ 2 = ℓ ^ 2 + (a : ℚ) * (((a : ℚ) - 2 * ℓ * ν) / ν ^ 2) := by
      dsimp only [L]; field_simp [hν_ne]; ring
    have hfinal : L ^ 2 = X₁ + X₂ + (x₃ + (a : ℚ) / x₃) := by
      rw [hL2, ← hinv, ← hsum, ← h3X]
    simp only [addX, curveA]
    rw [hX3_eq]
    linarith [hfinal]
  congr 1
  · rw [hL_slope]; exact hX3.symm
  · rw [hL_slope]
    have hline3 : -y₃ = ℓ * x₃ + ν := by dsimp only [y₃]; ring
    have heq3' : (-y₃) ^ 2 = x₃ ^ 3 + (a : ℚ) * x₃ := by linarith
    have hY3_line := phiA_line_eq heq3' hline3 hx3_ne hν_ne
    simp only [addY, negAddY, curveA_negY]
    rw [hX3]
    dsimp only [X₁, Y₁, L] at hY1_line hY3_line ⊢
    have hneg_sq : (-y₃) ^ 2 / x₃ ^ 2 = y₃ ^ 2 / x₃ ^ 2 := by ring
    rw [hneg_sq, neg_mul, neg_div] at hY3_line
    rw [mul_sub (ℓ - (a : ℚ) / ν)]
    linarith

private lemma phiAFun_add (a : ℤ) (ha : a ≠ 0) (P Q : (curveA a).Point) :
    phiAFun a ha (P + Q) = phiAFun a ha P + phiAFun a ha Q := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  cases P with
  | zero => change phiAFun a ha (0 + Q) = 0 + phiAFun a ha Q; simp
  | some x₁ y₁ h1 =>
    cases Q with
    | zero => change phiAFun a ha (Point.some x₁ y₁ h1 + 0) = phiAFun a ha _ + 0; simp
    | some x₂ y₂ h2 =>
      by_cases hx1 : x₁ = 0
      · have hy1 : y₁ = 0 := curveA_x_eq_zero_iff h1 hx1
        have hP : Point.some x₁ y₁ h1 = pointT a ha := by dsimp only [pointT]; congr 1
        rw [hP, phiAFun_add_T]; simp [phiAFun, pointT]
      · by_cases hx2 : x₂ = 0
        · have hy2 : y₂ = 0 := curveA_x_eq_zero_iff h2 hx2
          have hQ : Point.some x₂ y₂ h2 = pointT a ha := by dsimp only [pointT]; congr 1
          rw [add_comm, hQ, phiAFun_add_T]; simp [phiAFun, pointT]
        · by_cases hxeq : x₁ = x₂
          · subst hxeq
            by_cases hyneg : y₁ = (curveA a).negY x₁ y₂
            · have hQeq : Point.some x₁ y₂ h2 = -Point.some x₁ y₁ h1 := by
                rw [Point.neg_some]; congr 1; rw [curveA_negY] at hyneg ⊢; linarith
              rw [hQeq, add_neg_cancel, phiAFun_neg, add_neg_cancel]; rfl
            · have hy12 : y₁ = y₂ := by
                have e1 := curveA_eq h1; have e2 := curveA_eq h2
                have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by linarith
                rcases mul_eq_zero.mp hsq with h | h
                · linarith
                · exfalso; apply hyneg; rw [curveA_negY]; linarith
              subst hy12
              exact phiAFun_add_self a ha (Point.some x₁ y₁ h1)
          · by_cases hprod_a : x₁ * x₂ = (a : ℚ)
            · have hx2_eq : x₂ = (a : ℚ) / x₁ := by field_simp [hx1]; linarith
              have hPT := pointT_add_some ha h1 hx1
              have hysq : (-(a : ℚ) * y₁ / x₁ ^ 2) ^ 2 = y₂ ^ 2 := by
                have e1 := curveA_eq h1; have e2 := curveA_eq h2
                rw [e2, hx2_eq]
                have hx4 : x₁ ^ 4 ≠ 0 := pow_ne_zero 4 hx1
                apply (mul_left_inj' hx4).mp
                have hl : (-(a : ℚ) * y₁ / x₁ ^ 2) ^ 2 * x₁ ^ 4 = (a : ℚ) ^ 2 * y₁ ^ 2 := by
                  field_simp [hx1]
                have hr : (((a : ℚ) / x₁) ^ 3 + (a : ℚ) * ((a : ℚ) / x₁)) * x₁ ^ 4 =
                    (a : ℚ) ^ 2 * (x₁ ^ 3 + (a : ℚ) * x₁) := by
                  field_simp [hx1]; ring
                rw [hl, hr, e1]
              have hyor : y₂ = -(a : ℚ) * y₁ / x₁ ^ 2 ∨ y₂ = -(-(a : ℚ) * y₁ / x₁ ^ 2) := by
                have h0 : (y₂ - -(a : ℚ) * y₁ / x₁ ^ 2) * (y₂ + -(a : ℚ) * y₁ / x₁ ^ 2) = 0 := by linarith
                rcases mul_eq_zero.mp h0 with h | h <;> [left; right] <;> linarith
              rcases hyor with hy_pos | hy_neg
              · have hQ_eq : Point.some x₂ y₂ h2 = pointT a ha + Point.some x₁ y₁ h1 := by
                  rw [hPT]; congr 1
                rw [hQ_eq, show Point.some x₁ y₁ h1 + (pointT a ha + Point.some x₁ y₁ h1) =
                    pointT a ha + (Point.some x₁ y₁ h1 + Point.some x₁ y₁ h1) by abel,
                    phiAFun_add_T, phiAFun_add_T, phiAFun_add_self]
              · have hQ_eq : Point.some x₂ y₂ h2 = -(pointT a ha + Point.some x₁ y₁ h1) := by
                  rw [hPT, Point.neg_some]
                  congr 1
                  rw [curveA_negY]
                  exact hy_neg
                rw [hQ_eq, show Point.some x₁ y₁ h1 + -(pointT a ha + Point.some x₁ y₁ h1) =
                    -pointT a ha by abel,
                    phiAFun_neg, phiAFun_neg, phiAFun_add_T, add_neg_cancel]
                simp [phiAFun, pointT]
            · exact phiAFun_add_generic a ha h1 h2 hx1 hx2 hxeq hprod_a

private def phiA (a : ℤ) (ha : a ≠ 0) : (curveA a).Point →+ (curveA (-4 * a)).Point where
  toFun := phiAFun a ha
  map_zero' := rfl
  map_add' := phiAFun_add a ha

private def scaleFun (a : ℤ) (ha : a ≠ 0) : (curveA (16 * a)).Point → (curveA a).Point
  | .zero => 0
  | .some x y hns =>
    Point.some (x / 4) (y / 8)
      (curveA_nonsingular ha (by
        have heq := curveA_eq hns
        push_cast at heq
        linarith))

private lemma scaleFun_add (a : ℤ) (ha : a ≠ 0) (P Q : (curveA (16 * a)).Point) :
    scaleFun a ha (P + Q) = scaleFun a ha P + scaleFun a ha Q := by
  cases P with
  | zero => change scaleFun a ha (0 + Q) = 0 + scaleFun a ha Q; simp
  | some x₁ y₁ h1 =>
    cases Q with
    | zero => change scaleFun a ha (Point.some x₁ y₁ h1 + 0) = scaleFun a ha _ + 0; simp
    | some x₂ y₂ h2 =>
      by_cases hxeq : x₁ = x₂
      · subst hxeq
        by_cases hyneg : y₁ = (curveA (16 * a)).negY x₁ y₂
        · rw [Point.add_of_Y_eq rfl hyneg]
          simp only [scaleFun]
          rw [curveA_negY] at hyneg
          exact (Point.add_of_Y_eq rfl (by rw [curveA_negY, hyneg]; ring)).symm
        · have hyneg' : y₁ / 8 ≠ (curveA a).negY (x₁ / 4) (y₂ / 8) := by
            rw [curveA_negY] at hyneg ⊢; intro h; apply hyneg; linarith
          have hxy : ¬ (x₁ = x₁ ∧ y₁ = (curveA (16 * a)).negY x₁ y₂) := fun h => hyneg h.2
          have hxy' : ¬ (x₁ / 4 = x₁ / 4 ∧ y₁ / 8 = (curveA a).negY (x₁ / 4) (y₂ / 8)) :=
            fun h => hyneg' h.2
          rw [Point.add_some hxy]
          simp only [scaleFun]
          rw [Point.add_some hxy']
          have hysum : y₁ + y₂ ≠ 0 := by
            rw [curveA_negY] at hyneg; intro h; exact hyneg (by linarith)
          have hslope : (curveA a).slope (x₁ / 4) (x₁ / 4) (y₁ / 8) (y₂ / 8) =
              (curveA (16 * a)).slope x₁ x₁ y₁ y₂ / 2 := by
            rw [slope_of_Y_ne rfl hyneg', slope_of_Y_ne rfl hyneg, curveA_negY, curveA_negY]
            simp only [curveA]; push_cast; field_simp [hysum]; ring
          congr 1
          · rw [hslope]; simp only [addX, curveA]; ring
          · rw [hslope]; simp only [addY, negAddY, addX]; rw [curveA_negY, curveA_negY]; simp only [curveA]; ring
      · have hxeq' : x₁ / 4 ≠ x₂ / 4 := fun h => hxeq (by linarith)
        have hxy : ¬ (x₁ = x₂ ∧ y₁ = (curveA (16 * a)).negY x₂ y₂) := fun h => hxeq h.1
        have hxy' : ¬ (x₁ / 4 = x₂ / 4 ∧ y₁ / 8 = (curveA a).negY (x₂ / 4) (y₂ / 8)) :=
          fun h => hxeq' h.1
        rw [Point.add_some hxy]
        simp only [scaleFun]
        rw [Point.add_some hxy']
        have hslope : (curveA a).slope (x₁ / 4) (x₂ / 4) (y₁ / 8) (y₂ / 8) =
            (curveA (16 * a)).slope x₁ x₂ y₁ y₂ / 2 := by
          rw [slope_of_X_ne hxeq', slope_of_X_ne hxeq]
          have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hxeq
          field_simp [hne]; ring
        congr 1
        · rw [hslope]; simp only [addX, curveA]; ring
        · rw [hslope]; simp only [addY, negAddY, addX]; rw [curveA_negY, curveA_negY]; simp only [curveA]; ring

private def scaleHom (a : ℤ) (ha : a ≠ 0) : (curveA (16 * a)).Point →+ (curveA a).Point where
  toFun := scaleFun a ha
  map_zero' := rfl
  map_add' := scaleFun_add a ha

private def castCurveHom {b c : ℤ} (h : b = c) : (curveA b).Point →+ (curveA c).Point := by
  subst h; exact AddMonoidHom.id _

private lemma castCurveHom_some {b c : ℤ} (h : b = c) (x y : ℚ) (hx : (curveA b).Nonsingular x y) :
    castCurveHom h (Point.some x y hx) = Point.some x y (h ▸ hx) := by
  subst h; rfl

private def phiHatA (a : ℤ) (ha : a ≠ 0) : (curveA (-4 * a)).Point →+ (curveA a).Point :=
  let h16 : -4 * (-4 * a) = 16 * a := by ring
  (scaleHom a ha).comp ((castCurveHom h16).comp (phiA (-4 * a) (mul_ne_zero (by norm_num) ha)))

private lemma phiHatA_apply_some (a : ℤ) (ha : a ≠ 0) {X Y : ℚ}
    (hns : (curveA (-4 * a)).Nonsingular X Y) (hX : X ≠ 0) :
    phiHatA a ha (Point.some X Y hns) =
      Point.some (Y ^ 2 / (4 * X ^ 2)) (Y * (X ^ 2 + 4 * (a : ℚ)) / (8 * X ^ 2))
        (curveA_nonsingular ha (by
          have heq := curveA_eq hns
          push_cast at heq
          have hX4 : 64 * X ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hX)
          apply (mul_left_inj' hX4).mp
          have hl : (Y * (X ^ 2 + 4 * (a : ℚ)) / (8 * X ^ 2)) ^ 2 * (64 * X ^ 6) =
              Y ^ 2 * X ^ 2 * (X ^ 2 + 4 * (a : ℚ)) ^ 2 := by field_simp [hX]; ring
          have hr : ((Y ^ 2 / (4 * X ^ 2)) ^ 3 + (a : ℚ) * (Y ^ 2 / (4 * X ^ 2))) * (64 * X ^ 6) =
              Y ^ 6 + 16 * (a : ℚ) * X ^ 4 * Y ^ 2 := by field_simp [hX]; ring
          rw [hl, hr]
          have hY4 : Y ^ 4 = (X ^ 3 - 4 * (a : ℚ) * X) ^ 2 := by
            linear_combination (Y ^ 2 + X ^ 3 - 4 * (a : ℚ) * X) * heq
          have hY6 : Y ^ 6 = (X ^ 3 - 4 * (a : ℚ) * X) ^ 2 * Y ^ 2 := by
            linear_combination Y ^ 2 * hY4
          rw [hY6]; ring)) := by
  have h16 : -4 * (-4 * a) = 16 * a := by ring
  dsimp only [phiHatA, AddMonoidHom.comp_apply]
  change scaleFun a ha (castCurveHom h16
    (phiAFun (-4 * a) (mul_ne_zero (by norm_num) ha) (Point.some X Y hns))) = _
  simp only [phiAFun, hX, ↓reduceDIte]
  rw [castCurveHom_some h16]
  simp only [scaleFun]
  congr 1 <;> (push_cast; ring)

private lemma phiHatA_comp_phiA (a : ℤ) (ha : a ≠ 0) (P : (curveA a).Point) :
    phiHatA a ha (phiA a ha P) = P + P := by
  cases P with
  | zero => change phiHatA a ha (phiA a ha 0) = 0 + 0; simp
  | some x y hns =>
    by_cases hx : x = 0
    · have hy : y = 0 := curveA_x_eq_zero_iff hns hx
      have hP : Point.some x y hns = pointT a ha := by dsimp only [pointT]; congr 1
      rw [hP, pointT_add_self]
      change phiHatA a ha (phiAFun a ha (pointT a ha)) = 0
      simp [phiAFun, pointT]
    · by_cases hy : y = 0
      · have h2P : Point.some x y hns + Point.some x y hns = 0 :=
          Point.add_self_of_Y_eq (by rw [curveA_negY, hy]; ring)
        rw [h2P]
        have hphi : phiA a ha (Point.some x y hns) = pointT (-4 * a) (mul_ne_zero (by norm_num) ha) := by
          change phiAFun a ha (Point.some x y hns) = _
          simp only [phiAFun, hx, ↓reduceDIte, pointT]
          congr 1 <;> simp [hy]
        rw [hphi]
        have hphi2 : phiA (-4 * a) (mul_ne_zero (by norm_num) ha)
            (pointT (-4 * a) (mul_ne_zero (by norm_num) ha)) = 0 := by
          change phiAFun (-4 * a) (mul_ne_zero (by norm_num) ha)
            (pointT (-4 * a) (mul_ne_zero (by norm_num) ha)) = 0
          simp [phiAFun, pointT]
        dsimp only [phiHatA, AddMonoidHom.comp_apply]
        rw [hphi2, map_zero, map_zero]
      · have hyneg : y ≠ (curveA a).negY x y := by rw [curveA_negY]; intro h; exact hy (by linarith)
        have h2P := Point.add_self_of_Y_ne (h₁ := hns) hyneg
        rw [h2P]
        have hX_ne : y ^ 2 / x ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
        change phiHatA a ha (phiAFun a ha (Point.some x y hns)) = _
        simp only [phiAFun, hx, ↓reduceDIte]
        rw [phiHatA_apply_some a ha _ hX_ne]
        have heq := curveA_eq hns
        have hslope : (curveA a).slope x x y y = (3 * x ^ 2 + (a : ℚ)) / (2 * y) := by
          rw [slope_of_Y_ne rfl hyneg, curveA_negY]; simp only [curveA]; ring
        congr 1
        · rw [hslope]; simp only [addX, curveA]
          have h4y : (4 * y ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
          apply (mul_left_inj' h4y).mp
          have hl : (y * (x ^ 2 - (a : ℚ)) / x ^ 2) ^ 2 / (4 * (y ^ 2 / x ^ 2) ^ 2) * (4 * y ^ 2) =
              (x ^ 2 - (a : ℚ)) ^ 2 := by field_simp [hx, hy]
          have hr : (((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) -
              0 - x - x) * (4 * y ^ 2) = (3 * x ^ 2 + (a : ℚ)) ^ 2 - 8 * x * y ^ 2 := by
            field_simp [hy]; ring
          rw [hl, hr]; linear_combination 8 * x * heq
        · rw [hslope]; simp only [addY, negAddY, addX]; rw [curveA_negY]; simp only [curveA]
          have h8y : (8 * y ^ 3 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy)
          have hY4 : y ^ 4 = (x ^ 3 + (a : ℚ) * x) ^ 2 := by
            linear_combination (y ^ 2 + x ^ 3 + (a : ℚ) * x) * heq
          apply (mul_left_inj' h8y).mp
          have hl : (y * (x ^ 2 - (a : ℚ)) / x ^ 2 * ((y ^ 2 / x ^ 2) ^ 2 + 4 * (a : ℚ)) /
              (8 * (y ^ 2 / x ^ 2) ^ 2)) * (8 * y ^ 3) =
              (x ^ 2 - (a : ℚ)) * (y ^ 4 + 4 * (a : ℚ) * x ^ 4) / x ^ 2 := by
            field_simp [hx, hy]
          have hr : -(((3 * x ^ 2 + (a : ℚ)) / (2 * y)) *
              ((((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) -
                0 - x - x) - x) + y) * (8 * y ^ 3) =
              -(3 * x ^ 2 + (a : ℚ)) ^ 3 + 12 * x * (3 * x ^ 2 + (a : ℚ)) * y ^ 2 - 8 * y ^ 4 := by
            field_simp [hy]; ring
          rw [hl, hr]
          have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
          apply (mul_left_inj' hx2).mp
          rw [div_mul_cancel₀ _ hx2, hY4, heq]; ring

private lemma ker_alphaA_le_range_phiHatA (a : ℤ) (ha : a ≠ 0) :
    (alphaA a ha).ker ≤ (phiHatA a ha).range := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  intro P hker
  rw [AddMonoidHom.mem_ker] at hker
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y hns =>
    change alphaAFun a (Point.some x y hns) = 0 at hker
    simp only [alphaAFun] at hker
    by_cases hx : x = 0
    · rw [if_pos hx] at hker
      obtain ⟨u, hu⟩ := (sqClass_eq_zero_iff haQ).mp hker
      have hu_ne : u ≠ 0 := fun h => haQ (by rw [hu, h]; norm_num)
      have hy : y = 0 := curveA_x_eq_zero_iff hns hx
      let Q : (curveA (-4 * a)).Point :=
        Point.some (2 * u) 0 (curveA_nonsingular (mul_ne_zero (by norm_num) ha) (by
          push_cast; rw [hu]; ring))
      refine ⟨Q, ?_⟩
      rw [phiHatA_apply_some a ha _ (mul_ne_zero (by norm_num) hu_ne)]
      congr 1 <;> simp [hx, hy]
    · rw [if_neg hx] at hker
      obtain ⟨u, hu⟩ := (sqClass_eq_zero_iff hx).mp hker
      have hu_ne : u ≠ 0 := fun h => hx (by rw [hu, h]; norm_num)
      have heq := curveA_eq hns
      set X : ℚ := 2 * (u ^ 2 + y / u)
      set Y : ℚ := 2 * u * X
      have hX_ne : X ≠ 0 := by
        intro h0
        have hy_eq : y = -u ^ 3 := by
          dsimp only [X] at h0
          field_simp [hu_ne] at h0
          linarith
        rw [hy_eq, hu] at heq
        have ha0 : (a : ℚ) * u ^ 2 = 0 := by linarith
        exact mul_ne_zero haQ (pow_ne_zero 2 hu_ne) ha0
      have hQ_eq : Y ^ 2 = X ^ 3 + ((-4 * a : ℤ) : ℚ) * X := by
        push_cast
        dsimp only [Y, X]
        rw [hu] at heq
        have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu_ne
        apply (mul_left_inj' hu3).mp
        have hl : (2 * u * (2 * (u ^ 2 + y / u))) ^ 2 * u ^ 3 = 16 * u ^ 3 * (u ^ 3 + y) ^ 2 := by
          field_simp [hu_ne]; ring
        have hr : ((2 * (u ^ 2 + y / u)) ^ 3 + -4 * (a : ℚ) * (2 * (u ^ 2 + y / u))) * u ^ 3 =
            8 * (u ^ 3 + y) ^ 3 - 8 * (a : ℚ) * u ^ 2 * (u ^ 3 + y) := by
          field_simp [hu_ne]; ring
        rw [hl, hr]
        linear_combination -8 * (u ^ 3 + y) * heq
      let Q : (curveA (-4 * a)).Point :=
        Point.some X Y (curveA_nonsingular (mul_ne_zero (by norm_num) ha) hQ_eq)
      refine ⟨Q, ?_⟩
      rw [phiHatA_apply_some a ha _ hX_ne]
      congr 1
      · dsimp only [Y]; field_simp [hX_ne]; rw [hu]; ring
      · have hden : 4 * X * u ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hX_ne) (pow_ne_zero 2 hu_ne)
        apply (mul_left_inj' hden).mp
        rw [hu] at heq
        have hl : (Y * (X ^ 2 + 4 * (a : ℚ)) / (8 * X ^ 2)) * (4 * X * u ^ 2) =
            4 * u * ((u ^ 3 + y) ^ 2 + (a : ℚ) * u ^ 2) := by
          have hY_def : Y = 2 * u * X := rfl
          rw [hY_def]
          have h1 : (2 * u * X * (X ^ 2 + 4 * (a : ℚ)) / (8 * X ^ 2)) * (4 * X * u ^ 2) =
              u ^ 3 * (X ^ 2 + 4 * (a : ℚ)) := by
            field_simp [hX_ne]; ring
          rw [h1]
          dsimp only [X]
          field_simp [hu_ne]; ring
        have hr : y * (4 * X * u ^ 2) = 8 * u * y * (u ^ 3 + y) := by
          dsimp only [X]; field_simp [hu_ne]; ring
        rw [hl, hr]
        linear_combination -4 * u * heq

private lemma ker_alphaA_dual_le_range_phiA (a : ℤ) (ha : a ≠ 0) :
    (alphaA (-4 * a) (mul_ne_zero (by norm_num) ha)).ker ≤ (phiA a ha).range := by
  have h4a : -4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  intro Q hker
  obtain ⟨R, hR⟩ := ker_alphaA_le_range_phiHatA (-4 * a) h4a hker
  -- `R : (curveA (-4 * (-4 * a))).Point`, map `R` via `scaleHom a ha` to `(curveA a).Point`!
  have h16 : -4 * (-4 * a) = 16 * a := by ring
  let P : (curveA a).Point := scaleHom a ha (castCurveHom h16 R)
  refine ⟨P, ?_⟩
  rw [← hR]
  cases R with
  | zero =>
    have hP0 : P = 0 := by dsimp only [P]; change scaleHom a ha (castCurveHom h16 0) = 0; simp
    rw [hP0, map_zero]; change 0 = phiHatA (-4 * a) h4a 0; rw [map_zero]
  | some X Y hns =>
    by_cases hX : X = 0
    · have hY : Y = 0 := curveA_x_eq_zero_iff hns hX
      have hP0 : phiA a ha P = 0 := by
        dsimp only [P]
        rw [castCurveHom_some h16]
        change phiAFun a ha (scaleFun a ha (Point.some X Y (h16 ▸ hns))) = 0
        simp [scaleFun, phiAFun, hX]
      have hR_eq : Point.some X Y hns = pointT (-4 * (-4 * a)) (mul_ne_zero (by norm_num) h4a) := by
        dsimp only [pointT]; congr 1
      have hhat0 : phiHatA (-4 * a) h4a (Point.some X Y hns) = 0 := by
        rw [hR_eq]
        dsimp only [phiHatA, AddMonoidHom.comp_apply]
        have h0 : phiA (-4 * (-4 * a)) (mul_ne_zero (by norm_num) h4a)
            (pointT (-4 * (-4 * a)) (mul_ne_zero (by norm_num) h4a)) = 0 := by
          change phiAFun (-4 * (-4 * a)) (mul_ne_zero (by norm_num) h4a)
            (pointT (-4 * (-4 * a)) (mul_ne_zero (by norm_num) h4a)) = 0
          simp [phiAFun, pointT]
        rw [h0, map_zero, map_zero]
      rw [hP0, hhat0]
    · rw [phiHatA_apply_some (-4 * a) h4a hns hX]
      dsimp only [P]
      rw [castCurveHom_some h16]
      change phiAFun a ha (scaleFun a ha (Point.some X Y (h16 ▸ hns))) = _
      simp only [scaleFun, phiAFun, div_eq_zero_iff, hX, OfNat.ofNat_ne_zero, or_self, ↓reduceDIte]
      congr 1 <;> (push_cast; field_simp [hX]; ring)

private lemma card_quot_two_le (a : ℤ) (ha : a ≠ 0) :
    Nat.card ((curveA a).Point ⧸
      LinearMap.range ((2 : ℤ) • LinearMap.id : (curveA a).Point →ₗ[ℤ] (curveA a).Point)) ≤
    2 ^ (2 * a.natAbs.primeFactors.card + 3) := by
  classical
  let E := (curveA a).Point
  let E' := (curveA (-4 * a)).Point
  have h4a : -4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  let twoE : Submodule ℤ E := LinearMap.range ((2 : ℤ) • LinearMap.id : E →ₗ[ℤ] E)
  -- Pick a section `s : (alphaA a ha).range → E` and a section `t : (alphaA (-4*a) h4a).range → E'`
  have hs_ex : ∀ c : (alphaA a ha).range, ∃ P : E, alphaA a ha P = c.1 := fun c => c.2
  choose s hs using hs_ex
  have ht_ex : ∀ c : (alphaA (-4 * a) h4a).range, ∃ Q : E', alphaA (-4 * a) h4a Q = c.1 := fun c => c.2
  choose t ht using ht_ex
  let Ψ : (alphaA a ha).range × (alphaA (-4 * a) h4a).range → (E ⧸ twoE) :=
    fun p => twoE.mkQ (s p.1 + phiHatA a ha (t p.2))
  have hsurj : Function.Surjective Ψ := by
    intro x
    obtain ⟨P, rfl⟩ := twoE.mkQ_surjective x
    let c₁ : (alphaA a ha).range := ⟨alphaA a ha P, ⟨P, rfl⟩⟩
    have hker1 : P - s c₁ ∈ (alphaA a ha).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hs c₁, sub_self]
    obtain ⟨Q, hQ⟩ := ker_alphaA_le_range_phiHatA a ha hker1
    let c₂ : (alphaA (-4 * a) h4a).range := ⟨alphaA (-4 * a) h4a Q, ⟨Q, rfl⟩⟩
    have hker2 : Q - t c₂ ∈ (alphaA (-4 * a) h4a).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ht c₂, sub_self]
    obtain ⟨R, hR⟩ := ker_alphaA_dual_le_range_phiA a ha hker2
    refine ⟨(c₁, c₂), ?_⟩
    dsimp only [Ψ]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-R, ?_⟩
    change (2 : ℤ) • (-R) = (s c₁ + phiHatA a ha (t c₂)) - P
    have h2R : phiHatA a ha (Q - t c₂) = R + R := by
      rw [← hR, phiHatA_comp_phiA]
    rw [map_sub, hQ] at h2R
    have hneg : -(R + R) = -(P - s c₁ - phiHatA a ha (t c₂)) := congrArg Neg.neg h2R.symm
    rw [two_zsmul]
    calc -R + -R = -(R + R) := by abel
      _ = -(P - s c₁ - phiHatA a ha (t c₂)) := hneg
      _ = (s c₁ + phiHatA a ha (t c₂)) - P := by abel
  have hfin1 : Finite (alphaA a ha).range := by
    let proj1 : (alphaA a ha).range → ZMod 2 × (a.natAbs.primeFactors → ZMod 2) :=
      fun c => (c.1.1, fun p => c.1.2 p.1)
    refine Finite.of_injective proj1 ?_
    intro c₁ c₂ hEq
    dsimp only [proj1] at hEq
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hEq
    apply Subtype.ext
    obtain ⟨P₁, hP₁⟩ := c₁.2; obtain ⟨P₂, hP₂⟩ := c₂.2
    ext
    · exact hfst
    · rename_i p
      by_cases hp : p ∈ a.natAbs.primeFactors
      · exact congrFun hsnd ⟨p, hp⟩
      · rw [← hP₁, ← hP₂, alphaA_support ha P₁ p hp, alphaA_support ha P₂ p hp]
  have hfin2 : Finite (alphaA (-4 * a) h4a).range := by
    let proj2 : (alphaA (-4 * a) h4a).range → ZMod 2 × ((-4 * a).natAbs.primeFactors → ZMod 2) :=
      fun c => (c.1.1, fun p => c.1.2 p.1)
    refine Finite.of_injective proj2 ?_
    intro c₁ c₂ hEq
    dsimp only [proj2] at hEq
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hEq
    apply Subtype.ext
    obtain ⟨P₁, hP₁⟩ := c₁.2; obtain ⟨P₂, hP₂⟩ := c₂.2
    ext
    · exact hfst
    · rename_i p
      by_cases hp : p ∈ (-4 * a).natAbs.primeFactors
      · exact congrFun hsnd ⟨p, hp⟩
      · rw [← hP₁, ← hP₂, alphaA_support h4a P₁ p hp, alphaA_support h4a P₂ p hp]
  have hcard_le : Nat.card (E ⧸ twoE) ≤
      Nat.card ((alphaA a ha).range × (alphaA (-4 * a) h4a).range) :=
    Nat.card_le_card_of_surjective Ψ hsurj
  rw [Nat.card_prod] at hcard_le
  have hpf4 : (-4 * a).natAbs.primeFactors.card ≤ a.natAbs.primeFactors.card + 1 := by
    have hsub : (-4 * a).natAbs.primeFactors ⊆ insert 2 a.natAbs.primeFactors := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      have hmul : (-4 * a).natAbs = 4 * a.natAbs := by
        rw [Int.natAbs_mul]; norm_num
      rw [hmul] at hp
      rcases hp.1.dvd_mul.mp hp.2.1 with h4 | ha'
      · have h2 : p ∣ 2 := hp.1.dvd_of_dvd_pow (show p ∣ 2 ^ 2 by simpa using h4)
        have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp h2
        exact Finset.mem_insert.mpr (Or.inl hp2)
      · exact Finset.mem_insert.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨hp.1, ha', Int.natAbs_ne_zero.mpr ha⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  calc Nat.card (E ⧸ twoE)
      ≤ Nat.card (alphaA a ha).range * Nat.card (alphaA (-4 * a) h4a).range := hcard_le
    _ ≤ 2 ^ (a.natAbs.primeFactors.card + 1) * 2 ^ ((-4 * a).natAbs.primeFactors.card + 1) :=
        Nat.mul_le_mul (card_range_alphaA_le a ha) (card_range_alphaA_le (-4 * a) h4a)
    _ = 2 ^ ((a.natAbs.primeFactors.card + 1) + ((-4 * a).natAbs.primeFactors.card + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (2 * a.natAbs.primeFactors.card + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)

/- ### Part 5: Multiplicative naive height and Mordell–Weil for `y² = x³ + a x` -/

private def ratHeight (q : ℚ) : ℕ := max q.num.natAbs q.den

private lemma ratHeight_pos (q : ℚ) : 1 ≤ ratHeight q :=
  le_trans (Nat.pos_of_ne_zero q.den_ne_zero) (le_max_right _ _)

private lemma ratHeight_div_le (n d : ℤ) (hd : d ≠ 0) :
    ratHeight ((n : ℚ) / (d : ℚ)) ≤ max n.natAbs d.natAbs := by
  set q : ℚ := (n : ℚ) / (d : ℚ)
  have hmul : q.num * d = n * (q.den : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    have hq := q.num_div_den.symm
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
    have hdQ : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
    have hdef : q * (d : ℚ) = (n : ℚ) := div_mul_cancel₀ _ hdQ
    rw [hq] at hdef
    field_simp [hqd] at hdef
    linarith
  have hnat : q.num.natAbs * d.natAbs = n.natAbs * q.den := by
    have := congrArg Int.natAbs hmul
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hdvd_num : q.num.natAbs ∣ n.natAbs := by
    have h1 : q.num.natAbs ∣ n.natAbs * q.den := ⟨d.natAbs, by linarith⟩
    exact q.reduced.dvd_of_dvd_mul_right h1
  have hdvd_den : q.den ∣ d.natAbs := by
    have h1 : q.den ∣ q.num.natAbs * d.natAbs := ⟨n.natAbs, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left h1
  have hden_le : q.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd_den
  have hnum_le : q.num.natAbs ≤ n.natAbs := by
    rcases eq_or_ne n 0 with rfl | hn
    · have hq0 : q = 0 := by simp [q]
      simp [hq0]
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hdvd_num
  exact max_le (hnum_le.trans (le_max_left _ _)) (hden_le.trans (le_max_right _ _))

private def ptHeight {a : ℤ} : (curveA a).Point → ℕ
  | .zero => 1
  | .some x _ _ => ratHeight x

private lemma ptHeight_pos {a : ℤ} (P : (curveA a).Point) : 1 ≤ ptHeight P := by
  cases P with
  | zero => exact le_rfl
  | some x _ _ => exact ratHeight_pos x

private lemma finite_ptHeight_le (a : ℤ) (B : ℕ) :
    {P : (curveA a).Point | ptHeight P ≤ B}.Finite := by
  let S : Set (Option (ℤ × ℕ × Bool)) :=
    insert none (some '' ((Set.Icc (-(B : ℤ)) B) ×ˢ ((Set.Icc 0 B) ×ˢ Set.univ)))
  have hS : S.Finite :=
    (((Set.finite_Icc (-(B : ℤ)) B).prod ((Set.finite_Icc 0 B).prod Set.finite_univ)).image _).insert _
  let enc : (curveA a).Point → Option (ℤ × ℕ × Bool) := fun P =>
    match P with
    | .zero => none
    | .some x y _ => some (x.num, x.den, decide (0 ≤ y))
  have hinj : Function.Injective enc := by
    intro P Q hEq
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some _ _ _ => simp [enc] at hEq
    | some x₁ y₁ h1 =>
      cases Q with
      | zero => simp [enc] at hEq
      | some x₂ y₂ h2 =>
        simp only [enc, Option.some.injEq, Prod.mk.injEq] at hEq
        obtain ⟨hnum, hden, hsgn⟩ := hEq
        have hx : x₁ = x₂ := by rw [← x₁.num_div_den, ← x₂.num_div_den, hnum, hden]
        have hy_sq : y₁ ^ 2 = y₂ ^ 2 := by rw [curveA_eq h1, curveA_eq h2, hx]
        have hy : y₁ = y₂ := by
          have h0 : (y₁ - y₂) * (y₁ + y₂) = 0 := by linarith
          rcases mul_eq_zero.mp h0 with h | h
          · linarith
          · by_cases h1p : 0 ≤ y₁
            · have h2p : 0 ≤ y₂ := by
                have : decide (0 ≤ y₂) = true := by rw [← hsgn]; exact decide_eq_true h1p
                exact of_decide_eq_true this
              linarith
            · have h2n : ¬ (0 ≤ y₂) := by
                have : decide (0 ≤ y₂) = false := by rw [← hsgn]; exact decide_eq_false h1p
                exact of_decide_eq_false this
              linarith
        congr 1
  refine Set.Finite.of_finite_image (hS.subset ?_) hinj.injOn
  rintro _ ⟨P, hPB, rfl⟩
  cases P with
  | zero => exact Set.mem_insert _ _
  | some x y hns =>
    right
    refine ⟨(x.num, x.den, decide (0 ≤ y)), ?_, rfl⟩
    have hnumB : x.num.natAbs ≤ B := (le_max_left _ _).trans hPB
    have hdenB : x.den ≤ B := (le_max_right _ _).trans hPB
    exact ⟨⟨by omega, by omega⟩, ⟨Nat.zero_le _, hdenB⟩, trivial⟩

private lemma ptHeight_two_smul_ge (a : ℤ) (ha : a ≠ 0) :
    ∃ C₂ : ℕ, 1 ≤ C₂ ∧ ∀ P : (curveA a).Point, (ptHeight P) ^ 4 ≤ C₂ * ptHeight (P + P) := by
  let C₂ : ℕ := max (36 * a.natAbs ^ 5) ((a.natAbs + 1) ^ 4)
  have hC₂_pos : 1 ≤ C₂ := le_trans (Nat.one_le_pow 4 _ (by omega)) (le_max_right _ _)
  refine ⟨C₂, hC₂_pos, fun P => ?_⟩
  cases P with
  | zero =>
    change 1 ^ 4 ≤ C₂ * ptHeight (0 + 0)
    rw [add_zero]
    simp [ptHeight]
    exact hC₂_pos
  | some x y hns =>
    have heq := curveA_eq hns
    by_cases hy : y = 0
    · -- 2-torsion: `x = 0` or `x² = -a`, so `ptHeight P ≤ |a| + 1`!
      have h2P : Point.some x y hns + Point.some x y hns = 0 :=
        Point.add_self_of_Y_eq (by rw [curveA_negY, hy]; ring)
      rw [h2P]
      change (ratHeight x) ^ 4 ≤ C₂ * 1
      rw [mul_one]
      have hle : ratHeight x ≤ a.natAbs + 1 := by
        have heq0 : (0 : ℚ) ^ 2 = x ^ 3 + (a : ℚ) * x := by rw [← hy]; exact heq
        have h0 : x * (x ^ 2 + (a : ℚ)) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with rfl | hx2
        · simp [ratHeight]
        · obtain ⟨e, _, hx_sq, _, hnum_eq⟩ := curveA_den_cube_eq_sq heq
          have hy0 : y.num = 0 := Rat.num_eq_zero.mpr hy
          have hnum0 : x.num * (x.num ^ 2 + a * (x.den : ℤ) ^ 2) = 0 := by
            rw [hy0] at hnum_eq; simpa using hnum_eq.symm
          have hxnum_ne : x.num ≠ 0 := by
            intro h0; rw [← x.num_div_den, h0] at hx2; simp at hx2
            exact ha (Int.cast_eq_zero.mp hx2)
          have hsq : x.num ^ 2 + a * (x.den : ℤ) ^ 2 = 0 := (mul_eq_zero.mp hnum0).resolve_left hxnum_ne
          have hden1 : x.den = 1 := by
            have hdvd : (x.den : ℤ) ^ 2 ∣ x.num ^ 2 := ⟨-a, by linarith⟩
            have hdvdN : x.den ^ 2 ∣ x.num.natAbs ^ 2 := by
              simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd
            have hcop : Nat.Coprime (x.den ^ 2) (x.num.natAbs ^ 2) := x.reduced.symm.pow 2 2
            have h1 : x.den ^ 2 = 1 := Nat.eq_one_of_dvd_one (by
              rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvdN)
            exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) (by simpa using h1)
          have hnum_le : x.num.natAbs ≤ a.natAbs := by
            have h1 : x.num.natAbs ^ 2 = a.natAbs := by
              have h2 : x.num ^ 2 = -a := by rw [hden1] at hsq; push_cast at hsq; linarith
              have := congrArg Int.natAbs h2
              simpa [Int.natAbs_pow] using this
            have h2 : x.num.natAbs ≤ x.num.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
            omega
          simp only [ratHeight, hden1]
          omega
      exact (Nat.pow_le_pow_left hle 4).trans (le_max_right _ _)
    · -- Non-2-torsion: use the two exact Bézout identities for `F = (u² - a v²)²` and `G = 4 u v (u² + a v²)`!
      have hx_ne : x ≠ 0 := fun h0 => hy (curveA_x_eq_zero_iff hns h0)
      have hyneg : y ≠ (curveA a).negY x y := by rw [curveA_negY]; intro h; exact hy (by linarith)
      rw [Point.add_self_of_Y_ne hyneg]
      change (ratHeight x) ^ 4 ≤ C₂ * ratHeight ((curveA a).addX x x ((curveA a).slope x x y y))
      set u : ℤ := x.num
      set v : ℤ := (x.den : ℤ)
      have hv_pos : 0 < x.den := Nat.pos_of_ne_zero x.den_ne_zero
      have hv_ne : (v : ℚ) ≠ 0 := by dsimp only [v]; exact_mod_cast x.den_ne_zero
      have hx_eq : x = (u : ℚ) / (v : ℚ) := by simpa [u, v] using x.num_div_den.symm
      set F : ℤ := (u ^ 2 - a * v ^ 2) ^ 2
      set G : ℤ := 4 * u * v * (u ^ 2 + a * v ^ 2)
      have hG_ne : G ≠ 0 := by
        intro h0
        have hG0 : (G : ℚ) = 0 := by exact_mod_cast h0
        have hy2 : y ^ 2 = (u : ℚ) * ((u : ℚ) ^ 2 + (a : ℚ) * (v : ℚ) ^ 2) / (v : ℚ) ^ 3 := by
          rw [heq, hx_eq]; field_simp [hv_ne]
        have hnum0 : (u : ℚ) * ((u : ℚ) ^ 2 + (a : ℚ) * (v : ℚ) ^ 2) = 0 := by
          dsimp only [G] at hG0; push_cast at hG0
          have h4v : (4 : ℚ) * (v : ℚ) ≠ 0 := mul_ne_zero (by norm_num) hv_ne
          have : (4 : ℚ) * (v : ℚ) * ((u : ℚ) * ((u : ℚ) ^ 2 + (a : ℚ) * (v : ℚ) ^ 2)) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left h4v
        rw [hnum0, zero_div] at hy2
        exact hy (eq_zero_of_pow_eq_zero hy2)
      have hx2_eq : (curveA a).addX x x ((curveA a).slope x x y y) = (F : ℚ) / (G : ℚ) := by
        have hslope : (curveA a).slope x x y y = (3 * x ^ 2 + (a : ℚ)) / (2 * y) := by
          rw [slope_of_Y_ne rfl hyneg, curveA_negY]; simp only [curveA]; ring
        rw [hslope]
        simp only [addX, curveA]
        have hGQ : (G : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hG_ne
        have h4y : (4 * y ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy)
        have h1 : ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) -
            0 - x - x = (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) := by
          apply (mul_left_inj' h4y).mp
          have hl : (((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) -
              0 - x - x) * (4 * y ^ 2) = (3 * x ^ 2 + (a : ℚ)) ^ 2 - 8 * x * y ^ 2 := by
            field_simp [hy]; ring
          rw [hl, div_mul_cancel₀ _ h4y]
          linear_combination -8 * x * heq
        rw [h1, heq, hx_eq]
        have hden_ne : 4 * (((u : ℚ) / (v : ℚ)) ^ 3 + (a : ℚ) * ((u : ℚ) / (v : ℚ))) ≠ 0 := by
          rw [← hx_eq, ← heq]; exact h4y
        rw [div_eq_div_iff hden_ne hGQ]
        dsimp only [F, G]; push_cast
        have hv4 : (v : ℚ) ^ 4 ≠ 0 := pow_ne_zero 4 hv_ne
        apply (mul_left_inj' hv4).mp
        field_simp [hv_ne]
      rw [hx2_eq]
      -- Exact Bézout identities:
      have hbez_v : (16 * a * v ^ 3 + 12 * u ^ 2 * v) * F + (5 * a * u * v ^ 2 - 3 * u ^ 3) * G =
          16 * a ^ 3 * v ^ 7 := by dsimp only [F, G]; ring
      have hbez_u : (16 * u ^ 3 + 12 * a * u * v ^ 2) * F + (5 * a * u ^ 2 * v - 3 * a ^ 2 * v ^ 3) * G =
          16 * u ^ 7 := by dsimp only [F, G]; ring
      set g : ℕ := Nat.gcd F.natAbs G.natAbs
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hG_ne)
      have hg_dvd_F : (g : ℤ) ∣ F := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
      have hg_dvd_G : (g : ℤ) ∣ G := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
      have hg_dvd_v : g ∣ 16 * a.natAbs ^ 3 * x.den ^ 7 := by
        have hZ : (g : ℤ) ∣ 16 * a ^ 3 * v ^ 7 := by
          rw [← hbez_v]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_F _) (dvd_mul_of_dvd_right hg_dvd_G _)
        simpa [v, Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hZ
      have hg_dvd_u : g ∣ 16 * x.num.natAbs ^ 7 := by
        have hZ : (g : ℤ) ∣ 16 * u ^ 7 := by
          rw [← hbez_u]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_F _) (dvd_mul_of_dvd_right hg_dvd_G _)
        simpa [u, Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hZ
      have hg_dvd_a : g ∣ 16 * a.natAbs ^ 3 := by
        have h1 : g ∣ 16 * a.natAbs ^ 3 * x.num.natAbs ^ 7 :=
          hg_dvd_u.trans ⟨a.natAbs ^ 3, by ring⟩
        have h2 := Nat.dvd_gcd h1 hg_dvd_v
        rw [Nat.gcd_mul_left, (x.reduced.pow 7 7).gcd_eq_one, mul_one] at h2
        exact h2
      have hg_le : g ≤ 16 * a.natAbs ^ 3 :=
        Nat.le_of_dvd (mul_pos (by norm_num) (pow_pos (Int.natAbs_pos.mpr ha) 3)) hg_dvd_a
      -- Express `max |F| |G| = g * ratHeight (F / G)`
      set q : ℚ := (F : ℚ) / (G : ℚ)
      have hfg_eq : max F.natAbs G.natAbs = g * ratHeight q := by
        have hmulZ : q.num * G = F * (q.den : ℤ) := by
          apply Int.cast_injective (α := ℚ); push_cast
          have hq := q.num_div_den.symm
          have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
          have hGQ : (G : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hG_ne
          have hdef : q * (G : ℚ) = (F : ℚ) := div_mul_cancel₀ _ hGQ
          rw [hq] at hdef; field_simp [hqd] at hdef; linarith
        have hnat : q.num.natAbs * G.natAbs = F.natAbs * q.den := by
          have := congrArg Int.natAbs hmulZ
          simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
        have hF_div : F.natAbs = g * (F.natAbs / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        have hG_div : G.natAbs = g * (G.natAbs / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        have hcop_FG : Nat.Coprime (F.natAbs / g) (G.natAbs / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hnat' : q.num.natAbs * (G.natAbs / g) = (F.natAbs / g) * q.den := by
          apply Nat.eq_of_mul_eq_mul_left hg_pos
          calc g * (q.num.natAbs * (G.natAbs / g)) = q.num.natAbs * (g * (G.natAbs / g)) := by ring
            _ = q.num.natAbs * G.natAbs := by rw [← hG_div]
            _ = F.natAbs * q.den := hnat
            _ = (g * (F.natAbs / g)) * q.den := by rw [← hF_div]
            _ = g * ((F.natAbs / g) * q.den) := by ring
        have hnum_eq : q.num.natAbs = F.natAbs / g :=
          Nat.dvd_antisymm (q.reduced.dvd_of_dvd_mul_right ⟨G.natAbs / g, by linarith⟩)
            (hcop_FG.dvd_of_dvd_mul_right ⟨q.den, by linarith⟩)
        have hden_eq : q.den = G.natAbs / g :=
          Nat.dvd_antisymm (q.reduced.symm.dvd_of_dvd_mul_left ⟨F.natAbs / g, by linarith⟩)
            (hcop_FG.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩)
        dsimp only [ratHeight]
        rw [hnum_eq, hden_eq, ← Nat.mul_max_mul_left, ← hF_div, ← hG_div]
      -- Bound `M^4` from `hbez_v` and `hbez_u`!
      set M : ℕ := ratHeight x
      have hv_nat : v.natAbs = x.den := Int.natAbs_natCast x.den
      have huM : u.natAbs ≤ M := le_max_left _ _
      have hvM : v.natAbs ≤ M := by rw [hv_nat]; exact le_max_right _ _
      have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha
      set K : ℕ := max F.natAbs G.natAbs
      have hFK : F.natAbs ≤ K := le_max_left _ _
      have hGK : G.natAbs ≤ K := le_max_right _ _
      have hM7 : 16 * M ^ 7 ≤ 36 * a.natAbs ^ 2 * M ^ 3 * K := by
        have htri : ∀ x y : ℤ, (x + y).natAbs ≤ x.natAbs + y.natAbs := Int.natAbs_add_le
        have hsub : ∀ x y : ℤ, (x - y).natAbs ≤ x.natAbs + y.natAbs := fun x y => by
          simpa [sub_eq_add_neg] using Int.natAbs_add_le x (-y)
        rcases le_total u.natAbs v.natAbs with huv | hvu
        · have hMeq : M = v.natAbs := by
            dsimp only [M, ratHeight]; rw [← hv_nat]; exact max_eq_right huv
          have h1 : (16 * a ^ 3 * v ^ 7).natAbs = 16 * a.natAbs ^ 3 * M ^ 7 := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, hMeq]; rfl
          have h2 : (16 * a * v ^ 3 + 12 * u ^ 2 * v).natAbs ≤ (16 * a.natAbs + 12) * M ^ 3 := by
            have ha' : (16 * a * v ^ 3).natAbs ≤ 16 * a.natAbs * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvM 3)
            have hb' : (12 * u ^ 2 * v).natAbs ≤ 12 * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
              calc 12 * u.natAbs ^ 2 * v.natAbs ≤ 12 * M ^ 2 * M :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left huM 2)) hvM
                _ = 12 * M ^ 3 := by ring
            have := htri (16 * a * v ^ 3) (12 * u ^ 2 * v)
            linarith
          have h3 : (5 * a * u * v ^ 2 - 3 * u ^ 3).natAbs ≤ (5 * a.natAbs + 3) * M ^ 3 := by
            have ha' : (5 * a * u * v ^ 2).natAbs ≤ 5 * a.natAbs * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
              calc 5 * a.natAbs * u.natAbs * v.natAbs ^ 2
                  ≤ 5 * a.natAbs * M * M ^ 2 :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ huM) (Nat.pow_le_pow_left hvM 2)
                _ = 5 * a.natAbs * M ^ 3 := by ring
            have hb' : (3 * u ^ 3).natAbs ≤ 3 * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_pow]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huM 3)
            have := hsub (5 * a * u * v ^ 2) (3 * u ^ 3)
            linarith
          have h4 : 16 * a.natAbs ^ 3 * M ^ 7 ≤ (21 * a.natAbs + 15) * M ^ 3 * K := by
            rw [← h1, ← hbez_v]
            calc _ ≤ ((16 * a * v ^ 3 + 12 * u ^ 2 * v) * F).natAbs +
                      ((5 * a * u * v ^ 2 - 3 * u ^ 3) * G).natAbs := htri _ _
              _ = (16 * a * v ^ 3 + 12 * u ^ 2 * v).natAbs * F.natAbs +
                  (5 * a * u * v ^ 2 - 3 * u ^ 3).natAbs * G.natAbs := by rw [Int.natAbs_mul, Int.natAbs_mul]
              _ ≤ ((16 * a.natAbs + 12) * M ^ 3) * K + ((5 * a.natAbs + 3) * M ^ 3) * K :=
                  Nat.add_le_add (Nat.mul_le_mul h2 hFK) (Nat.mul_le_mul h3 hGK)
              _ = (21 * a.natAbs + 15) * M ^ 3 * K := by ring
          have ha3 : 1 ≤ a.natAbs ^ 3 := Nat.one_le_pow 3 _ ha1
          have hcoeff : 21 * a.natAbs + 15 ≤ 36 * a.natAbs ^ 2 := by
            have ha_sq : a.natAbs ≤ a.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
            omega
          calc 16 * M ^ 7 ≤ 16 * a.natAbs ^ 3 * M ^ 7 := by
                simpa [mul_assoc] using Nat.mul_le_mul_right (M ^ 7) (Nat.mul_le_mul_left 16 ha3)
            _ ≤ (21 * a.natAbs + 15) * M ^ 3 * K := h4
            _ ≤ 36 * a.natAbs ^ 2 * M ^ 3 * K := Nat.mul_le_mul_right K (Nat.mul_le_mul_right (M ^ 3) hcoeff)
        · have hMeq : M = u.natAbs := by
            dsimp only [M, ratHeight]; rw [← hv_nat]; exact max_eq_left hvu
          have h1 : (16 * u ^ 7).natAbs = 16 * M ^ 7 := by
            rw [Int.natAbs_mul, Int.natAbs_pow, hMeq]; rfl
          have h2 : (16 * u ^ 3 + 12 * a * u * v ^ 2).natAbs ≤ (16 + 12 * a.natAbs) * M ^ 3 := by
            have ha' : (16 * u ^ 3).natAbs ≤ 16 * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huM 3)
            have hb' : (12 * a * u * v ^ 2).natAbs ≤ 12 * a.natAbs * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
              calc 12 * a.natAbs * u.natAbs * v.natAbs ^ 2
                  ≤ 12 * a.natAbs * M * M ^ 2 :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ huM) (Nat.pow_le_pow_left hvM 2)
                _ = 12 * a.natAbs * M ^ 3 := by ring
            have := htri (16 * u ^ 3) (12 * a * u * v ^ 2)
            linarith
          have h3 : (5 * a * u ^ 2 * v - 3 * a ^ 2 * v ^ 3).natAbs ≤ (5 * a.natAbs + 3 * a.natAbs ^ 2) * M ^ 3 := by
            have ha' : (5 * a * u ^ 2 * v).natAbs ≤ 5 * a.natAbs * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
              calc 5 * a.natAbs * u.natAbs ^ 2 * v.natAbs
                  ≤ 5 * a.natAbs * M ^ 2 * M :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huM 2)) hvM
                _ = 5 * a.natAbs * M ^ 3 := by ring
            have hb' : (3 * a ^ 2 * v ^ 3).natAbs ≤ 3 * a.natAbs ^ 2 * M ^ 3 := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
              exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvM 3)
            have := hsub (5 * a * u ^ 2 * v) (3 * a ^ 2 * v ^ 3)
            linarith
          have h4 : 16 * M ^ 7 ≤ (16 + 17 * a.natAbs + 3 * a.natAbs ^ 2) * M ^ 3 * K := by
            rw [← h1, ← hbez_u]
            calc _ ≤ ((16 * u ^ 3 + 12 * a * u * v ^ 2) * F).natAbs +
                      ((5 * a * u ^ 2 * v - 3 * a ^ 2 * v ^ 3) * G).natAbs := htri _ _
              _ = (16 * u ^ 3 + 12 * a * u * v ^ 2).natAbs * F.natAbs +
                  (5 * a * u ^ 2 * v - 3 * a ^ 2 * v ^ 3).natAbs * G.natAbs := by
                  rw [Int.natAbs_mul, Int.natAbs_mul]
              _ ≤ ((16 + 12 * a.natAbs) * M ^ 3) * K + ((5 * a.natAbs + 3 * a.natAbs ^ 2) * M ^ 3) * K :=
                  Nat.add_le_add (Nat.mul_le_mul h2 hFK) (Nat.mul_le_mul h3 hGK)
              _ = (16 + 17 * a.natAbs + 3 * a.natAbs ^ 2) * M ^ 3 * K := by ring
          have hcoeff : 16 + 17 * a.natAbs + 3 * a.natAbs ^ 2 ≤ 36 * a.natAbs ^ 2 := by
            have ha_sq : a.natAbs ≤ a.natAbs ^ 2 := Nat.le_self_pow (by norm_num) _
            omega
          exact h4.trans (Nat.mul_le_mul_right K (Nat.mul_le_mul_right (M ^ 3) hcoeff))
      have hM3_pos : 0 < M ^ 3 := pow_pos (ratHeight_pos x) 3
      have hM4 : 16 * M ^ 4 ≤ 36 * a.natAbs ^ 2 * K := by
        apply Nat.le_of_mul_le_mul_right _ hM3_pos
        calc 16 * M ^ 4 * M ^ 3 = 16 * M ^ 7 := by ring
          _ ≤ 36 * a.natAbs ^ 2 * M ^ 3 * K := hM7
          _ = 36 * a.natAbs ^ 2 * K * M ^ 3 := by ring
      have hfin : M ^ 4 ≤ 36 * a.natAbs ^ 5 * ratHeight q := by
        have h1 : 16 * M ^ 4 ≤ 16 * (36 * a.natAbs ^ 5 * ratHeight q) := by
          calc 16 * M ^ 4 ≤ 36 * a.natAbs ^ 2 * K := hM4
            _ = 36 * a.natAbs ^ 2 * (g * ratHeight q) := by rw [hfg_eq]
            _ ≤ 36 * a.natAbs ^ 2 * (16 * a.natAbs ^ 3 * ratHeight q) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg_le)
            _ = 16 * (36 * a.natAbs ^ 5 * ratHeight q) := by ring
        omega
      exact hfin.trans (Nat.mul_le_mul_right _ (le_max_left _ _))

private lemma ptHeight_add_le (a : ℤ) (Q : (curveA a).Point) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : (curveA a).Point, ptHeight (P + Q) ≤ C * (ptHeight P) ^ 2 := by
  cases Q with
  | zero =>
    refine ⟨1, le_rfl, fun P => ?_⟩
    change ptHeight (P + 0) ≤ 1 * (ptHeight P) ^ 2
    rw [add_zero, one_mul]
    exact Nat.le_self_pow (by norm_num) _
  | some x₀ y₀ h0 =>
    let u₀ : ℤ := x₀.num
    let v₀ : ℕ := x₀.den
    let w₀ : ℤ := y₀.num
    let d₀ : ℕ := y₀.den
    let C_gen : ℕ :=
      max (d₀ * (v₀ + u₀.natAbs) ^ 2)
        (d₀ * (u₀.natAbs + a.natAbs * v₀) * (v₀ + u₀.natAbs) +
          2 * (1 + a.natAbs) * w₀.natAbs * v₀ ^ 2)
    let C : ℕ := max 1 (max C_gen (max (ptHeight (Point.some x₀ y₀ h0))
      (ptHeight (Point.some x₀ y₀ h0 + Point.some x₀ y₀ h0))))
    refine ⟨C, le_max_left _ _, fun P => ?_⟩
    cases P with
    | zero =>
      change ptHeight (0 + Point.some x₀ y₀ h0) ≤ C * 1 ^ 2
      rw [zero_add, one_pow, mul_one]
      exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    | some x y hns =>
      by_cases hxeq : x = x₀
      · subst hxeq
        by_cases hyneg : y = (curveA a).negY x y₀
        · rw [Point.add_of_Y_eq rfl hyneg]
          change 1 ≤ C * (ratHeight x) ^ 2
          have h1 : 1 ≤ C := le_max_left _ _
          have h2 : 1 ≤ (ratHeight x) ^ 2 := Nat.one_le_pow 2 _ (ratHeight_pos x)
          nlinarith
        · have hy12 : y = y₀ := by
            have e1 := curveA_eq hns; have e2 := curveA_eq h0
            have hsq : (y - y₀) * (y + y₀) = 0 := by linarith
            rcases mul_eq_zero.mp hsq with h | h
            · linarith
            · exfalso; apply hyneg; rw [curveA_negY]; linarith
          subst hy12
          have hle : ptHeight (Point.some x y hns + Point.some x y hns) ≤ C :=
            (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
          have h2 : 1 ≤ (ptHeight (Point.some x y hns)) ^ 2 :=
            Nat.one_le_pow 2 _ (ptHeight_pos _)
          nlinarith
      · have hxy : ¬ (x = x₀ ∧ y = (curveA a).negY x₀ y₀) := fun h => hxeq h.1
        rw [Point.add_some hxy]
        change ratHeight ((curveA a).addX x x₀ ((curveA a).slope x x₀ y y₀)) ≤ C * (ratHeight x) ^ 2
        have heq := curveA_eq hns
        have heq0 := curveA_eq h0
        have hx_add : (curveA a).addX x x₀ ((curveA a).slope x x₀ y y₀) =
            ((x * x₀ + (a : ℚ)) * (x + x₀) - 2 * y * y₀) / (x - x₀) ^ 2 := by
          rw [slope_of_X_ne hxeq]
          simp only [addX, curveA]
          have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxeq
          field_simp [hne]
          linear_combination heq + heq0
        obtain ⟨e, he_pos, hv_sq, hd_cube, hnum_eq⟩ := curveA_den_cube_eq_sq heq
        set u : ℤ := x.num
        set v : ℕ := x.den
        set w : ℤ := y.num
        set M : ℕ := ratHeight x
        have huM : u.natAbs ≤ M := le_max_left _ _
        have hvM : v ≤ M := le_max_right _ _
        have hew_bound : (e * w.natAbs) ≤ (1 + a.natAbs) * M ^ 2 := by
          have hsq : (e * w.natAbs) ^ 2 ≤ ((1 + a.natAbs) * M ^ 2) ^ 2 := by
            have h1 : w.natAbs ^ 2 = u.natAbs * (u ^ 2 + a * (v : ℤ) ^ 2).natAbs := by
              have := congrArg Int.natAbs hnum_eq
              simpa [Int.natAbs_pow, Int.natAbs_mul] using this
            have h2 : (u ^ 2 + a * (v : ℤ) ^ 2).natAbs ≤ (1 + a.natAbs) * M ^ 2 := by
              have htri := Int.natAbs_add_le (u ^ 2) (a * (v : ℤ) ^ 2)
              have hu2 : (u ^ 2).natAbs ≤ M ^ 2 := by
                rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left huM 2
              have hv2 : (a * (v : ℤ) ^ 2).natAbs ≤ a.natAbs * M ^ 2 := by
                rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
                exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hvM 2)
              nlinarith
            calc (e * w.natAbs) ^ 2 = e ^ 2 * w.natAbs ^ 2 := by ring
              _ = v * (u.natAbs * (u ^ 2 + a * (v : ℤ) ^ 2).natAbs) := by rw [← hv_sq, h1]
              _ ≤ M * (M * ((1 + a.natAbs) * M ^ 2)) :=
                  Nat.mul_le_mul hvM (Nat.mul_le_mul huM h2)
              _ = (1 + a.natAbs) * M ^ 4 := by ring
              _ ≤ (1 + a.natAbs) ^ 2 * M ^ 4 :=
                  Nat.mul_le_mul_right (M ^ 4) (Nat.le_self_pow (by norm_num : 2 ≠ 0) (1 + a.natAbs))
              _ = ((1 + a.natAbs) * M ^ 2) ^ 2 := by ring
          exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
        let N : ℤ := (d₀ : ℤ) * (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)) * (u * (v₀ : ℤ) + u₀ * (v : ℤ)) -
            2 * ((e : ℤ) * w) * w₀ * (v₀ : ℤ) ^ 2
        let D : ℤ := (d₀ : ℤ) * (u * (v₀ : ℤ) - u₀ * (v : ℤ)) ^ 2
        have hD_ne : D ≠ 0 := by
          dsimp only [D]
          refine mul_ne_zero (Nat.cast_ne_zero.mpr y₀.den_ne_zero) (pow_ne_zero 2 ?_)
          intro h0
          apply hxeq
          rw [← x.num_div_den, ← x₀.num_div_den]
          have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
          have hv0Q : (v₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₀.den_ne_zero
          field_simp [hvQ, hv0Q]
          have h0Q : ((u * (v₀ : ℤ) - u₀ * (v : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast h0
          push_cast at h0Q; linarith
        have hfrac : ((x * x₀ + (a : ℚ)) * (x + x₀) - 2 * y * y₀) / (x - x₀) ^ 2 =
            (N : ℚ) / (D : ℚ) := by
          have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
          have hv0Q : (v₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₀.den_ne_zero
          have hd0Q : (d₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y₀.den_ne_zero
          have heQ : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
          have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hxeq
          have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
          have hx_q : x = (u : ℚ) / (v : ℚ) := x.num_div_den.symm
          have hx0_q : x₀ = (u₀ : ℚ) / (v₀ : ℚ) := x₀.num_div_den.symm
          have hy_q : y = (w : ℚ) / ((e : ℚ) ^ 3) := by
            have := y.num_div_den.symm
            rw [hd_cube] at this; push_cast at this; exact this
          have hy0_q : y₀ = (w₀ : ℚ) / (d₀ : ℚ) := y₀.num_div_den.symm
          have hv_e : (v : ℚ) = (e : ℚ) ^ 2 := by exact_mod_cast hv_sq
          rw [hx_q, hx0_q, hy_q, hy0_q]
          dsimp only [N, D]; push_cast
          rw [hv_e]
          have hsub_ne : (u : ℚ) * (v₀ : ℚ) - (u₀ : ℚ) * (e : ℚ) ^ 2 ≠ 0 := by
            intro h0; apply hDQ; dsimp only [D]; push_cast; rw [hv_e]; rw [h0]; ring
          have hden1 : ((u : ℚ) / (e : ℚ) ^ 2 - (u₀ : ℚ) / (v₀ : ℚ)) ^ 2 ≠ 0 := by
            rw [← hv_e, ← hx_q, ← hx0_q]; exact pow_ne_zero 2 hne
          have hden2 : (d₀ : ℚ) * ((u : ℚ) * (v₀ : ℚ) - (u₀ : ℚ) * (e : ℚ) ^ 2) ^ 2 ≠ 0 :=
            mul_ne_zero hd0Q (pow_ne_zero 2 hsub_ne)
          rw [div_eq_div_iff hden1 hden2]
          field_simp [heQ, hv0Q, hd0Q]
        rw [hx_add, hfrac]
        have hrat := ratHeight_div_le N D hD_ne
        have hD_le : D.natAbs ≤ C_gen * M ^ 2 := by
          have hsub : (u * (v₀ : ℤ) - u₀ * (v : ℤ)).natAbs ≤ (v₀ + u₀.natAbs) * M := by
            have h1 := Int.natAbs_add_le (u * (v₀ : ℤ)) (-(u₀ * (v : ℤ)))
            simp only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast] at h1
            have h2 : (u * (v₀ : ℤ) - u₀ * (v : ℤ)).natAbs ≤ u.natAbs * v₀ + u₀.natAbs * v := by
              simpa [sub_eq_add_neg] using h1
            have hm1 : u.natAbs * v₀ ≤ M * v₀ := Nat.mul_le_mul_right v₀ huM
            have hm2 : u₀.natAbs * v ≤ u₀.natAbs * M := Nat.mul_le_mul_left u₀.natAbs hvM
            calc (u * (v₀ : ℤ) - u₀ * (v : ℤ)).natAbs ≤ u.natAbs * v₀ + u₀.natAbs * v := h2
              _ ≤ M * v₀ + u₀.natAbs * M := Nat.add_le_add hm1 hm2
              _ = (v₀ + u₀.natAbs) * M := by ring
          have hD1 : D.natAbs ≤ d₀ * (v₀ + u₀.natAbs) ^ 2 * M ^ 2 := by
            dsimp only [D]
            rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
            calc d₀ * (u * (v₀ : ℤ) - u₀ * (v : ℤ)).natAbs ^ 2
                ≤ d₀ * ((v₀ + u₀.natAbs) * M) ^ 2 := Nat.mul_le_mul_left d₀ (Nat.pow_le_pow_left hsub 2)
              _ = d₀ * (v₀ + u₀.natAbs) ^ 2 * M ^ 2 := by ring
          exact hD1.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
        have hN_le : N.natAbs ≤ C_gen * M ^ 2 := by
          have htri1 : (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)).natAbs ≤ (u₀.natAbs + a.natAbs * v₀) * M := by
            have h1 := Int.natAbs_add_le (u * u₀) (a * (v : ℤ) * (v₀ : ℤ))
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
            have hm1 : u.natAbs * u₀.natAbs ≤ M * u₀.natAbs := Nat.mul_le_mul_right u₀.natAbs huM
            have hm2 : a.natAbs * v * v₀ ≤ a.natAbs * M * v₀ :=
              Nat.mul_le_mul_right v₀ (Nat.mul_le_mul_left a.natAbs hvM)
            calc (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)).natAbs
                ≤ u.natAbs * u₀.natAbs + a.natAbs * v * v₀ := h1
              _ ≤ M * u₀.natAbs + a.natAbs * M * v₀ := Nat.add_le_add hm1 hm2
              _ = (u₀.natAbs + a.natAbs * v₀) * M := by ring
          have htri2 : (u * (v₀ : ℤ) + u₀ * (v : ℤ)).natAbs ≤ (v₀ + u₀.natAbs) * M := by
            have h1 := Int.natAbs_add_le (u * (v₀ : ℤ)) (u₀ * (v : ℤ))
            simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
            have hm1 : u.natAbs * v₀ ≤ M * v₀ := Nat.mul_le_mul_right v₀ huM
            have hm2 : u₀.natAbs * v ≤ u₀.natAbs * M := Nat.mul_le_mul_left u₀.natAbs hvM
            calc (u * (v₀ : ℤ) + u₀ * (v : ℤ)).natAbs
                ≤ u.natAbs * v₀ + u₀.natAbs * v := h1
              _ ≤ M * v₀ + u₀.natAbs * M := Nat.add_le_add hm1 hm2
              _ = (v₀ + u₀.natAbs) * M := by ring
          have ht1 : ((d₀ : ℤ) * (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)) * (u * (v₀ : ℤ) + u₀ * (v : ℤ))).natAbs ≤
              d₀ * (u₀.natAbs + a.natAbs * v₀) * (v₀ + u₀.natAbs) * M ^ 2 := by
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
            calc _ ≤ d₀ * ((u₀.natAbs + a.natAbs * v₀) * M) * ((v₀ + u₀.natAbs) * M) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left d₀ htri1) htri2
              _ = d₀ * (u₀.natAbs + a.natAbs * v₀) * (v₀ + u₀.natAbs) * M ^ 2 := by ring
          have ht2 : (2 * ((e : ℤ) * w) * w₀ * (v₀ : ℤ) ^ 2).natAbs ≤
              2 * (1 + a.natAbs) * w₀.natAbs * v₀ ^ 2 * M ^ 2 := by
            simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
            have h2 : (2 : ℤ).natAbs = 2 := rfl
            rw [h2]
            calc 2 * (e * w.natAbs) * w₀.natAbs * v₀ ^ 2
                ≤ 2 * ((1 + a.natAbs) * M ^ 2) * w₀.natAbs * v₀ ^ 2 :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hew_bound))
              _ = 2 * (1 + a.natAbs) * w₀.natAbs * v₀ ^ 2 * M ^ 2 := by ring
          have hN1 : N.natAbs ≤ (d₀ * (u₀.natAbs + a.natAbs * v₀) * (v₀ + u₀.natAbs) +
              2 * (1 + a.natAbs) * w₀.natAbs * v₀ ^ 2) * M ^ 2 := by
            have hsub := Int.natAbs_add_le
              ((d₀ : ℤ) * (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)) * (u * (v₀ : ℤ) + u₀ * (v : ℤ)))
              (-(2 * ((e : ℤ) * w) * w₀ * (v₀ : ℤ) ^ 2))
            rw [Int.natAbs_neg] at hsub
            have hN' : N.natAbs ≤
                ((d₀ : ℤ) * (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)) * (u * (v₀ : ℤ) + u₀ * (v : ℤ))).natAbs +
                (2 * ((e : ℤ) * w) * w₀ * (v₀ : ℤ) ^ 2).natAbs := by
              dsimp only [N]; rw [sub_eq_add_neg]; exact hsub
            calc N.natAbs
                ≤ ((d₀ : ℤ) * (u * u₀ + a * (v : ℤ) * (v₀ : ℤ)) * (u * (v₀ : ℤ) + u₀ * (v : ℤ))).natAbs +
                  (2 * ((e : ℤ) * w) * w₀ * (v₀ : ℤ) ^ 2).natAbs := hN'
              _ ≤ d₀ * (u₀.natAbs + a.natAbs * v₀) * (v₀ + u₀.natAbs) * M ^ 2 +
                  2 * (1 + a.natAbs) * w₀.natAbs * v₀ ^ 2 * M ^ 2 := Nat.add_le_add ht1 ht2
              _ = (d₀ * (u₀.natAbs + a.natAbs * v₀) * (v₀ + u₀.natAbs) +
                  2 * (1 + a.natAbs) * w₀.natAbs * v₀ ^ 2) * M ^ 2 := by ring
          exact hN1.trans (Nat.mul_le_mul_right _ (le_max_right _ _))
        have hCgen : C_gen ≤ C := (le_max_left _ _).trans (le_max_right _ _)
        exact hrat.trans ((max_le hN_le hD_le).trans (Nat.mul_le_mul_right _ hCgen))

private lemma finite_curveA_point (a : ℤ) (ha : a ≠ 0) :
    Module.Finite ℤ (curveA a).Point := by
  classical
  let E := (curveA a).Point
  let twoE : Submodule ℤ E := LinearMap.range ((2 : ℤ) • LinearMap.id : E →ₗ[ℤ] E)
  have hfin : Finite (E ⧸ twoE) := by
    have h4a : -4 * a ≠ 0 := mul_ne_zero (by norm_num) ha
    have hfin1 : Finite (alphaA a ha).range := by
      let proj1 : (alphaA a ha).range → ZMod 2 × (a.natAbs.primeFactors → ZMod 2) :=
        fun c => (c.1.1, fun p => c.1.2 p.1)
      refine Finite.of_injective proj1 ?_
      intro c₁ c₂ hEq
      dsimp only [proj1] at hEq
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hEq
      apply Subtype.ext
      obtain ⟨P₁, hP₁⟩ := c₁.2; obtain ⟨P₂, hP₂⟩ := c₂.2
      ext
      · exact hfst
      · rename_i p
        by_cases hp : p ∈ a.natAbs.primeFactors
        · exact congrFun hsnd ⟨p, hp⟩
        · rw [← hP₁, ← hP₂, alphaA_support ha P₁ p hp, alphaA_support ha P₂ p hp]
    have hfin2 : Finite (alphaA (-4 * a) h4a).range := by
      let proj2 : (alphaA (-4 * a) h4a).range → ZMod 2 × ((-4 * a).natAbs.primeFactors → ZMod 2) :=
        fun c => (c.1.1, fun p => c.1.2 p.1)
      refine Finite.of_injective proj2 ?_
      intro c₁ c₂ hEq
      dsimp only [proj2] at hEq
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hEq
      apply Subtype.ext
      obtain ⟨P₁, hP₁⟩ := c₁.2; obtain ⟨P₂, hP₂⟩ := c₂.2
      ext
      · exact hfst
      · rename_i p
        by_cases hp : p ∈ (-4 * a).natAbs.primeFactors
        · exact congrFun hsnd ⟨p, hp⟩
        · rw [← hP₁, ← hP₂, alphaA_support h4a P₁ p hp, alphaA_support h4a P₂ p hp]
    have hs_ex : ∀ c : (alphaA a ha).range, ∃ P : E, alphaA a ha P = c.1 := fun c => c.2
    choose s hs using hs_ex
    have ht_ex : ∀ c : (alphaA (-4 * a) h4a).range, ∃ Q : (curveA (-4 * a)).Point,
        alphaA (-4 * a) h4a Q = c.1 := fun c => c.2
    choose t ht using ht_ex
    let Ψ : (alphaA a ha).range × (alphaA (-4 * a) h4a).range → (E ⧸ twoE) :=
      fun p => twoE.mkQ (s p.1 + phiHatA a ha (t p.2))
    refine Finite.of_surjective Ψ ?_
    intro x; obtain ⟨P, rfl⟩ := twoE.mkQ_surjective x
    let c₁ : (alphaA a ha).range := ⟨alphaA a ha P, ⟨P, rfl⟩⟩
    have hker1 : P - s c₁ ∈ (alphaA a ha).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hs c₁, sub_self]
    obtain ⟨Q, hQ⟩ := ker_alphaA_le_range_phiHatA a ha hker1
    let c₂ : (alphaA (-4 * a) h4a).range := ⟨alphaA (-4 * a) h4a Q, ⟨Q, rfl⟩⟩
    have hker2 : Q - t c₂ ∈ (alphaA (-4 * a) h4a).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ht c₂, sub_self]
    obtain ⟨R, hR⟩ := ker_alphaA_dual_le_range_phiA a ha hker2
    refine ⟨(c₁, c₂), ?_⟩
    dsimp only [Ψ]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-R, ?_⟩
    change (2 : ℤ) • (-R) = (s c₁ + phiHatA a ha (t c₂)) - P
    have h2R : phiHatA a ha (Q - t c₂) = R + R := by rw [← hR, phiHatA_comp_phiA]
    rw [map_sub, hQ] at h2R
    have hneg : -(R + R) = -(P - s c₁ - phiHatA a ha (t c₂)) := congrArg Neg.neg h2R.symm
    rw [two_zsmul]
    calc -R + -R = -(R + R) := by abel
      _ = -(P - s c₁ - phiHatA a ha (t c₂)) := hneg
      _ = (s c₁ + phiHatA a ha (t c₂)) - P := by abel
  let _ : Fintype (E ⧸ twoE) := Fintype.ofFinite _
  choose rep hrep using twoE.mkQ_surjective
  let S : Finset E := Finset.univ.image rep
  choose C_add hC_pos hC_add using fun Q : E => ptHeight_add_le a (-Q)
  let C₁ : ℕ := 1 + S.sup C_add
  have hC₁ : ∀ Q ∈ S, ∀ P : E, ptHeight (P - Q) ≤ C₁ * (ptHeight P) ^ 2 := by
    intro Q hQ P
    rw [sub_eq_add_neg]
    exact (hC_add Q P).trans (Nat.mul_le_mul_right _ (by
      have := Finset.le_sup (f := C_add) hQ; omega))
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := ptHeight_two_smul_ge a ha
  let B : ℕ := C₁ * C₂ + 1
  let T_low : Finset E := (finite_ptHeight_le a B).toFinset
  let T : Finset E := T_low ∪ S
  rw [Module.finite_def]
  refine ⟨T, ?_⟩
  rw [eq_top_iff]
  intro P _
  have hgen : ∀ m : ℕ, ∀ P : E, ptHeight P = m → P ∈ Submodule.span ℤ (T : Set E) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro P hm
      by_cases hle : ptHeight P ≤ B
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_left S
          ((Set.Finite.mem_toFinset _).mpr hle)))
      · let Q : E := rep (twoE.mkQ P)
        have hQ_mem : Q ∈ S := Finset.mem_image_of_mem rep (Finset.mem_univ _)
        have hdiff : P - Q ∈ twoE := by
          rw [← Submodule.Quotient.eq]
          exact (hrep (twoE.mkQ P)).symm
        obtain ⟨R, hR⟩ := hdiff
        have hR_eq : R + R = P - Q := by
          have : (2 : ℤ) • R = P - Q := hR
          rwa [two_zsmul] at this
        have hR_lt : ptHeight R < ptHeight P := by
          have h4 : (ptHeight R) ^ 4 < (ptHeight P) ^ 4 := by
            have hP_gt : C₁ * C₂ + 1 < ptHeight P := by omega
            have hP_pos : 0 < ptHeight P := ptHeight_pos P
            have hP_ge2 : 2 ≤ ptHeight P := by omega
            have hP3_pos : 0 < (ptHeight P) ^ 3 := pow_pos hP_pos 3
            calc (ptHeight R) ^ 4 ≤ C₂ * ptHeight (R + R) := hC₂ R
              _ = C₂ * ptHeight (P - Q) := by rw [hR_eq]
              _ ≤ C₂ * (C₁ * (ptHeight P) ^ 2) := Nat.mul_le_mul_left C₂ (hC₁ Q hQ_mem P)
              _ = (C₁ * C₂) * (ptHeight P) ^ 2 := by ring
              _ < (ptHeight P) * (ptHeight P) ^ 2 :=
                  Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hP_pos 2)
              _ = (ptHeight P) ^ 3 := by ring
              _ < (ptHeight P) ^ 4 := by
                  have : (ptHeight P) ^ 3 * 1 < (ptHeight P) ^ 3 * ptHeight P :=
                    Nat.mul_lt_mul_of_pos_left (by omega) hP3_pos
                  simpa [pow_succ] using this
          by_contra hge
          exact absurd (Nat.pow_le_pow_left (not_lt.mp hge) 4) (not_le.mpr h4)
        have hR_span : R ∈ Submodule.span ℤ (T : Set E) := ih (ptHeight R) (hm ▸ hR_lt) R rfl
        have hQ_span : Q ∈ Submodule.span ℤ (T : Set E) :=
          Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right T_low hQ_mem))
        have hP_eq : P = Q + (R + R) := by rw [hR_eq]; abel
        rw [hP_eq]
        exact Submodule.add_mem _ hQ_span (Submodule.add_mem _ hR_span hR_span)
  exact hgen (ptHeight P) P rfl

/- ### Part 6: Trivial 5-torsion and rank/quotient cardinalities -/

private lemma no_rat_root_psi5_A (u : ℚ) :
    5 * u ^ 6 + 62 * u ^ 5 - 105 * u ^ 4 - 300 * u ^ 3 - 125 * u ^ 2 - 50 * u + 1 ≠ 0 := by
  intro hu
  set p : ℤ := u.num
  set q : ℤ := (u.den : ℤ)
  have hq_nat : u.den ≠ 0 := u.den_ne_zero
  have hq_rat : (q : ℚ) ≠ 0 := by dsimp only [q]; exact_mod_cast hq_nat
  have hu_eq : u = (p : ℚ) / (q : ℚ) := by simpa [p, q] using u.num_div_den.symm
  rw [hu_eq] at hu
  have hmul :
      ((5 * p ^ 6 + 62 * p ^ 5 * q - 105 * p ^ 4 * q ^ 2 - 300 * p ^ 3 * q ^ 3 -
        125 * p ^ 2 * q ^ 4 - 50 * p * q ^ 5 + q ^ 6 : ℤ) : ℚ) = 0 := by
    push_cast
    have h0 : (5 * ((p : ℚ) / (q : ℚ)) ^ 6 + 62 * ((p : ℚ) / (q : ℚ)) ^ 5 -
        105 * ((p : ℚ) / (q : ℚ)) ^ 4 - 300 * ((p : ℚ) / (q : ℚ)) ^ 3 -
        125 * ((p : ℚ) / (q : ℚ)) ^ 2 - 50 * ((p : ℚ) / (q : ℚ)) + 1) * (q : ℚ) ^ 6 = 0 := by
      rw [hu, zero_mul]
    field_simp [hq_rat] at h0
    linarith
  have hint :
      5 * p ^ 6 + 62 * p ^ 5 * q - 105 * p ^ 4 * q ^ 2 - 300 * p ^ 3 * q ^ 3 -
        125 * p ^ 2 * q ^ 4 - 50 * p * q ^ 5 + q ^ 6 = 0 :=
    Int.cast_eq_zero.mp hmul
  have hp_dvd_q6 : p.natAbs ∣ u.den ^ 6 := by
    have hZ : p ∣ q ^ 6 :=
      ⟨-(5 * p ^ 5 + 62 * p ^ 4 * q - 105 * p ^ 3 * q ^ 2 - 300 * p ^ 2 * q ^ 3 -
        125 * p * q ^ 4 - 50 * q ^ 5), by linarith⟩
    simpa [q, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hZ
  have hq_dvd_5p6 : u.den ∣ 5 * p.natAbs ^ 6 := by
    have hZ : q ∣ 5 * p ^ 6 :=
      ⟨-(62 * p ^ 5 - 105 * p ^ 4 * q - 300 * p ^ 3 * q ^ 2 - 125 * p ^ 2 * q ^ 3 -
        50 * p * q ^ 4 + q ^ 5), by linarith⟩
    simpa [q, Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hZ
  have hp1 : p.natAbs = 1 :=
    Nat.eq_one_of_dvd_one (by
      have hcop : Nat.Coprime p.natAbs (u.den ^ 6) := u.reduced.pow_right 6
      rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_q6)
  have hq5 : u.den ∣ 5 := (u.reduced.symm.pow_right 6).dvd_of_dvd_mul_right hq_dvd_5p6
  have hq_cases : u.den = 1 ∨ u.den = 5 := by
    have hle : u.den ≤ 5 := Nat.le_of_dvd (by norm_num) hq5
    have hpos : 0 < u.den := Nat.pos_of_ne_zero hq_nat
    interval_cases u.den <;> simp_all
  have hp_cases : p = 1 ∨ p = -1 := by
    rcases Int.natAbs_eq p with h | h <;> omega
  rcases hq_cases with hq | hq <;> rcases hp_cases with hp | hp <;>
    (simp [q, hq, hp] at hint)

private lemma five_torsion_eq_zero_curveA (a : ℤ) (ha : a ≠ 0) :
    ∀ P : (curveA a).Point, (5 : ℤ) • P = 0 → P = 0 := by
  have haQ : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha
  intro P h5
  cases P with
  | zero => rfl
  | some x y hns =>
    exfalso
    set P : (curveA a).Point := Point.some x y hns
    have hP_ne : P ≠ 0 := Point.some_ne_zero hns
    have heq : y ^ 2 = x ^ 3 + (a : ℚ) * x := curveA_eq hns
    have heq2 : y ^ 4 = (x ^ 3 + (a : ℚ) * x) ^ 2 := by
      linear_combination (y ^ 2 + x ^ 3 + (a : ℚ) * x) * heq
    have hy_ne : y ≠ 0 := by
      intro hy0
      have h2P0 : P + P = 0 := Point.add_self_of_Y_eq (by rw [curveA_negY, hy0]; ring)
      have h5_eq : (5 : ℤ) • P = (P + P) + (P + P) + P := by
        have : (5 : ℤ) = 2 + 2 + 1 := by norm_num
        rw [this, add_zsmul, add_zsmul, two_zsmul, one_zsmul]
      rw [h5_eq, h2P0, add_zero, zero_add] at h5
      exact hP_ne h5
    have hy_ne_neg : y ≠ (curveA a).negY x y := by
      rw [curveA_negY]; intro h; exact hy_ne (by linarith)
    set ℓ₂ : ℚ := (curveA a).slope x x y y
    set x₂ : ℚ := (curveA a).addX x x ℓ₂
    set y₂ : ℚ := (curveA a).addY x x y ℓ₂
    have h2P : P + P = Point.some x₂ y₂ (nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) :=
      Point.add_self_of_Y_ne (h₁ := hns) hy_ne_neg
    have hℓ₂ : ℓ₂ = (3 * x ^ 2 + (a : ℚ)) / (2 * y) := by
      dsimp only [ℓ₂]; rw [slope_of_Y_ne rfl hy_ne_neg, curveA_negY]; simp only [curveA]; ring
    have hx₂ : x₂ = (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) := by
      dsimp only [x₂, addX]; simp only [curveA]; rw [hℓ₂]
      have h4y : (4 * y ^ 2 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hy_ne)
      apply (mul_left_inj' h4y).mp
      have hl : (((3 * x ^ 2 + (a : ℚ)) / (2 * y)) ^ 2 + 0 * ((3 * x ^ 2 + (a : ℚ)) / (2 * y)) -
          0 - x - x) * (4 * y ^ 2) = (3 * x ^ 2 + (a : ℚ)) ^ 2 - 8 * x * y ^ 2 := by
        field_simp [hy_ne]; ring
      rw [hl, div_mul_cancel₀ _ h4y]
      linear_combination -8 * x * heq
    have hy₂ : y₂ = (x ^ 6 + 5 * (a : ℚ) * x ^ 4 - 5 * (a : ℚ) ^ 2 * x ^ 2 - (a : ℚ) ^ 3) / (8 * y ^ 3) := by
      dsimp only [y₂, addY, negAddY]; rw [curveA_negY]
      change -(ℓ₂ * (x₂ - x) + y) = _
      rw [hℓ₂, hx₂]
      have h8y : (8 * y ^ 3 : ℚ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hy_ne)
      apply (mul_left_inj' h8y).mp
      have hl : -((3 * x ^ 2 + (a : ℚ)) / (2 * y) * ((x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) - x) + y) *
          (8 * y ^ 3) =
          -(3 * x ^ 2 + (a : ℚ)) * (x ^ 2 - (a : ℚ)) ^ 2 + 4 * x * (3 * x ^ 2 + (a : ℚ)) * y ^ 2 -
            8 * y ^ 4 := by
        field_simp [hy_ne]; ring
      rw [hl, div_mul_cancel₀ _ h8y]
      linear_combination -8 * heq2 + 4 * x * (3 * x ^ 2 + (a : ℚ)) * heq
    have hx_ne_x₂ : x ≠ x₂ := by
      intro hxx
      have hor := (Point.X_eq_iff (h₁ := hns)
        (h₂ := nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2)).mp hxx
      rcases hor with hEq | hNeg
      · have hP2 : P = P + P := by rw [h2P]; exact hEq
        exact hP_ne (add_left_cancel (by rw [add_zero]; exact hP2)).symm
      · have h3P0 : (3 : ℤ) • P = 0 := by
          have hPneg : P = -(P + P) := by rw [h2P]; exact hNeg
          have h3eq : (3 : ℤ) • P = P + (P + P) := by
            have : (3 : ℤ) = 1 + 2 := by norm_num
            rw [this, add_zsmul, one_zsmul, two_zsmul]
          rw [h3eq]; nth_rw 1 [hPneg]; rw [neg_add_cancel]
        have hP0 : P = 0 := by
          have hlin : P = (2 : ℤ) • ((3 : ℤ) • P) - (5 : ℤ) • P := by
            rw [← mul_zsmul]
            have : (2 : ℤ) * 3 = 1 + 5 := by norm_num
            rw [this, add_zsmul, one_zsmul, add_sub_cancel_right]
          rw [hlin, h3P0, h5, zsmul_zero, sub_zero]
        exact hP_ne hP0
    have hxy₃ : ¬ (x = x₂ ∧ y = (curveA a).negY x₂ y₂) := fun h => hx_ne_x₂ h.1
    set ℓ₃ : ℚ := (curveA a).slope x x₂ y y₂
    set x₃ : ℚ := (curveA a).addX x x₂ ℓ₃
    have h3P : P + (P + P) =
        Point.some x₃ ((curveA a).addY x x₂ y ℓ₃)
          (nonsingular_add hns (nonsingular_add hns hns fun hxy => hy_ne_neg hxy.2) hxy₃) := by
      rw [h2P]; exact Point.add_some hxy₃
    have h3eq_neg2 : P + (P + P) = -(P + P) := by
      refine eq_neg_of_add_eq_zero_left ?_
      have h5_eq : (5 : ℤ) • P = (P + (P + P)) + (P + P) := by
        have : (5 : ℤ) = (1 + 2) + 2 := by norm_num
        rw [this, add_zsmul, add_zsmul, one_zsmul, two_zsmul]
      rw [← h5_eq]; exact h5
    have hx₃_eq_x₂ : x₃ = x₂ := by
      rw [h3P, h2P, Point.neg_some] at h3eq_neg2
      exact (Point.some.inj h3eq_neg2).1
    have hx_sub_x₂ : x - x₂ = (3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2) / (4 * y ^ 2) := by
      rw [hx₂]; field_simp [hy_ne]; linear_combination 4 * x * heq
    have hdx_ne : 3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2 ≠ 0 := by
      intro h0
      have : x - x₂ = 0 := by rw [hx_sub_x₂, h0]; ring
      exact sub_ne_zero.mpr hx_ne_x₂ this
    have hy_sub_y₂ : y - y₂ =
        (7 * x ^ 6 + 11 * (a : ℚ) * x ^ 4 + 13 * (a : ℚ) ^ 2 * x ^ 2 + (a : ℚ) ^ 3) / (8 * y ^ 3) := by
      rw [hy₂]; field_simp [hy_ne]; linear_combination 8 * heq2
    have hℓ₃ : ℓ₃ =
        (7 * x ^ 6 + 11 * (a : ℚ) * x ^ 4 + 13 * (a : ℚ) ^ 2 * x ^ 2 + (a : ℚ) ^ 3) /
          (2 * y * (3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2)) := by
      dsimp only [ℓ₃]
      rw [slope_of_X_ne hx_ne_x₂, hy_sub_y₂, hx_sub_x₂]
      field_simp [hy_ne, hdx_ne]; ring
    have hpsi5 :
        5 * x ^ 12 + 62 * (a : ℚ) * x ^ 10 - 105 * (a : ℚ) ^ 2 * x ^ 8 - 300 * (a : ℚ) ^ 3 * x ^ 6 -
          125 * (a : ℚ) ^ 4 * x ^ 4 - 50 * (a : ℚ) ^ 5 * x ^ 2 + (a : ℚ) ^ 6 = 0 := by
      have hdiff : x₃ - x₂ = 0 := sub_eq_zero.mpr hx₃_eq_x₂
      dsimp only [x₃, addX] at hdiff
      simp only [curveA] at hdiff
      rw [hℓ₃, hx₂] at hdiff
      have h0 :
          (7 * x ^ 6 + 11 * (a : ℚ) * x ^ 4 + 13 * (a : ℚ) ^ 2 * x ^ 2 + (a : ℚ) ^ 3) ^ 2 -
            4 * x * y ^ 2 * (3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2) ^ 2 -
            2 * (x ^ 2 - (a : ℚ)) ^ 2 * (3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2) ^ 2 = 0 := by
        set N : ℚ := 7 * x ^ 6 + 11 * (a : ℚ) * x ^ 4 + 13 * (a : ℚ) ^ 2 * x ^ 2 + (a : ℚ) ^ 3
        set D : ℚ := 3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2
        have hmul0 :
            ((N / (2 * y * D)) ^ 2 + 0 * (N / (2 * y * D)) - 0 -
              x - (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) - (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2)) *
            (4 * y ^ 2 * D ^ 2) = 0 := by
          rw [hdiff, zero_mul]
        have hl :
            ((N / (2 * y * D)) ^ 2 + 0 * (N / (2 * y * D)) - 0 -
              x - (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2) - (x ^ 2 - (a : ℚ)) ^ 2 / (4 * y ^ 2)) *
            (4 * y ^ 2 * D ^ 2) =
            N ^ 2 - 4 * x * y ^ 2 * D ^ 2 - 2 * (x ^ 2 - (a : ℚ)) ^ 2 * D ^ 2 := by
          field_simp [hy_ne, hdx_ne]; ring
        rw [← hl]; exact hmul0
      linear_combination -h0 - 4 * x * (3 * x ^ 4 + 6 * (a : ℚ) * x ^ 2 - (a : ℚ) ^ 2) ^ 2 * heq
    set u : ℚ := x ^ 2 / (a : ℚ)
    have hu : 5 * u ^ 6 + 62 * u ^ 5 - 105 * u ^ 4 - 300 * u ^ 3 - 125 * u ^ 2 - 50 * u + 1 = 0 := by
      dsimp only [u]; field_simp [haQ]; linarith
    exact no_rat_root_psi5_A u hu

private lemma finite_torsion_of_finite (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Finite (Submodule.torsion ℤ G) := by
  classical
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian T)
  obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ T)
  have hkill : ∀ x : T, ∃ m : ℕ, 0 < m ∧ (m : ℤ) • x = 0 := by
    intro x
    obtain ⟨a, ha⟩ := x.2
    have ha_ne : (a : ℤ) ≠ 0 := nonZeroDivisors.ne_zero a.2
    refine ⟨(a : ℤ).natAbs, Int.natAbs_pos.mpr ha_ne, Subtype.ext ?_⟩
    change ((a : ℤ).natAbs : ℤ) • x.1 = 0
    have ha' : (a : ℤ) • x.1 = 0 := ha
    rcases Int.natAbs_eq (a : ℤ) with hpos | hneg
    · rw [← hpos]; exact ha'
    · have hneg' : ((a : ℤ).natAbs : ℤ) = -(a : ℤ) := by linarith
      rw [hneg', neg_smul, ha', neg_zero]
  choose m hm_pos hm_kill using hkill
  let M : ℕ := ∏ x ∈ s, m x
  have hM_pos : 0 < M := Finset.prod_pos fun x _ => hm_pos x
  have hM_kill : ∀ x ∈ s, (M : ℤ) • x = 0 := by
    intro x hx
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m hx
    have hdZ : (M : ℤ) = (d : ℤ) * (m x : ℤ) := by
      have : M = d * m x := by dsimp only [M]; rw [hd, mul_comm]
      exact_mod_cast this
    rw [hdZ, mul_smul, hm_kill x, smul_zero]
  let f : (s → Fin M) → T := fun c => ∑ x : s, (c x : ℤ) • x.1
  refine Finite.of_surjective f ?_
  intro y
  obtain ⟨g, _, hg⟩ := Submodule.mem_span_finset.mp (show y ∈ Submodule.span ℤ (s : Set T) by rw [hs]; trivial)
  let c : s → Fin M := fun x => ⟨(g x.1 % (M : ℤ)).toNat, by
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have h1 : 0 ≤ g x.1 % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
    have h2 : g x.1 % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos _ hM_z
    omega⟩
  refine ⟨c, ?_⟩
  have hterm : ∀ x : s, (c x : ℤ) • x.1 = g x.1 • x.1 := by
    intro x
    have hM_z : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM_pos
    have hrem : (c x : ℤ) = g x.1 % (M : ℤ) := by
      change (((g x.1 % (M : ℤ)).toNat : ℕ) : ℤ) = g x.1 % (M : ℤ)
      have h1 : 0 ≤ g x.1 % (M : ℤ) := Int.emod_nonneg _ hM_z.ne'
      omega
    have hdiv : g x.1 = (M : ℤ) * (g x.1 / (M : ℤ)) + g x.1 % (M : ℤ) :=
      (Int.mul_ediv_add_emod (g x.1) (M : ℤ)).symm
    calc (c x : ℤ) • x.1 = (g x.1 % (M : ℤ)) • x.1 := by rw [hrem]
      _ = ((M : ℤ) * (g x.1 / (M : ℤ)) + g x.1 % (M : ℤ)) • x.1 := by
          rw [add_smul, mul_smul, smul_comm, hM_kill x.1 x.2, smul_zero, zero_add]
      _ = g x.1 • x.1 := by rw [← hdiv]
  calc ∑ x : s, (c x : ℤ) • x.1 = ∑ x : s, g x.1 • x.1 := Finset.sum_congr rfl fun x _ => hterm x
    _ = ∑ x ∈ s, g x • x := Finset.sum_coe_sort s (fun x => g x • x)
    _ = y := hg

private lemma two_pow_finrank_le_card_quot_two (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    2 ^ Module.finrank ℤ G ≤
      Nat.card (G ⧸ LinearMap.range ((2 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) := by
  let N : Submodule ℤ G := LinearMap.range ((2 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  let F := G ⧸ T
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 2) :=
    { toFun := fun g i => (b.equivFun (T.mkQ g) i : ZMod 2)
      map_add' := fun g₁ g₂ => by ext i; simp only [map_add, Pi.add_apply, Int.cast_add]
      map_smul' := fun c g => by
        ext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, RingHom.id_apply] }
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]; ext i
    change (φ ((2 : ℤ) • g)) i = 0
    rw [φ.map_smul]; simp [zsmul_eq_mul, h2z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 2) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ := T.mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v; ext i
    change (b.equivFun (T.mkQ g) i : ZMod 2) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have hfinQ : Finite (G ⧸ N) := by
    obtain ⟨s, hs⟩ := Module.finite_def.mp (inferInstance : Module.Finite ℤ G)
    let f : (s → Fin 2) → (G ⧸ N) := fun c => N.mkQ (∑ x : s, (c x : ℤ) • x.1)
    refine Finite.of_surjective f ?_
    intro y; obtain ⟨g, rfl⟩ := N.mkQ_surjective y
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp (show g ∈ Submodule.span ℤ (s : Set G) by rw [hs]; trivial)
    refine ⟨fun x => ⟨(c x.1 % 2).toNat, by omega⟩, ?_⟩
    dsimp only [f]
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine ⟨-(∑ x : s, (c x.1 / 2) • x.1), ?_⟩
    change (2 : ℤ) • (-(∑ x : s, (c x.1 / 2) • x.1)) = (∑ x : s, _ • x.1) - g
    rw [← hc, ← Finset.sum_coe_sort s (fun x => c x • x), smul_neg, Finset.smul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hrem : ((((c x.1 % 2).toNat : ℕ) : ℤ)) = c x.1 % 2 := by omega
    have hdiv : c x.1 = 2 * (c x.1 / 2) + c x.1 % 2 := (Int.mul_ediv_add_emod (c x.1) 2).symm
    rw [hrem, ← mul_smul, ← neg_smul, ← sub_smul]
    congr 1; linarith
  have hle := Nat.card_le_card_of_surjective ψ hsurj
  rw [Nat.card_eq_fintype_card (α := Fin r → ZMod 2), Fintype.card_fun, ZMod.card,
      Fintype.card_fin, hr] at hle
  exact hle

private lemma card_quot_five_eq_five_pow_finrank (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]
    (htors : ∀ g : G, (5 : ℤ) • g = 0 → g = 0) :
    Nat.card (G ⧸ LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)) =
      5 ^ Module.finrank ℤ G := by
  let N : Submodule ℤ G := LinearMap.range ((5 : ℤ) • LinearMap.id : G →ₗ[ℤ] G)
  let T : Submodule ℤ G := Submodule.torsion ℤ G
  have hT_fin : Finite T := finite_torsion_of_finite G
  let F := G ⧸ T
  have : Module.Finite ℤ F := inferInstance
  have : Module.IsTorsionFree ℤ F := Submodule.QuotientTorsion.instIsTorsionFree
  have : Module.Free ℤ F := Module.free_of_finite_type_torsion_free'
  let r : ℕ := Module.finrank ℤ F
  have hr : r = Module.finrank ℤ G := finrank_quotient_eq_of_le_torsion le_rfl
  let b : Module.Basis (Fin r) ℤ F := Module.finBasis ℤ F
  let φ : G →ₗ[ℤ] (Fin r → ZMod 5) :=
    { toFun := fun g i => (b.equivFun (T.mkQ g) i : ZMod 5)
      map_add' := fun g₁ g₂ => by ext i; simp only [map_add, Pi.add_apply, Int.cast_add]
      map_smul' := fun c g => by
        ext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul, Int.cast_mul, zsmul_eq_mul, RingHom.id_apply] }
  have h5z : (5 : ZMod 5) = 0 := by decide
  have hker : N ≤ LinearMap.ker φ := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]; ext i
    change (φ ((5 : ℤ) • g)) i = 0
    rw [φ.map_smul]; simp [zsmul_eq_mul, h5z]
  let ψ : (G ⧸ N) →ₗ[ℤ] (Fin r → ZMod 5) := N.liftQ φ hker
  have hsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨g, hg⟩ := T.mkQ_surjective (b.equivFun.symm (fun i => ((v i).val : ℤ)))
    refine ⟨N.mkQ g, ?_⟩
    change φ g = v; ext i
    change (b.equivFun (T.mkQ g) i : ZMod 5) = v i
    rw [hg, b.equivFun.apply_symm_apply]
    exact ZMod.natCast_zmod_val (v i)
  have h5T_surj : Function.Surjective (fun t : T => (5 : ℤ) • t) := by
    rw [← Finite.injective_iff_surjective]
    intro t₁ t₂ hEq
    have hsub : (5 : ℤ) • (t₁.1 - t₂.1) = 0 := by
      rw [smul_sub, sub_eq_zero]; exact congrArg Subtype.val hEq
    exact Subtype.ext (sub_eq_zero.mp (htors _ hsub))
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := N.mkQ_surjective x
    rw [LinearMap.mem_ker] at hx
    have hdvd : ∀ i : Fin r, (5 : ℤ) ∣ b.equivFun (T.mkQ g) i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (congrFun hx i)
    choose c hc using hdvd
    let y : F := b.equivFun.symm c
    have hTg : T.mkQ g = (5 : ℤ) • y := by
      apply b.equivFun.injective; ext i
      rw [map_smul, Pi.smul_apply, b.equivFun.apply_symm_apply, smul_eq_mul]; exact hc i
    obtain ⟨g', hg'⟩ := T.mkQ_surjective y
    have hsubT : g - (5 : ℤ) • g' ∈ T := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change T.mkQ (g - (5 : ℤ) • g') = 0
      rw [map_sub, map_smul, hg', hTg, sub_self]
    obtain ⟨t', ht'⟩ := h5T_surj ⟨g - (5 : ℤ) • g', hsubT⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨g' + t'.1, ?_⟩
    change (5 : ℤ) • (g' + t'.1) = g
    have ht'_val : (5 : ℤ) • t'.1 = g - (5 : ℤ) • g' := congrArg Subtype.val ht'
    rw [smul_add, ht'_val, add_sub_cancel]
  have hcard := Nat.card_congr (Equiv.ofBijective ψ ⟨hinj, hsurj⟩)
  rw [Nat.card_eq_fintype_card (α := Fin r → ZMod 5), Fintype.card_fun, ZMod.card,
      Fintype.card_fin, hr] at hcard
  exact hcard

/- ### Part 7: Prime-factor bound and main theorem -/

private lemma pow25_primeFactors_le (n : ℕ) (hn : 1 ≤ n) :
    ((25 ^ n.primeFactors.card : ℕ) : ℝ) ≤ (25 : ℝ) ^ (74 : ℕ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
  let S₁ := n.primeFactors.filter fun p => p < 74
  let S₂ := n.primeFactors.filter fun p => ¬ (p < 74)
  have hcard : n.primeFactors.card = S₁.card + S₂.card := by
    have hunion : S₁ ∪ S₂ = n.primeFactors := by
      ext p; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁_le : S₁.card ≤ 74 := by
    have hsub : S₁ ⊆ Finset.range 74 := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hS₂_pow : (25 ^ S₂.card) ^ 4 ≤ n ^ 3 := by
    have hprod_le : (25 ^ S₂.card) ^ 4 ≤ (∏ p ∈ S₂, p) ^ 3 := by
      calc (25 ^ S₂.card) ^ 4 = (25 ^ 4) ^ S₂.card := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ∏ _p ∈ S₂, 25 ^ 4 := by simp
        _ ≤ ∏ p ∈ S₂, p ^ 3 := Finset.prod_le_prod' fun p hp => by
            have hge : 74 ≤ p := not_lt.mp (Finset.mem_filter.mp hp).2
            calc 25 ^ 4 ≤ 74 ^ 3 := by norm_num
              _ ≤ p ^ 3 := Nat.pow_le_pow_left hge 3
        _ = (∏ p ∈ S₂, p) ^ 3 := Finset.prod_pow S₂ 3 (fun p => p)
    have hdvd : ∏ p ∈ S₂, p ∣ n := by
      have hsub : S₂ ⊆ n.primeFactors := Finset.filter_subset _ _
      exact (Finset.prod_dvd_prod_of_subset S₂ n.primeFactors id hsub).trans
        (Nat.prod_primeFactors_dvd n)
    exact hprod_le.trans (Nat.pow_le_pow_left (Nat.le_of_dvd (by omega) hdvd) 3)
  have hS₂_real : ((25 ^ S₂.card : ℕ) : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hpos_n : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hpowR : (((25 ^ S₂.card : ℕ) : ℝ)) ^ (4 : ℕ) ≤ ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hpos_n]
      have h34 : (3 / 4 : ℝ) * (4 : ℕ) = (3 : ℕ) := by norm_num
      rw [h34, Real.rpow_natCast]
      exact_mod_cast hS₂_pow
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (Real.rpow_nonneg hpos_n _) hpowR
  rw [hcard, pow_add, Nat.cast_mul]
  have hS₁_real : ((25 ^ S₁.card : ℕ) : ℝ) ≤ (25 : ℝ) ^ (74 : ℕ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hS₁_le
  exact mul_le_mul hS₁_real hS₂_real (Nat.cast_nonneg _) (by positivity)

end OMA.P_EllipticCurveRank_H1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve WeierstrassCurve.Affine
open OMA.P_EllipticCurveRank_H1 in
theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1.H1 := by
  refine ⟨125 * (25 : ℝ) ^ (74 : ℕ), fun E hB => ?_⟩
  have hA_ne : E.A ≠ 0 := by
    intro h0
    have hΔ := E.Δ_ne_zero
    rw [h0, hB] at hΔ
    exact hΔ (by norm_num)
  have hW_eq : E.toWeierstrass = curveA E.A := by
    simp [toWeierstrass, curveA, hB]
  -- Transport `Module.Finite`, `card_quot_two_le`, and `five_torsion_eq_zero` across `hW_eq`
  have hmain : ∀ (W : WeierstrassCurve.Affine ℚ), W = curveA E.A →
      (Nat.card (W.Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id : W.Point →ₗ[ℤ] W.Point)) : ℝ) ≤
      125 * (25 : ℝ) ^ (74 : ℕ) * ((E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) + 1) := by
    rintro W rfl
    have : Module.Finite ℤ (curveA E.A).Point := finite_curveA_point E.A hA_ne
    have h2pow := (two_pow_finrank_le_card_quot_two (curveA E.A).Point).trans
      (card_quot_two_le E.A hA_ne)
    have hrank_le : Module.finrank ℤ (curveA E.A).Point ≤ 2 * E.A.natAbs.primeFactors.card + 3 :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
    have hcard5 : Nat.card ((curveA E.A).Point ⧸
        LinearMap.range ((5 : ℤ) • LinearMap.id : (curveA E.A).Point →ₗ[ℤ] (curveA E.A).Point)) =
        5 ^ Module.finrank ℤ (curveA E.A).Point :=
      card_quot_five_eq_five_pow_finrank (curveA E.A).Point (five_torsion_eq_zero_curveA E.A hA_ne)
    have h5le : 5 ^ Module.finrank ℤ (curveA E.A).Point ≤
        125 * 25 ^ E.A.natAbs.primeFactors.card := by
      calc 5 ^ Module.finrank ℤ (curveA E.A).Point
          ≤ 5 ^ (2 * E.A.natAbs.primeFactors.card + 3) := Nat.pow_le_pow_right (by norm_num) hrank_le
        _ = 125 * (5 ^ 2) ^ E.A.natAbs.primeFactors.card := by rw [pow_add, pow_mul]; ring
        _ = 125 * 25 ^ E.A.natAbs.primeFactors.card := by norm_num
    have hA_pos : 1 ≤ E.A.natAbs := Int.natAbs_pos.mpr hA_ne
    have hpf := pow25_primeFactors_le E.A.natAbs hA_pos
    have hH_ge : (E.A.natAbs : ℝ) ^ (3 / 4 : ℝ) ≤ (E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) := by
      have hH_nat : E.A.natAbs ^ 3 ≤ E.naiveHeight := by
        dsimp only [naiveHeight]
        exact le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (le_max_left _ _)
      have hH_real : ((E.A.natAbs : ℝ) ^ (3 : ℕ)) ≤ (E.naiveHeight : ℝ) := by exact_mod_cast hH_nat
      have h1 : ((E.A.natAbs : ℝ) ^ (3 : ℕ)) ^ (1 / 4 : ℝ) ≤ (E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hH_real (by norm_num)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      have h34 : ((3 : ℕ) : ℝ) * (1 / 4 : ℝ) = 3 / 4 := by norm_num
      rw [h34] at h1
      exact h1
    rw [hcard5]
    calc ((5 ^ Module.finrank ℤ (curveA E.A).Point : ℕ) : ℝ)
        ≤ ((125 * 25 ^ E.A.natAbs.primeFactors.card : ℕ) : ℝ) := by exact_mod_cast h5le
      _ = 125 * ((25 ^ E.A.natAbs.primeFactors.card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ 125 * ((25 : ℝ) ^ (74 : ℕ) * (E.A.natAbs : ℝ) ^ (3 / 4 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hpf (by norm_num)
      _ = 125 * (25 : ℝ) ^ (74 : ℕ) * (E.A.natAbs : ℝ) ^ (3 / 4 : ℝ) := by ring
      _ ≤ 125 * (25 : ℝ) ^ (74 : ℕ) * ((E.naiveHeight : ℝ) ^ (1 / 4 : ℝ) + 1) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hmain E.toWeierstrass hW_eq
