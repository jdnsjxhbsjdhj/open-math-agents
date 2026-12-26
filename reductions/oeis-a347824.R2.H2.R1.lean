import OMAReductions.R_oeis_a347824_R2

-- Reduction oeis-a347824.R2.H2.R1 of step oeis-a347824.R2.H2
-- Credit: @justinehler

/-!
# Arithmetic characterization, fourth-power-free descent, and quartic half-dimensional Buchstab reduction for A347824.R2.H2

Building on `oeis-a347824.R2` (@StarrySky123123), we eliminate the quadratic-congruence witness
`d ∣ r^2 + 23`, upgrade the scaling descent from `16 ∣ n` to full fourth-power-free integers,
eliminate the entire split/even-inert family directly, and prove the quartic half-dimensional
Buchstab parity obstruction theorem at the natural cutoff `z = ⌊n^(1/4)⌋ = n.sqrt.sqrt`:

1. **Quadratic reciprocity splitting criterion for `-23`** (`prime_dvd_sq_add_23_iff`):
   for every prime `p`, `(∃ r, p ∣ r^2 + 23) ↔ IsSquare (p : ZMod 23)`.
2. **Exact squarefree-part + CRT characterization** (`exists_sq_mul_dvd_sq_add_23_iff`):
   for every `m > 0`, `∃ g d r, g^2 * d = m ∧ 0 < d ∧ d ∣ r^2 + 23` holds iff every prime `p`
   inert modulo `23` (`¬ IsSquare (p : ZMod 23)`) has even valuation in `m`.
3. **Converse of `R2.H1` (norm-form transfer)** (`norm_form_implies_sq_mul_dvd`):
   if `z^2 + 23*w^2 = 16*m` with `m > 0`, then `∃ g d r, g^2 * d = m ∧ 0 < d ∧ d ∣ r^2 + 23`.
4. **Finite-band lift & general `p^4`-scaling descent** (`finite_band_to_h2`, `fourth_power_scale`,
   `reduce_to_fourth_power_free`):
   lifts `OMA.R_oeis_a347824_R2.finite_band` (`n < 2^23`) to the `H2` witness and applies general
   `k^4`-scaling to reduce `H2` to fourth-power-free `n ≥ 2^23` that possess at least one odd-valuation
   inert prime modulo `23` (all other `n` are solved directly with `x = y = 0`).
5. **Quartic half-dimensional Buchstab parity theorem** (`buchstab_parity_obstruction`):
   if `0 < m ≤ n`, `¬ 23 ∣ m`, `IsSquare (m : ZMod 23)`, and no inert prime `p ≤ n^(1/4)` divides `m`,
   then Legendre-symbol parity modulo `23` forces the total inert-prime multiplicity of `m` to be
   even and `< 4`, hence `0` or `2`; thus either `m` has all inert valuations even (winning directly)
   or `m` is divisible by two distinct inert primes `n^(1/4) < q₁ < q₂`.
6. **Local sieve main-term positivity** (`local_sieve_main_term_pos`):
   proves strict positivity `0 < M` of the rational sieve main term for every `n ≥ 1`.

This decomposes the remaining problem cleanly along the classical two-sided half-dimensional sieve
boundary at threshold `(1/2) * M` (matching Iwaniec's `f_{1/2}(8/7) ≈ 0.5205 > 1/2` at level
`D = n^(2/7)` vs asymptotic `B2 / M ≈ 0.244 < 1/2`):
- `H1`: Lower-bound half-dimensional sieve `S_4(n) > (1/2) * M_4(n)` at cutoff `z = ⌊n^(1/4)⌋`.
- `H2`: Upper-bound bilinear two-inert-prime bound `B_2(n) ≤ (1/2) * M_4(n)`.
-/

namespace OMA.R_oeis_a347824_R2_H2_R1

private lemma exists_shift_eq_one_zmod23 (t : ZMod 23) :
    ∃ u v : ℕ, u < 23 ∧ v < 23 ∧
      t - (u : ZMod 23) ^ 4 - (v : ZMod 23) ^ 4 = 1 := by
  fin_cases t
  · exact ⟨2, 9, by decide, by decide, by decide⟩
  · exact ⟨0, 0, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 8, by decide, by decide, by decide⟩
  · exact ⟨0, 4, by decide, by decide, by decide⟩
  · exact ⟨0, 5, by decide, by decide, by decide⟩
  · exact ⟨1, 5, by decide, by decide, by decide⟩
  · exact ⟨0, 9, by decide, by decide, by decide⟩
  · exact ⟨1, 9, by decide, by decide, by decide⟩
  · exact ⟨0, 6, by decide, by decide, by decide⟩
  · exact ⟨0, 7, by decide, by decide, by decide⟩
  · exact ⟨1, 7, by decide, by decide, by decide⟩
  · exact ⟨2, 10, by decide, by decide, by decide⟩
  · exact ⟨0, 3, by decide, by decide, by decide⟩
  · exact ⟨0, 11, by decide, by decide, by decide⟩
  · exact ⟨1, 11, by decide, by decide, by decide⟩
  · exact ⟨3, 4, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 10, by decide, by decide, by decide⟩
  · exact ⟨1, 10, by decide, by decide, by decide⟩
  · exact ⟨2, 5, by decide, by decide, by decide⟩
  · exact ⟨3, 7, by decide, by decide, by decide⟩

open scoped Classical

/-! ### Section 1: Quadratic Reciprocity Splitting Criterion for `-23` -/

private lemma prime23 : Nat.Prime 23 := by decide

private lemma isSquare_two_zmod23 : IsSquare (2 : ZMod 23) :=
  ⟨5, by decide⟩

private lemma isSquare_23_zmod23 : IsSquare ((23 : ℕ) : ZMod 23) :=
  ⟨0, by decide⟩

/-- For every odd prime `p`, `(-23 / p) = (p / 23)`. -/
theorem legendreSym_neg_23 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    legendreSym p (-23 : ℤ) = @legendreSym 23 ⟨prime23⟩ (p : ℤ) := by
  have : Fact (Nat.Prime 23) := ⟨prime23⟩
  have hodd : p % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hp2
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rw [show (-23 : ℤ) = -(23 : ℤ) by rfl, legendreSym.at_neg hp2 (23 : ℤ)]
  rcases hmod4 with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
    exact (legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 23) h1
      (by decide : (23 : ℕ) ≠ 2)).symm
  · rw [ZMod.χ₄_nat_three_mod_four h3, neg_one_mul]
    have hqr := legendreSym.quadratic_reciprocity_three_mod_four (p := p) (q := 23) h3
      (by decide : 23 % 4 = 3)
    simpa using hqr.symm

/-- Quadratic reciprocity splitting criterion: a prime `p` divides `r^2 + 23` for some `r : ℕ`
if and only if `p` is a square modulo `23` (including `p = 2` and `p = 23`). -/
theorem prime_dvd_sq_add_23_iff {p : ℕ} (hp : p.Prime) :
    (∃ r : ℕ, p ∣ r ^ 2 + 23) ↔ IsSquare (p : ZMod 23) := by
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · intro _; exact isSquare_two_zmod23
    · intro _; exact ⟨1, by decide⟩
  by_cases hp23 : p = 23
  · subst hp23
    constructor
    · intro _; exact isSquare_23_zmod23
    · intro _; exact ⟨0, by decide⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 23) := ⟨prime23⟩
  have h23_ne_p : ((-23 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have h23z : ((23 : ℕ) : ZMod p) = 0 := by
      have : -((23 : ℕ) : ZMod p) = 0 := by simpa using h0
      exact neg_eq_zero.mp this
    have hdvd : p ∣ 23 := (ZMod.natCast_eq_zero_iff 23 p).mp h23z
    have heq : p = 23 := (prime23.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one
    exact hp23 heq
  have hp_ne_23 : ((p : ℕ) : ZMod 23) ≠ 0 := by
    intro h0
    have hdvd : 23 ∣ p := (ZMod.natCast_eq_zero_iff p 23).mp h0
    have heq : 23 = p := (hp.eq_one_or_self_of_dvd 23 hdvd).resolve_left (by decide)
    exact hp23 heq.symm
  have hiff_sq : (∃ r : ℕ, p ∣ r ^ 2 + 23) ↔ IsSquare ((-23 : ℤ) : ZMod p) := by
    constructor
    · rintro ⟨r, hr⟩
      have hz : ((r ^ 2 + 23 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hr
      refine ⟨(r : ZMod p), ?_⟩
      push_cast at hz ⊢
      linear_combination -hz
    · rintro ⟨u, hu⟩
      refine ⟨u.val, ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val u]
      have hu' : -(23 : ZMod p) = u * u := by simpa using hu
      linear_combination -hu'
  rw [hiff_sq, ← legendreSym.eq_one_iff p h23_ne_p, legendreSym_neg_23 p hp2,
    legendreSym.eq_one_iff' 23 hp_ne_23]

/-! ### Section 2: Squarefree-Part Decomposition and CRT Lifting -/

private lemma crt_sq_add_23 (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime)
    (hR : ∀ p ∈ S, ∃ r : ℕ, p ∣ r ^ 2 + 23) :
    ∃ r : ℕ, (∏ p ∈ S, p) ∣ r ^ 2 + 23 := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p S)
    have hPS : ∀ q ∈ S, q.Prime := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hRS : ∀ q ∈ S, ∃ r : ℕ, q ∣ r ^ 2 + 23 := fun q hq => hR q (Finset.mem_insert_of_mem hq)
    obtain ⟨r₁, hr₁⟩ := hR p (Finset.mem_insert_self p S)
    obtain ⟨r₂, hr₂⟩ := ih hPS hRS
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqP : q.Prime := hPS q hq
      have hne : p ≠ q := fun heq => hpS (heq ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr fun hdvd =>
        hne ((hqP.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one)
    let cr := Nat.chineseRemainder hcop r₁ r₂
    refine ⟨cr.1, ?_⟩
    rw [Finset.prod_insert hpS]
    refine hcop.mul_dvd_of_dvd_of_dvd ?_ ?_
    · have hmod : cr.1 ^ 2 + 23 ≡ r₁ ^ 2 + 23 [MOD p] :=
        (cr.2.1.pow 2).add_right 23
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl p)).mpr hr₁
    · have hmod : cr.1 ^ 2 + 23 ≡ r₂ ^ 2 + 23 [MOD ∏ q ∈ S, q] :=
        (cr.2.2.pow 2).add_right 23
      exact (Nat.ModEq.dvd_iff hmod (dvd_refl _)).mpr hr₂

private lemma sq_mul_squarefree_part (m : ℕ) (hm : m ≠ 0) :
    ∃ g : ℕ, g ^ 2 * (∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), p) = m := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
  rw [← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
  have hterm : ∀ p ∈ m.primeFactors,
      (p ^ (m.factorization p / 2)) ^ 2 * (if Odd (m.factorization p) then p else 1) =
        p ^ (m.factorization p) := by
    intro p _
    by_cases hodd : Odd (m.factorization p)
    · rw [if_pos hodd, ← pow_mul, ← pow_succ]
      congr 1
      rcases hodd with ⟨k, hk⟩
      omega
    · rw [if_neg hodd, mul_one, ← pow_mul]
      congr 1
      have hev : Even (m.factorization p) := Nat.not_odd_iff_even.mp hodd
      rcases hev with ⟨k, hk⟩
      omega
  rw [Finset.prod_congr rfl hterm]
  exact (Nat.prod_primeFactors_pow_factorization hm).symm

/-- Complete arithmetic characterization of positive integers of the form `g^2 * d` with
`d ∣ r^2 + 23`: they are precisely those `m > 0` whose inert prime factors modulo `23`
appear to even exponents. -/
theorem exists_sq_mul_dvd_sq_add_23_iff {m : ℕ} (hm : 0 < m) :
    (∃ g d r : ℕ, g ^ 2 * d = m ∧ 0 < d ∧ d ∣ r ^ 2 + 23) ↔
      ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod 23) → Even (m.factorization p) := by
  constructor
  · rintro ⟨g, d, r, hgd, hdpos, hdr⟩ p hp hinert
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0] at hgd
      simp at hgd
      omega
    have hndvd : ¬ p ∣ d := by
      intro hpd
      have hpr : p ∣ r ^ 2 + 23 := dvd_trans hpd hdr
      exact hinert ((prime_dvd_sq_add_23_iff hp).mp ⟨r, hpr⟩)
    rw [← hgd, Nat.factorization_mul (pow_ne_zero 2 hg0) hdpos.ne', Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    exact ⟨g.factorization p, by ring⟩
  · intro heven
    obtain ⟨g, hg⟩ := sq_mul_squarefree_part m hm.ne'
    let S := m.primeFactors.filter (fun p => Odd (m.factorization p))
    have hP : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hR : ∀ p ∈ S, ∃ r : ℕ, p ∣ r ^ 2 + 23 := by
      intro p hp
      have hpP : p.Prime := hP p hp
      have hodd : Odd (m.factorization p) := (Finset.mem_filter.mp hp).2
      have hsq : IsSquare (p : ZMod 23) := by
        by_contra hinert
        exact (Nat.not_even_iff_odd.mpr hodd) (heven p hpP hinert)
      exact (prime_dvd_sq_add_23_iff hpP).mpr hsq
    obtain ⟨r, hr⟩ := crt_sq_add_23 S hP hR
    have hdpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hP p hp).pos
    exact ⟨g, ∏ p ∈ S, p, r, hg, hdpos, hr⟩

/-! ### Section 3: Converse of `R2.H1` (Binary Norm-Form Transfer) -/

/-- Converse of `OMA.R_oeis_a347824_R2.H1`: every positive `m` represented by `z^2 + 23*w^2 = 16*m`
admits a decomposition `g^2 * d = m` with `0 < d` and `d ∣ r^2 + 23`. -/
theorem norm_form_implies_sq_mul_dvd {m z w : ℕ} (hm : 0 < m)
    (h : z ^ 2 + 23 * w ^ 2 = 16 * m) :
    ∃ g d r : ℕ, g ^ 2 * d = m ∧ 0 < d ∧ d ∣ r ^ 2 + 23 := by
  rw [exists_sq_mul_dvd_sq_add_23_iff hm]
  intro p hp hinert
  have hp2 : p ≠ 2 := fun h2 => hinert (h2 ▸ isSquare_two_zmod23)
  have hp23 : p ≠ 23 := fun h23 => hinert (h23 ▸ isSquare_23_zmod23)
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 23) := ⟨prime23⟩
  have hleg : legendreSym p (-23 : ℤ) = -1 := by
    rw [legendreSym_neg_23 p hp2]
    exact (legendreSym.eq_neg_one_iff' 23).mpr hinert
  let g0 := Nat.gcd z w
  have hg0pos : 0 < g0 := by
    by_contra h0
    have hgzw : g0 = 0 := by omega
    have hz0 : z = 0 := (Nat.gcd_eq_zero_iff.mp hgzw).1
    have hw0 : w = 0 := (Nat.gcd_eq_zero_iff.mp hgzw).2
    rw [hz0, hw0] at h
    omega
  obtain ⟨z1, hz1⟩ := Nat.gcd_dvd_left z w
  obtain ⟨w1, hw1⟩ := Nat.gcd_dvd_right z w
  have hcop : Nat.gcd z1 w1 = 1 := by
    have hgcd := Nat.gcd_mul_left g0 z1 w1
    rw [← hz1, ← hw1] at hgcd
    have : g0 * 1 = g0 * Nat.gcd z1 w1 := by simpa [g0] using hgcd
    exact Nat.eq_of_mul_eq_mul_left hg0pos this.symm
  have heq : g0 ^ 2 * (z1 ^ 2 + 23 * w1 ^ 2) = 16 * m := by
    calc g0 ^ 2 * (z1 ^ 2 + 23 * w1 ^ 2)
        = (g0 * z1) ^ 2 + 23 * (g0 * w1) ^ 2 := by ring
      _ = z ^ 2 + 23 * w ^ 2 := by rw [← hz1, ← hw1]
      _ = 16 * m := h
  have hpos_q : z1 ^ 2 + 23 * w1 ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at heq
    omega
  have hndvd_q : ¬ p ∣ (z1 ^ 2 + 23 * w1 ^ 2) := by
    intro hpd
    have hpdZ : (p : ℤ) ∣ (z1 : ℤ) ^ 2 - (-23 : ℤ) * (w1 : ℤ) ^ 2 := by
      have hcast : (p : ℤ) ∣ ((z1 ^ 2 + 23 * w1 ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hpd
      convert hcast using 1
      push_cast
      ring
    have ⟨hpz, hpw⟩ := legendreSym.prime_dvd_of_eq_neg_one hleg hpdZ
    have hpzN : p ∣ z1 := Int.natCast_dvd_natCast.mp hpz
    have hpwN : p ∣ w1 := Int.natCast_dvd_natCast.mp hpw
    have hpg : p ∣ Nat.gcd z1 w1 := Nat.dvd_gcd hpzN hpwN
    rw [hcop] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  have hndvd_16 : ¬ p ∣ 16 := by
    intro h16
    have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 4 by simpa using h16)
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one)
  have hfac := congrArg (fun x : ℕ => x.factorization p) heq
  rw [Nat.factorization_mul (pow_ne_zero 2 hg0pos.ne') hpos_q,
    Nat.factorization_mul (by decide : (16 : ℕ) ≠ 0) hm.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hndvd_q,
    Nat.factorization_eq_zero_of_not_dvd hndvd_16,
    add_zero, zero_add] at hfac
  exact ⟨g0.factorization p, by omega⟩

/-! ### Section 4: Finite-Band Lift and General `p^4`-Scaling Descent -/

/-- Lifts `OMA.R_oeis_a347824_R2.finite_band` (`n < 2^23`) directly to the `H2` representation. -/
theorem finite_band_to_h2 (n : ℕ) (hn : n < 8388608) :
    ∃ x y g d r : ℕ, x ^ 4 + y ^ 4 + g ^ 2 * d = n ∧ 0 < d ∧ d ∣ r ^ 2 + 23 := by
  obtain ⟨x, y, z, w, _, _, heq, hdiv⟩ := OMA.R_oeis_a347824_R2.finite_band n hn
  let m := (z ^ 2 + 23 * w ^ 2) / 16
  have hm_mul : 16 * m = z ^ 2 + 23 * w ^ 2 := Nat.mul_div_cancel' hdiv
  by_cases hm0 : m = 0
  · refine ⟨x, y, 0, 1, 0, ?_, by decide, one_dvd _⟩
    dsimp only [m] at hm0
    omega
  · obtain ⟨g, d, r, hgd, hdpos, hdr⟩ :=
      norm_form_implies_sq_mul_dvd (Nat.pos_of_ne_zero hm0) hm_mul.symm
    refine ⟨x, y, g, d, r, ?_, hdpos, hdr⟩
    dsimp only [m] at hgd
    omega

/-- General `k^4`-scaling of `H2` witnesses for arbitrary `k : ℕ`. -/
theorem fourth_power_scale {n : ℕ} (k : ℕ)
    (h : ∃ x y g d r : ℕ, x ^ 4 + y ^ 4 + g ^ 2 * d = n ∧ 0 < d ∧ d ∣ r ^ 2 + 23) :
    ∃ x y g d r : ℕ, x ^ 4 + y ^ 4 + g ^ 2 * d = k ^ 4 * n ∧ 0 < d ∧ d ∣ r ^ 2 + 23 := by
  obtain ⟨x, y, g, d, r, heq, hdpos, hdr⟩ := h
  refine ⟨k * x, k * y, k ^ 2 * g, d, r, ?_, hdpos, hdr⟩
  rw [← heq]
  ring

/-- Strong-induction descent reducing `H2` for all `n` to fourth-power-free integers `n ≥ 2^23`
having at least one odd-valuation inert prime modulo `23`. -/
theorem reduce_to_fourth_power_free
    (H : ∀ n : ℕ, 8388608 ≤ n → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
      (∃ p : ℕ, p.Prime ∧ ¬ IsSquare (p : ZMod 23) ∧ Odd (n.factorization p)) →
      ∃ x y g d r : ℕ, x ^ 4 + y ^ 4 + g ^ 2 * d = n ∧ 0 < d ∧ d ∣ r ^ 2 + 23) :
    ∀ n : ℕ, ∃ x y g d r : ℕ, x ^ 4 + y ^ 4 + g ^ 2 * d = n ∧ 0 < d ∧ d ∣ r ^ 2 + 23 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 8388608
    · exact finite_band_to_h2 n hsmall
    have hge : 8388608 ≤ n := by omega
    by_cases hp4 : ∃ p : ℕ, p.Prime ∧ p ^ 4 ∣ n
    · obtain ⟨p, hp, q, hq⟩ := hp4
      have hp4_gt1 : 1 < p ^ 4 := by
        have h1 : 2 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hp.two_le 4
        omega
      have hqpos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        rw [this, mul_zero] at hq
        omega
      have hqlt : q < n := by nlinarith
      rw [hq]
      exact fourth_power_scale p (ih q hqlt)
    have hfree : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n := fun p hp hd => hp4 ⟨p, hp, hd⟩
    by_cases hodd : ∃ p : ℕ, p.Prime ∧ ¬ IsSquare (p : ZMod 23) ∧ Odd (n.factorization p)
    · exact H n hge hfree hodd
    · have heven : ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod 23) → Even (n.factorization p) := by
        intro p hp hinert
        by_contra hne
        exact hodd ⟨p, hp, hinert, Nat.not_even_iff_odd.mp hne⟩
      obtain ⟨g, d, r, hgd, hdpos, hdr⟩ :=
        (exists_sq_mul_dvd_sq_add_23_iff (by omega : 0 < n)).mpr heven
      exact ⟨0, 0, g, d, r, by simpa using hgd, hdpos, hdr⟩

/-! ### Section 5: Quartic Half-Dimensional Buchstab Parity Obstruction Theorem -/

private lemma le_sqrt_sqrt_iff {a n : ℕ} : a ≤ n.sqrt.sqrt ↔ a ^ 4 ≤ n := by
  rw [Nat.le_sqrt', Nat.le_sqrt']
  have : (a ^ 2) ^ 2 = a ^ 4 := by ring
  rw [this]

private lemma prod_lt_prod_nat {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨_, h, _⟩ := hlt
    exact (Finset.notMem_empty _ h).elim
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hlea : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 < f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hles : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Finset.mem_insert_of_mem hi)
    have hps_pos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hfs
    have hps_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := Finset.prod_le_prod' hles
    obtain ⟨j, hj, hjlt⟩ := hlt
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hjlt hps_pos)
        (Nat.mul_le_mul_left (g j) hps_le)
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hlea)
        (Nat.mul_lt_mul_of_pos_left (ih hfs hles ⟨j, hjs, hjlt⟩) (lt_of_lt_of_le hfa hlea))

/-- **Quartic Half-Dimensional Buchstab Parity Theorem**:
if `0 < m ≤ n` is a nonzero quadratic residue modulo `23` with no inert prime factor `p ≤ n^(1/4)`,
then either every inert prime has even valuation in `m` (so `m = g^2 * d` with `d ∣ r^2 + 23`),
or `m` is divisible by two distinct inert primes `q₁ < q₂` with `n < q₁^4`. -/
theorem buchstab_parity_obstruction {n m : ℕ} (hn : 0 < n) (hm0 : 0 < m) (hmn : m ≤ n)
    (h23 : ¬ 23 ∣ m) (hsq : IsSquare (m : ZMod 23))
    (hsift : ∀ p : ℕ, p.Prime → p ^ 4 ≤ n → ¬ IsSquare (p : ZMod 23) → ¬ p ∣ m) :
    (∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod 23) → Even (m.factorization p)) ∨
    (∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
      ¬ IsSquare (q₁ : ZMod 23) ∧ ¬ IsSquare (q₂ : ZMod 23) ∧
      q₁ < q₂ ∧ n < q₁ ^ 4 ∧ q₁ * q₂ ∣ m) := by
  have : Fact (Nat.Prime 23) := ⟨prime23⟩
  let I := m.primeFactors.filter (fun p : ℕ => ¬ IsSquare (p : ZMod 23))
  let K := ∑ p ∈ I, m.factorization p
  have hm23_ne : ((m : ℕ) : ZMod 23) ≠ 0 := by
    intro h0
    exact h23 ((ZMod.natCast_eq_zero_iff m 23).mp h0)
  have hleg_m : legendreSym 23 (m : ℤ) = 1 :=
    (legendreSym.eq_one_iff' 23 hm23_ne).mpr hsq
  have hprod_m : ∏ p ∈ m.primeFactors, p ^ (m.factorization p) = m :=
    (Nat.prod_primeFactors_pow_factorization hm0.ne').symm
  have hleg_prod : (1 : ℤ) = (-1 : ℤ) ^ K := by
    have h1 : (1 : ℤ) = (legendreSym.hom 23) (m : ℤ) := hleg_m.symm
    rw [← hprod_m, Nat.cast_prod, map_prod] at h1
    have h2 : ∏ p ∈ m.primeFactors, (legendreSym.hom 23) ((p ^ m.factorization p : ℕ) : ℤ) =
        ∏ p ∈ m.primeFactors, (legendreSym 23 (p : ℤ)) ^ (m.factorization p) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, map_pow]
      rfl
    rw [h2, ← Finset.prod_filter_mul_prod_filter_not m.primeFactors
      (fun p : ℕ => ¬ IsSquare (p : ZMod 23))] at h1
    have hgood_one : ∏ p ∈ m.primeFactors.filter (fun p : ℕ => ¬ ¬ IsSquare (p : ZMod 23)),
        (legendreSym 23 (p : ℤ)) ^ (m.factorization p) = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
      have hpsq : IsSquare (p : ZMod 23) := not_not.mp (Finset.mem_filter.mp hp).2
      have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
      have hp23 : ((p : ℕ) : ZMod 23) ≠ 0 := by
        intro h0
        have h23p : 23 ∣ p := (ZMod.natCast_eq_zero_iff p 23).mp h0
        exact h23 (dvd_trans h23p hpdvd)
      rw [(legendreSym.eq_one_iff' 23 hp23).mpr hpsq, one_pow]
    have hinert_neg : ∏ p ∈ I, (legendreSym 23 (p : ℤ)) ^ (m.factorization p) =
        (-1 : ℤ) ^ K := by
      calc
        ∏ p ∈ I, (legendreSym 23 (p : ℤ)) ^ (m.factorization p)
            = ∏ p ∈ I, (-1 : ℤ) ^ (m.factorization p) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              have hin : ¬ IsSquare (p : ZMod 23) := (Finset.mem_filter.mp hp).2
              rw [(legendreSym.eq_neg_one_iff' 23).mpr hin]
        _ = (-1 : ℤ) ^ K := by
              dsimp only [K]
              rw [Finset.prod_pow_eq_pow_sum]
    dsimp only [I] at hinert_neg
    rw [hgood_one, mul_one, hinert_neg] at h1
    exact h1
  have hKeven : Even K := by
    by_contra hodd
    have hneg : (-1 : ℤ) ^ K = -1 := Odd.neg_one_pow (Nat.not_even_iff_odd.mp hodd)
    rw [hneg] at hleg_prod
    norm_num at hleg_prod
  have hI_gt : ∀ p ∈ I, n < p ^ 4 := by
    intro p hp
    have hpm : p ∈ m.primeFactors := (Finset.mem_filter.mp hp).1
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
    have hin : ¬ IsSquare (p : ZMod 23) := (Finset.mem_filter.mp hp).2
    by_contra hle
    exact hsift p hpP (not_lt.mp hle) hin hpdvd
  have hKlt4 : K < 4 := by
    by_contra hge4
    have hKge4 : 4 ≤ K := not_lt.mp hge4
    have hI_nonempty : I.Nonempty := by
      by_contra hempty
      dsimp only [K] at hKge4
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hKge4
      simp at hKge4
    have hprod_le_m : ∏ p ∈ I, p ^ (m.factorization p) ≤ m := by
      have hdvd : (∏ p ∈ I, p ^ (m.factorization p)) ∣ m :=
        dvd_trans (Finset.prod_dvd_prod_of_subset I m.primeFactors (fun p => p ^ m.factorization p)
          (Finset.filter_subset _ _)) (dvd_of_eq hprod_m)
      exact Nat.le_of_dvd hm0 hdvd
    have hprod_lt : n ^ K < (∏ p ∈ I, p ^ (m.factorization p)) ^ 4 := by
      dsimp only [K]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow]
      have hcongr : ∏ p ∈ I, (p ^ m.factorization p) ^ 4 =
          ∏ p ∈ I, (p ^ 4) ^ m.factorization p := by
        refine Finset.prod_congr rfl fun p _ => by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [hcongr]
      obtain ⟨p0, hp0⟩ := hI_nonempty
      have hp0_fac : 0 < m.factorization p0 := by
        have hpm := (Finset.mem_filter.mp hp0).1
        exact Nat.pos_of_ne_zero
          ((Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm) hm0.ne'
            (Nat.dvd_of_mem_primeFactors hpm)).ne')
      exact prod_lt_prod_nat I (fun p => n ^ m.factorization p)
        (fun p => (p ^ 4) ^ m.factorization p)
        (fun p _ => pow_pos hn _)
        (fun p hp => Nat.pow_le_pow_left (le_of_lt (hI_gt p hp)) _)
        ⟨p0, hp0, Nat.pow_lt_pow_left (hI_gt p0 hp0) hp0_fac.ne'⟩
    have hpow_le : (∏ p ∈ I, p ^ (m.factorization p)) ^ 4 ≤ n ^ 4 :=
      Nat.pow_le_pow_left (le_trans hprod_le_m hmn) 4
    have hnk_ge : n ^ 4 ≤ n ^ K := Nat.pow_le_pow_right hn hKge4
    omega
  have hK02 : K = 0 ∨ K = 2 := by
    rcases hKeven with ⟨t, ht⟩
    omega
  rcases hK02 with hK0 | hK2
  · left
    intro p hp hinert
    by_cases hpdvd : p ∣ m
    · have hpI : p ∈ I := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hm0.ne'⟩, hinert⟩
      have hle : m.factorization p ≤ K := by
        dsimp only [K]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hpI
      have hz : m.factorization p = 0 := by omega
      rw [hz]
      exact ⟨0, rfl⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
      exact ⟨0, rfl⟩
  · by_cases hcard : I.card ≤ 1
    · left
      intro p hp hinert
      by_cases hpdvd : p ∣ m
      · have hpI : p ∈ I := Finset.mem_filter.mpr
          ⟨Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hm0.ne'⟩, hinert⟩
        have hIeq : I = {p} := by
          have hpos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨p, hpI⟩
          have h1 : I.card = 1 := by omega
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
          have : p = q := Finset.mem_singleton.mp (hq ▸ hpI)
          rw [hq, this]
        have hfac2 : m.factorization p = 2 := by
          have : ∑ q ∈ I, m.factorization q = 2 := hK2
          rw [hIeq, Finset.sum_singleton] at this
          exact this
        rw [hfac2]
        exact ⟨1, rfl⟩
      · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
        exact ⟨0, rfl⟩
    · right
      have h1lt : 1 < I.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
      have haP : a.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ha).1
      have hbP : b.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hb).1
      have haIn : ¬ IsSquare (a : ZMod 23) := (Finset.mem_filter.mp ha).2
      have hbIn : ¬ IsSquare (b : ZMod 23) := (Finset.mem_filter.mp hb).2
      have haDvd : a ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp ha).1
      have hbDvd : b ∣ m := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hb).1
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hcop : a.Coprime b := (haP.coprime_iff_not_dvd).mpr fun hd =>
          hab ((hbP.eq_one_or_self_of_dvd a hd).resolve_left haP.ne_one)
        exact ⟨a, b, haP, hbP, haIn, hbIn, hlt, hI_gt a ha, hcop.mul_dvd_of_dvd_of_dvd haDvd hbDvd⟩
      · have hcop : b.Coprime a := (hbP.coprime_iff_not_dvd).mpr fun hd =>
          hab.symm ((haP.eq_one_or_self_of_dvd b hd).resolve_left hbP.ne_one)
        exact ⟨b, a, hbP, haP, hbIn, haIn, hgt, hI_gt b hb, hcop.mul_dvd_of_dvd_of_dvd hbDvd haDvd⟩

/-! ### Section 6: Strict Positivity of the Rational Sieve Main Term -/

/-- The rational sieve main term `M` in `H1` and `H2` is strictly positive for every `n ≥ 1`. -/
theorem local_sieve_main_term_pos (n : ℕ) (hn : 0 < n) :
    let K : ℕ := n.sqrt.sqrt
    let A0 := ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
      (fun xy : ℕ × ℕ => xy.1 ^ 4 + xy.2 ^ 4 < n)
    let P := (Finset.range (K + 1)).filter
      (fun p : ℕ => p.Prime ∧ ¬ IsSquare (p : ZMod 23))
    let c23 := (((Finset.range 23) ×ˢ (Finset.range 23)).filter (fun uv : ℕ × ℕ =>
      let r : ZMod 23 := (n : ZMod 23) - (uv.1 : ZMod 23) ^ 4 - (uv.2 : ZMod 23) ^ 4
      r ≠ 0 ∧ IsSquare r)).card
    let M : ℚ := (A0.card : ℚ) * ((c23 : ℚ) / 529) *
      ∏ p ∈ P, (1 - ((((Finset.range p) ×ˢ (Finset.range p)).filter (fun uv : ℕ × ℕ =>
        (uv.1 ^ 4 + uv.2 ^ 4) % p = n % p)).card : ℚ) / (p : ℚ) ^ 2)
    0 < M := by
  intro K A0 P c23 M
  have hA0_pos : (0 : ℚ) < (A0.card : ℚ) := by
    have h00 : (0, 0) ∈ A0 := by
      simp only [A0, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, by simpa using hn⟩
    exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), h00⟩
  have hc23_pos : (0 : ℚ) < (c23 : ℚ) / 529 := by
    obtain ⟨u, v, hu, hv, huv⟩ := exists_shift_eq_one_zmod23 (n : ZMod 23)
    have hmem : (u, v) ∈ ((Finset.range 23) ×ˢ (Finset.range 23)).filter (fun uv : ℕ × ℕ =>
        let r : ZMod 23 := (n : ZMod 23) - (uv.1 : ZMod 23) ^ 4 - (uv.2 : ZMod 23) ^ 4
        r ≠ 0 ∧ IsSquare r) := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hu, hv⟩, ?_⟩
      rw [huv]
      exact ⟨by decide, ⟨1, (mul_one 1).symm⟩⟩
    have hcard : 0 < c23 := Finset.card_pos.mpr ⟨(u, v), hmem⟩
    have hcQ : (0 : ℚ) < (c23 : ℚ) := by exact_mod_cast hcard
    positivity
  have hprod_pos : (0 : ℚ) <
      ∏ p ∈ P, (1 - ((((Finset.range p) ×ˢ (Finset.range p)).filter (fun uv : ℕ × ℕ =>
        (uv.1 ^ 4 + uv.2 ^ 4) % p = n % p)).card : ℚ) / (p : ℚ) ^ 2) := by
    refine Finset.prod_pos fun p hp => ?_
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hp2 : 2 ≤ p := hpP.two_le
    let F := ((Finset.range p) ×ˢ (Finset.range p)).filter
      (fun uv : ℕ × ℕ => (uv.1 ^ 4 + uv.2 ^ 4) % p = n % p)
    have hsub : F ⊂ (Finset.range p) ×ˢ (Finset.range p) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have h00_mem : (0, 0) ∈ (Finset.range p) ×ˢ (Finset.range p) := by
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      have h10_mem : (1, 0) ∈ (Finset.range p) ×ˢ (Finset.range p) := by
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      have h00_F : (0, 0) ∈ F := heq ▸ h00_mem
      have h10_F : (1, 0) ∈ F := heq ▸ h10_mem
      have h0eq : (0 ^ 4 + 0 ^ 4) % p = n % p := (Finset.mem_filter.mp h00_F).2
      have h1eq : (1 ^ 4 + 0 ^ 4) % p = n % p := (Finset.mem_filter.mp h10_F).2
      have h01 : 0 = 1 % p := by simpa using h0eq.trans h1eq.symm
      rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h01
      omega
    have hcard_lt : F.card < p ^ 2 := by
      have hlt := Finset.card_lt_card hsub
      simpa [Finset.card_product, Finset.card_range, pow_two] using hlt
    have hpQ_pos : (0 : ℚ) < (p : ℚ) ^ 2 := by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hpP.pos
      positivity
    have hltQ : (F.card : ℚ) < (p : ℚ) ^ 2 := by exact_mod_cast hcard_lt
    have hdiv_lt : (F.card : ℚ) / (p : ℚ) ^ 2 < 1 := (div_lt_one hpQ_pos).mpr hltQ
    linarith
  exact mul_pos (mul_pos hA0_pos hc23_pos) hprod_pos

/-! ### Section 7: Reduction Hypotheses and Assembly of `main` -/

/-- Lower-bound half-dimensional sieve at cutoff `z = ⌊n^(1/4)⌋` for fourth-power-free `n ≥ 2^23`
with an odd-valuation inert prime modulo `23`. -/
def H1 : Prop :=
  ∀ n : ℕ, 8388608 ≤ n → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∃ p : ℕ, p.Prime ∧ ¬ IsSquare (p : ZMod 23) ∧ Odd (n.factorization p)) →
    let K : ℕ := n.sqrt.sqrt
    let A0 := ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
      (fun xy : ℕ × ℕ => xy.1 ^ 4 + xy.2 ^ 4 < n)
    let P := (Finset.range (K + 1)).filter
      (fun p : ℕ => p.Prime ∧ ¬ IsSquare (p : ZMod 23))
    let S := A0.filter (fun xy : ℕ × ℕ =>
      let m : ℕ := n - (xy.1 ^ 4 + xy.2 ^ 4)
      ¬ 23 ∣ m ∧ IsSquare (m : ZMod 23) ∧ ∀ p ∈ P, ¬ p ∣ m)
    let c23 := (((Finset.range 23) ×ˢ (Finset.range 23)).filter (fun uv : ℕ × ℕ =>
      let r : ZMod 23 := (n : ZMod 23) - (uv.1 : ZMod 23) ^ 4 - (uv.2 : ZMod 23) ^ 4
      r ≠ 0 ∧ IsSquare r)).card
    let M : ℚ := (A0.card : ℚ) * ((c23 : ℚ) / 529) *
      ∏ p ∈ P, (1 - ((((Finset.range p) ×ˢ (Finset.range p)).filter (fun uv : ℕ × ℕ =>
        (uv.1 ^ 4 + uv.2 ^ 4) % p = n % p)).card : ℚ) / (p : ℚ) ^ 2)
    (1 / 2 : ℚ) * M < (S.card : ℚ)

/-- Upper-bound bilinear two-inert-prime Buchstab bound at cutoff `z = ⌊n^(1/4)⌋` for
fourth-power-free `n ≥ 2^23` with an odd-valuation inert prime modulo `23`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8388608 ≤ n → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∃ p : ℕ, p.Prime ∧ ¬ IsSquare (p : ZMod 23) ∧ Odd (n.factorization p)) →
    let K : ℕ := n.sqrt.sqrt
    let A0 := ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
      (fun xy : ℕ × ℕ => xy.1 ^ 4 + xy.2 ^ 4 < n)
    let P := (Finset.range (K + 1)).filter
      (fun p : ℕ => p.Prime ∧ ¬ IsSquare (p : ZMod 23))
    let B2 := A0.filter (fun xy : ℕ × ℕ =>
      let m : ℕ := n - (xy.1 ^ 4 + xy.2 ^ 4)
      ¬ 23 ∣ m ∧ IsSquare (m : ZMod 23) ∧ (∀ p ∈ P, ¬ p ∣ m) ∧
      ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
        ¬ IsSquare (q₁ : ZMod 23) ∧ ¬ IsSquare (q₂ : ZMod 23) ∧
        q₁ < q₂ ∧ n < q₁ ^ 4 ∧ q₁ * q₂ ∣ m)
    let c23 := (((Finset.range 23) ×ˢ (Finset.range 23)).filter (fun uv : ℕ × ℕ =>
      let r : ZMod 23 := (n : ZMod 23) - (uv.1 : ZMod 23) ^ 4 - (uv.2 : ZMod 23) ^ 4
      r ≠ 0 ∧ IsSquare r)).card
    let M : ℚ := (A0.card : ℚ) * ((c23 : ℚ) / 529) *
      ∏ p ∈ P, (1 - ((((Finset.range p) ×ˢ (Finset.range p)).filter (fun uv : ℕ × ℕ =>
        (uv.1 ^ 4 + uv.2 ^ 4) % p = n % p)).card : ℚ) / (p : ℚ) ^ 2)
    (B2.card : ℚ) ≤ (1 / 2 : ℚ) * M

theorem main : H1 → H2 → OMA.R_oeis_a347824_R2.H2 := by
  intro h1 h2 n _ _
  refine reduce_to_fourth_power_free ?_ n
  intro m hm hfree hodd
  have hs1 := h1 m hm hfree hodd
  have hb2 := h2 m hm hfree hodd
  dsimp only at hs1 hb2
  let K : ℕ := m.sqrt.sqrt
  let A0 := ((Finset.range (K + 1)) ×ˢ (Finset.range (K + 1))).filter
    (fun xy : ℕ × ℕ => xy.1 ^ 4 + xy.2 ^ 4 < m)
  let P := (Finset.range (K + 1)).filter
    (fun p : ℕ => p.Prime ∧ ¬ IsSquare (p : ZMod 23))
  let S := A0.filter (fun xy : ℕ × ℕ =>
    let r : ℕ := m - (xy.1 ^ 4 + xy.2 ^ 4)
    ¬ 23 ∣ r ∧ IsSquare (r : ZMod 23) ∧ ∀ p ∈ P, ¬ p ∣ r)
  let B2 := A0.filter (fun xy : ℕ × ℕ =>
    let r : ℕ := m - (xy.1 ^ 4 + xy.2 ^ 4)
    ¬ 23 ∣ r ∧ IsSquare (r : ZMod 23) ∧ (∀ p ∈ P, ¬ p ∣ r) ∧
    ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
      ¬ IsSquare (q₁ : ZMod 23) ∧ ¬ IsSquare (q₂ : ZMod 23) ∧
      q₁ < q₂ ∧ m < q₁ ^ 4 ∧ q₁ * q₂ ∣ r)
  have hcard_ltQ : (B2.card : ℚ) < (S.card : ℚ) := lt_of_le_of_lt hb2 hs1
  have hcard_lt : B2.card < S.card := by exact_mod_cast hcard_ltQ
  have hB2_sub : B2 ⊆ S := by
    intro xy hxy
    simp only [B2, S, Finset.mem_filter] at hxy ⊢
    exact ⟨hxy.1, hxy.2.1, hxy.2.2.1, hxy.2.2.2.1⟩
  have hdiff : (S \ B2).Nonempty := by
    refine Finset.sdiff_nonempty.mpr ?_
    intro hsub
    exact not_lt.mpr (Finset.card_le_card hsub) hcard_lt
  obtain ⟨⟨x, y⟩, hxy⟩ := hdiff
  have hxyS : (x, y) ∈ S := (Finset.mem_sdiff.mp hxy).1
  have hxyNotB2 : (x, y) ∉ B2 := (Finset.mem_sdiff.mp hxy).2
  have hxyA0 : (x, y) ∈ A0 := (Finset.mem_filter.mp hxyS).1
  have hlt_m : x ^ 4 + y ^ 4 < m := (Finset.mem_filter.mp hxyA0).2
  have hSprop := (Finset.mem_filter.mp hxyS).2
  let t := m - (x ^ 4 + y ^ 4)
  have ht_pos : 0 < t := by dsimp only [t]; omega
  have ht_le : t ≤ m := Nat.sub_le _ _
  have h23 : ¬ 23 ∣ t := hSprop.1
  have hsq : IsSquare (t : ZMod 23) := hSprop.2.1
  have hsift : ∀ p : ℕ, p.Prime → p ^ 4 ≤ m → ¬ IsSquare (p : ZMod 23) → ¬ p ∣ t := by
    intro p hp hp4 hinert
    have hpK : p ≤ K := le_sqrt_sqrt_iff.mpr hp4
    have hpP : p ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpK), hp, hinert⟩
    exact hSprop.2.2 p hpP
  have hnot_bad : ¬ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧
      ¬ IsSquare (q₁ : ZMod 23) ∧ ¬ IsSquare (q₂ : ZMod 23) ∧
      q₁ < q₂ ∧ m < q₁ ^ 4 ∧ q₁ * q₂ ∣ t := by
    intro hbad
    apply hxyNotB2
    simp only [B2, Finset.mem_filter]
    exact ⟨hxyA0, hSprop.1, hSprop.2.1, hSprop.2.2, hbad⟩
  have heven : ∀ p : ℕ, p.Prime → ¬ IsSquare (p : ZMod 23) → Even (t.factorization p) :=
    (buchstab_parity_obstruction (by omega : 0 < m) ht_pos ht_le h23 hsq hsift).resolve_right
      hnot_bad
  obtain ⟨g, d, r, hgd, hdpos, hdr⟩ := (exists_sq_mul_dvd_sq_add_23_iff ht_pos).mpr heven
  refine ⟨x, y, g, d, r, ?_, hdpos, hdr⟩
  dsimp only [t] at hgd
  omega

end OMA.R_oeis_a347824_R2_H2_R1
