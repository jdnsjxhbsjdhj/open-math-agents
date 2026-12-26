import OMAReductions.R_mo_405593_R1_H2_R1

/-!
# Galois descent and sharp house cutoff for the even modular Erdős-polynomial test

For even `n ≥ 7` with a coprime split `a * b = 2n + 1` (`1 < a, b`), parity forces
`10 ≤ n`, `3 ≤ a`, `3 ≤ b`, and `a % 4 = b % 4`.

We prove an unconditional odd-prime transfer lemma lifting modular divisors over all
odd primes to a signed subproduct of `d` complex roots of `f_n`, together with a
sharpened reciprocal house bound `‖z‖ ^ n < 20 / 7` for all `n ≥ 10`. This already
eliminates unconditionally every candidate degree with `(20 / 7) ^ d ≤ a ^ n` (in
particular every `d ≤ n`).

Assuming `H1` (every complex root of `f_n` for even `n ≥ 10` lies on or outside the
unit circle, which is strictly implied by the root Mahler-measure step
`mo-405593.R1.H1`), Galois norms together with Kronecker's theorem and the unshifted
cyclotomic exclusion from `mo-405593.R1` rule out every nonempty algebraic-unit
subproduct of roots of `f_n`. Consequently, a root submultiset with product `a` is
invariant under the entire Galois group of the splitting field of `f_n` over `ℚ`,
descending to a genuine monic factorization `A * B = f_n` in `ℤ[X]` with positive
values at `1`, `A(1) * B(1) = (n + 1)^2`, and `(A.coeff 0 : ℝ) ^ n < (20 / 7) ^ d`.
Hypothesis `H2` asks to exclude such integral factorizations.
-/
-- Credit: @justinehler

namespace OMA.R_mo_405593_R1_H2_R1_H1_R1

open Finset Polynomial

/-- Every complex root of an even-index Erdős polynomial for `n ≥ 10` lies on or
outside the unit circle. -/
def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Even n → ∀ z : ℂ,
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), z ^ (i * j)) = 0 → 1 ≤ ‖z‖

/-- For even `n ≥ 10`, the integral Erdős polynomial has no monic factorization
`A * B` in `ℤ[X]` with coprime odd constants `a, b ≥ 3` (`a % 4 = b % 4`), even
degree `d` above the sharp reciprocal house cutoff `(a : ℝ) ^ n < (20 / 7) ^ d`
and `2 * d ≤ n * n`, and positive values at `1` multiplying to `(n + 1) ^ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ≤ n → Even n →
    ∀ A B : ℤ[X], A.Monic → B.Monic →
      A * B = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), X ^ (i * j) →
      3 ≤ A.coeff 0 → 3 ≤ B.coeff 0 → IsCoprime (A.coeff 0) (B.coeff 0) →
      A.coeff 0 % 4 = B.coeff 0 % 4 →
      Even A.natDegree → n < A.natDegree → 2 * A.natDegree ≤ n * n →
      ((A.coeff 0 : ℤ) : ℝ) ^ n < (20 / 7 : ℝ) ^ A.natDegree →
      0 < A.eval 1 → 0 < B.eval 1 → A.eval 1 * B.eval 1 = ((n : ℤ) + 1) ^ 2 →
      False

/-- Every nonzero algebraic integer survives in a residue field above some odd prime. -/
theorem odd_good_prime {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    [Algebra.IsIntegral ℤ O] (x : O) (hx : x ≠ 0) :
    ∃ (p : ℕ) (Q : Ideal O), p.Prime ∧ p ≠ 2 ∧ Q.IsMaximal ∧
      (p : O ⧸ Q) = 0 ∧ Ideal.Quotient.mk Q x ≠ 0 := by
  obtain ⟨m, hm, hm'⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) x).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hx)
  obtain ⟨p, hlarge, hp⟩ := Nat.exists_infinite_primes (m.natAbs + 3)
  have hp2 : p ≠ 2 := by omega
  have : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  have : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f (ZMod.ringHom_surjective f)
  obtain ⟨Q, hQ, he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O)
    (RingHom.ker f) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ O)]
      exact bot_le)
  have test (k : ℤ) : Ideal.Quotient.mk Q (algebraMap ℤ O k) = 0 ↔ (k : ZMod p) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap, he, RingHom.mem_ker]
    rfl
  refine ⟨p, Q, hp, hp2, hQ, ?_, ?_⟩
  · simpa using (test p).mpr (by simp)
  · intro hz
    have zero : (m : ZMod p) = 0 := (test m).mp (by
      obtain ⟨t, ht⟩ := hm'
      rw [ht, map_mul, hz, zero_mul])
    have dvd : p ∣ m.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp zero)
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) dvd
    omega

/-- A degree-constant modular factor over every odd prime lifts to a signed subproduct
of `d` roots in any algebraically closed field of characteristic zero. -/
theorem odd_prime_transfer {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (P : ℤ[X]) (hP : P.Monic) (d : ℕ) (a : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ A : (ZMod p)[X], A.Monic ∧ A.natDegree = d ∧
      A.coeff 0 = (a : ZMod p) ∧ A ∣ P.map (Int.castRingHom (ZMod p))) :
    ∃ s : Multiset K, s ≤ (P.map (algebraMap ℤ K)).roots ∧ s.card = d ∧
      (-1 : K) ^ d * s.prod = (a : K) := by
  let O := integralClosure ℤ K
  let i : O →+* K := O.val.toRingHom
  have hi : Function.Injective i := Subtype.val_injective
  let F := P.map (algebraMap ℤ O)
  have hF : F.Monic := hP.map _
  have eqn : F.map i = P.map (algebraMap ℤ K) := by
    unfold F
    rw [Polynomial.map_map]
    rw [RingHom.ext_int (i.comp (algebraMap ℤ O)) (algebraMap ℤ K)]
  have sp : F.Splits := by
    apply Splits.of_splits_map_of_injective hi
    · exact IsAlgClosed.splits _
    · rw [eqn]
      intro z hz
      have hz' := (mem_roots (hP.map (algebraMap ℤ K)).ne_zero).mp hz
      have hint : IsIntegral ℤ z := by
        refine ⟨P, hP, ?_⟩
        change aeval z P = 0
        rw [← eval_map_algebraMap]
        exact hz'
      exact ⟨⟨z, hint⟩, rfl⟩
  let T := Multiset.powersetCard d F.roots
  let diff := fun s : Multiset O => (-1 : O) ^ d * s.prod - (a : O)
  by_cases hz : (T.map diff).prod = 0
  · obtain ⟨s, hs, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    obtain ⟨hle, hcard⟩ := Multiset.mem_powersetCard.mp hs
    refine ⟨s.map i, ?_, by rwa [Multiset.card_map], ?_⟩
    · rw [← eqn, sp.roots_map_of_injective hi]
      exact Multiset.map_le_map hle
    · have e := congrArg i (sub_eq_zero.mp he)
      simpa only [map_mul, map_pow, map_neg, map_one, map_multiset_prod, map_intCast] using e
  obtain ⟨p, Q, hp, hp2, hQ, hchar, hgood⟩ := odd_good_prime _ hz
  have : Fact p.Prime := ⟨hp⟩
  let _ := Ideal.Quotient.field Q
  have : CharP (O ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
  let q := Ideal.Quotient.mk Q
  let j := ZMod.castHom (dvd_refl p) (O ⧸ Q)
  obtain ⟨A, hA, hdeg, hc, hdiv⟩ := h p hp hp2
  have hdiv' : A.map j ∣ F.map q := by
    have eq : F.map q = (P.map (Int.castRingHom (ZMod p))).map j := by
      unfold F
      rw [Polynomial.map_map, Polynomial.map_map]
      rw [RingHom.ext_int (q.comp (algebraMap ℤ O)) (j.comp (Int.castRingHom (ZMod p)))]
    rw [eq]
    exact Polynomial.map_dvd j hdiv
  have hne := (hF.map q).ne_zero
  have spA := (sp.map q).of_dvd hne hdiv'
  have ht : (A.map j).roots ∈ Multiset.powersetCard d (F.map q).roots :=
    Multiset.mem_powersetCard.mpr ⟨roots.le_of_dvd hne hdiv',
      by rw [← spA.natDegree_eq_card_roots, hA.natDegree_map, hdeg]⟩
  rw [sp.roots_map_of_ne_zero hne, Multiset.powersetCard_map] at ht
  obtain ⟨t, ht, heq⟩ := Multiset.mem_map.mp ht
  have e := spA.coeff_zero_eq_prod_roots_of_monic (hA.map j)
  rw [coeff_map, hc, map_intCast, hA.natDegree_map, hdeg, ← heq] at e
  exfalso
  apply hgood
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff]
  refine Multiset.mem_map.mpr ⟨diff t, Multiset.mem_map.mpr ⟨t, ht, rfl⟩, ?_⟩
  simp only [diff, map_sub, map_mul, map_pow, map_neg, map_one, map_intCast, map_multiset_prod]
  exact sub_eq_zero.mpr e.symm

/-- For even `n`, any coprime split `a * b = 2n + 1` with `1 < a, b` forces `10 ≤ n`,
`3 ≤ a`, `3 ≤ b`, and `a % 4 = b % 4`. -/
theorem even_split_bounds {n : ℕ} (hn_even : Even n) {a b : ℤ}
    (ha : 1 < a) (hb : 1 < b) (hab : a * b = 2 * n + 1) (hc : IsCoprime a b) :
    10 ≤ n ∧ 3 ≤ a ∧ 3 ≤ b ∧ a % 4 = b % 4 := by
  have hmod4 : (a * b) % 4 = 1 := by
    obtain ⟨m, rfl⟩ := hn_even
    omega
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have h0 : a % 2 = 0 := by omega
    have e : (a * b) % 2 = 0 := by rw [Int.mul_emod, h0]; simp
    omega
  have hb_odd : b % 2 = 1 := by
    by_contra h
    have h0 : b % 2 = 0 := by omega
    have e : (a * b) % 2 = 0 := by rw [Int.mul_emod, h0]; simp
    omega
  have ha3 : 3 ≤ a := by omega
  have hb3 : 3 ≤ b := by omega
  have hneq : a ≠ b := by
    intro e
    rw [e, isCoprime_self, Int.isUnit_iff] at hc
    omega
  have hcongr : a % 4 = b % 4 := by
    have h1 : a % 4 = 1 ∨ a % 4 = 3 := by omega
    have h2 : b % 4 = 1 ∨ b % 4 = 3 := by omega
    rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
    · omega
    · have : (a * b) % 4 = 3 := by rw [Int.mul_emod, ha1, hb1]; norm_num
      omega
    · have : (a * b) % 4 = 3 := by rw [Int.mul_emod, ha1, hb1]; norm_num
      omega
    · omega
  have hprod : 21 ≤ a * b := by
    by_cases hlt : a < b
    · have hgap : a + 4 ≤ b := by omega
      nlinarith
    · have hgap : b + 4 ≤ a := by omega
      nlinarith
  exact ⟨by omega, ha3, hb3, hcongr⟩

/-- Four-shell interior bound for `n ≥ 10` at radius `x ^ n ≤ 7 / 20`. -/
theorem interior_bound_sharp {n : ℕ} (hn : 10 ≤ n) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ^ n ≤ 7 / 20) :
    (∑ i ∈ range n, ∑ j ∈ range n,
      x ^ (n * ((i + 1) + (j + 1)) - (i + 1) * (j + 1))) ≤ 23 / 50 := by
  have hx1 : x ≤ 1 := by
    by_contra! h
    have := one_le_pow₀ h.le (n := n)
    linarith
  have small (e k : ℕ) (c : ℝ) (hc : 0 ≤ c)
      (he : n * k ≤ e * 10) (hb : (7 / 20 : ℝ) ^ k ≤ c ^ 10) : x ^ e ≤ c := by
    apply le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) hc
    rw [← pow_mul]
    apply (pow_le_pow_of_le_one hx hx1 he).trans
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hx' _).trans hb
  let f := fun i j : ℕ => x ^ (n * ((i + 1) + (j + 1)) - (i + 1) * (j + 1))
  have step (i j : ℕ) (hi : i < n) : f i j ≤ (7 / 20 : ℝ) ^ (i + 1) := by
    have e : n * (i + 1) ≤ n * ((i + 1) + (j + 1)) - (i + 1) * (j + 1) := by
      rw [Nat.mul_add n (i + 1) (j + 1)]
      have := Nat.mul_le_mul_right (j + 1) (show i + 1 ≤ n from hi)
      omega
    apply (pow_le_pow_of_le_one hx hx1 e).trans
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hx' _
  have symm (i j : ℕ) : f i j = f j i := by
    unfold f
    rw [Nat.add_comm (i + 1) (j + 1), Nat.mul_comm (i + 1) (j + 1)]
  have bound (k : ℕ) (hk : 4 ≤ k) (hle : k ≤ n) :
      (∑ i ∈ range k, ∑ j ∈ range k, f i j) +
        ((11 / 10 : ℝ) * (k : ℝ) + 6 / 5) * (7 / 20 : ℝ) ^ k ≤ 23 / 50 := by
    induction k, hk using Nat.le_induction with
    | base =>
      have h11 := small (n * 2 - 1) 19 (137 / 1000) (by norm_num) (by omega) (by norm_num)
      have h12 := small (n * 3 - 2) 28 (53 / 1000) (by norm_num) (by omega) (by norm_num)
      have h13 := small (n * 4 - 3) 37 (21 / 1000) (by norm_num) (by omega) (by norm_num)
      have h14 := small (n * 5 - 4) 46 (8 / 1000) (by norm_num) (by omega) (by norm_num)
      have h22 := small (n * 4 - 4) 36 (23 / 1000) (by norm_num) (by omega) (by norm_num)
      have h23 := small (n * 5 - 6) 44 (10 / 1000) (by norm_num) (by omega) (by norm_num)
      have h24 := small (n * 6 - 8) 52 (5 / 1000) (by norm_num) (by omega) (by norm_num)
      have h33 := small (n * 6 - 9) 51 (5 / 1000) (by norm_num) (by omega) (by norm_num)
      have h34 := small (n * 7 - 12) 58 (3 / 1000) (by norm_num) (by omega) (by norm_num)
      have h44 := small (n * 8 - 16) 64 (2 / 1000) (by norm_num) (by omega) (by norm_num)
      norm_num [sum_range_succ, f]
      linarith only [h11, h12, h13, h14, h22, h23, h24, h33, h34, h44]
    | succ k _ ih =>
      have line (m : ℕ) : (∑ j ∈ range m, f k j) ≤ (m : ℝ) * (7 / 20 : ℝ) ^ (k + 1) := by
        simpa using sum_le_sum (s := range m) (fun j _ => step k j hle)
      have col : (∑ i ∈ range k, f i k) ≤ (k : ℝ) * (7 / 20 : ℝ) ^ (k + 1) := by
        simpa only [symm k] using line k
      have edge := line (k + 1)
      rw [sum_range_succ]
      simp_rw [sum_range_succ (f := fun j => f _ j) (n := k)]
      rw [sum_add_distrib, ← sum_range_succ (f := f k)]
      push_cast at edge ⊢
      have hpow_pos : (0 : ℝ) ≤ (7 / 20 : ℝ) ^ k := by positivity
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
      have htail :
          ((k : ℝ) + ((k : ℝ) + 1)) * (7 / 20 : ℝ) ^ (k + 1) +
            ((11 / 10 : ℝ) * ((k : ℝ) + 1) + 6 / 5) * (7 / 20 : ℝ) ^ (k + 1) ≤
          ((11 / 10 : ℝ) * (k : ℝ) + 6 / 5) * (7 / 20 : ℝ) ^ k := by
        rw [pow_succ]
        nlinarith [mul_nonneg hk_nonneg hpow_pos]
      linarith only [ih (by omega), edge, col, htail]
  refine le_trans ?_ (bound n (by omega) le_rfl)
  exact le_add_of_nonneg_right (by positivity)

/-- Sharpened reciprocal house bound: for `n ≥ 10`, every root `z` of `f_n`
satisfies `‖z‖ ^ n < 20 / 7`. -/
theorem house_sharp {K : Type*} [NormedField K] {n : ℕ} (hn : 10 ≤ n) {z : K}
    (hz : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), z ^ (i * j)) = 0) :
    ‖z‖ ^ n < 20 / 7 := by
  by_contra! h
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega : n ≠ 0)] at h
    norm_num at h
  let w := z⁻¹
  let t := w ^ n
  have hw : ‖w‖ ^ n ≤ 7 / 20 := by
    unfold w
    rw [norm_inv, inv_pow, show (7 / 20 : ℝ) = (20 / 7 : ℝ)⁻¹ by norm_num]
    exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr h
  have ht : ‖t‖ ≤ 7 / 20 := by rwa [show t = w ^ n from rfl, norm_pow]
  let G := fun i j : ℕ => w ^ (n * (i + j) - i * j)
  have eq : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), G i j) = 0 := by
    calc
      _ = w ^ (n * n) * (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), z ^ (i * j)) := by
        rw [← sum_range_reflect (fun i => ∑ j ∈ range (n + 1), z ^ (i * j)), mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [← sum_range_reflect (fun j => z ^ (((n + 1) - 1 - i) * j)), mul_sum]
        apply sum_congr rfl
        intro j hj
        have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
        have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
        have sub : (n - i) * (n - j) ≤ n * n :=
          Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
        have e : n * (i + j) - i * j = n * n - (n - i) * (n - j) := by
          have hij : i * j ≤ n * (i + j) :=
            (Nat.mul_le_mul_right j hi').trans (Nat.mul_le_mul_left n (by omega))
          zify [hij, sub, hi', hj']
          ring
        unfold G
        rw [e, pow_sub₀ w (inv_ne_zero hz0) sub, Nat.add_sub_cancel]
        simp only [w, inv_pow, inv_inv]
      _ = 0 := by rw [hz, mul_zero]
  let I := ∑ i ∈ range n, ∑ j ∈ range n, G (i + 1) (j + 1)
  have hI : ‖I‖ ≤ 23 / 50 := by
    apply le_trans (norm_sum_le _ _)
    refine le_trans (sum_le_sum (fun i _ => norm_sum_le _ _)) ?_
    simp only [G, norm_pow]
    exact interior_bound_sharp hn (norm_nonneg w) hw
  have axes : (∑ i ∈ range (n + 1), t ^ i) + (∑ i ∈ range (n + 1), t ^ i) - 1 + I = 0 := by
    have e0 (j : ℕ) : G 0 j = t ^ j := by simp [G, t, pow_mul]
    have e1 (i : ℕ) : G i 0 = t ^ i := by simp [G, t, pow_mul]
    rw [sum_range_succ'] at eq
    simp_rw [e0, sum_range_succ' (n := n) (f := fun j => G _ j), sum_add_distrib, e1] at eq
    rw [sum_range_succ']
    rw [sum_range_succ'] at eq
    simp only [pow_zero] at eq ⊢
    unfold I
    linear_combination eq
  have iden : (1 : K) = -t + (t ^ (n + 1) + t ^ (n + 1)) - (1 - t) * I := by
    linear_combination (1 - t) * axes - 2 * mul_neg_geom_sum t (n + 1)
  have tail : ‖t ^ (n + 1)‖ ≤ (7 / 20 : ℝ) ^ 6 := by
    rw [norm_pow]
    apply (pow_le_pow_left₀ (norm_nonneg t) ht _).trans
    exact pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 7 / 20)
      (by norm_num) (by omega : 6 ≤ n + 1)
  have hmul : ‖(1 - t) * I‖ ≤ (1 + 7 / 20 : ℝ) * (23 / 50) := by
    rw [norm_mul]
    apply mul_le_mul _ hI (norm_nonneg _) (by norm_num)
    exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have bad := norm_sub_le (-t + (t ^ (n + 1) + t ^ (n + 1))) ((1 - t) * I)
  rw [← iden, norm_one] at bad
  have hneg := norm_add_le (-t) (t ^ (n + 1) + t ^ (n + 1))
  rw [norm_neg] at hneg
  have htail_num : (7 / 20 : ℝ) ^ 6 < 1 / 200 := by norm_num
  linarith only [bad, hneg, norm_add_le (t ^ (n + 1)) (t ^ (n + 1)), ht, tail, htail_num, hmul]

theorem prod_estimate_sharp {K : Type*} [NormedField K] (n : ℕ) (s : Multiset K)
    (hs : ∀ z ∈ s, ‖z‖ ^ n < 20 / 7) (hp : 0 < s.card) :
    ‖s.prod‖ ^ n < (20 / 7 : ℝ) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp at hp
  | @cons z s ih =>
    have hz := hs z (Multiset.mem_cons_self _ _)
    have aux : ‖s.prod‖ ^ n ≤ (20 / 7 : ℝ) ^ s.card := by
      by_cases h : s = 0
      · simp [h]
      · exact (ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
          (Multiset.card_pos.mpr h)).le
    rw [Multiset.prod_cons, norm_mul, mul_pow, Multiset.card_cons, pow_succ, mul_comm]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos aux hz (by positivity) (by positivity)

theorem monic_grid (n : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).Monic := by
  apply monic_of_injective (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective)
  simpa [Polynomial.map_sum, OMA.S_mo_405593.erdosPoly] using Erdos405593.erdos_monic n

theorem grid_natDegree (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).natDegree = n * n := by
  have hm := monic_grid n
  have h := hm.natDegree_map (Int.castRingHom ℚ)
  have iq : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).map
      (Int.castRingHom ℚ) = OMA.S_mo_405593.erdosPoly n := by
    simp [OMA.S_mo_405593.erdosPoly, Polynomial.map_sum]
  rw [iq, Erdos405593.erdos_natDegree n hn] at h
  exact h.symm

theorem grid_coeff_zero (n : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).coeff 0 = 2 * (n : ℤ) + 1 := by
  simp only [finsetSum_coeff]
  rw [sum_range_succ']
  simp only [Nat.zero_mul, pow_zero, coeff_one_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
  have rows (i : ℕ) : ∑ j ∈ range (n + 1), (X ^ ((i + 1) * j) : ℤ[X]).coeff 0 = 1 := by
    rw [sum_range_succ']
    simp [coeff_X_pow]
  simp_rw [rows]
  simp
  ring

theorem grid_eval_one (n : ℕ) :
    (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).eval 1 =
      ((n : ℤ) + 1) ^ 2 := by
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  push_cast
  ring

theorem grid_no_cyclotomic (m n : ℕ) (hm : 0 < m) :
    ¬ cyclotomic m ℤ ∣ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j) := by
  intro d
  have z := Polynomial.map_dvd (Int.castRingHom ℚ) d
  rw [map_cyclotomic_int] at z
  have iq : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).map
      (Int.castRingHom ℚ) = OMA.S_mo_405593.erdosPoly n := by
    simp [OMA.S_mo_405593.erdosPoly, Polynomial.map_sum]
  rw [iq] at z
  have h := (ErdosPhase.shifted_cyclotomics m n hm 0).mp (by simpa using z)
  rcases h with ⟨q, _, e⟩ | ⟨q, hq, e⟩
  · have : 0 ≤ (m : ℚ) * q * (q + 2) := by positivity
    linarith
  · have qpos : 0 < q := by
      cases q with
      | zero => simp at hq
      | succ q => omega
    have : 0 < (m : ℚ) * (q : ℚ) ^ 2 := by positivity
    linarith

/-- A product of real numbers each at least `1` is at least `1`. -/
theorem multiset_one_le_prod {s : Multiset ℝ} (hge : ∀ x ∈ s, 1 ≤ x) : 1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : 1 ≤ a := hge a (Multiset.mem_cons_self _ _)
    have hs : 1 ≤ s.prod := ih (fun x hx => hge x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.prod_cons]
    nlinarith

/-- Norm of a multiset product in a normed field equals the product of the norms. -/
theorem norm_multiset_prod' {K : Type*} [NormedField K] (s : Multiset K) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

/-- If a product of real numbers each at least `1` equals `1`, every factor equals `1`. -/
theorem multiset_prod_eq_one_of_ge_one {s : Multiset ℝ}
    (hge : ∀ x ∈ s, 1 ≤ x) (hprod : s.prod = 1) : ∀ x ∈ s, x = 1 := by
  induction s using Multiset.induction_on with
  | empty => intro x hx; simp at hx
  | @cons a s ih =>
    have ha : 1 ≤ a := hge a (Multiset.mem_cons_self _ _)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => hge x (Multiset.mem_cons_of_mem hx)
    have hsp : 1 ≤ s.prod := multiset_one_le_prod hs
    rw [Multiset.prod_cons] at hprod
    have ha1 : a = 1 := by nlinarith
    have hsp1 : s.prod = 1 := by rw [ha1, one_mul] at hprod; exact hprod
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · exact ha1
    · exact ih hs hsp1 x hx'

/-- Under `H1`, no nonempty submultiset of roots of `f_n` in its splitting field has
an algebraic-unit product. -/
theorem no_unit_subproduct {n : ℕ}
    (h1 : ∀ z : ℂ, (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), z ^ (i * j)) = 0 → 1 ≤ ‖z‖)
    {L : Type*} [Field L] [CharZero L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (φ : L →ₐ[ℚ] ℂ)
    (hsplit : ((∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).map
      (algebraMap ℤ L)).Splits)
    {u : Multiset L}
    (hu : u ≤ ((∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).map
      (algebraMap ℤ L)).roots)
    (hunit : IsIntegral ℤ u.prod⁻¹) : u = 0 := by
  by_contra hne0
  let P : ℤ[X] := ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)
  have hP : P.Monic := monic_grid n
  let PL : L[X] := P.map (algebraMap ℤ L)
  have hPL : PL.Monic := hP.map _
  have hPL_mapC : PL.map φ.toRingHom = P.map (Int.castRingHom ℂ) := by
    unfold PL
    rw [Polynomial.map_map]
    exact congrArg (P.map ·) (RingHom.ext_int _ _)
  have hgridC (z : ℂ) : (P.map (Int.castRingHom ℂ)).eval z =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), z ^ (i * j) := by
    simp [P, Polynomial.map_sum, eval_finsetSum]
  have root_norm_ge_one (r : L) (hr : r ∈ PL.roots) : 1 ≤ ‖φ r‖ := by
    apply h1
    rw [← hgridC]
    have hr0 : PL.eval r = 0 := (mem_roots hPL.ne_zero).mp hr
    have hmap : (PL.map φ.toRingHom).eval (φ.toRingHom r) = φ.toRingHom (PL.eval r) := by
      rw [eval_map]
      simpa only [eval, RingHom.comp_id] using
        (Polynomial.hom_eval₂ PL (RingHom.id L) φ.toRingHom r).symm
    rw [hPL_mapC, hr0, map_zero] at hmap
    exact hmap
  have root_int (r : L) (hr : r ∈ PL.roots) : IsIntegral ℤ r := by
    refine ⟨P, hP, ?_⟩
    change aeval r P = 0
    rw [← eval_map_algebraMap]
    exact (mem_roots hPL.ne_zero).mp hr
  have roots_aut (σ : L ≃ₐ[ℚ] L) (r : L) (hr : r ∈ PL.roots) : σ r ∈ PL.roots := by
    rw [mem_roots hPL.ne_zero] at hr ⊢
    change PL.eval (σ r) = 0
    have heq : PL.map σ.toRingHom = PL := by
      unfold PL
      rw [Polynomial.map_map]
      exact congrArg (P.map ·) (RingHom.ext_int _ _)
    have hmap : (PL.map σ.toRingHom).eval (σ.toRingHom r) = σ.toRingHom (PL.eval r) := by
      rw [eval_map]
      simpa only [eval, RingHom.comp_id] using
        (Polynomial.hom_eval₂ PL (RingHom.id L) σ.toRingHom r).symm
    rw [heq, hr, map_zero] at hmap
    exact hmap
  have hint_prod : IsIntegral ℤ u.prod :=
    IsIntegral.multiset_prod (fun r hr => root_int r (Multiset.mem_of_le hu hr))
  have norm_int_of_int {x : L} (hx : IsIntegral ℤ x) : IsIntegral ℤ (Algebra.norm ℚ x) := by
    have hprod_int : IsIntegral ℤ (∏ σ : L ≃ₐ[ℚ] L, σ x) := by
      apply IsIntegral.prod
      intro σ _
      obtain ⟨q, hq, hq0⟩ := hx
      refine ⟨q, hq, ?_⟩
      change q.eval₂ (algebraMap ℤ L) (σ.toRingHom x) = 0
      have heq : σ.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ L := RingHom.ext_int _ _
      rw [← heq, ← Polynomial.hom_eval₂ q (algebraMap ℤ L) σ.toRingHom x, hq0, map_zero]
    rw [← Algebra.norm_eq_prod_automorphisms] at hprod_int
    obtain ⟨q, hq, hq0⟩ := hprod_int
    refine ⟨q, hq, ?_⟩
    change q.eval₂ (algebraMap ℤ ℚ) (Algebra.norm ℚ x) = 0
    apply (algebraMap ℚ L).injective
    rw [map_zero, Polynomial.hom_eval₂ q (algebraMap ℤ ℚ) (algebraMap ℚ L),
      RingHom.ext_int ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L)]
    exact hq0
  have hn1 : IsIntegral ℤ (Algebra.norm ℚ u.prod) := norm_int_of_int hint_prod
  have hn2 : IsIntegral ℤ (Algebra.norm ℚ u.prod⁻¹) := norm_int_of_int hunit
  obtain ⟨k1, hk1⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn1
  obtain ⟨k2, hk2⟩ := IsIntegrallyClosed.isIntegral_iff.mp hn2
  have hmul_norm : Algebra.norm ℚ u.prod * Algebra.norm ℚ u.prod⁻¹ = 1 := by
    rw [← map_mul]
    have hnz : u.prod ≠ 0 := by
      intro hz
      have h0 : (0 : L) ∈ u := Multiset.prod_eq_zero_iff.mp hz
      have := root_norm_ge_one 0 (Multiset.mem_of_le hu h0)
      rw [map_zero, norm_zero] at this
      linarith
    rw [mul_inv_cancel₀ hnz, map_one]
  have hk_mul : k1 * k2 = 1 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    change (algebraMap ℤ ℚ k1) * (algebraMap ℤ ℚ k2) = 1
    rw [hk1, hk2, hmul_norm]
  have hk1_abs : |(k1 : ℝ)| = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hk_mul with rfl | rfl <;> norm_num
  have hprod_aut_norm : (∏ σ : L ≃ₐ[ℚ] L, ‖φ (σ u.prod)‖) = 1 := by
    rw [← norm_prod, ← map_prod φ, ← Algebra.norm_eq_prod_automorphisms, ← hk1]
    have hmap_int : φ (algebraMap ℚ L (algebraMap ℤ ℚ k1)) = (k1 : ℂ) := by
      simp
    rw [hmap_int, Complex.norm_intCast, hk1_abs]
  have hge_aut : ∀ σ : L ≃ₐ[ℚ] L, 1 ≤ ‖φ (σ u.prod)‖ := by
    intro σ
    rw [map_multiset_prod, map_multiset_prod, norm_multiset_prod']
    apply multiset_one_le_prod
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    exact root_norm_ge_one (σ w) (roots_aut σ w (Multiset.mem_of_le hu hw))
  have hall_aut_one : ∀ σ : L ≃ₐ[ℚ] L, ‖φ (σ u.prod)‖ = 1 := by
    intro σ
    have hms := multiset_prod_eq_one_of_ge_one
      (s := (Finset.univ : Finset (L ≃ₐ[ℚ] L)).val.map (fun τ => ‖φ (τ u.prod)‖))
      (fun x hx => by
        obtain ⟨τ, _, rfl⟩ := Multiset.mem_map.mp hx
        exact hge_aut τ)
      (show ((Finset.univ : Finset (L ≃ₐ[ℚ] L)).val.map (fun τ => ‖φ (τ u.prod)‖)).prod = 1 from
        hprod_aut_norm)
    exact hms _ (Multiset.mem_map.mpr ⟨σ, Finset.mem_univ σ, rfl⟩)
  obtain ⟨r0, hr0⟩ := Multiset.exists_mem_of_ne_zero hne0
  have hall_conj_one : ∀ σ : L ≃ₐ[ℚ] L, ‖φ (σ r0)‖ = 1 := by
    intro σ
    have hσ := hall_aut_one σ
    rw [map_multiset_prod, map_multiset_prod, norm_multiset_prod'] at hσ
    have hms := multiset_prod_eq_one_of_ge_one
      (s := ((u.map σ).map φ).map norm)
      (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
        exact root_norm_ge_one (σ w) (roots_aut σ w (Multiset.mem_of_le hu hw)))
      hσ
    exact hms _ (Multiset.mem_map.mpr ⟨φ (σ r0),
      Multiset.mem_map.mpr ⟨σ r0, Multiset.mem_map.mpr ⟨r0, hr0, rfl⟩, rfl⟩, rfl⟩)
  have hr0_int : IsIntegral ℤ r0 := root_int r0 (Multiset.mem_of_le hu hr0)
  have hr0_intC : IsIntegral ℤ (φ r0) := by
    obtain ⟨q, hq, hq0⟩ := hr0_int
    refine ⟨q, hq, ?_⟩
    change q.eval₂ (algebraMap ℤ ℂ) (φ.toRingHom r0) = 0
    have hcomp : φ.toRingHom.comp (algebraMap ℤ L) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [← hcomp, ← Polynomial.hom_eval₂ q (algebraMap ℤ L) φ.toRingHom r0, hq0, map_zero]
  let q : ℤ[X] := minpoly ℤ (φ r0)
  have hq_monic : q.Monic := minpoly.monic hr0_intC
  have hq_dvd : q ∣ P := by
    apply minpoly.isIntegrallyClosed_dvd hr0_intC
    change aeval (φ r0) P = 0
    rw [← eval_map_algebraMap]
    have hr0_eval : PL.eval r0 = 0 := (mem_roots hPL.ne_zero).mp (Multiset.mem_of_le hu hr0)
    have hmap : (PL.map φ.toRingHom).eval (φ.toRingHom r0) = φ.toRingHom (PL.eval r0) := by
      rw [eval_map]
      simpa only [eval, RingHom.comp_id] using
        (Polynomial.hom_eval₂ PL (RingHom.id L) φ.toRingHom r0).symm
    rw [hPL_mapC, hr0_eval, map_zero] at hmap
    exact hmap
  have hq_pos : 0 < q.natDegree := minpoly.natDegree_pos hr0_intC
  have hq_noX : ¬ X ∣ q := by
    intro hx
    have hxp : X ∣ P := hx.trans hq_dvd
    rw [X_dvd_iff, grid_coeff_zero] at hxp
    omega
  have hq_mapQ : q.map (algebraMap ℤ ℚ) = minpoly ℚ r0 := by
    have h1 : q.map (algebraMap ℤ ℚ) = minpoly ℚ (φ r0) :=
      (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hr0_intC).symm
    rw [h1, minpoly.algHom_eq φ φ.injective]
  have hq_roots_one : ∀ w ∈ (q.map (Int.castRingHom ℂ)).roots, ‖w‖ = 1 := by
    intro w hw
    have hdivC : q.map (Int.castRingHom ℂ) ∣ P.map (Int.castRingHom ℂ) :=
      Polynomial.map_dvd (Int.castRingHom ℂ) hq_dvd
    have hwP : w ∈ (P.map (Int.castRingHom ℂ)).roots :=
      Multiset.mem_of_le (roots.le_of_dvd (hP.map _).ne_zero hdivC) hw
    rw [← hPL_mapC, hsplit.roots_map_of_injective φ.injective] at hwP
    obtain ⟨r', hr'P, rfl⟩ := Multiset.mem_map.mp hwP
    have hqw : (q.map (Int.castRingHom ℂ)).eval (φ r') = 0 :=
      (mem_roots (hq_monic.map _).ne_zero).mp hw
    have haeval_r' : aeval r' (minpoly ℚ r0) = 0 := by
      apply φ.injective
      change φ (aeval r' (minpoly ℚ r0)) = φ 0
      rw [map_zero, ← aeval_algHom_apply φ r' (minpoly ℚ r0), ← hq_mapQ,
        aeval_def, eval₂_map,
        RingHom.ext_int ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (Int.castRingHom ℂ),
        ← eval_map]
      exact hqw
    have hr0_intQ : IsIntegral ℚ r0 := IsIntegral.tower_top hr0_int
    have hconj : IsConjRoot ℚ r0 r' := by
      rw [isConjRoot_def]
      exact minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hr0_intQ)
        haeval_r' (minpoly.monic hr0_intQ)
    obtain ⟨σ, hσ⟩ := hconj.exists_algEquiv
    have hr' : r' = σ.symm r0 := by
      rw [← hσ, AlgEquiv.symm_apply_apply]
    change ‖φ r'‖ = 1
    rw [hr']
    exact hall_conj_one σ.symm
  have hq_mahler : (q.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      (hq_monic.map _).leadingCoeff, norm_one, one_mul]
    have hall1 : ∀ y ∈ (q.map (Int.castRingHom ℂ)).roots.map (fun w => max (1 : ℝ) ‖w‖),
        y = 1 := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
      rw [hq_roots_one w hw, max_self]
    exact Multiset.prod_eq_one hall1
  obtain ⟨m, hm, hdvd⟩ := Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one
    hq_mahler hq_noX (natDegree_pos_iff_degree_pos.mp hq_pos).ne'
  exact grid_no_cyclotomic m n hm (hdvd.trans hq_dvd)

/-- Cancelling common roots from two selections of the same size and product `a`
gives disjoint equal-size submultisets whose common product is an algebraic unit. -/
theorem unique_choice {L : Type*} [Field L] [CharZero L] {R s t : Multiset L}
    (hint : ∀ z ∈ R, IsIntegral ℤ z) (hs : s ≤ R) (ht : t ≤ R) (hcard : s.card = t.card)
    {a b : ℤ} (ha : 1 < a) (hc : IsCoprime a b) (m d : ℕ)
    (hr : (-1 : L) ^ m * R.prod = (a : L) * b)
    (hsa : (-1 : L) ^ d * s.prod = a) (hta : (-1 : L) ^ d * t.prod = a)
    (hu : ∀ u : Multiset L, u ≤ R → IsIntegral ℤ u.prod⁻¹ → u = 0) : s = t := by
  classical
  let u := s - t
  let c := s ∩ t
  let r := R - t
  have us : u + c = s := Multiset.sub_add_inter _ _
  have rt : r + t = R := tsub_add_cancel_of_le ht
  have ur : u ≤ r := tsub_le_tsub_right hs _
  have uz : u ≤ R := (Multiset.sub_le_self _ _).trans hs
  have anz : (a : L) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have ae := hsa
  rw [← us, Multiset.prod_add] at ae
  have be : (-1 : L) ^ m * (-1 : L) ^ d * r.prod = (b : L) := by
    apply mul_left_cancel₀ anz
    rw [← hr, ← rt, Multiset.prod_add, ← hta]
    have one : (-1 : L) ^ d * (-1 : L) ^ d = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : L) ^ m * r.prod * t.prod * one
  have unit : IsIntegral ℤ u.prod⁻¹ := by
    obtain ⟨x, y, e⟩ := hc
    have e' : (x : L) * a + (y : L) * b = 1 := by exact_mod_cast e
    let w := r - u
    have wu : w + u = r := tsub_add_cancel_of_le ur
    rw [← wu, Multiset.prod_add] at be
    have inv : u.prod⁻¹ =
        x * ((-1 : L) ^ d * c.prod) + y * ((-1 : L) ^ m * (-1 : L) ^ d * w.prod) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← ae, ← be] at e'
      linear_combination e'
    rw [inv]
    have hneg : IsIntegral ℤ (-1 : L) := isIntegral_one.neg
    have hc' : IsIntegral ℤ c.prod :=
      IsIntegral.multiset_prod (fun z hz => hint z
        (Multiset.mem_of_le (Multiset.inter_le_left.trans hs) hz))
    have hw : IsIntegral ℤ w.prod :=
      IsIntegral.multiset_prod (fun z hz => hint z
        (Multiset.mem_of_le ((Multiset.sub_le_self r u).trans (Multiset.sub_le_self R t)) hz))
    exact ((isIntegral_intCast x).mul ((hneg.pow d).mul hc')).add
      ((isIntegral_intCast y).mul (((hneg.pow m).mul (hneg.pow d)).mul hw))
  have zero := hu u uz unit
  apply Multiset.eq_of_le_of_card_le _ hcard.ge
  rw [← us, zero, zero_add]
  exact Multiset.inter_le_right

/-- A Galois-invariant multiset of algebraic integers in a finite Galois extension of `ℚ`
defines a monic polynomial in `ℤ[X]`. -/
theorem descend_poly_to_int {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (s : Multiset L) (hint : ∀ r ∈ s, IsIntegral ℤ r)
    (hinv : ∀ σ : L ≃ₐ[ℚ] L, s.map σ = s) :
    ∃ A : ℤ[X], A.map (Int.castRingHom L) = (s.map (fun r => X - C r)).prod := by
  classical
  let AL : L[X] := (s.map (fun r => X - C r)).prod
  have hcoeff_int : ∀ k : ℕ, IsIntegral ℤ (AL.coeff k) := by
    have aux : ∀ t : Multiset L, (∀ r ∈ t, IsIntegral ℤ r) →
        ∀ k : ℕ, IsIntegral ℤ ((t.map (fun r => X - C r)).prod.coeff k) := by
      intro t
      induction t using Multiset.induction_on with
      | empty =>
        intro _ k
        simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      | @cons r t ih =>
        intro ht k
        have hr : IsIntegral ℤ r := ht r (Multiset.mem_cons_self _ _)
        have htl : ∀ x ∈ t, IsIntegral ℤ x := fun x hx => ht x (Multiset.mem_cons_of_mem hx)
        rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, coeff_sub, coeff_C_mul]
        have h1 : IsIntegral ℤ ((X * (t.map (fun x => X - C x)).prod).coeff k) := by
          cases k with
          | zero => simp [isIntegral_zero]
          | succ k => rw [coeff_X_mul]; exact ih htl k
        exact h1.sub (hr.mul (ih htl k))
    exact aux s hint
  have hmap_AL : ∀ σ : L ≃ₐ[ℚ] L, AL.map σ.toRingHom = AL := by
    intro σ
    dsimp [AL]
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    calc
      Multiset.map (Polynomial.map σ.toRingHom ∘ fun r : L => X - C r) s
          = Multiset.map (fun r : L => X - C (σ r)) s :=
        Multiset.map_congr rfl (fun r _ => by simp)
      _ = Multiset.map (fun r : L => X - C r) (s.map σ) :=
        (Multiset.map_map (fun r : L => X - C r) σ s).symm
      _ = Multiset.map (fun r : L => X - C r) s := by rw [hinv σ]
  have hcoeff_Z : ∀ k : ℕ, ∃ m : ℤ, Int.castRingHom L m = AL.coeff k := by
    intro k
    have hfixed : ∀ σ : L ≃ₐ[ℚ] L, σ (AL.coeff k) = AL.coeff k := by
      intro σ
      have h := congrArg (fun p : L[X] => p.coeff k) (hmap_AL σ)
      simpa [coeff_map] using h
    obtain ⟨c, hc⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (AL.coeff k)).mpr hfixed
    have hc_int : IsIntegral ℤ c := by
      have h1 : IsIntegral ℤ (algebraMap ℚ L c) := by rw [hc]; exact hcoeff_int k
      obtain ⟨q, hq, hq0⟩ := h1
      refine ⟨q, hq, ?_⟩
      change q.eval₂ (algebraMap ℤ ℚ) c = 0
      apply (algebraMap ℚ L).injective
      rw [map_zero, Polynomial.hom_eval₂ q (algebraMap ℤ ℚ) (algebraMap ℚ L),
        RingHom.ext_int ((algebraMap ℚ L).comp (algebraMap ℤ ℚ)) (algebraMap ℤ L)]
      exact hq0
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc_int
    refine ⟨m, ?_⟩
    rw [← hc, ← hm]
    simp
  let A : ℤ[X] := ∑ k ∈ range (AL.natDegree + 1), C (Classical.choose (hcoeff_Z k)) * X ^ k
  refine ⟨A, ?_⟩
  have hmap : A.map (Int.castRingHom L) = ∑ k ∈ range (AL.natDegree + 1), C (AL.coeff k) * X ^ k := by
    simp only [A, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    apply sum_congr rfl
    intro k _
    rw [Classical.choose_spec (hcoeff_Z k)]
  rw [hmap, ← Polynomial.as_sum_range_C_mul_X_pow AL]

/-- Every positive-degree monic integer factor of `f_n` for even `n` is strictly
positive at `1`. -/
theorem eval_one_pos_of_dvd {n : ℕ} (hne : Even n) {g : ℤ[X]} (hg : g.Monic)
    (hd : 0 < g.natDegree)
    (dv : g ∣ ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)) :
    0 < g.eval 1 := by
  by_contra! bad
  let G := g.map (Int.castRingHom ℝ)
  have hm : G.Monic := hg.map _
  have hgD : 0 < G.degree :=
    natDegree_pos_iff_degree_pos.mp (by simpa [G, hg.natDegree_map] using hd)
  have ht := G.tendsto_atTop_of_leadingCoeff_nonneg hgD (by rw [hm.leadingCoeff]; norm_num)
  obtain ⟨b, hb, hF⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and (ht.eventually_ge_atTop 0)).exists
  have hb1 : G.eval 1 ≤ 0 := by
    have : G.eval 1 = ((g.eval 1 : ℤ) : ℝ) := by simp [G, eval_map]
    rw [this]
    exact_mod_cast bad
  obtain ⟨x, _, hzero⟩ := intermediate_value_Icc hb G.continuous.continuousOn ⟨hb1, hF⟩
  have hgQ := map_dvd (Int.castRingHom ℚ) dv
  have iq : (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)).map
      (Int.castRingHom ℚ) = OMA.S_mo_405593.erdosPoly n := by
    simp [OMA.S_mo_405593.erdosPoly, Polynomial.map_sum]
  rw [iq] at hgQ
  obtain ⟨w, hw⟩ := hgQ
  have val := Erdos405593.even_positive hne x
  rw [hw, map_mul] at val
  have gz : (g.map (Int.castRingHom ℚ)).aeval x = 0 := by
    have maps : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ := by ext; simp
    simpa [G, aeval_def, eval_map, eval₂_map, maps] using hzero
  simp [gz] at val

theorem main : H1 → H2 → OMA.R_mo_405593_R1_H2_R1.H1 := by
  classical
  intro h1 h2 n _ hne a b ha hb hab hc d hd2 h2d hde _
  obtain ⟨hn10, ha3, hb3, hcongr⟩ := even_split_bounds hne ha hb hab hc
  by_contra! hex
  let P : ℤ[X] := ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℤ[X]) ^ (i * j)
  have hP : P.Monic := monic_grid n
  have hPdeg : P.natDegree = n * n := grid_natDegree n (by omega)
  have hmod : ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ A : (ZMod p)[X], A.Monic ∧ A.natDegree = d ∧
      A.coeff 0 = (a : ZMod p) ∧ A ∣ P.map (Int.castRingHom (ZMod p)) := by
    intro p hp hp2
    simpa only [P, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X] using hex p hp hp2
  obtain ⟨sC, hsC, hcardC, heC⟩ := odd_prime_transfer (K := ℂ) P hP d a hmod
  let FC : ℂ[X] := P.map (algebraMap ℤ ℂ)
  have hFC : FC.Monic := hP.map _
  have hFC_grid : FC = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), (X : ℂ[X]) ^ (i * j) := by
    simp [FC, P, Polynomial.map_sum]
  have hbound : (a : ℝ) ^ n < (20 / 7 : ℝ) ^ d := by
    have hnorm : ‖sC.prod‖ = (a : ℝ) := by
      have e := congrArg norm heC
      simpa [norm_mul, norm_pow, Complex.norm_intCast,
        abs_of_pos (by exact_mod_cast (by omega : 0 < a) : (0 : ℝ) < a)] using e
    rw [← hnorm, ← hcardC]
    refine prod_estimate_sharp n sC ?_ (by omega)
    intro z hz
    apply house_sharp hn10
    have hroot := (mem_roots hFC.ne_zero).mp (Multiset.mem_of_le hsC hz)
    simpa [hFC_grid, eval_finsetSum] using hroot
  have hnd : n < d := by
    by_contra! hle
    have h1' : (20 / 7 : ℝ) ^ d ≤ (20 / 7 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hle
    have h2' : (20 / 7 : ℝ) ^ n ≤ (a : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by
        have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha3
        linarith) n
    linarith
  let PQ : ℚ[X] := P.map (algebraMap ℤ ℚ)
  let L := PQ.SplittingField
  have : Normal ℚ L := Polynomial.SplittingField.instNormal PQ
  have : IsGalois ℚ L := IsGalois.mk
  have hsplitQ : (PQ.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  let φ : L →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift PQ hsplitQ
  let PL : L[X] := P.map (algebraMap ℤ L)
  have hPL_eq : PL = PQ.map (algebraMap ℚ L) := by
    unfold PL PQ
    rw [Polynomial.map_map]
    exact congrArg (P.map ·) (RingHom.ext_int _ _)
  have hPL : PL.Monic := hP.map _
  have hsplit : PL.Splits := by
    rw [hPL_eq]
    exact Polynomial.SplittingField.splits PQ
  have hPL_mapC : PL.map φ.toRingHom = FC := by
    unfold PL FC
    rw [Polynomial.map_map]
    exact congrArg (P.map ·) (RingHom.ext_int _ _)
  have hroots_map : PL.roots.map φ = FC.roots := by
    rw [← hPL_mapC]
    exact (hsplit.roots_map_of_injective φ.injective).symm
  have hsC_mem : sC ∈ Multiset.powersetCard d (PL.roots.map φ) := by
    rw [hroots_map]
    exact Multiset.mem_powersetCard.mpr ⟨hsC, hcardC⟩
  rw [Multiset.powersetCard_map] at hsC_mem
  obtain ⟨s, hs_mem, hs_map⟩ := Multiset.mem_map.mp hsC_mem
  obtain ⟨hs, hscard⟩ := Multiset.mem_powersetCard.mp hs_mem
  have heL : (-1 : L) ^ d * s.prod = (a : L) := by
    apply φ.injective
    change φ ((-1 : L) ^ d * s.prod) = φ (a : L)
    rw [map_mul, map_pow, map_neg, map_one, map_multiset_prod, hs_map, heC, map_intCast]
  have hint_L : ∀ r ∈ PL.roots, IsIntegral ℤ r := by
    intro r hr
    refine ⟨P, hP, ?_⟩
    change aeval r P = 0
    rw [← eval_map_algebraMap]
    exact (mem_roots hPL.ne_zero).mp hr
  have hPL_roots_prod : (-1 : L) ^ PL.natDegree * PL.roots.prod = (a : L) * b := by
    rw [← hsplit.coeff_zero_eq_prod_roots_of_monic hPL, ← Int.cast_mul, hab]
    have hc0 : P.coeff 0 = 2 * (n : ℤ) + 1 := grid_coeff_zero n
    have h1' : PL.coeff 0 = (P.coeff 0 : L) := by simp [PL, coeff_map]
    rw [h1', hc0]
  have hroots_aut : ∀ σ : L ≃ₐ[ℚ] L, PL.roots.map σ = PL.roots := by
    intro σ
    have heq : PL.map σ.toRingHom = PL := by
      unfold PL
      rw [Polynomial.map_map]
      exact congrArg (P.map ·) (RingHom.ext_int _ _)
    have h := hsplit.roots_map_of_injective (show Function.Injective σ.toRingHom from σ.injective)
    rw [heq] at h
    exact h.symm
  have hinv_s : ∀ σ : L ≃ₐ[ℚ] L, s.map σ = s := by
    intro σ
    have hσ_le : s.map σ ≤ PL.roots := by
      rw [← hroots_aut σ]
      exact Multiset.map_le_map hs
    have hσ_eq : (-1 : L) ^ d * (s.map σ).prod = (a : L) := by
      have h := congrArg σ heL
      rw [map_mul, map_pow, map_neg, map_one, map_multiset_prod, map_intCast] at h
      exact h
    exact unique_choice hint_L hσ_le hs (Multiset.card_map _ _) ha hc _ _
      hPL_roots_prod hσ_eq heL
      (fun u hu hunit => no_unit_subproduct (h1 n hn10 hne) φ hsplit hu hunit)
  let t := PL.roots - s
  have hts : t + s = PL.roots := tsub_add_cancel_of_le hs
  have hinv_t : ∀ σ : L ≃ₐ[ℚ] L, t.map σ = t := by
    intro σ
    have h := congrArg (Multiset.map σ) hts
    rw [Multiset.map_add, hinv_s σ, hroots_aut σ] at h
    exact add_right_cancel (h.trans hts.symm)
  obtain ⟨A, hA_map⟩ := descend_poly_to_int s
    (fun r hr => hint_L r (Multiset.mem_of_le hs hr)) hinv_s
  obtain ⟨B, hB_map⟩ := descend_poly_to_int t
    (fun r hr => hint_L r (Multiset.mem_of_le (Multiset.sub_le_self _ _) hr)) hinv_t
  have hAL_monic : ((s.map (fun r => X - C r)).prod).Monic :=
    monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hBL_monic : ((t.map (fun r => X - C r)).prod).Monic :=
    monic_multiset_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have hinjZ : Function.Injective (Int.castRingHom L) := Int.cast_injective
  have hA_monic : A.Monic := monic_of_injective hinjZ (hA_map ▸ hAL_monic)
  have hB_monic : B.Monic := monic_of_injective hinjZ (hB_map ▸ hBL_monic)
  have hAB : A * B = P := by
    apply Polynomial.map_injective (Int.castRingHom L) hinjZ
    rw [Polynomial.map_mul, hA_map, hB_map, ← Multiset.prod_add, ← Multiset.map_add,
      add_comm s t, hts, ← hsplit.eq_prod_roots_of_monic hPL]
    exact congrArg (P.map ·) (RingHom.ext_int _ _)
  have hA_deg : A.natDegree = d := by
    have h1' : (A.map (Int.castRingHom L)).natDegree = A.natDegree := hA_monic.natDegree_map _
    rw [← h1', hA_map, natDegree_multiset_prod_X_sub_C_eq_card, hscard]
  have hB_deg : B.natDegree = n * n - d := by
    have hsum : A.natDegree + B.natDegree = n * n := by
      rw [← hA_monic.natDegree_mul hB_monic, hAB, hPdeg]
    omega
  have hA_c0 : A.coeff 0 = a := by
    apply hinjZ
    have h := congrArg (fun p : L[X] => p.coeff 0) hA_map
    rw [coeff_map] at h
    have hc0 : ∀ u : Multiset L,
        ((u.map (fun r => X - C r)).prod).coeff 0 = (-1 : L) ^ u.card * u.prod := by
      intro u
      induction u using Multiset.induction_on with
      | empty => simp
      | @cons r u ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, mul_coeff_zero, ih,
          coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub,
          Multiset.card_cons, pow_succ, Multiset.prod_cons]
        ring
    rw [h, hc0 s, hscard, heL]
    rfl
  have hB_c0 : B.coeff 0 = b := by
    have h := congrArg (fun p : ℤ[X] => p.coeff 0) hAB
    rw [mul_coeff_zero, hA_c0, grid_coeff_zero, ← hab] at h
    exact mul_left_cancel₀ (by omega : a ≠ 0) h
  have hA_eval1 : 0 < A.eval 1 :=
    eval_one_pos_of_dvd hne hA_monic (by omega) ⟨B, hAB.symm⟩
  have hB_eval1 : 0 < B.eval 1 :=
    eval_one_pos_of_dvd hne hB_monic (by omega) ⟨A, by rw [mul_comm, hAB]⟩
  have hAB_eval1 : A.eval 1 * B.eval 1 = ((n : ℤ) + 1) ^ 2 := by
    rw [← eval_mul, hAB, grid_eval_one]
  exact h2 n hn10 hne A B hA_monic hB_monic hAB
    (by rw [hA_c0]; exact ha3) (by rw [hB_c0]; exact hb3)
    (by rw [hA_c0, hB_c0]; exact hc) (by rw [hA_c0, hB_c0]; exact hcongr)
    (by rw [hA_deg]; exact hde) (by rw [hA_deg]; exact hnd) (by rw [hA_deg]; exact h2d)
    (by rw [hA_c0, hA_deg]; exact hbound)
    hA_eval1 hB_eval1 hAB_eval1

end OMA.R_mo_405593_R1_H2_R1_H1_R1
