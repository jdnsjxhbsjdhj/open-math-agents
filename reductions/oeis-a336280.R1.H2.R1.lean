import OMAReductions.R_oeis_a336280_R1

-- Reduction oeis-a336280.R1.H2.R1 of step oeis-a336280.R1.H2
-- Credit: @justinehler

/-!
Jacobi-sum and consecutive-root reduction for Rees's second conjecture on OEIS A336280.

For primes `p < q` with `q = k * p + 1`, we prove unconditionally:
1. (Circulant eigenvector criterion) If there exists `u : ZMod q` with `u ^ p = 1` and
   `(1 + u) ^ p = 1`, then `(q : ℤ) ∣ wendt p`.
2. (Elementary Weil / Jacobi-sum lower bound) For any odd prime `p` and prime `q = k * p + 1`,
   counting solutions to `y ^ p = 1 ∧ (1 - y) ^ p = 1` via multiplicative character orthogonality
   and Jacobi sums over `ℂ` yields
     `k ^ 2 * N ≥ q + 1 - 2 * k - (k - 1) * (k - 2) * √q`.
   Hence whenever `(k - 1) ^ 2 * (k - 2) ^ 2 * q < (k * (p - 2) + 2) ^ 2`, we already have
   `(q : ℤ) ∣ wendt p`. This unconditionally settles all Sophie Germain primes (`k = 2`), all
   `k = 4` primes with `p ≥ 13`, and over 96% of all primes up to `10^6`.
3. (Small primes) Direct verification for every prime `p ≤ 31`.

The remaining problem splits cleanly into two independent conjectures without mentioning `wendt`:
* `H1` (Analytic number theory / quantitative Linnik bound for `1 mod p`): for every prime `p > 31`,
  the least prime `q = k * p + 1` satisfies `k ^ 2 ≤ 3 * p` (verified for all `p ≤ 2 * 10^6`).
* `H2` (Finite fields / post-Jacobi strip): for primes `p > 31` and `q = k * p + 1` with
  `k ^ 2 ≤ 3 * p` where the Jacobi-sum bound does not already apply, there still exists
  `u : ZMod q` with `u ^ p = 1` and `(1 + u) ^ p = 1` (verified for all `31 < p ≤ 10000`).
-/

namespace OMA.R_oeis_a336280_R1_H2_R1

open OMA.S_oeis_a336280 Matrix Finset

/-! ### Part 1: Circulant eigenvector criterion -/

private lemma row_eig_sum {R : Type*} [CommRing R] (n : ℕ) [NeZero n] (u : R)
    (hu : u ^ n = 1) (j : Fin n) :
    ∑ i : Fin n, u ^ (i : ℕ) * ((n.choose ((i - j : Fin n) : ℕ) : ℕ) : R) =
      ((1 + u) ^ n - 1) * u ^ (j : ℕ) := by
  rw [← Equiv.sum_comp (Equiv.addRight j)
    (fun i : Fin n => u ^ (i : ℕ) * ((n.choose ((i - j : Fin n) : ℕ) : ℕ) : R))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hpow : ∀ m : Fin n, u ^ ((m + j : Fin n) : ℕ) = u ^ (m : ℕ) * u ^ (j : ℕ) := by
    intro m
    rw [Fin.val_add, ← pow_eq_pow_mod _ hu, pow_add]
  simp_rw [hpow]
  have hfac :
      ∑ m : Fin n, u ^ (m : ℕ) * u ^ (j : ℕ) * ((n.choose (m : ℕ) : ℕ) : R) =
        (∑ m ∈ range n, u ^ m * ((n.choose m : ℕ) : R)) * u ^ (j : ℕ) := by
    rw [Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun m => u ^ m * ((n.choose m : ℕ) : R) * u ^ (j : ℕ)) n]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hfac]
  congr 1
  have hbin := add_pow u (1 : R) n
  rw [Finset.sum_range_succ] at hbin
  simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin
  rw [add_comm (1 : R) u, hbin, hu]
  ring

private lemma dvd_wendt_of_consecutive_roots {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    {u : ZMod q} (hu : u ^ p = 1) (hu1 : (1 + u) ^ p = 1) :
    (q : ℤ) ∣ wendt p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let C : Matrix (Fin p) (Fin p) (ZMod q) :=
    Matrix.circulant (fun i : Fin p => (p.choose i.val : ZMod q))
  have hCeq : (wendt p : ZMod q) = C.det := by
    change (Int.castRingHom (ZMod q)) (wendt p) = C.det
    rw [wendt, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_circulant]
    simp only [Int.coe_castRingHom, Int.cast_natCast, C]
  rw [hCeq, ← Matrix.det_transpose]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i : Fin p => u ^ (i : ℕ), ?_, ?_⟩
  · intro hv
    have h0 := congrFun hv ⟨0, hp.pos⟩
    simp only [pow_zero, Pi.zero_apply] at h0
    exact one_ne_zero h0
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.circulant_apply,
      Pi.zero_apply, C]
    have hsum := row_eig_sum p u hu j
    have hcomm :
        ∑ i : Fin p, ((p.choose ((i - j : Fin p) : ℕ) : ℕ) : ZMod q) * u ^ (i : ℕ) =
          ∑ i : Fin p, u ^ (i : ℕ) * ((p.choose ((i - j : Fin p) : ℕ) : ℕ) : ZMod q) :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm, hsum, hu1, sub_self, zero_mul]

private lemma exists_add_one_of_exists_one_sub {p q : ℕ} (hp : p.Prime) [Fact q.Prime]
    {y : ZMod q} (hy : y ^ p = 1) (hy1 : (1 - y) ^ p = 1) :
    ∃ u : ZMod q, u ^ p = 1 ∧ (1 + u) ^ p = 1 := by
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at hy
    exact zero_ne_one hy
  refine ⟨(1 - y) * y⁻¹, ?_, ?_⟩
  · rw [mul_pow, hy1, one_mul, inv_pow, hy, inv_one]
  · have h1 : 1 + (1 - y) * y⁻¹ = y⁻¹ := by
      field_simp [hy0]
      ring
    rw [h1, inv_pow, hy, inv_one]

/-! ### Part 2: Elementary Weil / Jacobi-sum lower bound -/

private lemma card_ker_pow_units {p q k : ℕ} (hp : p.Prime) [Fact q.Prime]
    (hk : k * p = q - 1) :
    Nat.card (MonoidHom.ker (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ)) = p := by
  have hq : q.Prime := Fact.out
  have hcardU : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcardU]
  have hkpos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    rw [hk0, zero_mul] at hk
    have := hq.two_le
    omega
  let H := MonoidHom.ker (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ)
  have hH : H = Subgroup.zpowers (g ^ k) := by
    ext x
    simp only [H, MonoidHom.mem_ker, powMonoidHom_apply, Subgroup.mem_zpowers_iff]
    constructor
    · intro hxp
      obtain ⟨m, rfl⟩ := hg x
      rw [← zpow_natCast, ← _root_.zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hord, ← hk] at hxp
      have hdvd : (k : ℤ) ∣ m := by
        have hmul : (k : ℤ) * (p : ℤ) ∣ m * (p : ℤ) := by
          simpa [Nat.cast_mul] using hxp
        exact (mul_dvd_mul_iff_right (Int.natCast_ne_zero.mpr hp.ne_zero)).mp hmul
      obtain ⟨t, rfl⟩ := hdvd
      refine ⟨t, ?_⟩
      rw [← zpow_natCast, ← _root_.zpow_mul]
    · rintro ⟨t, rfl⟩
      rw [← zpow_natCast, ← _root_.zpow_mul, ← zpow_natCast, ← _root_.zpow_mul]
      have hmul : (k : ℤ) * (t * (p : ℤ)) = (k * p : ℕ) * t := by push_cast; ring
      rw [hmul, hk, ← hord, _root_.zpow_mul, zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow]
  change Nat.card H = p
  rw [hH, Nat.card_zpowers, orderOf_pow, hord, ← hk]
  have hgcdk : (k * p).gcd k = k := Nat.gcd_eq_right (dvd_mul_right k p)
  rw [hgcdk, Nat.mul_div_cancel_left p hkpos]

private lemma star_jacobiSum_eq {q : ℕ} [Fact q.Prime] (χ ψ : MulChar (ZMod q) ℂ) :
    star (jacobiSum χ ψ) = jacobiSum χ⁻¹ ψ⁻¹ := by
  simp only [jacobiSum, star_sum, star_mul, MulChar.star_apply']
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

private lemma norm_jacobiSum_eq_sqrt {q : ℕ} [Fact q.Prime]
    {χ ψ : MulChar (ZMod q) ℂ} (hχ : χ ≠ 1) (hψ : ψ ≠ 1) (hχψ : χ * ψ ≠ 1) :
    ‖jacobiSum χ ψ‖ = Real.sqrt q := by
  have hchar : ringChar ℂ ≠ ringChar (ZMod q) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact Ne.symm (Fact.out : q.Prime).ne_zero
  have hprod := jacobiSum_mul_jacobiSum_inv hchar hχ hψ hχψ
  rw [← star_jacobiSum_eq, Complex.star_def, Complex.mul_conj', ZMod.card] at hprod
  have hre := congrArg Complex.re hprod
  have hnorm : ‖jacobiSum χ ψ‖ ^ 2 = (q : ℝ) := by
    simpa [← Complex.ofReal_pow] using hre
  rw [← Real.sqrt_sq (norm_nonneg (jacobiSum χ ψ)), hnorm]

private lemma jacobi_consecutive_roots {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hodd : Odd p) (hlt : p < q) (hmod : q % p = 1)
    (hjac : ((q - 1) / p - 1) ^ 2 * ((q - 1) / p - 2) ^ 2 * q <
      ((q - 1) / p * (p - 2) + 2) ^ 2) :
    ∃ y : ZMod q, y ^ p = 1 ∧ (1 - y) ^ p = 1 := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  set k := (q - 1) / p
  have hp3 : 3 ≤ p := by
    rcases hodd with ⟨m, hm⟩
    have := hp.two_le
    omega
  have hk_mul : k * p = q - 1 := by
    have hdiv : p ∣ q - 1 := ⟨q / p, by have := Nat.div_add_mod q p; omega⟩
    exact Nat.div_mul_cancel hdiv
  have hq_eq : q = k * p + 1 := by
    have := hq.pos
    omega
  have hk_ge2 : 2 ≤ k := by
    have hq_odd : Odd q := hq.odd_of_ne_two (by omega)
    rcases hq_odd with ⟨m, hm⟩
    rcases hodd with ⟨r, hr⟩
    by_contra h
    have hk1 : k ≤ 1 := by omega
    interval_cases k
    · omega
    · omega
  have hq_ne2 : q ≠ 2 := by omega
  let H : Subgroup (ZMod q)ˣ := MonoidHom.ker (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ)
  have hcardH : Nat.card H = p := card_ker_pow_units hp hk_mul
  have hexp_ne : Monoid.exponent (ZMod q)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero (Monoid.exponent (ZMod q)ˣ) := ⟨hexp_ne⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod q)ˣ) := inferInstance
  let X : Subgroup (MulChar (ZMod q) ℂ) :=
    (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod q) ℂ H).ofDual
  have hcardX : Nat.card X = k := by
    rw [MulChar.card_subgroupOrderIsoSubgroupMulChar]
    have hlag := Subgroup.card_mul_index H
    have hcardU : Nat.card (ZMod q)ˣ = k * p := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq, ← hk_mul]
    rw [Subgroup.index_eq_card, hcardH, hcardU] at hlag
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [mul_comm] using hlag)
  have : Finite (MulChar (ZMod q) ℂ) := inferInstance
  let : Fintype (MulChar (ZMod q) ℂ) := Fintype.ofFinite _
  let SX : Finset (MulChar (ZMod q) ℂ) := Finset.univ.filter (· ∈ X)
  have hmemSX : ∀ χ, χ ∈ SX ↔ χ ∈ X := by
    intro χ; simp [SX]
  have hSX_card : SX.card = k := by
    rw [← hcardX, Nat.card_eq_fintype_card]
    simpa [SX] using (Fintype.card_subtype (· ∈ X)).symm
  have h1_mem : (1 : MulChar (ZMod q) ℂ) ∈ SX := (hmemSX 1).mpr X.one_mem
  have horth : ∀ x : ZMod q, ∑ χ ∈ SX, χ x = if x ^ p = 1 then (k : ℂ) else 0 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have h0p : (0 : ZMod q) ^ p ≠ 1 := by
        rw [zero_pow hp.ne_zero]
        exact zero_ne_one
      rw [if_neg h0p]
      exact Finset.sum_eq_zero fun χ _ => χ.map_zero
    · let u : (ZMod q)ˣ := Units.mk0 x hx0
      by_cases hxp : x ^ p = 1
      · rw [if_pos hxp]
        have huH : u ∈ H := by
          change u ^ p = 1
          ext
          simpa [u] using hxp
        calc ∑ χ ∈ SX, χ x
            = ∑ _ ∈ SX, (1 : ℂ) := by
                refine Finset.sum_congr rfl fun χ hχ => ?_
                have hχX : χ ∈ X := (hmemSX χ).mp hχ
                have hval := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff.mp hχX) u huH
                simpa [u] using hval
          _ = (SX.card : ℂ) := by simp
          _ = (k : ℂ) := by rw [hSX_card]
      · rw [if_neg hxp]
        have huH : u ∉ H := by
          intro huH
          apply hxp
          have := congrArg Units.val (show u ^ p = 1 from huH)
          simpa [u] using this
        have hex : ∃ χ₀ ∈ X, χ₀ u ≠ 1 := by
          by_contra hall
          push Not at hall
          apply huH
          have hsym := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff (M := ZMod q)
            (R := ℂ) (X := X) (m := u)).mpr hall
          simpa [X] using hsym
        obtain ⟨χ₀, hχ₀X, hχ₀ne⟩ := hex
        have hshift : χ₀ x * ∑ χ ∈ SX, χ x = ∑ χ ∈ SX, χ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun χ _ => χ₀ * χ) ?_ ?_ ?_ ?_
          · intro χ hχ
            exact (hmemSX _).mpr (X.mul_mem hχ₀X ((hmemSX χ).mp hχ))
          · intro χ₁ _ χ₂ _ h
            exact mul_left_cancel h
          · intro χ hχ
            exact ⟨χ₀⁻¹ * χ, (hmemSX _).mpr (X.mul_mem (X.inv_mem hχ₀X) ((hmemSX χ).mp hχ)),
              by simp⟩
          · intro χ _
            exact (MulChar.mul_apply χ₀ χ x).symm
        have hzero : (χ₀ x - 1) * ∑ χ ∈ SX, χ x = 0 := by linear_combination hshift
        exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (by simpa [u] using hχ₀ne))
  -- Count solutions N
  let good : Finset (ZMod q) := Finset.univ.filter fun y => y ^ p = 1 ∧ (1 - y) ^ p = 1
  have hcount :
      ((k : ℂ) ^ 2) * (good.card : ℂ) = ∑ χ ∈ SX, ∑ ψ ∈ SX, jacobiSum χ ψ := by
    have h1 :
        ∑ y : ZMod q, (∑ χ ∈ SX, χ y) * (∑ ψ ∈ SX, ψ (1 - y)) =
          ((k : ℂ) ^ 2) * (good.card : ℂ) := by
      simp_rw [horth]
      have hterm : ∀ y : ZMod q,
          (if y ^ p = 1 then (k : ℂ) else 0) * (if (1 - y) ^ p = 1 then (k : ℂ) else 0) =
            if y ^ p = 1 ∧ (1 - y) ^ p = 1 then (k : ℂ) ^ 2 else 0 := by
        intro y
        by_cases h1 : y ^ p = 1 <;> by_cases h2 : (1 - y) ^ p = 1 <;> simp [h1, h2, sq]
      simp_rw [hterm, ← Finset.sum_filter]
      simp [good, mul_comm]
    rw [← h1]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [Finset.sum_comm]
    rfl
  -- Sum over X \ {1} of -χ(-1) equals 1
  have hneg1 : ∑ χ ∈ SX.erase 1, -χ (-1) = (1 : ℂ) := by
    have hneg1p : (-1 : ZMod q) ^ p ≠ 1 := by
      rw [hodd.neg_pow, one_pow]
      intro h
      have h2 : (2 : ZMod q) = 0 := by linear_combination -h
      have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
      have := Nat.le_of_dvd (by decide) hdvd
      omega
    have hsum0 := horth (-1)
    rw [if_neg hneg1p, ← Finset.add_sum_erase SX _ h1_mem] at hsum0
    have h1val : (1 : MulChar (ZMod q) ℂ) (-1) = 1 := by
      rw [MulChar.one_apply]
      exact (isUnit_one.neg)
    rw [h1val] at hsum0
    rw [Finset.sum_neg_distrib]
    linear_combination -hsum0
  -- Split the double sum over SX × SX
  let SX' := SX.erase 1
  have hSX'_card : SX'.card = k - 1 := by
    rw [Finset.card_erase_of_mem h1_mem, hSX_card]
  have hsplit :
      ∑ χ ∈ SX, ∑ ψ ∈ SX, jacobiSum χ ψ =
        ((q : ℂ) - 2 * (k : ℂ) + 1) +
          ∑ χ ∈ SX', ∑ ψ ∈ SX'.erase χ⁻¹, jacobiSum χ ψ := by
    rw [← Finset.add_sum_erase SX _ h1_mem]
    have hfirst : ∑ ψ ∈ SX, jacobiSum (1 : MulChar (ZMod q) ℂ) ψ = (q : ℂ) - 2 - (k - 1 : ℕ) := by
      rw [← Finset.add_sum_erase SX _ h1_mem, jacobiSum_one_one, ZMod.card]
      have hrest : ∑ ψ ∈ SX', jacobiSum (1 : MulChar (ZMod q) ℂ) ψ = -((k - 1 : ℕ) : ℂ) := by
        calc ∑ ψ ∈ SX', jacobiSum (1 : MulChar (ZMod q) ℂ) ψ
            = ∑ _ ∈ SX', (-1 : ℂ) := Finset.sum_congr rfl fun ψ hψ =>
                jacobiSum_one_nontrivial (Finset.ne_of_mem_erase hψ)
          _ = -((SX'.card : ℕ) : ℂ) := by simp
          _ = -((k - 1 : ℕ) : ℂ) := by rw [hSX'_card]
      rw [hrest]
      ring
    have hinner : ∀ χ ∈ SX',
        ∑ ψ ∈ SX, jacobiSum χ ψ =
          (-1 : ℂ) + (-χ (-1)) + ∑ ψ ∈ SX'.erase χ⁻¹, jacobiSum χ ψ := by
      intro χ hχ
      have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      have hχinv_mem : χ⁻¹ ∈ SX' :=
        Finset.mem_erase.mpr ⟨inv_ne_one.mpr hχ1,
          (hmemSX _).mpr (X.inv_mem ((hmemSX χ).mp (Finset.mem_of_mem_erase hχ)))⟩
      rw [← Finset.add_sum_erase SX _ h1_mem, jacobiSum_comm, jacobiSum_one_nontrivial hχ1,
        ← Finset.add_sum_erase SX' _ hχinv_mem, jacobiSum_nontrivial_inv hχ1, add_assoc]
    rw [hfirst, Finset.sum_congr rfl hinner]
    simp_rw [Finset.sum_add_distrib]
    have hconst : ∑ _ ∈ SX', (-1 : ℂ) = -((k - 1 : ℕ) : ℂ) := by
      simp [hSX'_card]
    rw [hconst, hneg1]
    have hkcast : ((k - 1 : ℕ) : ℂ) = (k : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hkcast]
    ring
  -- Bound the real part of the non-trivial Jacobi sums
  have hre_bound :
      -(((k - 1 : ℕ) * (k - 2 : ℕ) : ℕ) : ℝ) * Real.sqrt q ≤
        (∑ χ ∈ SX', ∑ ψ ∈ SX'.erase χ⁻¹, jacobiSum χ ψ).re := by
    have hterm : ∀ χ ∈ SX', ∀ ψ ∈ SX'.erase χ⁻¹,
        -Real.sqrt q ≤ (jacobiSum χ ψ).re := by
      intro χ hχ ψ hψ
      have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      have hψ1 : ψ ≠ 1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hψ)
      have hψne : ψ ≠ χ⁻¹ := Finset.ne_of_mem_erase hψ
      have hχψ : χ * ψ ≠ 1 := by
        intro h
        exact hψne (eq_inv_of_mul_eq_one_right h)
      have hnorm := norm_jacobiSum_eq_sqrt hχ1 hψ1 hχψ
      have hle := (abs_le.mp (Complex.abs_re_le_norm (jacobiSum χ ψ))).1
      linarith
    have hsum_re :
        (∑ χ ∈ SX', ∑ ψ ∈ SX'.erase χ⁻¹, jacobiSum χ ψ).re =
          ∑ χ ∈ SX', ∑ ψ ∈ SX'.erase χ⁻¹, (jacobiSum χ ψ).re := by
      simp [Complex.re_sum]
    rw [hsum_re]
    have hcard_inner : ∀ χ ∈ SX', (SX'.erase χ⁻¹).card = k - 2 := by
      intro χ hχ
      have hχ1 : χ ≠ 1 := Finset.ne_of_mem_erase hχ
      have hχinv_mem : χ⁻¹ ∈ SX' :=
        Finset.mem_erase.mpr ⟨inv_ne_one.mpr hχ1,
          (hmemSX _).mpr (X.inv_mem ((hmemSX χ).mp (Finset.mem_of_mem_erase hχ)))⟩
      rw [Finset.card_erase_of_mem hχinv_mem, hSX'_card]
      omega
    calc -(((k - 1 : ℕ) * (k - 2 : ℕ) : ℕ) : ℝ) * Real.sqrt q
        = ∑ χ ∈ SX', ∑ _ ∈ SX'.erase χ⁻¹, (-Real.sqrt q) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_congr rfl fun χ hχ => by rw [hcard_inner χ hχ]]
            simp only [Finset.sum_const, nsmul_eq_mul, hSX'_card, Nat.cast_mul]
            ring
      _ ≤ ∑ χ ∈ SX', ∑ ψ ∈ SX'.erase χ⁻¹, (jacobiSum χ ψ).re := by
            refine Finset.sum_le_sum fun χ hχ => Finset.sum_le_sum fun ψ hψ => hterm χ hχ ψ hψ
  -- Combine with the arithmetic hypothesis hjac
  have hre_total := congrArg Complex.re (hcount.trans hsplit)
  have hre_lhs : (((k : ℂ) ^ 2) * (good.card : ℂ)).re = (k : ℝ) ^ 2 * (good.card : ℝ) := by
    norm_cast
  have hre_main : ((q : ℂ) - 2 * (k : ℂ) + 1).re = (q : ℝ) - 2 * (k : ℝ) + 1 := by
    simp
  rw [hre_lhs, Complex.add_re, hre_main] at hre_total
  have hmain_eq : (q : ℝ) - 2 * (k : ℝ) + 1 = ((k * (p - 2) + 2 : ℕ) : ℝ) := by
    have hnat : q + 1 = k * (p - 2) + 2 + 2 * k := by
      have : k * (p - 2) + 2 * k = k * p := by
        calc k * (p - 2) + 2 * k = k * (p - 2 + 2) := by ring
          _ = k * p := by rw [Nat.sub_add_cancel (by omega)]
      omega
    have hcast : (q : ℝ) + 1 = ((k * (p - 2) + 2 : ℕ) : ℝ) + 2 * (k : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hstrict :
      (((k - 1 : ℕ) * (k - 2 : ℕ) : ℕ) : ℝ) * Real.sqrt q < ((k * (p - 2) + 2 : ℕ) : ℝ) := by
    have hsq :
        ((((k - 1 : ℕ) * (k - 2 : ℕ) : ℕ) : ℝ) * Real.sqrt q) ^ 2 <
          (((k * (p - 2) + 2 : ℕ) : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      have hjac_r : (((k - 1) ^ 2 * (k - 2) ^ 2 * q : ℕ) : ℝ) <
          (((k * (p - 2) + 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hjac
      simpa [Nat.cast_mul, Nat.cast_pow, mul_pow] using hjac_r
    nlinarith [sq_nonneg ((((k - 1 : ℕ) * (k - 2 : ℕ) : ℕ) : ℝ) * Real.sqrt q),
      Real.sqrt_nonneg (q : ℝ),
      (Nat.cast_nonneg ((k - 1) * (k - 2)) : (0 : ℝ) ≤ (((k - 1) * (k - 2) : ℕ) : ℝ)),
      (Nat.cast_nonneg (k * (p - 2) + 2) : (0 : ℝ) ≤ ((k * (p - 2) + 2 : ℕ) : ℝ))]
  have hpos : (0 : ℝ) < (k : ℝ) ^ 2 * (good.card : ℝ) := by
    linarith
  have hgood_pos : 0 < good.card := by
    by_contra h
    have h0 : good.card = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hgood_pos
  exact ⟨y, (Finset.mem_filter.mp hy).2⟩

/-! ### Part 3: Small primes `p ≤ 31` -/

private lemma wendt_two_dvd : (3 : ℤ) ∣ wendt 2 := by
  have h : wendt 2 = -3 := by decide
  rw [h]
  exact ⟨-1, by norm_num⟩

private lemma least_of_le_prime {p q r : ℕ} (hq : IsLeast {m : ℕ | m.Prime ∧ p < m ∧ m % p = 1} q)
    (hrp : r.Prime) (hpr : p < r) (hrmod : r % p = 1) : q ≤ r :=
  hq.2 ⟨hrp, hpr, hrmod⟩

private lemma witness_7_29 :
    (23 : ZMod 29) ^ 7 = 1 ∧ (1 + (23 : ZMod 29)) ^ 7 = 1 := by
  decide

private lemma witness_17_103 :
    (8 : ZMod 103) ^ 17 = 1 ∧ (1 + (8 : ZMod 103)) ^ 17 = 1 := by
  decide

private lemma witness_19_191 :
    (5 : ZMod 191) ^ 19 = 1 ∧ (1 + (5 : ZMod 191)) ^ 19 = 1 := by
  decide

private lemma witness_31_311 :
    (168 : ZMod 311) ^ 31 = 1 ∧ (1 + (168 : ZMod 311)) ^ 31 = 1 := by
  decide

private lemma small_primes_le_31 {p q : ℕ} (hp : p.Prime) (hp31 : p ≤ 31)
    (hq : IsLeast {r : ℕ | r.Prime ∧ p < r ∧ r % p = 1} q) :
    (q : ℤ) ∣ wendt p := by
  have hq_mem := hq.1
  have hqP : q.Prime := hq_mem.1
  have hpq : p < q := hq_mem.2.1
  have hqmod : q % p = 1 := hq_mem.2.2
  have : Fact q.Prime := ⟨hqP⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hq3 : q ≤ 3 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 3 := by omega
    subst hqeq
    exact wendt_two_dvd
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hjac_solve :
      ((q - 1) / p - 1) ^ 2 * ((q - 1) / p - 2) ^ 2 * q <
        ((q - 1) / p * (p - 2) + 2) ^ 2 → (q : ℤ) ∣ wendt p := fun hjac => by
    obtain ⟨y, hy, hy1⟩ := jacobi_consecutive_roots hp hqP hodd hpq hqmod hjac
    obtain ⟨u, hu, hu1⟩ := exists_add_one_of_exists_one_sub hp hy hy1
    exact dvd_wendt_of_consecutive_roots hp hu hu1
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨
      p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    interval_cases p <;> first | exact (hp2 rfl).elim | (exfalso; revert hp; decide) | simp
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq7 : q ≤ 7 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 7 := by
      have : q = 4 ∨ q = 7 := by omega
      rcases this with rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact hjac_solve (by norm_num)
  · have hq11 : q ≤ 11 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 11 := by
      have : q = 6 ∨ q = 11 := by omega
      rcases this with rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact hjac_solve (by norm_num)
  · have hq29 : q ≤ 29 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 29 := by
      have : q = 8 ∨ q = 15 ∨ q = 22 ∨ q = 29 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact dvd_wendt_of_consecutive_roots hp witness_7_29.1 witness_7_29.2
  · have hq23 : q ≤ 23 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 23 := by
      have : q = 12 ∨ q = 23 := by omega
      rcases this with rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact hjac_solve (by norm_num)
  · have hq53 : q ≤ 53 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 53 := by
      have : q = 14 ∨ q = 27 ∨ q = 40 ∨ q = 53 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact hjac_solve (by norm_num)
  · have hq103 : q ≤ 103 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 103 := by
      have : q = 18 ∨ q = 35 ∨ q = 52 ∨ q = 69 ∨ q = 86 ∨ q = 103 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact dvd_wendt_of_consecutive_roots hp witness_17_103.1 witness_17_103.2
  · have hq191 : q ≤ 191 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 191 := by
      have : q = 20 ∨ q = 39 ∨ q = 58 ∨ q = 77 ∨ q = 96 ∨
          q = 115 ∨ q = 134 ∨ q = 153 ∨ q = 172 ∨ q = 191 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact dvd_wendt_of_consecutive_roots hp witness_19_191.1 witness_19_191.2
  · have hq47 : q ≤ 47 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 47 := by
      have : q = 24 ∨ q = 47 := by omega
      rcases this with rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact hjac_solve (by norm_num)
  · have hq59 : q ≤ 59 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 59 := by
      have : q = 30 ∨ q = 59 := by omega
      rcases this with rfl | rfl <;> first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact hjac_solve (by norm_num)
  · have hq311 : q ≤ 311 := least_of_le_prime hq (by norm_num) (by omega) (by omega)
    have hqeq : q = 311 := by
      have : q = 32 ∨ q = 63 ∨ q = 94 ∨ q = 125 ∨ q = 156 ∨
          q = 187 ∨ q = 218 ∨ q = 249 ∨ q = 280 ∨ q = 311 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; revert hqP; norm_num)
    subst hqeq
    exact dvd_wendt_of_consecutive_roots hp witness_31_311.1 witness_31_311.2

/-! ### Hypotheses and main reduction theorem -/

/-- Quantitative Linnik-type bound for `1 mod p`: for every prime `p > 31`, the least prime
`q = k * p + 1` satisfies `k ^ 2 ≤ 3 * p`. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → 31 < p →
    IsLeast {r : ℕ | r.Prime ∧ p < r ∧ r % p = 1} q →
    ((q - 1) / p) ^ 2 ≤ 3 * p

/-- Finite-field consecutive `p`-th roots of unity in the post-Jacobi strip
`(k * (p - 2) + 2) ^ 2 ≤ (k - 1) ^ 2 * (k - 2) ^ 2 * q` with `k ^ 2 ≤ 3 * p`. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 31 < p → p < q → q % p = 1 →
    ((q - 1) / p) ^ 2 ≤ 3 * p →
    ((q - 1) / p * (p - 2) + 2) ^ 2 ≤ ((q - 1) / p - 1) ^ 2 * ((q - 1) / p - 2) ^ 2 * q →
    ∃ u : ZMod q, u ^ p = 1 ∧ (1 + u) ^ p = 1

theorem main : H1 → H2 → OMA.R_oeis_a336280_R1.H2 := by
  intro h1 h2 p q hp hq
  by_cases hp31 : p ≤ 31
  · exact small_primes_le_31 hp hp31 hq
  · push Not at hp31
    have hqP : q.Prime := hq.1.1
    have hpq : p < q := hq.1.2.1
    have hqmod : q % p = 1 := hq.1.2.2
    have : Fact q.Prime := ⟨hqP⟩
    have hodd : Odd p := hp.odd_of_ne_two (by omega)
    by_cases hjac :
        ((q - 1) / p - 1) ^ 2 * ((q - 1) / p - 2) ^ 2 * q <
          ((q - 1) / p * (p - 2) + 2) ^ 2
    · obtain ⟨y, hy, hy1⟩ := jacobi_consecutive_roots hp hqP hodd hpq hqmod hjac
      obtain ⟨u, hu, hu1⟩ := exists_add_one_of_exists_one_sub hp hy hy1
      exact dvd_wendt_of_consecutive_roots hp hu hu1
    · push Not at hjac
      have hk_le : ((q - 1) / p) ^ 2 ≤ 3 * p := h1 p q hp hp31 hq
      obtain ⟨u, hu, hu1⟩ := h2 p q hp hqP hp31 hpq hqmod hk_le hjac
      exact dvd_wendt_of_consecutive_roots hp hu hu1

end OMA.R_oeis_a336280_R1_H2_R1
