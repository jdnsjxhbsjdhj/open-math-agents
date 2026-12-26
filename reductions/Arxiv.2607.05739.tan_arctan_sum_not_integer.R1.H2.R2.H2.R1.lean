import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! Exponential slope barrier, septic phase pinning, arithmetic invariants, and
512-bit splitting for Arxiv.2607.05739.tan_arctan_sum_not_integer.R1.H2.R2.H2.

Starting from R1.H2.R2.H2 (indices n > 2^128 in the 46-digit phase band around
even multiples k * pi), we prove:
  1. Cilleruelo exponential slope lower bound: 2^(n / 8) <= m.natAbs.
  2. Exact phase equation angleSum n - k * pi = arctan (1 / m), parity Odd n,
     and lower crossing bound 29 <= k.
  3. Exact phase constant c via the convergent midpoint defect series,
     eighth-order telescoping bounds, septic-precision exponential pinning
     |exp(k * pi - c) - (u + 5/(24*u) - 89/(1152*u^3) + 43265/(580608*u^5))| < 1 / n^7,
     unique floor pinning n = floor(exp(k * pi - c)), and 2^512 < n for 114 <= k.
  4. Arithmetic invariants: exact 2-adic valuations of A n and 1 + m^2,
     2n-smooth split-prime characterization of A n, squarefree kernel divisibility
     kernel n | 1 + m^2, squarefree inert-modulus quotient congruences, and exact
     odd prime-power divisibility criterion for A n.

This splits R1.H2.R2.H2 cleanly into three hypotheses:
  - H1: finite exclusion of the 28 crossings 29 <= k <= 56 (2^128 < n <= 2^256),
  - H2: finite exclusion of the 57 crossings 57 <= k <= 113 (2^256 < n <= 2^512),
  - H3: the sharpened deep tail 114 <= k (n > 2^512) carrying all proved invariants.
-/

namespace ArctanR1H2R2H2Tail

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

-- Section 1: Cilleruelo exponential slope lower bound 2^(n / 8) <= m.natAbs

private theorem root_eq_or_neg {p j : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hj : 0 < j)
    {x y : ZMod (p ^ j)} (hx : x ^ 2 = -1) (hy : y ^ 2 = -1) : x = y ∨ x = -y := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (show p ∣ p ^ j by exact dvd_pow_self _ hj.ne') (ZMod p)
  have liftUnit (z : ZMod (p ^ j)) (hz : red z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp hj).mpr
    intro he
    apply hz
    rw [← ZMod.natCast_zmod_val z, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr he
  have hx0 : red x ≠ 0 := by
    intro he
    have h := congrArg red hx
    simp [map_pow, he] at h
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide) hd
    have := hp.two_le
    omega
  have hprod : (x - y) * (x + y) = 0 := by linear_combination hx - hy
  by_cases hm : red x = red y
  · have hu : IsUnit (x + y) := by
      apply liftUnit
      rw [map_add, ← hm, ← two_mul]
      exact mul_ne_zero htwo hx0
    exact Or.inl (sub_eq_zero.mp (hu.mul_left_inj.mp (by simpa using hprod)))
  · have hu : IsUnit (x - y) := liftUnit _ (by simpa using sub_ne_zero.mpr hm)
    exact Or.inr (eq_neg_of_add_eq_zero_left (hu.mul_right_inj.mp (by simpa using hprod)))

private lemma class_count (n q : ℕ) (v : ZMod q) :
    ((Icc 1 n).filter fun k : ℕ => (k : ZMod q) = v).card ≤ n / q + 1 := by
  let S := (Icc 1 n).filter fun k : ℕ => (k : ZMod q) = v
  have in_range : Set.MapsTo (fun k : ℕ => k / q) (S : Set ℕ) (range (n / q + 1)) := by
    intro k hk
    have hkn := (mem_Icc.mp (mem_filter.mp hk).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkn))
  have inj : (S : Set ℕ).InjOn (fun k : ℕ => k / q) := by
    intro k hk l hl he
    have hke : (k : ZMod q) = v := (mem_filter.mp hk).2
    have hle : (l : ZMod q) = v := (mem_filter.mp hl).2
    have hr := (ZMod.natCast_eq_natCast_iff' k l q).mp (hke.trans hle.symm)
    exact (Nat.div_add_mod k q).symm.trans ((congrArg₂ (fun d r : ℕ => q * d + r) he hr).trans
      (Nat.div_add_mod l q))
  exact (card_le_card_of_injOn _ in_range inj).trans_eq (card_range _)

private theorem power_count {p j : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hj : 0 < j) (n : ℕ) :
    ((Icc 1 n).filter fun k => p ^ j ∣ k ^ 2 + 1).card ≤ 2 * (n / p ^ j + 1) := by
  let q := p ^ j
  let S := (Icc 1 n).filter fun k => q ∣ k ^ 2 + 1
  change S.card ≤ 2 * (n / q + 1)
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  have root {k : ℕ} (hk : k ∈ S) : (k : ZMod q) ^ 2 = -1 := by
    have hd : q ∣ k ^ 2 + 1 := (mem_filter.mp hk).2
    have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hs
    exact eq_neg_of_add_eq_zero_left hs
  let C (z : ZMod q) := (Icc 1 n).filter fun k : ℕ => (k : ZMod q) = z
  have hc : S ⊆ C (v : ZMod q) ∪ C (-(v : ZMod q)) := by
    intro k hk
    have hk' := (mem_filter.mp hk).1
    rcases root_eq_or_neg hp hodd hj (root hk) (root hv) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hk', h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk', h⟩)
  calc
    S.card ≤ _ := card_le_card hc
    _ ≤ (C (v : ZMod q)).card + (C (-(v : ZMod q))).card := card_union_le _ _
    _ ≤ (n / q + 1) + (n / q + 1) := Nat.add_le_add (class_count n q _) (class_count n q _)
    _ = _ := by omega

private theorem product_bound (n : ℕ) {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p ≤
      2 * n.factorial.factorization p + 2 * Nat.log p (n ^ 2 + 1) := by
  let L := Nat.log p (n ^ 2 + 1)
  let J := Ico 1 (L + 1)
  have hn : n ≤ n ^ 2 + 1 := by nlinarith [Nat.le_mul_self n]
  have hlog : Nat.log p n < L + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hn)
  have hk (k : ℕ) (h : k ∈ Icc 1 n) :
      (k ^ 2 + 1).factorization p = ∑ j ∈ J, (if p ^ j ∣ k ^ 2 + 1 then 1 else 0) := by
    have hle : k ^ 2 + 1 ≤ n ^ 2 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left (mem_Icc.mp h).2 _) _
    have hlt : k ^ 2 + 1 < p ^ (L + 1) := hle.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt (by dsimp [L]; omega))
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) hlt]
    simp [J, sum_boole]
  calc
    _ = ∑ k ∈ Icc 1 n, (k ^ 2 + 1).factorization p := Nat.factorization_prod_apply (fun k _ => Nat.succ_ne_zero (k ^ 2))
    _ = ∑ k ∈ Icc 1 n, ∑ j ∈ J, if p ^ j ∣ k ^ 2 + 1 then 1 else 0 := sum_congr rfl hk
    _ = ∑ j ∈ J, ((Icc 1 n).filter fun k => p ^ j ∣ k ^ 2 + 1).card := by rw [sum_comm]; simp [sum_boole]
    _ ≤ ∑ j ∈ J, 2 * (n / p ^ j + 1) := sum_le_sum fun j hj => power_count hp hodd (mem_Ico.mp hj).1 n
    _ = _ := by
      rw [Nat.factorization_factorial hp hlog]
      simp [J, L, Nat.mul_add, sum_add_distrib, mul_sum]
      exact Nat.mul_comm _ _

private lemma valuation_at_two (k : ℕ) : (k ^ 2 + 1).factorization 2 = k % 2 := by
  by_cases he : k % 2 = 0
  · rw [he]
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [show (2 * m) ^ 2 + 1 = 2 * (2 * m * m) + 1 by ring]
    omega
  · have ho : k % 2 = 1 := by omega
    rw [ho]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    let u := 2 * (m * m + m) + 1
    have hprod : (2 * m + 1) ^ 2 + 1 = 2 * u := by dsimp [u]; ring
    have hodd : ¬ 2 ∣ u := by dsimp [u]; omega
    have hu : u ≠ 0 := by dsimp [u]; omega
    rw [hprod, Nat.factorization_mul (by decide : 2 ≠ 0) hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.add_zero]
    exact Nat.prime_two.factorization_self

private theorem product_two (n : ℕ) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization 2 = (n + 1) / 2 := by
  rw [Nat.factorization_prod_apply (fun k _ => Nat.succ_ne_zero (k ^ 2))]
  simp_rw [valuation_at_two]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    omega

private theorem product_two_le {n : ℕ} (hn : 2 ≤ n) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization 2 ≤ 2 * n.factorial.factorization 2 := by
  rw [product_two]
  let L := Nat.log 2 n + 2
  have hb : Nat.log 2 n < L := by dsimp [L]; omega
  have hm : 1 ∈ Ico 1 L := mem_Ico.mpr ⟨le_rfl, by dsimp [L]; omega⟩
  have h1 := single_le_sum (f := fun j : ℕ => n / 2 ^ j) (fun _ _ => Nat.zero_le _) hm
  rw [pow_one, ← Nat.factorization_factorial Nat.prime_two hb] at h1
  omega

private theorem product_bound_all (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p ≤
      2 * n.factorial.factorization p + 2 * Nat.log p (n ^ 2 + 1) := by
  by_cases h : p = 2
  · subst p
    by_cases hn : 2 ≤ n
    · exact (product_two_le hn).trans (Nat.le_add_right _ _)
    · rw [product_two]
      interval_cases n <;> norm_num [Nat.log]
  · exact product_bound n hp h

private lemma product_norm (n : ℕ) : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)) = (A n).natAbs ^ 2 + (B n).natAbs ^ 2 := by
  have eqn : ((∏ k ∈ Icc 1 n, (k ^ 2 + 1) : ℕ) : ℤ) = (gaussProd n).norm := by
    let φ : GaussianInt →* ℤ := Zsqrtd.normMonoidHom
    change _ = φ (gaussProd n)
    rw [gaussProd, map_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro k _
    change ((k ^ 2 + 1 : ℕ) : ℤ) = 1 * 1 - (-1) * (k : ℤ) * k
    push_cast; ring
  calc
    _ = (gaussProd n).norm.natAbs := congrArg Int.natAbs eqn
    _ = _ := by simpa only [A, B, pow_two] using GaussianInt.natAbs_norm_eq (gaussProd n)

private lemma factorial_sq_le_product (n : ℕ) : n.factorial ^ 2 ≤ ∏ k ∈ Icc 1 n, (k ^ 2 + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ, mul_pow, mul_comm ((n + 1) ^ 2), prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    exact Nat.mul_le_mul ih (Nat.le_succ _)

private lemma root_of_divisor {p j : ℕ} (h : p ∣ j ^ 2 + 1) : (j : ZMod p) ^ 2 = -1 := by
  have hz : (j : ZMod p) ^ 2 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (j ^ 2 + 1) p).mpr h
  exact eq_neg_of_add_eq_zero_left hz

private lemma inert_order_zero (n : ℕ) {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  apply hp.prime.not_dvd_finsetProd
  intro k _ hk
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (root_of_divisor hk) hmod

private lemma large_order_le_one (n : ℕ) {p : ℕ} (hp : p.Prime) (hbig : 2 * n < p) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p ≤ 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_prod_apply (fun k _ => by positivity)]
  by_cases hit : ∃ k ∈ Icc 1 n, p ∣ k ^ 2 + 1
  · obtain ⟨k, hk, hpk⟩ := hit
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    have unique (j : ℕ) (hj : j ∈ Icc 1 n) (hpj : p ∣ j ^ 2 + 1) : j = k := by
      obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_of_divisor hpj).trans (root_of_divisor hpk).symm) with eq | neg
      · simpa only [ZMod.val_natCast_of_lt (by omega : j < p), ZMod.val_natCast_of_lt (by omega : k < p)]
          using congrArg ZMod.val eq
      · have hz : ((j + k : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, neg, neg_add_cancel]
        exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega : 0 < j + k) (by omega : j + k < p))
          ((ZMod.natCast_eq_zero_iff (j + k) p).mp hz))
    rw [sum_eq_single k]
    · have hlt : k ^ 2 + 1 < p ^ 2 := by
        have h := Nat.pow_le_pow_left (by omega : k + 1 ≤ p) 2
        nlinarith only [h, hk1]
      by_contra! hv
      exact Nat.not_dvd_of_pos_of_lt (by positivity) hlt
        ((hp.pow_dvd_iff_le_factorization (by positivity : k ^ 2 + 1 ≠ 0)).mpr (by omega : 2 ≤ (k ^ 2 + 1).factorization p))
    · intro j hj hne
      exact Nat.factorization_eq_zero_of_not_dvd fun hpj => hne (unique j hj hpj)
    · exact fun h => (h hk).elim
  · have h : (∑ k ∈ Icc 1 n, (k ^ 2 + 1).factorization p) = 0 := by
      apply sum_eq_zero
      intro k hk
      exact Nat.factorization_eq_zero_of_not_dvd fun h => hit ⟨k, hk, h⟩
    rw [h]; decide

private lemma large_prime_square_factor {n p b W : ℕ} (hp : p.Prime) (hbig : 2 * n < p)
    (hdiv : p ∣ (∏ k ∈ Icc 1 n, (k ^ 2 + 1))) (hPW : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)) = b ^ 2 * W) :
    (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p = 1 ∧ p ∣ W := by
  let P := ∏ k ∈ Icc 1 n, (k ^ 2 + 1)
  have hpos : 0 < P := prod_pos fun _ _ => by positivity
  refine ⟨le_antisymm (large_order_le_one n hp hbig) ((hp.dvd_iff_one_le_factorization hpos.ne').mp hdiv), ?_⟩
  have hn : ¬ p ∣ b ^ 2 := by
    intro hh
    have htwo := (hp.pow_dvd_iff_le_factorization hpos.ne').mp
      (hPW ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hh) 2) W)
    have hone : P.factorization p ≤ 1 := large_order_le_one n hp hbig
    omega
  exact (hp.dvd_mul.mp (hPW ▸ hdiv)).resolve_left hn

private lemma aggregate_square_bound {n I E b W : ℕ} (hn : 1 ≤ n) (hI : 0 < I) (hE : 0 < E)
    (hIfact : I ∣ n.factorial) (hIsupp : ∀ p : ℕ, p.Prime → p ∣ I → p % 4 = 3)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2 * n → (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p ≤
      2 * n.factorial.factorization p + 2 * E.factorization p)
    (hW : 0 < W) (hPW : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)) = b ^ 2 * W) :
    I ^ 2 ≤ E ^ 2 * W := by
  let P := ∏ k ∈ Icc 1 n, (k ^ 2 + 1)
  have hF : 0 < n.factorial := lt_of_lt_of_le (by omega : 0 < n) (Nat.self_le_factorial n)
  have hP : 0 < P := prod_pos fun _ _ => by positivity
  have mul_val (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (p : ℕ) :
      (x * y).factorization p = x.factorization p + y.factorization p := by rw [Nat.factorization_mul hx.ne' hy.ne']; rfl
  have sq_val (x p : ℕ) : (x ^ 2).factorization p = 2 * x.factorization p := by
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  have divides : P * I ^ 2 ∣ n.factorial ^ 2 * E ^ 2 * W := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
    intro p hp
    rw [mul_val _ _ hP (by positivity), mul_val _ _ (by positivity) hW,
      mul_val _ _ (by positivity : 0 < n.factorial ^ 2) (by positivity : 0 < E ^ 2)]
    simp only [sq_val]
    by_cases pi : p ∣ I
    · have hz : P.factorization p = 0 := inert_order_zero n hp (hIsupp p hp pi)
      have hle := (Nat.factorization_prime_le_iff_dvd hI.ne' hF.ne').mpr hIfact p hp
      omega
    · have hiz := Nat.factorization_eq_zero_of_not_dvd pi
      by_cases small : p ≤ 2 * n
      · have h := hsmall p hp small
        change P.factorization p ≤ _ at h
        omega
      · by_cases hit : p ∣ P
        · obtain ⟨hv, hq⟩ := large_prime_square_factor hp (by omega : 2 * n < p) hit hPW
          change P.factorization p = 1 at hv
          have hqv := (hp.dvd_iff_one_le_factorization hW.ne').mp hq
          omega
        · have hz := Nat.factorization_eq_zero_of_not_dvd hit
          omega
  apply Nat.le_of_mul_le_mul_left (c := n.factorial ^ 2) _ (by positivity)
  have hl := (Nat.mul_le_mul_right (I ^ 2) (factorial_sq_le_product n)).trans (Nat.le_of_dvd (by positivity) divides)
  simpa only [Nat.mul_assoc] using hl

private lemma weight_exact :
    (∑ p ∈ (range 50001).filter (fun q : ℕ => q.Prime ∧ q % 4 = 3), p.log2 * (1048576 / p)) = 6591956 := by
  let wheel : ℕ := 249873185435436430377698987059663362395086628984728391823112288166942630559511819124255704981537449930570629002821280463185334406128048989132838398791636205678208673855202473444935869602342296488442348182529563060454306401874514103425982529680729837954985416328663177512069858595443931833472658803081894351725778122546461871134622081830651613340173985723024483556319497604300800000000000000000000000000000000000000000000000000000
  have wheel_factorial : wheel = Nat.factorial 223 := by decide +kernel
  let primeCheck (p : ℕ) : Bool := if p ≤ 223 then decide p.Prime else p.gcd wheel == 1
  have primeCheck_iff {p : ℕ} (hp : p ≤ 50000) : primeCheck p = true ↔ p.Prime := by
    unfold primeCheck
    split
    · simp
    · rename_i hbig
      rw [beq_iff_eq, wheel_factorial, ← Nat.coprime_iff_gcd_eq_one]
      constructor
      · intro hc
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨by omega, ?_⟩
        intro d h2 hs hd
        have hs' := Nat.sqrt_le_sqrt hp
        have h224 : Nat.sqrt 50000 < 224 := Nat.sqrt_lt.mpr (by decide)
        have h223 : d ≤ 223 := by omega
        have hdiv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < d) h223)
        rw [hc.gcd_eq_one] at hdiv
        have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
        omega
      · intro pp
        exact pp.coprime_factorial_of_lt (by omega)
  let weight (p : ℕ) := p.log2 * (1048576 / p)
  let score (p : ℕ) := if p % 4 = 3 then (if primeCheck p then weight p else 0) else 0
  have score_eq {p : ℕ} (hp : p ≤ 50000) :
      score p = if p.Prime ∧ p % 4 = 3 then weight p else 0 := by
    by_cases hm : p % 4 = 3 <;> simp [score, hm, primeCheck_iff hp]
  let subtotal (lo count : ℕ) := Nat.rec (motive := fun _ => ℕ) 0 (fun k t => t + score (lo + k)) count
  have subtotal_add (start len : ℕ) :
      (∑ p ∈ range (start + len), score p) = (∑ p ∈ range start, score p) + subtotal start len := by
    induction len with
    | zero => simp [subtotal]
    | succ k ih =>
      rw [Nat.add_succ, sum_range_succ, ih]
      exact Nat.add_assoc _ _ _
  have next {n old new : ℕ} (prev : (∑ p ∈ range n, score p) = old) (len : ℕ)
      (h : old + subtotal n len = new) : (∑ p ∈ range (n + len), score p) = new := by
    rw [subtotal_add, prev, h]
  have zero : (∑ p ∈ range 0, score p) = 0 := by simp
  have c1000 : (∑ p ∈ range 1000, score p) = 3773075 := next zero 1000 (by decide +kernel)
  have c2000 : (∑ p ∈ range 2000, score p) = 4265756 := next c1000 1000 (by decide +kernel)
  have c3000 : (∑ p ∈ range 3000, score p) = 4558723 := next c2000 1000 (by decide +kernel)
  have c4000 : (∑ p ∈ range 4000, score p) = 4763521 := next c3000 1000 (by decide +kernel)
  have c5000 : (∑ p ∈ range 5000, score p) = 4927188 := next c4000 1000 (by decide +kernel)
  have c6000 : (∑ p ∈ range 6000, score p) = 5064756 := next c5000 1000 (by decide +kernel)
  have c7000 : (∑ p ∈ range 7000, score p) = 5176692 := next c6000 1000 (by decide +kernel)
  have c8000 : (∑ p ∈ range 8000, score p) = 5260512 := next c7000 1000 (by decide +kernel)
  have c9000 : (∑ p ∈ range 9000, score p) = 5346871 := next c8000 1000 (by decide +kernel)
  have c10000 : (∑ p ∈ range 10000, score p) = 5428303 := next c9000 1000 (by decide +kernel)
  have c11000 : (∑ p ∈ range 11000, score p) = 5500791 := next c10000 1000 (by decide +kernel)
  have c12000 : (∑ p ∈ range 12000, score p) = 5565596 := next c11000 1000 (by decide +kernel)
  have c13000 : (∑ p ∈ range 13000, score p) = 5619702 := next c12000 1000 (by decide +kernel)
  have c14000 : (∑ p ∈ range 14000, score p) = 5672911 := next c13000 1000 (by decide +kernel)
  have c15000 : (∑ p ∈ range 15000, score p) = 5723195 := next c14000 1000 (by decide +kernel)
  have c16000 : (∑ p ∈ range 16000, score p) = 5770242 := next c15000 1000 (by decide +kernel)
  have c17000 : (∑ p ∈ range 17000, score p) = 5814086 := next c16000 1000 (by decide +kernel)
  have c18000 : (∑ p ∈ range 18000, score p) = 5858970 := next c17000 1000 (by decide +kernel)
  have c19000 : (∑ p ∈ range 19000, score p) = 5892808 := next c18000 1000 (by decide +kernel)
  have c20000 : (∑ p ∈ range 20000, score p) = 5927836 := next c19000 1000 (by decide +kernel)
  have c21000 : (∑ p ∈ range 21000, score p) = 5964054 := next c20000 1000 (by decide +kernel)
  have c22000 : (∑ p ∈ range 22000, score p) = 5999894 := next c21000 1000 (by decide +kernel)
  have c23000 : (∑ p ∈ range 23000, score p) = 6032948 := next c22000 1000 (by decide +kernel)
  have c24000 : (∑ p ∈ range 24000, score p) = 6063314 := next c23000 1000 (by decide +kernel)
  have c25000 : (∑ p ∈ range 25000, score p) = 6092350 := next c24000 1000 (by decide +kernel)
  have c26000 : (∑ p ∈ range 26000, score p) = 6119006 := next c25000 1000 (by decide +kernel)
  have c27000 : (∑ p ∈ range 27000, score p) = 6143604 := next c26000 1000 (by decide +kernel)
  have c28000 : (∑ p ∈ range 28000, score p) = 6170414 := next c27000 1000 (by decide +kernel)
  have c29000 : (∑ p ∈ range 29000, score p) = 6196860 := next c28000 1000 (by decide +kernel)
  have c30000 : (∑ p ∈ range 30000, score p) = 6220926 := next c29000 1000 (by decide +kernel)
  have c31000 : (∑ p ∈ range 31000, score p) = 6241296 := next c30000 1000 (by decide +kernel)
  have c32000 : (∑ p ∈ range 32000, score p) = 6264284 := next c31000 1000 (by decide +kernel)
  have c33000 : (∑ p ∈ range 33000, score p) = 6288266 := next c32000 1000 (by decide +kernel)
  have c34000 : (∑ p ∈ range 34000, score p) = 6310466 := next c33000 1000 (by decide +kernel)
  have c35000 : (∑ p ∈ range 35000, score p) = 6333401 := next c34000 1000 (by decide +kernel)
  have c36000 : (∑ p ∈ range 36000, score p) = 6354716 := next c35000 1000 (by decide +kernel)
  have c37000 : (∑ p ∈ range 37000, score p) = 6374981 := next c36000 1000 (by decide +kernel)
  have c38000 : (∑ p ∈ range 38000, score p) = 6393866 := next c37000 1000 (by decide +kernel)
  have c39000 : (∑ p ∈ range 39000, score p) = 6411161 := next c38000 1000 (by decide +kernel)
  have c40000 : (∑ p ∈ range 40000, score p) = 6431831 := next c39000 1000 (by decide +kernel)
  have c41000 : (∑ p ∈ range 41000, score p) = 6449636 := next c40000 1000 (by decide +kernel)
  have c42000 : (∑ p ∈ range 42000, score p) = 6468326 := next c41000 1000 (by decide +kernel)
  have c43000 : (∑ p ∈ range 43000, score p) = 6485966 := next c42000 1000 (by decide +kernel)
  have c44000 : (∑ p ∈ range 44000, score p) = 6500546 := next c43000 1000 (by decide +kernel)
  have c45000 : (∑ p ∈ range 45000, score p) = 6517796 := next c44000 1000 (by decide +kernel)
  have c46000 : (∑ p ∈ range 46000, score p) = 6530981 := next c45000 1000 (by decide +kernel)
  have c47000 : (∑ p ∈ range 47000, score p) = 6546821 := next c46000 1000 (by decide +kernel)
  have c48000 : (∑ p ∈ range 48000, score p) = 6561461 := next c47000 1000 (by decide +kernel)
  have c49000 : (∑ p ∈ range 49000, score p) = 6575636 := next c48000 1000 (by decide +kernel)
  have c50000 : (∑ p ∈ range 50000, score p) = 6591956 := next c49000 1000 (by decide +kernel)
  have c50001 : (∑ p ∈ range 50001, score p) = 6591956 := next c50000 1 (by decide +kernel)
  rw [sum_filter]
  apply Eq.trans _ c50001
  apply sum_congr rfl
  intro p hp
  exact (score_eq (by have := mem_range.mp hp; omega)).symm

private lemma inert_factorial (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    let J := (range 50001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
    let I := ∏ p ∈ J, p ^ ((n / 1048576) * (1048576 / p))
    0 < I ∧ I ∣ n.factorial ∧
      (∀ p : ℕ, p.Prime → p ∣ I → p ≤ 50000 ∧ p % 4 = 3) ∧
      2 ^ (25 * n / 4) ≤ I := by
  let J : Finset ℕ := (range 50001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
  have mem_J {p : ℕ} : p ∈ J ↔ p ≤ 50000 ∧ p.Prime ∧ p % 4 = 3 := by
    change p ∈ (range (50000 + 1)).filter (fun q : ℕ => q.Prime ∧ q % 4 = 3) ↔ _
    rw [mem_filter, mem_range, Nat.lt_succ_iff]
  let exponent (n p : ℕ) := (n / 1048576) * (1048576 / p)
  let I (n : ℕ) := ∏ p ∈ J, p ^ (exponent n p)
  have I_pos (n : ℕ) : 0 < I n := prod_pos fun _ hp => pow_pos (mem_J.mp hp).2.1.pos _
  have factorization_I (n p : ℕ) : (I n).factorization p = if p ∈ J then exponent n p else 0 := by
    dsimp only [I]
    rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (mem_J.mp hq).2.1.ne_zero)]
    calc
      _ = ∑ q ∈ J, if p = q then exponent n q else 0 := by
        apply sum_congr rfl
        intro q hq
        rw [(mem_J.mp hq).2.1.factorization_pow]
        simp [Finsupp.single_apply, eq_comm]
      _ = _ := sum_ite_eq _ _ _
  have I_dvd_factorial (n : ℕ) : I n ∣ n.factorial := by
    apply (Nat.factorization_le_iff_dvd (I_pos n).ne' n.factorial_ne_zero).mp
    intro p
    rw [factorization_I]
    split
    · rename_i hp
      have prime := (mem_J.mp hp).2.1
      have div : exponent n p ≤ n / p := by
        apply (Nat.le_div_iff_mul_le prime.pos).mpr
        calc
          exponent n p * p = (n / 1048576) * ((1048576 / p) * p) := by unfold exponent; ring
          _ ≤ (n / 1048576) * 1048576 := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
          _ ≤ n := Nat.div_mul_le_self _ _
      apply div.trans
      rw [Nat.factorization_factorial prime (show Nat.log p n < Nat.log p n + 2 by omega)]
      have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
      simpa only [pow_one] using
        (single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1)
    · exact Nat.zero_le _
  have prime_dvd_I {n p : ℕ} (hp : p.Prime) (hd : p ∣ I n) : p ∈ J := by
    by_contra hnj
    have h := hp.factorization_pos_of_dvd (I_pos n).ne' hd
    rw [factorization_I, if_neg hnj] at h
    exact (Nat.lt_irrefl 0) h
  have block_lower (n : ℕ) : 2 ^ ((n / 1048576) * 6590000) ≤ I n := by
    calc
      _ ≤ 2 ^ ((n / 1048576) * 6591956) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))
      _ = ∏ p ∈ J, (2 ^ p.log2) ^ (exponent n p) := by
        rw [← weight_exact, mul_sum, ← prod_pow_eq_pow_sum]
        apply prod_congr rfl
        intro p _
        rw [← pow_mul]
        apply congrArg (fun e : ℕ => 2 ^ e)
        dsimp only [exponent]; ring
      _ ≤ I n := by
        apply prod_le_prod'
        intro p hp
        apply Nat.pow_le_pow_left
        exact (Nat.le_log2 (mem_J.mp hp).2.1.ne_zero).mp le_rfl
  have exponent_bound : 25 * n ≤ 4 * ((n / 1048576) * 6590000) := by
    norm_num at hn; omega
  have dyadic_lower : 2 ^ (25 * n / 4) ≤ I n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (block_lower n)
  refine ⟨I_pos n, I_dvd_factorial n, ?_, dyadic_lower⟩
  intro p hp hd
  obtain ⟨hlo, _, hmod⟩ := mem_J.mp (prime_dvd_I hp hd)
  exact ⟨hlo, hmod⟩

private lemma sqrt_log_budget {n : ℕ} (hn : 2 ^ 64 ≤ n) : 256 * n.sqrt * (2 * n.log2 + 3) ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hlog : 64 ≤ n.log2 := (Nat.le_log2 hn0).mpr hn
  have dyadic (k : ℕ) (hk : 64 ≤ k) : (256 * (2 * k + 3)) ^ 2 ≤ 2 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      calc
        (256 * (2 * (k + 1) + 3)) ^ 2 ≤ (256 * (2 * k + 3)) ^ 2 * 2 := by
          nlinarith only [hk, Nat.zero_le (k * k)]
        _ ≤ 2 ^ k * 2 := Nat.mul_le_mul_right _ ih
  have pow_le : 2 ^ n.log2 ≤ n := (Nat.le_log2 hn0).mp le_rfl
  have root : 256 * (2 * n.log2 + 3) ≤ n.sqrt :=
    Nat.le_sqrt.mpr (by simpa only [pow_two] using (dyadic n.log2 hlog).trans pow_le)
  calc
    256 * n.sqrt * (2 * n.log2 + 3) = (256 * (2 * n.log2 + 3)) * n.sqrt := by ring
    _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ root
    _ ≤ n := Nat.sqrt_le _

private lemma quadratic_dyadic {n : ℕ} (hn : 2 ^ 64 ≤ n) : n ^ 2 + 1 ≤ 2 ^ (2 * n.log2 + 3) := by
  have h : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega)
  have hh := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < n)
  have hsq : n * n < 2 ^ (n.log2 + 1) * 2 ^ (n.log2 + 1) := hh.trans_le (Nat.mul_le_mul_right _ h.le)
  have expand : 2 ^ (2 * n.log2 + 3) = 2 ^ (n.log2 + 1) * 2 ^ (n.log2 + 1) * 2 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [expand, pow_two]; omega

private lemma prime_weight {n p : ℕ} (hn : 2 ^ 64 ≤ n) (hp : p.Prime) :
    p ^ (Nat.log p (n ^ 2 + 1)) ≤ p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1) *
      (if p ≤ n.sqrt then n ^ 2 + 1 else 1) := by
  have hn0 : 0 < n := by omega
  have hbase : n ^ 2 + 1 < (n + 1) ^ 2 := by nlinarith
  have pow_le (j : ℕ) (hh : n ^ 2 + 1 < p ^ (j + 1)) : p ^ (Nat.log p (n ^ 2 + 1)) ≤ p ^ j :=
    Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) hh))
  by_cases hs : p ≤ n.sqrt
  · rw [if_pos hs]
    apply (Nat.pow_log_le_self p (by positivity : n ^ 2 + 1 ≠ 0)).trans
    have ht : 1 ≤ p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1) := by
      have hpos := hp.pos
      change 0 < p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1)
      split <;> split <;> positivity
    simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 2 + 1) ht
  rw [if_neg hs, mul_one]
  have hs' : n < p ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_of_not_ge hs)
  by_cases hm : p ≤ n / 256
  · have hl : p ≤ n := hm.trans (Nat.div_le_self _ _)
    rw [if_pos hl, if_pos hm]
    have h4 : n ^ 2 + 1 < p ^ 4 := calc
      _ < (n + 1) ^ 2 := hbase
      _ ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
    simpa only [pow_succ, pow_zero, one_mul] using pow_le 3 h4
  rw [if_neg hm, mul_one]
  by_cases hl : p ≤ n
  · rw [if_pos hl]
    have hpn : n < 256 * p := by omega
    have hsize : 65536 ≤ p := by omega
    have h3 : n ^ 2 + 1 < p ^ 3 := calc
      _ < (n + 1) ^ 2 := hbase
      _ ≤ (256 * p) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ p ^ 3 := by nlinarith only [Nat.mul_le_mul_right (p * p) hsize]
    simpa only [pow_two] using pow_le 2 h3
  · rw [if_neg hl, mul_one]
    have hh : n ^ 2 + 1 < p ^ 2 := hbase.trans_le (Nat.pow_le_pow_left (by omega) _)
    simpa only [pow_one] using pow_le 1 hh

private lemma product_le_primorial (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    (∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (n ^ 2 + 1))) ≤
      primorial (2 * n) * primorial n * primorial (n / 256) * (n ^ 2 + 1) ^ n.sqrt := by
  classical
  let P (k : ℕ) := (Icc 1 k).filter Nat.Prime
  have same (k : ℕ) : P k = (range (k + 1)).filter Nat.Prime := by
    ext p
    simp only [P, mem_filter, mem_Icc, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.one_le, h.1⟩, h.2⟩⟩
  have base (k : ℕ) : (∏ p ∈ P k, p) = primorial k := by rw [same]; rfl
  have cut (k : ℕ) (h : k ≤ 2 * n) : (P (2 * n)).filter (fun p => p ≤ k) = P k := by
    ext p
    simp only [P, mem_filter, mem_Icc]
    exact ⟨fun f => ⟨⟨f.1.1.1, f.2⟩, f.1.2⟩, fun f => ⟨⟨⟨f.1.1, f.1.2.trans h⟩, f.2⟩, f.1.2⟩⟩
  have piece (k : ℕ) (h : k ≤ 2 * n) : (∏ p ∈ P (2 * n), if p ≤ k then p else 1) = primorial k := by
    rw [← prod_filter, cut k h, base]
  have small : (∏ p ∈ P (2 * n), if p ≤ n.sqrt then n ^ 2 + 1 else 1) ≤ (n ^ 2 + 1) ^ n.sqrt := by
    have hcard : (P n.sqrt).card ≤ n.sqrt := by
      have h := card_le_card (filter_subset Nat.Prime (Icc 1 n.sqrt))
      simpa only [P, Nat.card_Icc, Nat.add_sub_cancel] using h
    rw [← prod_filter, cut n.sqrt (by have := Nat.sqrt_le_self n; omega), prod_const]
    exact Nat.pow_le_pow_right (by positivity) hcard
  change (∏ p ∈ P (2 * n), p ^ (Nat.log p (n ^ 2 + 1))) ≤ _
  calc
    _ ≤ ∏ p ∈ P (2 * n), p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1) *
        (if p ≤ n.sqrt then n ^ 2 + 1 else 1) := prod_le_prod' fun p hp => prime_weight hn (mem_filter.mp hp).2
    _ ≤ _ := by
      simp only [prod_mul_distrib, base, piece n (by omega), piece (n / 256) (by omega)]
      exact Nat.mul_le_mul_left _ small

private lemma error_product (n : ℕ) (hn : 2 ^ 64 ≤ n) :
    let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (n ^ 2 + 1))
    0 < E ∧ (∀ p : ℕ, p.Prime → p ≤ 2 * n → p ^ (Nat.log p (n ^ 2 + 1)) ∣ E) ∧ E ≤ 2 ^ (49 * n / 8) := by
  let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (n ^ 2 + 1))
  change 0 < E ∧ (∀ p : ℕ, p.Prime → p ≤ 2 * n → p ^ (Nat.log p (n ^ 2 + 1)) ∣ E) ∧ E ≤ 2 ^ (49 * n / 8)
  refine ⟨?_, ?_, ?_⟩
  · exact prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  · intro p hp hle
    exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩)
  · have hsmall := sqrt_log_budget hn
    have hpow := quadratic_dyadic hn
    let L := 2 * n.log2 + 3
    have he : 256 * (L * n.sqrt) ≤ n := by simpa only [L, mul_assoc, mul_comm, mul_left_comm] using hsmall
    calc
      _ ≤ primorial (2 * n) * primorial n * primorial (n / 256) * (n ^ 2 + 1) ^ n.sqrt := product_le_primorial n hn
      _ ≤ 4 ^ (2 * n) * 4 ^ n * 4 ^ (n / 256) * (2 ^ L) ^ n.sqrt := by
        gcongr <;> apply primorial_le_four_pow
      _ = 2 ^ (4 * n + 2 * n + 2 * (n / 256) + L * n.sqrt) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide]
        simp only [← pow_mul, ← pow_add]
        congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem exp_slope_lower {n : ℕ} {m : ℤ} (hgt : 2 ^ 128 < n) (hm : B n = A n * m) :
    2 ^ (n / 8) ≤ m.natAbs := by
  classical
  have hn : 2 ^ 64 ≤ n := by omega
  let J := (range 50001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
  let I := ∏ p ∈ J, p ^ ((n / 1048576) * (1048576 / p))
  let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (n ^ 2 + 1))
  obtain ⟨hI, hIfact, hIsupp, lower⟩ := inert_factorial n hn
  obtain ⟨hE, powers, upper⟩ := error_product n hn
  change 0 < I at hI
  change 0 < E at hE
  change 2 ^ (25 * n / 4) ≤ I at lower
  change E ≤ 2 ^ (49 * n / 8) at upper
  have ord (p : ℕ) (hp : p.Prime) (hle : p ≤ 2 * n) :
      (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p ≤
        2 * n.factorial.factorization p + 2 * E.factorization p := by
    have he := (hp.pow_dvd_iff_le_factorization hE.ne').mp (powers p hp hle)
    exact (product_bound_all n hp).trans (by omega)
  have hPW : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)) = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    rw [product_norm, hm, Int.natAbs_mul]; ring
  have aggregate : I ^ 2 ≤ E ^ 2 * (1 + m.natAbs ^ 2) :=
    aggregate_square_bound (n := n) (I := I) (E := E) (b := (A n).natAbs) (W := 1 + m.natAbs ^ 2)
      (by omega) hI hE hIfact (fun p hp hd => (hIsupp p hp hd).2) ord (by omega) hPW
  let L : ℕ := 2 ^ (n / 8)
  have gain : E * L ≤ I := calc
    E * L ≤ 2 ^ (49 * n / 8) * L := Nat.mul_le_mul_right _ upper
    _ = 2 ^ (49 * n / 8 + n / 8) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (25 * n / 4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ I := lower
  have scaled : E ^ 2 * L ^ 2 ≤ E ^ 2 * (1 + m.natAbs ^ 2) := calc
    _ = (E * L) ^ 2 := (mul_pow E L 2).symm
    _ ≤ I ^ 2 := Nat.pow_le_pow_left gain _
    _ ≤ _ := aggregate
  have small : L ^ 2 ≤ 1 + m.natAbs ^ 2 := Nat.le_of_mul_le_mul_left scaled (pow_pos hE 2)
  have two : 2 ≤ L := by
    change 2 ^ 1 ≤ 2 ^ (n / 8)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  change L ≤ m.natAbs
  by_contra! bad
  have sq := Nat.pow_le_pow_left (show m.natAbs + 1 ≤ L by omega) 2
  by_cases zero : m.natAbs = 0
  · rw [zero] at small
    have hh := Nat.pow_le_pow_left two 2
    omega
  · have pos : 0 < m.natAbs := Nat.pos_of_ne_zero zero
    nlinarith only [small, sq, pos]

-- Section 2: Exact phase alignment, parity Odd n, and lower bound 29 <= k

private lemma scaled_coords (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      Real.cos (∑ k ∈ Icc 1 n, Real.arctan k) = c * (A n : ℝ) ∧
      Real.sin (∑ k ∈ Icc 1 n, Real.arctan k) = c * (B n : ℝ) := by
  induction n with
  | zero =>
    exact ⟨1, zero_lt_one, by norm_num [A, gaussProd], by norm_num [B, gaussProd]⟩
  | succ n ih =>
    obtain ⟨c, hc, hcos, hsin⟩ := ih
    let t : ℝ := (n + 1 : ℕ)
    have ht := Real.cos_arctan_pos t
    have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      apply (div_eq_iff ht.ne').mp
      rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hp : gaussProd (n + 1) = gaussProd n * (⟨1, (n + 1 : ℕ)⟩ : GaussianInt) := by
      unfold gaussProd; rw [prod_Icc_succ_top (by omega)]
    have ha : (A (n + 1) : ℝ) = A n - t * B n := by simp [A, B, hp, t, sub_eq_add_neg]; ring
    have hb : (B (n + 1) : ℝ) = t * A n + B n := by simp [A, B, hp, t]; ring
    refine ⟨c * Real.cos (Real.arctan t), mul_pos hc ht, ?_, ?_⟩
    · rw [sum_Icc_succ_top (by omega), Real.cos_add, hcos, hsin, ha]
      change _ - _ * Real.sin (Real.arctan t) = _; rw [hs]; ring
    · rw [sum_Icc_succ_top (by omega), Real.sin_add, hcos, hsin, hb]
      change _ + _ * Real.sin (Real.arctan t) = _; rw [hs]; ring

private lemma comp_angles (n : ℕ) :
    (∑ j ∈ Icc 1 n, Real.arctan j) + angleSum n = (n : ℝ) * (Real.pi / 2) := by
  unfold angleSum
  rw [← sum_add_distrib]
  calc
    _ = ∑ _j ∈ Icc 1 n, Real.pi / 2 := by
      apply sum_congr rfl
      intro j hj
      have hp : 0 < (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
      rw [one_div, Real.arctan_inv_of_pos hp]; ring
    _ = _ := by simp [Nat.card_Icc, nsmul_eq_mul]

private lemma arctan_abs_le (t : ℝ) : |Real.arctan t| ≤ |t| := by
  have up : ∀ {u : ℝ}, 0 ≤ u → Real.arctan u ≤ u := fun {u} hu => by
    simpa only [Real.tan_arctan] using
      Real.le_tan (Real.arctan_nonneg.mpr hu) (Real.arctan_lt_pi_div_two u)
  rcases le_or_gt 0 t with h | h
  · simpa [abs_of_nonneg h, abs_of_nonneg (Real.arctan_nonneg.mpr h)] using up h
  · simpa [abs_of_nonpos h.le, abs_of_nonpos (Real.arctan_le_zero.mpr h.le)] using up (neg_nonneg.mpr h.le)

theorem exact_angle_and_parity {n : ℕ} {m k : ℤ} (hn : 2 ^ 128 < n) (hm : B n = A n * m)
    (hmbig : 4 ≤ |m|)
    (hxl : -(1 / |(m : ℝ)|) - (3016403204675331978875316577968965406598997740986477 : ℝ) / 10 ^ 52 ≤
      Real.log ((n : ℝ) + 1 / 2) - (k : ℝ) * Real.pi)
    (hxu : Real.log ((n : ℝ) + 1 / 2) - (k : ℝ) * Real.pi ≤
      1 / |(m : ℝ)| - (3016403204675331978875316577968965406598997739391374 : ℝ) / 10 ^ 52) :
    angleSum n - (k : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ)) ∧ Odd n ∧ (29 : ℤ) ≤ k := by
  have hm0 : m ≠ 0 := by intro h; subst h; simp at hmbig
  let θ := ∑ j ∈ Icc 1 n, Real.arctan j
  let ε := Real.arctan (1 / (m : ℝ))
  obtain ⟨c, _, hcos, hsin⟩ := scaled_coords n
  have hε : Real.sin ε = (1 / (m : ℝ)) * Real.cos ε := by
    apply (div_eq_iff (Real.cos_arctan_pos _).ne').mp
    exact (Real.tan_eq_sin_div_cos _).symm.trans (Real.tan_arctan _)
  have zm : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hzero : Real.cos (θ + ε) = 0 := by
    rw [Real.cos_add, hε]
    dsimp only [θ]
    rw [hcos, hsin, hm, Int.cast_mul]
    field_simp; ring
  obtain ⟨r, hr⟩ := Real.cos_eq_zero_iff.mp hzero
  let j : ℤ := (n : ℤ) - (2 * r + 1)
  have hs := comp_angles n
  change θ + angleSum n = _ at hs
  have he : angleSum n - (j : ℝ) * (Real.pi / 2) = ε := by
    dsimp only [j]; push_cast; linarith only [hs, hr]
  have hj : |angleSum n - (j : ℝ) * (Real.pi / 2)| ≤ 1 / |(m : ℝ)| := by
    rw [he]; simpa only [ε, abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  obtain ⟨hpl, hpu⟩ := ArctanPhase45.phase_offset_large hn
  have hmr : (4 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hmbig
  have hinv : 1 / |(m : ℝ)| ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hmr
  obtain ⟨hjl, hju⟩ := abs_le.mp hj
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hdiff_lo : -(1 : ℝ) < ((j - 2 * k : ℤ) : ℝ) * (Real.pi / 2) := by
    push_cast; linarith only [hjl, hju, hpl, hpu, hxl, hxu, hinv]
  have hdiff_hi : ((j - 2 * k : ℤ) : ℝ) * (Real.pi / 2) < 1 := by
    push_cast; linarith only [hjl, hju, hpl, hpu, hxl, hxu, hinv]
  have hjk : j = 2 * k := by
    by_contra hne
    rcases le_or_gt (1 : ℤ) (j - 2 * k) with hp | hm'
    · have hpR : (1 : ℝ) ≤ ((j - 2 * k : ℤ) : ℝ) := by exact_mod_cast hp
      nlinarith only [hpR, hdiff_hi, hpi_lo]
    · have hmR : ((j - 2 * k : ℤ) : ℝ) ≤ -1 := by
        have : j - 2 * k ≤ -1 := by omega
        exact_mod_cast this
      nlinarith only [hmR, hdiff_lo, hpi_lo]
  have hang : angleSum n - (k : ℝ) * Real.pi = ε := by
    rw [hjk] at he
    have heq : ((2 * k : ℤ) : ℝ) * (Real.pi / 2) = (k : ℝ) * Real.pi := by push_cast; ring
    rwa [heq] at he
  have hodd : Odd n := by
    have hneq : (n : ℤ) = 2 * (k + r) + 1 := by dsimp only [j] at hjk; omega
    exact ⟨n / 2, by omega⟩
  have hk29 : (29 : ℤ) ≤ k := by
    have hlog_ge : (128 : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) + 1 / 2) := by
      have h1 : (2 : ℝ) ^ 128 ≤ (n : ℝ) + 1 / 2 := by
        have h2 : ((2 ^ 128 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
        push_cast at h2; linarith
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow] at h2
      simpa using h2
    have hln2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hc_lo : (3 / 10 : ℝ) ≤
        (3016403204675331978875316577968965406598997739391374 : ℝ) / 10 ^ 52 := by norm_num
    have hkpi : (88.7 : ℝ) < (k : ℝ) * Real.pi := by
      linarith only [hlog_ge, hln2, hxu, hinv, hc_lo]
    by_contra hle
    have hk28 : (k : ℝ) ≤ 28 := by exact_mod_cast (show k ≤ 28 by omega)
    nlinarith only [hkpi, hk28, hpi_hi, hpi_lo]
  exact ⟨hang, hodd, hk29⟩

-- Section 3: Exact phase constant, eighth-order telescoping, and septic pinning

lemma exp_ge_sixteen_pow8 {n : ℕ} (hn : 2 ^ 128 < n) : 16 * n ^ 8 ≤ 2 ^ (n / 8) := by
  have h64 : 64 ≤ n / 256 := by omega
  have h6 : ∀ s : ℕ, 16 ≤ s → 2 * s + 2 ≤ 2 ^ s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [Nat.pow_succ]; omega
  have h1 : 2 * (n / 256 + 1) ≤ 2 ^ (n / 256) := by
    have := h6 (n / 256) (by omega)
    omega
  have hn_le : n ≤ 2 ^ (n / 256 + 8) := by
    calc n ≤ 256 * (n / 256 + 1) := by omega
      _ = 128 * (2 * (n / 256 + 1)) := by ring
      _ ≤ 128 * 2 ^ (n / 256) := Nat.mul_le_mul_left 128 h1
      _ = 2 ^ 7 * 2 ^ (n / 256) := by norm_num
      _ ≤ 2 ^ 8 * 2 ^ (n / 256) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (n / 256 + 8) := by rw [← pow_add, Nat.add_comm]
  have hpow8 : 16 * n ^ 8 ≤ 2 ^ (8 * (n / 256 + 8) + 4) := by
    calc 16 * n ^ 8 ≤ 16 * (2 ^ (n / 256 + 8)) ^ 8 :=
          Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn_le 8)
      _ = 2 ^ 4 * 2 ^ (8 * (n / 256 + 8)) := by rw [← pow_mul, Nat.mul_comm (n / 256 + 8) 8]; norm_num
      _ = 2 ^ (8 * (n / 256 + 8) + 4) := by rw [← pow_add, Nat.add_comm]
  exact hpow8.trans (Nat.pow_le_pow_right (by decide) (by omega))

private lemma nonneg_on_seg {b : ℝ} (hb0 : 0 ≤ b) {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) b, HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) b, 0 ≤ g x)
    {x : ℝ} (hx : 0 ≤ x) (hxb : x ≤ b) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) b)
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 b from ⟨le_rfl, hb0⟩) ⟨hx, hxb⟩ hx

private lemma defect_bounds {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    let d := Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    0 ≤ d ∧ d ≤ x ^ 3 := by
  let d (y : ℝ) := Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let g (y : ℝ) := 5 * y ^ 2 / ((4 - y ^ 2) * (1 + y ^ 2))
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt d (g y) y := by
    obtain ⟨h0, h1⟩ := hy
    have hp : 1 + y / 2 ≠ 0 := by linarith
    have hm : 1 - y / 2 ≠ 0 := by linarith
    have hp2 : 2 + y ≠ 0 := by linarith
    have hm2 : 2 - y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith
    have hsq : 1 + y ^ 2 ≠ 0 := by positivity
    have h1' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := ((hasDerivAt_id y).div_const 2).const_add 1
    have h2' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
    refine (((h1'.log hp).sub (h2'.log hm)).sub (Real.hasDerivAt_arctan y)).congr_deriv ?_
    dsimp only [g]
    field_simp [hp, hm, hp2, hm2, h4, hsq]
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ g y ∧ g y ≤ 3 * y ^ 2 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ 1 := by nlinarith
    have hden : 3 ≤ (4 - y ^ 2) * (1 + y ^ 2) := by nlinarith
    dsimp only [g]
    constructor
    · exact div_nonneg (by positivity) (by linarith)
    · rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg y]
  have hz : d 0 = 0 := by dsimp only [d]; norm_num
  constructor
  · exact nonneg_on_seg zero_le_one hz hd (fun y hy => (hb y hy).1) hx hx1
  · have hnn := nonneg_on_seg zero_le_one (f := fun y => y ^ 3 - d y) (g := fun y => 3 * y ^ 2 - g y)
      (by norm_num [hz])
      (fun y hy => ((hasDerivAt_pow 3 y).sub (hd y hy)).congr_deriv (by norm_num))
      (fun y hy => sub_nonneg.mpr (hb y hy).2) hx hx1
    linarith only [hnn]

theorem defect_summable :
    Summable (fun r : ℕ =>
      Real.log (1 + (1 / ((r : ℝ) + 1)) / 2) - Real.log (1 - (1 / ((r : ℝ) + 1)) / 2) -
        Real.arctan (1 / ((r : ℝ) + 1))) := by
  have hcomp : Summable (fun r : ℕ => (1 / ((r : ℝ) + 1)) ^ 3) := by
    have h0 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
      (Real.summable_one_div_nat_pow (p := 3)).mpr (by norm_num)
    have h1 := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) 1).mpr h0
    refine h1.congr fun r => ?_
    rw [one_div_pow, Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hcomp
  · have hx0 : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
    have hx1 : 1 / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (defect_bounds hx0 hx1).1
  · have hx0 : 0 ≤ 1 / ((r : ℝ) + 1) := by positivity
    have hx1 : 1 / ((r : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) r])
    exact (defect_bounds hx0 hx1).2

theorem angleSum_sub_phaseConst_eq (n : ℕ) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    angleSum n - Real.log ((n : ℝ) + 1 / 2) - c = ∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1)) := by
  intro d c
  have hsum : Summable (fun r : ℕ => d (1 / ((r : ℝ) + 1))) := defect_summable
  have hpart : ∀ m : ℕ,
      (angleSum m - Real.log ((m : ℝ) + 1 / 2)) - (-Real.log (1 / 2)) =
        -(∑ r ∈ range m, d (1 / ((r : ℝ) + 1))) := by
    intro m
    induction m with
    | zero => simp [angleSum]
    | succ m ih =>
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hm2 : 0 < (m : ℝ) + 1 / 2 := by positivity
      have hm3 : 0 < ((m + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
      have ha : 1 + (1 / ((m : ℝ) + 1)) / 2 = (((m + 1 : ℕ) : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by
        push_cast; field_simp
      have hb : 1 - (1 / ((m : ℝ) + 1)) / 2 = ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by
        field_simp; ring
      have hd_step : d (1 / ((m : ℝ) + 1)) =
          Real.log (((m + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((m : ℝ) + 1 / 2) -
            Real.arctan (1 / ((m : ℝ) + 1)) := by
        dsimp only [d]
        rw [ha, hb, Real.log_div hm3.ne' hm1.ne', Real.log_div hm2.ne' hm1.ne']
        ring
      have hang_step : angleSum (m + 1) = angleSum m + Real.arctan (1 / ((m : ℝ) + 1)) := by
        simp only [angleSum, sum_Icc_succ_top (by omega : 1 ≤ m + 1), Nat.cast_succ]
      rw [hang_step, sum_range_succ, hd_step]
      linarith only [ih]
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hcast : (∑' r : ℕ, d (1 / ((((r + n : ℕ) : ℝ) + 1)))) =
      ∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1)) := by
    congr 1; ext r; rw [Nat.add_comm]
  have hsplit' : (∑ r ∈ range n, d (1 / ((r : ℝ) + 1))) +
      (∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1))) = ∑' r : ℕ, d (1 / ((r : ℝ) + 1)) := by
    rw [← hcast]
    exact hsplit
  have hp := hpart n
  dsimp only [c]
  linarith only [hp, hsplit']

private lemma inv_pow_9_le (t : ℝ) (ht : 0 < t) :
    (1 / (t + 1)) ^ 9 ≤ 1 / (8 * t ^ 8) - 1 / (8 * (t + 1) ^ 8) := by
  have ht1 : 0 < t + 1 := by linarith
  have hdiff : 8 * t ^ 7 ≤ (t + 1) ^ 8 - t ^ 8 := by
    have hgeom : (t + 1) ^ 8 - t ^ 8 = ∑ i ∈ range 8, (t + 1) ^ i * t ^ (7 - i) := by
      have h := geom_sum₂_mul (t + 1) t 8
      have hsub : (t + 1) - t = 1 := by ring
      rw [hsub, mul_one] at h
      exact h.symm
    rw [hgeom]
    calc (8 : ℝ) * t ^ 7 = ∑ _i ∈ range 8, t ^ 7 := by simp
      _ ≤ ∑ i ∈ range 8, (t + 1) ^ i * t ^ (7 - i) := by
        apply sum_le_sum
        intro i hi
        have hi' : i ≤ 7 := by have := mem_range.mp hi; omega
        have hle : t ^ i ≤ (t + 1) ^ i := pow_le_pow_left₀ ht.le (by linarith) i
        calc t ^ 7 = t ^ i * t ^ (7 - i) := by rw [← pow_add, show i + (7 - i) = 7 by omega]
          _ ≤ (t + 1) ^ i * t ^ (7 - i) := mul_le_mul_of_nonneg_right hle (pow_nonneg ht.le _)
  have h8 : 8 * t ^ 8 ≤ (t + 1) * ((t + 1) ^ 8 - t ^ 8) := by
    have h1 : 8 * t ^ 7 * t ≤ 8 * t ^ 7 * (t + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 8 * t ^ 7 * (t + 1) ≤ ((t + 1) ^ 8 - t ^ 8) * (t + 1) :=
      mul_le_mul_of_nonneg_right hdiff ht1.le
    linarith only [h1, h2, show 8 * t ^ 8 = 8 * t ^ 7 * t by ring,
      show (t + 1) * ((t + 1) ^ 8 - t ^ 8) = ((t + 1) ^ 8 - t ^ 8) * (t + 1) by ring]
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h8, pow_pos ht 8, pow_pos ht1 8]

private lemma local_bound_6 {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1 / 100) :
    let P6 (u : ℝ) := (5 / 24) * u ^ 2 - (19 / 192) * u ^ 4 + (755 / 8064) * u ^ 6
    let e := (P6 (2 * x / (2 - x)) - P6 (2 * x / (2 + x))) -
      (Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
    0 ≤ e ∧ e ≤ 2 * x ^ 9 := by
  let P6 (u : ℝ) := (5 / 24) * u ^ 2 - (19 / 192) * u ^ 4 + (755 / 8064) * u ^ 6
  let P6' (u : ℝ) := (5 / 12) * u - (19 / 48) * u ^ 3 + (755 / 1344) * u ^ 5
  let e (y : ℝ) := (P6 (2 * y / (2 - y)) - P6 (2 * y / (2 + y))) -
    (Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y)
  let v (y : ℝ) := y ^ 8 * (3409728 + 2007824 * y ^ 2 + 241244 * y ^ 4 + 2523 * y ^ 6) /
    (21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2))
  have hderivP (u : ℝ) : HasDerivAt P6 (P6' u) u := by
    dsimp only [P6, P6']
    have hd : ∀ (c : ℝ) (k : ℕ), HasDerivAt (fun z : ℝ => c * z ^ k) (c * ((k : ℝ) * u ^ (k - 1))) u :=
      fun c k => (hasDerivAt_pow k u).const_mul c
    exact (((hd (5 / 24) 2).sub (hd (19 / 192) 4)).add (hd (755 / 8064) 6)).congr_deriv (by norm_num; ring)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : HasDerivAt e (v y) y := by
    obtain ⟨h0, h1⟩ := hy
    have hm2 : 2 - y ≠ 0 := by linarith
    have hp2 : 2 + y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by
      have : 4 - y ^ 2 = (2 - y) * (2 + y) := by ring
      rw [this]; exact mul_ne_zero hm2 hp2
    have hlogp : 1 + y / 2 ≠ 0 := by linarith
    have hlogm : 1 - y / 2 ≠ 0 := by linarith
    have hu1 : HasDerivAt (fun z : ℝ => 2 * z / (2 - z)) (4 / (2 - y) ^ 2) y := by
      exact (((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_sub 2) hm2).congr_deriv
        (by dsimp only [id]; field_simp [hm2]; ring)
    have hu2 : HasDerivAt (fun z : ℝ => 2 * z / (2 + z)) (4 / (2 + y) ^ 2) y := by
      exact (((hasDerivAt_id y).const_mul 2).div ((hasDerivAt_id y).const_add 2) hp2).congr_deriv
        (by dsimp only [id]; field_simp [hp2]; ring)
    have hP1 := (hderivP (2 * y / (2 - y))).comp y hu1
    have hP2 := (hderivP (2 * y / (2 + y))).comp y hu2
    have h1' : HasDerivAt (fun z : ℝ => 1 + z / 2) (1 / 2) y := ((hasDerivAt_id y).div_const 2).const_add 1
    have h2' : HasDerivAt (fun z : ℝ => 1 - z / 2) (-(1 / 2)) y := ((hasDerivAt_id y).div_const 2).const_sub 1
    have hlog := ((h1'.log hlogp).sub (h2'.log hlogm)).sub (Real.hasDerivAt_arctan y)
    refine ((hP1.sub hP2).sub hlog).congr_deriv ?_
    dsimp only [P6', v]
    have hsq : 1 + y ^ 2 ≠ 0 := by positivity
    field_simp [hm2, hp2, h4, hlogp, hlogm, hsq]
    ring
  have hb (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) (1 / 100)) : 0 ≤ v y ∧ v y ≤ 18 * y ^ 8 := by
    obtain ⟨h0, h1⟩ := hy
    have hs : y ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
    have hD : (399 / 100 : ℝ) ≤ 4 - y ^ 2 := by linarith only [hs]
    have hD7 : (399 / 100 : ℝ) ^ 7 ≤ (4 - y ^ 2) ^ 7 := pow_le_pow_left₀ (by norm_num) hD 7
    have hden_lo : 21 * (399 / 100 : ℝ) ^ 7 ≤ 21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2) := by
      have hposD : 0 ≤ (4 - y ^ 2) ^ 7 := pow_nonneg (by linarith only [hD]) 7
      nlinarith only [hD7, mul_nonneg hposD (sq_nonneg y)]
    have hden_pos : 0 < 21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2) := by
      have : (0 : ℝ) < 21 * (399 / 100 : ℝ) ^ 7 := by positivity
      linarith only [this, hden_lo]
    dsimp only [v]
    constructor
    · exact div_nonneg (by positivity) hden_pos.le
    · rw [div_le_iff₀ hden_pos]
      have h4 : y ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
        have : y ^ 4 = (y ^ 2) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg y]
      have h6 : y ^ 6 ≤ (1 / 100 : ℝ) ^ 6 := by
        have : y ^ 6 = (y ^ 2) ^ 3 := by ring
        rw [this]
        calc (y ^ 2) ^ 3 ≤ ((1 / 100 : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg y) hs 3
          _ = (1 / 100 : ℝ) ^ 6 := by norm_num
      have hnum : 3409728 + 2007824 * y ^ 2 + 241244 * y ^ 4 + 2523 * y ^ 6 ≤
          18 * (21 * (399 / 100 : ℝ) ^ 7) := by
        norm_num at hs h4 h6 ⊢; linarith only [hs, h4, h6]
      have hmul : 3409728 + 2007824 * y ^ 2 + 241244 * y ^ 4 + 2523 * y ^ 6 ≤
          18 * (21 * (4 - y ^ 2) ^ 7 * (1 + y ^ 2)) := by
        linarith only [hnum, hden_lo]
      have hy8 : 0 ≤ y ^ 8 := pow_nonneg h0 8
      nlinarith only [hmul, hy8]
  have hz : e 0 = 0 := by dsimp only [e, P6]; norm_num
  constructor
  · exact nonneg_on_seg (by norm_num : (0 : ℝ) ≤ 1 / 100) hz hd (fun y hy => (hb y hy).1) hx hx1
  · have hnn := nonneg_on_seg (by norm_num : (0 : ℝ) ≤ 1 / 100)
      (f := fun y => 2 * y ^ 9 - e y) (g := fun y => 18 * y ^ 8 - v y)
      (by norm_num [hz])
      (fun y hy => (((hasDerivAt_pow 9 y).const_mul (2 : ℝ)).sub (hd y hy)).congr_deriv (by norm_num; ring))
      (fun y hy => sub_nonneg.mpr (hb y hy).2) hx hx1
    dsimp only [e, P6] at hnn
    linarith only [hnn]

theorem phaseConst_eighth_order_bounds (n : ℕ) (hn : 100 ≤ n) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let u : ℝ := (n : ℝ) + 1 / 2
    5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) - 1 / (4 * (n : ℝ) ^ 8) ≤
      angleSum n - Real.log u - c ∧
    angleSum n - Real.log u - c ≤
      5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) := by
  intro d c u
  rw [angleSum_sub_phaseConst_eq n]
  let P6 (z : ℝ) := (5 / 24) * z ^ 2 - (19 / 192) * z ^ 4 + (755 / 8064) * z ^ 6
  have hP6_eq : P6 (1 / u) = 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) := by
    dsimp only [P6]; ring
  rw [← hP6_eq]
  have hstep (r : ℕ) :
      P6 (1 / (((n + r : ℕ) : ℝ) + 1 / 2)) - P6 (1 / (((n + r + 1 : ℕ) : ℝ) + 1 / 2)) -
        (1 / (4 * ((n + r : ℕ) : ℝ) ^ 8) - 1 / (4 * ((n + r + 1 : ℕ) : ℝ) ^ 8)) ≤
        d (1 / (((n + r : ℕ) : ℝ) + 1)) ∧
      d (1 / (((n + r : ℕ) : ℝ) + 1)) ≤
        P6 (1 / (((n + r : ℕ) : ℝ) + 1 / 2)) - P6 (1 / (((n + r + 1 : ℕ) : ℝ) + 1 / 2)) := by
    let m : ℕ := n + r
    have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 100 ≤ m by omega)
    have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
    let v : ℝ := (m : ℝ) + 1
    have hv : 0 < v := by dsimp [v]; linarith
    have h1 : 1 / v ≤ 1 / 100 := by
      rw [div_le_div_iff₀ hv (by norm_num : (0 : ℝ) < 100)]; dsimp [v]; linarith
    have hp1 : 2 * (1 / v) / (2 - 1 / v) = 1 / ((m : ℝ) + 1 / 2) := by
      have hd1 : 2 - 1 / v ≠ 0 := by linarith only [h1]
      have hd2 : (m : ℝ) + 1 / 2 ≠ 0 := by linarith
      rw [div_eq_div_iff hd1 hd2]; dsimp [v]; field_simp [hv.ne']; ring
    have hp2 : 2 * (1 / v) / (2 + 1 / v) = 1 / (((m + 1 : ℕ) : ℝ) + 1 / 2) := by
      have hd1 : 2 + 1 / v ≠ 0 := by positivity
      have hd2 : ((m + 1 : ℕ) : ℝ) + 1 / 2 ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]; dsimp [v]; push_cast; field_simp [hv.ne']
    have hloc := local_bound_6 (by positivity : 0 ≤ 1 / v) h1
    dsimp only at hloc
    rw [hp1, hp2] at hloc
    have hinv := inv_pow_9_le (m : ℝ) hm0
    have h2inv : 2 * (1 / v) ^ 9 ≤ 1 / (4 * (m : ℝ) ^ 8) - 1 / (4 * ((m + 1 : ℕ) : ℝ) ^ 8) := by
      have := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have halg : (2 : ℝ) * (1 / (8 * (m : ℝ) ^ 8) - 1 / (8 * ((m : ℝ) + 1) ^ 8)) =
          1 / (4 * (m : ℝ) ^ 8) - 1 / (4 * ((m : ℝ) + 1) ^ 8) := by
        field_simp [hm0.ne', hm1.ne']; ring
      dsimp only [v]; push_cast
      linarith only [this, halg]
    dsimp only [P6, d, m, v] at hloc h2inv ⊢
    constructor <;> linarith only [hloc.1, hloc.2, h2inv]
  have hsum_tail : Summable (fun r : ℕ => d (1 / (((n + r : ℕ) : ℝ) + 1))) := by
    have h1 := (summable_nat_add_iff (f := fun r : ℕ => d (1 / ((r : ℝ) + 1))) n).mpr defect_summable
    refine h1.congr fun r => ?_
    simp [Nat.add_comm]
  have htend : Tendsto (fun N : ℕ => ∑ r ∈ range N, d (1 / (((n + r : ℕ) : ℝ) + 1)))
      atTop (𝓝 (∑' r : ℕ, d (1 / (((n + r : ℕ) : ℝ) + 1)))) :=
    hsum_tail.hasSum.tendsto_sum_nat
  have hadd_n : Tendsto (fun N : ℕ => n + N) atTop atTop :=
    (tendsto_add_atTop_nat n).congr (fun N => Nat.add_comm N n)
  have hP_zero : Tendsto (fun N : ℕ => P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (((n + N : ℕ) : ℝ) + 1 / 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (1 / 2 : ℝ)
          (tendsto_natCast_atTop_atTop.comp hadd_n))
    have hcont : ContinuousAt P6 0 := by dsimp only [P6]; fun_prop
    have hP0 : P6 0 = 0 := by dsimp only [P6]; norm_num
    have hcomp := hcont.tendsto.comp hinv
    rw [hP0] at hcomp
    exact hcomp
  have hR_zero : Tendsto (fun N : ℕ => (1 : ℝ) / (4 * ((n + N : ℕ) : ℝ) ^ 8)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((n + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hadd_n
    have hpow : Tendsto (fun N : ℕ => ((1 : ℝ) / 4) * ((1 : ℝ) / ((n + N : ℕ) : ℝ)) ^ 8) atTop (𝓝 0) := by
      simpa using (hinv.pow 8).const_mul ((1 : ℝ) / 4)
    refine hpow.congr fun N => ?_
    rw [one_div_pow]; ring
  have hpart_lo (N : ℕ) :
      P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)) -
        (1 / (4 * (n : ℝ) ^ 8) - 1 / (4 * ((n + N : ℕ) : ℝ) ^ 8)) ≤
        ∑ r ∈ range N, d (1 / (((n + r : ℕ) : ℝ) + 1)) := by
    induction N with
    | zero => simp [u]
    | succ N ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      have hs := (hstep N).1
      linarith only [ih, hs]
  have hpart_hi (N : ℕ) :
      ∑ r ∈ range N, d (1 / (((n + r : ℕ) : ℝ) + 1)) ≤
        P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)) := by
    induction N with
    | zero => simp [u]
    | succ N ih =>
      rw [sum_range_succ, ← Nat.add_assoc]
      have hs := (hstep N).2
      linarith only [ih, hs]
  constructor
  · have hlim : Tendsto (fun N : ℕ =>
        P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)) -
          (1 / (4 * (n : ℝ) ^ 8) - 1 / (4 * ((n + N : ℕ) : ℝ) ^ 8)))
        atTop (𝓝 (P6 (1 / u) - 1 / (4 * (n : ℝ) ^ 8))) := by
      simpa using ((tendsto_const_nhds.sub hP_zero).sub (tendsto_const_nhds.sub hR_zero))
    exact ge_of_tendsto' (htend.sub hlim) (fun N => sub_nonneg.mpr (hpart_lo N)) |> sub_nonneg.mp
  · have hlim : Tendsto (fun N : ℕ => P6 (1 / u) - P6 (1 / (((n + N : ℕ) : ℝ) + 1 / 2)))
        atTop (𝓝 (P6 (1 / u))) := by
      simpa using (tendsto_const_nhds.sub hP_zero)
    exact ge_of_tendsto' (hlim.sub htend) (fun N => sub_nonneg.mpr (hpart_hi N)) |> sub_nonneg.mp

private lemma exp_cubic_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 ≤ Real.exp δ ∧
    Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg h0 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith only [h]
  · have hb := Real.exp_bound (x := δ) (n := 4) (by rw [abs_of_nonneg h0]; linarith) (by omega)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    norm_num at hb
    rw [abs_of_nonneg h0] at hb
    have hhi := (abs_le.mp hb).2
    have hcoeff : (5 : ℝ) / 96 ≤ 1 := by norm_num
    nlinarith only [hhi, hcoeff, pow_nonneg h0 4]

private lemma septic_poly_alg {u : ℝ} (hu : 0 < u) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
    u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) -
      (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) =
      4307 / (193536 * u ^ 7) - 230875 / (37158912 * u ^ 9) +
      4767709 / (2080899072 * u ^ 11) + 17124155 / (12485394432 * u ^ 13) -
      10830475 / (24970788864 * u ^ 15) + 430368875 / (3146319396864 * u ^ 17) := by
  intro δ₀; dsimp only [δ₀]; field_simp [hu.ne']; ring

private lemma septic_R_bound {u nR : ℝ} (hn_pos : 0 < nR) (hu_pos : 0 < u)
    (hu_ge : nR ≤ u) (hu2_big : (1000 : ℝ) ≤ u ^ 2) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
    0 ≤ u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) -
        (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) ∧
      u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) -
        (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5)) ≤
        1 / (20 * nR ^ 7) := by
  intro δ₀
  rw [septic_poly_alg hu_pos]
  have hu7 : nR ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ hn_pos.le hu_ge 7
  have hu9_le : 230875 / (37158912 * u ^ 9) ≤ 4307 / (193536 * u ^ 7) / 2 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h9 : u ^ 9 = u ^ 7 * u ^ 2 := by ring
    nlinarith only [hu2_big, h9, pow_pos hu_pos 7]
  have hu15_le : 10830475 / (24970788864 * u ^ 15) ≤ 17124155 / (12485394432 * u ^ 13) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h15 : u ^ 15 = u ^ 13 * u ^ 2 := by ring
    nlinarith only [hu2_big, h15, pow_pos hu_pos 13]
  have hu11_le : 4767709 / (2080899072 * u ^ 11) ≤ 1 / (1000 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h11 : u ^ 11 = u ^ 7 * u ^ 4 := by ring
    have hu4 : (1000 : ℝ) ≤ u ^ 4 := by
      have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
      nlinarith only [hu2_big, this]
    nlinarith only [hu4, h11, pow_pos hu_pos 7]
  have hu13_le : 17124155 / (12485394432 * u ^ 13) ≤ 1 / (1000 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h13 : u ^ 13 = u ^ 7 * u ^ 6 := by ring
    have hu6 : (1000 : ℝ) ≤ u ^ 6 := by
      have : u ^ 6 = u ^ 2 * u ^ 2 * u ^ 2 := by ring
      nlinarith only [hu2_big, this]
    nlinarith only [hu6, h13, pow_pos hu_pos 7]
  have hu17_le : 430368875 / (3146319396864 * u ^ 17) ≤ 1 / (1000 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h17 : u ^ 17 = u ^ 7 * (u ^ 2) ^ 5 := by ring
    have hu10 : (1000 : ℝ) ≤ (u ^ 2) ^ 5 := by
      have h1 : (1000 : ℝ) ^ 5 ≤ (u ^ 2) ^ 5 := pow_le_pow_left₀ (by norm_num) hu2_big 5
      linarith only [h1, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 5 by norm_num]
    nlinarith only [hu10, h17, pow_pos hu_pos 7]
  have h7_le : 4307 / (193536 * u ^ 7) ≤ 1 / (40 * u ^ 7) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [pow_pos hu_pos 7]
  have hsum_u : 1 / (40 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) ≤
      1 / (20 * nR ^ 7) := by
    have h1 : 1 / (40 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) + 1 / (1000 * u ^ 7) =
        7 / (250 * u ^ 7) := by ring
    rw [h1]
    have h2 : 7 / (250 * u ^ 7) ≤ 7 / (250 * nR ^ 7) := by gcongr
    have h3 : (7 : ℝ) / (250 * nR ^ 7) ≤ 1 / (20 * nR ^ 7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    exact h2.trans h3
  constructor
  · have p1 : (0 : ℝ) ≤ 4767709 / (2080899072 * u ^ 11) := by positivity
    have p2 : (0 : ℝ) ≤ 430368875 / (3146319396864 * u ^ 17) := by positivity
    have p3 : (0 : ℝ) ≤ 4307 / (193536 * u ^ 7) / 2 := by positivity
    linarith only [hu9_le, hu15_le, p1, p2, p3]
  · have p1 : (0 : ℝ) ≤ 230875 / (37158912 * u ^ 9) := by positivity
    have p2 : (0 : ℝ) ≤ 10830475 / (24970788864 * u ^ 15) := by positivity
    linarith only [h7_le, hu11_le, hu13_le, hu17_le, hsum_u, p1, p2]

theorem phase_septic_pin {n : ℕ} {k : ℤ} {m : ℤ} (hn : 2 ^ 128 < n)
    (hmb : 2 ^ (n / 8) ≤ m.natAbs)
    (hang : angleSum n - (k : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ))) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let u : ℝ := (n : ℝ) + 1 / 2
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5))| < 1 / (n : ℝ) ^ 7 := by
  intro d c t u
  have hn1000_nat : 1000 ≤ n := le_trans (by decide : 1000 ≤ 2 ^ 128) hn.le
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn1000]
  have hu_pos : (0 : ℝ) < u := by dsimp only [u]; positivity
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_lt : u < 2 * (n : ℝ) := by dsimp only [u]; linarith only [hn1000]
  have hm8 : 16 * n ^ 8 ≤ m.natAbs := (exp_ge_sixteen_pow8 hn).trans hmb
  have hmR : 16 * (n : ℝ) ^ 8 ≤ |(m : ℝ)| := by
    have h1 : (16 * (n : ℤ) ^ 8) ≤ |m| := by rw [← Int.natCast_natAbs]; exact_mod_cast hm8
    exact_mod_cast h1
  have hangle : |angleSum n - (k : ℝ) * Real.pi| ≤ 1 / |(m : ℝ)| := by
    rw [hang]; simpa only [abs_div, abs_one] using arctan_abs_le (1 / (m : ℝ))
  have hdist : |angleSum n - (k : ℝ) * Real.pi| ≤ 1 / (16 * (n : ℝ) ^ 8) :=
    hangle.trans (one_div_le_one_div_of_le (by positivity) hmR)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  obtain ⟨hT_lo, hT_hi⟩ := phaseConst_eighth_order_bounds n (by omega)
  dsimp only at hT_lo hT_hi
  let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6)
  let δ : ℝ := (k : ℝ) * Real.pi - c - Real.log u
  have hδ_lo : δ₀ - 5 / (16 * (n : ℝ) ^ 8) ≤ δ := by
    dsimp only [δ, δ₀, u]
    have hcomb : 1 / (4 * (n : ℝ) ^ 8) + 1 / (16 * (n : ℝ) ^ 8) = 5 / (16 * (n : ℝ) ^ 8) := by ring
    linarith only [hT_lo, hd_hi, hcomb]
  have hδ_hi : δ ≤ δ₀ + 1 / (16 * (n : ℝ) ^ 8) := by
    dsimp only [δ, δ₀, u]
    linarith only [hT_hi, hd_lo]
  have hu2_big : (1000 : ℝ) ≤ u ^ 2 := by nlinarith only [hn1000, hu_ge]
  have hn2_big : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1000]
  have hn4_big : (1000 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
    nlinarith only [hn2_big, h4]
  have hn6_big : (1000 : ℝ) ≤ (n : ℝ) ^ 6 := by
    have h6 : (n : ℝ) ^ 6 = (n : ℝ) ^ 2 * (n : ℝ) ^ 4 := by ring
    nlinarith only [hn2_big, hn4_big, h6]
  have hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀ := by
    dsimp only [δ₀]
    have h6nn : (0 : ℝ) ≤ 755 / (8064 * u ^ 6) := by positivity
    have h1 : 1 / (5 * u ^ 2) ≤ 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have he : (1 / (5 * u ^ 2) + 19 / (192 * u ^ 4)) * (24 * u ^ 2) = 24 / 5 + 19 / (8 * u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [he]
      have h2 : 19 / (8 * u ^ 2) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_big]
      linarith only [h2]
    linarith only [h1, h6nn]
  have hδ0_le : δ₀ ≤ 5 / (24 * u ^ 2) := by
    dsimp only [δ₀]
    have hsub : 755 / (8064 * u ^ 6) ≤ 19 / (192 * u ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith only [hu2_big, h6, pow_pos hu_pos 4]
    linarith only [hsub]
  have hδ_pos : 0 ≤ δ := by
    have h1 : 5 / (16 * (n : ℝ) ^ 8) ≤ 1 / (5 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu2 : u ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hu_lt, hu_pos]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
      nlinarith only [hu2, hn6_big, h8, sq_nonneg (n : ℝ)]
    linarith only [hδ_lo, hδ0_pos, h1]
  have hδ_le_q : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 1 / (16 * (n : ℝ) ^ 8) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
      nlinarith only [hn6_big, h8, sq_nonneg (n : ℝ)]
    have hsum : 5 / (24 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith only [hδ_hi, hδ0_le, h1, h2, hsum]
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn2_big]
    linarith only [hδ_le_q, h1]
  have ht_eq : t = u * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * Real.pi - c), Real.exp_log hu_pos,
      mul_div_cancel₀ _ hu_pos.ne']
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_cubic_bounds hδ_pos hδ_le_half
  have hδ0_le_q : δ₀ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : (5 : ℝ) / (24 * (n : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hn2_big]
    linarith only [hδ0_le, h1, h2]
  have hδ0_nn : 0 ≤ δ₀ := le_trans (by positivity) hδ0_pos
  have hdif_abs : |δ - δ₀| ≤ 5 / (16 * (n : ℝ) ^ 8) := by
    rw [abs_le]
    constructor
    · linarith only [hδ_lo]
    · have : (1 : ℝ) / (16 * (n : ℝ) ^ 8) ≤ 5 / (16 * (n : ℝ) ^ 8) := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hδ_hi, this]
  have hu_poly : u * |(δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)| ≤
      13 / (16 * (n : ℝ) ^ 7) := by
    have hsum_tight : δ + δ₀ ≤ 1 / 2 := by
      have h1 : 1 / (4 * (n : ℝ) ^ 2) + 1 / (4 * (n : ℝ) ^ 2) = 1 / (2 * (n : ℝ) ^ 2) := by ring
      have h2 : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
      linarith only [hδ_le_q, hδ0_le_q, h1, h2]
    have hquad_tight : δ ^ 2 + δ * δ₀ + δ₀ ^ 2 ≤ 3 / 16 := by
      have hq1 : δ ≤ 1 / 4 := by
        have : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
        linarith only [hδ_le_q, this]
      have hq2 : δ₀ ≤ 1 / 4 := by
        have : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
        linarith only [hδ0_le_q, this]
      nlinarith only [hδ_pos, hδ0_nn, hq1, hq2]
    have hfac : (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) =
        (δ - δ₀) * (1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) := by ring
    rw [hfac, abs_mul]
    have hpos_m : 0 ≤ 1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 := by
      nlinarith only [hδ_pos, hδ0_nn]
    rw [abs_of_nonneg hpos_m]
    have hle_m : 1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 ≤ 13 / 10 := by
      linarith only [hsum_tight, hquad_tight]
    have hstep1 : |δ - δ₀| * (1 + (δ + δ₀) / 2 + (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) ≤
        (5 / (16 * (n : ℝ) ^ 8)) * (13 / 10) :=
      mul_le_mul hdif_abs hle_m hpos_m (by positivity)
    have hstep2 : u * ((5 / (16 * (n : ℝ) ^ 8)) * (13 / 10)) ≤
        (2 * (n : ℝ)) * ((5 / (16 * (n : ℝ) ^ 8)) * (13 / 10)) :=
      mul_le_mul_of_nonneg_right hu_lt.le (by positivity)
    have hstep3 : (2 * (n : ℝ)) * ((5 / (16 * (n : ℝ) ^ 8)) * (13 / 10)) =
        13 / (16 * (n : ℝ) ^ 7) := by
      have : (n : ℝ) ^ 8 = (n : ℝ) * (n : ℝ) ^ 7 := by ring
      rw [this]; field_simp [hn_pos.ne']; ring
    exact (mul_le_mul_of_nonneg_left hstep1 hu_pos.le).trans (hstep2.trans_eq hstep3)
  have hu_mul_lo : -(13 / (16 * (n : ℝ) ^ 7)) ≤
      u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) :=
    (abs_le.mp (by rw [← abs_of_pos hu_pos, ← abs_mul] at hu_poly; exact hu_poly)).1
  have hu_mul_hi : u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) ≤
      13 / (16 * (n : ℝ) ^ 7) :=
    (abs_le.mp (by rw [← abs_of_pos hu_pos, ← abs_mul] at hu_poly; exact hu_poly)).2
  have huδ4 : u * δ ^ 4 ≤ 1 / (16 * (n : ℝ) ^ 7) := by
    have hδ4 : δ ^ 4 ≤ (1 / (4 * (n : ℝ) ^ 2)) ^ 4 := pow_le_pow_left₀ hδ_pos hδ_le_q 4
    have h1 : u * δ ^ 4 ≤ (2 * (n : ℝ)) * (1 / (4 * (n : ℝ) ^ 2)) ^ 4 :=
      mul_le_mul hu_lt.le hδ4 (pow_nonneg hδ_pos 4) (by positivity)
    have h2 : (2 * (n : ℝ)) * (1 / (4 * (n : ℝ) ^ 2)) ^ 4 = 1 / (128 * (n : ℝ) ^ 7) := by
      field_simp [hn_pos.ne']; ring
    have h3 : (1 : ℝ) / (128 * (n : ℝ) ^ 7) ≤ 1 / (16 * (n : ℝ) ^ 7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    exact (h1.trans_eq h2).trans h3
  have hR_bound := septic_R_bound hn_pos hu_pos hu_ge hu2_big
  dsimp only at hR_bound
  have hlower : u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) - 1 / (n : ℝ) ^ 7 < t := by
    have h1 : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_lo hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) +
        u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) := by ring
    have hsum : 13 / (16 * (n : ℝ) ^ 7) < 1 / (n : ℝ) ^ 7 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    linarith only [h1, hsplit, hu_mul_lo, hR_bound.1, hsum]
  have hupper : t < u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) + 1 / (n : ℝ) ^ 7 := by
    have h1 : t ≤ u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6) +
        u * ((δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6)) + u * δ ^ 4 := by ring
    have hsum : 13 / (16 * (n : ℝ) ^ 7) + 1 / (16 * (n : ℝ) ^ 7) + 1 / (20 * (n : ℝ) ^ 7) < 1 / (n : ℝ) ^ 7 := by
      have hcomb : 13 / (16 * (n : ℝ) ^ 7) + 1 / (16 * (n : ℝ) ^ 7) + 1 / (20 * (n : ℝ) ^ 7) =
          37 / (40 * (n : ℝ) ^ 7) := by ring
      rw [hcomb, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 7]
    linarith only [h1, hsplit, hu_mul_hi, huδ4, hR_bound.2, hsum]
  rw [abs_lt]
  constructor <;> linarith only [hlower, hupper]

theorem floor_eq_of_septic {n : ℕ} {t : ℝ} (hn : 1000 ≤ n)
    (hpin : |t - (((n : ℝ) + 1 / 2) + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7) :
    ⌊t⌋₊ = n := by
  set u : ℝ := (n : ℝ) + 1 / 2
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_ge : (1000 : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_pos : (0 : ℝ) < u := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp hpin
  have h1 : 5 / (24 * u) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hu_ge]
  have h2 : 89 / (1152 * u ^ 3) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ u ^ 3 := by
      have : (1000 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge 3
      linarith only [this, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 3 by norm_num]
    linarith only [this]
  have h3 : 43265 / (580608 * u ^ 5) < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ u ^ 5 := by
      have : (1000 : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ (by norm_num) hu_ge 5
      linarith only [this, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 5 by norm_num]
    linarith only [this]
  have h4 : 1 / (n : ℝ) ^ 7 < 1 / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1000 : ℝ) ≤ (n : ℝ) ^ 7 := by
      have : (1000 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hn1000 7
      linarith only [this, show (1000 : ℝ) ≤ (1000 : ℝ) ^ 7 by norm_num]
    linarith only [this]
  have hpos1 : 0 ≤ 5 / (24 * u) := by positivity
  have hpos2 : 0 ≤ 89 / (1152 * u ^ 3) := by positivity
  have hpos3 : 0 ≤ 43265 / (580608 * u ^ 5) := by positivity
  have hge : (n : ℝ) ≤ t := by dsimp only [u] at hl; linarith only [hl, h2, h4, hpos1, hpos3]
  have hlt : t < (n : ℝ) + 1 := by dsimp only [u] at hu; linarith only [hu, h1, h3, h4, hpos2]
  exact (Nat.floor_eq_iff (by linarith)).mpr ⟨hge, hlt⟩

theorem quintic_of_septic {n : ℕ} {t : ℝ} (hn : 1000 ≤ n)
    (hpin : |t - (((n : ℝ) + 1 / 2) + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7) :
    |t - (((n : ℝ) + 1 / 2) + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 := by
  set u : ℝ := (n : ℝ) + 1 / 2
  have hn1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hn5 : (n : ℝ) ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hn_pos.le hu_ge 5
  have h5 : 43265 / (580608 * u ^ 5) ≤ 1 / (2 * (n : ℝ) ^ 5) := by
    have h1 : 43265 / (580608 * u ^ 5) ≤ 43265 / (580608 * (n : ℝ) ^ 5) := by gcongr
    have h2 : 43265 / (580608 * (n : ℝ) ^ 5) ≤ 1 / (2 * (n : ℝ) ^ 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [pow_pos hn_pos 5]
    exact h1.trans h2
  have h7 : 1 / (n : ℝ) ^ 7 < 1 / (2 * (n : ℝ) ^ 5) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h7eq : (n : ℝ) ^ 7 = (n : ℝ) ^ 5 * (n : ℝ) ^ 2 := by ring
    have hn2 : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn1000]
    nlinarith only [h7eq, hn2, pow_pos hn_pos 5]
  obtain ⟨hl, hu⟩ := abs_lt.mp hpin
  have hpos5 : 0 ≤ 43265 / (580608 * u ^ 5) := by positivity
  have hhalf : 1 / (2 * (n : ℝ) ^ 5) + 1 / (2 * (n : ℝ) ^ 5) = 1 / (n : ℝ) ^ 5 := by ring
  rw [abs_lt]
  constructor <;> linarith only [hl, hu, h5, h7, hpos5, hhalf]

theorem n_gt_two_pow_512 {k : ℕ} (hk : 114 ≤ k) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 512 < ⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ := by
  intro d c
  obtain ⟨_, hw_hi⟩ := ArctanPhase45.phase_offset_approx (n := 1000000) le_rfl
  obtain ⟨h8_lo, _⟩ := phaseConst_eighth_order_bounds 1000000 (by decide)
  dsimp only at h8_lo
  have hSpos : (0 : ℝ) < ((10 ^ 52 : ℕ) : ℝ) := by positivity
  have hw_hi' : angleSum 1000000 - Real.log ((1000000 : ℝ) + 1 / 2) -
      5 / (24 * ((1000000 : ℝ) + 1 / 2) ^ 2) ≤ (31 / 100 : ℝ) := by
    have h1 : (3016403204675331978875316577968965406598997740986476 : ℝ) +
        ((10 ^ 52 : ℕ) : ℝ) * (1 / (8 * (1000000 : ℝ) ^ 4)) ≤ ((10 ^ 52 : ℕ) : ℝ) * (31 / 100) := by
      norm_num
    have h2 : ((10 ^ 52 : ℕ) : ℝ) * (angleSum 1000000 - Real.log ((1000000 : ℝ) + 1 / 2) -
        5 / (24 * ((1000000 : ℝ) + 1 / 2) ^ 2)) ≤ ((10 ^ 52 : ℕ) : ℝ) * (31 / 100) :=
      hw_hi.trans h1
    exact le_of_mul_le_mul_left h2 hSpos
  have hc_hi : c ≤ 32 / 100 := by
    have h2 : -(1 / 100 : ℝ) ≤ -(19 / (192 * ((1000000 : ℝ) + 1 / 2) ^ 4)) +
        755 / (8064 * ((1000000 : ℝ) + 1 / 2) ^ 6) - 1 / (4 * (1000000 : ℝ) ^ 8) := by norm_num
    linarith only [hw_hi', h8_lo, h2]
  have hkR : (114 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hln2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have harg : Real.log (((2 ^ 512 + 1 : ℕ) : ℝ)) < (k : ℝ) * Real.pi - c := by
    have hle2 : ((2 ^ 512 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ 513 := by
      have hnat : 2 ^ 512 + 1 ≤ 2 ^ 513 := by
        rw [Nat.pow_succ]
        have : 1 ≤ 2 ^ 512 := Nat.one_le_pow 512 2 (by decide)
        omega
      exact_mod_cast hnat
    have hlog_le : Real.log (((2 ^ 512 + 1 : ℕ) : ℝ)) ≤ (513 : ℝ) * Real.log 2 := by
      have h := Real.log_le_log (by positivity) hle2
      rwa [Real.log_pow] at h
    have hkpi : 114 * 3.1415 < (k : ℝ) * Real.pi := by nlinarith only [hkR, hpi]
    linarith only [hlog_le, hkpi, hc_hi, hln2]
  have hexp : ((2 ^ 512 + 1 : ℕ) : ℝ) < Real.exp ((k : ℝ) * Real.pi - c) := by
    have h1 := Real.exp_lt_exp.mpr harg
    rwa [Real.exp_log (by positivity)] at h1
  have hle : 2 ^ 512 + 1 ≤ ⌊Real.exp ((k : ℝ) * Real.pi - c)⌋₊ := Nat.le_floor hexp.le
  omega

-- Section 4: Arithmetic invariants

lemma omega_eq_prod (n : ℕ) : omega n = ∏ j ∈ Icc 1 n, (1 + j ^ 2) := by
  induction n with
  | zero => simp [omega, A, B, gaussProd]
  | succ n ih =>
    have hp : gaussProd (n + 1) = gaussProd n * (⟨1, ((n + 1 : ℕ) : ℤ)⟩ : GaussianInt) := by
      unfold gaussProd; rw [prod_Icc_succ_top (by omega)]
    have hZ : (A (n + 1)) ^ 2 + (B (n + 1)) ^ 2 =
        (A n ^ 2 + B n ^ 2) * (1 + ((n + 1 : ℕ) : ℤ) ^ 2) := by
      simp only [A, B, hp, Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    have hN : omega (n + 1) = omega n * (1 + (n + 1) ^ 2) := by
      have hcast : ((omega (n + 1) : ℕ) : ℤ) = ((omega n * (1 + (n + 1) ^ 2) : ℕ) : ℤ) := by
        simp only [omega, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.natAbs_sq]
        exact hZ
      exact_mod_cast hcast
    rw [hN, ih, prod_Icc_succ_top (by omega)]

lemma omega_pos (n : ℕ) : 0 < omega n := by
  rw [omega_eq_prod]
  exact Finset.prod_pos fun j _ => by positivity

private lemma val_two_one_add_sq_nat (j : ℕ) :
    (1 + j ^ 2).factorization 2 = j % 2 := by
  have hne : 1 + j ^ 2 ≠ 0 := by positivity
  rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hodd : ¬ 2 ∣ (1 + (r + r) ^ 2) := by
      intro ⟨q, hq⟩
      have : 1 + (r + r) ^ 2 = 2 * (2 * r ^ 2) + 1 := by ring
      omega
    have hmod : (r + r) % 2 = 0 := by omega
    rw [hmod]
    exact Nat.factorization_eq_zero_of_not_dvd hodd
  · have hdiv : 2 ∣ 1 + (2 * r + 1) ^ 2 := by
      refine ⟨2 * r ^ 2 + 2 * r + 1, ?_⟩; ring
    have hndiv : ¬ 2 ^ 2 ∣ 1 + (2 * r + 1) ^ 2 := by
      intro ⟨q, hq⟩
      have : (1 + (2 * r + 1) ^ 2) % 4 = 2 := by
        have : 1 + (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 2 := by ring
        omega
      omega
    have hmod : (2 * r + 1) % 2 = 1 := by omega
    rw [hmod]
    have hge : 1 ≤ (1 + (2 * r + 1) ^ 2).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp (by simpa using hdiv)
    have hlt : (1 + (2 * r + 1) ^ 2).factorization 2 < 2 := by
      by_contra h
      exact hndiv ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr (by omega))
    omega

lemma val_two_omega (n : ℕ) : (omega n).factorization 2 = (n + 1) / 2 := by
  induction n with
  | zero => simp [omega, A, B, gaussProd]
  | succ n ih =>
    have h1 : omega (n + 1) = omega n * (1 + (n + 1) ^ 2) := by
      rw [omega_eq_prod, omega_eq_prod, prod_Icc_succ_top (by omega)]
    rw [h1, Nat.factorization_mul (omega_pos n).ne' (by positivity), Finsupp.add_apply, ih,
      val_two_one_add_sq_nat (n + 1)]
    omega

theorem val_two_A_and_m {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    (A n).natAbs.factorization 2 = (n + 1) / 4 ∧
    (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 := by
  have hom_eq : omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    have hcast : ((omega n : ℕ) : ℤ) = (((A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) : ℕ) : ℤ) := by
      simp only [omega, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.natAbs_sq, hm]
      ring
    exact_mod_cast hcast
  have hA_ne : (A n).natAbs ≠ 0 := by
    intro h0
    have hpos := omega_pos n
    rw [hom_eq, h0] at hpos
    simp at hpos
  have hv := val_two_omega n
  rw [hom_eq, Nat.factorization_mul (pow_ne_zero 2 hA_ne) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  have hm_val : (1 + m.natAbs ^ 2).factorization 2 = m.natAbs % 2 := val_two_one_add_sq_nat m.natAbs
  have hlt2 : (1 + m.natAbs ^ 2).factorization 2 < 2 := by omega
  constructor <;> omega

private lemma eval_gauss_zmod {p : ℕ} (n : ℕ) (r : ZMod p) (hr : r * r = -1) :
    (A n : ZMod p) + (B n : ZMod p) * r = ∏ j ∈ Icc 1 n, (1 + (j : ZMod p) * r) := by
  let φ : GaussianInt →+* ZMod p :=
    Zsqrtd.lift ⟨r, by simpa only [Int.cast_neg, Int.cast_one] using hr⟩
  change φ (gaussProd n) = _
  rw [gaussProd, map_prod]
  apply prod_congr rfl
  intro j _
  change ((1 : ℤ) : ZMod p) + ((j : ℤ) : ZMod p) * r = _
  simp

theorem A_smooth_split {n : ℕ} {m : ℤ} (hm : B n = A n * m) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ (A n).natAbs) :
    p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n) := by
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  right
  let _ : Fact p.Prime := ⟨hp⟩
  have hpA : (p : ℤ) ∣ A n := Int.natCast_dvd.mpr hdvd
  have hpB : (p : ℤ) ∣ B n := hm ▸ dvd_mul_of_dvd_left hpA m
  have hp_om : p ∣ omega n := by
    have h1 : (p : ℤ) ∣ A n ^ 2 + B n ^ 2 := dvd_add (dvd_pow hpA (by decide)) (dvd_pow hpB (by decide))
    have h2 : ((omega n : ℕ) : ℤ) = A n ^ 2 + B n ^ 2 := by
      simp only [omega, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
    exact_mod_cast (h2 ▸ h1)
  rw [omega_eq_prod] at hp_om
  obtain ⟨j0, _, hj0⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hp_om
  have hsq_ex : ∃ r : ZMod p, r ^ 2 = -1 := by
    refine ⟨(j0 : ZMod p), ?_⟩
    have h0 : ((1 + j0 ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (1 + j0 ^ 2) p).mpr hj0
    push_cast at h0
    linear_combination h0
  have hp_mod4 : p % 4 = 1 := by
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp (by
      obtain ⟨r, hr⟩ := hsq_ex; exact ⟨r, by rw [← sq]; exact hr.symm⟩)
    omega
  refine ⟨hp_mod4, ?_⟩
  obtain ⟨r, hr⟩ := hsq_ex
  have hrr : r * r = -1 := by simpa only [sq] using hr
  have hAz : (A n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpA
  have hBz : (B n : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpB
  have hprod1 : ∏ j ∈ Icc 1 n, (1 + (j : ZMod p) * r) = 0 := by
    rw [← eval_gauss_zmod n r hrr, hAz, hBz]; simp
  have hprod2 : ∏ j ∈ Icc 1 n, (1 + (j : ZMod p) * (-r)) = 0 := by
    rw [← eval_gauss_zmod n (-r) (by simpa only [neg_mul_neg] using hrr), hAz, hBz]; simp
  obtain ⟨a, ha, ha0⟩ := Finset.prod_eq_zero_iff.mp hprod1
  obtain ⟨b, hb, hb0⟩ := Finset.prod_eq_zero_iff.mp hprod2
  obtain ⟨ha1, han⟩ := mem_Icc.mp ha
  obtain ⟨hb1, hbn⟩ := mem_Icc.mp hb
  have hsum0 : ((a + b : ℕ) : ZMod p) = 0 := by
    have h1 : ((a : ZMod p) + (b : ZMod p)) * r = 0 := by
      have : (1 + (a : ZMod p) * r) - (1 + (b : ZMod p) * (-r)) = ((a : ZMod p) + (b : ZMod p)) * r := by ring
      rw [← this, ha0, hb0, sub_self]
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hrr
      have : (1 : ZMod p) = 0 := by linear_combination hrr
      exact one_ne_zero this
    rw [Nat.cast_add]
    exact (mul_eq_zero.mp h1).resolve_right hr0
  have hd_ab : p ∣ a + b := (ZMod.natCast_eq_zero_iff (a + b) p).mp hsum0
  have hle_ab : p ≤ a + b := Nat.le_of_dvd (by omega) hd_ab
  omega

private lemma nat_prod_primes_dvd (s : Finset ℕ) {m : ℕ}
    (hp : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp_s =>
        (Nat.coprime_primes ha_p (hp p (Finset.mem_insert_of_mem hp_s))).mpr (fun heq => ha (heq ▸ hp_s))
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s))
      (ih (fun p h => hp p (Finset.mem_insert_of_mem h)) (fun p h => hd p (Finset.mem_insert_of_mem h)))

theorem kernel_dvd_one_add_sq {n : ℕ} {m : ℤ} (hm : B n = A n * m) :
    (kernel n : ℤ) ∣ 1 + m ^ 2 := by
  have hom_eq : omega n = (A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) := by
    have hcast : ((omega n : ℕ) : ℤ) = (((A n).natAbs ^ 2 * (1 + m.natAbs ^ 2) : ℕ) : ℤ) := by
      simp only [omega, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one, Int.natAbs_sq, hm]
      ring
    exact_mod_cast hcast
  have hA_ne : (A n).natAbs ≠ 0 := by
    intro h0
    have hpos := omega_pos n
    rw [hom_eq, h0] at hpos
    simp at hpos
  have hker_nat : kernel n ∣ 1 + m.natAbs ^ 2 := by
    unfold kernel
    apply nat_prod_primes_dvd
    · intro p hp
      exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hpf, hodd⟩ := mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpf
      have hv : (omega n).factorization p = 2 * (A n).natAbs.factorization p + (1 + m.natAbs ^ 2).factorization p := by
        rw [hom_eq, Nat.factorization_mul (pow_ne_zero 2 hA_ne) (by positivity), Finsupp.add_apply,
          Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      have hv_pos : 0 < (1 + m.natAbs ^ 2).factorization p := by
        obtain ⟨t, ht⟩ := hodd
        omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization hpp (by positivity)).mpr hv_pos |> fun h => by
        simpa using h
  have hcast : ((kernel n : ℕ) : ℤ) ∣ ((1 + m.natAbs ^ 2 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hker_nat
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Int.natAbs_sq] using hcast

theorem inert_sqfree_congr {n q : ℕ} {m : ℤ} (hm : B n = A n * m)
    (_hq0 : 0 < q) (hsq : Squarefree q) (hinert : ∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) :
    (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q) := by
  have hdvd_q : (q : ℤ) ∣ A (n % q) * m - B (n % q) := by
    have hprod_eq : ∏ p ∈ q.primeFactors, p = q := Nat.prod_primeFactors_of_squarefree hsq
    have hnat : q ∣ (A (n % q) * m - B (n % q)).natAbs := by
      suffices h : (∏ p ∈ q.primeFactors, p) ∣ (A (n % q) * m - B (n % q)).natAbs by
        rwa [hprod_eq] at h
      apply nat_prod_primes_dvd
      · intro p hp
        exact Nat.prime_of_mem_primeFactors hp
      · intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
        have hp3 : p % 4 = 3 := hinert p hpp hpq
        let _ : Fact p.Prime := ⟨hpp⟩
        obtain ⟨hAp, hBp⟩ := ArctanCert.Periodic.inert_block hpp hp3
        obtain ⟨hAn, hBn⟩ := ArctanCert.Periodic.coordinates_mod hBp n
        obtain ⟨hAq, hBq⟩ := ArctanCert.Periodic.coordinates_mod hBp (n % q)
        have hmod_eq : (n % q) % p = n % p := Nat.mod_mod_of_dvd n hpq
        rw [hmod_eq] at hAq hBq
        have h2ne : (2 : ZMod p) ≠ 0 := by
          intro h0
          have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
          have := Nat.le_of_dvd (by decide) hd2
          omega
        have hpow_ne : (A p : ZMod p) ^ (n / p) ≠ 0 := by rw [hAp]; exact pow_ne_zero _ h2ne
        have hBnm : (B n : ZMod p) = (A n : ZMod p) * (m : ZMod p) := by
          simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod p)) hm
        have hrem_eq : (A (n % p) : ZMod p) * (m : ZMod p) = (B (n % p) : ZMod p) := by
          have h1 : (A p : ZMod p) ^ (n / p) * ((A (n % p) : ZMod p) * (m : ZMod p) - (B (n % p) : ZMod p)) = 0 := by
            linear_combination hBnm.symm - hAn * (m : ZMod p) + hBn
          have h2 := (mul_eq_zero.mp h1).resolve_left hpow_ne
          exact sub_eq_zero.mp h2
        have hz : ((A (n % q) * m - B (n % q) : ℤ) : ZMod p) = 0 := by
          push_cast
          rw [hAq, hBq]
          linear_combination (A p : ZMod p) ^ (n % q / p) * hrem_eq
        exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    exact Int.natCast_dvd.mpr hnat
  have hz : ((A (n % q) * m - B (n % q) : ℤ) : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd_q
  push_cast at hz
  exact sub_eq_zero.mp hz

private lemma split_eval_mod (n q : ℕ) (u : ℤ) (hr : (q : ℤ) ∣ 1 + u ^ 2) :
    (q : ℤ) ∣ (∏ j ∈ Icc 1 n, (1 + u * (j : ℤ))) ↔ (q : ℤ) ∣ A n + u * B n := by
  have hzero : 1 + (u : ZMod q) ^ 2 = 0 := by
    simpa only [Int.cast_add, Int.cast_one, Int.cast_pow] using
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hr
  let φ : GaussianInt →+* ZMod q := Zsqrtd.lift ⟨(u : ZMod q), by
    simp only [Int.cast_neg, Int.cast_one]
    linear_combination hzero⟩
  have eqn : ((A n + u * B n : ℤ) : ZMod q) = ((∏ j ∈ Icc 1 n, (1 + u * (j : ℤ)) : ℤ) : ZMod q) := by
    push_cast
    rw [mul_comm (u : ZMod q) (B n : ZMod q)]
    change φ (gaussProd n) = _
    rw [gaussProd, map_prod]
    apply Finset.prod_congr rfl
    intro j _
    change ((1 : ℤ) : ZMod q) + ((j : ℤ) : ZMod q) * (u : ZMod q) = _
    simp [mul_comm]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ q, ← ZMod.intCast_zmod_eq_zero_iff_dvd _ q, eqn]

theorem odd_prime_pow_dvd_A_iff {n p e : ℕ} {u m : ℤ} (hm : B n = A n * m)
    (hp : p.Prime) (hodd : p ≠ 2) (hroot : (p : ℤ) ^ e ∣ 1 + u ^ 2) :
    (p : ℤ) ^ e ∣ A n ↔
      ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)))) ∧
      ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))) := by
  have hroot_nat : ((p ^ e : ℕ) : ℤ) ∣ 1 + u ^ 2 := by simpa only [Nat.cast_pow] using hroot
  have hroot_neg : ((p ^ e : ℕ) : ℤ) ∣ 1 + (-u) ^ 2 := by simpa only [neg_sq] using hroot_nat
  have hsp1 := split_eval_mod n (p ^ e) u hroot_nat
  have hsp2 := split_eval_mod n (p ^ e) (-u) hroot_neg
  have hsub_prod : (∏ i ∈ Icc 1 n, (1 + (-u) * (i : ℤ))) = ∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hsub_prod] at hsp2
  simp only [Nat.cast_pow] at hsp1 hsp2
  constructor
  · intro hA
    have hB : (p : ℤ) ^ e ∣ B n := hm ▸ dvd_mul_of_dvd_left hA m
    exact ⟨hsp1.mpr (dvd_add hA (dvd_mul_of_dvd_right hB u)),
      hsp2.mpr (dvd_add hA (dvd_mul_of_dvd_right hB (-u)))⟩
  · rintro ⟨h1, h2⟩
    have ha1 : (p : ℤ) ^ e ∣ A n + u * B n := hsp1.mp h1
    have ha2 : (p : ℤ) ^ e ∣ A n + (-u) * B n := hsp2.mp h2
    have h2A : (p : ℤ) ^ e ∣ 2 * A n := by
      have hsum := dvd_add ha1 ha2
      have heq : (A n + u * B n) + (A n + (-u) * B n) = 2 * A n := by ring
      rwa [heq] at hsum
    have hcop_nat : Nat.Coprime (p ^ e) 2 :=
      ((hp.coprime_iff_not_dvd.mpr (by
        intro hd
        have := Nat.le_of_dvd (by decide) hd
        have := hp.two_le
        omega)).pow_left e)
    have hcop : IsCoprime ((p : ℤ) ^ e) 2 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcop_nat.isCoprime
    exact hcop.dvd_of_dvd_mul_left h2A

end ArctanR1H2R2H2Tail

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2_H2_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of the 28 even half-period crossings 29 <= k <= 56
(covering all odd indices in 2^128 < n <= 2^256). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 29 ≤ k → k ≤ 56 →
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let n := ⌊t⌋₊
    Odd n →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 →
    False

/-- Finite exclusion of the 57 even half-period crossings 57 <= k <= 113
(covering all odd indices in 2^256 < n <= 2^512). -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 57 ≤ k → k ≤ 113 →
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let n := ⌊t⌋₊
    Odd n →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3))| < 1 / (n : ℝ) ^ 5 →
    False

/-- Sharpened deep tail above 2^512 (114 <= k) with unique floor pinning,
septic-precision phase asymptotics, exact 2-adic valuations, 2n-smooth split-prime
characterization of A n, squarefree kernel divisibility, squarefree inert-modulus
quotient congruences, and exact odd prime-power divisibility criterion for A n. -/
def H3 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 114 ≤ k →
    let t := Real.exp ((k : ℝ) * Real.pi - c)
    let n := ⌊t⌋₊
    2 ^ 512 < n →
    Odd n →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    (A n).natAbs.factorization 2 = (n + 1) / 4 →
    (∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n)) →
    ∀ m : ℤ, 2 ^ (n / 8) ≤ m.natAbs → |m| ≤ 2 * (n.factorial : ℤ) →
      angleSum n - (k : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ)) →
      (kernel n : ℤ) ∣ 1 + m ^ 2 →
      (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2 →
      (∀ a p : ℕ, 1 ≤ a → a ≤ n → p.Prime → n + a < p → p ∣ 1 + a ^ 2 →
        (m : ZMod p) = (a : ZMod p)) →
      (∀ q : ℕ, 0 < q → Squarefree q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q)) →
      (∀ (p e : ℕ) (u : ℤ), p.Prime → p ≠ 2 → (p : ℤ) ^ e ∣ 1 + u ^ 2 →
        ((p : ℤ) ^ e ∣ A n ↔
          ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)))) ∧
          ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ)))))) →
      B n ≠ A n * m

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2.H2 := by
  intro mid1 mid2 deep n hn128 hinert S w m k hmb _ hsigned x hxl hxu hm
  dsimp only [x] at hxl hxu
  have hexp : 2 ^ (n / 8) ≤ m.natAbs := ArctanR1H2R2H2Tail.exp_slope_lower hn128 hm
  have hmbig : 4 ≤ |m| := by
    have h1 : 4 ≤ 2 ^ (n / 8) := by
      change 2 ^ 2 ≤ 2 ^ (n / 8)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : (4 : ℤ) ≤ (m.natAbs : ℤ) := by exact_mod_cast (h1.trans hexp)
    rwa [Int.natCast_natAbs] at h2
  obtain ⟨hang, hodd, hk29⟩ := ArctanR1H2R2H2Tail.exact_angle_and_parity hn128 hm hmbig hxl hxu
  let kN : ℕ := k.toNat
  have hkN_eq : (kN : ℤ) = k := by dsimp only [kN]; omega
  have hkN_R : (kN : ℝ) = (k : ℝ) := by exact_mod_cast hkN_eq
  have hseptic := ArctanR1H2R2H2Tail.phase_septic_pin hn128 hexp hang
  dsimp only at hseptic
  rw [← hkN_R] at hseptic
  have hn1000 : 1000 ≤ n := le_trans (by decide : 1000 ≤ 2 ^ 128) hn128.le
  have hfloor := ArctanR1H2R2H2Tail.floor_eq_of_septic hn1000 hseptic
  by_cases hk56 : kN ≤ 56
  · have hquintic := ArctanR1H2R2H2Tail.quintic_of_septic hn1000 hseptic
    apply mid1 kN (by omega) hk56
    · dsimp only; rwa [hfloor]
    · dsimp only; rwa [hfloor]
  by_cases hk113 : kN ≤ 113
  · have hquintic := ArctanR1H2R2H2Tail.quintic_of_septic hn1000 hseptic
    apply mid2 kN (by omega) hk113
    · dsimp only; rwa [hfloor]
    · dsimp only; rwa [hfloor]
  · have hk114 : 114 ≤ kN := by omega
    have hn512 := ArctanR1H2R2H2Tail.n_gt_two_pow_512 hk114
    dsimp only at hn512
    rw [hfloor] at hn512
    obtain ⟨hvA, hvm⟩ := ArctanR1H2R2H2Tail.val_two_A_and_m hm
    have hker := ArctanR1H2R2H2Tail.kernel_dvd_one_add_sq hm
    have hsmooth : ∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n) :=
      fun _ hp hd => ArctanR1H2R2H2Tail.A_smooth_split hm hp hd
    have hcongr : ∀ q : ℕ, 0 < q → Squarefree q → (∀ p : ℕ, p.Prime → p ∣ q → p % 4 = 3) →
        (A (n % q) : ZMod q) * (m : ZMod q) = (B (n % q) : ZMod q) :=
      fun _ hq0 hsq hi => ArctanR1H2R2H2Tail.inert_sqfree_congr hm hq0 hsq hi
    have hpp : ∀ (p e : ℕ) (u : ℤ), p.Prime → p ≠ 2 → (p : ℤ) ^ e ∣ 1 + u ^ 2 →
        ((p : ℤ) ^ e ∣ A n ↔
          ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 + u * (i : ℤ)))) ∧
          ((p : ℤ) ^ e ∣ (∏ i ∈ Icc 1 n, (1 - u * (i : ℤ))))) :=
      fun _ _ _ hp hodd hroot => ArctanR1H2R2H2Tail.odd_prime_pow_dvd_A_iff hm hp hodd hroot
    have hangN : angleSum n - (kN : ℝ) * Real.pi = Real.arctan (1 / (m : ℝ)) := by
      rwa [hkN_R]
    have hres := deep kN hk114
    dsimp only at hres
    rw [hfloor] at hres
    exact hres hn512 hodd hseptic hinert hvA hsmooth m hexp hmb hangN hker hvm hsigned hcongr hpp hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R2_H2_R1
