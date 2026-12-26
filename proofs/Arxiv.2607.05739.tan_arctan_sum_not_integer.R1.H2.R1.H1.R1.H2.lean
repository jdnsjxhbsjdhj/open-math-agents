import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of the exponential slope lower bound 2^(n/8) <= |m| for all n > 2^128
with B n = A n * m, following Cilleruelo's norm-valuation argument as formalized
in Arxiv.2607.05739.tan_arctan_sum_not_integer.R2. -/

namespace OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H2

open Arxiv.«2607.05739» Finset

private theorem root_eq_or_neg {p j : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hj : 0 < j)
    {x y : ZMod (p^j)} (hx : x^2 = -1) (hy : y^2 = -1) : x = y ∨ x = -y := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let _ : NeZero (p^j) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let red := ZMod.castHom (show p ∣ p^j by exact dvd_pow_self _ hj.ne') (ZMod p)
  have liftUnit (z : ZMod (p^j)) (hz : red z ≠ 0) : IsUnit z := by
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
    ((Icc 1 n).filter fun k => p^j ∣ k^2 + 1).card ≤ 2 * (n / p^j + 1) := by
  let q := p^j
  let S := (Icc 1 n).filter fun k => q ∣ k^2 + 1
  change S.card ≤ 2 * (n / q + 1)
  rcases S.eq_empty_or_nonempty with he | ⟨v, hv⟩
  · simp [he]
  have root {k : ℕ} (hk : k ∈ S) : (k : ZMod q)^2 = -1 := by
    have hd : q ∣ k^2 + 1 := (mem_filter.mp hk).2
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
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p ≤
      2 * n.factorial.factorization p + 2 * Nat.log p (n^2 + 1) := by
  let L := Nat.log p (n^2 + 1)
  let J := Ico 1 (L + 1)
  have hn : n ≤ n^2 + 1 := by nlinarith [Nat.le_mul_self n]
  have hlog : Nat.log p n < L + 1 := Nat.lt_succ_of_le (Nat.log_mono_right hn)
  have hk (k : ℕ) (h : k ∈ Icc 1 n) :
      (k^2 + 1).factorization p = ∑ j ∈ J, (if p^j ∣ k^2 + 1 then 1 else 0) := by
    have hle : k^2 + 1 ≤ n^2 + 1 := Nat.add_le_add_right (Nat.pow_le_pow_left (mem_Icc.mp h).2 _) _
    have hlt : k^2 + 1 < p^(L + 1) := hle.trans_lt (Nat.lt_pow_of_log_lt hp.one_lt (by dsimp [L]; omega))
    rw [Nat.factorization_eq_card_pow_dvd_of_lt hp (by omega) hlt]
    simp [J, sum_boole]
  calc
    _ = ∑ k ∈ Icc 1 n, (k^2 + 1).factorization p := Nat.factorization_prod_apply (fun k _ => Nat.succ_ne_zero (k^2))
    _ = ∑ k ∈ Icc 1 n, ∑ j ∈ J, if p^j ∣ k^2 + 1 then 1 else 0 := sum_congr rfl hk
    _ = ∑ j ∈ J, ((Icc 1 n).filter fun k => p^j ∣ k^2 + 1).card := by rw [sum_comm]; simp [sum_boole]
    _ ≤ ∑ j ∈ J, 2 * (n / p^j + 1) := sum_le_sum fun j hj => power_count hp hodd (mem_Ico.mp hj).1 n
    _ = _ := by
      rw [Nat.factorization_factorial hp hlog]
      simp [J, L, Nat.mul_add, sum_add_distrib, mul_sum]
      exact Nat.mul_comm _ _

private lemma valuation_at_two (k : ℕ) : (k^2 + 1).factorization 2 = k % 2 := by
  by_cases he : k % 2 = 0
  · rw [he]
    apply Nat.factorization_eq_zero_of_not_dvd
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    rw [show (2 * m)^2 + 1 = 2 * (2 * m * m) + 1 by ring]
    omega
  · have ho : k % 2 = 1 := by omega
    rw [ho]
    obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    let u := 2 * (m * m + m) + 1
    have hprod : (2 * m + 1)^2 + 1 = 2 * u := by dsimp [u]; ring
    have hodd : ¬2 ∣ u := by dsimp [u]; omega
    have hu : u ≠ 0 := by dsimp [u]; omega
    rw [hprod, Nat.factorization_mul (by decide : 2 ≠ 0) hu, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hodd, Nat.add_zero]
    exact Nat.prime_two.factorization_self

private theorem product_two (n : ℕ) :
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization 2 = (n + 1) / 2 := by
  rw [Nat.factorization_prod_apply (fun k _ => Nat.succ_ne_zero (k^2))]
  simp_rw [valuation_at_two]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    omega

private theorem product_two_le {n : ℕ} (hn : 2 ≤ n) :
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization 2 ≤ 2 * n.factorial.factorization 2 := by
  rw [product_two]
  let L := Nat.log 2 n + 2
  have hb : Nat.log 2 n < L := by dsimp [L]; omega
  have hm : 1 ∈ Ico 1 L := mem_Ico.mpr ⟨le_rfl, by dsimp [L]; omega⟩
  have h1 := single_le_sum (f := fun j : ℕ => n / 2^j) (fun _ _ => Nat.zero_le _) hm
  rw [pow_one, ← Nat.factorization_factorial Nat.prime_two hb] at h1
  omega

private theorem product_bound_all (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p ≤
      2 * n.factorial.factorization p + 2 * Nat.log p (n^2 + 1) := by
  by_cases h : p = 2
  · subst p
    by_cases hn : 2 ≤ n
    · exact (product_two_le hn).trans (Nat.le_add_right _ _)
    · rw [product_two]
      interval_cases n <;> norm_num [Nat.log]
  · exact product_bound n hp h

private lemma product_norm (n : ℕ) : (∏ k ∈ Icc 1 n, (k^2 + 1)) = (A n).natAbs^2 + (B n).natAbs^2 := by
  have eqn : ((∏ k ∈ Icc 1 n, (k^2 + 1) : ℕ) : ℤ) = (gaussProd n).norm := by
    let φ : GaussianInt →* ℤ := Zsqrtd.normMonoidHom
    change _ = φ (gaussProd n)
    rw [gaussProd, map_prod, Nat.cast_prod]
    apply prod_congr rfl
    intro k _
    change ((k^2 + 1 : ℕ) : ℤ) = 1 * 1 - (-1) * (k : ℤ) * k
    push_cast; ring
  calc
    _ = (gaussProd n).norm.natAbs := congrArg Int.natAbs eqn
    _ = _ := by simpa only [A, B, pow_two] using GaussianInt.natAbs_norm_eq (gaussProd n)

private lemma factorial_sq_le_product (n : ℕ) : n.factorial^2 ≤ ∏ k ∈ Icc 1 n, (k^2 + 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.factorial_succ, mul_pow, mul_comm ((n + 1)^2), prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    exact Nat.mul_le_mul ih (Nat.le_succ _)

private lemma root_of_divisor {p j : ℕ} (h : p ∣ j^2 + 1) : (j : ZMod p)^2 = -1 := by
  have hz : (j : ZMod p)^2 + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] using (ZMod.natCast_eq_zero_iff (j^2 + 1) p).mpr h
  exact eq_neg_of_add_eq_zero_left hz

private lemma inert_order_zero (n : ℕ) {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 3) :
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Nat.factorization_eq_zero_of_not_dvd
  apply hp.prime.not_dvd_finsetProd
  intro k _ hk
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one (root_of_divisor hk) hmod

private lemma large_order_le_one (n : ℕ) {p : ℕ} (hp : p.Prime) (hbig : 2 * n < p) :
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p ≤ 1 := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_prod_apply (fun k _ => by positivity)]
  by_cases hit : ∃ k ∈ Icc 1 n, p ∣ k^2 + 1
  · obtain ⟨k, hk, hpk⟩ := hit
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    have unique (j : ℕ) (hj : j ∈ Icc 1 n) (hpj : p ∣ j^2 + 1) : j = k := by
      obtain ⟨hj1, hjn⟩ := mem_Icc.mp hj
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((root_of_divisor hpj).trans (root_of_divisor hpk).symm) with eq | neg
      · simpa only [ZMod.val_natCast_of_lt (by omega : j < p), ZMod.val_natCast_of_lt (by omega : k < p)]
          using congrArg ZMod.val eq
      · have hz : ((j + k : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, neg, neg_add_cancel]
        exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega : 0 < j + k) (by omega : j + k < p))
          ((ZMod.natCast_eq_zero_iff (j + k) p).mp hz))
    rw [sum_eq_single k]
    · have hlt : k^2 + 1 < p^2 := by
        have h := Nat.pow_le_pow_left (by omega : k + 1 ≤ p) 2
        nlinarith only [h, hk1]
      by_contra! hv
      exact Nat.not_dvd_of_pos_of_lt (by positivity) hlt
        ((hp.pow_dvd_iff_le_factorization (by positivity : k^2 + 1 ≠ 0)).mpr (by omega : 2 ≤ (k^2 + 1).factorization p))
    · intro j hj hne
      exact Nat.factorization_eq_zero_of_not_dvd fun hpj => hne (unique j hj hpj)
    · exact fun h => (h hk).elim
  · have h : (∑ k ∈ Icc 1 n, (k^2 + 1).factorization p) = 0 := by
      apply sum_eq_zero
      intro k hk
      exact Nat.factorization_eq_zero_of_not_dvd fun h => hit ⟨k, hk, h⟩
    rw [h]; decide

private lemma large_prime_square_factor {n p b W : ℕ} (hp : p.Prime) (hbig : 2 * n < p)
    (hdiv : p ∣ (∏ k ∈ Icc 1 n, (k^2 + 1))) (hPW : (∏ k ∈ Icc 1 n, (k^2 + 1)) = b^2 * W) :
    (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p = 1 ∧ p ∣ W := by
  let P := ∏ k ∈ Icc 1 n, (k^2 + 1)
  have hpos : 0 < P := prod_pos fun _ _ => by positivity
  refine ⟨le_antisymm (large_order_le_one n hp hbig) ((hp.dvd_iff_one_le_factorization hpos.ne').mp hdiv), ?_⟩
  have hn : ¬p ∣ b^2 := by
    intro hh
    have htwo := (hp.pow_dvd_iff_le_factorization hpos.ne').mp
      (hPW ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hh) 2) W)
    have hone : P.factorization p ≤ 1 := large_order_le_one n hp hbig
    omega
  exact (hp.dvd_mul.mp (hPW ▸ hdiv)).resolve_left hn

private lemma aggregate_square_bound {n I E b W : ℕ} (hn : 1 ≤ n) (hI : 0 < I) (hE : 0 < E)
    (hIfact : I ∣ n.factorial) (hIsupp : ∀ p : ℕ, p.Prime → p ∣ I → p % 4 = 3)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2 * n → (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p ≤
      2 * n.factorial.factorization p + 2 * E.factorization p)
    (hW : 0 < W) (hPW : (∏ k ∈ Icc 1 n, (k^2 + 1)) = b^2 * W) :
    I^2 ≤ E^2 * W := by
  let P := ∏ k ∈ Icc 1 n, (k^2 + 1)
  have hF : 0 < n.factorial := lt_of_lt_of_le (by omega : 0 < n) (Nat.self_le_factorial n)
  have hP : 0 < P := prod_pos fun _ _ => by positivity
  have mul_val (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (p : ℕ) :
      (x * y).factorization p = x.factorization p + y.factorization p := by rw [Nat.factorization_mul hx.ne' hy.ne']; rfl
  have sq_val (x p : ℕ) : (x^2).factorization p = 2 * x.factorization p := by
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  have divides : P * I^2 ∣ n.factorial^2 * E^2 * W := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
    intro p hp
    rw [mul_val _ _ hP (by positivity), mul_val _ _ (by positivity) hW,
      mul_val _ _ (by positivity : 0 < n.factorial^2) (by positivity : 0 < E^2)]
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
  apply Nat.le_of_mul_le_mul_left (c := n.factorial^2) _ (by positivity)
  have hl := (Nat.mul_le_mul_right (I^2) (factorial_sq_le_product n)).trans (Nat.le_of_dvd (by positivity) divides)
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

private lemma inert_factorial (n : ℕ) (hn : 2^64 ≤ n) :
    let J := (range 50001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
    let I := ∏ p ∈ J, p^((n / 1048576) * (1048576 / p))
    0 < I ∧ I ∣ n.factorial ∧
      (∀ p : ℕ, p.Prime → p ∣ I → p ≤ 50000 ∧ p % 4 = 3) ∧
      2^(25 * n / 4) ≤ I := by
  let J : Finset ℕ := (range 50001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
  have mem_J {p : ℕ} : p ∈ J ↔ p ≤ 50000 ∧ p.Prime ∧ p % 4 = 3 := by
    change p ∈ (range (50000 + 1)).filter (fun q : ℕ => q.Prime ∧ q % 4 = 3) ↔ _
    rw [mem_filter, mem_range, Nat.lt_succ_iff]
  let exponent (n p : ℕ) := (n / 1048576) * (1048576 / p)
  let I (n : ℕ) := ∏ p ∈ J, p^(exponent n p)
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
        (single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _) h1)
    · exact Nat.zero_le _
  have prime_dvd_I {n p : ℕ} (hp : p.Prime) (hd : p ∣ I n) : p ∈ J := by
    by_contra hnj
    have h := hp.factorization_pos_of_dvd (I_pos n).ne' hd
    rw [factorization_I, if_neg hnj] at h
    exact (Nat.lt_irrefl 0) h
  have block_lower (n : ℕ) : 2^((n / 1048576) * 6590000) ≤ I n := by
    calc
      _ ≤ 2^((n / 1048576) * 6591956) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by decide))
      _ = ∏ p ∈ J, (2^p.log2)^(exponent n p) := by
        rw [← weight_exact, mul_sum, ← prod_pow_eq_pow_sum]
        apply prod_congr rfl
        intro p _
        rw [← pow_mul]
        apply congrArg (fun e : ℕ => 2^e)
        dsimp only [exponent]; ring
      _ ≤ I n := by
        apply prod_le_prod'
        intro p hp
        apply Nat.pow_le_pow_left
        exact (Nat.le_log2 (mem_J.mp hp).2.1.ne_zero).mp le_rfl
  have exponent_bound : 25 * n ≤ 4 * ((n / 1048576) * 6590000) := by
    norm_num at hn; omega
  have dyadic_lower : 2^(25 * n / 4) ≤ I n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans (block_lower n)
  refine ⟨I_pos n, I_dvd_factorial n, ?_, dyadic_lower⟩
  intro p hp hd
  obtain ⟨hlo, _, hmod⟩ := mem_J.mp (prime_dvd_I hp hd)
  exact ⟨hlo, hmod⟩

private lemma sqrt_log_budget {n : ℕ} (hn : 2^64 ≤ n) : 256 * n.sqrt * (2 * n.log2 + 3) ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hlog : 64 ≤ n.log2 := (Nat.le_log2 hn0).mpr hn
  have dyadic (k : ℕ) (hk : 64 ≤ k) : (256 * (2 * k + 3))^2 ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      calc
        (256 * (2 * (k + 1) + 3))^2 ≤ (256 * (2 * k + 3))^2 * 2 := by
          nlinarith only [hk, Nat.zero_le (k * k)]
        _ ≤ 2^k * 2 := Nat.mul_le_mul_right _ ih
  have pow_le : 2^n.log2 ≤ n := (Nat.le_log2 hn0).mp le_rfl
  have root : 256 * (2 * n.log2 + 3) ≤ n.sqrt :=
    Nat.le_sqrt.mpr (by simpa only [pow_two] using (dyadic n.log2 hlog).trans pow_le)
  calc
    256 * n.sqrt * (2 * n.log2 + 3) = (256 * (2 * n.log2 + 3)) * n.sqrt := by ring
    _ ≤ n.sqrt * n.sqrt := Nat.mul_le_mul_right _ root
    _ ≤ n := Nat.sqrt_le _

private lemma quadratic_dyadic {n : ℕ} (hn : 2^64 ≤ n) : n^2 + 1 ≤ 2^(2 * n.log2 + 3) := by
  have h : n < 2^(n.log2 + 1) := (Nat.log2_lt (by omega : n ≠ 0)).mp (by omega)
  have hh := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < n)
  have hsq : n * n < 2^(n.log2 + 1) * 2^(n.log2 + 1) := hh.trans_le (Nat.mul_le_mul_right _ h.le)
  have expand : 2^(2 * n.log2 + 3) = 2^(n.log2 + 1) * 2^(n.log2 + 1) * 2 := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [expand, pow_two]; omega

private lemma prime_weight {n p : ℕ} (hn : 2^64 ≤ n) (hp : p.Prime) :
    p^(Nat.log p (n^2 + 1)) ≤ p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1) *
      (if p ≤ n.sqrt then n^2 + 1 else 1) := by
  have hn0 : 0 < n := by omega
  have hbase : n^2 + 1 < (n + 1)^2 := by nlinarith
  have pow_le (j : ℕ) (hh : n^2 + 1 < p^(j + 1)) : p^(Nat.log p (n^2 + 1)) ≤ p^j :=
    Nat.pow_le_pow_right hp.pos (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by positivity) hh))
  by_cases hs : p ≤ n.sqrt
  · rw [if_pos hs]
    apply (Nat.pow_log_le_self p (by positivity : n^2 + 1 ≠ 0)).trans
    have ht : 1 ≤ p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1) := by
      have hpos := hp.pos
      change 0 < p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1)
      split <;> split <;> positivity
    simpa only [one_mul] using Nat.mul_le_mul_right (n^2 + 1) ht
  rw [if_neg hs, mul_one]
  have hs' : n < p^2 := Nat.sqrt_lt'.mp (Nat.lt_of_not_ge hs)
  by_cases hm : p ≤ n / 256
  · have hl : p ≤ n := hm.trans (Nat.div_le_self _ _)
    rw [if_pos hl, if_pos hm]
    have h4 : n^2 + 1 < p^4 := calc
      _ < (n + 1)^2 := hbase
      _ ≤ (p^2)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
    simpa only [pow_succ, pow_zero, one_mul] using pow_le 3 h4
  rw [if_neg hm, mul_one]
  by_cases hl : p ≤ n
  · rw [if_pos hl]
    have hpn : n < 256 * p := by omega
    have hsize : 65536 ≤ p := by omega
    have h3 : n^2 + 1 < p^3 := calc
      _ < (n + 1)^2 := hbase
      _ ≤ (256 * p)^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ p^3 := by nlinarith only [Nat.mul_le_mul_right (p * p) hsize]
    simpa only [pow_two] using pow_le 2 h3
  · rw [if_neg hl, mul_one]
    have hh : n^2 + 1 < p^2 := hbase.trans_le (Nat.pow_le_pow_left (by omega) _)
    simpa only [pow_one] using pow_le 1 hh

private lemma product_le_primorial (n : ℕ) (hn : 2^64 ≤ n) :
    (∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p^(Nat.log p (n^2 + 1))) ≤
      primorial (2 * n) * primorial n * primorial (n / 256) * (n^2 + 1)^n.sqrt := by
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
  have small : (∏ p ∈ P (2 * n), if p ≤ n.sqrt then n^2 + 1 else 1) ≤ (n^2 + 1)^n.sqrt := by
    have hcard : (P n.sqrt).card ≤ n.sqrt := by
      have h := card_le_card (filter_subset Nat.Prime (Icc 1 n.sqrt))
      simpa only [P, Nat.card_Icc, Nat.add_sub_cancel] using h
    rw [← prod_filter, cut n.sqrt (by have := Nat.sqrt_le_self n; omega), prod_const]
    exact Nat.pow_le_pow_right (by positivity) hcard
  change (∏ p ∈ P (2 * n), p^(Nat.log p (n^2 + 1))) ≤ _
  calc
    _ ≤ ∏ p ∈ P (2 * n), p * (if p ≤ n then p else 1) * (if p ≤ n / 256 then p else 1) *
        (if p ≤ n.sqrt then n^2 + 1 else 1) := prod_le_prod' fun p hp => prime_weight hn (mem_filter.mp hp).2
    _ ≤ _ := by
      simp only [prod_mul_distrib, base, piece n (by omega), piece (n / 256) (by omega)]
      exact Nat.mul_le_mul_left _ small

private lemma error_product (n : ℕ) (hn : 2^64 ≤ n) :
    let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p^(Nat.log p (n^2 + 1))
    0 < E ∧ (∀ p : ℕ, p.Prime → p ≤ 2 * n → p^(Nat.log p (n^2 + 1)) ∣ E) ∧ E ≤ 2^(49 * n / 8) := by
  let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p^(Nat.log p (n^2 + 1))
  change 0 < E ∧ (∀ p : ℕ, p.Prime → p ≤ 2 * n → p^(Nat.log p (n^2 + 1)) ∣ E) ∧ E ≤ 2^(49 * n / 8)
  refine ⟨?_, ?_, ?_⟩
  · exact prod_pos (fun _ hp => pow_pos (mem_filter.mp hp).2.pos _)
  · intro p hp hle
    exact dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩)
  · have hsmall := sqrt_log_budget hn
    have hpow := quadratic_dyadic hn
    let L := 2 * n.log2 + 3
    have he : 256 * (L * n.sqrt) ≤ n := by simpa only [L, mul_assoc, mul_comm, mul_left_comm] using hsmall
    calc
      _ ≤ primorial (2 * n) * primorial n * primorial (n / 256) * (n^2 + 1)^n.sqrt := product_le_primorial n hn
      _ ≤ 4^(2 * n) * 4^n * 4^(n / 256) * (2^L)^n.sqrt := by
        gcongr <;> apply primorial_le_four_pow
      _ = 2^(4 * n + 2 * n + 2 * (n / 256) + L * n.sqrt) := by
        rw [show (4 : ℕ) = 2^2 by decide]
        simp only [← pow_mul, ← pow_add]
        congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem solve_H2 : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n hgt128 m hm
  have hn : 2^64 ≤ n := by omega
  let J := (range 50001).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3)
  let I := ∏ p ∈ J, p^((n / 1048576) * (1048576 / p))
  let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p^(Nat.log p (n^2 + 1))
  obtain ⟨hI, hIfact, hIsupp, lower⟩ := inert_factorial n hn
  obtain ⟨hE, powers, upper⟩ := error_product n hn
  change 0 < I at hI
  change 0 < E at hE
  change 2^(25 * n / 4) ≤ I at lower
  change E ≤ 2^(49 * n / 8) at upper
  have ord (p : ℕ) (hp : p.Prime) (hle : p ≤ 2 * n) :
      (∏ k ∈ Icc 1 n, (k^2 + 1)).factorization p ≤
        2 * n.factorial.factorization p + 2 * E.factorization p := by
    have he := (hp.pow_dvd_iff_le_factorization hE.ne').mp (powers p hp hle)
    exact (product_bound_all n hp).trans (by omega)
  have hPW : (∏ k ∈ Icc 1 n, (k^2 + 1)) = (A n).natAbs^2 * (1 + m.natAbs^2) := by
    rw [product_norm, hm, Int.natAbs_mul]; ring
  have aggregate : I^2 ≤ E^2 * (1 + m.natAbs^2) :=
    aggregate_square_bound (n := n) (I := I) (E := E) (b := (A n).natAbs) (W := 1 + m.natAbs^2)
      (by omega) hI hE hIfact (fun p hp hd => (hIsupp p hp hd).2) ord (by omega) hPW
  let L : ℕ := 2^(n / 8)
  have gain : E * L ≤ I := calc
    E * L ≤ 2^(49 * n / 8) * L := Nat.mul_le_mul_right _ upper
    _ = 2^(49 * n / 8 + n / 8) := (pow_add _ _ _).symm
    _ ≤ 2^(25 * n / 4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ I := lower
  have scaled : E^2 * L^2 ≤ E^2 * (1 + m.natAbs^2) := calc
    _ = (E * L)^2 := (mul_pow E L 2).symm
    _ ≤ I^2 := Nat.pow_le_pow_left gain _
    _ ≤ _ := aggregate
  have small : L^2 ≤ 1 + m.natAbs^2 := Nat.le_of_mul_le_mul_left scaled (pow_pos hE 2)
  have two : 2 ≤ L := by
    change 2^1 ≤ 2^(n / 8)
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

end OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Arxiv_2607_05739_tan_arctan_sum_not_integer_R1_H2_R1_H1_R1_H2.solve_H2
