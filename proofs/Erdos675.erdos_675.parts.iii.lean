import FormalConjectures.ErdosProblems.«675»

open Asymptotics Filter Erdos675 Finset

namespace OMA.E675

private lemma card_mod (S : Finset ℕ) (d X : ℕ) (hd : 0 < d) (hX : ∀ s ∈ S, s ≤ X)
    (hS : ∀ s ∈ S, ∀ s' ∈ S, s ≡ s' [MOD d]) : (S.card : ℝ) ≤ (X : ℝ) / d + 1 := by
  have h1 : S.card ≤ X / d + 1 := by
    rw [← card_range (X / d + 1)]
    exact card_le_card_of_injOn (· / d)
      (fun s hs => by simp only [coe_range, Set.mem_Iio]; have := Nat.div_le_div_right (c := d) (hX s hs); omega)
      fun s hs s' hs' h => by
        have hm := hS s hs s' hs'; unfold Nat.ModEq at hm; dsimp only at h
        rw [← Nat.div_add_mod s d, ← Nat.div_add_mod s' d, h, hm]
  have h3 : (S.card : ℝ) ≤ ((X / d + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3; linarith [Nat.cast_div_le (α := ℝ) (m := X) (n := d)]

private lemma inv_sq_le (n K : ℕ) : ∑ m ∈ Ioc n K, (1 : ℝ) / ((m : ℝ) * m) ≤ 2 / (2 * (n : ℝ) + 1) := by
  rcases le_or_gt n K with h | h
  · have key : ∑ m ∈ Ioc n K, (1 : ℝ) / ((m : ℝ) * m) ≤ 2 / (2 * (n : ℝ) + 1) - 2 / (2 * (K : ℝ) + 1) := by
      induction K, h using Nat.le_induction with
      | base => simp
      | succ K hK ih =>
        rw [sum_Ioc_succ_top hK]
        have e : (1 : ℝ) / (((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ)) ≤ 2 / (2 * (K : ℝ) + 1) - 2 / (2 * ((K + 1 : ℕ) : ℝ) + 1) := by
          push_cast; rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) K]
        linarith
    linarith [show (0 : ℝ) ≤ 2 / (2 * (K : ℝ) + 1) by positivity]
  · rw [Ioc_eq_empty (by omega)]; simp only [sum_empty]; positivity

private lemma sq_dvd (n t p : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hR : 3 * Nat.sqrt n * (p * p) ≤ n)
    (ht : IsTranslation {m : ℕ | Squarefree m} n t) : p * p ∣ t := by
  by_contra hnd
  let d := p * p; have hd : 0 < d := by dsimp [d]; have := hp.two_le; positivity
  have htm : t % d ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have htm' := Nat.mod_lt t hd
  let b := d - t % d
  have hbt : d ∣ b + t := ⟨t / d + 1, by have := Nat.div_add_mod t d; dsimp [b]; rw [mul_add, mul_one]; omega⟩
  let R := Nat.sqrt n; have hR1 : 1 ≤ R := Nat.le_sqrt.2 (by simpa using hn)
  let J := 3 * R; let Qs := (Icc 2 R).filter fun q => q.Prime ∧ q ≠ p
  have hcov : range J ⊆ Qs.biUnion fun q => (range J).filter fun j => q * q ∣ b + d * j := fun j hj => by
    rw [mem_range] at hj
    have hjn : b + d * j ≤ n := by
      have : d * j + d ≤ d * J := by nlinarith
      have : d * J ≤ n := by dsimp [J, R, d]; nlinarith
      dsimp [b]; omega
    have hns : ¬ Squarefree (b + d * j + t) := fun hs =>
      Nat.squarefree_iff_prime_squarefree.1 hs p hp (by rw [show b + d * j + t = b + t + d * j by ring]; exact dvd_add hbt (dvd_mul_right _ _))
    have hns' : ¬ Squarefree (b + d * j) := fun h => hns ((ht.2 (b + d * j) (by dsimp [b]; omega) hjn).1 h)
    rw [Nat.squarefree_iff_prime_squarefree] at hns'; push Not at hns'; obtain ⟨q, hq, hqd⟩ := hns'
    refine mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_Icc.2 ⟨hq.two_le, Nat.le_sqrt.2 ((Nat.le_of_dvd (by dsimp [b]; omega) hqd).trans hjn)⟩, hq, ?_⟩,
      mem_filter.2 ⟨mem_range.2 hj, hqd⟩⟩
    rintro rfl
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt htm') ((Nat.dvd_add_right (dvd_mul_right (q * q) j)).1 (by rwa [add_comm] at hqd))
    dsimp [b, d] at *; omega
  have hcard : (J : ℝ) ≤ ∑ q ∈ Qs, ((J : ℝ) / ((q : ℝ) * q) + 1) := by
    have h1' : (J : ℝ) ≤ ∑ q ∈ Qs, (((range J).filter fun j => q * q ∣ b + d * j).card : ℝ) := by
      exact_mod_cast (by simpa using (card_le_card hcov).trans card_biUnion_le : J ≤ _)
    refine h1'.trans (sum_le_sum fun q hq => ?_)
    have ⟨_, hqp, hqne⟩ := mem_filter.1 hq; have hq2 := hqp.two_le
    have hcop : Nat.Coprime (q * q) d := by
      have c := (Nat.coprime_primes hqp hp).2 hqne; exact (c.mul_right c).mul_left (c.mul_right c)
    have h := card_mod ((range J).filter fun j => q * q ∣ b + d * j) (q * q) J (by positivity)
      (fun s hs => by have := mem_range.1 (mem_filter.1 hs).1; omega)
      fun s hs s' hs' => Nat.ModEq.cancel_left_of_coprime hcop <| Nat.ModEq.add_left_cancel' b <|
        (Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hs).2).trans (Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hs').2).symm
    push_cast at h; exact h
  rw [sum_add_distrib] at hcard
  have hsub : Qs ⊆ insert 2 (Ioc 2 R) := fun q hq => by rw [mem_filter, mem_Icc] at hq; rw [mem_insert, mem_Ioc]; omega
  have hsum1 : ∑ q ∈ Qs, (J : ℝ) / ((q : ℝ) * q) ≤ (J : ℝ) * (1 / 4 + 2 / 5) := by
    rw [show ∑ q ∈ Qs, (J : ℝ) / ((q : ℝ) * q) = (J : ℝ) * ∑ q ∈ Qs, 1 / ((q : ℝ) * q) by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ q ∈ Qs, 1 / ((q : ℝ) * q) ≤ ∑ q ∈ insert 2 (Ioc 2 R), 1 / ((q : ℝ) * q) := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 / 4 + ∑ q ∈ Ioc 2 R, 1 / ((q : ℝ) * q) := by rw [sum_insert (by simp)]; norm_num
      _ ≤ 1 / 4 + 2 / 5 := by have := inv_sq_le 2 R; norm_num at this ⊢; linarith
  have hsum2 : ∑ _ ∈ Qs, (1 : ℝ) ≤ R := by
    rw [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast ((card_filter_le (Icc 2 R) _).trans_eq (Nat.card_Icc 2 R)).trans (by omega : R + 1 - 2 ≤ R)
  have hJR : (J : ℝ) = 3 * R := by dsimp [J]; push_cast; ring
  have hR1' : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  rw [hJR] at hcard hsum1; linarith

private lemma exists_trans (n : ℕ) : ∃ t, IsTranslation {m : ℕ | Squarefree m} n t := by
  let P := (range (n + 1)).filter Nat.Prime; let M := ∏ q ∈ P, q * q
  have hMp : 0 < M := prod_pos fun q hq => by have := (mem_filter.1 hq).2.pos; positivity
  have hMd p (hp : p.Prime) (hpn : p ≤ n) : p * p ∣ M :=
    dvd_prod_of_mem (fun q => q * q) (mem_filter.2 ⟨mem_range.2 (by omega), hp⟩)
  have hMc p (hp : p.Prime) (hpn : n < p) : Nat.Coprime (p * p) M :=
    Nat.Coprime.prod_right fun q hq => by
      have ⟨hqr, hqp⟩ := mem_filter.1 hq; rw [mem_range] at hqr
      have c := (Nat.coprime_primes hp hqp).2 (by omega); exact (c.mul_right c).mul_left (c.mul_right c)
  let L := n * (2 * n + 1) * (M + n) + 1; let X := L * L; let Q := (M + n) * L
  have hL1 : 1 ≤ L := by dsimp [L]; omega
  have hQQ : n + M * X < Q * Q + 1 := by
    have h1 : (M + n) * (L * L) ≤ (M + n) * L * ((M + n) * L) := by
      calc (M + n) * (L * L) = 1 * ((M + n) * L * L) := by ring
        _ ≤ (M + n) * ((M + n) * L * L) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have h4 : n ≤ n * (L * L) := Nat.le_mul_of_pos_right _ (by positivity)
    dsimp [X, Q]; nlinarith
  let bad := (Icc 1 X).filter fun s => ∃ a ∈ Icc 1 n, Squarefree a ∧ ¬ Squarefree (a + M * s)
  let Ps := (Ioc n Q).filter Nat.Prime
  have hcov : bad ⊆ (Icc 1 n).biUnion fun a => Ps.biUnion fun p => (Icc 1 X).filter fun s => p * p ∣ a + M * s := fun s hs => by
    obtain ⟨hsX, a, ha, hsa, hns⟩ := mem_filter.1 hs
    rw [Nat.squarefree_iff_prime_squarefree] at hns; push Not at hns; obtain ⟨p, hp, hpd⟩ := hns
    refine mem_biUnion.2 ⟨a, ha, mem_biUnion.2 ⟨p, ?_, mem_filter.2 ⟨hsX, hpd⟩⟩⟩
    rw [mem_Icc] at ha hsX
    have hpn : n < p := by
      by_contra! h
      exact Nat.squarefree_iff_prime_squarefree.1 hsa p hp ((Nat.dvd_add_left (Dvd.dvd.mul_right (hMd p hp h) s)).1 hpd)
    refine mem_filter.2 ⟨mem_Ioc.2 ⟨hpn, ?_⟩, hp⟩
    by_contra! h
    have := Nat.le_of_dvd (by omega) hpd; have := Nat.mul_le_mul_left M hsX.2; have := Nat.mul_le_mul h h; nlinarith
  have hbc : (bad.card : ℝ) ≤ n * ((X : ℝ) * (2 / (2 * n + 1)) + Q) := by
    have h1' : (bad.card : ℝ) ≤ ∑ a ∈ Icc 1 n, ∑ p ∈ Ps, (((Icc 1 X).filter fun s => p * p ∣ a + M * s).card : ℝ) := by
      exact_mod_cast ((card_le_card hcov).trans card_biUnion_le).trans (sum_le_sum fun _ _ => card_biUnion_le)
    refine h1'.trans ?_
    rw [show (n : ℝ) * ((X : ℝ) * (2 / (2 * n + 1)) + Q) = ∑ _ ∈ Icc 1 n, ((X : ℝ) * (2 / (2 * n + 1)) + Q) by simp [mul_add]]
    refine sum_le_sum fun a _ => ?_
    have h4 : ∀ p ∈ Ps, (((Icc 1 X).filter fun s => p * p ∣ a + M * s).card : ℝ) ≤ (X : ℝ) * (1 / ((p : ℝ) * p)) + 1 := fun p hp => by
      obtain ⟨hpI, hpp⟩ := mem_filter.1 hp; have hp2 := hpp.two_le
      have h := card_mod ((Icc 1 X).filter fun s => p * p ∣ a + M * s) (p * p) X (by positivity)
        (fun s hs => by have := mem_Icc.1 (mem_filter.1 hs).1; omega)
        fun s hs s' hs' => Nat.ModEq.cancel_left_of_coprime (hMc p hpp (mem_Ioc.1 hpI).1) <| Nat.ModEq.add_left_cancel' a <|
          (Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hs).2).trans (Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hs').2).symm
      push_cast at h; linarith [show (X : ℝ) / ((p : ℝ) * p) = (X : ℝ) * (1 / ((p : ℝ) * p)) by ring]
    refine (sum_le_sum h4).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    have h5 : ∑ p ∈ Ps, 1 / ((p : ℝ) * p) ≤ 2 / (2 * n + 1) :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans (inv_sq_le n Q)
    have h6 : ∑ _ ∈ Ps, (1 : ℝ) ≤ Q := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast ((card_filter_le (Ioc n Q) _).trans_eq (Nat.card_Ioc n Q)).trans (Nat.sub_le _ _)
    linarith [mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) X)]
  have hlt : bad.card < (Icc 1 X).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hnQ : (n : ℝ) * Q * (2 * n + 1) < X := by
      exact_mod_cast (show n * Q * (2 * n + 1) < X by
        rw [show n * Q * (2 * n + 1) = (n * (2 * n + 1) * (M + n)) * L by dsimp [Q]; ring]
        exact Nat.mul_lt_mul_of_pos_right (by dsimp [L]; omega) hL1)
    have key : (n : ℝ) * ((X : ℝ) * (2 / (2 * n + 1)) + Q) < X := by
      rw [show (n : ℝ) * ((X : ℝ) * (2 / (2 * n + 1)) + Q) = (2 * n * X + n * Q * (2 * n + 1)) / (2 * n + 1) by field_simp,
        div_lt_iff₀ (by positivity)]
      linarith [show (X : ℝ) * (2 * n + 1) = 2 * n * X + X by ring]
    exact_mod_cast hbc.trans_lt key
  obtain ⟨s, hs, hsb⟩ := exists_mem_notMem_of_card_lt_card hlt
  rw [mem_Icc] at hs
  refine ⟨M * s, Nat.mul_pos hMp (by omega), fun a ha1 han => ⟨fun hsa => by_contra fun hns =>
    hsb (mem_filter.2 ⟨mem_Icc.2 hs, a, mem_Icc.2 ⟨ha1, han⟩, hsa, hns⟩), fun h => by_contra fun hsa => ?_⟩⟩
  simp only [Set.mem_setOf_eq, Nat.squarefree_iff_prime_squarefree] at hsa; push Not at hsa; obtain ⟨p, hp, hpd⟩ := hsa
  have hpn : p ≤ n := by have := Nat.le_of_dvd (by omega) hpd; nlinarith [hp.two_le]
  exact Nat.squarefree_iff_prime_squarefree.1 h p hp (dvd_add hpd (Dvd.dvd.mul_right (hMd p hp hpn) s))

end OMA.E675

open Asymptotics Filter Erdos675 Finset OMA.E675 in
theorem OMA.solution : type_of% @Erdos675.erdos_675.parts.iii := by
  refine ⟨1 / 8, by norm_num, eventually_atTop.2 ⟨30 ^ 16, fun n hn => ?_⟩⟩
  set t := minTranslation {m : ℕ | Squarefree m} n
  have ht : IsTranslation {m : ℕ | Squarefree m} n t := Nat.sInf_mem (exists_trans n)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set z := (n : ℝ) ^ (1 / 16 : ℝ); have hz0 : 0 ≤ z := by positivity
  have hz16 : z ^ 16 = n := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hz30 : 30 ≤ z := by
    by_contra! h; have h1 := pow_lt_pow_left₀ h hz0 (by norm_num : 16 ≠ 0)
    have h2 : ((30 ^ 16 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hc : (n : ℝ) ^ (1 / 8 : ℝ) = z ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hsqrt : Real.sqrt n = z ^ 8 := by rw [← hz16, show z ^ 16 = (z ^ 8) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  set y := ⌊z ^ 4 / 2⌋₊
  have hy1 : (y : ℝ) ≤ z ^ 4 / 2 := Nat.floor_le (by positivity)
  have hy2 : z ^ 4 / 2 - 1 < y := by linarith [Nat.lt_floor_add_one (z ^ 4 / 2)]
  have hz4 : (810000 : ℝ) ≤ z ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hz30 4]
  have hy0 : (1 : ℝ) ≤ y := by linarith
  have hprim : primorial y ∣ t := prod_primes_dvd _ (fun _ hp => (mem_filter.1 hp).2.prime) fun p hp => by
    obtain ⟨hpr, hpp⟩ := mem_filter.1 hp; rw [mem_range] at hpr
    have hcond : 3 * Nat.sqrt n * (p * p) ≤ n := by
      have h1 : ((Nat.sqrt n : ℕ) : ℝ) ≤ z ^ 8 := hsqrt ▸ Real.nat_sqrt_le_real_sqrt
      have h2 : ((p * p : ℕ) : ℝ) ≤ z ^ 8 / 4 := by
        have : (p : ℝ) ≤ y := by exact_mod_cast (by omega : p ≤ y)
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) p]
      exact_mod_cast (show ((3 * Nat.sqrt n * (p * p) : ℕ) : ℝ) ≤ n by rw [Nat.cast_mul, Nat.cast_mul, ← hz16]; push_cast at *; nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n), Nat.cast_nonneg (α := ℝ) (p * p)])
    exact (dvd_mul_right p p).trans (sq_dvd n t p (le_trans (by norm_num) hn) hpp hcond ht)
  have htheta : Chebyshev.theta y ≤ Real.log t := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    exact Real.log_le_log (by exact_mod_cast primorial_pos y) (by exact_mod_cast Nat.le_of_dvd ht.1 hprim)
  have hge := Chebyshev.theta_ge y
  have hlogz : Real.log z ≤ z := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < z)]
  have hlog1 : Real.log ((y : ℝ) + 1) ≤ 4 * z := by
    have h1 := Real.log_le_log (by positivity : 0 < (y : ℝ) + 1) (by linarith : (y : ℝ) + 1 ≤ z ^ 4)
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hlogy : Real.log (y : ℝ) ≤ 4 * z := by linarith [Real.log_le_log (by positivity : (0 : ℝ) < y) (show (y : ℝ) ≤ y + 1 by linarith)]
  have hsy : Real.sqrt (y : ℝ) ≤ z ^ 2 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have herr : 2 * Real.sqrt (y : ℝ) * Real.log y ≤ 2 * z ^ 2 * (4 * z) := by
    nlinarith [mul_le_mul hsy hlogy (Real.log_nonneg hy0) (by positivity)]
  have h1 := mul_le_mul_of_nonneg_right hy2.le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith : 0 ≤ z ^ 4 / 2 - 1)
  have h3 : z ^ 2 + 8 * z ^ 3 + 4 * z + 1 < (z ^ 4 / 2 - 1) * 0.6931471803 := by
    have hz3 : (27000 : ℝ) ≤ z ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hz30 3]
    nlinarith [pow_le_pow_left₀ (by norm_num) hz30 2]
  rw [hc]
  exact (Real.exp_lt_exp.2 (by linarith)).trans_eq (Real.exp_log (by exact_mod_cast ht.1))
