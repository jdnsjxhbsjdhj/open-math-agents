import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma mul_sub_one_sigma_prime_pow (p k : ℕ) (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ k) = p ^ (k + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [Nat.reduceAdd, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hp1 : 1 ≤ p := hp.one_le
    have hpk : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk2 : 1 ≤ p ^ (k + 2) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpk, hpk2]
    ring

private lemma sigma_prime_pow_val (p k v : ℕ) (hp : p.Prime)
    (hv : (p - 1) * v = p ^ (k + 1) - 1) : sigma 1 (p ^ k) = v := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  exact Nat.eq_of_mul_eq_mul_left hpos ((mul_sub_one_sigma_prime_pow p k hp).trans hv.symm)

private lemma sigma_prime_pow_mul_sub_le (p k : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ k) * (p - 1) ≤ p * p ^ k := by
  rw [mul_comm, mul_sub_one_sigma_prime_pow p k hp, pow_succ']
  exact Nat.sub_le _ _

private lemma sigma_prime_pow_mono (p a b : ℕ) (hp : p.Prime) (hab : a ≤ b) :
    sigma 1 (p ^ a) * p ^ b ≤ sigma 1 (p ^ b) * p ^ a := by
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ hpos
  have ha : (p - 1) * sigma 1 (p ^ a) = p ^ (a + 1) - 1 := mul_sub_one_sigma_prime_pow p a hp
  have hb : (p - 1) * sigma 1 (p ^ b) = p ^ (b + 1) - 1 := mul_sub_one_sigma_prime_pow p b hp
  rw [← mul_assoc, ha, ← mul_assoc, hb]
  have hpow_le : p ^ a ≤ p ^ b := Nat.pow_le_pow_right hp.pos hab
  have h1a : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h1b : 1 ≤ p ^ (b + 1) := Nat.one_le_pow _ _ hp.pos
  zify [h1a, h1b]
  have hpow_le_z : (p : ℤ) ^ a ≤ (p : ℤ) ^ b := by exact_mod_cast hpow_le
  have hring : (p : ℤ) ^ (a + 1) * (p : ℤ) ^ b = (p : ℤ) ^ (b + 1) * (p : ℤ) ^ a := by ring
  nlinarith

private lemma quad_ratio_mono {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ b ^ 2 * (a ^ 2 + a + 1) := by
  have a1 : b * a ^ 2 ≤ b ^ 2 * a := by
    calc b * a ^ 2 = (b * a) * a := by ring
      _ ≤ (b * b) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left b hab)
      _ = b ^ 2 * a := by ring
  have a2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  linarith only [a1, a2]

private lemma ub_gen_factor (p e : ℕ) (hp : p.Prime) :
    sigma 1 (p ^ (2 * e)) * (p - 1) ≤ p * p ^ (2 * e) :=
  sigma_prime_pow_mul_sub_le p (2 * e) hp

private lemma ub_eq1_factor {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    sigma 1 (p ^ (2 * e)) * p ^ 2 ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  rw [he, mul_one]
  have hsig : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    apply sigma_prime_pow_val p 2 (p ^ 2 + p + 1) hp
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hp3]; ring
  rw [hsig]

private lemma lb_ge1_factor {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have hsig : sigma 1 (p ^ 2) = p ^ 2 + p + 1 := by
    apply sigma_prime_pow_val p 2 (p ^ 2 + p + 1) hp
    have hp1 : 1 ≤ p := hp.one_le
    have hp3 : 1 ≤ p ^ 3 := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hp3]; ring
  have hm := sigma_prime_pow_mono p 2 (2 * e) hp (by omega)
  rw [hsig] at hm
  simpa [mul_comm] using hm

private lemma lb_ge2_factor {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have hsig : sigma 1 (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    apply sigma_prime_pow_val p 4 (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) hp
    have hp1 : 1 ≤ p := hp.one_le
    have hp5 : 1 ≤ p ^ 5 := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hp5]; ring
  have hm := sigma_prime_pow_mono p 4 (2 * e) hp (by omega)
  rw [hsig] at hm
  simpa [mul_comm] using hm

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {U0 M0 B0 S0 num den B1 S1 : ℕ}
    (h0 : S0 * M0 ≤ U0 * B0) (h1 : S1 * den ≤ num * B1) :
    (S0 * S1) * (M0 * den) ≤ (U0 * num) * (B0 * B1) := by
  calc (S0 * S1) * (M0 * den) = (S0 * M0) * (S1 * den) := by ring
    _ ≤ (U0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (U0 * num) * (B0 * B1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hL : N * m ^ 2 ≤ D * sigma 1 (m ^ 2)) (hND : 27 * D ≤ 26 * N) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have hlt : 26 * sigma 1 (m ^ 2) < 27 * m ^ 2 := by
    zify [h27m] at h27 ⊢; linarith only [h27]
  have h1 : 26 * N * m ^ 2 ≤ D * (26 * sigma 1 (m ^ 2)) := by linarith only [hL]
  have h2 : D * (26 * sigma 1 (m ^ 2)) < D * (27 * m ^ 2) := Nat.mul_lt_mul_of_pos_left hlt hD
  have h3 : 27 * D * m ^ 2 ≤ 26 * N * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  linarith only [h1, h2, h3]

private lemma elim_upper27 {m N D : ℕ}
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : sigma 1 (m ^ 2) * D ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  have h27m : 1 ≤ 27 * m ^ 2 := Nat.mul_pos (by norm_num) hm1
  have h27 : 26 * sigma 1 (m ^ 2) = 27 * m ^ 2 - 1 := by
    zify [hm1, hsig_ge, h27m] at heq ⊢; linarith only [heq]
  have h1 : D * (26 * sigma 1 (m ^ 2)) ≤ 26 * N * m ^ 2 := by linarith only [hU]
  have h2 : 26 * N * m ^ 2 + m ^ 2 ≤ 27 * D * m ^ 2 := by
    calc 26 * N * m ^ 2 + m ^ 2 = (26 * N + 1) * m ^ 2 := by ring
      _ ≤ 27 * D * m ^ 2 := Nat.mul_le_mul_right (m ^ 2) hND
  have h3 : D * (26 * sigma 1 (m ^ 2)) + D = 27 * D * m ^ 2 := by
    rw [h27]; zify [h27m]; ring
  linarith only [h1, h2, h3, hDm]

private lemma omega6_decompose {m : ℕ} (hcard : m.primeFactors.card = 6) :
    ∃ p1 p2 p3 p4 p5 p6 : ℕ,
      p1 < p2 ∧ p2 < p3 ∧ p3 < p4 ∧ p4 < p5 ∧ p5 < p6 ∧
      p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p4.Prime ∧ p5.Prime ∧ p6.Prime ∧
      p1 ∣ m ∧ p2 ∣ m ∧ p3 ∣ m ∧ p4 ∣ m ∧ p5 ∣ m ∧ p6 ∣ m ∧
      m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
  set L := m.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 6 := by rw [Finset.length_sort, hcard]
  have hnd0 : L.Nodup := m.primeFactors.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := m.primeFactors.pairwise_sort (· ≤ ·)
  rcases hL : L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, t⟩⟩⟩⟩⟩⟩ <;>
    rw [hL] at hlen hnd0 hsorted <;> simp only [List.length_nil, List.length_cons] at hlen <;>
    try (exfalso; linarith only [hlen])
  have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
  subst ht
  have h12 : p1 < p2 := lt_of_le_of_ne ((List.pairwise_cons.mp hsorted).1 p2 (by simp))
    (fun h => (List.nodup_cons.mp hnd0).1 (by simp [h]))
  have h23 : p2 < p3 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 p3 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).1 (by simp [h]))
  have h34 : p3 < p4 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).1 p4 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).1 (by simp [h]))
  have h45 : p4 < p5 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).1 p5 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).1 (by simp [h]))
  have h56 : p5 < p6 := lt_of_le_of_ne
    ((List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).2).2).2).1 p6 (by simp))
    (fun h => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd0).2).2).2).2).1 (by simp [h]))
  have hmem : ∀ q, q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) ↔ q ∈ m.primeFactors := by
    intro q
    have hs : q ∈ m.primeFactors ↔ q ∈ [p1, p2, p3, p4, p5, p6] := by
      rw [← hL]; exact (Finset.mem_sort (r := (· ≤ ·))).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    exact hs.symm
  have hpf_eq : m.primeFactors = ({p1, p2, p3, p4, p5, p6} : Finset ℕ) :=
    Finset.ext fun q => (hmem q).symm
  have hpr : ∀ q ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ), q.Prime ∧ q ∣ m := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors ((hmem q).mp hq), Nat.dvd_of_mem_primeFactors ((hmem q).mp hq)⟩
  have h1 := hpr p1 (by simp); have h2 := hpr p2 (by simp); have h3 := hpr p3 (by simp)
  have h4 := hpr p4 (by simp); have h5 := hpr p5 (by simp); have h6 := hpr p6 (by simp)
  exact ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h1.2, h2.2, h3.2, h4.2, h5.2, h6.2, hpf_eq⟩

private lemma factor_m6 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6}) :
    m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) ∧
    sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)) := by
  have hm_eq : m = p1 ^ m.factorization p1 * p2 ^ m.factorization p2 *
      p3 ^ m.factorization p3 * p4 ^ m.factorization p4 *
      p5 ^ m.factorization p5 * p6 ^ m.factorization p6 := by
    have hfac : m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm0).symm
    have hn1 : p1 ∉ ({p2, p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn2 : p2 ∉ ({p3, p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn3 : p3 ∉ ({p4, p5, p6} : Finset ℕ) := by simp; omega
    have hn4 : p4 ∉ ({p5, p6} : Finset ℕ) := by simp; omega
    have hn5 : p5 ∉ ({p6} : Finset ℕ) := by simp; omega
    rw [hpf, Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_insert hn4, Finset.prod_insert hn5, Finset.prod_singleton] at hfac
    simpa [mul_assoc] using hfac
  have hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6) := by
    conv_lhs => rw [hm_eq]
    simp only [mul_pow, ← pow_mul, mul_comm _ 2]
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ x y, Nat.Coprime (a ^ x) (b ^ y) :=
    fun ha hb hlt x y => ((ha.coprime_iff_not_dvd.mpr
      (fun hd => by have := (Nat.prime_dvd_prime_iff_eq ha hb).mp hd; omega)).pow x y)
  have h13 := h12.trans h23; have h14 := h13.trans h34; have h15 := h14.trans h45; have h16 := h15.trans h56
  have h24 := h23.trans h34; have h25 := h24.trans h45; have h26 := h25.trans h56
  have h35 := h34.trans h45; have h36 := h35.trans h56
  have h46 := h45.trans h56
  have c1 : Nat.Coprime (p1 ^ (2 * m.factorization p1))
      (p2 ^ (2 * m.factorization p2) * p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp1 hp2 h12 _ _) (hcop hp1 hp3 h13 _ _)) (hcop hp1 hp4 h14 _ _)) (hcop hp1 hp5 h15 _ _))
      (hcop hp1 hp6 h16 _ _)
  have c2 : Nat.Coprime (p2 ^ (2 * m.factorization p2))
      (p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
       p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp2 hp3 h23 _ _) (hcop hp2 hp4 h24 _ _)) (hcop hp2 hp5 h25 _ _))
      (hcop hp2 hp6 h26 _ _)
  have c3 : Nat.Coprime (p3 ^ (2 * m.factorization p3))
      (p4 ^ (2 * m.factorization p4) * p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right
      (hcop hp3 hp4 h34 _ _) (hcop hp3 hp5 h35 _ _)) (hcop hp3 hp6 h36 _ _)
  have c4 : Nat.Coprime (p4 ^ (2 * m.factorization p4))
      (p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6)) :=
    Nat.Coprime.mul_right (hcop hp4 hp5 h45 _ _) (hcop hp4 hp6 h46 _ _)
  have c5 : Nat.Coprime (p5 ^ (2 * m.factorization p5)) (p6 ^ (2 * m.factorization p6)) :=
    hcop hp5 hp6 h56 _ _
  refine ⟨hmsq, ?_⟩
  rw [hmsq]
  simp only [mul_assoc]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c1),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c2),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c3),
    isMultiplicative_sigma.map_mul_of_coprime (by simpa [mul_assoc] using c4),
    isMultiplicative_sigma.map_mul_of_coprime c5]

private abbrev Dscale : ℕ := 1000000000000

private def lbNum (p : ℕ) : ℕ :=
  if p % 3 == 1 || p % 7 == 2 || p % 7 == 4 then p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  else p ^ 2 + p + 1

private def lbDen (p : ℕ) : ℕ :=
  if p % 3 == 1 || p % 7 == 2 || p % 7 == 4 then p ^ 4
  else p ^ 2

private def lbStep (N p : ℕ) : ℕ := (N * lbNum p) / lbDen p

private lemma lbDen_pos {p : ℕ} (hp : 0 < p) : 0 < lbDen p := by
  unfold lbDen
  split_ifs <;> positivity

private lemma lb_prime_dvd {m p : ℕ} (hm0 : m ≠ 0)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) :
    lbNum p * p ^ (2 * m.factorization p) ≤ lbDen p * sigma 1 (p ^ (2 * m.factorization p)) := by
  unfold lbNum lbDen
  split_ifs with hcond
  · simp only [Bool.or_eq_true, beq_iff_eq] at hcond
    have hsq : p ^ 2 ∣ m := by
      rcases hcond with (h3 | h72) | h74
      · exact hm3 p hp hd h3
      · exact hm7 p hp hd (Or.inl h72)
      · exact hm7 p hp hd (Or.inr h74)
    have he2 : 2 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm0).mp hsq
    exact lb_ge2_factor hp he2
  · have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact lb_ge1_factor hp he1

private lemma lb_step_trunc {N B S B1 S1 n1 d1 : ℕ} (hd1 : 0 < d1)
    (h0 : N * B ≤ Dscale * S) (h1 : n1 * B1 ≤ d1 * S1) :
    ((N * n1) / d1) * (B * B1) ≤ Dscale * (S * S1) := by
  have hdiv : ((N * n1) / d1) * d1 ≤ N * n1 := Nat.div_mul_le_self (N * n1) d1
  have hmul : ((N * n1) / d1) * (B * B1) * d1 ≤ Dscale * (S * S1) * d1 := by
    calc ((N * n1) / d1) * (B * B1) * d1
        = (((N * n1) / d1) * d1) * (B * B1) := by ring
      _ ≤ (N * n1) * (B * B1) := Nat.mul_le_mul_right _ hdiv
      _ = (N * B) * (n1 * B1) := by ring
      _ ≤ (Dscale * S) * (d1 * S1) := Nat.mul_le_mul h0 h1
      _ = Dscale * (S * S1) * d1 := by ring
  exact Nat.le_of_mul_le_mul_right hmul hd1

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private lemma smallDivs_ge2 : ∀ d ∈ smallDivs, 2 ≤ d := by decide

private def survivors : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(131, 137, 139, 151, 1019),
   (131, 137, 157, 199, 293),
   (131, 139, 167, 191, 271)]

private def checkP6 (p2 p3 p4 p5 N5 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, w =>
    if w ≤ p5 then true
    else if 27 * Dscale * w ^ 2 ≤ 26 * N5 * (w ^ 2 + w + 1) then true
    else if (hasSmallDiv w smallDivs || survivors.contains (p2, p3, p4, p5, w)) && 2 ≤ w then
      checkP6 p2 p3 p4 p5 N5 fuel (w - 2)
    else false

private def elimP5 (p2 p3 p4 U4 V4 N4 p5 : ℕ) : Bool :=
  if hasSmallDiv p5 smallDivs then true
  else
    let N5 := lbStep N4 p5
    if 27 * Dscale ≤ 26 * N5 then true
    else
      let U5 := U4 * p5
      let V5 := V4 * (p5 - 1)
      let num := 27 * V5
      let prod := 26 * U5
      if num ≤ prod then false
      else
        let den := num - prod
        let u0 := num / den
        let u := if u0 % 2 == 0 then u0 - 1 else u0
        checkP6 p2 p3 p4 p5 N5 6 u

private def checkOdd (P : ℕ → Bool) (stop : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, x =>
    if stop x then true
    else P x && checkOdd P stop fuel (x + 2)

private def stop5 (U4 V4 p5 : ℕ) : Bool :=
  decide (26 * U4 * p5 * (p5 + 2) < 27 * V4 * (p5 - 1) * (p5 + 1))

private def elimP4 (p2 p3 U3 V3 N3 p4 : ℕ) : Bool :=
  if hasSmallDiv p4 smallDivs then true
  else
    let U4 := U3 * p4
    let V4 := V3 * (p4 - 1)
    let N4 := lbStep N3 p4
    checkOdd (elimP5 p2 p3 p4 U4 V4 N4) (stop5 U4 V4) 65 (p4 + 2)

private def stop4 (U3 V3 p4 : ℕ) : Bool :=
  decide (26 * U3 * p4 * (p4 + 2) * (p4 + 4) < 27 * V3 * (p4 - 1) * (p4 + 1) * (p4 + 3))

private def elimP3 (p2 U2 V2 N2 p3 : ℕ) : Bool :=
  if hasSmallDiv p3 smallDivs then true
  else
    let U3 := U2 * p3
    let V3 := V2 * (p3 - 1)
    let N3 := lbStep N2 p3
    checkOdd (elimP4 p2 p3 U3 V3 N3) (stop4 U3 V3) 35 (p3 + 2)

private def stop3 (U2 V2 p3 : ℕ) : Bool :=
  decide (26 * U2 * p3 * (p3 + 2) * (p3 + 4) * (p3 + 6) <
    27 * V2 * (p3 - 1) * (p3 + 1) * (p3 + 3) * (p3 + 5))

private def elimP2 (p2 : ℕ) : Bool :=
  if hasSmallDiv p2 smallDivs then true
  else
    let U2 := 127 * p2
    let V2 := 126 * (p2 - 1)
    let N2 := lbStep (lbStep Dscale 127) p2
    checkOdd (elimP3 p2 U2 V2 N2) (stop3 U2 V2) 25 (p2 + 2)

private def stop2 (p2 : ℕ) : Bool :=
  decide (26 * 127 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) * (p2 + 8) <
    27 * 126 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) * (p2 + 7))

private lemma checkAll_true : checkOdd elimP2 stop2 20 129 = true := by decide

private lemma frac_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) : (a - 1) * b ≤ a * (b - 1) := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  zify [ha1, hb1]
  nlinarith

private lemma up_weaken_one {A B a q : ℕ} (ha : 2 ≤ a) (haq : a ≤ q)
    (h : A * (q - 1) ≤ B * q) : A * (a - 1) ≤ B * a := by
  have hfm := frac_mono ha haq
  have hmul : A * (a - 1) * q ≤ B * a * q := by
    calc A * (a - 1) * q = A * ((a - 1) * q) := by ring
      _ ≤ A * (a * (q - 1)) := Nat.mul_le_mul_left A hfm
      _ = a * (A * (q - 1)) := by ring
      _ ≤ a * (B * q) := Nat.mul_le_mul_left a h
      _ = B * a * q := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma of_checkOdd {P stop : ℕ → Bool} {y : ℕ} :
    ∀ (fuel x : ℕ), checkOdd P stop fuel x = true →
      x ≤ y → x % 2 = 1 → y % 2 = 1 →
      (∀ z : ℕ, x ≤ z → z ≤ y → stop z = false) →
      P y = true := by
  intro fuel
  induction fuel with
  | zero => intro x h; simp [checkOdd] at h
  | succ fuel ih =>
    intro x h hxy hxo hyo hstop
    unfold checkOdd at h
    have hsx : stop x = false := hstop x le_rfl hxy
    rw [hsx] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    by_cases heq : x = y
    · exact heq ▸ h.1
    · exact ih (x + 2) h.2 (by omega) (by omega) hyo
        (fun z hz1 hz2 => hstop z (by omega) hz2)

private lemma of_checkP6 {p2 p3 p4 p5 p6 N5 : ℕ}
    (hp6 : p6.Prime) (hp6o : p6 % 2 = 1) (h56 : p5 < p6)
    (hlo : 26 * N5 * (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2) :
    ∀ (fuel w : ℕ), checkP6 p2 p3 p4 p5 N5 fuel w = true →
      p6 ≤ w → w % 2 = 1 → (p2, p3, p4, p5, p6) ∈ survivors := by
  intro fuel
  induction fuel with
  | zero => intro w h; simp [checkP6] at h
  | succ fuel ih =>
    intro w h hpw hwo
    unfold checkP6 at h
    have hnot1 : ¬ (w ≤ p5) := by omega
    simp only [hnot1, ↓reduceIte] at h
    have hnot2 : ¬ (27 * Dscale * w ^ 2 ≤ 26 * N5 * (w ^ 2 + w + 1)) := by
      have hq := quad_ratio_mono hpw
      have h1 : 26 * N5 * (w ^ 2 + w + 1) * p6 ^ 2 ≤ 26 * N5 * (p6 ^ 2 + p6 + 1) * w ^ 2 := by
        calc 26 * N5 * (w ^ 2 + w + 1) * p6 ^ 2
            = (26 * N5) * ((w ^ 2 + w + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * N5) * (w ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * N5 * (p6 ^ 2 + p6 + 1) * w ^ 2 := by ring
      have h2 : 26 * N5 * (p6 ^ 2 + p6 + 1) * w ^ 2 < 27 * Dscale * p6 ^ 2 * w ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hpw) 2)
      have h3 : 26 * N5 * (w ^ 2 + w + 1) * p6 ^ 2 < 27 * Dscale * w ^ 2 * p6 ^ 2 := by
        have : 27 * Dscale * p6 ^ 2 * w ^ 2 = 27 * Dscale * w ^ 2 * p6 ^ 2 := by ring
        exact lt_of_le_of_lt h1 (this ▸ h2)
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    simp only [hnot2, ↓reduceIte] at h
    by_cases hcond : ((hasSmallDiv w smallDivs || survivors.contains (p2, p3, p4, p5, w)) && decide (2 ≤ w)) = true
    · rw [hcond] at h
      simp only [↓reduceIte] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcond
      by_cases heq : p6 = w
      · subst heq
        rcases hcond.1 with hdiv | hmem
        · exact absurd hp6 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
        · exact List.contains_iff_mem.mp hmem
      · exact ih (w - 2) h (by omega) (by omega)
    · have hf : ((hasSmallDiv w smallDivs || survivors.contains (p2, p3, p4, p5, w)) && decide (2 ≤ w)) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hf] at h
      simp at h

private lemma of_elimP5 {p2 p3 p4 p5 p6 U4 V4 N4 : ℕ}
    (hp5 : p5.Prime) (hp6 : p6.Prime) (h56 : p5 < p6) (hp6o : p6 % 2 = 1)
    (hup : 27 * (V4 * (p5 - 1)) * (p6 - 1) ≤ 26 * (U4 * p5) * p6)
    (hlo : 26 * lbStep N4 p5 * (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2)
    (hcheck : elimP5 p2 p3 p4 U4 V4 N4 p5 = true) :
    (p2, p3, p4, p5, p6) ∈ survivors := by
  unfold elimP5 at hcheck
  by_cases hdiv : hasSmallDiv p5 smallDivs = true
  · exact absurd hp5 (not_prime_of_hasSmallDiv hdiv smallDivs_ge2)
  have hdiv' : hasSmallDiv p5 smallDivs = false := Bool.eq_false_iff.mpr hdiv
  rw [hdiv'] at hcheck
  simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
  set N5 := lbStep N4 p5
  have hlo5 : 26 * N5 < 27 * Dscale := by
    have hmul : 26 * N5 * p6 ^ 2 < 27 * Dscale * p6 ^ 2 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (show p6 ^ 2 ≤ p6 ^ 2 + p6 + 1 by omega)) hlo
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hnot5 : ¬ (27 * Dscale ≤ 26 * N5) := by omega
  simp only [hnot5, ↓reduceIte] at hcheck
  set U5 := U4 * p5
  set V5 := V4 * (p5 - 1)
  set num := 27 * V5
  set prod := 26 * U5
  by_cases hle : num ≤ prod
  · simp [hle] at hcheck
  simp only [hle, ↓reduceIte] at hcheck
  have hgt : prod < num := Nat.lt_of_not_ge hle
  set den := num - prod
  have hden_pos : 0 < den := by omega
  have hmul : den * p6 ≤ num := by
    have hp6_1 : 1 ≤ p6 := hp6.one_le
    have hmul' : (num - prod) * p6 ≤ num := by
      zify [hp6_1, hgt.le] at hup ⊢
      nlinarith only [hup]
    exact hmul'
  set u0 := num / den
  have hp6_le_u0 : p6 ≤ u0 :=
    (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
  set u := if u0 % 2 == 0 then u0 - 1 else u0
  have hp6_le_u : p6 ≤ u := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev; omega
    · exact hp6_le_u0
  have hu_odd : u % 2 = 1 := by
    dsimp only [u]
    split_ifs with hev
    · simp only [beq_iff_eq] at hev
      have : 1 ≤ u0 := le_trans hp6.one_le hp6_le_u0
      omega
    · simp only [beq_iff_eq] at hev; omega
  exact of_checkP6 hp6 hp6o h56 hlo 6 u hcheck hp6_le_u hu_odd

private lemma mem_survivors_of_bounds {p2 p3 p4 p5 p6 : ℕ}
    (h12 : 127 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (hup : 27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) ≤
      26 * (127 * p2 * p3 * p4 * p5 * p6))
    (hlo : 26 * lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 *
      (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2) :
    (p2, p3, p4, p5, p6) ∈ survivors := by
  have hp2o : p2 % 2 = 1 := hp2.eq_two_or_odd.resolve_left (by omega)
  have hp3o : p3 % 2 = 1 := hp3.eq_two_or_odd.resolve_left (by omega)
  have hp4o : p4 % 2 = 1 := hp4.eq_two_or_odd.resolve_left (by omega)
  have hp5o : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6o : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hup_p5 : ∀ z, z ≤ p5 → 27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z - 1) * (z + 1) ≤
      26 * (127 * p2 * p3 * p4) * z * (z + 2) := by
    intro z hz
    by_cases hz2 : 2 ≤ z
    · have h1 : (27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1))) * (z + 2 - 1) ≤
          (26 * (127 * p2 * p3 * p4 * p5)) * (z + 2) :=
        up_weaken_one (by omega) (show z + 2 ≤ p6 by omega) (by linarith only [hup])
      have h2 : (27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z + 1)) * (z - 1) ≤
          (26 * (127 * p2 * p3 * p4) * (z + 2)) * z :=
        up_weaken_one hz2 hz (by
          have hl : (27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z + 1)) * (p5 - 1) =
              27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * (z + 2 - 1) := by
            have : z + 2 - 1 = z + 1 := by omega
            rw [this]; ring
          have hr : (26 * (127 * p2 * p3 * p4) * (z + 2)) * p5 =
              26 * (127 * p2 * p3 * p4 * p5) * (z + 2) := by ring
          linarith only [h1, hl, hr])
      linarith only [h2]
    · have : z - 1 = 0 := by omega
      rw [this]; simp
  have hup_p4 : ∀ z, 2 ≤ z → z ≤ p4 →
      27 * (126 * (p2 - 1) * (p3 - 1)) * (z - 1) * (z + 1) * (z + 3) ≤
      26 * (127 * p2 * p3) * z * (z + 2) * (z + 4) := by
    intro z hz2 hz
    have ha := hup_p5 (z + 2) (by omega)
    have ha' : (27 * (126 * (p2 - 1) * (p3 - 1)) * (z + 1) * (z + 3)) * (p4 - 1) ≤
        (26 * (127 * p2 * p3) * (z + 2) * (z + 4)) * p4 := by
      have hsub : z + 2 - 1 = z + 1 := by omega
      have hadd1 : z + 2 + 1 = z + 3 := by omega
      have hadd2 : z + 2 + 2 = z + 4 := by omega
      rw [hsub, hadd1, hadd2] at ha
      have hl : (27 * (126 * (p2 - 1) * (p3 - 1)) * (z + 1) * (z + 3)) * (p4 - 1) =
          27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1)) * (z + 1) * (z + 3) := by ring
      have hr : (26 * (127 * p2 * p3) * (z + 2) * (z + 4)) * p4 =
          26 * (127 * p2 * p3 * p4) * (z + 2) * (z + 4) := by ring
      linarith only [ha, hl, hr]
    have hb := up_weaken_one hz2 hz ha'
    linarith only [hb]
  have hup_p3 : ∀ z, 2 ≤ z → z ≤ p3 →
      27 * (126 * (p2 - 1)) * (z - 1) * (z + 1) * (z + 3) * (z + 5) ≤
      26 * (127 * p2) * z * (z + 2) * (z + 4) * (z + 6) := by
    intro z hz2 hz
    have ha := hup_p4 (z + 2) (by omega) (by omega)
    have ha' : (27 * (126 * (p2 - 1)) * (z + 1) * (z + 3) * (z + 5)) * (p3 - 1) ≤
        (26 * (127 * p2) * (z + 2) * (z + 4) * (z + 6)) * p3 := by
      have hsub : z + 2 - 1 = z + 1 := by omega
      have hadd1 : z + 2 + 1 = z + 3 := by omega
      have hadd2 : z + 2 + 2 = z + 4 := by omega
      have hadd3 : z + 2 + 3 = z + 5 := by omega
      have hadd4 : z + 2 + 4 = z + 6 := by omega
      rw [hsub, hadd1, hadd2, hadd3, hadd4] at ha
      have hl : (27 * (126 * (p2 - 1)) * (z + 1) * (z + 3) * (z + 5)) * (p3 - 1) =
          27 * (126 * (p2 - 1) * (p3 - 1)) * (z + 1) * (z + 3) * (z + 5) := by ring
      have hr : (26 * (127 * p2) * (z + 2) * (z + 4) * (z + 6)) * p3 =
          26 * (127 * p2 * p3) * (z + 2) * (z + 4) * (z + 6) := by ring
      linarith only [ha, hl, hr]
    have hb := up_weaken_one hz2 hz ha'
    linarith only [hb]
  have hup_p2 : ∀ z, 2 ≤ z → z ≤ p2 →
      27 * 126 * (z - 1) * (z + 1) * (z + 3) * (z + 5) * (z + 7) ≤
      26 * 127 * z * (z + 2) * (z + 4) * (z + 6) * (z + 8) := by
    intro z hz2 hz
    have ha := hup_p3 (z + 2) (by omega) (by omega)
    have ha' : (27 * 126 * (z + 1) * (z + 3) * (z + 5) * (z + 7)) * (p2 - 1) ≤
        (26 * 127 * (z + 2) * (z + 4) * (z + 6) * (z + 8)) * p2 := by
      have hsub : z + 2 - 1 = z + 1 := by omega
      have hadd1 : z + 2 + 1 = z + 3 := by omega
      have hadd2 : z + 2 + 2 = z + 4 := by omega
      have hadd3 : z + 2 + 3 = z + 5 := by omega
      have hadd4 : z + 2 + 4 = z + 6 := by omega
      have hadd5 : z + 2 + 5 = z + 7 := by omega
      have hadd6 : z + 2 + 6 = z + 8 := by omega
      rw [hsub, hadd1, hadd2, hadd3, hadd4, hadd5, hadd6] at ha
      have hl : (27 * 126 * (z + 1) * (z + 3) * (z + 5) * (z + 7)) * (p2 - 1) =
          27 * (126 * (p2 - 1)) * (z + 1) * (z + 3) * (z + 5) * (z + 7) := by ring
      have hr : (26 * 127 * (z + 2) * (z + 4) * (z + 6) * (z + 8)) * p2 =
          26 * (127 * p2) * (z + 2) * (z + 4) * (z + 6) * (z + 8) := by ring
      linarith only [ha, hl, hr]
    have hb := up_weaken_one hz2 hz ha'
    linarith only [hb]
  have he2 : elimP2 p2 = true :=
    of_checkOdd 20 129 checkAll_true (by omega) (by decide) hp2o (fun z hz1 hz2 => by
      simp only [stop2, decide_eq_false_iff_not, not_lt]
      exact hup_p2 z (by omega) hz2)
  unfold elimP2 at he2
  have hd2 : hasSmallDiv p2 smallDivs = false :=
    Bool.eq_false_iff.mpr (fun h => not_prime_of_hasSmallDiv h smallDivs_ge2 hp2)
  rw [hd2] at he2; simp only [Bool.false_eq_true, ↓reduceIte] at he2
  have he3 : elimP3 p2 (127 * p2) (126 * (p2 - 1)) (lbStep (lbStep Dscale 127) p2) p3 = true :=
    of_checkOdd 25 (p2 + 2) he2 (by omega) (by omega) hp3o (fun z hz1 hz2 => by
      simp only [stop3, decide_eq_false_iff_not, not_lt]
      exact hup_p3 z (by omega) hz2)
  unfold elimP3 at he3
  have hd3 : hasSmallDiv p3 smallDivs = false :=
    Bool.eq_false_iff.mpr (fun h => not_prime_of_hasSmallDiv h smallDivs_ge2 hp3)
  rw [hd3] at he3; simp only [Bool.false_eq_true, ↓reduceIte] at he3
  have he4 : elimP4 p2 p3 (127 * p2 * p3) (126 * (p2 - 1) * (p3 - 1))
      (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4 = true :=
    of_checkOdd 35 (p3 + 2) he3 (by omega) (by omega) hp4o (fun z hz1 hz2 => by
      simp only [stop4, decide_eq_false_iff_not, not_lt]
      exact hup_p4 z (by omega) hz2)
  unfold elimP4 at he4
  have hd4 : hasSmallDiv p4 smallDivs = false :=
    Bool.eq_false_iff.mpr (fun h => not_prime_of_hasSmallDiv h smallDivs_ge2 hp4)
  rw [hd4] at he4; simp only [Bool.false_eq_true, ↓reduceIte] at he4
  have he5 : elimP5 p2 p3 p4 (127 * p2 * p3 * p4) (126 * (p2 - 1) * (p3 - 1) * (p4 - 1))
      (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 = true :=
    of_checkOdd 65 (p4 + 2) he4 (by omega) (by omega) hp5o (fun z hz1 hz2 => by
      simp only [stop5, decide_eq_false_iff_not, not_lt]
      exact hup_p5 z hz2)
  exact of_elimP5 hp5 hp6 h56 hp6o (by linarith only [hup]) hlo he5

private lemma sub_one_le_pow {p e : ℕ} (he : 1 ≤ e) : p - 1 ≤ p ^ (2 * e) :=
  le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by omega) p)

private lemma sub_one_lt_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : p - 1 < p ^ (2 * e) :=
  lt_of_lt_of_le (Nat.sub_lt hp.pos zero_lt_one) (Nat.le_self_pow (by omega) p)

private lemma close_ub_e2_eq1 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (he1 : 1 ≤ m.factorization p1) (he2 : m.factorization p2 = 1)
    (he3 : 1 ≤ m.factorization p3) (he4 : 1 ≤ m.factorization p4)
    (he5 : 1 ≤ m.factorization p5) (he6 : 1 ≤ m.factorization p6)
    (hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 26 * (p1 * (p2 ^ 2 + p2 + 1) * p3 * p4 * p5 * p6) <
      27 * ((p1 - 1) * p2 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) : False := by
  have hU := up_step (up_step (up_step (up_step (up_step
    (ub_gen_factor p1 (m.factorization p1) hp1) (ub_eq1_factor hp2 he2))
    (ub_gen_factor p3 (m.factorization p3) hp3)) (ub_gen_factor p4 (m.factorization p4) hp4))
    (ub_gen_factor p5 (m.factorization p5) hp5)) (ub_gen_factor p6 (m.factorization p6) hp6)
  rw [← hmsq, ← hsig] at hU
  have h1 : p1 - 1 < p1 ^ (2 * m.factorization p1) := sub_one_lt_pow hp1 he1
  have h2 : p2 ^ 2 ≤ p2 ^ (2 * m.factorization p2) := by rw [he2, mul_one]
  have h3 : p3 - 1 ≤ p3 ^ (2 * m.factorization p3) := sub_one_le_pow he3
  have h4 : p4 - 1 ≤ p4 ^ (2 * m.factorization p4) := sub_one_le_pow he4
  have h5 : p5 - 1 ≤ p5 ^ (2 * m.factorization p5) := sub_one_le_pow he5
  have h6 : p6 - 1 ≤ p6 ^ (2 * m.factorization p6) := sub_one_le_pow he6
  have hDm : (p1 - 1) * p2 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos hp2.pos _))
        h3 (pow_pos hp3.pos _)) h4 (pow_pos hp4.pos _)) h5 (pow_pos hp5.pos _))
      h6 (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma close_ub_e4_eq1 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (he1 : 1 ≤ m.factorization p1) (he2 : 1 ≤ m.factorization p2)
    (he3 : 1 ≤ m.factorization p3) (he4 : m.factorization p4 = 1)
    (he5 : 1 ≤ m.factorization p5) (he6 : 1 ≤ m.factorization p6)
    (hmsq : m ^ 2 = p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
      p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
      p5 ^ (2 * m.factorization p5) * p6 ^ (2 * m.factorization p6))
    (hsig : sigma 1 (m ^ 2) = sigma 1 (p1 ^ (2 * m.factorization p1)) *
      sigma 1 (p2 ^ (2 * m.factorization p2)) * sigma 1 (p3 ^ (2 * m.factorization p3)) *
      sigma 1 (p4 ^ (2 * m.factorization p4)) * sigma 1 (p5 ^ (2 * m.factorization p5)) *
      sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 26 * (p1 * p2 * p3 * (p4 ^ 2 + p4 + 1) * p5 * p6) <
      27 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * p4 ^ 2 * (p5 - 1) * (p6 - 1))) : False := by
  have hU := up_step (up_step (up_step (up_step (up_step
    (ub_gen_factor p1 (m.factorization p1) hp1) (ub_gen_factor p2 (m.factorization p2) hp2))
    (ub_gen_factor p3 (m.factorization p3) hp3)) (ub_eq1_factor hp4 he4))
    (ub_gen_factor p5 (m.factorization p5) hp5)) (ub_gen_factor p6 (m.factorization p6) hp6)
  rw [← hmsq, ← hsig] at hU
  have h1 : p1 - 1 < p1 ^ (2 * m.factorization p1) := sub_one_lt_pow hp1 he1
  have h2 : p2 - 1 ≤ p2 ^ (2 * m.factorization p2) := sub_one_le_pow he2
  have h3 : p3 - 1 ≤ p3 ^ (2 * m.factorization p3) := sub_one_le_pow he3
  have h4 : p4 ^ 2 ≤ p4 ^ (2 * m.factorization p4) := by rw [he4, mul_one]
  have h5 : p5 - 1 ≤ p5 ^ (2 * m.factorization p5) := sub_one_le_pow he5
  have h6 : p6 - 1 ≤ p6 ^ (2 * m.factorization p6) := sub_one_le_pow he6
  have hDm : (p1 - 1) * (p2 - 1) * (p3 - 1) * p4 ^ 2 * (p5 - 1) * (p6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1 h2 (pow_pos hp2.pos _))
        h3 (pow_pos hp3.pos _)) h4 (pow_pos hp4.pos _)) h5 (pow_pos hp5.pos _))
      h6 (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro m hodd hc6 hge h127d hm3 hm7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ := omega6_decompose hc6
  have hp1_eq : p1 = 127 := by
    have hlo : 127 ≤ p1 := hge p1 hp1 h1d
    have hmem : 127 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h127d, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  subst hp1_eq
  obtain ⟨hmsq, hsig⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have he1 : 1 ≤ m.factorization 127 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
  have he2 : 1 ≤ m.factorization p2 := (hp2.dvd_iff_one_le_factorization hm0).mp h2d
  have he3 : 1 ≤ m.factorization p3 := (hp3.dvd_iff_one_le_factorization hm0).mp h3d
  have he4 : 1 ≤ m.factorization p4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
  have he5 : 1 ≤ m.factorization p5 := (hp5.dvd_iff_one_le_factorization hm0).mp h5d
  have he6 : 1 ≤ m.factorization p6 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
  have hup : 27 * (126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) ≤
      26 * (127 * p2 * p3 * p4 * p5 * p6) := by
    by_contra hlt
    have hU := up_step (up_step (up_step (up_step (up_step
      (ub_gen_factor 127 (m.factorization 127) hp1) (ub_gen_factor p2 (m.factorization p2) hp2))
      (ub_gen_factor p3 (m.factorization p3) hp3)) (ub_gen_factor p4 (m.factorization p4) hp4))
      (ub_gen_factor p5 (m.factorization p5) hp5)) (ub_gen_factor p6 (m.factorization p6) hp6)
    rw [← hmsq, ← hsig] at hU
    have hDm : 126 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) < m ^ 2 := by
      rw [hmsq]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le (sub_one_lt_pow hp1 he1) (sub_one_le_pow he2) (pow_pos hp2.pos _))
          (sub_one_le_pow he3) (pow_pos hp3.pos _)) (sub_one_le_pow he4) (pow_pos hp4.pos _))
        (sub_one_le_pow he5) (pow_pos hp5.pos _)) (sub_one_le_pow he6) (pow_pos hp6.pos _)
    exact elim_upper27 heq hm0 hDm hU (Nat.lt_of_not_ge hlt)
  have hL0 : Dscale * 1 ≤ Dscale * 1 := le_rfl
  have hL1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
  have hL2 := lb_step_trunc (lbDen_pos hp2.pos) hL1 (lb_prime_dvd hm0 hm3 hm7 hp2 h2d)
  have hL3 := lb_step_trunc (lbDen_pos hp3.pos) hL2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
  have hL4 := lb_step_trunc (lbDen_pos hp4.pos) hL3 (lb_prime_dvd hm0 hm3 hm7 hp4 h4d)
  have hL5 := lb_step_trunc (lbDen_pos hp5.pos) hL4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
  simp only [one_mul] at hL5
  have hlo : 26 * lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 *
      (p6 ^ 2 + p6 + 1) < 27 * Dscale * p6 ^ 2 := by
    by_contra hge_lo
    have hL6 := lo_step hL5 (lb_ge1_factor hp6 he6)
    rw [← hmsq, ← hsig] at hL6
    have hDpos : 0 < Dscale * p6 ^ 2 := Nat.mul_pos (by norm_num) (pow_pos hp6.pos 2)
    have hge' : 27 * (Dscale * p6 ^ 2) ≤
        26 * (lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 * (p6 ^ 2 + p6 + 1)) := by
      have hl : 27 * (Dscale * p6 ^ 2) = 27 * Dscale * p6 ^ 2 := by ring
      have hr : 26 * (lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 * (p6 ^ 2 + p6 + 1)) =
          26 * lbStep (lbStep (lbStep (lbStep (lbStep Dscale 127) p2) p3) p4) p5 * (p6 ^ 2 + p6 + 1) := by ring
      rw [hl, hr]
      exact Nat.le_of_not_lt hge_lo
    exact elim_lower27 hDpos heq hm0 hL6 hge'
  have hmem := mem_survivors_of_bounds h12 h23 h34 h45 h56 hp2 hp3 hp4 hp5 hp6 hup hlo
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · by_cases he2_1 : m.factorization 131 = 1
    · exact close_ub_e2_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2_1 he3 he4 he5 he6 hmsq hsig (by decide)
    · have h2_2 : 2 ≤ m.factorization 131 := Nat.lt_of_le_of_ne he2 (Ne.symm he2_1)
      have hB1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
      have hB2 := lb_step_trunc (show 0 < 131 ^ 4 by norm_num) hB1 (lb_ge2_factor hp2 h2_2)
      have hB3 := lb_step_trunc (lbDen_pos hp3.pos) hB2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
      have hB4 := lb_step_trunc (lbDen_pos hp4.pos) hB3 (lb_prime_dvd hm0 hm3 hm7 hp4 h4d)
      have hB5 := lb_step_trunc (lbDen_pos hp5.pos) hB4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
      have hB6 := lb_step_trunc (lbDen_pos hp6.pos) hB5 (lb_prime_dvd hm0 hm3 hm7 hp6 h6d)
      simp only [one_mul] at hB6
      rw [← hmsq, ← hsig] at hB6
      exact elim_lower27 (by norm_num) heq hm0 hB6 (by decide)
  · by_cases he2_1 : m.factorization 131 = 1
    · exact close_ub_e2_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2_1 he3 he4 he5 he6 hmsq hsig (by decide)
    · have h2_2 : 2 ≤ m.factorization 131 := Nat.lt_of_le_of_ne he2 (Ne.symm he2_1)
      have hB1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
      have hB2 := lb_step_trunc (show 0 < 131 ^ 4 by norm_num) hB1 (lb_ge2_factor hp2 h2_2)
      have hB3 := lb_step_trunc (lbDen_pos hp3.pos) hB2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
      have hB4 := lb_step_trunc (lbDen_pos hp4.pos) hB3 (lb_prime_dvd hm0 hm3 hm7 hp4 h4d)
      have hB5 := lb_step_trunc (lbDen_pos hp5.pos) hB4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
      have hB6 := lb_step_trunc (lbDen_pos hp6.pos) hB5 (lb_prime_dvd hm0 hm3 hm7 hp6 h6d)
      simp only [one_mul] at hB6
      rw [← hmsq, ← hsig] at hB6
      exact elim_lower27 (by norm_num) heq hm0 hB6 (by decide)
  · by_cases he2_1 : m.factorization 131 = 1
    · exact close_ub_e2_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2_1 he3 he4 he5 he6 hmsq hsig (by decide)
    · by_cases he4_1 : m.factorization 167 = 1
      · exact close_ub_e4_eq1 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 he1 he2 he3 he4_1 he5 he6 hmsq hsig (by decide)
      · have h2_2 : 2 ≤ m.factorization 131 := Nat.lt_of_le_of_ne he2 (Ne.symm he2_1)
        have h4_2 : 2 ≤ m.factorization 167 := Nat.lt_of_le_of_ne he4 (Ne.symm he4_1)
        have hB1 := lb_step_trunc (lbDen_pos hp1.pos) hL0 (lb_prime_dvd hm0 hm3 hm7 hp1 h1d)
        have hB2 := lb_step_trunc (show 0 < 131 ^ 4 by norm_num) hB1 (lb_ge2_factor hp2 h2_2)
        have hB3 := lb_step_trunc (lbDen_pos hp3.pos) hB2 (lb_prime_dvd hm0 hm3 hm7 hp3 h3d)
        have hB4 := lb_step_trunc (show 0 < 167 ^ 4 by norm_num) hB3 (lb_ge2_factor hp4 h4_2)
        have hB5 := lb_step_trunc (lbDen_pos hp5.pos) hB4 (lb_prime_dvd hm0 hm3 hm7 hp5 h5d)
        have hB6 := lb_step_trunc (lbDen_pos hp6.pos) hB5 (lb_prime_dvd hm0 hm3 hm7 hp6 h6d)
        simp only [one_mul] at hB6
        rw [← hmsq, ← hsig] at hB6
        exact elim_lower27 (by norm_num) heq hm0 hB6 (by decide)
