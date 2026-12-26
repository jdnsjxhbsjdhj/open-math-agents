import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jacobtop-tcg, @wholien
/- The factorization and geometric estimates are adapted from #364250.
For first primes 109, 137, the infinite geometric upper bound leaves only
7427 possible tuples. Both initial exponents are at least two. -/

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : n ≠ 0) : n ≤ sigma 1 n := by
  rw [ArithmeticFunction.sigma_apply]
  simp only [pow_one]
  exact Finset.single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)

private lemma geom_sum_step {p : ℕ} (hp : 1 ≤ p) :
    ∀ k : ℕ, (p - 1) * (∑ i ∈ Finset.range k, p ^ i) + 1 = p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_assoc, add_comm ((p - 1) * p ^ k) 1, ← add_assoc, ih]
    rw [pow_succ']; zify [hp]; ring

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_step hp.one_le (2 * e + 1)
  rw [pow_succ'] at h
  omega

private lemma up_mono {p e M : ℕ} (hp : p.Prime) (hM1 : 1 < M) (hMp : M ≤ p) :
    (M - 1) * sigma 1 (p ^ (2 * e)) ≤ M * p ^ (2 * e) := by
  have hsub : (M - 1) * p ≤ M * (p - 1) := by
    zify [le_of_lt hM1, le_of_lt (lt_of_lt_of_le hM1 hMp)]; linarith
  have hsig := sigma_p2e_upper (e := e) hp
  have hMpos : 0 < p - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le hM1 hMp)
  have hmul : (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1) ≤ M * p ^ (2 * e) * (p - 1) := by
    calc (M - 1) * sigma 1 (p ^ (2 * e)) * (p - 1)
        = (M - 1) * ((p - 1) * sigma 1 (p ^ (2 * e))) := by ring
      _ ≤ (M - 1) * (p * p ^ (2 * e)) := Nat.mul_le_mul_left _ hsig
      _ = ((M - 1) * p) * p ^ (2 * e) := by ring
      _ ≤ (M * (p - 1)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hsub
      _ = M * p ^ (2 * e) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hMpos

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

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

private lemma elim_upper27 {m N D : ℕ} (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hm0 : m ≠ 0) (hDm : D < m ^ 2)
    (hU : D * sigma 1 (m ^ 2) ≤ N * m ^ 2) (hND : 26 * N < 27 * D) : False := by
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

private lemma elim_upper_m6 {m p1 p2 p3 p4 p5 p6 q1 q2 q3 q4 q5 q6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hq1 : 1 < q1) (hq2 : 1 < q2) (hq3 : 1 < q3) (hq4 : 1 < q4) (hq5 : 1 < q5) (hq6 : 1 < q6)
    (hle1 : q1 ≤ p1) (hle2 : q2 ≤ p2) (hle3 : q3 ≤ p3) (hle4 : q4 ≤ p4) (hle5 : q5 ≤ p5) (hle6 : q6 ≤ p6)
    (hrat : 26 * (q1 * q2 * q3 * q4 * q5 * q6) <
      27 * ((q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1))) :
    False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he1 := hm_ge hp1 (by rw [hpf]; simp)
  have he2 := hm_ge hp2 (by rw [hpf]; simp)
  have he3 := hm_ge hp3 (by rw [hpf]; simp)
  have he4 := hm_ge hp4 (by rw [hpf]; simp)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 := up_mono (e := m.factorization p1) hp1 hq1 hle1
  have hu2 := up_mono (e := m.factorization p2) hp2 hq2 hle2
  have hu3 := up_mono (e := m.factorization p3) hp3 hq3 hle3
  have hu4 := up_mono (e := m.factorization p4) hp4 hq4 hle4
  have hu5 := up_mono (e := m.factorization p5) hp5 hq5 hle5
  have hu6 := up_mono (e := m.factorization p6) hp6 hq6 hle6
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : q1 - 1 < p1 ^ (2 * m.factorization p1) :=
    lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
      (le_trans hle1 (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by linarith only [he4]) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private lemma omega6_decompose {m : ℕ} (_hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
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

private lemma sigma_p2e_lower {p e k : ℕ} (hp : p.Prime) (hek : k ≤ e) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i) * p ^ (2 * e) ≤
      p ^ (2 * k) * sigma 1 (p ^ (2 * e)) := by
  rw [sigma_one_apply_prime_pow hp]
  let f : ℕ → ℕ := fun i => p ^ i
  have h2k : 2 * k ≤ 2 * e := by omega
  have hsplit : ∑ i ∈ Finset.range (2 * e + 1), f i =
      (∑ i ∈ Finset.range (2 * e - 2 * k), f i) +
      ∑ j ∈ Finset.range (2 * k + 1), f ((2 * e - 2 * k) + j) := by
    rw [← Finset.sum_range_add f (2 * e - 2 * k) (2 * k + 1),
      show (2 * e - 2 * k) + (2 * k + 1) = 2 * e + 1 by omega]
  change (∑ i ∈ Finset.range (2 * k + 1), f i) * p ^ (2 * e) ≤
    p ^ (2 * k) * ∑ i ∈ Finset.range (2 * e + 1), f i
  rw [hsplit, Finset.sum_mul, mul_add]
  refine le_trans ?_ (Nat.le_add_left _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hle : j ≤ 2 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  dsimp [f]
  have hp1 : p ^ j * p ^ (2 * e) = p ^ (2 * k) * p ^ ((2 * e - 2 * k) + j) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  exact hp1.le

private lemma lo_mono {p e N : ℕ} (hp : p.Prime) (he1 : 1 ≤ e) (hpN : p ≤ N) :
    (N ^ 2 + N + 1) * p ^ (2 * e) ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  have hpow : (1 + p + p ^ 2) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
    simpa [Nat.zero_add, pow_zero, pow_one, add_assoc] using h
  have hineq : (N ^ 2 + N + 1) * p ^ 2 ≤ N ^ 2 * (1 + p + p ^ 2) := by
    have a1 : N * p ^ 2 ≤ N ^ 2 * p := by
      calc N * p ^ 2 = (N * p) * p := by ring
        _ ≤ (N * N) * p := Nat.mul_le_mul_right p (Nat.mul_le_mul_left N hpN)
        _ = N ^ 2 * p := by ring
    have a2 : p ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hpN 2
    linarith only [a1, a2]
  have hmul : (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2 ≤ N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by
    calc (N ^ 2 + N + 1) * p ^ (2 * e) * p ^ 2
        = ((N ^ 2 + N + 1) * p ^ 2) * p ^ (2 * e) := by ring
      _ ≤ (N ^ 2 * (1 + p + p ^ 2)) * p ^ (2 * e) := Nat.mul_le_mul_right _ hineq
      _ = N ^ 2 * ((1 + p + p ^ 2) * p ^ (2 * e)) := by ring
      _ ≤ N ^ 2 * (p ^ 2 * sigma 1 (p ^ (2 * e))) := Nat.mul_le_mul_left _ hpow
      _ = N ^ 2 * sigma 1 (p ^ (2 * e)) * p ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.pos 2)

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma elim_lower27 {m N D : ℕ} (hD : 0 < D) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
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

private lemma close_lo_m6 {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 n6 d6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hd6 : 0 < d6)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hl6 : n6 * p6 ^ (2 * m.factorization p6) ≤ d6 * sigma 1 (p6 ^ (2 * m.factorization p6)))
    (hrat : 27 * (d1 * d2 * d3 * d4 * d5 * d6) ≤ 26 * (n1 * n2 * n3 * n4 * n5 * n6)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
  rw [← hmsq, ← hs0] at hL
  have hD : 0 < d1 * d2 * d3 * d4 * d5 * d6 := by positivity
  exact elim_lower27 hD heq hm0 hL hrat

private lemma dvd_sigma_of_factorization_eq {m p q k : ℕ} (hm0 : m ≠ 0) (hp : p.Prime)
    (hfa : m.factorization p = k) (hq : q ∣ sigma 1 (p ^ (2 * k))) : q ∣ sigma 1 (m ^ 2) := by
  let r := m / p ^ k
  have hmr : m = p ^ k * r := by
    dsimp [r]; rw [← hfa]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
  have hpnd : ¬ p ∣ r := by simpa [r, hfa] using Nat.not_dvd_ordCompl hp hm0
  have hcop2 : Nat.Coprime (p ^ (2 * k)) (r ^ 2) := by
    convert (Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.mpr hpnd)).pow 2 2 using 1; ring
  have hmsq : m ^ 2 = p ^ (2 * k) * r ^ 2 := by rw [hmr]; ring
  rw [hmsq, isMultiplicative_sigma.map_mul_of_coprime hcop2]
  exact dvd_mul_of_dvd_left hq _

private lemma lo_of_ge_2 {m p : ℕ} (hp : p.Prime) (he : 2 ≤ m.factorization p) :
    (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]


private lemma elim_upper_e1_p4 {m p1 p2 p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (h1e : p1 = 107) (h2e : p2 = 109) (h3e : p3 = 137) (h4e : p4 = 227)
    (hfa4 : m.factorization p4 = 1) (h5ge : 239 ≤ p5) (h6ge : 313 ≤ p6) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hm_ge : ∀ {p : ℕ}, p.Prime → p ∈ m.primeFactors → 1 ≤ m.factorization p := fun hp hm =>
    (hp.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hm)
  have he5 := hm_ge hp5 (by rw [hpf]; simp)
  have he6 := hm_ge hp6 (by rw [hpf]; simp)
  have hu1 : (107 - 1) * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ 107 * p1 ^ (2 * m.factorization p1) := up_mono hp1 (by decide) h1e.ge
  have hu2 : (109 - 1) * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ 109 * p2 ^ (2 * m.factorization p2) := up_mono hp2 (by decide) h2e.ge
  have hu3 : (137 - 1) * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ 137 * p3 ^ (2 * m.factorization p3) := up_mono hp3 (by decide) h3e.ge
  have hu4 : 227 ^ 2 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ (227 ^ 2 + 227 + 1) * p4 ^ (2 * m.factorization p4) := by
    rw [hfa4, h4e, sigma_one_apply_prime_pow (by norm_num : Nat.Prime 227)]
    norm_num [Finset.sum_range_succ]
  have hu5 := up_mono (e := m.factorization p5) hp5 (by decide : 1 < 239) h5ge
  have hu6 := up_mono (e := m.factorization p6) hp6 (by decide : 1 < 313) h6ge
  have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
  rw [← hmsq, ← hs0] at hU
  have h1p : 107 - 1 < p1 ^ (2 * m.factorization p1) := by
    have he1 := hm_ge hp1 (by rw [hpf]; simp)
    exact lt_of_lt_of_le (by decide) (le_trans h1e.ge (Nat.le_self_pow (by linarith only [he1]) p1))
  have h2p : 109 - 1 ≤ p2 ^ (2 * m.factorization p2) := by
    have he2 := hm_ge hp2 (by rw [hpf]; simp)
    exact le_trans (by decide) (le_trans h2e.ge (Nat.le_self_pow (by linarith only [he2]) p2))
  have h3p : 137 - 1 ≤ p3 ^ (2 * m.factorization p3) := by
    have he3 := hm_ge hp3 (by rw [hpf]; simp)
    exact le_trans (by decide) (le_trans h3e.ge (Nat.le_self_pow (by linarith only [he3]) p3))
  have h4p : 227 ^ 2 ≤ p4 ^ (2 * m.factorization p4) := by rw [hfa4, h4e]
  have h5p : 239 - 1 ≤ p5 ^ (2 * m.factorization p5) := le_trans (by decide) (le_trans h5ge (Nat.le_self_pow (by linarith only [he5]) p5))
  have h6p : 313 - 1 ≤ p6 ^ (2 * m.factorization p6) := le_trans (by decide) (le_trans h6ge (Nat.le_self_pow (by linarith only [he6]) p6))
  have hDm : (107 - 1) * (109 - 1) * (137 - 1) * 227 ^ 2 * (239 - 1) * (313 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU (by decide)

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro m hodd hc6 hge hp1d hp2d hgt2 hle2 hp3d hgt3 hle3 hm3 hm7 _h841 _h6889 _hs_e
    _hs3 _hs5 _hs7 _hs17 hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 107 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 107 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  have hp2_eq : p2 = 109 := by
    have hm2 := hmem_p (by norm_num) hp2d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hle : p2 ≤ 109 := by rcases hm2 with h | h | h | h | h | h <;> linarith only [h, hp1_eq, h12, h23, h34, h45, h56]
    have hgt : 107 < p2 := by linarith only [hp1_eq, h12]
    by_contra hne
    have h109 : 109 ≤ p2 := by
      by_contra! hlt
      have h108 : p2 = 108 := by omega
      rw [h108] at hp2
      exact absurd hp2 (by norm_num)
    omega
  have hp3_lo : 137 ≤ p3 := hgt2 p3 hp3 h3d (by linarith only [hp2_eq, h23])
  have hp3_hi : p3 ≤ 137 := by
    have hm3' := hmem_p (by norm_num) hp3d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm3'
    rcases hm3' with h | h | h | h | h | h <;> linarith only [h, hp1_eq, hp2_eq, h12, h23, h34, h45, h56]
  have hp3_eq : p3 = 137 := le_antisymm hp3_hi hp3_lo
  have hp4_lo : 173 ≤ p4 := hgt3 p4 hp4 h4d (by linarith only [hp3_eq, h34])
  have hp4_hi : p4 ≤ 241 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle3
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, hgtq, hqhi, hp1_eq, hp2_eq, hp3_eq, h12, h23, h34, h45, h56]
  have upper (x y z : ℕ) (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
      (h : 26 * (107 * 109 * 137 * x * y * z) < 27 * ((107-1) * (109-1) * (137-1) * (x-1) * (y-1) * (z-1)))
      (h4 : x ≤ p4) (h5 : y ≤ p5) (h6 : z ≤ p6) : False :=
    elim_upper_m6 (q1 := 107) (q2 := 109) (q3 := 137) hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) hx hy hz hp1_eq.ge hp2_eq.ge hp3_eq.ge h4 h5 h6 h
  have he1 : 2 ≤ m.factorization p1 := (hp1.pow_dvd_iff_le_factorization hm0).mp (hm7 p1 hp1 h1d (by rw [hp1_eq]; decide))
  have he2 : 2 ≤ m.factorization p2 := (hp2.pow_dvd_iff_le_factorization hm0).mp (hm3 p2 hp2 h2d (by rw [hp2_eq]))
  have he3 : 2 ≤ m.factorization p3 := (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 p3 hp3 h3d (by rw [hp3_eq]; decide))
  have high {p : ℕ} (hp : p.Prime) (hd : p ∣ m)
      (h : p = 239 ∨ p % 3 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) : 2 ≤ m.factorization p := by
    rcases h with rfl | h
    · have pos := (hp.dvd_iff_one_le_factorization hm0).mp hd
      by_contra! hlt
      have h1 : m.factorization 239 = 1 := by omega
      apply hs19
      apply dvd_sigma_of_factorization_eq hm0 hp h1
      rw [sigma_one_apply_prime_pow hp]
      norm_num [Finset.sum_range_succ]
    apply (hp.pow_dvd_iff_le_factorization hm0).mp
    exact h.elim (hm3 p hp hd) (hm7 p hp hd)
  have lower (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (h : 27 * (107^4 * 109^4 * 137^4 * x^2 * y^2 * z^2) ≤ 26 *
        ((107^4+107^3+107^2+107+1) * (109^4+109^3+109^2+109+1) * (137^4+137^3+137^2+137+1) * (x^2+x+1) * (y^2+y+1) * (z^2+z+1)))
      (h4 : p4 ≤ x) (h5 : p5 ≤ y) (h6 : p6 ≤ z) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by positivity) (by positivity) (by positivity)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (lo_mono hp4 (pos hp4 h4d) h4) (lo_mono hp5 (pos hp5 h5d) h5) (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict4 (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (r4 : x = 239 ∨ x % 3 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4)
      (h : 27 * (107^4 * 109^4 * 137^4 * x^4 * y^2 * z^2) ≤ 26 *
        ((107^4+107^3+107^2+107+1) * (109^4+109^3+109^2+109+1) * (137^4+137^3+137^2+137+1) * (x^4+x^3+x^2+x+1) * (y^2+y+1) * (z^2+z+1)))
      (h4 : p4 = x) (h5 : p5 ≤ y) (h6 : p6 ≤ z) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    have he4 := high hp4 h4d (by rw [h4]; exact r4)
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by positivity) (by positivity) (by positivity)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (show (x^4+x^3+x^2+x+1) * p4 ^ (2 * m.factorization p4) ≤ x^4 * sigma 1 (p4 ^ (2 * m.factorization p4)) by simpa only [h4] using lo_of_ge_2 hp4 he4)
      (lo_mono hp5 (pos hp5 h5d) h5) (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict5 (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
      (r5 : y = 239 ∨ y % 3 = 1 ∨ y % 7 = 2 ∨ y % 7 = 4)
      (h : 27 * (107^4 * 109^4 * 137^4 * x^2 * y^4 * z^2) ≤ 26 *
        ((107^4+107^3+107^2+107+1) * (109^4+109^3+109^2+109+1) * (137^4+137^3+137^2+137+1) * (x^2+x+1) * (y^4+y^3+y^2+y+1) * (z^2+z+1)))
      (h4 : p4 ≤ x) (h5 : p5 = y) (h6 : p6 ≤ z) : False := by
    have pos {p : ℕ} (hp : p.Prime) (hd : p ∣ m) := (hp.dvd_iff_one_le_factorization hm0).mp hd
    have he5 := high hp5 h5d (by rw [h5]; exact r5)
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by positivity) (by positivity) (by positivity)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (lo_mono hp4 (pos hp4 h4d) h4)
      (show (y^4+y^3+y^2+y+1) * p5 ^ (2 * m.factorization p5) ≤ y^4 * sigma 1 (p5 ^ (2 * m.factorization p5)) by simpa only [h5] using lo_of_ge_2 hp5 he5)
      (lo_mono hp6 (pos hp6 h6d) h6) h
  have strict456_227 (he4 : 2 ≤ m.factorization p4) (he5 : 2 ≤ m.factorization p5) (he6 : 2 ≤ m.factorization p6)
      (h4 : p4 = 227) (h5 : p5 = 239) (h6 : p6 = 313) : False :=
    close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (show (107^4+107^3+107^2+107+1) * p1 ^ (2 * m.factorization p1) ≤ 107^4 * sigma 1 (p1 ^ (2 * m.factorization p1)) by simpa only [hp1_eq] using lo_of_ge_2 hp1 he1)
      (show (109^4+109^3+109^2+109+1) * p2 ^ (2 * m.factorization p2) ≤ 109^4 * sigma 1 (p2 ^ (2 * m.factorization p2)) by simpa only [hp2_eq] using lo_of_ge_2 hp2 he2)
      (show (137^4+137^3+137^2+137+1) * p3 ^ (2 * m.factorization p3) ≤ 137^4 * sigma 1 (p3 ^ (2 * m.factorization p3)) by simpa only [hp3_eq] using lo_of_ge_2 hp3 he3)
      (show (227^4+227^3+227^2+227+1) * p4 ^ (2 * m.factorization p4) ≤ 227^4 * sigma 1 (p4 ^ (2 * m.factorization p4)) by simpa only [h4] using lo_of_ge_2 hp4 he4)
      (show (239^4+239^3+239^2+239+1) * p5 ^ (2 * m.factorization p5) ≤ 239^4 * sigma 1 (p5 ^ (2 * m.factorization p5)) by simpa only [h5] using lo_of_ge_2 hp5 he5)
      (show (313^4+313^3+313^2+313+1) * p6 ^ (2 * m.factorization p6) ≤ 313^4 * sigma 1 (p6 ^ (2 * m.factorization p6)) by simpa only [h6] using lo_of_ge_2 hp6 he6)
      (by decide)
  have gap173 {q : ℕ} (hq : q.Prime) (lt : 173 < q) : 179 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap179 {q : ℕ} (hq : q.Prime) (lt : 179 < q) : 181 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap181 {q : ℕ} (hq : q.Prime) (lt : 181 < q) : 191 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap191 {q : ℕ} (hq : q.Prime) (lt : 191 < q) : 193 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap193 {q : ℕ} (hq : q.Prime) (lt : 193 < q) : 197 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap197 {q : ℕ} (hq : q.Prime) (lt : 197 < q) : 199 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap199 {q : ℕ} (hq : q.Prime) (lt : 199 < q) : 211 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap211 {q : ℕ} (hq : q.Prime) (lt : 211 < q) : 223 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap223 {q : ℕ} (hq : q.Prime) (lt : 223 < q) : 227 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap227 {q : ℕ} (hq : q.Prime) (lt : 227 < q) : 229 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap229 {q : ℕ} (hq : q.Prime) (lt : 229 < q) : 233 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap233 {q : ℕ} (hq : q.Prime) (lt : 233 < q) : 239 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap239 {q : ℕ} (hq : q.Prime) (lt : 239 < q) : 241 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap241 {q : ℕ} (hq : q.Prime) (lt : 241 < q) : 251 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap251 {q : ℕ} (hq : q.Prime) (lt : 251 < q) : 257 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap257 {q : ℕ} (hq : q.Prime) (lt : 257 < q) : 263 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap263 {q : ℕ} (hq : q.Prime) (lt : 263 < q) : 269 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap269 {q : ℕ} (hq : q.Prime) (lt : 269 < q) : 271 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap271 {q : ℕ} (hq : q.Prime) (lt : 271 < q) : 277 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap277 {q : ℕ} (hq : q.Prime) (lt : 277 < q) : 281 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap281 {q : ℕ} (hq : q.Prime) (lt : 281 < q) : 283 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap283 {q : ℕ} (hq : q.Prime) (lt : 283 < q) : 293 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap293 {q : ℕ} (hq : q.Prime) (lt : 293 < q) : 307 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap307 {q : ℕ} (hq : q.Prime) (lt : 307 < q) : 311 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap311 {q : ℕ} (hq : q.Prime) (lt : 311 < q) : 313 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap313 {q : ℕ} (hq : q.Prime) (lt : 313 < q) : 317 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap317 {q : ℕ} (hq : q.Prime) (lt : 317 < q) : 331 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap331 {q : ℕ} (hq : q.Prime) (lt : 331 < q) : 337 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap337 {q : ℕ} (hq : q.Prime) (lt : 337 < q) : 347 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap347 {q : ℕ} (hq : q.Prime) (lt : 347 < q) : 349 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap349 {q : ℕ} (hq : q.Prime) (lt : 349 < q) : 353 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap353 {q : ℕ} (hq : q.Prime) (lt : 353 < q) : 359 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap359 {q : ℕ} (hq : q.Prime) (lt : 359 < q) : 367 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap367 {q : ℕ} (hq : q.Prime) (lt : 367 < q) : 373 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap373 {q : ℕ} (hq : q.Prime) (lt : 373 < q) : 379 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap379 {q : ℕ} (hq : q.Prime) (lt : 379 < q) : 383 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap383 {q : ℕ} (hq : q.Prime) (lt : 383 < q) : 389 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap389 {q : ℕ} (hq : q.Prime) (lt : 389 < q) : 397 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap397 {q : ℕ} (hq : q.Prime) (lt : 397 < q) : 401 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap401 {q : ℕ} (hq : q.Prime) (lt : 401 < q) : 409 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap409 {q : ℕ} (hq : q.Prime) (lt : 409 < q) : 419 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap421 {q : ℕ} (hq : q.Prime) (lt : 421 < q) : 431 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap431 {q : ℕ} (hq : q.Prime) (lt : 431 < q) : 433 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap433 {q : ℕ} (hq : q.Prime) (lt : 433 < q) : 439 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap439 {q : ℕ} (hq : q.Prime) (lt : 439 < q) : 443 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap443 {q : ℕ} (hq : q.Prime) (lt : 443 < q) : 449 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap449 {q : ℕ} (hq : q.Prime) (lt : 449 < q) : 457 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap457 {q : ℕ} (hq : q.Prime) (lt : 457 < q) : 461 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap467 {q : ℕ} (hq : q.Prime) (lt : 467 < q) : 479 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap479 {q : ℕ} (hq : q.Prime) (lt : 479 < q) : 487 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap487 {q : ℕ} (hq : q.Prime) (lt : 487 < q) : 491 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap491 {q : ℕ} (hq : q.Prime) (lt : 491 < q) : 499 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap503 {q : ℕ} (hq : q.Prime) (lt : 503 < q) : 509 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap523 {q : ℕ} (hq : q.Prime) (lt : 523 < q) : 541 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap547 {q : ℕ} (hq : q.Prime) (lt : 547 < q) : 557 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap557 {q : ℕ} (hq : q.Prime) (lt : 557 < q) : 563 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap563 {q : ℕ} (hq : q.Prime) (lt : 563 < q) : 569 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap577 {q : ℕ} (hq : q.Prime) (lt : 577 < q) : 587 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap593 {q : ℕ} (hq : q.Prime) (lt : 593 < q) : 599 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap607 {q : ℕ} (hq : q.Prime) (lt : 607 < q) : 613 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap619 {q : ℕ} (hq : q.Prime) (lt : 619 < q) : 631 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap631 {q : ℕ} (hq : q.Prime) (lt : 631 < q) : 641 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap653 {q : ℕ} (hq : q.Prime) (lt : 653 < q) : 659 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap659 {q : ℕ} (hq : q.Prime) (lt : 659 < q) : 661 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap677 {q : ℕ} (hq : q.Prime) (lt : 677 < q) : 683 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap683 {q : ℕ} (hq : q.Prime) (lt : 683 < q) : 691 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap733 {q : ℕ} (hq : q.Prime) (lt : 733 < q) : 739 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap787 {q : ℕ} (hq : q.Prime) (lt : 787 < q) : 797 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap811 {q : ℕ} (hq : q.Prime) (lt : 811 < q) : 821 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap839 {q : ℕ} (hq : q.Prime) (lt : 839 < q) : 853 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap853 {q : ℕ} (hq : q.Prime) (lt : 853 < q) : 857 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap887 {q : ℕ} (hq : q.Prime) (lt : 887 < q) : 907 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap929 {q : ℕ} (hq : q.Prime) (lt : 929 < q) : 937 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap977 {q : ℕ} (hq : q.Prime) (lt : 977 < q) : 983 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap983 {q : ℕ} (hq : q.Prime) (lt : 983 < q) : 991 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1021 {q : ℕ} (hq : q.Prime) (lt : 1021 < q) : 1031 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1039 {q : ℕ} (hq : q.Prime) (lt : 1039 < q) : 1049 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1069 {q : ℕ} (hq : q.Prime) (lt : 1069 < q) : 1087 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1223 {q : ℕ} (hq : q.Prime) (lt : 1223 < q) : 1229 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1307 {q : ℕ} (hq : q.Prime) (lt : 1307 < q) : 1319 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap1499 {q : ℕ} (hq : q.Prime) (lt : 1499 < q) : 1511 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap2113 {q : ℕ} (hq : q.Prime) (lt : 2113 < q) : 2129 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  have gap2447 {q : ℕ} (hq : q.Prime) (lt : 2447 < q) : 2459 ≤ q := by
    by_contra! h; interval_cases q <;> exact absurd hq (by norm_num)
  by_cases eq4 : p4 = 173
  · by_cases cut5 : 331 ≤ p5
    · have cut6 := gap331 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 173 331 337 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le179 := gap173 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 179
    · by_cases h6 : p6 ≤ 2447
      · exact strict5 173 179 2447 (by decide) (by decide) (by decide) (by decide) (by decide) eq4.le eq5 h6
      · exact upper 173 179 2459 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap2447 hp6 (lt_of_not_ge h6))
    have gt179 := lt_of_le_of_ne le179 (Ne.symm eq5)
    have le181 := gap179 hp5 gt179
    by_cases eq5 : p5 = 181
    · by_cases h6 : p6 ≤ 2113
      · exact lower 173 181 2113 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 181 2129 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap2113 hp6 (lt_of_not_ge h6))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
    have le191 := gap181 hp5 gt181
    by_cases eq5 : p5 = 191
    · by_cases h6 : p6 ≤ 1307
      · exact lower 173 191 1307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 191 1319 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1307 hp6 (lt_of_not_ge h6))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
    have le193 := gap191 hp5 gt191
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 1223
      · exact lower 173 193 1223 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 193 1229 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1223 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 1069
      · exact lower 173 197 1069 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 197 1087 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1069 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 1021
      · exact lower 173 199 1021 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 199 1031 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1021 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 787
      · exact lower 173 211 787 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 211 797 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap787 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 659
      · exact lower 173 223 659 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 223 661 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap659 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 619
      · exact lower 173 227 619 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 227 631 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap619 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 607
      · exact lower 173 229 607 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 229 613 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap607 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 577
      · exact lower 173 233 577 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 233 587 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap577 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 547
      · exact lower 173 239 547 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 239 557 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap547 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 523
      · exact lower 173 241 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 241 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 491
      · exact lower 173 251 491 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 251 499 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 467
      · exact lower 173 257 467 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 257 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 449
      · exact lower 173 263 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 263 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 433
      · exact lower 173 269 433 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 269 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 431
      · exact lower 173 271 431 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 271 433 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap431 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 409
      · exact lower 173 277 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 277 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 409
      · exact lower 173 281 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 281 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 401
      · exact lower 173 283 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 283 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    by_cases eq5 : p5 = 293
    · by_cases h6 : p6 ≤ 383
      · exact lower 173 293 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 293 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt293 := lt_of_le_of_ne le293 (Ne.symm eq5)
    have le307 := gap293 hp5 gt293
    by_cases eq5 : p5 = 307
    · by_cases h6 : p6 ≤ 359
      · exact lower 173 307 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 307 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt307 := lt_of_le_of_ne le307 (Ne.symm eq5)
    have le311 := gap307 hp5 gt307
    by_cases eq5 : p5 = 311
    · by_cases h6 : p6 ≤ 353
      · exact lower 173 311 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 311 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt311 := lt_of_le_of_ne le311 (Ne.symm eq5)
    have le313 := gap311 hp5 gt311
    by_cases eq5 : p5 = 313
    · by_cases h6 : p6 ≤ 353
      · exact lower 173 313 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 173 313 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt313 := lt_of_le_of_ne le313 (Ne.symm eq5)
    have le317 := gap313 hp5 gt313
    have eq5 : p5 = 317 := le_antisymm (le_of_not_gt fun h => cut5 (gap317 hp5 h)) le317
    by_cases h6 : p6 ≤ 349
    · exact lower 173 317 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 173 317 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap173 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 179
  · by_cases cut5 : 317 ≤ p5
    · have cut6 := gap317 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 179 317 331 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le181 := gap179 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 181
    · by_cases h6 : p6 ≤ 1499
      · exact lower 179 181 1499 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 181 1511 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1499 hp6 (lt_of_not_ge h6))
    have gt181 := lt_of_le_of_ne le181 (Ne.symm eq5)
    have le191 := gap181 hp5 gt181
    by_cases eq5 : p5 = 191
    · by_cases h6 : p6 ≤ 1039
      · exact lower 179 191 1039 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 191 1049 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap1039 hp6 (lt_of_not_ge h6))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
    have le193 := gap191 hp5 gt191
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 983
      · exact lower 179 193 983 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 193 991 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap983 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 887
      · exact lower 179 197 887 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 197 907 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap887 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 853
      · exact lower 179 199 853 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 199 857 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap853 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 683
      · exact lower 179 211 683 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 211 691 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap683 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 577
      · exact lower 179 223 577 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 223 587 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap577 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 557
      · exact lower 179 227 557 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 227 563 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap557 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 547
      · exact lower 179 229 547 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 229 557 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap547 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 523
      · exact lower 179 233 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 233 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 491
      · exact lower 179 239 491 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 239 499 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 487
      · exact lower 179 241 487 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 241 491 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap487 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 449
      · exact lower 179 251 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 251 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 433
      · exact lower 179 257 433 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 257 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 409
      · exact lower 179 263 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 263 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 401
      · exact lower 179 269 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 269 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 397
      · exact lower 179 271 397 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 271 401 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap397 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 383
      · exact lower 179 277 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 277 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 379
      · exact lower 179 281 379 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 281 383 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap379 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 373
      · exact lower 179 283 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 283 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    by_cases eq5 : p5 = 293
    · by_cases h6 : p6 ≤ 359
      · exact lower 179 293 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 293 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt293 := lt_of_le_of_ne le293 (Ne.symm eq5)
    have le307 := gap293 hp5 gt293
    by_cases eq5 : p5 = 307
    · by_cases h6 : p6 ≤ 337
      · exact lower 179 307 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 307 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt307 := lt_of_le_of_ne le307 (Ne.symm eq5)
    have le311 := gap307 hp5 gt307
    by_cases eq5 : p5 = 311
    · by_cases h6 : p6 ≤ 331
      · exact lower 179 311 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 179 311 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt311 := lt_of_le_of_ne le311 (Ne.symm eq5)
    have le313 := gap311 hp5 gt311
    have eq5 : p5 = 313 := le_antisymm (le_of_not_gt fun h => cut5 (gap313 hp5 h)) le313
    by_cases h6 : p6 ≤ 331
    · exact lower 179 313 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 179 313 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap179 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 181
  · by_cases cut5 : 317 ≤ p5
    · have cut6 := gap317 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 181 317 331 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le191 := gap181 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 191
    · by_cases h6 : p6 ≤ 977
      · exact lower 181 191 977 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 191 983 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap977 hp6 (lt_of_not_ge h6))
    have gt191 := lt_of_le_of_ne le191 (Ne.symm eq5)
    have le193 := gap191 hp5 gt191
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 929
      · exact lower 181 193 929 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 193 937 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap929 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 839
      · exact lower 181 197 839 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 197 853 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap839 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 811
      · exact lower 181 199 811 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 199 821 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap811 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 659
      · exact lower 181 211 659 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 211 661 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap659 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 563
      · exact lower 181 223 563 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 223 569 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap563 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 523
      · exact lower 181 227 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 227 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 523
      · exact lower 181 229 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 229 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 503
      · exact lower 181 233 503 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 233 509 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap503 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 479
      · exact lower 181 239 479 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 239 487 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap479 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 467
      · exact lower 181 241 467 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 241 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 439
      · exact lower 181 251 439 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 251 443 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap439 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 421
      · exact lower 181 257 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 257 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 401
      · exact lower 181 263 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 263 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 389
      · exact lower 181 269 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 269 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 389
      · exact lower 181 271 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 271 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 373
      · exact lower 181 277 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 277 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 367
      · exact lower 181 281 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 281 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 367
      · exact lower 181 283 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 283 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    by_cases eq5 : p5 = 293
    · by_cases h6 : p6 ≤ 349
      · exact lower 181 293 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 293 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
    have gt293 := lt_of_le_of_ne le293 (Ne.symm eq5)
    have le307 := gap293 hp5 gt293
    by_cases eq5 : p5 = 307
    · by_cases h6 : p6 ≤ 331
      · exact lower 181 307 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 307 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt307 := lt_of_le_of_ne le307 (Ne.symm eq5)
    have le311 := gap307 hp5 gt307
    by_cases eq5 : p5 = 311
    · by_cases h6 : p6 ≤ 317
      · exact lower 181 311 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 181 311 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt311 := lt_of_le_of_ne le311 (Ne.symm eq5)
    have le313 := gap311 hp5 gt311
    have eq5 : p5 = 313 := le_antisymm (le_of_not_gt fun h => cut5 (gap313 hp5 h)) le313
    by_cases h6 : p6 ≤ 317
    · exact lower 181 313 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 181 313 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap181 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 191
  · by_cases cut5 : 307 ≤ p5
    · have cut6 := gap307 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 191 307 311 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le193 := gap191 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 193
    · by_cases h6 : p6 ≤ 733
      · exact lower 191 193 733 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 193 739 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap733 hp6 (lt_of_not_ge h6))
    have gt193 := lt_of_le_of_ne le193 (Ne.symm eq5)
    have le197 := gap193 hp5 gt193
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 677
      · exact lower 191 197 677 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 197 683 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap677 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 653
      · exact lower 191 199 653 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 199 659 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap653 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 547
      · exact lower 191 211 547 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 211 557 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap547 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 479
      · exact lower 191 223 479 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 223 487 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap479 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 467
      · exact strict4 191 227 467 (by decide) (by decide) (by decide) (by decide) (by decide) eq4 eq5.le h6
      · exact upper 191 227 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 457
      · exact lower 191 229 457 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 229 461 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap457 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 443
      · exact lower 191 233 443 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 233 449 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap443 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 421
      · exact lower 191 239 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 239 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 409
      · exact lower 191 241 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 241 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 389
      · exact lower 191 251 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 251 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 373
      · exact lower 191 257 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 257 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 359
      · exact lower 191 263 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 263 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 353
      · exact lower 191 269 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 269 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 349
      · exact lower 191 271 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 271 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 337
      · exact lower 191 277 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 277 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 331
      · exact lower 191 281 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 281 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 331
      · exact lower 191 283 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 191 283 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    have eq5 : p5 = 293 := le_antisymm (le_of_not_gt fun h => cut5 (gap293 hp5 h)) le293
    by_cases h6 : p6 ≤ 317
    · exact lower 191 293 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 191 293 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap191 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 193
  · by_cases cut5 : 307 ≤ p5
    · have cut6 := gap307 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 193 307 311 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le197 := gap193 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 197
    · by_cases h6 : p6 ≤ 653
      · exact lower 193 197 653 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 197 659 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap653 hp6 (lt_of_not_ge h6))
    have gt197 := lt_of_le_of_ne le197 (Ne.symm eq5)
    have le199 := gap197 hp5 gt197
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 631
      · exact lower 193 199 631 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 199 641 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap631 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 523
      · exact lower 193 211 523 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 211 541 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap523 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 467
      · exact lower 193 223 467 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 223 479 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap467 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 449
      · exact lower 193 227 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 227 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 443
      · exact lower 193 229 443 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 229 449 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap443 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 433
      · exact strict4 193 233 433 (by decide) (by decide) (by decide) (by decide) (by decide) eq4 eq5.le h6
      · exact upper 193 233 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 409
      · exact lower 193 239 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 239 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 401
      · exact lower 193 241 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 241 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 379
      · exact lower 193 251 379 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 251 383 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap379 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 367
      · exact lower 193 257 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 257 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 353
      · exact lower 193 263 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 263 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 337
      · exact lower 193 269 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 269 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 337
      · exact lower 193 271 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 271 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 331
      · exact lower 193 277 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 277 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 317
      · exact lower 193 281 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 281 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    by_cases eq5 : p5 = 283
    · by_cases h6 : p6 ≤ 317
      · exact lower 193 283 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 193 283 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt283 := lt_of_le_of_ne le283 (Ne.symm eq5)
    have le293 := gap283 hp5 gt283
    have eq5 : p5 = 293 := le_antisymm (le_of_not_gt fun h => cut5 (gap293 hp5 h)) le293
    by_cases h6 : p6 ≤ 313
    · exact lower 193 293 313 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 193 293 317 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap193 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 197
  · by_cases cut5 : 293 ≤ p5
    · have cut6 := gap293 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 197 293 307 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le199 := gap197 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 199
    · by_cases h6 : p6 ≤ 593
      · exact lower 197 199 593 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 199 599 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap593 hp6 (lt_of_not_ge h6))
    have gt199 := lt_of_le_of_ne le199 (Ne.symm eq5)
    have le211 := gap199 hp5 gt199
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 503
      · exact lower 197 211 503 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 211 509 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap503 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 449
      · exact lower 197 223 449 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 223 457 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap449 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 433
      · exact lower 197 227 433 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 227 439 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap433 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 421
      · exact lower 197 229 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 229 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 409
      · exact lower 197 233 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 233 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 389
      · exact lower 197 239 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 239 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 389
      · exact lower 197 241 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 241 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 367
      · exact lower 197 251 367 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 251 373 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap367 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 353
      · exact lower 197 257 353 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 257 359 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap353 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 337
      · exact lower 197 263 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 263 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 331
      · exact lower 197 269 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 269 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 331
      · exact lower 197 271 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 271 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 317
      · exact lower 197 277 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 277 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 317
      · exact lower 197 281 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 197 281 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    have eq5 : p5 = 283 := le_antisymm (le_of_not_gt fun h => cut5 (gap283 hp5 h)) le283
    by_cases h6 : p6 ≤ 313
    · exact lower 197 283 313 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 197 283 317 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap197 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 199
  · by_cases cut5 : 293 ≤ p5
    · have cut6 := gap293 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 199 293 307 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le211 := gap199 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 211
    · by_cases h6 : p6 ≤ 491
      · exact lower 199 211 491 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 211 499 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap491 hp6 (lt_of_not_ge h6))
    have gt211 := lt_of_le_of_ne le211 (Ne.symm eq5)
    have le223 := gap211 hp5 gt211
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 439
      · exact lower 199 223 439 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 223 443 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap439 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 421
      · exact lower 199 227 421 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 227 431 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap421 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 409
      · exact lower 199 229 409 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 229 419 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap409 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 401
      · exact lower 199 233 401 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 233 409 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap401 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 383
      · exact lower 199 239 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 239 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 383
      · exact lower 199 241 383 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 241 389 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap383 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 359
      · exact lower 199 251 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 251 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 347
      · exact lower 199 257 347 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 257 349 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap347 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 337
      · exact lower 199 263 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 263 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 317
      · exact lower 199 269 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 269 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 317
      · exact lower 199 271 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 271 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 317
      · exact lower 199 277 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 277 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    by_cases eq5 : p5 = 281
    · by_cases h6 : p6 ≤ 311
      · exact lower 199 281 311 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 199 281 313 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap311 hp6 (lt_of_not_ge h6))
    have gt281 := lt_of_le_of_ne le281 (Ne.symm eq5)
    have le283 := gap281 hp5 gt281
    have eq5 : p5 = 283 := le_antisymm (le_of_not_gt fun h => cut5 (gap283 hp5 h)) le283
    by_cases h6 : p6 ≤ 307
    · exact lower 199 283 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 199 283 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap199 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 211
  · by_cases cut5 : 283 ≤ p5
    · have cut6 := gap283 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 211 283 293 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le223 := gap211 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 223
    · by_cases h6 : p6 ≤ 389
      · exact lower 211 223 389 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 223 397 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap389 hp6 (lt_of_not_ge h6))
    have gt223 := lt_of_le_of_ne le223 (Ne.symm eq5)
    have le227 := gap223 hp5 gt223
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 373
      · exact lower 211 227 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 227 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 373
      · exact lower 211 229 373 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 229 379 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap373 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 359
      · exact lower 211 233 359 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 233 367 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap359 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 349
      · exact lower 211 239 349 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 239 353 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap349 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 337
      · exact lower 211 241 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 241 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 317
      · exact lower 211 251 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 251 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 317
      · exact lower 211 257 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 257 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 307
      · exact lower 211 263 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 263 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    by_cases eq5 : p5 = 269
    · by_cases h6 : p6 ≤ 293
      · exact lower 211 269 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 269 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt269 := lt_of_le_of_ne le269 (Ne.symm eq5)
    have le271 := gap269 hp5 gt269
    by_cases eq5 : p5 = 271
    · by_cases h6 : p6 ≤ 293
      · exact lower 211 271 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 271 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt271 := lt_of_le_of_ne le271 (Ne.symm eq5)
    have le277 := gap271 hp5 gt271
    by_cases eq5 : p5 = 277
    · by_cases h6 : p6 ≤ 283
      · exact lower 211 277 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 211 277 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt277 := lt_of_le_of_ne le277 (Ne.symm eq5)
    have le281 := gap277 hp5 gt277
    have eq5 : p5 = 281 := le_antisymm (le_of_not_gt fun h => cut5 (gap281 hp5 h)) le281
    by_cases h6 : p6 ≤ 283
    · exact lower 211 281 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 211 281 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap211 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 223
  · by_cases cut5 : 271 ≤ p5
    · have cut6 := gap271 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 223 271 277 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le227 := gap223 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 227
    · by_cases h6 : p6 ≤ 337
      · exact lower 223 227 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 227 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt227 := lt_of_le_of_ne le227 (Ne.symm eq5)
    have le229 := gap227 hp5 gt227
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 337
      · exact lower 223 229 337 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 229 347 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap337 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 331
      · exact lower 223 233 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 233 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 317
      · exact lower 223 239 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 239 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 317
      · exact lower 223 241 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 241 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 293
      · exact lower 223 251 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 251 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 293
      · exact lower 223 257 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 257 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 283
      · exact lower 223 263 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 223 263 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    have eq5 : p5 = 269 := le_antisymm (le_of_not_gt fun h => cut5 (gap269 hp5 h)) le269
    by_cases h6 : p6 ≤ 277
    · exact lower 223 269 277 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 223 269 281 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap223 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 227
  · by_cases cut5 : 271 ≤ p5
    · have cut6 := gap271 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 227 271 277 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le229 := gap227 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 229
    · by_cases h6 : p6 ≤ 331
      · exact lower 227 229 331 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 229 337 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap331 hp6 (lt_of_not_ge h6))
    have gt229 := lt_of_le_of_ne le229 (Ne.symm eq5)
    have le233 := gap229 hp5 gt229
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 317
      · exact lower 227 233 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 233 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 313
      · by_cases h6l : p6 ≤ 311
        · exact lower 227 239 311 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6l
        · have h6ge : 313 ≤ p6 := gap311 hp6 (lt_of_not_ge h6l)
          have h6eq : p6 = 313 := le_antisymm h6 h6ge
          have hpos4 := (hp4.dvd_iff_one_le_factorization hm0).mp h4d
          by_cases hfa4 : m.factorization p4 = 1
          · exact elim_upper_e1_p4 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf hp1_eq hp2_eq hp3_eq eq4 hfa4 eq5.ge h6ge
          · have he4 : 2 ≤ m.factorization p4 := by omega
            have he5 := high hp5 h5d (by rw [eq5]; decide)
            have he6 := high hp6 h6d (by rw [h6eq]; decide)
            exact strict456_227 he4 he5 he6 eq4 eq5 h6eq
      · exact upper 227 239 317 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap313 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 307
      · exact lower 227 241 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 241 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 293
      · exact lower 227 251 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 251 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 283
      · exact lower 227 257 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 257 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    by_cases eq5 : p5 = 263
    · by_cases h6 : p6 ≤ 277
      · exact lower 227 263 277 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 227 263 281 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h6))
    have gt263 := lt_of_le_of_ne le263 (Ne.symm eq5)
    have le269 := gap263 hp5 gt263
    have eq5 : p5 = 269 := le_antisymm (le_of_not_gt fun h => cut5 (gap269 hp5 h)) le269
    by_cases h6 : p6 ≤ 271
    · exact lower 227 269 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 227 269 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap227 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 229
  · by_cases cut5 : 269 ≤ p5
    · have cut6 := gap269 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 229 269 271 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le233 := gap229 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 233
    · by_cases h6 : p6 ≤ 317
      · exact lower 229 233 317 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 233 331 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap317 hp6 (lt_of_not_ge h6))
    have gt233 := lt_of_le_of_ne le233 (Ne.symm eq5)
    have le239 := gap233 hp5 gt233
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 307
      · exact lower 229 239 307 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 239 311 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap307 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 293
      · exact lower 229 241 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 241 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 283
      · exact lower 229 251 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 251 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 283
      · exact lower 229 257 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 229 257 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    have eq5 : p5 = 263 := le_antisymm (le_of_not_gt fun h => cut5 (gap263 hp5 h)) le263
    by_cases h6 : p6 ≤ 271
    · exact lower 229 263 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 229 263 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap229 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 233
  · by_cases cut5 : 269 ≤ p5
    · have cut6 := gap269 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 233 269 271 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le239 := gap233 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 239
    · by_cases h6 : p6 ≤ 293
      · exact lower 233 239 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 239 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt239 := lt_of_le_of_ne le239 (Ne.symm eq5)
    have le241 := gap239 hp5 gt239
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 293
      · exact lower 233 241 293 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 241 307 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap293 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 283
      · exact lower 233 251 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 251 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    by_cases eq5 : p5 = 257
    · by_cases h6 : p6 ≤ 277
      · exact lower 233 257 277 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 233 257 281 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap277 hp6 (lt_of_not_ge h6))
    have gt257 := lt_of_le_of_ne le257 (Ne.symm eq5)
    have le263 := gap257 hp5 gt257
    have eq5 : p5 = 263 := le_antisymm (le_of_not_gt fun h => cut5 (gap263 hp5 h)) le263
    by_cases h6 : p6 ≤ 269
    · exact lower 233 263 269 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 233 263 271 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap233 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  by_cases eq4 : p4 = 239
  · by_cases cut5 : 263 ≤ p5
    · have cut6 := gap263 hp6 (lt_of_le_of_lt cut5 h56)
      exact upper 239 263 269 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
    have le241 := gap239 hp5 (lt_of_eq_of_lt eq4.symm h45)
    by_cases eq5 : p5 = 241
    · by_cases h6 : p6 ≤ 283
      · exact lower 239 241 283 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 239 241 293 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap283 hp6 (lt_of_not_ge h6))
    have gt241 := lt_of_le_of_ne le241 (Ne.symm eq5)
    have le251 := gap241 hp5 gt241
    by_cases eq5 : p5 = 251
    · by_cases h6 : p6 ≤ 271
      · exact lower 239 251 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
      · exact upper 239 251 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
    have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
    have le257 := gap251 hp5 gt251
    have eq5 : p5 = 257 := le_antisymm (le_of_not_gt fun h => cut5 (gap257 hp5 h)) le257
    by_cases h6 : p6 ≤ 269
    · exact lower 239 257 269 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 239 257 271 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap269 hp6 (lt_of_not_ge h6))
  have hp4_lo := gap239 hp4 (lt_of_le_of_ne hp4_lo (Ne.symm eq4))
  have eq4 : p4 = 241 := le_antisymm hp4_hi hp4_lo
  by_cases cut5 : 263 ≤ p5
  · have cut6 := gap263 hp6 (lt_of_le_of_lt cut5 h56)
    exact upper 241 263 269 (by decide) (by decide) (by decide) (by decide) eq4.ge cut5 cut6
  have le251 := gap241 hp5 (lt_of_eq_of_lt eq4.symm h45)
  by_cases eq5 : p5 = 251
  · by_cases h6 : p6 ≤ 271
    · exact lower 241 251 271 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
    · exact upper 241 251 277 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap271 hp6 (lt_of_not_ge h6))
  have gt251 := lt_of_le_of_ne le251 (Ne.symm eq5)
  have le257 := gap251 hp5 gt251
  have eq5 : p5 = 257 := le_antisymm (le_of_not_gt fun h => cut5 (gap257 hp5 h)) le257
  by_cases h6 : p6 ≤ 263
  · exact lower 241 257 263 (by decide) (by decide) (by decide) (by decide) eq4.le eq5.le h6
  · exact upper 241 257 269 (by decide) (by decide) (by decide) (by decide) eq4.ge eq5.ge (gap263 hp6 (lt_of_not_ge h6))
