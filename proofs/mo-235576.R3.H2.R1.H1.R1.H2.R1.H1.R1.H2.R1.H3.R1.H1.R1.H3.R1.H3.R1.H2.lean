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

private lemma sigma_p2e_upper {p e : ℕ} (hp : p.Prime) :
    (p - 1) * sigma 1 (p ^ (2 * e)) ≤ p * p ^ (2 * e) := by
  rw [mul_sub_one_sigma_prime_pow p (2 * e) hp, pow_succ']
  exact Nat.sub_le _ _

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

private lemma up_exact1 {p e : ℕ} (hp : p.Prime) (he : e = 1) :
    p ^ 2 * sigma 1 (p ^ (2 * e)) ≤ (p ^ 2 + p + 1) * p ^ (2 * e) := by
  subst he
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.zero_add, pow_zero, pow_one, mul_one]
  ring_nf; exact le_rfl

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

private lemma lo_e1 {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    (p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 2 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, mul_one] at h
  ring_nf at h ⊢; exact h

private lemma lo_e2 {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * p ^ (2 * e) ≤ p ^ 4 * sigma 1 (p ^ (2 * e)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  simp only [Nat.zero_add, pow_zero, pow_one, show (2 : ℕ) * 2 = 4 by rfl] at h
  ring_nf at h ⊢; exact h

private lemma quad_ratio_mono {a b : ℕ} (hab : a ≤ b) :
    (b ^ 2 + b + 1) * a ^ 2 ≤ b ^ 2 * (a ^ 2 + a + 1) := by
  have a1 : b * a ^ 2 ≤ b ^ 2 * a := by
    calc b * a ^ 2 = (b * a) * a := by ring
      _ ≤ (b * b) * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left b hab)
      _ = b ^ 2 * a := by ring
  have a2 : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
  linarith only [a1, a2]

private lemma lo_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : N0 * B0 ≤ D0 * S0) (h1 : num * B1 ≤ den * S1) :
    (N0 * num) * (B0 * B1) ≤ (D0 * den) * (S0 * S1) := by
  calc (N0 * num) * (B0 * B1) = (N0 * B0) * (num * B1) := by ring
    _ ≤ (D0 * S0) * (den * S1) := Nat.mul_le_mul h0 h1
    _ = (D0 * den) * (S0 * S1) := by ring

private lemma up_step {N0 D0 B0 S0 num den B1 S1 : ℕ}
    (h0 : D0 * S0 ≤ N0 * B0) (h1 : den * S1 ≤ num * B1) :
    (D0 * den) * (S0 * S1) ≤ (N0 * num) * (B0 * B1) := by
  calc (D0 * den) * (S0 * S1) = (D0 * S0) * (den * S1) := by ring
    _ ≤ (N0 * B0) * (num * B1) := Nat.mul_le_mul h0 h1
    _ = (N0 * num) * (B0 * B1) := by ring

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
      (le_trans hle1 (Nat.le_self_pow (by omega) p1))
  have h2p : q2 - 1 ≤ p2 ^ (2 * m.factorization p2) :=
    le_trans (Nat.sub_le q2 1) (le_trans hle2 (Nat.le_self_pow (by omega) p2))
  have h3p : q3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
    le_trans (Nat.sub_le q3 1) (le_trans hle3 (Nat.le_self_pow (by omega) p3))
  have h4p : q4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
    le_trans (Nat.sub_le q4 1) (le_trans hle4 (Nat.le_self_pow (by omega) p4))
  have h5p : q5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
    le_trans (Nat.sub_le q5 1) (le_trans hle5 (Nat.le_self_pow (by omega) p5))
  have h6p : q6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
    le_trans (Nat.sub_le q6 1) (le_trans hle6 (Nat.le_self_pow (by omega) p6))
  have hDm : (q1 - 1) * (q2 - 1) * (q3 - 1) * (q4 - 1) * (q5 - 1) * (q6 - 1) < m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
      (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
        h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
      h6p (pow_pos hp6.pos _)
  exact elim_upper27 heq hm0 hDm hU hrat

private def modPowAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e == 0 then 1 % m
    else
      let half := modPowAux a m fuel (e / 2)
      let sq := (half * half) % m
      if e % 2 == 0 then sq else (sq * a) % m

private lemma modPowAux_cast (a m : ℕ) :
    ∀ fuel e : ℕ, e < 2 ^ fuel → ((modPowAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowAux]
  | succ fuel ih =>
    intro e he
    unfold modPowAux
    split_ifs with h0 hev
    · simp only [beq_iff_eq] at h0; subst h0; simp
    · simp only [beq_iff_eq] at hev
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have h2 : e / 2 + e / 2 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hhalf, ← pow_add, h2]
    · simp only [beq_iff_eq] at hev
      have hhalf : e / 2 < 2 ^ fuel := by rw [pow_succ] at he; omega
      have h2 : e / 2 + e / 2 + 1 = e := by omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        ih (e / 2) hhalf, ← pow_add, ← pow_succ, h2]

private lemma euler_bad_991 : (3 : ZMod 991) ^ ((991 - 1) / 2) ≠ 1 := by
  have : NeZero 991 := ⟨by decide⟩
  have hcast := modPowAux_cast 3 991 10 ((991 - 1) / 2) (by decide)
  have hval : modPowAux 3 991 10 ((991 - 1) / 2) = 990 := by decide
  rw [hval] at hcast
  intro h
  change ((3 : ℕ) : ZMod 991) ^ ((991 - 1) / 2) = 1 at h
  rw [← hcast] at h
  change ((990 : ℕ) : ZMod 991) = ((1 : ℕ) : ZMod 991) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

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

private def hasSmallDiv (n : ℕ) : List ℕ → Bool
  | [] => false
  | d :: ds => (d < n && n % d == 0) || hasSmallDiv n ds

private lemma not_prime_of_hasSmallDiv {n : ℕ} {ds : List ℕ}
    (h : hasSmallDiv n ds = true) (hds : ∀ d ∈ ds, 2 ≤ d) : ¬ n.Prime := by
  induction ds with
  | nil => simp [hasSmallDiv] at h
  | cons d ds ih =>
    simp only [hasSmallDiv, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨hlt, hmod⟩ | hrest
    · intro hp
      have hd2 : 2 ≤ d := hds d (by simp)
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact ih hrest (fun x hx => hds x (by simp [hx]))

private def smallDivs17 : List ℕ := [2, 3, 5, 7, 11, 13, 17]
private def p6SmallDivs : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private lemma smallDivs17_ge2 : ∀ d ∈ smallDivs17, 2 ≤ d := by decide
private lemma p6SmallDivs_ge2 : ∀ d ∈ p6SmallDivs, 2 ≤ d := by decide

private def P293 : List ℕ :=
  [131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private def P2 : List ℕ := P293.filter (· ≤ 163)
private def P3 : List ℕ := P293.filter (· ≤ 179)
private def P4 : List ℕ := P293.filter (· ≤ 199)

private lemma all_P293_ok :
    (List.range 163).all (fun i => P293.contains (131 + i) || hasSmallDiv (131 + i) smallDivs17) = true := by
  decide

private lemma mem_P293 {p : ℕ} (hp : p.Prime) (hlo : 131 ≤ p) (hhi : p ≤ 293) : p ∈ P293 := by
  have hi : p - 131 ∈ List.range 163 := List.mem_range.mpr (by omega)
  have h := (List.all_eq_true.mp all_P293_ok) (p - 131) hi
  have heq : 131 + (p - 131) = p := by omega
  rw [heq] at h
  simp only [Bool.or_eq_true] at h
  rcases h with hmem | hdiv
  · exact List.contains_iff_mem.mp hmem
  · exact absurd hp (not_prime_of_hasSmallDiv hdiv smallDivs17_ge2)

private def isForced2 (p : ℕ) : Bool :=
  p == 113 || p % 3 == 1 || p % 7 == 2 || p % 7 == 4

private def loN (p : ℕ) : ℕ :=
  if isForced2 p then p ^ 4 + p ^ 3 + p ^ 2 + p + 1 else p ^ 2 + p + 1

private def loD (p : ℕ) : ℕ :=
  if isForced2 p then p ^ 4 else p ^ 2

private lemma loD_pos {p : ℕ} (hp : p.Prime) : 0 < loD p := by
  unfold loD
  split_ifs <;> exact pow_pos hp.pos _

private lemma lo_bound_prime {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m)
    (he113 : p = 113 → 2 ≤ m.factorization p)
    (hm3 : ∀ q : ℕ, q.Prime → q ∣ m → q % 3 = 1 → q ^ 2 ∣ m)
    (hm7 : ∀ q : ℕ, q.Prime → q ∣ m → (q % 7 = 2 ∨ q % 7 = 4) → q ^ 2 ∣ m) :
    loN p * p ^ (2 * m.factorization p) ≤ loD p * sigma 1 (p ^ (2 * m.factorization p)) := by
  unfold loN loD
  split_ifs with hf
  · have he2 : 2 ≤ m.factorization p := by
      unfold isForced2 at hf
      simp only [Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with ((h113 | h3) | h72) | h74
      · exact he113 h113
      · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm3 p hp hd h3)
      · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inl h72))
      · exact (hp.pow_dvd_iff_le_factorization hm0).mp (hm7 p hp hd (Or.inr h74))
    exact lo_e2 hp he2
  · have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
    exact lo_e1 hp he1

private def survivors : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(131, 137, 139, 167, 1571),
   (131, 137, 139, 277, 331),
   (131, 137, 149, 211, 421),
   (131, 151, 157, 181, 383)]

private def checkP6 (L5 D5 p2 p3 p4 p5 : ℕ) (S : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u ≤ p5 then true
    else if decide (27 * (D5 * u ^ 2) ≤ 26 * (L5 * (u ^ 2 + u + 1))) then true
    else if hasSmallDiv u p6SmallDivs then checkP6 L5 D5 p2 p3 p4 p5 S fuel (u - 1)
    else if S.contains (p2, p3, p4, p5, u) then checkP6 L5 D5 p2 p3 p4 p5 S fuel (u - 1)
    else false

private lemma mem_of_checkP6 {L5 D5 p2 p3 p4 p5 p6 : ℕ} {S : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hp6 : p6.Prime) (h56 : p5 < p6)
    (hlo : 26 * (L5 * (p6 ^ 2 + p6 + 1)) < 27 * (D5 * p6 ^ 2)) :
    ∀ fuel u : ℕ, p6 ≤ u → checkP6 L5 D5 p2 p3 p4 p5 S fuel u = true →
      (p2, p3, p4, p5, p6) ∈ S := by
  intro fuel
  induction fuel with
  | zero =>
    intro u _ h
    simp [checkP6] at h
  | succ fuel ih =>
    intro u hle h
    unfold checkP6 at h
    split_ifs at h with hup hlb hdiv hmem
    · omega
    · simp only [decide_eq_true_eq] at hlb
      have hq := quad_ratio_mono hle
      have h1 : 27 * (D5 * u ^ 2) * p6 ^ 2 ≤ 26 * (L5 * (u ^ 2 + u + 1)) * p6 ^ 2 :=
        Nat.mul_le_mul_right _ hlb
      have h2 : 26 * (L5 * (u ^ 2 + u + 1)) * p6 ^ 2 ≤
          26 * (L5 * (p6 ^ 2 + p6 + 1)) * u ^ 2 := by
        calc 26 * (L5 * (u ^ 2 + u + 1)) * p6 ^ 2
            = (26 * L5) * ((u ^ 2 + u + 1) * p6 ^ 2) := by ring
          _ ≤ (26 * L5) * (u ^ 2 * (p6 ^ 2 + p6 + 1)) := Nat.mul_le_mul_left _ hq
          _ = 26 * (L5 * (p6 ^ 2 + p6 + 1)) * u ^ 2 := by ring
      have h3 : 26 * (L5 * (p6 ^ 2 + p6 + 1)) * u ^ 2 < 27 * (D5 * p6 ^ 2) * u ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hlo (pow_pos (lt_of_lt_of_le hp6.pos hle) 2)
      have h4 : 27 * (D5 * u ^ 2) * p6 ^ 2 = 27 * (D5 * p6 ^ 2) * u ^ 2 := by ring
      omega
    · have hne : p6 ≠ u := fun heq => not_prime_of_hasSmallDiv hdiv p6SmallDivs_ge2 (heq ▸ hp6)
      exact ih (u - 1) (by omega) h
    · by_cases heq : p6 = u
      · rw [heq]; exact List.contains_iff_mem.mp hmem
      · exact ih (u - 1) (by omega) h

private def check4 (p2 p3 p4 p5 : ℕ) : Bool :=
  let U5 := 113 * p2 * p3 * p4 * p5
  let V5 := 112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)
  if 26 * U5 * (p5 + 2) < 27 * V5 * (p5 + 1) then true
  else
    let L5 := loN 113 * loN p2 * loN p3 * loN p4 * loN p5
    let D5 := loD 113 * loD p2 * loD p3 * loD p4 * loD p5
    if 27 * D5 ≤ 26 * L5 then true
    else
      let num := 27 * V5
      let prod := 26 * U5
      if num ≤ prod then false
      else checkP6 L5 D5 p2 p3 p4 p5 survivors 10 (num / (num - prod))

private def checkAll : Bool :=
  P2.all fun p2 =>
    P3.all fun p3 =>
      if p2 < p3 then
        P4.all fun p4 =>
          if p3 < p4 then
            P293.all fun p5 =>
              if p4 < p5 then check4 p2 p3 p4 p5 else true
          else true
      else true

private lemma checkAll_true : checkAll = true := by decide

private lemma gap_131_137 {q : ℕ} (hq : q.Prime) (h : 131 < q) : 137 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_137_139 {q : ℕ} (hq : q.Prime) (h : 137 < q) : 139 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_163_167 {q : ℕ} (hq : q.Prime) (h : 163 < q) : 167 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_167_173 {q : ℕ} (hq : q.Prime) (h : 167 < q) : 173 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_173_179 {q : ℕ} (hq : q.Prime) (h : 173 < q) : 179 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_179_181 {q : ℕ} (hq : q.Prime) (h : 179 < q) : 181 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_181_191 {q : ℕ} (hq : q.Prime) (h : 181 < q) : 191 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_191_193 {q : ℕ} (hq : q.Prime) (h : 191 < q) : 193 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by norm_num)

private lemma gap_193_197 {q : ℕ} (hq : q.Prime) (h : 193 < q) : 197 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_199_211 {q : ℕ} (hq : q.Prime) (h : 199 < q) : 211 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_211_223 {q : ℕ} (hq : q.Prime) (h : 211 < q) : 223 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_223_227 {q : ℕ} (hq : q.Prime) (h : 223 < q) : 227 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_293_307 {q : ℕ} (hq : q.Prime) (h : 293 < q) : 307 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gap_307_311 {q : ℕ} (hq : q.Prime) (h : 307 < q) : 311 ≤ q := by
  by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by norm_num)

private lemma close_split_p2 {m p3 p4 p5 p6 : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h23 : 131 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {113, 131, p3, p4, p5, p6})
    (he1 : 2 ≤ m.factorization 113) (he3 : 2 ≤ m.factorization p3)
    (he4 : 2 ≤ m.factorization p4) (he5 : 2 ≤ m.factorization p5)
    (he6 : 1 ≤ m.factorization p6)
    (hlo_ok : 27 * (113 ^ 4 * 131 ^ 4 * p3 ^ 4 * p4 ^ 4 * p5 ^ 4 * p6 ^ 2) ≤
      26 * ((113 ^ 4 + 113 ^ 3 + 113 ^ 2 + 113 + 1) * (131 ^ 4 + 131 ^ 3 + 131 ^ 2 + 131 + 1) *
        (p3 ^ 4 + p3 ^ 3 + p3 ^ 2 + p3 + 1) * (p4 ^ 4 + p4 ^ 3 + p4 ^ 2 + p4 + 1) *
        (p5 ^ 4 + p5 ^ 3 + p5 ^ 2 + p5 + 1) * (p6 ^ 2 + p6 + 1)))
    (hup_ok : 26 * (113 * (131 ^ 2 + 131 + 1) * p3 * p4 * p5 * p6) <
      27 * (112 * 131 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) : False := by
  have hp1 : Nat.Prime 113 := by norm_num
  have hp2 : Nat.Prime 131 := by norm_num
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 (by decide) h23 h34 h45 h56 hpf
  have he2_1 : 1 ≤ m.factorization 131 :=
    (hp2.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  by_cases he2 : m.factorization 131 = 1
  · have hu1 := up_mono (e := m.factorization 113) hp1 (by decide : 1 < 113) le_rfl
    have hu2 := up_exact1 hp2 he2
    have hu3 := up_mono (e := m.factorization p3) hp3 hp3.one_lt le_rfl
    have hu4 := up_mono (e := m.factorization p4) hp4 hp4.one_lt le_rfl
    have hu5 := up_mono (e := m.factorization p5) hp5 hp5.one_lt le_rfl
    have hu6 := up_mono (e := m.factorization p6) hp6 hp6.one_lt le_rfl
    have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
    rw [← hmsq, ← hs0] at hU
    have h1p : 112 < 113 ^ (2 * m.factorization 113) :=
      lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 113)
    have h2p : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) := by rw [he2]
    have h3p : p3 - 1 ≤ p3 ^ (2 * m.factorization p3) :=
      le_trans (Nat.sub_le p3 1) (Nat.le_self_pow (by omega) p3)
    have h4p : p4 - 1 ≤ p4 ^ (2 * m.factorization p4) :=
      le_trans (Nat.sub_le p4 1) (Nat.le_self_pow (by omega) p4)
    have h5p : p5 - 1 ≤ p5 ^ (2 * m.factorization p5) :=
      le_trans (Nat.sub_le p5 1) (Nat.le_self_pow (by omega) p5)
    have h6p : p6 - 1 ≤ p6 ^ (2 * m.factorization p6) :=
      le_trans (Nat.sub_le p6 1) (Nat.le_self_pow (by omega) p6)
    have hDm : 112 * 131 ^ 2 * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1) < m ^ 2 := by
      rw [hmsq]
      exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
        (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
          h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
        h6p (pow_pos hp6.pos _)
    exact elim_upper27 heq hm0 hDm hU hup_ok
  · have he2_2 : 2 ≤ m.factorization 131 := by omega
    have hl1 := lo_e2 hp1 he1
    have hl2 := lo_e2 hp2 he2_2
    have hl3 := lo_e2 hp3 he3
    have hl4 := lo_e2 hp4 he4
    have hl5 := lo_e2 hp5 he5
    have hl6 := lo_e1 hp6 he6
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
    rw [← hmsq, ← hs0] at hL
    have hDpos : 0 < 113 ^ 4 * 131 ^ 4 * p3 ^ 4 * p4 ^ 4 * p5 ^ 4 * p6 ^ 2 := by
      have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos
      positivity
    exact elim_lower27 hDpos heq hm0 hL hlo_ok

private lemma close_case1 {m : ℕ} (hm0 : m ≠ 0)
    (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hpf : m.primeFactors = {113, 131, 137, 139, 167, 1571})
    (he1 : 2 ≤ m.factorization 113) (he3 : 2 ≤ m.factorization 137)
    (he4 : 2 ≤ m.factorization 139) : False := by
  have hp1 : Nat.Prime 113 := by norm_num
  have hp2 : Nat.Prime 131 := by norm_num
  have hp3 : Nat.Prime 137 := by norm_num
  have hp4 : Nat.Prime 139 := by norm_num
  have hp5 : Nat.Prime 167 := by norm_num
  have hp6 : Nat.Prime 1571 := by norm_num
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6
    (by decide) (by decide) (by decide) (by decide) (by decide) hpf
  have he2_1 : 1 ≤ m.factorization 131 :=
    (hp2.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he5_1 : 1 ≤ m.factorization 167 :=
    (hp5.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  have he6_1 : 1 ≤ m.factorization 1571 :=
    (hp6.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  by_cases he2 : m.factorization 131 = 1
  · by_cases he5 : m.factorization 167 = 1
    · have hu1 := up_mono (e := m.factorization 113) hp1 (by decide : 1 < 113) le_rfl
      have hu2 := up_exact1 hp2 he2
      have hu3 := up_mono (e := m.factorization 137) hp3 (by decide : 1 < 137) le_rfl
      have hu4 := up_mono (e := m.factorization 139) hp4 (by decide : 1 < 139) le_rfl
      have hu5 := up_exact1 hp5 he5
      have hu6 := up_mono (e := m.factorization 1571) hp6 (by decide : 1 < 1571) le_rfl
      have hU := up_step (up_step (up_step (up_step (up_step hu1 hu2) hu3) hu4) hu5) hu6
      rw [← hmsq, ← hs0] at hU
      have h1p : 112 < 113 ^ (2 * m.factorization 113) :=
        lt_of_lt_of_le (by decide) (Nat.le_self_pow (by omega) 113)
      have h2p : 131 ^ 2 ≤ 131 ^ (2 * m.factorization 131) := by rw [he2]
      have h3p : 136 ≤ 137 ^ (2 * m.factorization 137) :=
        le_trans (by decide) (Nat.le_self_pow (by omega) 137)
      have h4p : 138 ≤ 139 ^ (2 * m.factorization 139) :=
        le_trans (by decide) (Nat.le_self_pow (by omega) 139)
      have h5p : 167 ^ 2 ≤ 167 ^ (2 * m.factorization 167) := by rw [he5]
      have h6p : 1570 ≤ 1571 ^ (2 * m.factorization 1571) :=
        le_trans (by decide) (Nat.le_self_pow (by omega) 1571)
      have hDm : 112 * 131 ^ 2 * 136 * 138 * 167 ^ 2 * 1570 < m ^ 2 := by
        rw [hmsq]
        exact Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
          (Nat.mul_lt_mul_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_le
            (Nat.mul_lt_mul_of_lt_of_le h1p h2p (pow_pos hp2.pos _))
            h3p (pow_pos hp3.pos _)) h4p (pow_pos hp4.pos _)) h5p (pow_pos hp5.pos _))
          h6p (pow_pos hp6.pos _)
      exact elim_upper27 heq hm0 hDm hU (by decide)
    · have he5_2 : 2 ≤ m.factorization 167 := by omega
      have hL := lo_step (lo_step (lo_step (lo_step (lo_step
        (lo_e2 hp1 he1) (lo_e1 hp2 he2_1)) (lo_e2 hp3 he3)) (lo_e2 hp4 he4))
        (lo_e2 hp5 he5_2)) (lo_e1 hp6 he6_1)
      rw [← hmsq, ← hs0] at hL
      exact elim_lower27 (by decide) heq hm0 hL (by decide)
  · have he2_2 : 2 ≤ m.factorization 131 := by omega
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step
      (lo_e2 hp1 he1) (lo_e2 hp2 he2_2)) (lo_e2 hp3 he3)) (lo_e2 hp4 he4))
      (lo_e1 hp5 he5_1)) (lo_e1 hp6 he6_1)
    rw [← hmsq, ← hs0] at hL
    exact elim_lower27 (by decide) heq hm0 hL (by decide)

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro m hodd hc6 hge h113 hge131 hm3 hm7 _h841 _h6889 hs_e
    _hs3 _hs5 _hs7 _hs17 _hs19 _hs29 _hs31 _hs41 _hs43 _hs53 _hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hc6
  have hp1_113 : p1 = 113 := by
    have hlo : 113 ≤ p1 := hge p1 hp1 h1d
    have hmem : 113 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h113, hm0⟩
    rw [hpf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  subst hp1_113
  have hp2_ge : 131 ≤ p2 := hge131 p2 hp2 h2d h12
  have he113 : 2 ≤ m.factorization 113 := by
    have h1 : 1 ≤ m.factorization 113 := (hp1.dvd_iff_one_le_factorization hm0).mp h1d
    have hne : m.factorization 113 ≠ 1 := by
      intro hfa
      have hbad991 : ¬ 991 ∣ sigma 1 (m ^ 2) := hs_e 991 (by norm_num) (by decide) euler_bad_991
      have hsig : sigma 1 (113 ^ (2 * 1)) = 991 * 13 :=
        sigma_prime_pow_val 113 2 (991 * 13) hp1 (by decide)
      exact hbad991 (dvd_sigma_of_factorization_eq hm0 hp1 hfa (hsig ▸ ⟨13, rfl⟩))
    omega
  have hp2_le : p2 ≤ 163 := by
    by_contra hgt
    have q2 : 167 ≤ p2 := gap_163_167 hp2 (by omega)
    have q3 : 173 ≤ p3 := gap_167_173 hp3 (by omega)
    have q4 : 179 ≤ p4 := gap_173_179 hp4 (by omega)
    have q5 : 181 ≤ p5 := gap_179_181 hp5 (by omega)
    have q6 : 191 ≤ p6 := gap_181_191 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl q2 q3 q4 q5 q6 (by decide)
  have hp3_le : p3 ≤ 179 := by
    by_contra hgt
    have q3 : 181 ≤ p3 := gap_179_181 hp3 (by omega)
    have q4 : 191 ≤ p4 := gap_181_191 hp4 (by omega)
    have q5 : 193 ≤ p5 := gap_191_193 hp5 (by omega)
    have q6 : 197 ≤ p6 := gap_193_197 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl hp2_ge q3 q4 q5 q6 (by decide)
  have hp4_le : p4 ≤ 199 := by
    by_contra hgt
    have q3 : 137 ≤ p3 := gap_131_137 hp3 (by omega)
    have q4 : 211 ≤ p4 := gap_199_211 hp4 (by omega)
    have q5 : 223 ≤ p5 := gap_211_223 hp5 (by omega)
    have q6 : 227 ≤ p6 := gap_223_227 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl hp2_ge q3 q4 q5 q6 (by decide)
  have hp5_le : p5 ≤ 293 := by
    by_contra hgt
    have q3 : 137 ≤ p3 := gap_131_137 hp3 (by omega)
    have q4 : 139 ≤ p4 := gap_137_139 hp4 (by omega)
    have q5 : 307 ≤ p5 := gap_293_307 hp5 (by omega)
    have q6 : 311 ≤ p6 := gap_307_311 hp6 (by omega)
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      le_rfl hp2_ge q3 q4 q5 q6 (by decide)
  have hp2_mem : p2 ∈ P2 :=
    List.mem_filter.mpr ⟨mem_P293 hp2 hp2_ge (by omega), decide_eq_true hp2_le⟩
  have hp3_mem : p3 ∈ P3 :=
    List.mem_filter.mpr ⟨mem_P293 hp3 (by omega) (by omega), decide_eq_true hp3_le⟩
  have hp4_mem : p4 ∈ P4 :=
    List.mem_filter.mpr ⟨mem_P293 hp4 (by omega) (by omega), decide_eq_true hp4_le⟩
  have hp5_mem : p5 ∈ P293 := mem_P293 hp5 (by omega) hp5_le
  have hchk : check4 p2 p3 p4 p5 = true := by
    have h1 := (List.all_eq_true.mp checkAll_true) p2 hp2_mem
    have h2 := (List.all_eq_true.mp h1) p3 hp3_mem
    simp only [h23, ↓reduceIte] at h2
    have h3 := (List.all_eq_true.mp h2) p4 hp4_mem
    simp only [h34, ↓reduceIte] at h3
    have h4 := (List.all_eq_true.mp h3) p5 hp5_mem
    simp only [h45, ↓reduceIte] at h4
    exact h4
  have hp5_odd : p5 % 2 = 1 := hp5.eq_two_or_odd.resolve_left (by omega)
  have hp6_odd : p6 % 2 = 1 := hp6.eq_two_or_odd.resolve_left (by omega)
  have hp52_le : p5 + 2 ≤ p6 := by omega
  have hU_not : ¬ (26 * (113 * p2 * p3 * p4 * p5) * (p5 + 2) <
      27 * (112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * (p5 + 1)) := by
    intro hlt
    have hrat : 26 * (113 * p2 * p3 * p4 * p5 * (p5 + 2)) <
        27 * ((113 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * ((p5 + 2) - 1)) := by
      simpa only [mul_assoc, show (113 : ℕ) - 1 = 112 by rfl,
        show p5 + 2 - 1 = p5 + 1 by omega] using hlt
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) hp2.one_lt hp3.one_lt hp4.one_lt hp5.one_lt (by omega)
      le_rfl le_rfl le_rfl le_rfl le_rfl hp52_le hrat
  have hup6 : 27 * ((112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) * (p6 - 1)) ≤
      26 * ((113 * p2 * p3 * p4 * p5) * p6) := by
    by_contra hlt
    have hrat : 26 * (113 * p2 * p3 * p4 * p5 * p6) <
        27 * ((113 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)) := by
      have : 113 - 1 = 112 := rfl
      rw [this]
      omega
    exact elim_upper_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by decide) hp2.one_lt hp3.one_lt hp4.one_lt hp5.one_lt hp6.one_lt
      le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hrat
  set L5 := loN 113 * loN p2 * loN p3 * loN p4 * loN p5
  set D5 := loD 113 * loD p2 * loD p3 * loD p4 * loD p5
  have hD5_pos : 0 < D5 := by
    have := loD_pos hp1; have := loD_pos hp2; have := loD_pos hp3
    have := loD_pos hp4; have := loD_pos hp5
    positivity
  have hlo6 : 26 * (L5 * (p6 ^ 2 + p6 + 1)) < 27 * (D5 * p6 ^ 2) := by
    by_contra hge_lo
    obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
    have hl1 := lo_bound_prime hm0 hp1 h1d (fun _ => he113) hm3 hm7
    have hl2 := lo_bound_prime hm0 hp2 h2d (fun h => by omega) hm3 hm7
    have hl3 := lo_bound_prime hm0 hp3 h3d (fun h => by omega) hm3 hm7
    have hl4 := lo_bound_prime hm0 hp4 h4d (fun h => by omega) hm3 hm7
    have hl5 := lo_bound_prime hm0 hp5 h5d (fun h => by omega) hm3 hm7
    have he6 : 1 ≤ m.factorization p6 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    have hl6 := lo_e1 hp6 he6
    have hL := lo_step (lo_step (lo_step (lo_step (lo_step hl1 hl2) hl3) hl4) hl5) hl6
    rw [← hmsq, ← hs0] at hL
    have hDp : 0 < D5 * p6 ^ 2 := Nat.mul_pos hD5_pos (pow_pos hp6.pos 2)
    exact elim_lower27 hDp heq hm0 hL (not_lt.mp hge_lo)
  have hL5_lt : ¬ (27 * D5 ≤ 26 * L5) := by
    intro hle
    have h1 : 27 * (D5 * p6 ^ 2) ≤ 26 * (L5 * p6 ^ 2) := by
      calc 27 * (D5 * p6 ^ 2) = (27 * D5) * p6 ^ 2 := by ring
        _ ≤ (26 * L5) * p6 ^ 2 := Nat.mul_le_mul_right _ hle
        _ = 26 * (L5 * p6 ^ 2) := by ring
    have h2 : 26 * (L5 * p6 ^ 2) ≤ 26 * (L5 * (p6 ^ 2 + p6 + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    omega
  have hsurv : (p2, p3, p4, p5, p6) ∈ survivors := by
    unfold check4 at hchk
    dsimp only at hchk
    rw [if_neg hU_not, if_neg hL5_lt] at hchk
    set U5 := 113 * p2 * p3 * p4 * p5
    set V5 := 112 * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)
    by_cases hnp : 27 * V5 ≤ 26 * U5
    · rw [if_pos hnp] at hchk; simp at hchk
    · rw [if_neg hnp] at hchk
      have hgt : 26 * U5 < 27 * V5 := Nat.lt_of_not_ge hnp
      have hden_pos : 0 < 27 * V5 - 26 * U5 := by omega
      have hmul : (27 * V5 - 26 * U5) * p6 ≤ 27 * V5 := by
        have hp6_1 : 1 ≤ p6 := hp6.one_le
        zify [hp6_1, hgt.le] at hup6 ⊢
        nlinarith only [hup6]
      have hp6_le : p6 ≤ (27 * V5) / (27 * V5 - 26 * U5) :=
        (Nat.le_div_iff_mul_le hden_pos).mpr (by rw [mul_comm]; exact hmul)
      exact mem_of_checkP6 hp6 h56 hlo6 10 _ hp6_le hchk
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsurv
  rcases hsurv with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have he3 : 2 ≤ m.factorization 137 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 137 hp3 h3d (Or.inr (by decide)))
    have he4 : 2 ≤ m.factorization 139 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 139 hp4 h4d (by decide))
    exact close_case1 hm0 heq hpf he113 he3 he4
  · have he3 : 2 ≤ m.factorization 137 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 137 hp3 h3d (Or.inr (by decide)))
    have he4 : 2 ≤ m.factorization 139 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 139 hp4 h4d (by decide))
    have he5 : 2 ≤ m.factorization 277 :=
      (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 277 hp5 h5d (by decide))
    have he6 : 1 ≤ m.factorization 331 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    exact close_split_p2 hm0 heq hp3 hp4 hp5 hp6 h23 h34 h45 h56 hpf
      he113 he3 he4 he5 he6 (by decide) (by decide)
  · have he3 : 2 ≤ m.factorization 137 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm7 137 hp3 h3d (Or.inr (by decide)))
    have he4 : 2 ≤ m.factorization 149 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm7 149 hp4 h4d (Or.inl (by decide)))
    have he5 : 2 ≤ m.factorization 211 :=
      (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 211 hp5 h5d (by decide))
    have he6 : 1 ≤ m.factorization 421 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    exact close_split_p2 hm0 heq hp3 hp4 hp5 hp6 h23 h34 h45 h56 hpf
      he113 he3 he4 he5 he6 (by decide) (by decide)
  · have he3 : 2 ≤ m.factorization 151 :=
      (hp3.pow_dvd_iff_le_factorization hm0).mp (hm3 151 hp3 h3d (by decide))
    have he4 : 2 ≤ m.factorization 157 :=
      (hp4.pow_dvd_iff_le_factorization hm0).mp (hm3 157 hp4 h4d (by decide))
    have he5 : 2 ≤ m.factorization 181 :=
      (hp5.pow_dvd_iff_le_factorization hm0).mp (hm3 181 hp5 h5d (by decide))
    have he6 : 1 ≤ m.factorization 383 := (hp6.dvd_iff_one_le_factorization hm0).mp h6d
    exact close_split_p2 hm0 heq hp3 hp4 hp5 hp6 h23 h34 h45 h56 hpf
      he113 he3 he4 he5 he6 (by decide) (by decide)
