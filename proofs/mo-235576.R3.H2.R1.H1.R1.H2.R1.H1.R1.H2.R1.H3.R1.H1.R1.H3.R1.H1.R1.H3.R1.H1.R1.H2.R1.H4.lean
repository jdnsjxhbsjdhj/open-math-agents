import OMAReductions.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `mo-235576.R3.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4` (`ω(m) = 6, p1 = 103, p2 = 109, 167 ≤ p3 ≤ 197`)

Eliminates `p1 = 103, p2 = 109, 167 ≤ p3 ≤ 197` in `ω(m) = 6` completely.
-/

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

private lemma omega6_decompose {m : ℕ} (hm0 : m ≠ 0) (hcard : m.primeFactors.card = 6) :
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

private lemma zmul_step {q a b c : ℕ} (h : (a * b) % q = c) :
    (a : ZMod q) * (b : ZMod q) = (c : ZMod q) := by
  calc ((a : ZMod q) * (b : ZMod q)) = (((a * b : ℕ) : ZMod q)) := by push_cast; rfl
    _ = (((((a * b) % q : ℕ) : ZMod q))) := (ZMod.natCast_mod (a * b) q).symm
    _ = (c : ZMod q) := by rw [h]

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

private lemma close_mono6_u {m p1 p2 p3 p4 p5 p6 n1 d1 n2 d2 n3 d3 n4 d4 n5 d5 un1 ud1 un2 ud2 un3 ud3 un4 ud4 un5 ud5 : ℕ}
    (Nlo Mup : ℕ) (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hd3 : 0 < d3) (hd4 : 0 < d4) (hd5 : 0 < d5) (hM1 : 1 < Mup)
    (hl1 : n1 * p1 ^ (2 * m.factorization p1) ≤ d1 * sigma 1 (p1 ^ (2 * m.factorization p1)))
    (hl2 : n2 * p2 ^ (2 * m.factorization p2) ≤ d2 * sigma 1 (p2 ^ (2 * m.factorization p2)))
    (hl3 : n3 * p3 ^ (2 * m.factorization p3) ≤ d3 * sigma 1 (p3 ^ (2 * m.factorization p3)))
    (hl4 : n4 * p4 ^ (2 * m.factorization p4) ≤ d4 * sigma 1 (p4 ^ (2 * m.factorization p4)))
    (hl5 : n5 * p5 ^ (2 * m.factorization p5) ≤ d5 * sigma 1 (p5 ^ (2 * m.factorization p5)))
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hu4 : ud4 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ un4 * p4 ^ (2 * m.factorization p4) ∧ ud4 ≤ p4 ^ (2 * m.factorization p4))
    (hu5 : ud5 * sigma 1 (p5 ^ (2 * m.factorization p5)) ≤ un5 * p5 ^ (2 * m.factorization p5) ∧ ud5 ≤ p5 ^ (2 * m.factorization p5))
    (hsplit : p6 ≤ Nlo ∨ Mup ≤ p6)
    (hrat_lo : 27 * (d1 * d2 * d3 * d4 * d5 * Nlo ^ 2) ≤ 26 * (n1 * n2 * n3 * n4 * n5 * (Nlo ^ 2 + Nlo + 1)))
    (hrat_up : 26 * (un1 * un2 * un3 * un4 * un5 * Mup) < 27 * (ud1 * ud2 * ud3 * ud4 * ud5 * (Mup - 1))) : False := by
  have he6 : 1 ≤ m.factorization p6 :=
    (hp6.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors (by rw [hpf]; simp))
  rcases hsplit with hlo | hup
  · have hl6 := lo_mono (N := Nlo) hp6 he6 hlo
    have hN0 : 0 < Nlo := lt_of_lt_of_le hp6.pos hlo
    have hd6 : 0 < Nlo ^ 2 := by positivity
    exact close_lo_m6 hm0 heq hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      hd1 hd2 hd3 hd4 hd5 hd6 hl1 hl2 hl3 hl4 hl5 hl6 hrat_lo
  · obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
    have hu6 := up_mono (e := m.factorization p6) hp6 hM1 hup
    have hU := up_step (up_step (up_step (up_step (up_step hu1.1 hu2.1) hu3.1) hu4.1) hu5.1) hu6
    rw [← hmsq, ← hs0] at hU
    have h6p : Mup - 1 < p6 ^ (2 * m.factorization p6) :=
      lt_of_lt_of_le (Nat.sub_lt (by omega) zero_lt_one)
        (le_trans hup (Nat.le_self_pow (by linarith only [he6]) p6))
    have h15 : ud1 * ud2 * ud3 * ud4 * ud5 ≤
        p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu1.2 hu2.2) hu3.2) hu4.2) hu5.2
    have _ := hp1.pos; have _ := hp2.pos; have _ := hp3.pos; have _ := hp4.pos; have _ := hp5.pos
    have hpos : 0 < p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
        p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
        p5 ^ (2 * m.factorization p5) := by positivity
    have hDm : ud1 * ud2 * ud3 * ud4 * ud5 * (Mup - 1) < m ^ 2 := by
      rw [hmsq]
      calc ud1 * ud2 * ud3 * ud4 * ud5 * (Mup - 1)
          ≤ (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
             p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
             p5 ^ (2 * m.factorization p5)) * (Mup - 1) := Nat.mul_le_mul_right _ h15
        _ < (p1 ^ (2 * m.factorization p1) * p2 ^ (2 * m.factorization p2) *
             p3 ^ (2 * m.factorization p3) * p4 ^ (2 * m.factorization p4) *
             p5 ^ (2 * m.factorization p5)) * p6 ^ (2 * m.factorization p6) := Nat.mul_lt_mul_of_pos_left h6p hpos
    exact elim_upper27 heq hm0 hDm hU hrat_up

private lemma triv_lo {m p : ℕ} (hp : p.Prime) :
    1 * p ^ (2 * m.factorization p) ≤ 1 * sigma 1 (p ^ (2 * m.factorization p)) := by
  simp only [one_mul]
  exact self_le_sigma_one (pow_ne_zero _ hp.ne_zero)

private lemma up_std {m p : ℕ} (hm0 : m ≠ 0) (hp : p.Prime) (hd : p ∣ m) :
    (p - 1) * sigma 1 (p ^ (2 * m.factorization p)) ≤ p * p ^ (2 * m.factorization p) ∧
    (p - 1) ≤ p ^ (2 * m.factorization p) := by
  have he1 : 1 ≤ m.factorization p := (hp.dvd_iff_one_le_factorization hm0).mp hd
  refine ⟨sigma_p2e_upper hp, le_trans (Nat.sub_le p 1) (Nat.le_self_pow (by linarith only [he1]) p)⟩

private lemma up_eq {m p e num : ℕ} (ha : m.factorization p = e)
    (hsig : sigma 1 (p ^ (2 * e)) = num) :
    (p ^ (2 * e)) * sigma 1 (p ^ (2 * m.factorization p)) ≤ num * p ^ (2 * m.factorization p) ∧
    (p ^ (2 * e)) ≤ p ^ (2 * m.factorization p) := by
  rw [ha, hsig]; exact ⟨by ring_nf; exact le_rfl, le_rfl⟩

private lemma close_up6 {m p1 p2 p3 p4 p5 p6 un1 ud1 un2 ud2 un3 ud3 un4 ud4 un5 ud5 un6 ud6 : ℕ}
    (hm0 : m ≠ 0) (heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hpf : m.primeFactors = {p1, p2, p3, p4, p5, p6})
    (hu1 : ud1 * sigma 1 (p1 ^ (2 * m.factorization p1)) ≤ un1 * p1 ^ (2 * m.factorization p1) ∧ ud1 ≤ p1 ^ (2 * m.factorization p1))
    (hu2 : ud2 * sigma 1 (p2 ^ (2 * m.factorization p2)) ≤ un2 * p2 ^ (2 * m.factorization p2) ∧ ud2 ≤ p2 ^ (2 * m.factorization p2))
    (hu3 : ud3 * sigma 1 (p3 ^ (2 * m.factorization p3)) ≤ un3 * p3 ^ (2 * m.factorization p3) ∧ ud3 ≤ p3 ^ (2 * m.factorization p3))
    (hu4 : ud4 * sigma 1 (p4 ^ (2 * m.factorization p4)) ≤ un4 * p4 ^ (2 * m.factorization p4) ∧ ud4 ≤ p4 ^ (2 * m.factorization p4))
    (hu5 : ud5 * sigma 1 (p5 ^ (2 * m.factorization p5)) ≤ un5 * p5 ^ (2 * m.factorization p5) ∧ ud5 ≤ p5 ^ (2 * m.factorization p5))
    (hu6 : ud6 * sigma 1 (p6 ^ (2 * m.factorization p6)) ≤ un6 * p6 ^ (2 * m.factorization p6) ∧ ud6 ≤ p6 ^ (2 * m.factorization p6))
    (hrat : 26 * (un1 * un2 * un3 * un4 * un5 * un6) + 1 < 27 * (ud1 * ud2 * ud3 * ud4 * ud5 * ud6)) : False := by
  obtain ⟨hmsq, hs0⟩ := factor_m6 hm0 hp1 hp2 hp3 hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
  have hU := up_step (up_step (up_step (up_step (up_step hu1.1 hu2.1) hu3.1) hu4.1) hu5.1) hu6.1
  rw [← hmsq, ← hs0] at hU
  have hD : ud1 * ud2 * ud3 * ud4 * ud5 * ud6 ≤ m ^ 2 := by
    rw [hmsq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hu1.2 hu2.2) hu3.2) hu4.2) hu5.2) hu6.2
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm_pos
  have hsig_ge : m ^ 2 ≤ sigma 1 (m ^ 2) := self_le_sigma_one (pow_ne_zero 2 hm0)
  set ud_n : ℕ := ud1 * ud2 * ud3 * ud4 * ud5 * ud6
  set un_n : ℕ := un1 * un2 * un3 * un4 * un5 * un6
  set ud : ℤ := (ud_n : ℤ)
  set un : ℤ := (un_n : ℤ)
  set M : ℤ := (m ^ 2 : ℤ)
  set S : ℤ := (sigma 1 (m ^ 2) : ℤ)
  have hU_z : ud * S ≤ un * M := by dsimp only [ud, un, M, S]; exact_mod_cast hU
  have hD_z : ud ≤ M := by dsimp only [ud, M]; exact_mod_cast hD
  have hm1_z : (1 : ℤ) ≤ M := by dsimp only [M]; exact_mod_cast hm1
  have hrat_z : 26 * un + 2 ≤ 27 * ud := by
    dsimp only [ud, un]; exact_mod_cast (Nat.succ_le_of_lt hrat)
  have heq_z : 26 * (S - M) = M - 1 := by zify [hm1, hsig_ge] at heq; exact heq
  have h_a : ud * (27 * M - 1) ≤ (26 * un) * M := by
    have h26 : 26 * (ud * S) ≤ 26 * (un * M) := by linarith only [hU_z]
    have h26s : 26 * S = 27 * M - 1 := by linarith only [heq_z]
    calc ud * (27 * M - 1) = ud * (26 * S) := by rw [h26s]
      _ = 26 * (ud * S) := by ring
      _ ≤ 26 * (un * M) := h26
      _ = (26 * un) * M := by ring
  have h_b : (26 * un + 2) * M ≤ (27 * ud) * M :=
    Int.mul_le_mul_of_nonneg_right hrat_z (by linarith only [hm1_z])
  have h_a2 : 27 * (ud * M) - ud ≤ (26 * un) * M := by
    linarith only [h_a, show ud * (27 * M - 1) = 27 * (ud * M) - ud by ring]
  have h_b2 : (26 * un) * M + 2 * M ≤ 27 * (ud * M) := by
    linarith only [h_b, show (26 * un + 2) * M = (26 * un) * M + 2 * M by ring,
      show (27 * ud) * M = 27 * (ud * M) by ring]
  linarith only [h_a2, h_b2, hD_z, hm1_z]

private lemma euler_bad_79 : (3 : ZMod 79) ^ ((79 - 1) / 2) ≠ 1 := by
  have : NeZero 79 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 79) ^ 2 = (9 : ZMod 79) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 79 = 9)
  have p_4 : (3 : ZMod 79) ^ 4 = (2 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 4 = (3 : ZMod 79) ^ 2 * (3 : ZMod 79) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 79 = 2)
  have p_8 : (3 : ZMod 79) ^ 8 = (4 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 8 = (3 : ZMod 79) ^ 4 * (3 : ZMod 79) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (2 * 2) % 79 = 4)
  have p_16 : (3 : ZMod 79) ^ 16 = (16 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 16 = (3 : ZMod 79) ^ 8 * (3 : ZMod 79) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (4 * 4) % 79 = 16)
  have p_32 : (3 : ZMod 79) ^ 32 = (19 : ZMod 79) := by
    have hs : (3 : ZMod 79) ^ 32 = (3 : ZMod 79) ^ 16 * (3 : ZMod 79) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (16 * 16) % 79 = 19)
  have hval : (3 : ZMod 79) ^ ((79 - 1) / 2) = (78 : ZMod 79) := by
    have hexp : (79 - 1) / 2 = 1 + 2 + 4 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 79) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_32]
    rw [show (3 : ZMod 79) * (9 : ZMod 79) = (27 : ZMod 79) from zmul_step (by norm_num : (3 * 9) % 79 = 27)]
    rw [show (27 : ZMod 79) * (2 : ZMod 79) = (54 : ZMod 79) from zmul_step (by norm_num : (27 * 2) % 79 = 54)]
    exact zmul_step (by norm_num : (54 * 19) % 79 = 78)
  intro h; rw [hval] at h
  change ((78 : ℕ) : ZMod 79) = ((1 : ℕ) : ZMod 79) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_113 : (3 : ZMod 113) ^ ((113 - 1) / 2) ≠ 1 := by
  have : NeZero 113 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 113) ^ 2 = (9 : ZMod 113) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 113 = 9)
  have p_4 : (3 : ZMod 113) ^ 4 = (81 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 4 = (3 : ZMod 113) ^ 2 * (3 : ZMod 113) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 113 = 81)
  have p_8 : (3 : ZMod 113) ^ 8 = (7 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 8 = (3 : ZMod 113) ^ 4 * (3 : ZMod 113) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 113 = 7)
  have p_16 : (3 : ZMod 113) ^ 16 = (49 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 16 = (3 : ZMod 113) ^ 8 * (3 : ZMod 113) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (7 * 7) % 113 = 49)
  have p_32 : (3 : ZMod 113) ^ 32 = (28 : ZMod 113) := by
    have hs : (3 : ZMod 113) ^ 32 = (3 : ZMod 113) ^ 16 * (3 : ZMod 113) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (49 * 49) % 113 = 28)
  have hval : (3 : ZMod 113) ^ ((113 - 1) / 2) = (112 : ZMod 113) := by
    have hexp : (113 - 1) / 2 = 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 113) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (7 : ZMod 113) * (49 : ZMod 113) = (4 : ZMod 113) from zmul_step (by norm_num : (7 * 49) % 113 = 4)]
    exact zmul_step (by norm_num : (4 * 28) % 113 = 112)
  intro h; rw [hval] at h
  change ((112 : ℕ) : ZMod 113) = ((1 : ℕ) : ZMod 113) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_127 : (3 : ZMod 127) ^ ((127 - 1) / 2) ≠ 1 := by
  have : NeZero 127 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 127) ^ 2 = (9 : ZMod 127) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 127 = 9)
  have p_4 : (3 : ZMod 127) ^ 4 = (81 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 4 = (3 : ZMod 127) ^ 2 * (3 : ZMod 127) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 127 = 81)
  have p_8 : (3 : ZMod 127) ^ 8 = (84 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 8 = (3 : ZMod 127) ^ 4 * (3 : ZMod 127) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 127 = 84)
  have p_16 : (3 : ZMod 127) ^ 16 = (71 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 16 = (3 : ZMod 127) ^ 8 * (3 : ZMod 127) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (84 * 84) % 127 = 71)
  have p_32 : (3 : ZMod 127) ^ 32 = (88 : ZMod 127) := by
    have hs : (3 : ZMod 127) ^ 32 = (3 : ZMod 127) ^ 16 * (3 : ZMod 127) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (71 * 71) % 127 = 88)
  have hval : (3 : ZMod 127) ^ ((127 - 1) / 2) = (126 : ZMod 127) := by
    have hexp : (127 - 1) / 2 = 1 + 2 + 4 + 8 + 16 + 32 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 127) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_4]
    rw [p_8]
    rw [p_16]
    rw [p_32]
    rw [show (3 : ZMod 127) * (9 : ZMod 127) = (27 : ZMod 127) from zmul_step (by norm_num : (3 * 9) % 127 = 27)]
    rw [show (27 : ZMod 127) * (81 : ZMod 127) = (28 : ZMod 127) from zmul_step (by norm_num : (27 * 81) % 127 = 28)]
    rw [show (28 : ZMod 127) * (84 : ZMod 127) = (66 : ZMod 127) from zmul_step (by norm_num : (28 * 84) % 127 = 66)]
    rw [show (66 : ZMod 127) * (71 : ZMod 127) = (114 : ZMod 127) from zmul_step (by norm_num : (66 * 71) % 127 = 114)]
    exact zmul_step (by norm_num : (114 * 88) % 127 = 126)
  intro h; rw [hval] at h
  change ((126 : ℕ) : ZMod 127) = ((1 : ℕ) : ZMod 127) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_151 : (3 : ZMod 151) ^ ((151 - 1) / 2) ≠ 1 := by
  have : NeZero 151 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 151) ^ 2 = (9 : ZMod 151) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 151 = 9)
  have p_4 : (3 : ZMod 151) ^ 4 = (81 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 4 = (3 : ZMod 151) ^ 2 * (3 : ZMod 151) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 151 = 81)
  have p_8 : (3 : ZMod 151) ^ 8 = (68 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 8 = (3 : ZMod 151) ^ 4 * (3 : ZMod 151) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 151 = 68)
  have p_16 : (3 : ZMod 151) ^ 16 = (94 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 16 = (3 : ZMod 151) ^ 8 * (3 : ZMod 151) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (68 * 68) % 151 = 94)
  have p_32 : (3 : ZMod 151) ^ 32 = (78 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 32 = (3 : ZMod 151) ^ 16 * (3 : ZMod 151) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (94 * 94) % 151 = 78)
  have p_64 : (3 : ZMod 151) ^ 64 = (44 : ZMod 151) := by
    have hs : (3 : ZMod 151) ^ 64 = (3 : ZMod 151) ^ 32 * (3 : ZMod 151) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (78 * 78) % 151 = 44)
  have hval : (3 : ZMod 151) ^ ((151 - 1) / 2) = (150 : ZMod 151) := by
    have hexp : (151 - 1) / 2 = 1 + 2 + 8 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 151) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [pow_add]
    rw [pow_one]
    rw [p_2]
    rw [p_8]
    rw [p_64]
    rw [show (3 : ZMod 151) * (9 : ZMod 151) = (27 : ZMod 151) from zmul_step (by norm_num : (3 * 9) % 151 = 27)]
    rw [show (27 : ZMod 151) * (68 : ZMod 151) = (24 : ZMod 151) from zmul_step (by norm_num : (27 * 68) % 151 = 24)]
    exact zmul_step (by norm_num : (24 * 44) % 151 = 150)
  intro h; rw [hval] at h
  change ((150 : ℕ) : ZMod 151) = ((1 : ℕ) : ZMod 151) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private lemma euler_bad_197 : (3 : ZMod 197) ^ ((197 - 1) / 2) ≠ 1 := by
  have : NeZero 197 := ⟨by norm_num⟩
  have p_2 : (3 : ZMod 197) ^ 2 = (9 : ZMod 197) := by
    rw [sq]; exact zmul_step (by norm_num : (3 * 3) % 197 = 9)
  have p_4 : (3 : ZMod 197) ^ 4 = (81 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 4 = (3 : ZMod 197) ^ 2 * (3 : ZMod 197) ^ 2 := by rw [← pow_add]
    rw [hs, p_2]
    exact zmul_step (by decide : (9 * 9) % 197 = 81)
  have p_8 : (3 : ZMod 197) ^ 8 = (60 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 8 = (3 : ZMod 197) ^ 4 * (3 : ZMod 197) ^ 4 := by rw [← pow_add]
    rw [hs, p_4]
    exact zmul_step (by decide : (81 * 81) % 197 = 60)
  have p_16 : (3 : ZMod 197) ^ 16 = (54 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 16 = (3 : ZMod 197) ^ 8 * (3 : ZMod 197) ^ 8 := by rw [← pow_add]
    rw [hs, p_8]
    exact zmul_step (by decide : (60 * 60) % 197 = 54)
  have p_32 : (3 : ZMod 197) ^ 32 = (158 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 32 = (3 : ZMod 197) ^ 16 * (3 : ZMod 197) ^ 16 := by rw [← pow_add]
    rw [hs, p_16]
    exact zmul_step (by decide : (54 * 54) % 197 = 158)
  have p_64 : (3 : ZMod 197) ^ 64 = (142 : ZMod 197) := by
    have hs : (3 : ZMod 197) ^ 64 = (3 : ZMod 197) ^ 32 * (3 : ZMod 197) ^ 32 := by rw [← pow_add]
    rw [hs, p_32]
    exact zmul_step (by decide : (158 * 158) % 197 = 142)
  have hval : (3 : ZMod 197) ^ ((197 - 1) / 2) = (196 : ZMod 197) := by
    have hexp : (197 - 1) / 2 = 2 + 32 + 64 := by decide
    have hp := congrArg (fun k : ℕ => (3 : ZMod 197) ^ k) hexp
    rw [hp]
    rw [pow_add]
    rw [pow_add]
    rw [p_2]
    rw [p_32]
    rw [p_64]
    rw [show (9 : ZMod 197) * (158 : ZMod 197) = (43 : ZMod 197) from zmul_step (by norm_num : (9 * 158) % 197 = 43)]
    exact zmul_step (by norm_num : (43 * 142) % 197 = 196)
  intro h; rw [hval] at h
  change ((196 : ℕ) : ZMod 197) = ((1 : ℕ) : ZMod 197) at h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast] at hv
  norm_num at hv

private abbrev HBads (m : ℕ) : Prop :=
  ¬ 3 ∣ sigma 1 (m ^ 2) ∧ ¬ 5 ∣ sigma 1 (m ^ 2) ∧ ¬ 7 ∣ sigma 1 (m ^ 2) ∧ ¬ 17 ∣ sigma 1 (m ^ 2) ∧ ¬ 19 ∣ sigma 1 (m ^ 2) ∧ ¬ 29 ∣ sigma 1 (m ^ 2) ∧ ¬ 31 ∣ sigma 1 (m ^ 2) ∧ ¬ 41 ∣ sigma 1 (m ^ 2) ∧ ¬ 43 ∣ sigma 1 (m ^ 2) ∧ ¬ 53 ∣ sigma 1 (m ^ 2) ∧ ¬ 67 ∣ sigma 1 (m ^ 2)

private structure Ctx (m : ℕ) : Prop where
  hm0 : m ≠ 0
  hm3 : ∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 1 → p ^ 2 ∣ m
  hm7 : ∀ p : ℕ, p.Prime → p ∣ m → (p % 7 = 2 ∨ p % 7 = 4) → p ^ 2 ∣ m
  heq : 26 * (sigma 1 (m ^ 2) - m ^ 2) = m ^ 2 - 1
  hs_e : ∀ q : ℕ, q.Prime → 3 < q → (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1 → ¬ q ∣ sigma 1 (m ^ 2)
  hb : HBads m

private lemma g1 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) : 1 ≤ m.factorization p :=
  (hp.dvd_iff_one_le_factorization hx.hm0).mp hd
private lemma g3 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) (h : p % 3 = 1) : 2 ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm3 p hp hd h)
private lemma g7 {m p : ℕ} (hx : Ctx m) (hd : p ∣ m) (hp : p.Prime) (h : p % 7 = 2 ∨ p % 7 = 4) : 2 ≤ m.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx.hm0).mp (hx.hm7 p hp hd h)

private lemma sb {m p k q : ℕ} (hx : Ctx m) (hp : p.Prime) (hk : k ≤ m.factorization p)
    (hq : ¬ q ∣ sigma 1 (m ^ 2)) (hd : q ∣ sigma 1 (p ^ (2 * k))) : k + 1 ≤ m.factorization p := by
  by_contra hlt
  exact hq (dvd_sigma_of_factorization_eq hx.hm0 hp (Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)) hk) hd)

private lemma se {m p k q : ℕ} (hx : Ctx m) (hp : p.Prime) (hk : k ≤ m.factorization p)
    (hq : q.Prime) (hq3 : 3 < q) (heb : (3 : ZMod q) ^ ((q - 1) / 2) ≠ 1) (hd : q ∣ sigma 1 (p ^ (2 * k))) :
    k + 1 ≤ m.factorization p :=
  sb hx hp hk (hx.hs_e q hq hq3 heb) hd

private lemma gp_167_173 {q : ℕ} (hq : q.Prime) : q ≤ 167 ∨ 173 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_173_179 {q : ℕ} (hq : q.Prime) : q ≤ 173 ∨ 179 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_179_181 {q : ℕ} (hq : q.Prime) : q ≤ 179 ∨ 181 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_181_191 {q : ℕ} (hq : q.Prime) : q ≤ 181 ∨ 191 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_191_193 {q : ℕ} (hq : q.Prime) : q ≤ 191 ∨ 193 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_193_197 {q : ℕ} (hq : q.Prime) : q ≤ 193 ∨ 197 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_197_199 {q : ℕ} (hq : q.Prime) : q ≤ 197 ∨ 199 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_199_211 {q : ℕ} (hq : q.Prime) : q ≤ 199 ∨ 211 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_211_223 {q : ℕ} (hq : q.Prime) : q ≤ 211 ∨ 223 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_223_227 {q : ℕ} (hq : q.Prime) : q ≤ 223 ∨ 227 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_227_229 {q : ℕ} (hq : q.Prime) : q ≤ 227 ∨ 229 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_229_233 {q : ℕ} (hq : q.Prime) : q ≤ 229 ∨ 233 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_233_239 {q : ℕ} (hq : q.Prime) : q ≤ 233 ∨ 239 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_239_241 {q : ℕ} (hq : q.Prime) : q ≤ 239 ∨ 241 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_241_251 {q : ℕ} (hq : q.Prime) : q ≤ 241 ∨ 251 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_251_257 {q : ℕ} (hq : q.Prime) : q ≤ 251 ∨ 257 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_257_263 {q : ℕ} (hq : q.Prime) : q ≤ 257 ∨ 263 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_263_269 {q : ℕ} (hq : q.Prime) : q ≤ 263 ∨ 269 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_269_271 {q : ℕ} (hq : q.Prime) : q ≤ 269 ∨ 271 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_271_277 {q : ℕ} (hq : q.Prime) : q ≤ 271 ∨ 277 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_277_281 {q : ℕ} (hq : q.Prime) : q ≤ 277 ∨ 281 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_281_283 {q : ℕ} (hq : q.Prime) : q ≤ 281 ∨ 283 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_283_293 {q : ℕ} (hq : q.Prime) : q ≤ 283 ∨ 293 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_293_307 {q : ℕ} (hq : q.Prime) : q ≤ 293 ∨ 307 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_307_311 {q : ℕ} (hq : q.Prime) : q ≤ 307 ∨ 311 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_311_313 {q : ℕ} (hq : q.Prime) : q ≤ 311 ∨ 313 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_313_317 {q : ℕ} (hq : q.Prime) : q ≤ 313 ∨ 317 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_317_331 {q : ℕ} (hq : q.Prime) : q ≤ 317 ∨ 331 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_331_337 {q : ℕ} (hq : q.Prime) : q ≤ 331 ∨ 337 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_337_347 {q : ℕ} (hq : q.Prime) : q ≤ 337 ∨ 347 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_347_349 {q : ℕ} (hq : q.Prime) : q ≤ 347 ∨ 349 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_349_353 {q : ℕ} (hq : q.Prime) : q ≤ 349 ∨ 353 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_353_359 {q : ℕ} (hq : q.Prime) : q ≤ 353 ∨ 359 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_359_367 {q : ℕ} (hq : q.Prime) : q ≤ 359 ∨ 367 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_367_373 {q : ℕ} (hq : q.Prime) : q ≤ 367 ∨ 373 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_373_379 {q : ℕ} (hq : q.Prime) : q ≤ 373 ∨ 379 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_379_383 {q : ℕ} (hq : q.Prime) : q ≤ 379 ∨ 383 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_383_389 {q : ℕ} (hq : q.Prime) : q ≤ 383 ∨ 389 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_389_397 {q : ℕ} (hq : q.Prime) : q ≤ 389 ∨ 397 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_401_409 {q : ℕ} (hq : q.Prime) : q ≤ 401 ∨ 409 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_409_419 {q : ℕ} (hq : q.Prime) : q ≤ 409 ∨ 419 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_421_431 {q : ℕ} (hq : q.Prime) : q ≤ 421 ∨ 431 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_431_433 {q : ℕ} (hq : q.Prime) : q ≤ 431 ∨ 433 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_439_443 {q : ℕ} (hq : q.Prime) : q ≤ 439 ∨ 443 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_443_449 {q : ℕ} (hq : q.Prime) : q ≤ 443 ∨ 449 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_449_457 {q : ℕ} (hq : q.Prime) : q ≤ 449 ∨ 457 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_457_461 {q : ℕ} (hq : q.Prime) : q ≤ 457 ∨ 461 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_467_479 {q : ℕ} (hq : q.Prime) : q ≤ 467 ∨ 479 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_479_487 {q : ℕ} (hq : q.Prime) : q ≤ 479 ∨ 487 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_491_499 {q : ℕ} (hq : q.Prime) : q ≤ 491 ∨ 499 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_503_509 {q : ℕ} (hq : q.Prime) : q ≤ 503 ∨ 509 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_509_521 {q : ℕ} (hq : q.Prime) : q ≤ 509 ∨ 521 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_523_541 {q : ℕ} (hq : q.Prime) : q ≤ 523 ∨ 541 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_547_557 {q : ℕ} (hq : q.Prime) : q ≤ 547 ∨ 557 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_563_569 {q : ℕ} (hq : q.Prime) : q ≤ 563 ∨ 569 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_577_587 {q : ℕ} (hq : q.Prime) : q ≤ 577 ∨ 587 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_617_619 {q : ℕ} (hq : q.Prime) : q ≤ 617 ∨ 619 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_701_709 {q : ℕ} (hq : q.Prime) : q ≤ 701 ∨ 709 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma gp_733_739 {q : ℕ} (hq : q.Prime) : q ≤ 733 ∨ 739 ≤ q := by
  by_contra h; push Not at h; rcases h with ⟨h1, h2⟩; interval_cases q <;> exact absurd hq (by norm_num)

private lemma sp_1 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 1)) = (p^2+p+1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_2 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 2)) = (p^4+p^3+p^2+p+1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_3 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 3)) = (p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_4 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 4)) = (p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_5 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 5)) = (p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_6 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 6)) = (p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma sp_7 {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ (2 * 7)) = (p^14 + p^13 + p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

private lemma lo_of_ge_1 {m p : ℕ} (hp : p.Prime) (he : 1 ≤ m.factorization p) :
    (p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 2 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_2 {m p : ℕ} (hp : p.Prime) (he : 2 ≤ m.factorization p) :
    (p^4+p^3+p^2+p+1) * p ^ (2 * m.factorization p) ≤ p ^ 4 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_3 {m p : ℕ} (hp : p.Prime) (he : 3 ≤ m.factorization p) :
    (p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 6 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_5 {m p : ℕ} (hp : p.Prime) (he : 5 ≤ m.factorization p) :
    (p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 10 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma lo_of_ge_8 {m p : ℕ} (hp : p.Prime) (he : 8 ≤ m.factorization p) :
    (p^16 + p^15 + p^14 + p^13 + p^12 + p^11 + p^10 + p^9 + p^8 + p^7 + p^6 + p^5 + p^4 + p^3 + p^2 + p + 1) * p ^ (2 * m.factorization p) ≤ p ^ 16 * sigma 1 (p ^ (2 * m.factorization p)) := by
  have h := sigma_p2e_lower hp he
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  linarith only [h]

private lemma ge_103_2 {m : ℕ} (hx : Ctx m) (hd : 103 ∣ m) : 2 ≤ m.factorization 103 := by
  have hp : Nat.Prime 103 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_109_5 {m : ℕ} (hx : Ctx m) (hd : 109 ∣ m) : 5 ≤ m.factorization 109 := by
  have hp : Nat.Prime 109 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_113 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_167_1 {m : ℕ} (hx : Ctx m) (hd : 167 ∣ m) : 1 ≤ m.factorization 167 := by
  have hp : Nat.Prime 167 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_173_1 {m : ℕ} (hx : Ctx m) (hd : 173 ∣ m) : 1 ≤ m.factorization 173 := by
  have hp : Nat.Prime 173 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_179_2 {m : ℕ} (hx : Ctx m) (hd : 179 ∣ m) : 2 ≤ m.factorization 179 := by
  have hp : Nat.Prime 179 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  exact he2

private lemma ge_181_5 {m : ℕ} (hx : Ctx m) (hd : 181 ∣ m) : 5 ≤ m.factorization 181 := by
  have hp : Nat.Prime 181 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_191_5 {m : ℕ} (hx : Ctx m) (hd : 191 ∣ m) : 5 ≤ m.factorization 191 := by
  have hp : Nat.Prime 191 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_127 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_193_2 {m : ℕ} (hx : Ctx m) (hd : 193 ∣ m) : 2 ≤ m.factorization 193 := by
  have hp : Nat.Prime 193 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_197_2 {m : ℕ} (hx : Ctx m) (hd : 197 ∣ m) : 2 ≤ m.factorization 197 := by
  have hp : Nat.Prime 197 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  exact he2

private lemma ge_199_2 {m : ℕ} (hx : Ctx m) (hd : 199 ∣ m) : 2 ≤ m.factorization 199 := by
  have hp : Nat.Prime 199 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_211_5 {m : ℕ} (hx : Ctx m) (hd : 211 ∣ m) : 5 ≤ m.factorization 211 := by
  have hp : Nat.Prime 211 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_223_8 {m : ℕ} (hx : Ctx m) (hd : 223 ∣ m) : 8 ≤ m.factorization 223 := by
  have hp : Nat.Prime 223 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := sb hx hp he3 hx.hb.2.2.2.2.2.1 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.1 (by rw [sp_4 hp]; norm_num)
  have he6 := sb hx hp he5 hx.hb.2.2.2.2.2.2.2.2.2.2 (by rw [sp_5 hp]; norm_num)
  have he7 := se hx hp he6 (by norm_num) (by norm_num) euler_bad_79 (by rw [sp_6 hp]; norm_num)
  have he8 := sb hx hp he7 hx.hb.1 (by rw [sp_7 hp]; norm_num)
  exact he8

private lemma ge_227_1 {m : ℕ} (hx : Ctx m) (hd : 227 ∣ m) : 1 ≤ m.factorization 227 := by
  have hp : Nat.Prime 227 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_229_2 {m : ℕ} (hx : Ctx m) (hd : 229 ∣ m) : 2 ≤ m.factorization 229 := by
  have hp : Nat.Prime 229 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_233_5 {m : ℕ} (hx : Ctx m) (hd : 233 ∣ m) : 5 ≤ m.factorization 233 := by
  have hp : Nat.Prime 233 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  have he3 := sb hx hp he2 hx.hb.2.2.2.2.2.2.1 (by rw [sp_2 hp]; norm_num)
  have he4 := se hx hp he3 (by norm_num) (by norm_num) euler_bad_197 (by rw [sp_3 hp]; norm_num)
  have he5 := sb hx hp he4 hx.hb.2.2.1 (by rw [sp_4 hp]; norm_num)
  exact he5

private lemma ge_239_2 {m : ℕ} (hx : Ctx m) (hd : 239 ∣ m) : 2 ≤ m.factorization 239 := by
  have hp : Nat.Prime 239 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  exact he2

private lemma ge_241_3 {m : ℕ} (hx : Ctx m) (hd : 241 ∣ m) : 3 ≤ m.factorization 241 := by
  have hp : Nat.Prime 241 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  exact he3

private lemma ge_251_3 {m : ℕ} (hx : Ctx m) (hd : 251 ∣ m) : 3 ≤ m.factorization 251 := by
  have hp : Nat.Prime 251 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := sb hx hp he1 hx.hb.2.2.2.2.2.2.2.2.1 (by rw [sp_1 hp]; norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  exact he3

private lemma ge_257_1 {m : ℕ} (hx : Ctx m) (hd : 257 ∣ m) : 1 ≤ m.factorization 257 := by
  have hp : Nat.Prime 257 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma ge_263_2 {m : ℕ} (hx : Ctx m) (hd : 263 ∣ m) : 2 ≤ m.factorization 263 := by
  have hp : Nat.Prime 263 := by norm_num
  have he2 := g7 hx hd hp (by decide)
  exact he2

private lemma ge_269_2 {m : ℕ} (hx : Ctx m) (hd : 269 ∣ m) : 2 ≤ m.factorization 269 := by
  have hp : Nat.Prime 269 := by norm_num
  have he1 := g1 hx hd hp
  have he2 := se hx hp he1 (by norm_num) (by norm_num) euler_bad_151 (by rw [sp_1 hp]; norm_num)
  exact he2

private lemma ge_271_3 {m : ℕ} (hx : Ctx m) (hd : 271 ∣ m) : 3 ≤ m.factorization 271 := by
  have hp : Nat.Prime 271 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  have he3 := sb hx hp he2 hx.hb.2.1 (by rw [sp_2 hp]; norm_num)
  exact he3

private lemma ge_277_2 {m : ℕ} (hx : Ctx m) (hd : 277 ∣ m) : 2 ≤ m.factorization 277 := by
  have hp : Nat.Prime 277 := by norm_num
  have he2 := g3 hx hd hp (by norm_num)
  exact he2

private lemma ge_281_1 {m : ℕ} (hx : Ctx m) (hd : 281 ∣ m) : 1 ≤ m.factorization 281 := by
  have hp : Nat.Prime 281 := by norm_num
  have he1 := g1 hx hd hp
  exact he1

private lemma d_103_109_167_173 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 173) (h45 : 173 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 173 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 173, p5, p6}) : False := by
  have he4 := ge_173_1 hx h4d
  by_cases h5_cut : 283 ≤ p5
  · have h6_cut : 293 ≤ p6 := (gp_283_293 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_173_179 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_281_283 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_181 : p5 ≤ 181
        ·
          by_cases hs_p5_179 : p5 ≤ 179
          ·
            have hp_eq_p5 : p5 = 179 := le_antisymm hs_p5_179 hp5_lo
            subst hp_eq_p5
            have he5 := ge_179_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 733 739 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_733_739 hp6) (by norm_num) (by norm_num)
          · have hr_p5_181 : 181 ≤ p5 := (gp_179_181 hp5).resolve_left hs_p5_179
            have hp_eq_p5 : p5 = 181 := le_antisymm hs_p5_181 hr_p5_181
            subst hp_eq_p5
            have he5 := ge_181_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 701 709 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_701_709 hp6) (by norm_num) (by norm_num)
        · have hr_p5_191 : 191 ≤ p5 := (gp_181_191 hp5).resolve_left hs_p5_181
          by_cases hs_p5_191 : p5 ≤ 191
          ·
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hr_p5_191
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 577 587 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_577_587 hp6) (by norm_num) (by norm_num)
          · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
            by_cases hs_p5_193 : p5 ≤ 193
            ·
              have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
              subst hp_eq_p5
              have he5 := ge_193_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 563 569 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_563_569 hp6) (by norm_num) (by norm_num)
            · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
              have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
              subst hp_eq_p5
              have he5 := ge_197_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 523 541 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_523_541 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 509 521 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_509_521 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 449 457 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_449_457 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            by_cases hs_p5_227 : p5 ≤ 227
            ·
              have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
              subst hp_eq_p5
              have he5 := ge_227_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
            · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
              have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
              subst hp_eq_p5
              have he5 := ge_229_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 383 389 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_383_389 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_257 : p5 ≤ 257
      ·
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            by_cases hs_p5_251 : p5 ≤ 251
            ·
              have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
              subst hp_eq_p5
              have he5 := ge_251_3 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_3 (by norm_num) he5)
              exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
            · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
              have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
              subst hp_eq_p5
              have he5 := ge_257_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
      · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
        by_cases hs_p5_269 : p5 ≤ 269
        ·
          by_cases hs_p5_263 : p5 ≤ 263
          ·
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
            have hp_eq_p5 : p5 = 269 := le_antisymm hs_p5_269 hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
        · have hr_p5_271 : 271 ≤ p5 := (gp_269_271 hp5).resolve_left hs_p5_269
          by_cases hs_p5_271 : p5 ≤ 271
          ·
            have hp_eq_p5 : p5 = 271 := le_antisymm hs_p5_271 hr_p5_271
            subst hp_eq_p5
            have he5 := ge_271_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_277 : 277 ≤ p5 := (gp_271_277 hp5).resolve_left hs_p5_271
            by_cases hs_p5_277 : p5 ≤ 277
            ·
              have hp_eq_p5 : p5 = 277 := le_antisymm hs_p5_277 hr_p5_277
              subst hp_eq_p5
              have he5 := ge_277_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
            · have hr_p5_281 : 281 ≤ p5 := (gp_277_281 hp5).resolve_left hs_p5_277
              have hp_eq_p5 : p5 = 281 := le_antisymm hp5_hi hr_p5_281
              subst hp_eq_p5
              have he5 := ge_281_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_179 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 179) (h45 : 179 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 179 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 179, p5, p6}) : False := by
  have he4 := ge_179_2 hx h4d
  by_cases h5_cut : 281 ≤ p5
  · have h6_cut : 283 ≤ p6 := (gp_281_283 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_179_181 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_277_281 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          by_cases hs_p5_181 : p5 ≤ 181
          ·
            have hp_eq_p5 : p5 = 181 := le_antisymm hs_p5_181 hp5_lo
            subst hp_eq_p5
            have he5 := ge_181_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 617 619 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_617_619 hp6) (by norm_num) (by norm_num)
          · have hr_p5_191 : 191 ≤ p5 := (gp_181_191 hp5).resolve_left hs_p5_181
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hr_p5_191
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 523 541 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_523_541 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 509 521 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_509_521 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 479 487 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_479_487 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 467 479 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_467_479 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            by_cases hs_p5_227 : p5 ≤ 227
            ·
              have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
              subst hp_eq_p5
              have he5 := ge_227_1 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_1 (by norm_num) he5)
              exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
            · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
              have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
              subst hp_eq_p5
              have he5 := ge_229_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_251 : p5 ≤ 251
      ·
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 349 353 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_349_353 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
      · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
        by_cases hs_p5_263 : p5 ≤ 263
        ·
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
          by_cases hs_p5_269 : p5 ≤ 269
          ·
            have hp_eq_p5 : p5 = 269 := le_antisymm hs_p5_269 hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_271 : 271 ≤ p5 := (gp_269_271 hp5).resolve_left hs_p5_269
            by_cases hs_p5_271 : p5 ≤ 271
            ·
              have hp_eq_p5 : p5 = 271 := le_antisymm hs_p5_271 hr_p5_271
              subst hp_eq_p5
              have he5 := ge_271_3 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_3 (by norm_num) he5)
              exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
            · have hr_p5_277 : 277 ≤ p5 := (gp_271_277 hp5).resolve_left hs_p5_271
              have hp_eq_p5 : p5 = 277 := le_antisymm hp5_hi hr_p5_277
              subst hp_eq_p5
              have he5 := ge_277_2 hx h5d
              have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
              have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
              have hl5 := (lo_of_ge_2 (by norm_num) he5)
              exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
                (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_181 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 181) (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 181, p5, p6}) : False := by
  have he4 := ge_181_5 hx h4d
  by_cases h5_cut : 277 ≤ p5
  · have h6_cut : 281 ≤ p6 := (gp_277_281 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_181_191 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_271_277 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          by_cases hs_p5_191 : p5 ≤ 191
          ·
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hp5_lo
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 503 509 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_503_509 hp6) (by norm_num) (by norm_num)
          · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 491 499 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_491_499 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          by_cases hs_p5_197 : p5 ≤ 197
          ·
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 467 479 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_467_479 hp6) (by norm_num) (by norm_num)
          · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 457 461 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_457_461 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 367 373 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_367_373 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          by_cases hs_p5_227 : p5 ≤ 227
          ·
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
          · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 349 353 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_349_353 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_251 : p5 ≤ 251
      ·
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
      · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
        by_cases hs_p5_263 : p5 ≤ 263
        ·
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
          by_cases hs_p5_269 : p5 ≤ 269
          ·
            have hp_eq_p5 : p5 = 269 := le_antisymm hs_p5_269 hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_271 : 271 ≤ p5 := (gp_269_271 hp5).resolve_left hs_p5_269
            have hp_eq_p5 : p5 = 271 := le_antisymm hp5_hi hr_p5_271
            subst hp_eq_p5
            have he5 := ge_271_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 269 ≤ p5
  · have h6_cut : 271 ≤ p6 := (gp_269_271 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_263_269 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 431 433 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_431_433 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          by_cases hs_p5_197 : p5 ≤ 197
          ·
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
          · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_251 : p5 ≤ 251
        ·
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hp5_hi hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 263 ≤ p5
  · have h6_cut : 269 ≤ p6 := (gp_263_269 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_257_263 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 401 409 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_401_409 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hp5_hi hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 263 ≤ p5
  · have h6_cut : 269 ≤ p6 := (gp_263_269 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_257_263 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 379 383 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_379_383 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          by_cases hs_p5_227 : p5 ≤ 227
          ·
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hp5_hi hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
          subst hp_eq_p5
          have he5 := ge_251_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hp5_lo
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
        subst hp_eq_p5
        have he5 := ge_239_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_227 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 227) (h45 : 227 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 227 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 227, p5, p6}) : False := by
  have he4 := ge_227_1 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_227_229 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_229 : p5 ≤ 229
    ·
      have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hp5_lo
      subst hp_eq_p5
      have he5 := ge_229_2 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
      have hl5 := (lo_of_ge_2 (by norm_num) he5)
      exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
        subst hp_eq_p5
        have he5 := ge_239_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_167_229 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < 229) (h45 : 229 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : 229 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 167)
    (hpf : m.primeFactors = {103, 109, 167, 229, p5, p6}) : False := by
  have he4 := ge_229_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_229_233 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_233_5 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
    have hl5 := (lo_of_ge_5 (by norm_num) he5)
    exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_167 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 167) (h34 : 167 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 167 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 167, p4, p5, p6}) : False := by
  have he3 := ge_167_1 hx h3d
  by_cases h4_cut : 233 ≤ p4
  · have h5_cut : 239 ≤ p5 := (gp_233_239 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_167_173 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_229_233 hp4).resolve_right h4_cut
    by_cases hs_p4_193 : p4 ≤ 193
    ·
      by_cases hs_p4_179 : p4 ≤ 179
      ·
        by_cases hs_p4_173 : p4 ≤ 173
        ·
          have hp_eq_p4 : p4 = 173 := le_antisymm hs_p4_173 hp4_lo
          subst hp_eq_p4
          exact d_103_109_167_173 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_179 : 179 ≤ p4 := (gp_173_179 hp4).resolve_left hs_p4_173
          have hp_eq_p4 : p4 = 179 := le_antisymm hs_p4_179 hr_p4_179
          subst hp_eq_p4
          exact d_103_109_167_179 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_181 : 181 ≤ p4 := (gp_179_181 hp4).resolve_left hs_p4_179
        by_cases hs_p4_181 : p4 ≤ 181
        ·
          have hp_eq_p4 : p4 = 181 := le_antisymm hs_p4_181 hr_p4_181
          subst hp_eq_p4
          exact d_103_109_167_181 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_191 : 191 ≤ p4 := (gp_181_191 hp4).resolve_left hs_p4_181
          by_cases hs_p4_191 : p4 ≤ 191
          ·
            have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hr_p4_191
            subst hp_eq_p4
            exact d_103_109_167_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
            have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
            subst hp_eq_p4
            exact d_103_109_167_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
      by_cases hs_p4_211 : p4 ≤ 211
      ·
        by_cases hs_p4_197 : p4 ≤ 197
        ·
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_167_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
          by_cases hs_p4_199 : p4 ≤ 199
          ·
            have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
            subst hp_eq_p4
            exact d_103_109_167_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
            have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
            subst hp_eq_p4
            exact d_103_109_167_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
        by_cases hs_p4_223 : p4 ≤ 223
        ·
          have hp_eq_p4 : p4 = 223 := le_antisymm hs_p4_223 hr_p4_223
          subst hp_eq_p4
          exact d_103_109_167_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_227 : 227 ≤ p4 := (gp_223_227 hp4).resolve_left hs_p4_223
          by_cases hs_p4_227 : p4 ≤ 227
          ·
            have hp_eq_p4 : p4 = 227 := le_antisymm hs_p4_227 hr_p4_227
            subst hp_eq_p4
            exact d_103_109_167_227 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_229 : 229 ≤ p4 := (gp_227_229 hp4).resolve_left hs_p4_227
            have hp_eq_p4 : p4 = 229 := le_antisymm hp4_hi hr_p4_229
            subst hp_eq_p4
            exact d_103_109_167_229 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_173_179 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 179) (h45 : 179 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 179 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 179, p5, p6}) : False := by
  have he4 := ge_179_2 hx h4d
  by_cases h5_cut : 271 ≤ p5
  · have h6_cut : 277 ≤ p6 := (gp_271_277 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_179_181 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_269_271 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          by_cases hs_p5_181 : p5 ≤ 181
          ·
            have hp_eq_p5 : p5 = 181 := le_antisymm hs_p5_181 hp5_lo
            subst hp_eq_p5
            have he5 := ge_181_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 547 557 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_547_557 hp6) (by norm_num) (by norm_num)
          · have hr_p5_191 : 191 ≤ p5 := (gp_181_191 hp5).resolve_left hs_p5_181
            have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hr_p5_191
            subst hp_eq_p5
            have he5 := ge_191_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 467 479 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_467_479 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 457 461 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_457_461 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 439 443 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_439_443 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 421 431 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_421_431 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 379 383 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_379_383 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_241 : p5 ≤ 241
      ·
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          by_cases hs_p5_229 : p5 ≤ 229
          ·
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
          · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
      · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
        by_cases hs_p5_257 : p5 ≤ 257
        ·
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
          by_cases hs_p5_263 : p5 ≤ 263
          ·
            have hp_eq_p5 : p5 = 263 := le_antisymm hs_p5_263 hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
          · have hr_p5_269 : 269 ≤ p5 := (gp_263_269 hp5).resolve_left hs_p5_263
            have hp_eq_p5 : p5 = 269 := le_antisymm hp5_hi hr_p5_269
            subst hp_eq_p5
            have he5 := ge_269_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_181 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 181) (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 181, p5, p6}) : False := by
  have he4 := ge_181_5 hx h4d
  by_cases h5_cut : 269 ≤ p5
  · have h6_cut : 271 ≤ p6 := (gp_269_271 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_181_191 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_263_269 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hp5_lo
          subst hp_eq_p5
          have he5 := ge_191_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 457 461 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_457_461 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 443 449 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_443_449 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 421 431 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_421_431 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          by_cases hs_p5_199 : p5 ≤ 199
          ·
            have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
            subst hp_eq_p5
            have he5 := ge_199_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
          · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_239 : p5 ≤ 239
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          by_cases hs_p5_233 : p5 ≤ 233
          ·
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
          · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
      · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
        by_cases hs_p5_251 : p5 ≤ 251
        ·
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
          by_cases hs_p5_257 : p5 ≤ 257
          ·
            have hp_eq_p5 : p5 = 257 := le_antisymm hs_p5_257 hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_263 : 263 ≤ p5 := (gp_257_263 hp5).resolve_left hs_p5_257
            have hp_eq_p5 : p5 = 263 := le_antisymm hp5_hi hr_p5_263
            subst hp_eq_p5
            have he5 := ge_263_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 379 383 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_379_383 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 373 379 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_373_379 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          by_cases hs_p5_229 : p5 ≤ 229
          ·
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 367 373 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_367_373 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          by_cases hs_p5_223 : p5 ≤ 223
          ·
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
          · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
            have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
            subst hp_eq_p5
            have he5 := ge_227_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 257 ≤ p5
  · have h6_cut : 263 ≤ p6 := (gp_257_263 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_251_257 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 349 353 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_349_353 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          by_cases hs_p5_241 : p5 ≤ 241
          ·
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
          · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
            have hp_eq_p5 : p5 = 251 := le_antisymm hp5_hi hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hp5_lo
      subst hp_eq_p5
      have he5 := ge_227_1 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
      have hl5 := (lo_of_ge_1 (by norm_num) he5)
      exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_173_227 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < 227) (h45 : 227 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : 227 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 1 ≤ m.factorization 173)
    (hpf : m.primeFactors = {103, 109, 173, 227, p5, p6}) : False := by
  have he4 := ge_227_1 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_227_229 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_229_2 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_1 (by norm_num) he3); have hl4 := (lo_of_ge_1 (by norm_num) he4)
    have hl5 := (lo_of_ge_2 (by norm_num) he5)
    exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_173 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 173) (h34 : 173 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 173 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 173, p4, p5, p6}) : False := by
  have he3 := ge_173_1 hx h3d
  by_cases h4_cut : 229 ≤ p4
  · have h5_cut : 233 ≤ p5 := (gp_229_233 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_173_179 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_227_229 hp4).resolve_right h4_cut
    by_cases hs_p4_193 : p4 ≤ 193
    ·
      by_cases hs_p4_181 : p4 ≤ 181
      ·
        by_cases hs_p4_179 : p4 ≤ 179
        ·
          have hp_eq_p4 : p4 = 179 := le_antisymm hs_p4_179 hp4_lo
          subst hp_eq_p4
          exact d_103_109_173_179 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_181 : 181 ≤ p4 := (gp_179_181 hp4).resolve_left hs_p4_179
          have hp_eq_p4 : p4 = 181 := le_antisymm hs_p4_181 hr_p4_181
          subst hp_eq_p4
          exact d_103_109_173_181 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_191 : 191 ≤ p4 := (gp_181_191 hp4).resolve_left hs_p4_181
        by_cases hs_p4_191 : p4 ≤ 191
        ·
          have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hr_p4_191
          subst hp_eq_p4
          exact d_103_109_173_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
          have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
          subst hp_eq_p4
          exact d_103_109_173_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        by_cases hs_p4_197 : p4 ≤ 197
        ·
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_173_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
          have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
          subst hp_eq_p4
          exact d_103_109_173_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        by_cases hs_p4_211 : p4 ≤ 211
        ·
          have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
          subst hp_eq_p4
          exact d_103_109_173_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
          by_cases hs_p4_223 : p4 ≤ 223
          ·
            have hp_eq_p4 : p4 = 223 := le_antisymm hs_p4_223 hr_p4_223
            subst hp_eq_p4
            exact d_103_109_173_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
          · have hr_p4_227 : 227 ≤ p4 := (gp_223_227 hp4).resolve_left hs_p4_223
            have hp_eq_p4 : p4 = 227 := le_antisymm hp4_hi hr_p4_227
            subst hp_eq_p4
            exact d_103_109_173_227 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_179_181 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 181) (h45 : 181 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 181 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 181, p5, p6}) : False := by
  have he4 := ge_181_5 hx h4d
  by_cases h5_cut : 263 ≤ p5
  · have h6_cut : 269 ≤ p6 := (gp_263_269 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_181_191 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_257_263 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_191 : p5 ≤ 191
        ·
          have hp_eq_p5 : p5 = 191 := le_antisymm hs_p5_191 hp5_lo
          subst hp_eq_p5
          have he5 := ge_191_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 421 431 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_421_431 hp6) (by norm_num) (by norm_num)
        · have hr_p5_193 : 193 ≤ p5 := (gp_191_193 hp5).resolve_left hs_p5_191
          by_cases hs_p5_193 : p5 ≤ 193
          ·
            have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hr_p5_193
            subst hp_eq_p5
            have he5 := ge_193_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 409 419 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_409_419 hp6) (by norm_num) (by norm_num)
          · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
            have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
            subst hp_eq_p5
            have he5 := ge_197_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 389 397 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_389_397 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 383 389 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_383_389 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          by_cases hs_p5_229 : p5 ≤ 229
          ·
            have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
            subst hp_eq_p5
            have he5 := ge_229_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
            have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
            subst hp_eq_p5
            have he5 := ge_233_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_241 : p5 ≤ 241
        ·
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hs_p5_241 hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_251 : 251 ≤ p5 := (gp_241_251 hp5).resolve_left hs_p5_241
          by_cases hs_p5_251 : p5 ≤ 251
          ·
            have hp_eq_p5 : p5 = 251 := le_antisymm hs_p5_251 hr_p5_251
            subst hp_eq_p5
            have he5 := ge_251_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
          · have hr_p5_257 : 257 ≤ p5 := (gp_251_257 hp5).resolve_left hs_p5_251
            have hp_eq_p5 : p5 = 257 := le_antisymm hp5_hi hr_p5_257
            subst hp_eq_p5
            have he5 := ge_257_1 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_1 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 367 373 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_367_373 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 353 359 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_353_359 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 313 317 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_313_317 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 347 349 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_347_349 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 311 313 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_311_313 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_179_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 179)
    (hpf : m.primeFactors = {103, 109, 179, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hp5_lo
      subst hp_eq_p5
      have he5 := ge_227_1 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
      have hl5 := (lo_of_ge_1 (by norm_num) he5)
      exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hr_p5_229
      subst hp_eq_p5
      have he5 := ge_229_2 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
      have hl5 := (lo_of_ge_2 (by norm_num) he5)
      exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_179 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 179) (h34 : 179 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 179 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 179, p4, p5, p6}) : False := by
  have he3 := ge_179_2 hx h3d
  by_cases h4_cut : 227 ≤ p4
  · have h5_cut : 229 ≤ p5 := (gp_227_229 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_179_181 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_223_227 hp4).resolve_right h4_cut
    by_cases hs_p4_193 : p4 ≤ 193
    ·
      by_cases hs_p4_181 : p4 ≤ 181
      ·
        have hp_eq_p4 : p4 = 181 := le_antisymm hs_p4_181 hp4_lo
        subst hp_eq_p4
        exact d_103_109_179_181 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_191 : 191 ≤ p4 := (gp_181_191 hp4).resolve_left hs_p4_181
        by_cases hs_p4_191 : p4 ≤ 191
        ·
          have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hr_p4_191
          subst hp_eq_p4
          exact d_103_109_179_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
          have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
          subst hp_eq_p4
          exact d_103_109_179_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        by_cases hs_p4_197 : p4 ≤ 197
        ·
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_179_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
          have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
          subst hp_eq_p4
          exact d_103_109_179_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        by_cases hs_p4_211 : p4 ≤ 211
        ·
          have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
          subst hp_eq_p4
          exact d_103_109_179_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
          have hp_eq_p4 : p4 = 223 := le_antisymm hp4_hi hr_p4_223
          subst hp_eq_p4
          exact d_103_109_179_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_181_191 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 191) (h45 : 191 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 191 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 191, p5, p6}) : False := by
  have he4 := ge_191_5 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_191_193 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_197 : p5 ≤ 197
      ·
        by_cases hs_p5_193 : p5 ≤ 193
        ·
          have hp_eq_p5 : p5 = 193 := le_antisymm hs_p5_193 hp5_lo
          subst hp_eq_p5
          have he5 := ge_193_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 359 367 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_359_367 hp6) (by norm_num) (by norm_num)
        · have hr_p5_197 : 197 ≤ p5 := (gp_193_197 hp5).resolve_left hs_p5_193
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hr_p5_197
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
      · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          by_cases hs_p5_211 : p5 ≤ 211
          ·
            have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
            subst hp_eq_p5
            have he5 := ge_211_5 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_5 (by norm_num) he5)
            exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
          · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
            have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
            subst hp_eq_p5
            have he5 := ge_223_8 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_8 (by norm_num) he5)
            exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 281 283 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_281_283 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 337 347 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_337_347 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 331 337 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_331_337 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          by_cases hs_p5_239 : p5 ≤ 239
          ·
            have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
            subst hp_eq_p5
            have he5 := ge_239_2 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_2 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
          · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
            have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
            subst hp_eq_p5
            have he5 := ge_241_3 hx h5d
            have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
            have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
            have hl5 := (lo_of_ge_3 (by norm_num) he5)
            exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 251 ≤ p5
  · have h6_cut : 257 ≤ p6 := (gp_251_257 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_241_251 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        by_cases hs_p5_199 : p5 ≤ 199
        ·
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 317 331 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_317_331 hp6) (by norm_num) (by norm_num)
        · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 269 271 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_269_271 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_233 : p5 ≤ 233
      ·
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
        by_cases hs_p5_239 : p5 ≤ 239
        ·
          have hp_eq_p5 : p5 = 239 := le_antisymm hs_p5_239 hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_241 : 241 ≤ p5 := (gp_239_241 hp5).resolve_left hs_p5_239
          have hp_eq_p5 : p5 = 241 := le_antisymm hp5_hi hr_p5_241
          subst hp_eq_p5
          have he5 := ge_241_3 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_3 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        by_cases hs_p5_223 : p5 ≤ 223
        ·
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_227 : p5 ≤ 227
    ·
      by_cases hs_p5_223 : p5 ≤ 223
      ·
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
        subst hp_eq_p5
        have he5 := ge_233_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_181_223 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < 223) (h45 : 223 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : 223 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 181)
    (hpf : m.primeFactors = {103, 109, 181, 223, p5, p6}) : False := by
  have he4 := ge_223_8 hx h4d
  by_cases h5_cut : 229 ≤ p5
  · have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_223_227 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_227_229 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 227 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_227_1 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_8 (by norm_num) he4)
    have hl5 := (lo_of_ge_1 (by norm_num) he5)
    exact close_mono6_u 229 233 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_229_233 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_181 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 181) (h34 : 181 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 181 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 181, p4, p5, p6}) : False := by
  have he3 := ge_181_5 hx h3d
  by_cases h4_cut : 227 ≤ p4
  · have h5_cut : 229 ≤ p5 := (gp_227_229 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_181_191 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_223_227 hp4).resolve_right h4_cut
    by_cases hs_p4_197 : p4 ≤ 197
    ·
      by_cases hs_p4_191 : p4 ≤ 191
      ·
        have hp_eq_p4 : p4 = 191 := le_antisymm hs_p4_191 hp4_lo
        subst hp_eq_p4
        exact d_103_109_181_191 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_193 : 193 ≤ p4 := (gp_191_193 hp4).resolve_left hs_p4_191
        by_cases hs_p4_193 : p4 ≤ 193
        ·
          have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hr_p4_193
          subst hp_eq_p4
          exact d_103_109_181_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
          have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
          subst hp_eq_p4
          exact d_103_109_181_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
        subst hp_eq_p4
        exact d_103_109_181_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        by_cases hs_p4_211 : p4 ≤ 211
        ·
          have hp_eq_p4 : p4 = 211 := le_antisymm hs_p4_211 hr_p4_211
          subst hp_eq_p4
          exact d_103_109_181_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
        · have hr_p4_223 : 223 ≤ p4 := (gp_211_223 hp4).resolve_left hs_p4_211
          have hp_eq_p4 : p4 = 223 := le_antisymm hp4_hi hr_p4_223
          subst hp_eq_p4
          exact d_103_109_181_223 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_191_193 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 193) (h45 : 193 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 193 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 193, p5, p6}) : False := by
  have he4 := ge_193_2 hx h4d
  by_cases h5_cut : 241 ≤ p5
  · have h6_cut : 251 ≤ p6 := (gp_241_251 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_193_197 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_239_241 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        by_cases hs_p5_197 : p5 ≤ 197
        ·
          have hp_eq_p5 : p5 = 197 := le_antisymm hs_p5_197 hp5_lo
          subst hp_eq_p5
          have he5 := ge_197_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 307 311 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_307_311 hp6) (by norm_num) (by norm_num)
        · have hr_p5_199 : 199 ≤ p5 := (gp_197_199 hp5).resolve_left hs_p5_197
          have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hr_p5_199
          subst hp_eq_p5
          have he5 := ge_199_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 277 281 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_277_281 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_229 : p5 ≤ 229
      ·
        by_cases hs_p5_227 : p5 ≤ 227
        ·
          have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
          subst hp_eq_p5
          have he5 := ge_227_1 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_1 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
        · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
      · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
        by_cases hs_p5_233 : p5 ≤ 233
        ·
          have hp_eq_p5 : p5 = 233 := le_antisymm hs_p5_233 hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_239 : 239 ≤ p5 := (gp_233_239 hp5).resolve_left hs_p5_233
          have hp_eq_p5 : p5 = 239 := le_antisymm hp5_hi hr_p5_239
          subst hp_eq_p5
          have he5 := ge_239_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_191_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
        subst hp_eq_p5
        have he5 := ge_199_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 293 307 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_293_307 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 271 277 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_271_277 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_191_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_191_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 5 ≤ m.factorization 191)
    (hpf : m.primeFactors = {103, 109, 191, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 229 ≤ p5
  · have h6_cut : 233 ≤ p6 := (gp_229_233 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_227_229 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hp5_lo
      subst hp_eq_p5
      have he5 := ge_223_8 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
      have hl5 := (lo_of_ge_8 (by norm_num) he5)
      exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      have hp_eq_p5 : p5 = 227 := le_antisymm hp5_hi hr_p5_227
      subst hp_eq_p5
      have he5 := ge_227_1 hx h5d
      have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
      have hl3 := (lo_of_ge_5 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
      have hl5 := (lo_of_ge_1 (by norm_num) he5)
      exact close_mono6_u 229 233 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_229_233 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_191 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 191) (h34 : 191 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 191 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 191, p4, p5, p6}) : False := by
  have he3 := ge_191_5 hx h3d
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 227 ≤ p5 := (gp_223_227 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 229 ≤ p6 := (gp_227_229 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_191_193 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_211_223 hp4).resolve_right h4_cut
    by_cases hs_p4_197 : p4 ≤ 197
    ·
      by_cases hs_p4_193 : p4 ≤ 193
      ·
        have hp_eq_p4 : p4 = 193 := le_antisymm hs_p4_193 hp4_lo
        subst hp_eq_p4
        exact d_103_109_191_193 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_197 : 197 ≤ p4 := (gp_193_197 hp4).resolve_left hs_p4_193
        have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hr_p4_197
        subst hp_eq_p4
        exact d_103_109_191_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
        subst hp_eq_p4
        exact d_103_109_191_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        have hp_eq_p4 : p4 = 211 := le_antisymm hp4_hi hr_p4_211
        subst hp_eq_p4
        exact d_103_109_191_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_193_197 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < 197) (h45 : 197 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : 197 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 193)
    (hpf : m.primeFactors = {103, 109, 193, 197, p5, p6}) : False := by
  have he4 := ge_197_2 hx h4d
  by_cases h5_cut : 239 ≤ p5
  · have h6_cut : 241 ≤ p6 := (gp_239_241 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_197_199 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_233_239 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_199 : p5 ≤ 199
      ·
        have hp_eq_p5 : p5 = 199 := le_antisymm hs_p5_199 hp5_lo
        subst hp_eq_p5
        have he5 := ge_199_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 283 293 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_283_293 hp6) (by norm_num) (by norm_num)
      · have hr_p5_211 : 211 ≤ p5 := (gp_199_211 hp5).resolve_left hs_p5_199
        by_cases hs_p5_211 : p5 ≤ 211
        ·
          have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hr_p5_211
          subst hp_eq_p5
          have he5 := ge_211_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
        · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
          have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
          subst hp_eq_p5
          have he5 := ge_223_8 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_8 (by norm_num) he5)
          exact close_mono6_u 251 257 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_251_257 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        by_cases hs_p5_229 : p5 ≤ 229
        ·
          have hp_eq_p5 : p5 = 229 := le_antisymm hs_p5_229 hr_p5_229
          subst hp_eq_p5
          have he5 := ge_229_2 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_2 (by norm_num) he5)
          exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
        · have hr_p5_233 : 233 ≤ p5 := (gp_229_233 hp5).resolve_left hs_p5_229
          have hp_eq_p5 : p5 = 233 := le_antisymm hp5_hi hr_p5_233
          subst hp_eq_p5
          have he5 := ge_233_5 hx h5d
          have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
          have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
          have hl5 := (lo_of_ge_5 (by norm_num) he5)
          exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_193_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 193)
    (hpf : m.primeFactors = {103, 109, 193, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 263 269 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_263_269 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 239 241 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_239_241 hp6) (by norm_num) (by norm_num)

private lemma d_103_109_193_211 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < 211) (h45 : 211 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : 211 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 193)
    (hpf : m.primeFactors = {103, 109, 193, 211, p5, p6}) : False := by
  have he4 := ge_211_5 hx h4d
  by_cases h5_cut : 227 ≤ p5
  · have h6_cut : 229 ≤ p6 := (gp_227_229 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_211_223 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_223_227 hp5).resolve_right h5_cut
    have hp_eq_p5 : p5 = 223 := le_antisymm hp5_hi hp5_lo
    subst hp_eq_p5
    have he5 := ge_223_8 hx h5d
    have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
    have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_5 (by norm_num) he4)
    have hl5 := (lo_of_ge_8 (by norm_num) he5)
    exact close_mono6_u 229 233 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_229_233 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_193 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 193) (h34 : 193 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 193 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 193, p4, p5, p6}) : False := by
  have he3 := ge_193_2 hx h3d
  by_cases h4_cut : 223 ≤ p4
  · have h5_cut : 227 ≤ p5 := (gp_223_227 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 229 ≤ p6 := (gp_227_229 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_193_197 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_211_223 hp4).resolve_right h4_cut
    by_cases hs_p4_197 : p4 ≤ 197
    ·
      have hp_eq_p4 : p4 = 197 := le_antisymm hs_p4_197 hp4_lo
      subst hp_eq_p4
      exact d_103_109_193_197 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
    · have hr_p4_199 : 199 ≤ p4 := (gp_197_199 hp4).resolve_left hs_p4_197
      by_cases hs_p4_199 : p4 ≤ 199
      ·
        have hp_eq_p4 : p4 = 199 := le_antisymm hs_p4_199 hr_p4_199
        subst hp_eq_p4
        exact d_103_109_193_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf
      · have hr_p4_211 : 211 ≤ p4 := (gp_199_211 hp4).resolve_left hs_p4_199
        have hp_eq_p4 : p4 = 211 := le_antisymm hp4_hi hr_p4_211
        subst hp_eq_p4
        exact d_103_109_193_211 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

private lemma d_103_109_197_199 {m p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 197) (h34 : 197 < 199) (h45 : 199 < p5) (h56 : p5 < p6)
    (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 197 ∣ m) (h4d : 199 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109) (he3 : 2 ≤ m.factorization 197)
    (hpf : m.primeFactors = {103, 109, 197, 199, p5, p6}) : False := by
  have he4 := ge_199_2 hx h4d
  by_cases h5_cut : 233 ≤ p5
  · have h6_cut : 239 ≤ p6 := (gp_233_239 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl h5_cut h6_cut (by norm_num)
  · have hp5_lo := (gp_199_211 hp5).resolve_left (not_le_of_gt h45)
    have hp5_hi := (gp_229_233 hp5).resolve_right h5_cut
    by_cases hs_p5_223 : p5 ≤ 223
    ·
      by_cases hs_p5_211 : p5 ≤ 211
      ·
        have hp_eq_p5 : p5 = 211 := le_antisymm hs_p5_211 hp5_lo
        subst hp_eq_p5
        have he5 := ge_211_5 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_5 (by norm_num) he5)
        exact close_mono6_u 257 263 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_257_263 hp6) (by norm_num) (by norm_num)
      · have hr_p5_223 : 223 ≤ p5 := (gp_211_223 hp5).resolve_left hs_p5_211
        have hp_eq_p5 : p5 = 223 := le_antisymm hs_p5_223 hr_p5_223
        subst hp_eq_p5
        have he5 := ge_223_8 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_8 (by norm_num) he5)
        exact close_mono6_u 241 251 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_241_251 hp6) (by norm_num) (by norm_num)
    · have hr_p5_227 : 227 ≤ p5 := (gp_223_227 hp5).resolve_left hs_p5_223
      by_cases hs_p5_227 : p5 ≤ 227
      ·
        have hp_eq_p5 : p5 = 227 := le_antisymm hs_p5_227 hr_p5_227
        subst hp_eq_p5
        have he5 := ge_227_1 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_1 (by norm_num) he5)
        exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)
      · have hr_p5_229 : 229 ≤ p5 := (gp_227_229 hp5).resolve_left hs_p5_227
        have hp_eq_p5 : p5 = 229 := le_antisymm hp5_hi hr_p5_229
        subst hp_eq_p5
        have he5 := ge_229_2 hx h5d
        have hl1 := (lo_of_ge_2 (by norm_num) he1); have hl2 := (lo_of_ge_5 (by norm_num) he2)
        have hl3 := (lo_of_ge_2 (by norm_num) he3); have hl4 := (lo_of_ge_2 (by norm_num) he4)
        have hl5 := (lo_of_ge_2 (by norm_num) he5)
        exact close_mono6_u 233 239 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp6 h12 h23 h34 h45 h56 hpf
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          hl1 hl2 hl3 hl4 hl5 (up_std hx.hm0 (by norm_num) h1d) (up_std hx.hm0 (by norm_num) h2d) (up_std hx.hm0 (by norm_num) h3d) (up_std hx.hm0 (by norm_num) h4d) (up_std hx.hm0 (by norm_num) h5d) (gp_233_239 hp6) (by norm_num) (by norm_num)

private lemma c_103_109_197 {m p4 p5 p6 : ℕ} (hx : Ctx m)
    (h12 : 103 < 109) (h23 : 109 < 197) (h34 : 197 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4 : p4.Prime) (hp5 : p5.Prime) (hp6 : p6.Prime)
    (h1d : 103 ∣ m) (h2d : 109 ∣ m) (h3d : 197 ∣ m) (h4d : p4 ∣ m) (h5d : p5 ∣ m)
    (he1 : 2 ≤ m.factorization 103) (he2 : 5 ≤ m.factorization 109)
    (hpf : m.primeFactors = {103, 109, 197, p4, p5, p6}) : False := by
  have he3 := ge_197_2 hx h3d
  by_cases h4_cut : 211 ≤ p4
  · have h5_cut : 223 ≤ p5 := (gp_211_223 hp5).resolve_left (not_le_of_gt (lt_of_le_of_lt h4_cut h45))
    have h6_cut : 227 ≤ p6 := (gp_223_227 hp6).resolve_left (not_le_of_gt (lt_of_le_of_lt h5_cut h56))
    exact elim_upper_m6 hx.hm0 hx.heq (by norm_num) (by norm_num) (by norm_num) hp4 hp5 hp6 h12 h23 h34 h45 h56 hpf
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl le_rfl h4_cut h5_cut h6_cut (by norm_num)
  · have hp4_lo := (gp_197_199 hp4).resolve_left (not_le_of_gt h34)
    have hp4_hi := (gp_199_211 hp4).resolve_right h4_cut
    have hp_eq_p4 : p4 = 199 := le_antisymm hp4_hi hp4_lo
    subst hp_eq_p4
    exact d_103_109_197_199 hx h12 h23 h34 h45 h56 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 he3 hpf

theorem OMA.solution : OMA.R_mo_235576_R3_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro m hodd hc6 hge hp1d hgt1 hp2d hgt2 hle_old hm3 hm7 _h841 _h6889 hs_e
    hs3 hs5 hs7 hs17 hs19 hs29 hs31 hs41 hs43 hs53 hs67 _h13 _h4 heq
  have hm0 : m ≠ 0 := by rintro rfl; simp at hodd
  obtain ⟨p1, p2, p3, p4, p5, p6, h12, h23, h34, h45, h56,
    hp1, hp2, hp3, hp4, hp5, hp6, h1d, h2d, h3d, h4d, h5d, h6d, hpf⟩ :=
    omega6_decompose hm0 hc6
  have hmem_p : ∀ {x : ℕ}, x.Prime → x ∣ m → x ∈ ({p1, p2, p3, p4, p5, p6} : Finset ℕ) := by
    intro x hxp hxd; rw [← hpf]; exact Nat.mem_primeFactors.mpr ⟨hxp, hxd, hm0⟩
  have hp1_eq : p1 = 103 := by
    have hm1 := hmem_p (by norm_num) hp1d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
    have hle : p1 ≤ 103 := by rcases hm1 with h | h | h | h | h | h <;> linarith only [h, h12, h23, h34, h45, h56]
    exact le_antisymm hle (hge p1 hp1 h1d)
  subst hp1_eq
  have hp2_eq : p2 = 109 := by
    have hm2 := hmem_p (by norm_num) hp2d
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm2
    have hle : p2 ≤ 109 := by
      rcases hm2 with h | h | h | h | h | h
      · exfalso; linarith only [h, h12]
      · exact le_of_eq h.symm
      · linarith only [h, h23]
      · linarith only [h, h23, h34]
      · linarith only [h, h23, h34, h45]
      · linarith only [h, h23, h34, h45, h56]
    exact le_antisymm hle (hgt1 p2 hp2 h2d h12)
  subst hp2_eq
  have hp3_lo : 167 ≤ p3 := hgt2 p3 hp3 h3d h23
  have hp3_hi : p3 ≤ 197 := by
    obtain ⟨q, hqp, hqd, hgtq, hqhi⟩ := hle_old
    have hqm := hmem_p hqp hqd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm
    rcases hqm with h | h | h | h | h | h <;> linarith only [h, h12, hgtq, hqhi, h34, h45, h56]
  have hbads : HBads m := ⟨hs3, hs5, hs7, hs17, hs19, hs29, hs31, hs41, hs43, hs53, hs67⟩
  have hx : Ctx m := ⟨hm0, hm3, hm7, heq, hs_e, hbads⟩
  have he1 := ge_103_2 hx h1d
  have he2 := ge_109_5 hx h2d
  by_cases hs_p3_179 : p3 ≤ 179
  ·
    by_cases hs_p3_167 : p3 ≤ 167
    ·
      have hp_eq_p3 : p3 = 167 := le_antisymm hs_p3_167 hp3_lo
      subst hp_eq_p3
      exact c_103_109_167 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
    · have hr_p3_173 : 173 ≤ p3 := (gp_167_173 hp3).resolve_left hs_p3_167
      by_cases hs_p3_173 : p3 ≤ 173
      ·
        have hp_eq_p3 : p3 = 173 := le_antisymm hs_p3_173 hr_p3_173
        subst hp_eq_p3
        exact c_103_109_173 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
      · have hr_p3_179 : 179 ≤ p3 := (gp_173_179 hp3).resolve_left hs_p3_173
        have hp_eq_p3 : p3 = 179 := le_antisymm hs_p3_179 hr_p3_179
        subst hp_eq_p3
        exact c_103_109_179 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
  · have hr_p3_181 : 181 ≤ p3 := (gp_179_181 hp3).resolve_left hs_p3_179
    by_cases hs_p3_191 : p3 ≤ 191
    ·
      by_cases hs_p3_181 : p3 ≤ 181
      ·
        have hp_eq_p3 : p3 = 181 := le_antisymm hs_p3_181 hr_p3_181
        subst hp_eq_p3
        exact c_103_109_181 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
      · have hr_p3_191 : 191 ≤ p3 := (gp_181_191 hp3).resolve_left hs_p3_181
        have hp_eq_p3 : p3 = 191 := le_antisymm hs_p3_191 hr_p3_191
        subst hp_eq_p3
        exact c_103_109_191 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
    · have hr_p3_193 : 193 ≤ p3 := (gp_191_193 hp3).resolve_left hs_p3_191
      by_cases hs_p3_193 : p3 ≤ 193
      ·
        have hp_eq_p3 : p3 = 193 := le_antisymm hs_p3_193 hr_p3_193
        subst hp_eq_p3
        exact c_103_109_193 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
      · have hr_p3_197 : 197 ≤ p3 := (gp_193_197 hp3).resolve_left hs_p3_193
        have hp_eq_p3 : p3 = 197 := le_antisymm hp3_hi hr_p3_197
        subst hp_eq_p3
        exact c_103_109_197 hx h12 h23 h34 h45 h56 hp4 hp5 hp6 h1d h2d h3d h4d h5d he1 he2 hpf
