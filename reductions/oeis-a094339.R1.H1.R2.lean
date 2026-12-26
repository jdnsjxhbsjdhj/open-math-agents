import OMAReductions.R_oeis_a094339_R1
import Mathlib

-- Reduction oeis-a094339.R1.H1.R2 of oeis-a094339.R1.H1.
-- Credit: @PaulClark4AWC
--
-- We eliminate both the universal tail quantifier (infinitely often) and all odd 2-adic
-- valuations unconditionally using two structural properties of A094339:
--   1. Divisor closure: for every n >= 2, prefixList n is closed under positive divisors.
--   2. 2-adic double-step lemma: for every n >= 1, 2 * a (n + 1) divides either
--      (prefixList n).sum or (prefixList (n + 1)).sum, because S_n = c * a(n+1) and
--      S_{n+1} = (c + 1) * a(n+1) where one of c, c + 1 is even.
-- Thus R1.H1 reduces to single-hit divisibility of terms a n by integers with even 2-adic
-- valuation, split cleanly into odd integers u >= 3 (H1, covering all m not divisible by 4)
-- and positive even powers of 2 times odd integers 4^k * u (H2, covering all multiples of 4).

namespace OMA.R_oeis_a094339_R1_H1_R2

open OMA.S_oeis_a094339

private def nextSet (l : List ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ m ∉ l ∧ m ∣ l.sum}

private theorem prefixList_two_add (k : ℕ) :
    prefixList (k + 2) = prefixList (k + 1) ++ [sInf (nextSet (prefixList (k + 1)))] := rfl

private theorem a_two_add (k : ℕ) : a (k + 2) = sInf (nextSet (prefixList (k + 1))) := by
  rw [a, prefixList_two_add, List.getLastD_concat]

private theorem lt_sum_of_mem (l : List ℕ) (hpos : ∀ x ∈ l, 1 ≤ x) (hlen : 2 ≤ l.length)
    {x : ℕ} (hx : x ∈ l) : x < l.sum := by
  have hsum := List.sum_erase hx
  have hlen' : (l.erase x).length = l.length - 1 := List.length_erase_of_mem hx
  have hpos' : ∀ y ∈ l.erase x, 1 ≤ y := fun y hy => hpos y (List.mem_of_mem_erase hy)
  have hle := List.length_le_sum_of_one_le (l.erase x) hpos'
  omega

private theorem nextSet_nonempty (rest : List ℕ) (hpos : ∀ x ∈ rest, 1 ≤ x) :
    (nextSet (2 :: rest)).Nonempty := by
  rcases rest with _ | ⟨y, t⟩
  · exact ⟨1, by simp [nextSet]⟩
  · have hall : ∀ x ∈ 2 :: y :: t, 1 ≤ x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · norm_num
      · exact hpos x hx
    refine ⟨(2 :: y :: t).sum, ?_, ?_, dvd_refl _⟩
    · rw [List.sum_cons]; omega
    · intro hmem
      have := lt_sum_of_mem (2 :: y :: t) hall (by simp) hmem
      omega

private theorem prefix_invariant (k : ℕ) :
    ∃ rest : List ℕ, prefixList (k + 1) = 2 :: rest ∧ ∀ x ∈ rest, 1 ≤ x := by
  induction k with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨rest, hrest, hpos⟩ := ih
    have hne := nextSet_nonempty rest hpos
    rw [← hrest] at hne
    obtain ⟨h1, -, -⟩ := Nat.sInf_mem hne
    refine ⟨rest ++ [sInf (nextSet (prefixList (k + 1)))], ?_, ?_⟩
    · rw [show k + 1 + 1 = k + 2 by ring, prefixList_two_add, hrest]
      simp
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hpos x hx
      · rw [List.mem_singleton.1 hx]
        exact h1

private theorem step_structure : OMA.R_oeis_a094339_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨rest, hrest, hpos⟩ := prefix_invariant k
  have hne := nextSet_nonempty rest hpos
  rw [← hrest] at hne
  obtain ⟨h1, h2, h3⟩ := Nat.sInf_mem hne
  rw [show k + 1 + 1 = k + 2 by ring, a_two_add, prefixList_two_add]
  exact ⟨rfl, h2, h1, h3, fun m hm1 hm2 hm3 => Nat.sInf_le ⟨hm1, hm2, hm3⟩⟩

private theorem prefixList_two : prefixList 2 = [2, 1] := by
  have h1 : prefixList 1 = [2] := rfl
  have hstep := step_structure 1 le_rfl
  have hmem : a 2 = 1 := by
    have hge : 1 ≤ a 2 := hstep.2.2.1
    have hle : a 2 ≤ 1 := hstep.2.2.2.2 1 le_rfl (by simp [h1]) (by simp [h1])
    omega
  rw [hstep.1, h1, hmem]
  rfl

private theorem divisor_closed (n : ℕ) (hn : 2 ≤ n) :
    ∀ x ∈ prefixList n, ∀ d : ℕ, 1 ≤ d → d ∣ x → d ∈ prefixList n := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [prefixList_two]
    intro x hx d hd hdx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl
    · have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hdx
      omega
    · have hle : d ≤ 1 := Nat.le_of_dvd (by omega) hdx
      omega
  | succ n hn ih =>
    intro x hx d hd hdx
    have hstep := step_structure n (by omega)
    rw [hstep.1, List.mem_append, List.mem_singleton] at hx ⊢
    rcases hx with hx | rfl
    · exact Or.inl (ih x hx d hd hdx)
    · by_cases heq : d = a (n + 1)
      · exact Or.inr heq
      · left
        by_contra hnot
        have hle1 : a (n + 1) ≤ d :=
          hstep.2.2.2.2 d hd hnot (dvd_trans hdx hstep.2.2.2.1)
        have hle2 : d ≤ a (n + 1) := Nat.le_of_dvd (by omega) hdx
        exact heq (le_antisymm hle2 hle1)

private theorem two_mul_dvd_sum_or_succ (n : ℕ) (hn : 1 ≤ n) :
    (2 * a (n + 1)) ∣ (prefixList n).sum ∨ (2 * a (n + 1)) ∣ (prefixList (n + 1)).sum := by
  have hstep := step_structure n hn
  obtain ⟨c, hc⟩ := hstep.2.2.2.1
  rcases Nat.even_or_odd c with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    refine ⟨k, ?_⟩
    rw [hc, hk]
    ring
  · right
    refine ⟨k + 1, ?_⟩
    rw [hstep.1, List.sum_append, List.sum_singleton, hc, hk]
    ring

private theorem le_sum_of_mem_list {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  have := List.sum_erase hx
  omega

private theorem exists_pow_two_mul_odd (m : ℕ) (hm : 1 ≤ m) :
    ∃ r u : ℕ, Odd u ∧ m = 2 ^ r * u := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h2 : 2 ∣ m
    · obtain ⟨t, rfl⟩ := h2
      have ht : 1 ≤ t := by omega
      obtain ⟨r, u, hu, htu⟩ := ih t (by omega) ht
      exact ⟨r + 1, u, hu, by rw [htu, pow_succ']; ring⟩
    · refine ⟨0, m, ?_, by simp⟩
      rw [Nat.odd_iff]
      omega

/-- Every odd integer at least 3 divides at least one term of A094339 at index at least 2. -/
def H1 : Prop :=
  ∀ u : ℕ, 3 ≤ u → Odd u → ∃ n : ℕ, 2 ≤ n ∧ u ∣ a n

/-- Every integer 4^k * u with k >= 1 and u odd divides at least one term of A094339 at index at least 2. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ u : ℕ, Odd u → ∃ n : ℕ, 2 ≤ n ∧ (4 ^ k * u) ∣ a n

theorem main : H1 → H2 → OMA.R_oeis_a094339_R1.H1 := by
  intro h1 h2 m hm N
  obtain ⟨r, u, hu, rfl⟩ := exists_pow_two_mul_odd m hm
  have hu1 : 1 ≤ u := by
    obtain ⟨t, rfl⟩ := hu
    omega
  let k := r / 2
  let q := 2 * ((prefixList N).sum + 1) + 1
  have hq_odd : Odd q := ⟨(prefixList N).sum + 1, rfl⟩
  have hq_ge : 3 ≤ q := by dsimp [q]; omega
  have hqu_odd : Odd (q * u) := Odd.mul hq_odd hu
  have hqu_ge : 3 ≤ q * u := by
    have : 3 * 1 ≤ q * u := Nat.mul_le_mul hq_ge hu1
    omega
  let M := 4 ^ k * (q * u)
  have hM_pos : 1 ≤ M := by
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have : 1 * 3 ≤ 4 ^ k * (q * u) := Nat.mul_le_mul h4 hqu_ge
    dsimp [M]
    omega
  have hM_gt_sum : (prefixList N).sum < M := by
    have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by omega)
    have hq_le : q ≤ M := by
      dsimp [M]
      have : 1 * (q * 1) ≤ 4 ^ k * (q * u) :=
        Nat.mul_le_mul h4 (Nat.mul_le_mul_left q hu1)
      simpa using this
    dsimp [q] at hq_le
    omega
  have hM_not_mem : M ∉ prefixList N := by
    intro hmem
    have := le_sum_of_mem_list hmem
    omega
  have hM_ne_two : M ≠ 2 := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · dsimp [M]
      rw [hk0, pow_zero, one_mul]
      omega
    · have h4 : 4 ≤ 4 ^ k := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by omega) hkpos
      dsimp [M]
      have : 4 * 3 ≤ 4 ^ k * (q * u) := Nat.mul_le_mul h4 hqu_ge
      omega
  have hM_div_a : ∃ n : ℕ, 2 ≤ n ∧ M ∣ a n := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · dsimp [M]
      rw [hk0, pow_zero, one_mul]
      exact h1 (q * u) hqu_ge hqu_odd
    · exact h2 k hkpos (q * u) hqu_odd
  obtain ⟨n, hn2, hMn⟩ := hM_div_a
  have han_mem : a n ∈ prefixList n :=
    (OMA.R_oeis_a094339_R1.mem_prefixList step_structure n (by omega) (a n)).2
      ⟨n, by omega, le_rfl, rfl⟩
  have hM_mem : M ∈ prefixList n := divisor_closed n hn2 (a n) han_mem M hM_pos hMn
  obtain ⟨i, hi1, -, hai⟩ :=
    (OMA.R_oeis_a094339_R1.mem_prefixList step_structure n (by omega) M).1 hM_mem
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hi_eq : i = 1 := by omega
    rw [hi_eq] at hai
    have ha1 : a 1 = 2 := rfl
    rw [ha1] at hai
    exact hM_ne_two hai.symm
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hj1 : 1 ≤ j := by omega
  have hNj : N ≤ j := by
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · omega
    · by_contra hlt
      have hle : j + 1 ≤ N := by omega
      have hmemN : M ∈ prefixList N :=
        (OMA.R_oeis_a094339_R1.mem_prefixList step_structure N hNpos M).2
          ⟨j + 1, by omega, hle, hai⟩
      exact hM_not_mem hmemN
  have hpow : 4 ^ k = 2 ^ (2 * k) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hrk : r = 2 * k := by dsimp [k]; omega
    have hbase : 2 ^ r * u ∣ M := by
      refine ⟨q, ?_⟩
      dsimp [M]
      rw [hpow, ← hrk]
      ring
    refine ⟨j, hNj, dvd_trans hbase ?_⟩
    rw [← hai]
    exact (step_structure j hj1).2.2.2.1
  · have hrk : r = 2 * k + 1 := by dsimp [k]; omega
    have hbase : 2 ^ r * u ∣ 2 * M := by
      refine ⟨q, ?_⟩
      dsimp [M]
      rw [hpow, hrk, pow_succ]
      ring
    rcases two_mul_dvd_sum_or_succ j hj1 with hsum | hsum
    · refine ⟨j, hNj, dvd_trans hbase ?_⟩
      rw [← hai]
      exact hsum
    · refine ⟨j + 1, by omega, dvd_trans hbase ?_⟩
      rw [← hai]
      exact hsum

end OMA.R_oeis_a094339_R1_H1_R2
