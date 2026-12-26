import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Unconditional large prime-square witness bound for all integer squarefree-gap moments.

Each completed gap n with a prime-square multiple s n < p^2 * q < s (n+1) satisfying
(s (n+1) - s n)^m * (floor (log2 p) + 1) <= p is charged to (p, q). Disjointness of
open squarefree gaps gives injectivity of n |-> (p, q), and Chebyshev's primorial bound
on each dyadic prime block [2^k, 2^(k+1)) yields a telescoping sum bounded by 8 * y.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H1

open Finset Erdos145 Classical
open scoped BigOperators

/-- Chebyshev's primorial bound controls the number of primes in one dyadic block. -/
private lemma prime_block_card (k : ℕ) :
    ((Nat.primesLE (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)).card * k ≤ 4 * 2 ^ k := by
  let B := (Nat.primesLE (2 ^ (k + 1))).filter (fun p => 2 ^ k ≤ p)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (B.card * k) = ∏ _p ∈ B, 2 ^ k := by rw [prod_const, ← pow_mul, mul_comm]
    _ ≤ ∏ p ∈ B, p := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ ∏ p ∈ Nat.primesLE (2 ^ (k + 1)), p :=
      prod_le_prod_of_subset_of_one_le' (filter_subset ..)
        (fun _ hp _ => (Nat.mem_primesLE.mp hp).2.one_le)
    _ = primorial (2 ^ (k + 1)) := rfl
    _ ≤ 4 ^ (2 ^ (k + 1)) := primorial_le_four_pow _
    _ = 2 ^ (4 * 2 ^ k) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ 2 k]
      congr 1
      ring

private lemma sum_reciprocal_steps (K : ℕ) :
    ∑ k ∈ range K, ((1 : ℝ) / (k + 1) - 1 / (k + 2)) = 1 - 1 / (K + 1) := by
  induction K with
  | zero => norm_num
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- For one dyadic block of primes, count disjoint prime-square multiples up to N. -/
private lemma block_mass (T : Finset ℕ) (w : ℕ → ℝ) (p q : ℕ → ℕ) (N j : ℕ)
    (hinj : Set.InjOn (fun n => (p n, q n)) T)
    (hprime : ∀ n ∈ T, (p n).Prime)
    (hq : ∀ n ∈ T, 0 < q n)
    (hN : ∀ n ∈ T, (p n) ^ 2 * q n ≤ N)
    (hlog : ∀ n ∈ T, Nat.log 2 (p n) = j + 1)
    (hw : ∀ n ∈ T, w n * ((j : ℝ) + 2) ≤ p n) :
    ∑ n ∈ T, w n ≤ 8 * N * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
  let k := j + 1
  let B := (Nat.primesLE (2 ^ (k + 1))).filter (fun t => 2 ^ k ≤ t)
  let Q := N / (2 ^ k) ^ 2
  have hlow (n) (hn : n ∈ T) : 2 ^ k ≤ p n := by
    simpa only [hlog n hn, k] using Nat.pow_log_le_self 2 (hprime n hn).ne_zero
  have hupp (n) (hn : n ∈ T) : p n < 2 ^ (k + 1) := by
    simpa only [hlog n hn, k] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p n)
  have hmaps :
      Set.MapsTo (fun n => (p n, q n)) T (↑(B ×ˢ Ioc 0 Q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro n hn
    refine mem_product.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hupp n hn).le, hprime n hn⟩, hlow n hn⟩, ?_⟩
    refine mem_Ioc.mpr ⟨hq n hn, (Nat.le_div_iff_mul_le (by positivity : 0 < (2 ^ k) ^ 2)).mpr ?_⟩
    calc
      q n * (2 ^ k) ^ 2 ≤ q n * (p n) ^ 2 := by gcongr; exact hlow n hn
      _ ≤ N := by simpa only [mul_comm] using hN n hn
  have hcard : T.card ≤ B.card * Q := by
    simpa only [card_product, Nat.card_Ioc, Nat.sub_zero] using
      card_le_card_of_injOn _ hmaps hinj
  have hcnt : 2 ^ k * k * T.card ≤ 4 * N := by
    apply Nat.le_of_mul_le_mul_right (c := 2 ^ k) _ (by positivity)
    calc
      (2 ^ k * k * T.card) * 2 ^ k ≤ (2 ^ k * k * (B.card * Q)) * 2 ^ k := by gcongr
      _ = (B.card * k) * (Q * (2 ^ k) ^ 2) := by ring
      _ ≤ (4 * 2 ^ k) * N := Nat.mul_le_mul (prime_block_card k) (Nat.div_mul_le_self ..)
      _ = (4 * N) * 2 ^ k := by ring
  have hsum : (∑ n ∈ T, w n) * ((j : ℝ) + 2) ≤ T.card * (2 * (2 : ℝ) ^ k) := by
    rw [sum_mul]
    calc
      _ ≤ ∑ _n ∈ T, 2 * (2 : ℝ) ^ k := by
        apply sum_le_sum
        intro n hn
        apply (hw n hn).trans
        exact_mod_cast
          (show p n ≤ 2 * 2 ^ k by simpa only [pow_succ, mul_comm] using (hupp n hn).le)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hc : (2 : ℝ) ^ k * k * T.card ≤ 4 * N := by exact_mod_cast hcnt
  have hmass : (∑ n ∈ T, w n) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) ≤ 8 * N := by
    have hk : (k : ℝ) = j + 1 := by simp [k]
    calc
      _ = ((∑ n ∈ T, w n) * ((j : ℝ) + 2)) * k := by rw [hk]; ring
      _ ≤ (T.card * (2 * (2 : ℝ) ^ k)) * k := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 2 * ((2 : ℝ) ^ k * k * T.card) := by ring
      _ ≤ _ := by linarith only [hc]
  have hid :
      8 * (N : ℝ) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) =
        8 * N / (((j : ℝ) + 1) * ((j : ℝ) + 2)) := by
    field_simp
    ring
  rw [hid]
  exact (le_div_iff₀ (by positivity)).mpr hmass

/-- Any weight function witnessed by interior prime-square multiples has total mass at most 8N. -/
lemma witness_mass (T : Finset ℕ) (w : ℕ → ℝ) (N : ℕ)
    (hend : ∀ n ∈ T, s (n + 1) ≤ N)
    (witness : ∀ n ∈ T, ∃ p q : ℕ, p.Prime ∧ s n < p ^ 2 * q ∧ p ^ 2 * q < s (n + 1) ∧
      w n * ((Nat.log 2 p : ℝ) + 1) ≤ p) :
    ∑ n ∈ T, w n ≤ 8 * N := by
  choose! p q hp hleft hright hprice using witness
  have hinj : Set.InjOn (fun n => (p n, q n)) T := by
    intro a ha b hb heq
    have he : (p a) ^ 2 * q a = (p b) ^ 2 * q b :=
      congrArg (fun t : ℕ × ℕ => t.1 ^ 2 * t.2) heq
    have mono : Monotone s := (Nat.nth_strictMono Nat.squarefree_infinite).monotone
    rcases lt_trichotomy a b with h | h | h
    · have := mono (show a + 1 ≤ b from h)
      have := hright a ha
      have := hleft b hb
      omega
    · exact h
    · have := mono (show b + 1 ≤ a from h)
      have := hright b hb
      have := hleft a ha
      omega
  let scale (n : ℕ) := Nat.log 2 (p n) - 1
  let K := T.sup scale + 1
  have maps : ∀ n ∈ T, scale n ∈ range K := fun n hn =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hn))
  rw [← sum_fiberwise_of_maps_to maps w]
  calc
    _ ≤ ∑ j ∈ range K, 8 * (N : ℝ) * (1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2)) := by
      apply sum_le_sum
      intro j _
      let F := T.filter fun n => scale n = j
      have sub : F ⊆ T := filter_subset ..
      have hj (n) (hn : n ∈ F) : Nat.log 2 (p n) = j + 1 := by
        have h1 := (mem_filter.mp hn).2
        have h2 := Nat.log_pos (by decide : 1 < 2) (hp n (sub hn)).two_le
        dsimp [scale] at h1
        omega
      apply block_mass F w p q N j (hinj.mono sub) (fun n hn => hp n (sub hn)) _ _ hj
      · intro n hn
        specialize hprice n (sub hn)
        rw [hj n hn] at hprice
        push_cast at hprice
        linarith only [hprice]
      · intro n hn
        by_contra! hzero
        have := hleft n (sub hn)
        simp [Nat.le_zero.mp hzero] at this
      · exact fun n hn => (hright n (sub hn)).le.trans (hend n (sub hn))
    _ = 8 * (N : ℝ) * (1 - 1 / ((K : ℝ) + 1)) := by rw [← mul_sum, sum_reciprocal_steps]
    _ ≤ 8 * N := by
      have h : 0 ≤ 1 / ((K : ℝ) + 1) := by positivity
      nlinarith only [mul_nonneg (show 0 ≤ 8 * (N : ℝ) by positivity) h]

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H1

open Finset Erdos145 Classical in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1.H1 := by
  intro m _hm y hy
  let large (n : ℕ) : Prop :=
    ∃ p q : ℕ, p.Prime ∧ Erdos145.s n < p ^ 2 * q ∧ p ^ 2 * q < Erdos145.s (n + 1) ∧
      (Erdos145.s (n + 1) - Erdos145.s n) ^ m * (Nat.log 2 p + 1) ≤ p
  let T := ((Erdos145.A y).filter (fun n => Erdos145.s (n + 1) ≤ ⌊y⌋₊)).filter large
  have hmass :
      ∑ n ∈ T, ((Erdos145.s (n + 1) - Erdos145.s n : ℕ) : ℝ) ^ m ≤ 8 * (⌊y⌋₊ : ℝ) := by
    apply OMA.P_Erdos145_erdos_145_R3_H2_R1_H1.witness_mass
    · intro n hn
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2
    · intro n hn
      obtain ⟨p, q, hp, hlt, hgt, hprice⟩ := (Finset.mem_filter.mp hn).2
      refine ⟨p, q, hp, hlt, hgt, ?_⟩
      exact_mod_cast hprice
  have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
  linarith only [hmass, hfl]
