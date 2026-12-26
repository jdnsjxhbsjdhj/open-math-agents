import OMAReductions.R_Erdos288_erdos_288_R3_H2_R2_H2_R1
import Mathlib

section

namespace A047872

private def lcmCheck : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k + 1, start, d, b =>
    let d' := Nat.lcm (start+1) d
    let b' := b*3
    decide (d' ≤ b') && lcmCheck k (start+1) d' b'

private theorem lcmUpto_succ (s : ℕ) :
    Nat.lcmUpto (s + 1) = Nat.lcm (s + 1) (Nat.lcmUpto s) := by
  have h : Finset.Icc 1 (s+1) = insert (s+1) (Finset.Icc 1 s) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [Nat.lcmUpto, h, Finset.lcm_insert]
  rfl

private theorem check_sound (k s : ℕ)
    (h : lcmCheck k s (Nat.lcmUpto s) (3 ^ s) = true) :
    ∀ j, s < j → j ≤ s+k → Nat.lcmUpto j ≤ 3 ^ j := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    simp only [lcmCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [← lcmUpto_succ, ← pow_succ] at h
    intro j hj hj'
    rcases (show s+1 ≤ j by omega).eq_or_lt with e | hlt
    · simpa [← e] using h.1
    · exact ih (s+1) h.2 j hlt (by omega)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
private theorem checked4096 : lcmCheck 4096 0 1 1 = true := by decide

/-- A single kernel-evaluated table verifies the small range in Hanson's estimate. -/
theorem hansonFinite {n : ℕ} (hn : n ≤ 4096) : Nat.lcmUpto n ≤ 3^n := by
  by_cases h : n = 0
  · subst n; simp [Nat.lcmUpto]
  · exact check_sound 4096 0 (by simpa [Nat.lcmUpto] using checked4096) n (by omega) hn

end A047872

end

section

namespace A047872

open Finset Nat

private theorem div_swap (n a b : ℕ) : n / a / b = n / b / a := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm a b, ← Nat.div_div_eq_div_mul]

/-- The five denominators have reciprocal sum one. Below 1806, the
last term vanishes and the other four reciprocals sum to less than one. -/
private theorem floor_count (t : ℕ) (ht : 0 < t) :
    t / 2 + t / 3 + t / 7 + t / 43 + t / 1806 + (if t < 1806 then 1 else 0) ≤ t := by
  split <;> omega

/-- The fixed Egyptian-fraction partition yields a factorial divisibility.
The remaining lcm has argument smaller by a factor of 1806. -/
theorem hansonFactorialDvd (n : ℕ) :
    lcmUpto n * (n/2).factorial * (n/3).factorial * (n/7).factorial *
      (n/43).factorial * (n/1806).factorial ∣ n.factorial * lcmUpto (n/1806) := by
  apply (factorization_le_iff_dvd (by positivity [lcmUpto_pos n])
    (by positivity [lcmUpto_pos (n / 1806)])).mp
  intro p
  by_cases hp : p.Prime
  · simp (disch := positivity [lcmUpto_pos n, lcmUpto_pos (n/1806)]) only [Nat.factorization_mul,
      Finsupp.coe_add, Pi.add_apply, factorization_lcmUpto _ hp]
    let b := p.log n + 1
    have hb (d : ℕ) : p.log (n/d) < b :=
      Nat.lt_succ_of_le (Nat.log_mono_right (Nat.div_le_self n d))
    rw [factorization_factorial hp (hb 2), factorization_factorial hp (hb 3),
      factorization_factorial hp (hb 7), factorization_factorial hp (hb 43),
      factorization_factorial hp (hb 1806), factorization_factorial hp (Nat.lt_succ_self (p.log n))]
    have hpoint (i : ℕ) (hi : i ∈ Ico 1 b) :
        n / 2 / p^i + n / 3 / p^i + n / 7 / p^i + n / 43 / p^i +
          n / 1806 / p^i + (if p.log (n/1806) + 1 ≤ i then 1 else 0) ≤ n / p^i := by
      have hi' := mem_Ico.mp hi
      have hn : n ≠ 0 := by
        rintro rfl
        simp [b] at hi
      have hpow : p^i ≤ n := (le_log_iff_pow_le hp.one_lt hn).mp (by simpa [b] using hi'.2)
      have hdiv : 0 < n / p^i := Nat.div_pos hpow (pow_pos hp.pos _)
      rw [div_swap n 2, div_swap n 3, div_swap n 7, div_swap n 43, div_swap n 1806]
      have hcut : p.log (n/1806) + 1 ≤ i ↔ n / p^i < 1806 := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), Nat.mul_comm 1806,
          ← Nat.div_lt_iff_lt_mul (by decide : 0 < 1806)]
        constructor
        · exact fun h => Nat.lt_pow_of_log_lt hp.one_lt h
        · intro h
          by_cases hzero : n / 1806 = 0
          · simp [hzero]; omega
          · exact lt_of_not_ge (fun hl => h.not_ge ((Nat.le_log_iff_pow_le hp.one_lt hzero).mp hl))
      simp only [hcut]
      exact floor_count _ hdiv
    have hsum := sum_le_sum hpoint
    simp only [sum_add_distrib, sum_boole] at hsum
    rw [Ico_filter_le, Nat.card_Ico] at hsum
    have hsmall := Nat.log_mono_right (b := p) (Nat.div_le_self n 1806)
    dsimp [b] at hsum ⊢
    rw [max_eq_right (by omega)] at hsum
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private def hansonDen : Fin 5 → ℕ := ![2,3,7,43,1806]

private theorem hansonMultinomial (a : Fin 5 → ℕ) :
    Nat.multinomial univ a ≤ ∏ i, (hansonDen i)^(a i) := by
  let w : Fin 5 → ℚ := fun i => (hansonDen i : ℚ)⁻¹
  have hw : ∑ i, w i = 1 := by norm_num [w, hansonDen, Fin.sum_univ_succ]
  have hmem : a ∈ piAntidiag univ (∑ i, a i) := by simp
  have h := single_le_sum (f := fun k : Fin 5 → ℕ =>
    (Nat.multinomial univ k : ℚ) * ∏ i, w i^k i)
    (fun k _ => by
      have hw' (i : Fin 5) : 0 ≤ w i := by dsimp [w]; positivity
      positivity) hmem
  rw [← sum_pow_eq_sum_piAntidiag, hw, one_pow] at h
  have hpos : 0 < ∏ i, (hansonDen i : ℚ)^a i := by
    apply prod_pos
    intro i _
    exact pow_pos (by fin_cases i <;> norm_num [hansonDen]) _
  simp only [w, inv_pow, prod_inv_distrib] at h
  have hh := (div_le_iff₀ hpos).mp (show (Nat.multinomial univ a : ℚ) / _ ≤ 1 by
    rwa [div_eq_mul_inv])
  exact_mod_cast (by simpa using hh : (Nat.multinomial univ a : ℚ) ≤ ∏ i, (hansonDen i : ℚ)^a i)

private theorem hansonRec (n : ℕ) (hn : 0 < n) :
    lcmUpto n ≤ n^4 * (∏ i, hansonDen i ^ (n / hansonDen i)) * lcmUpto (n/1806) := by
  let a := fun i => n / hansonDen i
  let s := ∑ i, a i
  let F := ∏ i, (a i).factorial
  have hs : s ≤ n ∧ n ≤ s + 4 := by
    simp only [s,a,hansonDen, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Finset.sum_empty, Finset.univ_eq_empty, Nat.add_zero]
    omega
  have hstart : lcmUpto n * F ≤ n.factorial * lcmUpto (n/1806) := by
    have hh := Nat.le_of_dvd (by positivity [lcmUpto_pos (n/1806)]) (hansonFactorialDvd n)
    simpa [F,a,hansonDen, Fin.prod_univ_succ, Nat.mul_assoc] using hh
  have hfrac : n.factorial ≤ s.factorial * n^4 := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n s)
    rw [show n - (n - s) = s by omega] at h
    rw [← h]
    exact Nat.mul_le_mul_left _ ((Nat.descFactorial_le_pow _ _).trans
      (pow_le_pow_right₀ hn (show n - s ≤ 4 by omega)))
  have hmulti : F * Nat.multinomial univ a = s.factorial := Nat.multinomial_spec _ _
  have hF : 0 < F := Finset.prod_pos fun _ _ => Nat.factorial_pos _
  refine Nat.le_of_mul_le_mul_right ?_ hF
  calc
    _ ≤ n.factorial * lcmUpto (n/1806) := hstart
    _ ≤ (s.factorial * n^4) * lcmUpto (n/1806) := Nat.mul_le_mul_right _ hfrac
    _ = (n^4 * Nat.multinomial univ a * lcmUpto (n/1806)) * F := by rw [← hmulti]; ac_rfl
    _ ≤ _ := by gcongr; exact hansonMultinomial a

private theorem hansonWeightPow (n : ℕ) :
    (∏ i, hansonDen i^(n / hansonDen i))^1806 ≤
    (∏ i, hansonDen i^(1806 / hansonDen i))^n := by
  simp only [← Finset.prod_pow]
  apply Finset.prod_le_prod'
  intro i _
  simp only [← pow_mul]
  apply pow_le_pow_right₀
  · fin_cases i <;> decide
  · fin_cases i <;> simp [hansonDen] <;> omega

private theorem hansonWeightFit :
    2^40 * (∏ i, hansonDen i^(1806 / hansonDen i)) ≤ 3^1805 := by
  decide +kernel

private theorem hansonPolyFit (n : ℕ) (hn : 4096 ≤ n) : (n^4)^1806 ≤ (2^40)^n := by
  have blocks (k : ℕ) (hk : 16 ≤ k) : 256 * (k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  have h : n ≤ 2^(n/256) := (show n ≤ 256 * (n/256+1) by omega).trans
    (blocks _ (by omega))
  calc
    _ = n ^ (4*1806) := (pow_mul ..).symm
    _ ≤ (2^(n/256))^(4*1806) := Nat.pow_le_pow_left h _
    _ ≤ (2^40)^n := by
      simp only [← pow_mul]
      apply pow_le_pow_right₀ (by decide)
      omega

private theorem hansonPowerStep (n W H : ℕ) (hn : 4096 ≤ n) (hweight : W^1806 ≤ H^n)
    (hfit : 2^40 * H ≤ 3^1805) (hrec : lcmUpto n ≤ n^4 * W * 3^(n/1806)) :
    lcmUpto n ≤ 3^n := by
  have hs : (3^(n/1806) : ℕ)^1806 ≤ 3^n := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by decide) (Nat.div_mul_le_self _ _)
  have hr := pow_le_pow_left₀ (Nat.zero_le _) hrec 1806
  simp only [mul_pow] at hr
  have hcost := Nat.mul_le_mul (Nat.mul_le_mul (hansonPolyFit n hn) hweight) hs
  have hbudget := Nat.mul_le_mul_right (3^n) (Nat.pow_le_pow_left hfit n)
  rw [mul_pow] at hbudget
  have hlast : ((3 : ℕ)^1805)^n * 3^n = (3^n)^1806 := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hlast] at hbudget
  have hfinal : (lcmUpto n)^1806 ≤ (3^n)^1806 := Nat.le_trans hr (Nat.le_trans hcost hbudget)
  exact le_of_pow_le_pow_left₀ (by decide : (1806 : ℕ) ≠ 0) (Nat.zero_le _) hfinal

/-- Hanson's bound for the lcm of the first `n` positive integers. -/
theorem hansonBound (n : ℕ) : Nat.lcmUpto n ≤ 3^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 4096
    · exact hansonFinite hn
    · apply hansonPowerStep n _ _ (by omega) (hansonWeightPow n) hansonWeightFit
      exact (hansonRec n (by omega)).trans (Nat.mul_le_mul_left _
        (ih _ (Nat.div_lt_self (by omega) (by decide))))

end A047872


namespace E288Long
open Finset Nat
open scoped Nat.Prime

def pc (k : ℕ) : ℕ := ((Finset.range (k + 1)).filter Nat.Prime).card

lemma pc_eq_primeCounting (k : ℕ) : pc k = π k := by
  rw [Nat.primeCounting, Nat.primeCounting', pc, Nat.count_eq_card_filter_range]

lemma pc_eq_count (x : ℕ) : pc x = Nat.count Nat.Prime (x + 1) := by
  rw [pc, Nat.count_eq_card_filter_range]

lemma pc_wheel {x : ℕ} (hx : 30 ≤ x) : pc x ≤ 10 + 8 * ((x - 30) / 30 + 1) := by
  rw [pc_eq_count]
  have h := Nat.primeCounting'_add_le (a := 30) (k := 31) (by norm_num) (by norm_num) (x - 30)
  have h31 : Nat.primeCounting' 31 = 10 := by decide
  have ht : Nat.totient 30 = 8 := by decide
  rw [h31, ht] at h
  have : 31 + (x - 30) = x + 1 := by omega
  rw [this] at h
  exact h

set_option maxRecDepth 100000 in
lemma three_pc_le {k : ℕ} (hk : 50 ≤ k) : 3 * pc k ≤ k := by
  rcases lt_or_ge k 160 with h | h
  · have key : ∀ k < 160, 50 ≤ k → 3 * pc k ≤ k := by decide
    exact key k h hk
  · have := pc_wheel (x := k) (by omega)
    omega

lemma primorial_le_three_pow (m : ℕ) : primorial m ≤ 3 ^ m :=
  (Nat.primorial_dvd_lcmUpto m |> Nat.le_of_dvd (Nat.lcmUpto_pos m)) |>.trans (A047872.hansonBound m)

/-- Each prime power in `N.choose k` is at most `N`, and primes `p > √N` occur at most once. -/
lemma choose_upper_mid {N k b : ℕ} (hN : 0 < N) (hkN : k ≤ N) (hrb : N.sqrt ≤ b)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ b) :
    N.choose k * primorial N.sqrt ≤ N ^ pc N.sqrt * primorial b := by
  set r := N.sqrt with hr
  set C := N.choose k with hC
  set f := C.factorization with hf
  have hC0 : C ≠ 0 := (Nat.choose_pos hkN).ne'
  rw [hC, ← Nat.prod_pow_factorization_choose N k hkN, ← hC,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.range (N + 1)) (· ≤ r)]
  have hsmall : ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ r), p ^ f p ≤ N ^ pc r := by
    calc ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ r), p ^ f p
        ≤ ∏ p ∈ (Finset.range (N + 1)).filter (· ≤ r), (if p.Prime then N else 1) := by
          apply Finset.prod_le_prod'
          intro p _
          split_ifs with hp
          · exact Nat.pow_factorization_choose_le hN
          · simp [hf, Nat.factorization_eq_zero_of_not_prime _ hp]
      _ = ∏ p ∈ ((Finset.range (N + 1)).filter (· ≤ r)).filter Nat.Prime, N :=
          (Finset.prod_filter _ _).symm
      _ = N ^ (((Finset.range (N + 1)).filter (· ≤ r)).filter Nat.Prime).card :=
          Finset.prod_const _
      _ ≤ N ^ pc r := by
          apply Nat.pow_le_pow_right hN
          unfold pc
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact ⟨by omega, hp.2⟩
  have hlarge : (∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r), p ^ f p) *
      primorial r ≤ primorial b := by
    have h1 : ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r), p ^ f p ≤
        ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r),
          (if p.Prime ∧ p ≤ b then p else 1) := by
      apply Finset.prod_le_prod'
      intro p hpS
      simp only [Finset.mem_filter, Finset.mem_range] at hpS
      have hp1 : 1 ≤ p := by omega
      have hsq : N < p ^ 2 := Nat.sqrt_lt'.1 (show r < p by omega)
      have hle1 : f p ≤ 1 := Nat.factorization_choose_le_one hsq
      rcases Nat.eq_zero_or_pos (f p) with h0 | hpos
      · rw [h0, pow_zero]; split_ifs
        · exact hp1
        · exact le_refl 1
      · have hne : C.factorization p ≠ 0 := by rw [← hf]; omega
        have hp : p.Prime := by
          by_contra hnp
          exact hne (Nat.factorization_eq_zero_of_not_prime _ hnp)
        have hdvd : p ∣ C := Nat.dvd_of_factorization_pos hne
        have hpb := H p hp hdvd
        have : f p = 1 := by omega
        rw [this, pow_one, if_pos ⟨hp, hpb⟩]
    have h2 : ∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r),
          (if p.Prime ∧ p ≤ b then p else 1) =
        ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ r)).filter
          (fun p => p.Prime ∧ p ≤ b), p := (Finset.prod_filter _ _).symm
    have hsub : ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ r)).filter
          (fun p => p.Prime ∧ p ≤ b) ⊆ ((Finset.range (b + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ r) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨⟨by omega, hp.2.1⟩, hp.1.2⟩
    have h3 : ∏ p ∈ ((Finset.range (N + 1)).filter (fun p => ¬ p ≤ r)).filter
          (fun p => p.Prime ∧ p ≤ b), p ≤
        ∏ p ∈ ((Finset.range (b + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ r), p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      simp only [Finset.mem_filter, Finset.mem_range] at hp
      exact hp.1.2.one_lt.le
    have h4 : (∏ p ∈ ((Finset.range (b + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ r), p) *
        primorial r = primorial b := by
      have h5 : primorial r = ∏ p ∈ ((Finset.range (b + 1)).filter Nat.Prime).filter (· ≤ r), p := by
        unfold primorial
        congr 1
        ext p
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, by omega⟩
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨by omega, h2⟩
      rw [h5, mul_comm]
      exact Finset.prod_filter_mul_prod_filter_not _ _ _
    calc (∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r), p ^ f p) * primorial r
        ≤ (∏ p ∈ ((Finset.range (b + 1)).filter Nat.Prime).filter (fun p => ¬ p ≤ r), p) *
          primorial r := Nat.mul_le_mul_right _ ((h1.trans_eq h2).trans h3)
      _ = primorial b := h4
  calc (∏ p ∈ (Finset.range (N + 1)).filter (· ≤ r), p ^ f p) *
        (∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r), p ^ f p) * primorial r
      = (∏ p ∈ (Finset.range (N + 1)).filter (· ≤ r), p ^ f p) *
        ((∏ p ∈ (Finset.range (N + 1)).filter (fun p => ¬ p ≤ r), p ^ f p) * primorial r) := by
        ring
    _ ≤ N ^ pc r * primorial b := Nat.mul_le_mul hsmall hlarge

/-- If every prime factor of `N.choose k` is at most `b`, then `N.choose k ≤ N ^ π(b)`. -/
lemma choose_upper_big {N k b : ℕ} (hN : 0 < N) (hkN : k ≤ N)
    (H : ∀ p, p.Prime → p ∣ N.choose k → p ≤ b) :
    N.choose k ≤ N ^ pc b := by
  have hC0 : N.choose k ≠ 0 := (Nat.choose_pos hkN).ne'
  calc N.choose k = ∏ p ∈ (N.choose k).primeFactors, p ^ (N.choose k).factorization p :=
        (Nat.prod_factorization_pow_eq_self hC0).symm
    _ ≤ ∏ _p ∈ (N.choose k).primeFactors, N :=
        Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le hN
    _ = N ^ (N.choose k).primeFactors.card := Finset.prod_const _
    _ ≤ N ^ pc b := by
        apply Nat.pow_le_pow_right hN
        apply Finset.card_le_card
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpk := H p hpp (Nat.dvd_of_mem_primeFactors hp)
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hpp⟩

/- ### Factorial bounds -/

lemma two_mul_pow_le_succ_pow (m : ℕ) (hm : 1 ≤ m) : 2 * m ^ m ≤ (m + 1) ^ m := by
  have key : (m + 1) ^ m = ∑ i ∈ range (m + 1), m.choose i * m ^ (m - i) := by
    rw [add_comm m 1, add_pow, add_comm 1 m]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  rw [key]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (m + 1) := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_range]
    omega
  have hs := Finset.sum_le_sum_of_subset (f := fun i => m.choose i * m ^ (m - i)) hsub
  rw [Finset.sum_pair (by norm_num)] at hs
  simp only [Nat.choose_zero_right, Nat.choose_one_right, one_mul, Nat.sub_zero] at hs
  have : m * m ^ (m - 1) = m ^ m := by
    rw [← _root_.pow_succ']
    congr 1
    omega
  omega

/-- AM-GM in product form: `2^k * k! ≤ (k+1)^k`. -/
lemma two_pow_mul_factorial_le (k : ℕ) : 2 ^ k * k ! ≤ (k + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.factorial_succ]
    calc 2 ^ k * 2 * ((k + 1) * k !) = 2 * (k + 1) * (2 ^ k * k !) := by ring
      _ ≤ 2 * (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ = 2 * (k + 1) ^ (k + 1) := by ring
      _ ≤ (k + 2) ^ (k + 1) := by
          have := two_mul_pow_le_succ_pow (k + 1) (by omega)
          simpa [mul_assoc] using this


/- ### Small prime count and primorial lower bounds -/

private def hasDivOdd (n d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if n < d * d then false
    else if n % d == 0 then true
    else hasDivOdd n (d + 2) fuel

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else !hasDivOdd n 3 12

private lemma hasDivOdd_false_of_prime {n d : ℕ} (hn : n.Prime) (hd : 2 ≤ d) :
    ∀ fuel, hasDivOdd n d fuel = false
  | 0 => rfl
  | fuel + 1 => by
    unfold hasDivOdd
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hn.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith
    · exact hasDivOdd_false_of_prime hn (by omega) fuel

private lemma prime_imp_isPrimeB {n : ℕ} (hn : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  have h2 := hn.two_le
  split_ifs with hlt heq heven
  · omega
  · rfl
  · exfalso
    have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using heven)
    rcases hn.eq_one_or_self_of_dvd 2 hdvd with h1 | h1
    · omega
    · simp at heq; omega
  · rw [hasDivOdd_false_of_prime hn (by norm_num) 12]; rfl

private def pcCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | steps + 1, n, cnt =>
    let cnt' := if isPrimeB n then cnt + 1 else cnt
    decide (cnt' ≤ 3 + 8 * n / 30) && pcCheck steps (n + 1) cnt'

private lemma pc_succ (n : ℕ) : pc (n + 1) = pc n + if (n + 1).Prime then 1 else 0 := by
  unfold pc
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem]
    simp
  · ring

private lemma pcCheck_sound : ∀ steps n cnt, pcCheck steps n cnt = true →
    pc n ≤ cnt + (if n.Prime then 1 else 0) →
    ∀ k, n ≤ k → k < n + steps → pc k ≤ 3 + 8 * k / 30
  | 0, _, _, _, _, _, h1, h2 => by omega
  | steps + 1, n, cnt, hchk, hpc, k, h1, h2 => by
    unfold pcCheck at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hcnt' : pc n ≤ (if isPrimeB n then cnt + 1 else cnt) := by
      by_cases hp : n.Prime
      · rw [if_pos (prime_imp_isPrimeB hp)]
        simpa [hp] using hpc
      · simpa [hp] using hpc.trans (by split_ifs <;> omega)
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact hcnt'.trans hchk.1
    · apply pcCheck_sound steps (n + 1) (if isPrimeB n then cnt + 1 else cnt) hchk.2 _ k (by omega) (by omega)
      rw [pc_succ]
      omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma pcCheck601 : pcCheck 601 0 0 = true := by decide

lemma pc_le_small {r : ℕ} (hr : r ≤ 600) : pc r ≤ 3 + 8 * r / 30 :=
  pcCheck_sound 601 0 0 pcCheck601 (by simp [pc]) r (Nat.zero_le r) (by omega)

private def primes17to251 : List ℕ :=
  [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private lemma primes17to251_prime : ∀ p ∈ primes17to251, p.Prime := by
  intro p hp
  simp only [primes17to251, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma primorial_mono {a b : ℕ} (hab : a ≤ b) : primorial a ≤ primorial b := by
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  · intro p hp _
    simp only [Finset.mem_filter] at hp
    exact hp.2.one_lt.le

private lemma primorial_mul_prime {prev p : ℕ} (hprev : prev < p) (hp : p.Prime) :
    primorial prev * p ≤ primorial p := by
  have hsub : insert p ((Finset.range (prev + 1)).filter Nat.Prime) ⊆
      (Finset.range (p + 1)).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hq ⊢
    rcases hq with rfl | ⟨h1, h2⟩
    · exact ⟨by omega, hp⟩
    · exact ⟨by omega, h2⟩
  have hnot : p ∉ (Finset.range (prev + 1)).filter Nat.Prime := by
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc primorial prev * p
      = ∏ q ∈ insert p ((Finset.range (prev + 1)).filter Nat.Prime), q := by
        rw [Finset.prod_insert hnot, mul_comm]; rfl
    _ ≤ ∏ q ∈ (Finset.range (p + 1)).filter Nat.Prime, q := by
        apply Finset.prod_le_prod_of_subset_of_one_le' hsub
        intro q hq _
        simp only [Finset.mem_filter] at hq
        exact hq.2.one_lt.le

private lemma primorial13_ge : 30030 ≤ primorial 13 := by
  have hsub : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ (Finset.range 14).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hle : ∏ q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), q ≤ primorial 13 := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro q hq _
    simp only [Finset.mem_filter] at hq
    exact hq.2.one_lt.le
  norm_num at hle
  exact hle

private def primStepCheck : List ℕ → ℕ → ℕ → Bool
  | [], prev, prod => decide (2 ^ (prev - 2) ≤ prod ∧ 250 ≤ prev)
  | q :: rest, prev, prod =>
    decide (prev < q ∧ 2 ^ (q - 3) ≤ prod) && primStepCheck rest q (prod * q)

private lemma primStep_sound : ∀ ps prev prod,
    primStepCheck ps prev prod = true →
    (∀ p ∈ ps, p.Prime) →
    prod ≤ primorial prev →
    2 ≤ prev →
    ∀ r, prev ≤ r → r ≤ 250 → 2 ^ (r - 2) ≤ primorial r
  | [], prev, prod, hchk, _, hprod, _, r, h1, h2 => by
    unfold primStepCheck at hchk
    simp only [decide_eq_true_eq] at hchk
    have : r ≤ prev := by omega
    by_cases hr : r ≤ prev
    · exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (hchk.1.trans (hprod.trans (primorial_mono (by omega))))
    · omega
  | q :: rest, prev, prod, hchk, hps, hprod, hprev2, r, h1, h2 => by
    unfold primStepCheck at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hq_prime : q.Prime := hps q (by simp)
    have hrest_prime : ∀ p ∈ rest, p.Prime := fun p hp => hps p (by simp [hp])
    by_cases hrq : r < q
    · calc 2 ^ (r - 2) ≤ 2 ^ (q - 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ prod := hchk.1.2
        _ ≤ primorial prev := hprod
        _ ≤ primorial r := primorial_mono h1
    · have hprod' : prod * q ≤ primorial q :=
        (Nat.mul_le_mul_right q hprod).trans (primorial_mul_prime hchk.1.1 hq_prime)
      exact primStep_sound rest q (prod * q) hchk.2 hrest_prime hprod' (by omega) r (by omega) h2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private lemma primStep_ok : primStepCheck primes17to251 13 30030 = true := by decide

lemma prim_ge_two_pow {r : ℕ} (h1 : 14 ≤ r) (h2 : r ≤ 250) : 2 ^ (r - 2) ≤ primorial r :=
  primStep_sound primes17to251 13 30030 primStep_ok primes17to251_prime primorial13_ge (by omega) r (by omega) h2

/- ### Prime ladders -/

private def ladderOk (M : ℕ) : List ℕ → Bool
  | [] => false
  | [_] => true
  | p :: q :: rest =>
    decide (p < q ∧ (3 * (q - p - 2) ≤ 100 ∨ 3 * M * (q - p - 2) ≤ 2 * (p + 1))) &&
    ladderOk M (q :: rest)

private lemma ladder_exists_aux {M : ℕ} : ∀ ps : List ℕ,
    ladderOk M ps = true →
    ∀ b c d, 50 ≤ b → c ≤ d → d ≤ M * b → 2 * b < 3 * (d - c) →
    (∀ p, ps.head? = some p → p ≤ c) →
    (∀ q, ps.getLast? = some q → d ≤ q) →
    ∃ p ∈ ps, c ≤ p ∧ p ≤ d
  | [], h, _, _, _, _, _, _, _, _, _ => by simp [ladderOk] at h
  | [p], _, _, c, d, _, hcd, _, _, hhead, hlast => by
    have hpc : p ≤ c := hhead p rfl
    have hdq : d ≤ p := hlast p rfl
    exact ⟨p, by simp, by omega, by omega⟩
  | p :: q :: rest, h, b, c, d, hb, hcd, hdM, hlen, hhead, hlast => by
    unfold ladderOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hpc : p ≤ c := hhead p rfl
    by_cases hcp : c ≤ p
    · exact ⟨p, by simp, hcp, by omega⟩
    · by_cases hqd : q ≤ d
      · by_cases hcq : c ≤ q
        · exact ⟨q, by simp, hcq, hqd⟩
        · have ih := ladder_exists_aux (q :: rest) h.2 b c d hb hcd hdM hlen
            (fun q' hq' => by simp at hq'; subst hq'; omega)
            (fun lst hlst => hlast lst (by simpa using hlst))
          obtain ⟨r, hr, hcr, hrd⟩ := ih
          exact ⟨r, by simp [hr], hcr, hrd⟩
      · exfalso
        have hgap : d - c ≤ q - p - 2 := by omega
        rcases h.1.2 with hsmall | hbig
        · omega
        · have h1 : 2 * M * b < 3 * M * (d - c) := by nlinarith
          have h2 : 3 * M * (d - c) ≤ 3 * M * (q - p - 2) := Nat.mul_le_mul_left _ hgap
          have h3 : 2 * (p + 1) ≤ 2 * M * b := by nlinarith
          omega

private def ladderL1 : List ℕ :=
  [101, 131, 163, 197, 229, 269, 313, 367, 421, 491, 571, 661, 773, 887,
   1033, 1201, 1399, 1627, 1889, 2203, 2557, 2971, 3467, 4027, 4691, 5471,
   6379, 7433, 8669, 10111, 11789, 13751, 16033, 18701, 21817, 25453]

private def ladderL2 : List ℕ :=
  [101, 131, 163, 197, 229, 263, 293, 331, 373, 421, 479, 541, 613, 691,
   773, 877, 991, 1123, 1259, 1429, 1621, 1831, 2069, 2347, 2659, 3011]

private def ladderL3 : List ℕ :=
  [101, 131, 163, 197, 229, 263, 293, 317, 349, 383, 421, 463, 509, 557,
   607, 661, 719, 787, 863, 947, 1039, 1129, 1237, 1327, 1453, 1583, 1733, 1889]

private lemma ladderL1_prime : ∀ p ∈ ladderL1, p.Prime := by
  intro p hp
  simp only [ladderL1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ladderL2_prime : ∀ p ∈ ladderL2, p.Prime := by
  intro p hp
  simp only [ladderL2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ladderL3_prime : ∀ p ∈ ladderL3, p.Prime := by
  intro p hp
  simp only [ladderL3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma ladderL1_ok : ladderOk 4 ladderL1 = true := by decide
private lemma ladderL2_ok : ladderOk 5 ladderL2 = true := by decide
private lemma ladderL3_ok : ladderOk 7 ladderL3 = true := by decide

private lemma ladder_hit {M b c d : ℕ} {ps : List ℕ}
    (hok : ladderOk M ps = true) (hp : ∀ p ∈ ps, p.Prime)
    (hhead : ∀ p, ps.head? = some p → p ≤ 101)
    (hlast : ∀ q, ps.getLast? = some q → M * b ≤ q)
    (hb : 50 ≤ b) (hc : 2 * b < c) (hcd : c ≤ d) (hdM : d ≤ M * b) (hlen : 2 * b < 3 * (d - c)) :
    ∃ p, p.Prime ∧ c ≤ p ∧ p ≤ d := by
  obtain ⟨p, hpm, hcp, hpd⟩ := ladder_exists_aux ps hok b c d hb hcd hdM hlen
    (fun q hq => by have := hhead q hq; omega)
    (fun q hq => hdM.trans (hlast q hq))
  exact ⟨p, hp p hpm, hcp, hpd⟩

/- ### Rational bounds for log 2, log 3, log 5, log 7 -/

private lemma log_ge_one_sub_inv {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

private lemma log2_lo : (0.693147 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

private lemma log2_hi : Real.log 2 ≤ (0.693148 : ℝ) := by
  have := Real.log_two_lt_d9; linarith

private lemma log3_bounds : (1.098604 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ (1.098622 : ℝ) := by
  have hpos : (0 : ℝ) < (3 : ℝ) ^ 12 / (2 : ℝ) ^ 19 := by norm_num
  have hlo := log_ge_one_sub_inv hpos
  have hhi := Real.log_le_sub_one_of_pos hpos
  have hlog : Real.log ((3 : ℝ) ^ 12 / (2 : ℝ) ^ 19) = 12 * Real.log 3 - 19 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog] at hlo hhi
  norm_num at hlo hhi
  constructor <;> linarith [log2_lo, log2_hi]

private lemma log5_bounds : (1.609343 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ (1.609533 : ℝ) := by
  have hpos : (0 : ℝ) < (5 : ℝ) ^ 3 / (2 : ℝ) ^ 7 := by norm_num
  have hlo := log_ge_one_sub_inv hpos
  have hhi := Real.log_le_sub_one_of_pos hpos
  have hlog : Real.log ((5 : ℝ) ^ 3 / (2 : ℝ) ^ 7) = 3 * Real.log 5 - 7 * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog] at hlo hhi
  norm_num at hlo hhi
  constructor <;> linarith [log2_lo, log2_hi]

private lemma log7_bounds : (1.945712 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ (1.946107 : ℝ) := by
  have hpos : (0 : ℝ) < (7 : ℝ) ^ 2 / (2 * (5 : ℝ) ^ 2) := by norm_num
  have hlo := log_ge_one_sub_inv hpos
  have hhi := Real.log_le_sub_one_of_pos hpos
  have hlog : Real.log ((7 : ℝ) ^ 2 / (2 * (5 : ℝ) ^ 2)) =
      2 * Real.log 7 - Real.log 2 - 2 * Real.log 5 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog] at hlo hhi
  norm_num at hlo hhi
  constructor <;> linarith [log2_lo, log2_hi, log5_bounds.1, log5_bounds.2]

private lemma log3_lo : (1.098604 : ℝ) ≤ Real.log 3 := log3_bounds.1
private lemma log3_hi : Real.log 3 ≤ (1.098622 : ℝ) := log3_bounds.2
private lemma log5_lo : (1.609343 : ℝ) ≤ Real.log 5 := log5_bounds.1
private lemma log5_hi : Real.log 5 ≤ (1.609533 : ℝ) := log5_bounds.2
private lemma log7_lo : (1.945712 : ℝ) ≤ Real.log 7 := log7_bounds.1
private lemma log7_hi : Real.log 7 ≤ (1.946107 : ℝ) := log7_bounds.2

/- ### Monotonicity and concavity helpers -/

private lemma log_div_le {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog1 : 1 ≤ Real.log a := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log a := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hsub : Real.log b - Real.log a ≤ b / a - 1 := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [div_le_div_iff₀ hb0 ha0]
  have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hsub ha0.le
    field_simp at this
    linarith
  nlinarith

private lemma log_Mb_div_sqrt_le {M b0 b : ℝ} (hM : 0 < M) (hb0 : 0 < b0) (hbb : b0 ≤ b)
    (hge : 9 ≤ M * b0) :
    Real.log (M * b) / Real.sqrt b ≤ Real.log (M * b0) / Real.sqrt b0 := by
  have hs0 : 3 ≤ Real.sqrt (M * b0) := by
    rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]
    exact Real.sqrt_le_sqrt hge
  have hss : Real.sqrt (M * b0) ≤ Real.sqrt (M * b) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbb hM.le)
  have hmono := log_div_le hs0 hss
  have hrew : ∀ t : ℝ, 0 < t →
      Real.log (M * t) / Real.sqrt t =
        2 * Real.sqrt M * (Real.log (Real.sqrt (M * t)) / Real.sqrt (M * t)) := by
    intro t ht
    have hmt : 0 < M * t := mul_pos hM ht
    rw [Real.log_sqrt hmt.le, Real.sqrt_mul hM.le]
    have hsm : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp
  rw [hrew b (by linarith), hrew b0 hb0]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

private lemma log_Mb_div_b_le {M b0 b : ℝ} (hM : 0 < M) (_hb0 : 0 < b0) (hbb : b0 ≤ b)
    (hge : 3 ≤ M * b0) :
    Real.log (M * b) / b ≤ Real.log (M * b0) / b0 := by
  have hmono := log_div_le hge (mul_le_mul_of_nonneg_left hbb hM.le)
  have hrew : ∀ t : ℝ, Real.log (M * t) / t = M * (Real.log (M * t) / (M * t)) := by
    intro t
    have hM0 : M ≠ 0 := hM.ne'
    field_simp
  rw [hrew b, hrew b0]
  exact mul_le_mul_of_nonneg_left hmono hM.le

private noncomputable def gGen (b cr C beta shift x : ℝ) : ℝ :=
  (2 / 3) * Real.log (cr * 3 * x ^ 2 * b ^ 2 / (2 * b + 9)) - Real.log 3
    + beta * Real.log 2 * (x - shift / b)
    - ((4 / 15) * x + C / b) * Real.log (x ^ 2 * b ^ 2)

private lemma gGen_eq_decomp {b cr C beta shift x : ℝ}
    (hb : 0 < b) (hcr : 0 < cr) (hx : 0 < x) :
    gGen b cr C beta shift x =
      (4 / 3 - 2 * C / b) * Real.log x +
      (-(8 / 15)) * (x * Real.log x) +
      ((beta * Real.log 2 - (4 / 15) * Real.log (b ^ 2)) * x +
        ((2 / 3) * Real.log (cr * 3 * b ^ 2 / (2 * b + 9)) - Real.log 3
          - beta * Real.log 2 * (shift / b) - (C / b) * Real.log (b ^ 2))) := by
  unfold gGen
  have h1 : cr * 3 * x ^ 2 * b ^ 2 / (2 * b + 9) =
      x ^ 2 * (cr * 3 * b ^ 2 / (2 * b + 9)) := by ring
  have hpos2 : 0 < cr * 3 * b ^ 2 / (2 * b + 9) := by positivity
  rw [h1, Real.log_mul (by positivity) hpos2.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  push_cast
  ring

private lemma gGen_concaveOn {b cr C beta shift : ℝ}
    (hb : 0 < b) (hcr : 0 < cr) (hc : 0 ≤ 4 / 3 - 2 * C / b) :
    ConcaveOn ℝ (Set.Ioi 0) (gGen b cr C beta shift) := by
  set lin : ℝ → ℝ := fun x =>
    (beta * Real.log 2 - (4 / 15) * Real.log (b ^ 2)) * x +
      ((2 / 3) * Real.log (cr * 3 * b ^ 2 / (2 * b + 9)) - Real.log 3
        - beta * Real.log 2 * (shift / b) - (C / b) * Real.log (b ^ 2))
  have hlog : ConcaveOn ℝ (Set.Ioi 0) (fun x => (4 / 3 - 2 * C / b) * Real.log x) := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a c ha hc1 hac
    have hcc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hc1 hac
    simp only [smul_eq_mul] at hcc ⊢
    have := mul_le_mul_of_nonneg_left hcc hc
    linarith
  have hmlog : ConcaveOn ℝ (Set.Ioi 0) (fun x => (-(8 / 15)) * (x * Real.log x)) := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x hx y hy a c ha hc1 hac
    have hcv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hx)))
      (Set.mem_Ici.mpr (le_of_lt (Set.mem_Ioi.mp hy))) ha hc1 hac
    simp only [smul_eq_mul] at hcv ⊢
    linarith
  have hlin : ConcaveOn ℝ (Set.Ioi 0) lin := by
    refine ⟨convex_Ioi 0, ?_⟩
    intro x _ y _ a c _ _ hac
    change a * lin x + c * lin y ≤ lin (a * x + c * y)
    dsimp [lin]
    have hlin_eq : ∀ m k0 : ℝ, a * (m * x + k0) + c * (m * y + k0) = m * (a * x + c * y) + (a + c) * k0 :=
      fun m k0 => by ring
    rw [hlin_eq, hac, one_mul]
  have hsum : ConcaveOn ℝ (Set.Ioi 0)
      (fun x => (4 / 3 - 2 * C / b) * Real.log x + (-(8 / 15)) * (x * Real.log x) + lin x) :=
    (hlog.add hmlog).add hlin
  refine ⟨convex_Ioi 0, ?_⟩
  intro x hx y hy a c ha hc1 hac
  have hxy : a • x + c • y ∈ Set.Ioi 0 := convex_Ioi 0 hx hy ha hc1 hac
  rw [gGen_eq_decomp hb hcr hx, gGen_eq_decomp hb hcr hy, gGen_eq_decomp hb hcr hxy]
  exact hsum.2 hx hy ha hc1 hac

private lemma gGen_pos_of_endpoints {b cr C beta shift xlo xhi x : ℝ}
    (hb : 0 < b) (hcr : 0 < cr) (hc : 0 ≤ 4 / 3 - 2 * C / b)
    (hxlo : 0 < xlo) (h1 : xlo ≤ x) (h2 : x ≤ xhi)
    (hglo : 0 < gGen b cr C beta shift xlo) (hghi : 0 < gGen b cr C beta shift xhi) :
    0 < gGen b cr C beta shift x := by
  by_cases heq : xlo = xhi
  · have : x = xlo := by linarith
    rw [this]; exact hglo
  · have hlt : xlo < xhi := lt_of_le_of_ne (by linarith) heq
    set t : ℝ := (x - xlo) / (xhi - xlo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      linarith
    have hcomb : (1 - t) • xlo + t • xhi = x := by
      simp only [smul_eq_mul, t]
      field_simp
      ring
    have hcc := (gGen_concaveOn (beta := beta) (shift := shift) hb hcr hc).2 hxlo (by linarith : 0 < xhi) ht1 ht0 (by ring)
    rw [hcomb] at hcc
    simp only [smul_eq_mul] at hcc
    have : 0 < (1 - t) * gGen b cr C beta shift xlo + t * gGen b cr C beta shift xhi := by
      by_cases ht : t = 0
      · rw [ht]; simpa using hglo
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have : 0 ≤ (1 - t) * gGen b cr C beta shift xlo := mul_nonneg ht1 hglo.le
        have : 0 < t * gGen b cr C beta shift xhi := mul_pos htp hghi
        linarith
    linarith

private lemma gGen_lo_mono {b0 b M cr C beta shift betaLo sqUb : ℝ}
    (hM : 0 < M) (hb0 : 0 < b0) (hbb : b0 ≤ b)
    (hcr : 0 < cr) (hC : 0 ≤ C)
    (hbeta : 0 ≤ beta)
    (hge9 : 9 ≤ M * b0)
    (hsq : M / b0 ≤ sqUb ^ 2) (hsq_nn : 0 ≤ sqUb)
    (hblo_term : betaLo ≤ Real.sqrt (M / b) - shift / b) :
    (2 / 3) * Real.log (cr * 3 * M * b0 / (2 * b0 + 9)) - Real.log 3
      + beta * Real.log 2 * betaLo
      - (4 / 15) * sqUb * Real.log (M * b0)
      - (C / b0) * Real.log (M * b0) ≤
    gGen b cr C beta shift (Real.sqrt (M / b)) := by
  unfold gGen
  have hb : 0 < b := by linarith
  have hsq_eq : (Real.sqrt (M / b)) ^ 2 = M / b := Real.sq_sqrt (div_nonneg hM.le hb.le)
  have hprod_eq : (Real.sqrt (M / b)) ^ 2 * b ^ 2 = M * b := by
    rw [hsq_eq]; field_simp
  have harg_eq : cr * 3 * (Real.sqrt (M / b)) ^ 2 * b ^ 2 / (2 * b + 9) =
      cr * 3 * M * b / (2 * b + 9) := by
    rw [show cr * 3 * (Real.sqrt (M / b)) ^ 2 * b ^ 2 = cr * 3 * ((Real.sqrt (M / b)) ^ 2 * b ^ 2) by ring, hprod_eq]
    ring
  rw [harg_eq, hprod_eq]
  have hterm1 : Real.log (cr * 3 * M * b0 / (2 * b0 + 9)) ≤
      Real.log (cr * 3 * M * b / (2 * b + 9)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcm : 0 ≤ cr * 3 * M := by positivity
    have hlin : b0 * (2 * b + 9) ≤ b * (2 * b0 + 9) := by nlinarith
    have := mul_le_mul_of_nonneg_left hlin hcm
    linarith
  have hterm2 : beta * Real.log 2 * betaLo ≤
      beta * Real.log 2 * (Real.sqrt (M / b) - shift / b) :=
    mul_le_mul_of_nonneg_left hblo_term (mul_nonneg hbeta (Real.log_pos (by norm_num)).le)
  have hterm3 : Real.sqrt (M / b) * Real.log (M * b) ≤ sqUb * Real.log (M * b0) := by
    have hlog_m : Real.log (M * b) / Real.sqrt b ≤ Real.log (M * b0) / Real.sqrt b0 :=
      log_Mb_div_sqrt_le hM hb0 hbb hge9
    have hsm : 0 ≤ Real.sqrt M := Real.sqrt_nonneg M
    have h1 : Real.sqrt (M / b) * Real.log (M * b) =
        Real.sqrt M * (Real.log (M * b) / Real.sqrt b) := by
      rw [Real.sqrt_div hM.le]; ring
    have h2 : Real.sqrt M * (Real.log (M * b0) / Real.sqrt b0) =
        Real.sqrt (M / b0) * Real.log (M * b0) := by
      rw [Real.sqrt_div hM.le]; ring
    have h3 : Real.sqrt (M / b0) ≤ sqUb := by
      calc Real.sqrt (M / b0) ≤ Real.sqrt (sqUb ^ 2) := Real.sqrt_le_sqrt hsq
        _ = sqUb := Real.sqrt_sq hsq_nn
    have hlog0_nn : 0 ≤ Real.log (M * b0) := Real.log_nonneg (by linarith)
    calc Real.sqrt (M / b) * Real.log (M * b)
        = Real.sqrt M * (Real.log (M * b) / Real.sqrt b) := h1
      _ ≤ Real.sqrt M * (Real.log (M * b0) / Real.sqrt b0) := mul_le_mul_of_nonneg_left hlog_m hsm
      _ = Real.sqrt (M / b0) * Real.log (M * b0) := h2
      _ ≤ sqUb * Real.log (M * b0) := mul_le_mul_of_nonneg_right h3 hlog0_nn
  have hterm4 : (C / b) * Real.log (M * b) ≤ (C / b0) * Real.log (M * b0) := by
    have hlog_m := log_Mb_div_b_le hM hb0 hbb (by linarith)
    calc (C / b) * Real.log (M * b) = C * (Real.log (M * b) / b) := by ring
      _ ≤ C * (Real.log (M * b0) / b0) := mul_le_mul_of_nonneg_left hlog_m hC
      _ = (C / b0) * Real.log (M * b0) := by ring
  linarith

private lemma gGen_hi_mono {b0 b cr C beta shift : ℝ}
    (hb0 : 3 ≤ b0) (hbb : b0 ≤ b)
    (hcr : 0 < cr) (hC : 0 ≤ C) (hbeta : 0 ≤ beta) (hshift : 0 ≤ shift) :
    (2 / 3) * Real.log (cr * 3 * b0 ^ 2 / (2 * b0 + 9)) - Real.log 3
      + beta * Real.log 2 * (1 - shift / b0)
      - (4 / 15) * (2 * Real.log b0)
      - (2 * C / b0) * Real.log b0 ≤
    gGen b cr C beta shift 1 := by
  unfold gGen
  have hb0p : 0 < b0 := by linarith
  have hbp : 0 < b := by linarith
  simp only [one_pow, mul_one, one_mul]
  have hlogb : Real.log (b ^ 2) = 2 * Real.log b := by rw [Real.log_pow]; push_cast; ring
  rw [hlogb]
  have h1 : Real.log (cr * 3 * b0 ^ 2 / (2 * b0 + 9)) ≤
      Real.log (cr * 3 * b ^ 2 / (2 * b + 9)) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : b ^ 2 * (2 * b0 + 9) - b0 ^ 2 * (2 * b + 9) =
        (b - b0) * (2 * b * b0 + 9 * (b + b0)) := by ring
    have hnn : 0 ≤ (b - b0) * (2 * b * b0 + 9 * (b + b0)) :=
      mul_nonneg (by linarith) (by positivity)
    have hle : b0 ^ 2 * (2 * b + 9) ≤ b ^ 2 * (2 * b0 + 9) := by linarith
    have := mul_le_mul_of_nonneg_left hle (show 0 ≤ cr * 3 by positivity)
    linarith
  have h2 : Real.log b0 ≤ Real.log b := Real.log_le_log hb0p hbb
  have h3 : (2 / 3) * Real.log (cr * 3 * b0 ^ 2 / (2 * b0 + 9)) - (8 / 15) * Real.log b0 ≤
      (2 / 3) * Real.log (cr * 3 * b ^ 2 / (2 * b + 9)) - (8 / 15) * Real.log b := by
    have hrat : Real.log (cr * 3 * b ^ 2 / (2 * b + 9)) - Real.log (cr * 3 * b0 ^ 2 / (2 * b0 + 9)) =
        Real.log ((b ^ 2 * (2 * b0 + 9)) / (b0 ^ 2 * (2 * b + 9))) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp
    have hge : b / b0 ≤ (b ^ 2 * (2 * b0 + 9)) / (b0 ^ 2 * (2 * b + 9)) := by
      rw [div_le_div_iff₀ hb0p (by positivity)]
      have hdiff : b ^ 2 * (2 * b0 + 9) * b0 - b * (b0 ^ 2 * (2 * b + 9)) =
          9 * b * b0 * (b - b0) := by ring
      have hnn : 0 ≤ 9 * b * b0 * (b - b0) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hlog_ge : Real.log b - Real.log b0 ≤
        Real.log (cr * 3 * b ^ 2 / (2 * b + 9)) - Real.log (cr * 3 * b0 ^ 2 / (2 * b0 + 9)) := by
      rw [hrat, ← Real.log_div hbp.ne' hb0p.ne']
      exact Real.log_le_log (div_pos hbp hb0p) hge
    linarith
  have h4 : beta * Real.log 2 * (1 - shift / b0) ≤ beta * Real.log 2 * (1 - shift / b) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hbeta (Real.log_pos (by norm_num)).le)
    have : shift / b ≤ shift / b0 := div_le_div_of_nonneg_left hshift hb0p hbb
    linarith
  have h5 : (2 * C / b) * Real.log b ≤ (2 * C / b0) * Real.log b0 := by
    have hm := log_div_le hb0 hbb
    calc (2 * C / b) * Real.log b = (2 * C) * (Real.log b / b) := by ring
      _ ≤ (2 * C) * (Real.log b0 / b0) := mul_le_mul_of_nonneg_left hm (by linarith)
      _ = (2 * C / b0) * Real.log b0 := by ring
  have hdist : (4 / 15 + C / b) * (2 * Real.log b) =
      (8 / 15) * Real.log b + (2 * C / b) * Real.log b := by ring
  linarith

/- ### Specific verified endpoint positivity inequalities -/

private lemma row2_lo_pos {b : ℝ} (hb : 6000 ≤ b) :
    0 < gGen b (3 / 2) 10 0 0 (Real.sqrt ((8 / 3) / b)) := by
  have hm := gGen_lo_mono (M := 8 / 3) (b0 := 6000) (cr := 3 / 2) (C := 10) (beta := 0)
    (shift := 0) (betaLo := 0) (sqUb := 22 / 1000)
    (by norm_num) (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp)
  have hd : Real.log ((3 / 2 : ℝ) * 3 * (8 / 3) * 6000 / 12096) ≤
      Real.log ((3 / 2 : ℝ) * 3 * (8 / 3) * 6000 / (2 * 6000 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((3 / 2 : ℝ) * 3 * (8 / 3) * 6000 / 12096) =
      3 * Real.log 5 - Real.log 3 - Real.log 7 := by
    rw [show (3 / 2 : ℝ) * 3 * (8 / 3) * 6000 / 12096 = (5 : ℝ) ^ 3 / (3 * 7) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have hl2 : Real.log ((8 / 3 : ℝ) * 6000) = 7 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (8 / 3 : ℝ) * 6000 = (2 : ℝ) ^ 7 * (5 : ℝ) ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_hi, log3_hi, log5_lo, log5_hi, log7_hi]

private lemma row2_hi_pos {b : ℝ} (hb : 6000 ≤ b) :
    0 < gGen b (3 / 2) 10 0 0 1 := by
  have hm := gGen_hi_mono (b0 := 6000) (cr := 3 / 2) (C := 10) (beta := 0) (shift := 0)
    (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : Real.log ((3 / 2 : ℝ) * 3 * 6000 ^ 2 / 12096) ≤
      Real.log ((3 / 2 : ℝ) * 3 * 6000 ^ 2 / (2 * 6000 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((3 / 2 : ℝ) * 3 * 6000 ^ 2 / 12096) =
      Real.log 2 + Real.log 3 + 6 * Real.log 5 - Real.log 7 := by
    rw [show (3 / 2 : ℝ) * 3 * 6000 ^ 2 / 12096 = 2 * 3 * (5 : ℝ) ^ 6 / 7 by norm_num,
      Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  have hl2 : Real.log (6000 : ℝ) = 4 * Real.log 2 + Real.log 3 + 3 * Real.log 5 := by
    rw [show (6000 : ℝ) = (2 : ℝ) ^ 4 * 3 * (5 : ℝ) ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_hi, log5_lo, log5_hi, log7_hi]

private lemma row3_lo_pos {b : ℝ} (hb : 600 ≤ b) :
    0 < gGen b (3 / 2) 10 0 0 (Real.sqrt (4 / b)) := by
  have hm := gGen_lo_mono (M := 4) (b0 := 600) (cr := 3 / 2) (C := 10) (beta := 0)
    (shift := 0) (betaLo := 0) (sqUb := 82 / 1000)
    (by norm_num) (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp; positivity)
  have hd : Real.log ((3 / 2 : ℝ) * 3 * 4 * 600 / 1250) ≤
      Real.log ((3 / 2 : ℝ) * 3 * 4 * 600 / (2 * 600 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((3 / 2 : ℝ) * 3 * 4 * 600 / 1250) =
      3 * Real.log 2 + 3 * Real.log 3 - 2 * Real.log 5 := by
    rw [show (3 / 2 : ℝ) * 3 * 4 * 600 / 1250 = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 3 / (5 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log ((4 : ℝ) * 600) = 5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (4 : ℝ) * 600 = (2 : ℝ) ^ 5 * 3 * (5 : ℝ) ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_lo, log3_hi, log5_hi]

private lemma row3_hi_pos {b : ℝ} (hb : 600 ≤ b) :
    0 < gGen b (3 / 2) 10 0 0 1 := by
  have hm := gGen_hi_mono (b0 := 600) (cr := 3 / 2) (C := 10) (beta := 0) (shift := 0)
    (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : Real.log ((3 / 2 : ℝ) * 3 * 600 ^ 2 / 1250) ≤
      Real.log ((3 / 2 : ℝ) * 3 * 600 ^ 2 / (2 * 600 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((3 / 2 : ℝ) * 3 * 600 ^ 2 / 1250) =
      4 * Real.log 2 + 4 * Real.log 3 := by
    rw [show (3 / 2 : ℝ) * 3 * 600 ^ 2 / 1250 = (2 : ℝ) ^ 4 * (3 : ℝ) ^ 4 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log (600 : ℝ) = 3 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (600 : ℝ) = (2 : ℝ) ^ 3 * 3 * (5 : ℝ) ^ 2 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_lo, log3_hi, log5_hi]

private lemma row4_lo_pos {b : ℝ} (hb : 250 ≤ b) :
    0 < gGen b (8 / 5) 3 0 0 (Real.sqrt (5 / b)) := by
  have hm := gGen_lo_mono (M := 5) (b0 := 250) (cr := 8 / 5) (C := 3) (beta := 0)
    (shift := 0) (betaLo := 0) (sqUb := 142 / 1000)
    (by norm_num) (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by simp; positivity)
  have hd : Real.log ((8 / 5 : ℝ) * 3 * 5 * 250 / 512) ≤
      Real.log ((8 / 5 : ℝ) * 3 * 5 * 250 / (2 * 250 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((8 / 5 : ℝ) * 3 * 5 * 250 / 512) =
      Real.log 3 + 3 * Real.log 5 - 5 * Real.log 2 := by
    rw [show (8 / 5 : ℝ) * 3 * 5 * 250 / 512 = 3 * (5 : ℝ) ^ 3 / (2 : ℝ) ^ 5 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log ((5 : ℝ) * 250) = Real.log 2 + 4 * Real.log 5 := by
    rw [show (5 : ℝ) * 250 = 2 * (5 : ℝ) ^ 4 by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_hi, log3_lo, log3_hi, log5_lo, log5_hi]

private lemma row4_hi_pos {b : ℝ} (hb : 250 ≤ b) :
    0 < gGen b (8 / 5) 3 0 0 1 := by
  have hm := gGen_hi_mono (b0 := 250) (cr := 8 / 5) (C := 3) (beta := 0) (shift := 0)
    (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : Real.log ((8 / 5 : ℝ) * 3 * 250 ^ 2 / 512) ≤
      Real.log ((8 / 5 : ℝ) * 3 * 250 ^ 2 / (2 * 250 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((8 / 5 : ℝ) * 3 * 250 ^ 2 / 512) =
      Real.log 3 + 5 * Real.log 5 - 4 * Real.log 2 := by
    rw [show (8 / 5 : ℝ) * 3 * 250 ^ 2 / 512 = 3 * (5 : ℝ) ^ 5 / (2 : ℝ) ^ 4 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log (250 : ℝ) = Real.log 2 + 3 * Real.log 5 := by
    rw [show (250 : ℝ) = 2 * (5 : ℝ) ^ 3 by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_hi, log3_lo, log3_hi, log5_lo, log5_hi]

private lemma row5_lo_pos_50 {b : ℝ} (hb1 : 50 ≤ b) (hb2 : b ≤ 60) :
    0 < gGen b (12 / 7) 3 1 3 (Real.sqrt (7 / b)) := by
  have hbt : (28 / 100 : ℝ) ≤ Real.sqrt (7 / b) - 3 / b := by
    have h1 : (34 / 100 : ℝ) ≤ Real.sqrt (7 / b) := by
      rw [show (34 / 100 : ℝ) = Real.sqrt ((34 / 100 : ℝ) ^ 2) by norm_num]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : (3 : ℝ) / b ≤ 3 / 50 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1
    linarith
  have hm := gGen_lo_mono (M := 7) (b0 := 50) (cr := 12 / 7) (C := 3) (beta := 1)
    (shift := 3) (betaLo := 28 / 100) (sqUb := 375 / 1000)
    (by norm_num) (by norm_num) hb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbt
  have hd : Real.log ((12 / 7 : ℝ) * 3 * 7 * 50 / 112) ≤
      Real.log ((12 / 7 : ℝ) * 3 * 7 * 50 / (2 * 50 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((12 / 7 : ℝ) * 3 * 7 * 50 / 112) =
      2 * Real.log 3 + 2 * Real.log 5 - Real.log 2 - Real.log 7 := by
    rw [show (12 / 7 : ℝ) * 3 * 7 * 50 / 112 = (3 : ℝ) ^ 2 * (5 : ℝ) ^ 2 / (2 * 7) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log ((7 : ℝ) * 50) = Real.log 2 + 2 * Real.log 5 + Real.log 7 := by
    rw [show (7 : ℝ) * 50 = 2 * (5 : ℝ) ^ 2 * 7 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_lo, log3_hi, log5_lo, log5_hi, log7_hi]

private lemma row5_lo_pos_60 {b : ℝ} (hb1 : 60 ≤ b) (hb2 : b ≤ 80) :
    0 < gGen b (12 / 7) 3 1 3 (Real.sqrt (7 / b)) := by
  have hbt : (24 / 100 : ℝ) ≤ Real.sqrt (7 / b) - 3 / b := by
    have h1 : (29 / 100 : ℝ) ≤ Real.sqrt (7 / b) := by
      rw [show (29 / 100 : ℝ) = Real.sqrt ((29 / 100 : ℝ) ^ 2) by norm_num]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : (3 : ℝ) / b ≤ 3 / 60 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb1
    linarith
  have hm := gGen_lo_mono (M := 7) (b0 := 60) (cr := 12 / 7) (C := 3) (beta := 1)
    (shift := 3) (betaLo := 24 / 100) (sqUb := 342 / 1000)
    (by norm_num) (by norm_num) hb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbt
  have hd : Real.log ((12 / 7 : ℝ) * 3 * 7 * 60 / 135) ≤
      Real.log ((12 / 7 : ℝ) * 3 * 7 * 60 / (2 * 60 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((12 / 7 : ℝ) * 3 * 7 * 60 / 135) =
      4 * Real.log 2 := by
    rw [show (12 / 7 : ℝ) * 3 * 7 * 60 / 135 = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log ((7 : ℝ) * 60) = 2 * Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [show (7 : ℝ) * 60 = (2 : ℝ) ^ 2 * 3 * 5 * 7 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by norm_num),
      Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_hi, log5_hi, log7_hi]

private lemma row5_lo_pos_80 {b : ℝ} (hb1 : 80 ≤ b) :
    0 < gGen b (12 / 7) 3 1 3 (Real.sqrt (7 / b)) := by
  have hbt : (0 : ℝ) ≤ Real.sqrt (7 / b) - 3 / b := by
    have : 3 / b ≤ Real.sqrt (7 / b) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / b)]
      apply Real.sqrt_le_sqrt
      rw [div_pow, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    linarith
  have hm := gGen_lo_mono (M := 7) (b0 := 80) (cr := 12 / 7) (C := 3) (beta := 1)
    (shift := 3) (betaLo := 0) (sqUb := 296 / 1000)
    (by norm_num) (by norm_num) hb1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbt
  have hd : Real.log ((12 / 7 : ℝ) * 3 * 7 * 80 / 175) ≤
      Real.log ((12 / 7 : ℝ) * 3 * 7 * 80 / (2 * 80 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((12 / 7 : ℝ) * 3 * 7 * 80 / 175) =
      6 * Real.log 2 + 2 * Real.log 3 - Real.log 5 - Real.log 7 := by
    rw [show (12 / 7 : ℝ) * 3 * 7 * 80 / 175 = (2 : ℝ) ^ 6 * (3 : ℝ) ^ 2 / (5 * 7) by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log ((7 : ℝ) * 80) = 4 * Real.log 2 + Real.log 5 + Real.log 7 := by
    rw [show (7 : ℝ) * 80 = (2 : ℝ) ^ 4 * 5 * 7 by norm_num,
      Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_lo, log3_hi, log5_hi, log7_hi]

private lemma row5_hi_pos {b : ℝ} (hb : 50 ≤ b) :
    0 < gGen b (12 / 7) 3 1 3 1 := by
  have hm := gGen_hi_mono (b0 := 50) (cr := 12 / 7) (C := 3) (beta := 1) (shift := 3)
    (by norm_num) hb (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd : Real.log ((12 / 7 : ℝ) * 3 * 50 ^ 2 / 112) ≤
      Real.log ((12 / 7 : ℝ) * 3 * 50 ^ 2 / (2 * 50 + 9)) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hl1 : Real.log ((12 / 7 : ℝ) * 3 * 50 ^ 2 / 112) =
      2 * Real.log 3 + 4 * Real.log 5 - 2 * Real.log 7 := by
    rw [show (12 / 7 : ℝ) * 3 * 50 ^ 2 / 112 = (3 : ℝ) ^ 2 * (5 : ℝ) ^ 4 / (7 : ℝ) ^ 2 by norm_num,
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hl2 : Real.log (50 : ℝ) = Real.log 2 + 2 * Real.log 5 := by
    rw [show (50 : ℝ) = 2 * (5 : ℝ) ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hl1] at hd
  rw [hl2] at hm
  linarith [log2_lo, log2_hi, log3_lo, log3_hi, log5_lo, log5_hi, log7_hi]

/- ### Bridge from gGen > 0 to the discrete binomial inequality -/

private lemma prim_pos (n : ℕ) : 0 < primorial n :=
  Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos

private lemma gGen_imp_nat_ineq {b c N : ℕ} {cr C beta shift : ℝ}
    (hb : 50 ≤ b) (hN_pos : 0 < N) (_hN_le : N ≤ b ^ 2)
    (hcr_pos : 0 < cr) (hcr_ge : 3 / 2 ≤ cr)
    (hM_lo : (8 / 3 : ℝ) * (b : ℝ) ≤ (N : ℝ))
    (h2c : cr * (N : ℝ) ≤ 2 * (c : ℝ))
    (hpc : (pc N.sqrt : ℝ) ≤ (4 / 15) * (N.sqrt : ℝ) + C)
    (hprim : beta * Real.log 2 * (Real.sqrt (N : ℝ) - shift) ≤ Real.log (primorial N.sqrt : ℝ))
    (hg : 0 < gGen (b : ℝ) cr C beta shift (Real.sqrt (N : ℝ) / (b : ℝ))) :
    let k := 2 * b / 3 + 1
    (k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt < (2 * c) ^ k * primorial N.sqrt := by
  intro k
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hcR : (0 : ℝ) < (c : ℝ) := by
    have : 0 < cr * (N : ℝ) := mul_pos hcr_pos hNR
    linarith
  have hkR : (2 / 3 : ℝ) * (b : ℝ) ≤ (k : ℝ) := by
    have : 2 * b ≤ 3 * k := by omega
    have : (2 : ℝ) * (b : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast this
    linarith
  have hk1R : (k : ℝ) + 1 ≤ (2 * (b : ℝ) + 9) / 3 := by
    have : 3 * (k + 1) ≤ 2 * b + 9 := by omega
    have : (3 : ℝ) * ((k : ℝ) + 1) ≤ 2 * (b : ℝ) + 9 := by exact_mod_cast this
    linarith
  set x : ℝ := Real.sqrt (N : ℝ) / (b : ℝ)
  have hxsq : x ^ 2 * (b : ℝ) ^ 2 = (N : ℝ) := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt hNR.le]
    field_simp
  have hxb : x * (b : ℝ) = Real.sqrt (N : ℝ) := by
    dsimp [x]; field_simp
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN_pos)
  have hmul : 0 < (b : ℝ) * gGen (b : ℝ) cr C beta shift x := mul_pos hbR hg
  unfold gGen at hmul
  rw [show cr * 3 * x ^ 2 * (b : ℝ) ^ 2 = cr * 3 * (x ^ 2 * (b : ℝ) ^ 2) by ring, hxsq] at hmul
  have hstep1 : (b : ℝ) * Real.log 3 + ((4 / 15) * Real.sqrt (N : ℝ) + C) * Real.log (N : ℝ) <
      (2 / 3) * (b : ℝ) * Real.log (cr * 3 * (N : ℝ) / (2 * (b : ℝ) + 9)) +
        beta * Real.log 2 * (Real.sqrt (N : ℝ) - shift) := by
    have h1 : (b : ℝ) * ((4 / 15) * x + C / (b : ℝ)) = (4 / 15) * Real.sqrt (N : ℝ) + C := by
      rw [mul_add, mul_div_cancel₀ C hbR.ne']
      linarith [hxb]
    have h2 : (b : ℝ) * (beta * Real.log 2 * (x - shift / (b : ℝ))) =
        beta * Real.log 2 * (Real.sqrt (N : ℝ) - shift) := by
      have : (b : ℝ) * (x - shift / (b : ℝ)) = Real.sqrt (N : ℝ) - shift := by
        rw [mul_sub, mul_div_cancel₀ shift hbR.ne', mul_comm (b : ℝ) x, hxb]
      calc (b : ℝ) * (beta * Real.log 2 * (x - shift / (b : ℝ)))
          = beta * Real.log 2 * ((b : ℝ) * (x - shift / (b : ℝ))) := by ring
        _ = beta * Real.log 2 * (Real.sqrt (N : ℝ) - shift) := by rw [this]
    nlinarith
  have hbase_ge1 : 1 ≤ cr * 3 * (N : ℝ) / (2 * (b : ℝ) + 9) := by
    rw [one_le_div (by positivity)]
    have hb50 : (50 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith
  have hbase_le : cr * 3 * (N : ℝ) / (2 * (b : ℝ) + 9) ≤ (2 * (c : ℝ)) / ((k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 3 * ((k : ℝ) + 1) ≤ 2 * (b : ℝ) + 9 := by linarith
    nlinarith
  have hk_log : (2 / 3) * (b : ℝ) * Real.log (cr * 3 * (N : ℝ) / (2 * (b : ℝ) + 9)) ≤
      (k : ℝ) * Real.log ((2 * (c : ℝ)) / ((k : ℝ) + 1)) := by
    calc (2 / 3) * (b : ℝ) * Real.log (cr * 3 * (N : ℝ) / (2 * (b : ℝ) + 9))
        ≤ (k : ℝ) * Real.log (cr * 3 * (N : ℝ) / (2 * (b : ℝ) + 9)) :=
          mul_le_mul_of_nonneg_right hkR (Real.log_nonneg hbase_ge1)
      _ ≤ (k : ℝ) * Real.log ((2 * (c : ℝ)) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hbase_le) (by positivity)
  have hsq_le : (N.sqrt : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (N.sqrt : ℝ))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by have := Nat.sqrt_le N; nlinarith : N.sqrt ^ 2 ≤ N))
  have hpc' : (pc N.sqrt : ℝ) ≤ (4 / 15) * Real.sqrt (N : ℝ) + C := by linarith
  have hpc_log : (pc N.sqrt : ℝ) * Real.log (N : ℝ) ≤
      ((4 / 15) * Real.sqrt (N : ℝ) + C) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hpc' hlogN_nn
  have hlog_ineq :
      (k : ℝ) * Real.log ((k : ℝ) + 1) + (b : ℝ) * Real.log 3 + (pc N.sqrt : ℝ) * Real.log (N : ℝ) <
      (k : ℝ) * Real.log (2 * (c : ℝ)) + Real.log (primorial N.sqrt : ℝ) := by
    have hld := Real.log_div (show 2 * (c : ℝ) ≠ 0 by positivity) (show (k : ℝ) + 1 ≠ 0 by positivity)
    rw [hld] at hk_log
    linarith
  have hprim_pos : (0 : ℝ) < (primorial N.sqrt : ℝ) := by
    exact_mod_cast prim_pos N.sqrt
  have hlog_lhs :
      Real.log (((k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt : ℕ) : ℝ) =
      (k : ℝ) * Real.log ((k : ℝ) + 1) + (b : ℝ) * Real.log 3 + (pc N.sqrt : ℝ) * Real.log (N : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
  have hlog_rhs :
      Real.log (((2 * c) ^ k * primorial N.sqrt : ℕ) : ℝ) =
      (k : ℝ) * Real.log (2 * (c : ℝ)) + Real.log (primorial N.sqrt : ℝ) := by
    push_cast
    rw [Real.log_mul (by positivity) hprim_pos.ne', Real.log_pow]
  have hlhs_pos : (0 : ℝ) < (((k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt : ℕ) : ℝ) := by
    exact_mod_cast (by positivity : 0 < (k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt)
  have hc_pos : 0 < c := by exact_mod_cast hcR
  have hrhs_pos : (0 : ℝ) < (((2 * c) ^ k * primorial N.sqrt : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos (by positivity) (prim_pos N.sqrt))
  have hreal_lt : (((k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt : ℕ) : ℝ) <
      (((2 * c) ^ k * primorial N.sqrt : ℕ) : ℝ) := by
    rw [← Real.log_lt_log_iff hlhs_pos hrhs_pos, hlog_lhs, hlog_rhs]
    exact hlog_ineq
  exact_mod_cast hreal_lt

set_option maxHeartbeats 800000 in
private lemma main_h1 : OMA.R_Erdos288_erdos_288_R3_H2_R2_H2_R1.H1 := by
  intro b c d hb hc hlen_hi hlen_lo
  set k := 2 * b / 3 + 1 with hk_def
  set N := c + 2 * b / 3 with hN_def
  have hN_lt_d : N < d := by omega
  have hN1_le_d : N + 1 ≤ d := by omega
  have hlen1 : 2 * b < 3 * ((N + 1) - c) := by omega
  have hk_le_N : k ≤ N := by omega
  have hN_pos : 0 < N := by omega
  have h3N_le_4c : 3 * N ≤ 4 * c := by omega
  have hcr32 : (3 / 2 : ℝ) * (N : ℝ) ≤ 2 * (c : ℝ) := by
    have : (3 : ℝ) * (N : ℝ) ≤ 4 * (c : ℝ) := by exact_mod_cast h3N_le_4c
    linarith
  have hM83 : (8 / 3 : ℝ) * (b : ℝ) ≤ (N : ℝ) := by
    have : 8 * b ≤ 3 * N := by omega
    have : (8 : ℝ) * (b : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast this
    linarith
  by_contra hno
  push Not at hno
  have hsmooth : ∀ p, p.Prime → p ∣ N.choose k → p ≤ b := by
    intro p hp hdvd
    have hdvd' : p ∣ N.descFactorial k := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_of_dvd_right hdvd _
    have hdesc_prod : N.descFactorial k = ∏ i ∈ range k, (N - i) :=
      Nat.descFactorial_eq_prod_range N k
    rw [hdesc_prod] at hdvd'
    obtain ⟨i, hi, hpi⟩ := hp.prime.dvd_finsetProd_iff _ |>.mp hdvd'
    simp only [Finset.mem_range] at hi
    have hmem : N - i ∈ Icc c d := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact hno (N - i) hmem p hp hpi
  have hlow_choose : (2 * c) ^ k ≤ (k + 1) ^ k * N.choose k := by
    have hdesc_ge : c ^ k ≤ N.descFactorial k := by
      rw [Nat.descFactorial_eq_prod_range]
      calc c ^ k = ∏ _i ∈ range k, c := by simp [Finset.prod_const]
        _ ≤ ∏ i ∈ range k, (N - i) := by
          apply Finset.prod_le_prod (fun _ _ => Nat.zero_le c)
          intro i hi
          simp only [Finset.mem_range] at hi
          omega
    calc (2 * c) ^ k = 2 ^ k * c ^ k := mul_pow 2 c k
      _ ≤ 2 ^ k * N.descFactorial k := Nat.mul_le_mul_left _ hdesc_ge
      _ = 2 ^ k * k ! * N.choose k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (k + 1) ^ k * N.choose k :=
          Nat.mul_le_mul_right _ (two_pow_mul_factorial_le k)
  by_cases hbig : b ^ 2 < N
  · -- Large case: N > b^2
    have hup := choose_upper_big hN_pos hk_le_N hsmooth
    have h1 : (2 * c) ^ k ≤ (k + 1) ^ k * N ^ pc b :=
      hlow_choose.trans (Nat.mul_le_mul_left _ hup)
    have hsq : ((2 * c) ^ k) ^ 2 ≤ ((k + 1) ^ k * N ^ pc b) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h2pc_le_k : 2 * pc b ≤ k := by
      have := three_pc_le hb
      omega
    have hpow_le : N ^ (2 * pc b) ≤ N ^ k := Nat.pow_le_pow_right hN_pos h2pc_le_k
    have h2 : (4 * c ^ 2) ^ k ≤ ((k + 1) ^ 2 * N) ^ k := by
      calc (4 * c ^ 2) ^ k = ((2 * c) ^ k) ^ 2 := by
            rw [show 4 * c ^ 2 = (2 * c) ^ 2 by ring, ← pow_mul, mul_comm 2 k, pow_mul]
        _ ≤ ((k + 1) ^ k * N ^ pc b) ^ 2 := hsq
        _ = ((k + 1) ^ 2) ^ k * N ^ (2 * pc b) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, pow_mul, mul_comm (pc b) 2]
        _ ≤ ((k + 1) ^ 2) ^ k * N ^ k := Nat.mul_le_mul_left _ hpow_le
        _ = ((k + 1) ^ 2 * N) ^ k := (mul_pow _ _ _).symm
    have hbase_le : 4 * c ^ 2 ≤ (k + 1) ^ 2 * N := by
      by_contra hlt
      push Not at hlt
      have : ((k + 1) ^ 2 * N) ^ k < (4 * c ^ 2) ^ k :=
        Nat.pow_lt_pow_left hlt (by omega)
      omega
    have hk1_le_b : k + 1 ≤ b := by omega
    have hmul_b : (k + 1) ^ 2 * N ≤ b ^ 2 * N :=
      Nat.mul_le_mul_right N (Nat.pow_le_pow_left hk1_le_b 2)
    have hN2 : b ^ 2 * N < N * N := Nat.mul_lt_mul_of_pos_right hbig hN_pos
    have hsq3 : 9 * N ^ 2 ≤ 16 * c ^ 2 := by nlinarith [h3N_le_4c]
    nlinarith
  · -- Middle/small case: N ≤ b^2
    push Not at hbig
    have hrb : N.sqrt ≤ b := by by_contra hlt; push Not at hlt; have := Nat.sqrt_le N; nlinarith
    have hup := choose_upper_mid hN_pos hk_le_N hrb hsmooth
    have hupper_nat : (2 * c) ^ k * primorial N.sqrt ≤ (k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt := by
      calc (2 * c) ^ k * primorial N.sqrt
          ≤ (k + 1) ^ k * N.choose k * primorial N.sqrt := Nat.mul_le_mul_right _ hlow_choose
        _ = (k + 1) ^ k * (N.choose k * primorial N.sqrt) := by ring
        _ ≤ (k + 1) ^ k * (N ^ pc N.sqrt * primorial b) := Nat.mul_le_mul_left _ hup
        _ ≤ (k + 1) ^ k * (N ^ pc N.sqrt * 3 ^ b) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (primorial_le_three_pow b))
        _ = (k + 1) ^ k * 3 ^ b * N ^ pc N.sqrt := by ring
    have hwheel : ∀ r, 30 ≤ r → (pc r : ℝ) ≤ (4 / 15) * (r : ℝ) + 10 := by
      intro r hr
      have hw := pc_wheel hr
      have hdiv : (r - 30) / 30 + 1 = r / 30 := by omega
      rw [hdiv] at hw
      have hq : 30 * (r / 30) ≤ r := Nat.mul_div_le r 30
      have hqR : (30 : ℝ) * ((r / 30 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hq
      have hwR : (pc r : ℝ) ≤ 10 + 8 * ((r / 30 : ℕ) : ℝ) := by exact_mod_cast hw
      linarith
    have hpc_sm : ∀ r, r ≤ 600 → (pc r : ℝ) ≤ (4 / 15) * (r : ℝ) + 3 := by
      intro r hr
      have hs := pc_le_small hr
      have hmulR : (30 : ℝ) * ((8 * r / 30 : ℕ) : ℝ) ≤ 8 * (r : ℝ) := by
        exact_mod_cast Nat.mul_div_le (8 * r) 30
      have hpcR : (pc r : ℝ) ≤ 3 + ((8 * r / 30 : ℕ) : ℝ) := by exact_mod_cast hs
      linarith
    have hx_hi : Real.sqrt (N : ℝ) / (b : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (show 0 < b by omega))]
      calc Real.sqrt (N : ℝ) ≤ Real.sqrt ((b : ℝ) ^ 2) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hbig)
        _ = (b : ℝ) := Real.sqrt_sq (by positivity)
    have hprim0 : (0 : ℝ) * Real.log 2 * (Real.sqrt (N : ℝ) - 0) ≤ Real.log (primorial N.sqrt : ℝ) := by
      simp only [zero_mul]
      exact Real.log_nonneg (by exact_mod_cast prim_pos N.sqrt)
    have hhit_contra : ∀ p, p.Prime → c ≤ p → p ≤ N + 1 → False := by
      intro p hp hcp hpd
      have := hno p (Finset.mem_Icc.mpr ⟨hcp, hpd.trans hN1_le_d⟩) p hp (dvd_refl p)
      omega
    by_cases hb6000 : 6000 ≤ b
    · -- Row 2: b ≥ 6000, N ≥ 8b/3
      have hbR : (6000 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb6000
      have hsqrt30 : 30 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
      have hxlo : Real.sqrt ((8 / 3) / (b : ℝ)) ≤ Real.sqrt (N : ℝ) / (b : ℝ) := by
        rw [Real.sqrt_div (by norm_num), div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by linarith)]
        have h1 : Real.sqrt (8 / 3) * Real.sqrt (b : ℝ) = Real.sqrt ((8 / 3) * (b : ℝ)) :=
          (Real.sqrt_mul (by norm_num) (b : ℝ)).symm
        have h2 : Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) = (b : ℝ) :=
          Real.mul_self_sqrt (by linarith)
        calc Real.sqrt (8 / 3) * (b : ℝ)
            = Real.sqrt (8 / 3) * (Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ)) := by rw [h2]
          _ = Real.sqrt ((8 / 3) * (b : ℝ)) * Real.sqrt (b : ℝ) := by rw [← mul_assoc, h1]
          _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (b : ℝ) :=
              mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM83) (Real.sqrt_nonneg _)
      have hg := gGen_pos_of_endpoints (by linarith) (by norm_num) (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith)
        (Real.sqrt_pos.mpr (by positivity)) hxlo hx_hi (row2_lo_pos hbR) (row2_hi_pos hbR)
      have hlt := gGen_imp_nat_ineq hb hN_pos hbig (by norm_num) (by norm_num) hM83 hcr32
        (hwheel N.sqrt hsqrt30) hprim0 hg
      exact not_lt_of_ge hupper_nat (by simpa only [← hk_def] using hlt)
    · by_cases hb600 : 600 ≤ b
      · -- Row 3: 600 ≤ b < 6000
        by_cases hN4 : N + 1 ≤ 4 * b
        · obtain ⟨p, hp, hcp, hpd⟩ := ladder_hit ladderL1_ok ladderL1_prime
            (by intro q hq; simp [ladderL1] at hq; omega)
            (by intro q hq; simp [ladderL1] at hq; omega)
            hb hc (by omega) hN4 hlen1
          exact hhit_contra p hp hcp hpd
        · have hbR : (600 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb600
          have hNge : 4 * b ≤ N := by omega
          have hsqrt30 : 30 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
          have hM4 : (4 : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
          have hxlo : Real.sqrt (4 / (b : ℝ)) ≤ Real.sqrt (N : ℝ) / (b : ℝ) := by
            rw [Real.sqrt_div (by norm_num), div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by linarith)]
            calc Real.sqrt 4 * (b : ℝ)
                = Real.sqrt (4 * (b : ℝ)) * Real.sqrt (b : ℝ) := by
                  rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt (by linarith)]
              _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (b : ℝ) :=
                  mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM4) (Real.sqrt_nonneg _)
          have hg := gGen_pos_of_endpoints (by linarith) (by norm_num) (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith)
            (Real.sqrt_pos.mpr (by positivity)) hxlo hx_hi (row3_lo_pos hbR) (row3_hi_pos hbR)
          have hlt := gGen_imp_nat_ineq hb hN_pos hbig (by norm_num) (by norm_num) hM83 hcr32
            (hwheel N.sqrt hsqrt30) hprim0 hg
          exact not_lt_of_ge hupper_nat (by simpa only [← hk_def] using hlt)
      · by_cases hb250 : 250 ≤ b
        · -- Row 4: 250 ≤ b < 600
          by_cases hN5 : N + 1 ≤ 5 * b
          · obtain ⟨p, hp, hcp, hpd⟩ := ladder_hit ladderL2_ok ladderL2_prime
              (by intro q hq; simp [ladderL2] at hq; omega)
              (by intro q hq; simp [ladderL2] at hq; omega)
              hb hc (by omega) hN5 hlen1
            exact hhit_contra p hp hcp hpd
          · have hbR : (250 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb250
            have hNge : 5 * b ≤ N := by omega
            have hM5 : (5 : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
            have h2c85 : (8 / 5 : ℝ) * (N : ℝ) ≤ 2 * (c : ℝ) := by
              have : 4 * N ≤ 5 * c := by omega
              have : (4 : ℝ) * (N : ℝ) ≤ 5 * (c : ℝ) := by exact_mod_cast this
              linarith
            have hxlo : Real.sqrt (5 / (b : ℝ)) ≤ Real.sqrt (N : ℝ) / (b : ℝ) := by
              rw [Real.sqrt_div (by norm_num), div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by linarith)]
              calc Real.sqrt 5 * (b : ℝ)
                  = Real.sqrt (5 * (b : ℝ)) * Real.sqrt (b : ℝ) := by
                    rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt (by linarith)]
                _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (b : ℝ) :=
                    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM5) (Real.sqrt_nonneg _)
            have hg := gGen_pos_of_endpoints (by linarith) (by norm_num) (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith)
              (Real.sqrt_pos.mpr (by positivity)) hxlo hx_hi (row4_lo_pos hbR) (row4_hi_pos hbR)
            have hlt := gGen_imp_nat_ineq hb hN_pos hbig (by norm_num) (by norm_num) hM83 h2c85
              (hpc_sm N.sqrt (by omega)) hprim0 hg
            exact not_lt_of_ge hupper_nat (by simpa only [← hk_def] using hlt)
        · -- Row 5: 50 ≤ b < 250
          by_cases hN7 : N + 1 ≤ 7 * b
          · obtain ⟨p, hp, hcp, hpd⟩ := ladder_hit ladderL3_ok ladderL3_prime
              (by intro q hq; simp [ladderL3] at hq; omega)
              (by intro q hq; simp [ladderL3] at hq; omega)
              hb hc (by omega) hN7 hlen1
            exact hhit_contra p hp hcp hpd
          · have hbR : (50 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
            have hNge : 7 * b ≤ N := by omega
            have hM7 : (7 : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
            have h2c127 : (12 / 7 : ℝ) * (N : ℝ) ≤ 2 * (c : ℝ) := by
              have : 6 * N ≤ 7 * c := by omega
              have : (6 : ℝ) * (N : ℝ) ≤ 7 * (c : ℝ) := by exact_mod_cast this
              linarith
            have hsqrt14 : 14 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
            have hsqrt250 : N.sqrt ≤ 250 := by omega
            have hprim1 : (1 : ℝ) * Real.log 2 * (Real.sqrt (N : ℝ) - 3) ≤
                Real.log (primorial N.sqrt : ℝ) := by
              have hlt_sq : (N : ℝ) < ((N.sqrt : ℝ) + 1) ^ 2 := by
                have := Nat.lt_succ_sqrt N
                exact_mod_cast (by nlinarith : N < (N.sqrt + 1) ^ 2)
              have hsr_lt : Real.sqrt (N : ℝ) < (N.sqrt : ℝ) + 1 := by
                calc Real.sqrt (N : ℝ) < Real.sqrt (((N.sqrt : ℝ) + 1) ^ 2) :=
                      Real.sqrt_lt_sqrt (by positivity) hlt_sq
                  _ = (N.sqrt : ℝ) + 1 := Real.sqrt_sq (by positivity)
              have hpr := prim_ge_two_pow hsqrt14 hsqrt250
              have hlog_pr : ((N.sqrt - 2 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (primorial N.sqrt : ℝ) := by
                rw [← Real.log_pow]
                apply Real.log_le_log (by positivity)
                exact_mod_cast hpr
              have hcast : ((N.sqrt - 2 : ℕ) : ℝ) = (N.sqrt : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega : 2 ≤ N.sqrt)]; push_cast; rfl
              rw [hcast] at hlog_pr
              have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
              nlinarith
            have hxlo : Real.sqrt (7 / (b : ℝ)) ≤ Real.sqrt (N : ℝ) / (b : ℝ) := by
              rw [Real.sqrt_div (by norm_num), div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) (by linarith)]
              calc Real.sqrt 7 * (b : ℝ)
                  = Real.sqrt (7 * (b : ℝ)) * Real.sqrt (b : ℝ) := by
                    rw [Real.sqrt_mul (by norm_num), mul_assoc, Real.mul_self_sqrt (by linarith)]
                _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (b : ℝ) :=
                    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM7) (Real.sqrt_nonneg _)
            have hglo : 0 < gGen (b : ℝ) (12 / 7) 3 1 3 (Real.sqrt (7 / (b : ℝ))) := by
              by_cases hb60 : b ≤ 60
              · exact row5_lo_pos_50 hbR (by exact_mod_cast hb60)
              · by_cases hb80 : b ≤ 80
                · exact row5_lo_pos_60 (by exact_mod_cast (by omega : 60 ≤ b)) (by exact_mod_cast hb80)
                · exact row5_lo_pos_80 (by exact_mod_cast (by omega : 80 ≤ b))
            have hg := gGen_pos_of_endpoints (by linarith) (by norm_num) (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith)
              (Real.sqrt_pos.mpr (by positivity)) hxlo hx_hi hglo (row5_hi_pos hbR)
            have hlt := gGen_imp_nat_ineq hb hN_pos hbig (by norm_num) (by norm_num) hM83 h2c127
              (hpc_sm N.sqrt (by omega)) hprim1 hg
            exact not_lt_of_ge hupper_nat (by simpa only [← hk_def] using hlt)

end E288Long

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R2_H2_R1.H1 := E288Long.main_h1
