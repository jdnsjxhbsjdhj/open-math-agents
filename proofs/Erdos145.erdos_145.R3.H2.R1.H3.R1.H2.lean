import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1
import Mathlib

/-!
Elementary cube-root emptiness bound for smoothly-covered non-squarefree intervals.

For any interval (v, v + H] with H >= 64 and H^3 >= 256 * (2 * floor x + 5):
- Primes p <= H / 4 cover at most 3 * H / 4 integers via an elementary prime-square
  sum bound (1/4 + 1/9 + 1/25 + 1/6 = 511/900) and pi(P) <= P/2 + 1.
- Primes p > H / 4 yield quotients q = (v + j) / p^2 < (H + 4) / 16, and each q
  occurs at most twice in an interval of length H because q * ((p + 2)^2 - p^2) > H.
Together these cover strictly fewer than H integers, forcing smoothBad = empty.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H2

open Filter Finset Classical
open scoped Topology BigOperators

/-- Number of integers in Icc 1 L whose shift by v is divisible by d > 0 is at most L / d + 1. -/
lemma card_filter_dvd_add_le (v L d : ℕ) (_hd : 0 < d) :
    ((Icc 1 L).filter (fun j => d ∣ v + j)).card ≤ L / d + 1 := by
  set S := (Icc 1 L).filter (fun j => d ∣ v + j)
  by_cases hne : S.Nonempty
  · let j0 := S.min' hne
    have hj0_mem : j0 ∈ S := min'_mem S hne
    have hj0_dvd : d ∣ v + j0 := (mem_filter.mp hj0_mem).2
    have hcard : S.card ≤ (range (L / d + 1)).card := by
      refine card_le_card_of_injOn (fun j => (j - j0) / d) ?_ ?_
      · intro j hj
        have hj_le : j ≤ L := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hsub : j - j0 ≤ L := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have hj1_dvd : d ∣ v + j1 := (mem_filter.mp hj1).2
        have hj2_dvd : d ∣ v + j2 := (mem_filter.mp hj2).2
        have hle1 : j0 ≤ j1 := min'_le S j1 hj1
        have hle2 : j0 ≤ j2 := min'_le S j2 hj2
        have hd1 : d ∣ j1 - j0 := by
          have hsub : (v + j1) - (v + j0) = j1 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj1_dvd hj0_dvd
        have hd2 : d ∣ j2 - j0 := by
          have hsub : (v + j2) - (v + j0) = j2 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj2_dvd hj0_dvd
        have h1 : j1 - j0 = d * ((j1 - j0) / d) := (Nat.mul_div_cancel' hd1).symm
        have h2 : j2 - j0 = d * ((j2 - j0) / d) := (Nat.mul_div_cancel' hd2).symm
        have hdiff : j1 - j0 = j2 - j0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Elementary bound pi(P) <= P / 2 + 1 using that 2 is the only even prime. -/
lemma card_primes_Icc_le (P : ℕ) :
    ((Icc 2 P).filter Nat.Prime).card ≤ P / 2 + 1 := by
  set S := (Icc 2 P).filter Nat.Prime
  have hsplit : S.card = (S.filter (fun p => p = 2)).card + (S.filter (fun p => p ≠ 2)).card :=
    (card_filter_add_card_filter_not (s := S) (p := fun p => p = 2)).symm
  have htwo : (S.filter (fun p => p = 2)).card ≤ 1 := by
    refine (card_le_card (s := S.filter (fun p => p = 2)) (t := {2}) ?_).trans (by simp)
    intro p hp
    exact mem_singleton.mpr (mem_filter.mp hp).2
  have hodd : (S.filter (fun p => p ≠ 2)).card ≤ P / 2 := by
    have hcard : (S.filter (fun p => p ≠ 2)).card ≤ (range (P / 2)).card := by
      refine card_le_card_of_injOn (fun p => (p - 3) / 2) ?_ ?_
      · intro p hp
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hp2 : p ≠ 2 := (mem_filter.mp hp).2
        have hp_le : p ≤ P := (mem_Icc.mp (mem_filter.mp hpS).1).2
        have hprime : p.Prime := (mem_filter.mp hpS).2
        have hodd_p : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hp2
        have hp3 : 3 ≤ p := by have := hprime.two_le; omega
        exact mem_range.mpr (by dsimp only; omega)
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have hp1_prime : p1.Prime := (mem_filter.mp (mem_filter.mp hp1).1).2
        have hp2_prime : p2.Prime := (mem_filter.mp (mem_filter.mp hp2).1).2
        have hp1_ne : p1 ≠ 2 := (mem_filter.mp hp1).2
        have hp2_ne : p2 ≠ 2 := (mem_filter.mp hp2).2
        have hodd1 : p1 % 2 = 1 := hp1_prime.eq_two_or_odd.resolve_left hp1_ne
        have hodd2 : p2 % 2 = 1 := hp2_prime.eq_two_or_odd.resolve_left hp2_ne
        have hp1_3 : 3 ≤ p1 := by have := hp1_prime.two_le; omega
        have hp2_3 : 3 ≤ p2 := by have := hp2_prime.two_le; omega
        omega
    simpa [card_range] using hcard
  omega

/-- Telescoping bound on the tail of the inverse square series from 7 to P. -/
lemma sum_inv_sq_Icc_seven_le (P : ℕ) :
    ∑ n ∈ Icc 7 P, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / 6 := by
  have htel : ∀ M : ℕ, 6 ≤ M →
      ∑ n ∈ Icc 7 M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) = 1 / 6 - 1 / (M : ℚ) := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : 6 ≤ k
      · have hIcc : Icc 7 (k + 1) = insert (k + 1) (Icc 7 k) := by
          ext n
          simp only [mem_Icc, mem_insert]
          omega
        have hnot : k + 1 ∉ Icc 7 k := by simp
        rw [hIcc, sum_insert hnot, ih hk]
        push_cast
        ring
      · have hk6 : k = 5 := by omega
        subst hk6
        simp
  by_cases hP : 6 ≤ P
  · calc
      ∑ n ∈ Icc 7 P, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc 7 P, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) := by
            refine sum_le_sum fun n hn => ?_
            have hn7 : 7 ≤ n := (mem_Icc.mp hn).1
            have hn_q : (7 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn7
            have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (n : ℚ) := by linarith
            rw [div_sub_div _ _ h1.ne' h2.ne']
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ = 1 / 6 - 1 / (P : ℚ) := htel P hP
      _ ≤ 1 / 6 := by
            have : (0 : ℚ) ≤ 1 / (P : ℚ) := by positivity
            linarith
  · have hemp : Icc 7 P = ∅ := by
      ext n
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    norm_num

/-- Sum of 1/p^2 over primes up to P is at most 511/900. -/
lemma sum_prime_inv_sq_le (P : ℕ) :
    ∑ p ∈ (Icc 2 P).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 511 / 900 := by
  let S := (Icc 2 P).filter Nat.Prime
  have hsub : S ⊆ ({2, 3, 5} : Finset ℕ) ∪ Icc 7 P := by
    intro p hp
    have hp_icc : 2 ≤ p ∧ p ≤ P := mem_Icc.mp (mem_filter.mp hp).1
    have hprime : p.Prime := (mem_filter.mp hp).2
    rw [mem_union, mem_insert, mem_insert, mem_singleton, mem_Icc]
    by_cases h7 : 7 ≤ p
    · exact Or.inr ⟨h7, hp_icc.2⟩
    · left
      have hp_lt : p < 7 := Nat.lt_of_not_le h7
      have hp_ge : 2 ≤ p := hp_icc.1
      interval_cases p
      · left; rfl
      · right; left; rfl
      · exact absurd hprime (by decide)
      · right; right; rfl
      · exact absurd hprime (by decide)
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) (Icc 7 P) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_insert, mem_singleton] at ha
    have := (mem_Icc.mp hb).1
    omega
  calc
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ ({2, 3, 5} : Finset ℕ) ∪ Icc 7 P, (1 : ℚ) / (p : ℚ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ p ∈ ({2, 3, 5} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2) +
          ∑ n ∈ Icc 7 P, (1 : ℚ) / (n : ℚ) ^ 2 := sum_union hdisj
    _ ≤ (1 / 4 + 1 / 9 + 1 / 25) + 1 / 6 := by
          have hsmall : ∑ p ∈ ({2, 3, 5} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 =
              1 / 4 + 1 / 9 + 1 / 25 := by norm_num
          linarith [hsmall, sum_inv_sq_Icc_seven_le P]
    _ = 511 / 900 := by norm_num

/-- Primes p <= L / 4 cover at most 3 * L / 4 integers in (v, v + L] for L >= 20. -/
lemma small_prime_square_cover_bound (v L : ℕ) (hL : 20 ≤ L) :
    4 * ((Icc 1 L).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ L / 4 ∧ p ^ 2 ∣ v + j)).card ≤
      3 * L := by
  let P := L / 4
  let PrimesP := (Icc 2 P).filter Nat.Prime
  let covered := (Icc 1 L).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P ∧ p ^ 2 ∣ v + j)
  have hsub : covered ⊆ PrimesP.biUnion (fun p => (Icc 1 L).filter (fun j => p ^ 2 ∣ v + j)) := by
    intro j hj
    obtain ⟨hj_icc, p, hp, hpP, hdvd⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpP⟩, hp⟩,
      mem_filter.mpr ⟨hj_icc, hdvd⟩⟩
  have hcard_nat : covered.card ≤ (∑ p ∈ PrimesP, L / p ^ 2) + PrimesP.card := by
    calc
      covered.card
          ≤ (PrimesP.biUnion (fun p => (Icc 1 L).filter (fun j => p ^ 2 ∣ v + j))).card :=
            card_le_card hsub
      _ ≤ ∑ p ∈ PrimesP, ((Icc 1 L).filter (fun j => p ^ 2 ∣ v + j)).card := card_biUnion_le
      _ ≤ ∑ p ∈ PrimesP, (L / p ^ 2 + 1) := by
            refine sum_le_sum fun p hp => ?_
            have hp_prime : p.Prime := (mem_filter.mp hp).2
            exact card_filter_dvd_add_le v L (p ^ 2) (pow_pos hp_prime.pos 2)
      _ = (∑ p ∈ PrimesP, L / p ^ 2) + PrimesP.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hpi : PrimesP.card ≤ P / 2 + 1 := card_primes_Icc_le P
  have hP8 : 8 * (P / 2) ≤ L := by omega
  have hq : (covered.card : ℚ) ≤ (3 : ℚ) / 4 * (L : ℚ) := by
    have h1 : (covered.card : ℚ) ≤
        (∑ p ∈ PrimesP, ((L / p ^ 2 : ℕ) : ℚ)) + (PrimesP.card : ℚ) := by
      exact_mod_cast hcard_nat
    have h2 : ∑ p ∈ PrimesP, ((L / p ^ 2 : ℕ) : ℚ) ≤
        (L : ℚ) * ∑ p ∈ PrimesP, (1 : ℚ) / (p : ℚ) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      calc
        ((L / p ^ 2 : ℕ) : ℚ) ≤ (L : ℚ) / ((p ^ 2 : ℕ) : ℚ) := Nat.cast_div_le
        _ = (L : ℚ) * (1 / (p : ℚ) ^ 2) := by push_cast; ring
    have h3 : (PrimesP.card : ℚ) ≤ ((P / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast hpi
    have h4 : ((P / 2 : ℕ) : ℚ) ≤ (L : ℚ) / 8 := by
      have : (8 : ℚ) * ((P / 2 : ℕ) : ℚ) ≤ (L : ℚ) := by exact_mod_cast hP8
      linarith
    have h5 : (L : ℚ) * ∑ p ∈ PrimesP, (1 : ℚ) / (p : ℚ) ^ 2 ≤ (L : ℚ) * (511 / 900) :=
      mul_le_mul_of_nonneg_left (sum_prime_inv_sq_le P) (by positivity)
    have hL_q : (20 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
    linarith
  have hq4 : (4 * covered.card : ℚ) ≤ (3 * L : ℚ) := by linarith
  exact_mod_cast hq4

/-- No v < N can have every j in Ioo 0 (H + 1) covered by a prime square when H >= 64 and 256*N <= H^3. -/
lemma not_all_prime_sq_covered (N H v : ℕ) (h64 : 64 ≤ H) (hcube : 256 * N ≤ H ^ 3)
    (hv_lt : v < N)
    (hv_all : ∀ j ∈ Icc 1 H, ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j) : False := by
  let smallPred : ℕ → Prop := fun j => ∃ p : ℕ, p.Prime ∧ p ≤ H / 4 ∧ p ^ 2 ∣ v + j
  set A_small := (Icc 1 H).filter smallPred
  set A_large := (Icc 1 H).filter (fun j => ¬ smallPred j)
  have hsplit : A_small.card + A_large.card = H := by
    have h := card_filter_add_card_filter_not (s := Icc 1 H) (p := smallPred)
    simpa [A_small, A_large, Nat.card_Icc] using h
  have hsmall_bound : 4 * A_small.card ≤ 3 * H :=
    small_prime_square_cover_bound v H (by omega)
  have hlarge_ex : ∀ j ∈ A_large, ∃ p : ℕ, p.Prime ∧ H / 4 < p ∧ p ^ 2 ∣ v + j := by
    intro j hj
    have hj_icc : j ∈ Icc 1 H := (mem_filter.mp hj).1
    have hj_not : ¬ smallPred j := (mem_filter.mp hj).2
    obtain ⟨p, hp, hdvd⟩ := hv_all j hj_icc
    refine ⟨p, hp, ?_, hdvd⟩
    by_contra hle
    exact hj_not ⟨p, hp, Nat.le_of_not_lt hle, hdvd⟩
  let pOf : ℕ → ℕ := fun j =>
    if h : j ∈ A_large then Classical.choose (hlarge_ex j h) else 0
  let qOf : ℕ → ℕ := fun j => (v + j) / (pOf j) ^ 2
  have hpOf_spec : ∀ j ∈ A_large, (pOf j).Prime ∧ H / 4 < pOf j ∧ (pOf j) ^ 2 ∣ v + j := by
    intro j hj
    simp only [pOf, dif_pos hj]
    exact Classical.choose_spec (hlarge_ex j hj)
  have hqOf_mul : ∀ j ∈ A_large, (pOf j) ^ 2 * qOf j = v + j := by
    intro j hj
    exact Nat.mul_div_cancel' (hpOf_spec j hj).2.2
  have hqOf_mem : ∀ j ∈ A_large, qOf j ∈ Icc 1 ((H + 3) / 16) := by
    intro j hj
    have hspec := hpOf_spec j hj
    have hmul := hqOf_mul j hj
    have hj_icc : 1 ≤ j ∧ j ≤ H := mem_Icc.mp (mem_filter.mp hj).1
    have hq_pos : 1 ≤ qOf j := by
      by_contra h0
      have hq0 : qOf j = 0 := by omega
      rw [hq0, mul_zero] at hmul
      omega
    have h4p : H < 4 * pOf j := by omega
    have h16p2 : H ^ 2 < 16 * (pOf j) ^ 2 := by nlinarith only [h4p]
    have hvj_lt : v + j < N + H := by omega
    have h256H : 256 * H ≤ 4 * H ^ 2 := by nlinarith only [h64]
    have h16q_H2 : 16 * qOf j * H ^ 2 < (H + 4) * H ^ 2 := by
      calc
        16 * qOf j * H ^ 2 = (16 * qOf j) * H ^ 2 := by ring
        _ < (16 * qOf j) * (16 * (pOf j) ^ 2) := by nlinarith only [h16p2, hq_pos]
        _ = 256 * ((pOf j) ^ 2 * qOf j) := by ring
        _ = 256 * (v + j) := by rw [hmul]
        _ < 256 * (N + H) := by omega
        _ = 256 * N + 256 * H := by ring
        _ ≤ H ^ 3 + 4 * H ^ 2 := by omega
        _ = (H + 4) * H ^ 2 := by ring
    have h16q : 16 * qOf j < H + 4 :=
      lt_of_mul_lt_mul_right h16q_H2 (Nat.zero_le _)
    exact mem_Icc.mpr ⟨hq_pos, by omega⟩
  have hfiber : ∀ q ∈ Icc 1 ((H + 3) / 16), (A_large.filter (fun j => qOf j = q)).card ≤ 2 := by
    intro q hq
    set F := A_large.filter (fun j => qOf j = q)
    by_contra hgt
    have h3 : 3 ≤ F.card := by omega
    have hne : F.Nonempty := card_pos.mp (by omega)
    let jmin := F.min' hne
    let jmax := F.max' hne
    have hjmin_F : jmin ∈ F := min'_mem F hne
    have hjmax_F : jmax ∈ F := max'_mem F hne
    have hne_erase : ((F.erase jmin).erase jmax).Nonempty := by
      rw [← card_pos]
      have h1 : (F.erase jmin).card = F.card - 1 := card_erase_of_mem hjmin_F
      have h2 : (F.erase jmin).card - 1 ≤ ((F.erase jmin).erase jmax).card := pred_card_le_card_erase
      omega
    obtain ⟨jmid, hjmid_er⟩ := hne_erase
    have hjmid_ne_max : jmid ≠ jmax := (mem_erase.mp hjmid_er).1
    have hjmid_er1 : jmid ∈ F.erase jmin := (mem_erase.mp hjmid_er).2
    have hjmid_ne_min : jmid ≠ jmin := (mem_erase.mp hjmid_er1).1
    have hjmid_F : jmid ∈ F := (mem_erase.mp hjmid_er1).2
    have hlt1 : jmin < jmid := lt_of_le_of_ne (min'_le F jmid hjmid_F) hjmid_ne_min.symm
    have hlt2 : jmid < jmax := lt_of_le_of_ne (le_max' F jmid hjmid_F) hjmid_ne_max
    have hjmin_L : jmin ∈ A_large := (mem_filter.mp hjmin_F).1
    have hjmid_L : jmid ∈ A_large := (mem_filter.mp hjmid_F).1
    have hjmax_L : jmax ∈ A_large := (mem_filter.mp hjmax_F).1
    have hqmin : qOf jmin = q := (mem_filter.mp hjmin_F).2
    have hqmid : qOf jmid = q := (mem_filter.mp hjmid_F).2
    have hqmax : qOf jmax = q := (mem_filter.mp hjmax_F).2
    have hm1 : (pOf jmin) ^ 2 * q = v + jmin := by rw [← hqmin]; exact hqOf_mul jmin hjmin_L
    have hm2 : (pOf jmid) ^ 2 * q = v + jmid := by rw [← hqmid]; exact hqOf_mul jmid hjmid_L
    have hm3 : (pOf jmax) ^ 2 * q = v + jmax := by rw [← hqmax]; exact hqOf_mul jmax hjmax_L
    have hqpos : 1 ≤ q := (mem_Icc.mp hq).1
    have hsq1 : (pOf jmin) ^ 2 < (pOf jmid) ^ 2 := by
      have hmul_lt : (pOf jmin) ^ 2 * q < (pOf jmid) ^ 2 * q := by omega
      exact lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    have hsq2 : (pOf jmid) ^ 2 < (pOf jmax) ^ 2 := by
      have hmul_lt : (pOf jmid) ^ 2 * q < (pOf jmax) ^ 2 * q := by omega
      exact lt_of_mul_lt_mul_right hmul_lt (Nat.zero_le _)
    have hp12 : pOf jmin < pOf jmid := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq1
    have hp23 : pOf jmid < pOf jmax := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq2
    have hp13 : pOf jmin + 2 ≤ pOf jmax := by omega
    have hpmin_gt : H < 4 * pOf jmin := by
      have := (hpOf_spec jmin hjmin_L).2.1
      omega
    have hjmin_1 : 1 ≤ jmin := (mem_Icc.mp (mem_filter.mp hjmin_L).1).1
    have hjmax_H : jmax ≤ H := (mem_Icc.mp (mem_filter.mp hjmax_L).1).2
    have hdiff : jmax - jmin < H := by omega
    have hgap : (pOf jmax) ^ 2 * q - (pOf jmin) ^ 2 * q = jmax - jmin := by omega
    have hsq_diff : (pOf jmin) ^ 2 + 4 * pOf jmin + 4 ≤ (pOf jmax) ^ 2 := by
      nlinarith only [hp13]
    have hmul_diff : (pOf jmin) ^ 2 * q + (4 * pOf jmin + 4) * q ≤ (pOf jmax) ^ 2 * q := by
      nlinarith only [hsq_diff]
    have hq_lb : 4 * pOf jmin + 4 ≤ (4 * pOf jmin + 4) * q := by nlinarith only [hqpos]
    omega
  have hlarge_bound : A_large.card ≤ 2 * ((H + 3) / 16) := by
    calc
      A_large.card
          = ∑ q ∈ Icc 1 ((H + 3) / 16), (A_large.filter (fun j => qOf j = q)).card :=
            card_eq_sum_card_fiberwise hqOf_mem
      _ ≤ ∑ _q ∈ Icc 1 ((H + 3) / 16), 2 := sum_le_sum hfiber
      _ = ((H + 3) / 16) * 2 := by rw [sum_const, Nat.card_Icc]; simp
      _ = 2 * ((H + 3) / 16) := by ring
  omega

/-- Filter is empty whenever its predicate fails on every element, independent of DecidablePred. -/
lemma filter_empty_of_forall_not {α : Type*} {s : Finset α} {p : α → Prop}
    {dec : DecidablePred p} (h : ∀ a ∈ s, ¬ p a) : @Finset.filter α p dec s = ∅ := by
  letI : DecidablePred p := dec
  rw [Finset.eq_empty_iff_forall_notMem]
  intro a ha
  obtain ⟨has, hpa⟩ := Finset.mem_filter.mp ha
  exact h a has hpa

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1.H2 := by
  intro m _
  refine Filter.Eventually.of_forall fun x k h64 hcube => ?_
  dsimp only
  refine OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H2.filter_empty_of_forall_not fun v hv_range hv_all => ?_
  refine OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H2.not_all_prime_sq_covered
    (2 * ⌊x⌋₊ + 5) (2 ^ k / 2 - 1) v h64 hcube (Finset.mem_range.mp hv_range) ?_
  intro j hj
  have hj_ioo : j ∈ Finset.Ioo 0 (2 ^ k / 2) := by
    rw [Finset.mem_Ioo]
    rw [Finset.mem_Icc] at hj
    omega
  obtain ⟨p, hp, hdvd, _⟩ := hv_all j hj_ioo
  exact ⟨p, hp, hdvd⟩
