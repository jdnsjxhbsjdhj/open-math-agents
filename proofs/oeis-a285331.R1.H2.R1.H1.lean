import OMAReductions.R_oeis_a285331_R1_H2_R1
import Mathlib

open OMA.S_oeis_a285331 OMA.R_oeis_a285331_R1

private lemma nth_p (k p : ℕ) (hp : p.Prime) (hc : Nat.count Nat.Prime p = k) :
    Nat.nth Nat.Prime k = p := by
  rw [← hc]
  exact Nat.nth_count hp

private lemma np0 : Nat.nth Nat.Prime 0 = 2 := nth_p 0 2 (by decide) (by decide)
private lemma np1 : Nat.nth Nat.Prime 1 = 3 := nth_p 1 3 (by decide) (by decide)
private lemma np2 : Nat.nth Nat.Prime 2 = 5 := nth_p 2 5 (by decide) (by decide)
private lemma np3 : Nat.nth Nat.Prime 3 = 7 := nth_p 3 7 (by decide) (by decide)
private lemma np4 : Nat.nth Nat.Prime 4 = 11 := nth_p 4 11 (by decide) (by decide)
private lemma np5 : Nat.nth Nat.Prime 5 = 13 := nth_p 5 13 (by decide) (by decide)
private lemma np6 : Nat.nth Nat.Prime 6 = 17 := nth_p 6 17 (by decide) (by decide)
private lemma np7 : Nat.nth Nat.Prime 7 = 19 := nth_p 7 19 (by decide) (by decide)
private lemma np8 : Nat.nth Nat.Prime 8 = 23 := nth_p 8 23 (by decide) (by decide)
private lemma np9 : Nat.nth Nat.Prime 9 = 29 := nth_p 9 29 (by decide) (by decide)
private lemma np10 : Nat.nth Nat.Prime 10 = 31 := nth_p 10 31 (by decide) (by decide)

private lemma pf_two_three {n : ℕ} (hn : n ≠ 0) (h2 : 2 ∣ n) (h3 : 3 ∣ n)
    (honly : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3) :
    n.primeFactors = ({2, 3} : Finset ℕ) := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hpd, _⟩
    exact honly p hp hpd
  · rintro (rfl | rfl)
    · exact ⟨Nat.prime_two, h2, hn⟩
    · exact ⟨Nat.prime_three, h3, hn⟩

private lemma pf_6 : (6 : ℕ).primeFactors = {2, 3} := by
  refine pf_two_three (by decide) (by decide) (by decide) (fun p hp hpd => ?_)
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hpd
  have := hp.two_le
  interval_cases p <;> simp_all +decide

private lemma pf_12 : (12 : ℕ).primeFactors = {2, 3} := by
  refine pf_two_three (by decide) (by decide) (by decide) (fun p hp hpd => ?_)
  have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hpd
  have := hp.two_le
  interval_cases p <;> simp_all +decide

private lemma pf_18 : (18 : ℕ).primeFactors = {2, 3} := by
  refine pf_two_three (by decide) (by decide) (by decide) (fun p hp hpd => ?_)
  have hle : p ≤ 18 := Nat.le_of_dvd (by decide) hpd
  have := hp.two_le
  interval_cases p <;> simp_all +decide

private lemma A065642_6 : A065642 6 = 12 := by
  obtain ⟨hgt, hfac, hle⟩ := successor_spec (by decide : 1 < 6)
  apply le_antisymm (hle 12 (by decide) (pf_12.trans pf_6.symm))
  have h2 : 2 ∣ A065642 6 := (Nat.mem_primeFactors.mp (by rw [hfac, pf_6]; simp)).2.1
  have h3 : 3 ∣ A065642 6 := (Nat.mem_primeFactors.mp (by rw [hfac, pf_6]; simp)).2.1
  omega

private lemma A065642_12 : A065642 12 = 18 := by
  obtain ⟨hgt, hfac, hle⟩ := successor_spec (by decide : 1 < 12)
  apply le_antisymm (hle 18 (by decide) (pf_18.trans pf_12.symm))
  have h2 : 2 ∣ A065642 12 := (Nat.mem_primeFactors.mp (by rw [hfac, pf_12]; simp)).2.1
  have h3 : 3 ∣ A065642 12 := (Nat.mem_primeFactors.mp (by rw [hfac, pf_12]; simp)).2.1
  omega

private lemma A065642_two_pow {k : ℕ} (hk : 1 ≤ k) : A065642 (2 ^ k) = 2 ^ (k + 1) := by
  have hn : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨hgt, hfac, hle⟩ := successor_spec hn
  have hpf2 : (2 ^ k).primeFactors = {2} :=
    (Nat.primeFactors_pow 2 (by omega : k ≠ 0)).trans (Nat.Prime.primeFactors Nat.prime_two)
  have hpf2' : (2 ^ (k + 1)).primeFactors = (2 ^ k).primeFactors := by
    rw [hpf2]
    exact (Nat.primeFactors_pow 2 (by omega : k + 1 ≠ 0)).trans (Nat.Prime.primeFactors Nat.prime_two)
  apply le_antisymm (hle (2 ^ (k + 1)) (by rw [pow_succ]; omega) hpf2')
  have hne0 : A065642 (2 ^ k) ≠ 0 := by omega
  have huniq : ∀ p : ℕ, p.Prime → p ∣ A065642 (2 ^ k) → p = 2 := by
    intro p hp hpd
    have hmem : p ∈ (A065642 (2 ^ k)).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hne0⟩
    rw [hfac, hpf2] at hmem
    exact Finset.mem_singleton.mp hmem
  have hshape := Nat.eq_prime_pow_of_unique_prime_dvd hne0 (fun {p} hp hpd => huniq p hp hpd)
  set j := (A065642 (2 ^ k)).primeFactorsList.length
  have hkj : k + 1 ≤ j := by
    by_contra! hlt
    have : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  calc
    2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hkj
    _ = A065642 (2 ^ k) := hshape.symm

private lemma spine_pow : ∀ k : ℕ, 1 ≤ k → A285332 (2 ^ k - 1) = 2 ^ k
  | 0, hk => by omega
  | 1, _ => by change A285332 1 = 2; rw [A285332]
  | k + 2, _ => by
      have hge : 2 ≤ 2 ^ (k + 2) - 1 := by
        have : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [tree_rec hge]
      have hdiv : (2 ^ (k + 2) - 1) / 2 = 2 ^ (k + 1) - 1 := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      have hmod : (2 ^ (k + 2) - 1) % 2 ≠ 0 := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
      rw [if_neg hmod, hdiv, spine_pow (k + 1) (by omega), A065642_two_pow (by omega)]

private lemma reach_prime_pow {k p : ℕ} (hk : 1 ≤ k)
    (hb : ((2 ^ k).bitIndices.map (Nat.nth Nat.Prime)).prod = p) :
    p ∈ Set.range A285332 := by
  refine ⟨2 * (2 ^ k - 1), ?_⟩
  have h1 : 1 ≤ 2 ^ k - 1 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  rw [tree_rec (by omega), if_pos (by omega), show 2 * (2 ^ k - 1) / 2 = 2 ^ k - 1 by omega,
    spine_pow k hk]
  exact hb

private lemma eval_A019565_2 : A019565 2 = 3 := by
  unfold A019565; rw [show (2 : ℕ).bitIndices = [1] by decide, List.map_singleton, List.prod_singleton]; exact np1
private lemma eval_A019565_3 : A019565 3 = 6 := by
  unfold A019565; rw [show (3 : ℕ).bitIndices = [0, 1] by decide]; rw [List.map_cons, List.map_singleton, np0, np1]; rfl
private lemma eval_A019565_4 : A019565 4 = 5 := by
  unfold A019565; rw [show (4 : ℕ).bitIndices = [2] by decide, List.map_singleton, List.prod_singleton]; exact np2
private lemma eval_A019565_5 : A019565 5 = 10 := by
  unfold A019565; rw [show (5 : ℕ).bitIndices = [0, 2] by decide]; rw [List.map_cons, List.map_singleton, np0, np2]; rfl
private lemma eval_A019565_6 : A019565 6 = 15 := by
  unfold A019565; rw [show (6 : ℕ).bitIndices = [1, 2] by decide]; rw [List.map_cons, List.map_singleton, np1, np2]; rfl
private lemma eval_A019565_7 : A019565 7 = 30 := by
  unfold A019565; rw [show (7 : ℕ).bitIndices = [0, 1, 2] by decide]
  rw [List.map_cons, List.map_cons, List.map_singleton, np0, np1, np2]; rfl
private lemma eval_A019565_9 : A019565 9 = 14 := by
  unfold A019565; rw [show (9 : ℕ).bitIndices = [0, 3] by decide]; rw [List.map_cons, List.map_singleton, np0, np3]; rfl
private lemma eval_A019565_10 : A019565 10 = 21 := by
  unfold A019565; rw [show (10 : ℕ).bitIndices = [1, 3] by decide]; rw [List.map_cons, List.map_singleton, np1, np3]; rfl
private lemma eval_A019565_17 : A019565 17 = 22 := by
  unfold A019565; rw [show (17 : ℕ).bitIndices = [0, 4] by decide]; rw [List.map_cons, List.map_singleton, np0, np4]; rfl
private lemma eval_A019565_18 : A019565 18 = 33 := by
  unfold A019565; rw [show (18 : ℕ).bitIndices = [1, 4] by decide]; rw [List.map_cons, List.map_singleton, np1, np4]; rfl
private lemma eval_A019565_33 : A019565 33 = 26 := by
  unfold A019565; rw [show (33 : ℕ).bitIndices = [0, 5] by decide]; rw [List.map_cons, List.map_singleton, np0, np5]; rfl

private lemma reach_26 : 26 ∈ Set.range A285332 := by
  have h2 : A285332 2 = 3 := by
    rw [tree_rec (by decide), if_pos (by decide), show 2 / 2 = 1 by decide,
      show A285332 1 = 2 by rw [A285332]]
    exact eval_A019565_2
  have h4 : A285332 4 = 6 := by
    rw [tree_rec (by decide), if_pos (by decide), show 4 / 2 = 2 by decide, h2]; exact eval_A019565_3
  have h9 : A285332 9 = 12 := by
    rw [tree_rec (by decide), if_neg (by decide), show 9 / 2 = 4 by decide, h4]; exact A065642_6
  have h19 : A285332 19 = 18 := by
    rw [tree_rec (by decide), if_neg (by decide), show 19 / 2 = 9 by decide, h9]; exact A065642_12
  have h38 : A285332 38 = 33 := by
    rw [tree_rec (by decide), if_pos (by decide), show 38 / 2 = 19 by decide, h19]; exact eval_A019565_18
  refine ⟨76, ?_⟩
  rw [tree_rec (by decide), if_pos (by decide), show 76 / 2 = 38 by decide, h38]; exact eval_A019565_33

theorem OMA.solution : OMA.R_oeis_a285331_R1_H2_R1.H1 := by
  intro m hmlo hmhi hsf horph
  have not_sqf (d : ℕ) (hd : d * d ∣ m) (hd1 : 1 < d) : False := by
    have := Nat.isUnit_iff.mp (hsf d hd)
    omega
  interval_cases m
  · exact False.elim (horph ⟨2, by decide, by decide, eval_A019565_2⟩)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact False.elim (horph ⟨4, by decide, by decide, eval_A019565_4⟩)
  · exact False.elim (horph ⟨3, by decide, by decide, eval_A019565_3⟩)
  · exact reach_prime_pow (k := 3) (by decide) (by
      rw [show (2 ^ 3 : ℕ).bitIndices = [3] by decide, List.map_singleton, List.prod_singleton]; exact np3)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact False.elim (not_sqf 3 (by decide) (by decide))
  · exact False.elim (horph ⟨5, by decide, by decide, eval_A019565_5⟩)
  · exact reach_prime_pow (k := 4) (by decide) (by
      rw [show (2 ^ 4 : ℕ).bitIndices = [4] by decide, List.map_singleton, List.prod_singleton]; exact np4)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact reach_prime_pow (k := 5) (by decide) (by
      rw [show (2 ^ 5 : ℕ).bitIndices = [5] by decide, List.map_singleton, List.prod_singleton]; exact np5)
  · exact False.elim (horph ⟨9, by decide, by decide, eval_A019565_9⟩)
  · exact False.elim (horph ⟨6, by decide, by decide, eval_A019565_6⟩)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact reach_prime_pow (k := 6) (by decide) (by
      rw [show (2 ^ 6 : ℕ).bitIndices = [6] by decide, List.map_singleton, List.prod_singleton]; exact np6)
  · exact False.elim (not_sqf 3 (by decide) (by decide))
  · exact reach_prime_pow (k := 7) (by decide) (by
      rw [show (2 ^ 7 : ℕ).bitIndices = [7] by decide, List.map_singleton, List.prod_singleton]; exact np7)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact False.elim (horph ⟨10, by decide, by decide, eval_A019565_10⟩)
  · exact False.elim (horph ⟨17, by decide, by decide, eval_A019565_17⟩)
  · exact reach_prime_pow (k := 8) (by decide) (by
      rw [show (2 ^ 8 : ℕ).bitIndices = [8] by decide, List.map_singleton, List.prod_singleton]; exact np8)
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact False.elim (not_sqf 5 (by decide) (by decide))
  · exact reach_26
  · exact False.elim (not_sqf 3 (by decide) (by decide))
  · exact False.elim (not_sqf 2 (by decide) (by decide))
  · exact reach_prime_pow (k := 9) (by decide) (by
      rw [show (2 ^ 9 : ℕ).bitIndices = [9] by decide, List.map_singleton, List.prod_singleton]; exact np9)
  · exact False.elim (horph ⟨7, by decide, by decide, eval_A019565_7⟩)
  · exact reach_prime_pow (k := 10) (by decide) (by
      rw [show (2 ^ 10 : ℕ).bitIndices = [10] by decide, List.map_singleton, List.prod_singleton]; exact np10)
