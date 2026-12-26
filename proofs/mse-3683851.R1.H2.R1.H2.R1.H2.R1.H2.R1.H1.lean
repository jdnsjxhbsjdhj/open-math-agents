import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `mse-3683851.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

Smooth count for `20 ≤ k ≤ 23`. For every `k ∈ {20, 21, 22, 23}`, the primes below `k` are
`{2, 3, 5, 7, 11, 13, 17, 19}` (`π(k - 1) = 8`), and `lcm(1, ..., k - 1) = 232792560`. Every
`19`-smooth integer `m ≤ 232792560 + 23` divides
`R19 = 2 ^ 27 * 3 ^ 17 * 5 ^ 12 * 7 ^ 10 * 11 ^ 8 * 13 ^ 7 * 17 ^ 6 * 19 ^ 6`.

If a window `[n, n + k)` contains a `19`-smooth integer, its least smooth element `g` satisfies
`k ^ 2 < g ≤ 232792560 + 23` and every smooth element of `[n, n + k)` lies in `[g, g + k)`.
A single kernel enumeration of all `19`-smooth integers `g ≤ 232792583` certifies that
`[g, g + 20)` has at most `8` divisors of `R19` when `400 < g ≤ 440` (which only occurs for
`k = 20`) and `[g, g + 23)` has at most `8` divisors of `R19` when `440 < g ≤ 232792583`.
-/

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

private def B19 : ℕ := 232792583

private def R19 : ℕ :=
  18257938788781306526870983868150363785621192334082048000000000000

private theorem R19_eq :
    R19 = 2 ^ 27 * 3 ^ 17 * 5 ^ 12 * 7 ^ 10 * 11 ^ 8 * 13 ^ 7 * 17 ^ 6 * 19 ^ 6 := by
  norm_num [R19]

private def ps7 : List (ℕ × ℕ) :=
  [(7, 11), (5, 13), (3, 18), (2, 28)]

private def ps11 : List (ℕ × ℕ) := (11, 9) :: ps7
private def ps13 : List (ℕ × ℕ) := (13, 8) :: ps11
private def ps17 : List (ℕ × ℕ) := (17, 7) :: ps13
private def ps19 : List (ℕ × ℕ) := (19, 7) :: ps17

private def run (p B : ℕ) (body : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, x => if x ≤ B then body x && run p B body f (x * p) else true

private theorem run_sound (p B : ℕ) (hp : 0 < p) (body : ℕ → Bool) :
    ∀ f x, run p B body f x = true → ∀ e < f, x * p ^ e ≤ B → body (x * p ^ e) = true := by
  intro f
  induction f with
  | zero => intro x _ e he; omega
  | succ f ih =>
    intro x h e he hB
    have hx : x ≤ B := le_trans (Nat.le_mul_of_pos_right x (Nat.pow_pos hp)) hB
    simp only [run, if_pos hx, Bool.and_eq_true] at h
    rcases e with _ | e
    · simpa using h.1
    · have := ih (x * p) h.2 e (by omega) (by rw [Nat.mul_assoc, ← Nat.pow_succ']; exact hB)
      rwa [Nat.mul_assoc, ← Nat.pow_succ'] at this

private def chk (B : ℕ) (Q : ℕ → Bool) : List (ℕ × ℕ) → ℕ → Bool
  | [], x => Q x
  | (p, lim) :: ps, x => run p B (fun y => chk B Q ps y) lim x

private theorem chk_sound (B : ℕ) (Q : ℕ → Bool) :
    ∀ (ps : List (ℕ × ℕ)), (∀ q ∈ ps, 0 < q.1) →
    ∀ x (e : ℕ → ℕ), chk B Q ps x = true → (∀ q ∈ ps, e q.1 < q.2) →
    x * (ps.map (fun q => q.1 ^ e q.1)).prod ≤ B →
      Q (x * (ps.map (fun q => q.1 ^ e q.1)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro _ x e h _ _; simpa [chk] using h
  | cons pl ps ih =>
    rcases pl with ⟨p, lim⟩
    intro hpos x e h he hB
    have hp : 0 < p := hpos (p, lim) (by simp)
    have hpos' : ∀ q ∈ ps, 0 < q.1 := fun q hq => hpos q (by simp [hq])
    have hrest : 0 < (ps.map (fun q => q.1 ^ e q.1)).prod := by
      apply List.prod_pos
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact Nat.pow_pos (hpos' q hq)
    simp only [List.map_cons, List.prod_cons] at hB ⊢
    rw [← Nat.mul_assoc] at hB ⊢
    have h1 : x * p ^ e p ≤ B := le_trans (Nat.le_mul_of_pos_right _ hrest) hB
    have h2 := run_sound p B hp _ lim x h (e p) (he (p, lim) (by simp)) h1
    exact ih hpos' _ e h2 (fun q hq => he q (by simp [hq])) hB

private def countWin (R g : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => countWin R g j + if Nat.beq (R % (g + j)) 0 then 1 else 0

private theorem countWin_eq_card (R g k : ℕ) :
    countWin R g k = ((Finset.range k).filter (fun j => R % (g + j) = 0)).card := by
  induction k with
  | zero => simp [countWin]
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [countWin, Nat.beq_eq]
    by_cases h : R % (g + k) = 0
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp), ih]
    · rw [if_neg h, if_neg h, ih, Nat.add_zero]

private theorem countWin_mono (R g : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    countWin R g k₁ ≤ countWin R g k₂ := by
  rw [countWin_eq_card, countWin_eq_card]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hk))

private def winOk (g : ℕ) : Bool :=
  if Nat.ble g 400 then true
  else if Nat.ble g 440 then Nat.ble (countWin R19 g 20) 8
  else Nat.ble (countWin R19 g 23) 8

private theorem decomp19 (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps19.map Prod.fst) :
    (ps19.map (fun q => q.1 ^ m.factorization q.1)).prod = m := by
  classical
  have hnd : (ps19.map Prod.fst).Nodup := by decide
  have hmap : (ps19.map (fun q => q.1 ^ m.factorization q.1)).prod =
      ((ps19.map Prod.fst).map (fun p => p ^ m.factorization p)).prod := by
    simp [ps19, ps17, ps13, ps11, ps7]
  rw [hmap, ← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  symm
  apply Finsupp.prod_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    simpa using hs p hp
  · intro _ _
    simp

private theorem exp_lt_bound (m p lim : ℕ) (hm : m ≠ 0) (hmB : m ≤ B19)
    (hpow : B19 < p ^ lim) : m.factorization p < lim := by
  by_contra h0
  have hle : lim ≤ m.factorization p := Nat.le_of_not_lt h0
  have h1 : p ^ m.factorization p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)
  have hp : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    rw [Nat.factorization_eq_zero_of_not_prime m Nat.not_prime_zero] at hle
    have hlim : lim = 0 := by omega
    subst hlim
    simp [B19] at hpow
  have h2 : p ^ lim ≤ p ^ m.factorization p := Nat.pow_le_pow_right hp hle
  omega

private theorem exp_lt_ps19 (m : ℕ) (hm : m ≠ 0) (hmB : m ≤ B19) :
    ∀ q ∈ ps19, m.factorization q.1 < q.2 := by
  intro q hq
  simp only [ps19, ps17, ps13, ps11, ps7, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact exp_lt_bound m _ _ hm hmB (by norm_num [B19])

private theorem dvd_R19 (m : ℕ) (hm : m ≠ 0) (hmB : m ≤ B19)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps19.map Prod.fst) : m ∣ R19 := by
  have he := exp_lt_ps19 m hm hmB
  have h19 : m.factorization 19 ≤ 6 := by
    have := he (19, 7) (by simp [ps19]); dsimp only at this; omega
  have h17 : m.factorization 17 ≤ 6 := by
    have := he (17, 7) (by simp [ps19, ps17]); dsimp only at this; omega
  have h13 : m.factorization 13 ≤ 7 := by
    have := he (13, 8) (by simp [ps19, ps17, ps13]); dsimp only at this; omega
  have h11 : m.factorization 11 ≤ 8 := by
    have := he (11, 9) (by simp [ps19, ps17, ps13, ps11]); dsimp only at this; omega
  have h7 : m.factorization 7 ≤ 10 := by
    have := he (7, 11) (by simp [ps19, ps17, ps13, ps11, ps7]); dsimp only at this; omega
  have h5 : m.factorization 5 ≤ 12 := by
    have := he (5, 13) (by simp [ps19, ps17, ps13, ps11, ps7]); dsimp only at this; omega
  have h3 : m.factorization 3 ≤ 17 := by
    have := he (3, 18) (by simp [ps19, ps17, ps13, ps11, ps7]); dsimp only at this; omega
  have h2 : m.factorization 2 ≤ 27 := by
    have := he (2, 28) (by simp [ps19, ps17, ps13, ps11, ps7]); dsimp only at this; omega
  rw [← decomp19 m hm hs, R19_eq]
  simp only [ps19, ps17, ps13, ps11, ps7, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  have hrw :
      19 ^ m.factorization 19 * (17 ^ m.factorization 17 * (13 ^ m.factorization 13 *
        (11 ^ m.factorization 11 * (7 ^ m.factorization 7 * (5 ^ m.factorization 5 *
          (3 ^ m.factorization 3 * 2 ^ m.factorization 2)))))) =
      2 ^ m.factorization 2 * 3 ^ m.factorization 3 * 5 ^ m.factorization 5 *
        7 ^ m.factorization 7 * 11 ^ m.factorization 11 * 13 ^ m.factorization 13 *
        17 ^ m.factorization 17 * 19 ^ m.factorization 19 := by ring
  rw [hrw]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
    (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 2 h2) (pow_dvd_pow 3 h3))
      (pow_dvd_pow 5 h5)) (pow_dvd_pow 7 h7)) (pow_dvd_pow 11 h11))
    (pow_dvd_pow 13 h13)) (pow_dvd_pow 17 h17)) (pow_dvd_pow 19 h19)

private theorem ps19_pos : ∀ q ∈ ps19, 0 < q.1 := by decide

private theorem sm19 (k : ℕ) (hk : k ≤ 23) :
    ∀ p, p.Prime → p < k → p ∈ ps19.map Prod.fst := by
  intro p hp hpk
  have : p < 23 := by omega
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

private theorem pc8 (k : ℕ) (hk : 20 ≤ k) :
    8 ≤ ((Finset.range k).filter Nat.Prime).card := by
  have hsub : ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) ⊆ (Finset.range k).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by omega, by norm_num⟩
  exact le_trans (by decide) (Finset.card_le_card hsub)

private theorem lcm_le_232792560 (k : ℕ) (hk1 : 20 ≤ k) (hk2 : k ≤ 23) :
    (Finset.Icc 1 (k - 1)).lcm id ≤ 232792560 := by
  have h20 : (Finset.Icc 1 (20 - 1)).lcm id = 232792560 := by decide +kernel
  have h21 : (Finset.Icc 1 (21 - 1)).lcm id = 232792560 := by decide +kernel
  have h22 : (Finset.Icc 1 (22 - 1)).lcm id = 232792560 := by decide +kernel
  have h23 : (Finset.Icc 1 (23 - 1)).lcm id = 232792560 := by decide +kernel
  interval_cases k <;> omega

private theorem run_cons {p B f x : ℕ} {body : ℕ → Bool}
    (hx : x ≤ B) (h1 : body x = true) (h2 : run p B body f (x * p) = true) :
    run p B body (f + 1) x = true := by
  simp [run, hx, h1, h2]

private theorem k_e19_ge3 : run 19 B19 (chk B19 winOk ps17) 4 6859 = true := by decide +kernel
private theorem k_e19_2 : chk B19 winOk ps17 361 = true := by decide +kernel
private theorem k_e19_1_e17_ge1 : run 17 B19 (chk B19 winOk ps13) 6 323 = true := by decide +kernel
private theorem k_e19_1_e17_0_e13_ge1 : run 13 B19 (chk B19 winOk ps11) 7 247 = true := by
  decide +kernel
private theorem k_e19_1_e17_0_e13_0 : chk B19 winOk ps11 19 = true := by decide +kernel
private theorem k_e19_0_e17_ge2 : run 17 B19 (chk B19 winOk ps13) 5 289 = true := by decide +kernel
private theorem k_e19_0_e17_1_e13_ge1 : run 13 B19 (chk B19 winOk ps11) 7 221 = true := by
  decide +kernel
private theorem k_e19_0_e17_1_e13_0 : chk B19 winOk ps11 17 = true := by decide +kernel
private theorem k_e19_0_e17_0_e13_ge2 : run 13 B19 (chk B19 winOk ps11) 6 169 = true := by
  decide +kernel
private theorem k_e19_0_e17_0_e13_1 : chk B19 winOk ps11 13 = true := by decide +kernel
private theorem k_e19_0_e17_0_e13_0_e11_ge1 : run 11 B19 (chk B19 winOk ps7) 8 11 = true := by
  decide +kernel
private theorem k_e19_0_e17_0_e13_0_e11_0 : chk B19 winOk ps7 1 = true := by decide +kernel

private theorem chk19_ok : chk B19 winOk ps19 1 = true := by
  have h11_1 : chk B19 winOk ps11 1 = true :=
    run_cons (by norm_num [B19]) k_e19_0_e17_0_e13_0_e11_0 k_e19_0_e17_0_e13_0_e11_ge1
  have h13_1 : chk B19 winOk ps13 1 = true :=
    run_cons (by norm_num [B19]) h11_1
      (run_cons (by norm_num [B19]) k_e19_0_e17_0_e13_1 k_e19_0_e17_0_e13_ge2)
  have h13_17 : chk B19 winOk ps13 17 = true :=
    run_cons (by norm_num [B19]) k_e19_0_e17_1_e13_0 k_e19_0_e17_1_e13_ge1
  have h17_1 : chk B19 winOk ps17 1 = true :=
    run_cons (by norm_num [B19]) h13_1
      (run_cons (by norm_num [B19]) h13_17 k_e19_0_e17_ge2)
  have h13_19 : chk B19 winOk ps13 19 = true :=
    run_cons (by norm_num [B19]) k_e19_1_e17_0_e13_0 k_e19_1_e17_0_e13_ge1
  have h17_19 : chk B19 winOk ps17 19 = true :=
    run_cons (by norm_num [B19]) h13_19 k_e19_1_e17_ge1
  exact run_cons (by norm_num [B19]) h17_1
    (run_cons (by norm_num [B19]) h17_19
      (run_cons (by norm_num [B19]) k_e19_2 k_e19_ge3))

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution :
    OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n k _ hsq hL hk1 hk2
  have hnL : n ≤ 232792560 := le_trans hL (lcm_le_232792560 k hk1 hk2)
  refine le_trans ?_ (pc8 k hk1)
  set A := (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k) with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  let i₀ := A.min' hne
  have hi₀_mem : i₀ ∈ A := A.min'_mem hne
  have hi₀_flt := Finset.mem_filter.mp hi₀_mem
  have hi₀_k : i₀ < k := Finset.mem_range.mp hi₀_flt.1
  let g := n + i₀
  have hg_pos : g ≠ 0 := by omega
  have hg_B : g ≤ B19 := by unfold B19 g; omega
  have hg_sm : ∀ p ∈ g.primeFactors, p ∈ ps19.map Prod.fst :=
    fun p hp => sm19 k hk2 p (Nat.prime_of_mem_primeFactors hp) (hi₀_flt.2 p hp)
  have hg_dec : 1 * (ps19.map (fun q => q.1 ^ g.factorization q.1)).prod = g := by
    rw [one_mul, decomp19 g hg_pos hg_sm]
  have hQ : winOk g = true := by
    have h := chk_sound B19 winOk ps19 ps19_pos 1 g.factorization chk19_ok
      (exp_lt_ps19 g hg_pos hg_B) (by rw [hg_dec]; exact hg_B)
    rwa [hg_dec] at h
  have hcnt_le : countWin R19 g k ≤ 8 := by
    unfold winOk at hQ
    have hg400 : Nat.ble g 400 = false :=
      Bool.eq_false_iff.mpr fun h => by
        have hle := Nat.le_of_ble_eq_true h
        have : 400 ≤ k ^ 2 := by nlinarith
        omega
    rw [hg400] at hQ
    simp only [Bool.false_eq_true, ↓reduceIte] at hQ
    by_cases hg440 : g ≤ 440
    · have hble : Nat.ble g 440 = true := Nat.ble_eq.mpr hg440
      rw [hble] at hQ
      simp only [↓reduceIte] at hQ
      have hk20 : k = 20 := by
        by_contra hne20
        have : 21 ≤ k := by omega
        have : 441 ≤ k ^ 2 := by nlinarith
        omega
      subst hk20
      exact Nat.le_of_ble_eq_true hQ
    · have hble : Nat.ble g 440 = false :=
        Bool.eq_false_iff.mpr fun h => hg440 (Nat.le_of_ble_eq_true h)
      rw [hble] at hQ
      simp only [Bool.false_eq_true, ↓reduceIte] at hQ
      exact le_trans (countWin_mono R19 g hk2) (Nat.le_of_ble_eq_true hQ)
  rw [countWin_eq_card] at hcnt_le
  refine le_trans ?_ hcnt_le
  apply Finset.card_le_card_of_injOn (fun i => i - i₀)
  · intro i hi
    have hi1 : i ∈ A := by simpa using hi
    have hi' := Finset.mem_filter.mp hi1
    have hik : i < k := Finset.mem_range.mp hi'.1
    have hle : i₀ ≤ i := A.min'_le i hi1
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    refine ⟨by omega, ?_⟩
    have he : g + (i - i₀) = n + i := by unfold g; omega
    rw [he]
    exact Nat.mod_eq_zero_of_dvd (dvd_R19 (n + i) (by omega) (by unfold B19; omega)
      (fun p hp => sm19 k hk2 p (Nat.prime_of_mem_primeFactors hp) (hi'.2 p hp)))
  · intro i hi j hj hij
    have hi1 : i ∈ A := by simpa using hi
    have hj1 : j ∈ A := by simpa using hj
    have h1 : i₀ ≤ i := A.min'_le i hi1
    have h2 : i₀ ≤ j := A.min'_le j hj1
    simp only at hij
    omega
