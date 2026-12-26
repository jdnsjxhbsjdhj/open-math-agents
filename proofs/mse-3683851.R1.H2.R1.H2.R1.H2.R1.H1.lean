import OMAReductions.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Smooth count for 14 ≤ k ≤ 19, without using compositeness. A term n + i whose prime factors
-- are all below k divides (∏ primes below k) ^ 24, since n + i < 2 ^ 25. If a window
-- has a smooth term, let g be its first one: g is a product of powers of the primes below k,
-- and every smooth term of the window lies in [g, g + k). A kernel enumeration of all such g up to
-- lcm(1, …, k - 1) + k checks that [g, g + k) holds at most π(k - 1) divisors of that power.

namespace OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H1

/-- Walk `x, x p, x p ^ 2, ...` while the value is at most `B`. -/
def run (p B : ℕ) (body : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, x => if x ≤ B then body x && run p B body f (x * p) else true

theorem run_sound (p B : ℕ) (hp : 0 < p) (body : ℕ → Bool) :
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

/-- Enumerate all products `x * ∏ p ^ e p` (each `e p < 25`) that stay at most `B`. -/
def chk (B : ℕ) (Q : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], x => Q x
  | p :: ps, x => run p B (fun y => chk B Q ps y) 25 x

theorem chk_sound (B : ℕ) (Q : ℕ → Bool) : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 < p) →
    ∀ x (e : ℕ → ℕ), chk B Q ps x = true → (∀ p ∈ ps, e p < 25) →
    x * (ps.map (fun p => p ^ e p)).prod ≤ B →
      Q (x * (ps.map (fun p => p ^ e p)).prod) = true := by
  intro ps
  induction ps with
  | nil => intro _ x e h _ _; simpa [chk] using h
  | cons p ps ih =>
    intro hpos x e h he hB
    have hp : 0 < p := hpos p (by simp)
    have hpos' : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (by simp [hq])
    have hrest : 0 < (ps.map (fun p => p ^ e p)).prod := by
      apply List.prod_pos
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨q, hq, rfl⟩ := ha
      exact Nat.pow_pos (hpos' q hq)
    simp only [List.map_cons, List.prod_cons] at hB ⊢
    rw [← Nat.mul_assoc] at hB ⊢
    have h1 : x * p ^ e p ≤ B := le_trans (Nat.le_mul_of_pos_right _ hrest) hB
    have h2 := run_sound p B hp _ 25 x h (e p) (he p (by simp)) h1
    exact ih hpos' _ e h2 (fun q hq => he q (by simp [hq])) hB

theorem decomp (ps : List ℕ) (hnd : ps.Nodup) (m : ℕ) (hm : m ≠ 0)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps) :
    (ps.map (fun p => p ^ m.factorization p)).prod = m := by
  classical
  rw [← List.prod_toFinset _ hnd]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  symm
  apply Finsupp.prod_of_support_subset
  · intro p hp
    rw [Nat.support_factorization] at hp
    simpa using hs p hp
  · intro _ _
    simp

theorem exp_lt (m p : ℕ) (hm : m ≠ 0) (hmB : m < 33554432) : m.factorization p < 25 := by
  by_cases hp : p.Prime
  · have h1 : p ^ m.factorization p ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.ordProj_dvd m p)
    have h2 : 2 ^ m.factorization p ≤ p ^ m.factorization p := Nat.pow_le_pow_left hp.two_le _
    by_contra h0
    have h : 25 ≤ m.factorization p := Nat.le_of_not_lt h0
    have h3 : (33554432 : ℕ) ≤ 2 ^ m.factorization p := by
      calc (33554432 : ℕ) = 2 ^ 25 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h
    exact absurd hmB (not_lt.mpr (h3.trans (h2.trans h1)))
  · rw [Nat.factorization_eq_zero_of_not_prime m hp]
    norm_num

theorem prod_dvd (ps : List ℕ) (e : ℕ → ℕ) (he : ∀ p ∈ ps, e p ≤ 24) :
    (ps.map (fun p => p ^ e p)).prod ∣ ps.prod ^ 24 := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact mul_dvd_mul (pow_dvd_pow p (he p (by simp))) (ih (fun q hq => he q (by simp [hq])))

theorem dvd_R (ps : List ℕ) (hnd : ps.Nodup) (m : ℕ) (hm : m ≠ 0) (hmB : m < 33554432)
    (hs : ∀ p ∈ m.primeFactors, p ∈ ps) : m ∣ ps.prod ^ 24 := by
  have := prod_dvd ps m.factorization (fun p _ => by have := exp_lt m p hm hmB; omega)
  rwa [decomp ps hnd m hm hs] at this

/-- The window test at a smooth start `g`. -/
def Q (k c L R : ℕ) (g : ℕ) : Bool :=
  decide (k ^ 2 < g → g ≤ L + k → ((Finset.range k).filter (fun j => R % (g + j) = 0)).card ≤ c)

theorem count_le (k c L : ℕ) (ps : List ℕ) (hpos : ∀ p ∈ ps, 0 < p) (hnd : ps.Nodup)
    (hsm : ∀ p, p.Prime → p < k → p ∈ ps) (hB : L + 2 * k < 33554432)
    (hchk : chk (L + k) (Q k c L (ps.prod ^ 24)) ps 1 = true)
    (n : ℕ) (hn : k ^ 2 < n) (hnL : n ≤ L) :
    ((Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k)).card ≤ c := by
  classical
  set A := (Finset.range k).filter (fun i => ∀ p ∈ (n + i).primeFactors, p < k) with hA
  rcases A.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hi0 : A.min' hne ∈ A := A.min'_mem hne
  have hi0' := Finset.mem_filter.mp hi0
  have hi0k : A.min' hne < k := Finset.mem_range.mp hi0'.1
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  have hg0 : n + A.min' hne ≠ 0 := by omega
  have hgB : n + A.min' hne < 33554432 := by omega
  have hgs : ∀ p ∈ (n + A.min' hne).primeFactors, p ∈ ps := fun p hp =>
    hsm p (Nat.prime_of_mem_primeFactors hp) (hi0'.2 p hp)
  have hQ := chk_sound (L + k) (Q k c L (ps.prod ^ 24)) ps hpos 1
    (n + A.min' hne).factorization hchk
    (fun p _ => exp_lt _ p hg0 hgB) (by rw [Nat.one_mul, decomp ps hnd _ hg0 hgs]; omega)
  rw [Nat.one_mul, decomp ps hnd _ hg0 hgs] at hQ
  simp only [Q, decide_eq_true_eq] at hQ
  have hT := hQ (lt_of_lt_of_le hn (Nat.le_add_right _ _)) (by omega)
  refine le_trans ?_ hT
  apply Finset.card_le_card_of_injOn (fun i => i - A.min' hne)
  · intro i hi
    have hi1 : i ∈ A := by simpa using hi
    have hi' := Finset.mem_filter.mp hi1
    have hik := Finset.mem_range.mp hi'.1
    have hle : A.min' hne ≤ i := A.min'_le i hi1
    simp only [Finset.coe_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have he : n + A.min' hne + (i - A.min' hne) = n + i := by omega
    rw [he]
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_R ps hnd (n + i) (by omega) (by omega)
      (fun p hp => hsm p (Nat.prime_of_mem_primeFactors hp) (hi'.2 p hp))
  · intro i hi j hj hij
    have hi1 : i ∈ A := by simpa using hi
    have hj1 : j ∈ A := by simpa using hj
    have := A.min'_le i hi1
    have := A.min'_le j hj1
    simp only at hij
    omega

def ps13 : List ℕ := [2, 3, 5, 7, 11, 13]
def ps17 : List ℕ := [2, 3, 5, 7, 11, 13, 17]

theorem ps13_pos : ∀ p ∈ ps13, 0 < p := by decide
theorem ps17_pos : ∀ p ∈ ps17, 0 < p := by decide
theorem ps13_nd : ps13.Nodup := by decide
theorem ps17_nd : ps17.Nodup := by decide

theorem sm13 (k : ℕ) (hk : k ≤ 17) : ∀ p, p.Prime → p < k → p ∈ ps13 := by
  intro p hp hpk
  have : p < 17 := by omega
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem sm17 (k : ℕ) (hk : k ≤ 19) : ∀ p, p.Prime → p < k → p ∈ ps17 := by
  intro p hp hpk
  have : p < 19 := by omega
  interval_cases p <;> first | decide | (exfalso; norm_num at hp)

theorem pc6 (k : ℕ) (hk : 14 ≤ k) : 6 ≤ ((Finset.range k).filter Nat.Prime).card := by
  have : ({2, 3, 5, 7, 11, 13} : Finset ℕ) ⊆ (Finset.range k).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
  exact le_trans (by decide) (Finset.card_le_card this)

theorem pc7 (k : ℕ) (hk : 18 ≤ k) : 7 ≤ ((Finset.range k).filter Nat.Prime).card := by
  have : ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) ⊆ (Finset.range k).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, by norm_num⟩
  exact le_trans (by decide) (Finset.card_le_card this)

theorem c14 : chk (360360 + 14) (Q 14 6 360360 (ps13.prod ^ 24)) ps13 1 = true := by
  decide +kernel
theorem c15 : chk (360360 + 15) (Q 15 6 360360 (ps13.prod ^ 24)) ps13 1 = true := by
  decide +kernel
theorem c16 : chk (360360 + 16) (Q 16 6 360360 (ps13.prod ^ 24)) ps13 1 = true := by
  decide +kernel
theorem c17 : chk (720720 + 17) (Q 17 6 720720 (ps13.prod ^ 24)) ps13 1 = true := by
  decide +kernel
theorem c18 : chk (12252240 + 18) (Q 18 7 12252240 (ps17.prod ^ 24)) ps17 1 = true := by
  decide +kernel
theorem c19 : chk (12252240 + 19) (Q 19 7 12252240 (ps17.prod ^ 24)) ps17 1 = true := by
  decide +kernel

theorem l14 : (Finset.Icc 1 (14 - 1)).lcm id = 360360 := by decide +kernel
theorem l15 : (Finset.Icc 1 (15 - 1)).lcm id = 360360 := by decide +kernel
theorem l16 : (Finset.Icc 1 (16 - 1)).lcm id = 360360 := by decide +kernel
theorem l17 : (Finset.Icc 1 (17 - 1)).lcm id = 720720 := by decide +kernel
theorem l18 : (Finset.Icc 1 (18 - 1)).lcm id = 12252240 := by decide +kernel
theorem l19 : (Finset.Icc 1 (19 - 1)).lcm id = 12252240 := by decide +kernel

end OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.P_mse_3683851_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mse_3683851_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n k _ hsq hL hk1 hk2
  interval_cases k
  · exact le_trans (count_le 14 6 360360 ps13 ps13_pos ps13_nd (sm13 14 (by norm_num))
      (by norm_num) c14 n hsq (le_trans hL (le_of_eq l14))) (pc6 14 (by norm_num))
  · exact le_trans (count_le 15 6 360360 ps13 ps13_pos ps13_nd (sm13 15 (by norm_num))
      (by norm_num) c15 n hsq (le_trans hL (le_of_eq l15))) (pc6 15 (by norm_num))
  · exact le_trans (count_le 16 6 360360 ps13 ps13_pos ps13_nd (sm13 16 (by norm_num))
      (by norm_num) c16 n hsq (le_trans hL (le_of_eq l16))) (pc6 16 (by norm_num))
  · exact le_trans (count_le 17 6 720720 ps13 ps13_pos ps13_nd (sm13 17 (by norm_num))
      (by norm_num) c17 n hsq (le_trans hL (le_of_eq l17))) (pc6 17 (by norm_num))
  · exact le_trans (count_le 18 7 12252240 ps17 ps17_pos ps17_nd (sm17 18 (by norm_num))
      (by norm_num) c18 n hsq (le_trans hL (le_of_eq l18))) (pc7 18 (by norm_num))
  · exact le_trans (count_le 19 7 12252240 ps17 ps17_pos ps17_nd (sm17 19 (by norm_num))
      (by norm_num) c19 n hsq (le_trans hL (le_of_eq l19))) (pc7 19 (by norm_num))
