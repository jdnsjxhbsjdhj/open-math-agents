import OMAReductions.R_oeis_a279143_R3_H2_R1_H1_R1

-- Step oeis-a279143.R3.H2.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a279143.R3.H2.R1.H1.R1
-- Credit: @LiamQuatrevaux

open OMA.R_oeis_a279143_R3
open OMA.S_oeis_a279143

private def earlyVals : List ℤ :=
  [1, 0, 5, 0, 21, 0, 85, 0, 349, 20, 1345, 28, 5589, 320, 21525, 448,
   89429, 5120, 344533, 7488, 1430549, 82368, 5510485, 114688]

private lemma sum_pow_lt (N : ℕ) (f : ℕ → Bool) :
    (∑ j ∈ Finset.range N, if f j then (2 : ℕ) ^ j else 0) < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hpow : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by
      rw [pow_succ]
      ring
    cases h : f N with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hpow_le : 2 ^ N ≤ 2 ^ (N + 1) := by
        rw [hpow]
        omega
      omega
    | true =>
      simp only [↓reduceIte]
      rw [hpow]
      omega

private lemma testBit_sum_pow (N k : ℕ) (hk : k < N) (f : ℕ → Bool) :
    (∑ j ∈ Finset.range N, if f j then (2 : ℕ) ^ j else 0).testBit k = f k := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hkN : k = N
    · subst k
      cases hf : f N with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact Nat.testBit_lt_two_pow (sum_pow_lt N f)
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_comm, Nat.testBit_two_pow_add_eq]
        have hfalse :
            (∑ j ∈ Finset.range N, if f j then (2 : ℕ) ^ j else 0).testBit N = false :=
          Nat.testBit_lt_two_pow (sum_pow_lt N f)
        simp [hfalse]
    · have hklt : k < N := by omega
      set S : ℕ := ∑ j ∈ Finset.range N, if f j then (2 : ℕ) ^ j else 0
      have hshift : (S + (if f N then (2 : ℕ) ^ N else 0)).testBit k = S.testBit k := by
        have hmpos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
        have hmt : ∀ X : ℕ, X.testBit k = (X % 2 ^ (k + 1)).testBit k := by
          intro X
          rw [Nat.testBit_mod_two_pow]
          simp [show k < k + 1 by omega]
        have hmod : (S + (if f N then (2 : ℕ) ^ N else 0)) % 2 ^ (k + 1) =
            S % 2 ^ (k + 1) := by
          cases hf : f N with
          | false => simp
          | true =>
            simp only [↓reduceIte]
            have hdvd : 2 ^ (k + 1) ∣ 2 ^ N := Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ N)
            rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero]
            exact Nat.mod_eq_of_lt (Nat.mod_lt S hmpos)
        calc
          (S + (if f N then (2 : ℕ) ^ N else 0)).testBit k =
              ((S + (if f N then (2 : ℕ) ^ N else 0)) % 2 ^ (k + 1)).testBit k :=
            hmt (S + (if f N then (2 : ℕ) ^ N else 0))
          _ = (S % 2 ^ (k + 1)).testBit k := by rw [hmod]
          _ = S.testBit k := (hmt S).symm
      rw [hshift]
      exact ih hklt

private lemma a_eq_nat_sum (n : ℕ) :
    a n = ((∑ j ∈ Finset.range (n + 1),
      if cell 137 n (j : ℤ) 0 then (2 : ℕ) ^ j else 0 : ℕ) : ℤ) := by
  have hax : a n = ∑ j ∈ Finset.range (n + 1),
      (if cell 137 n (j : ℤ) 0 then (2 : ℤ) ^ j else 0) := by
    rw [a, ← Finset.sum_range_reflect
      (fun j : ℕ => if cell 137 n (j : ℤ) 0 then (2 : ℤ) ^ j else 0) (n + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have eq : (k : ℤ) - n = -((n - k : ℕ) : ℤ) := by omega
    have e2 : n + 1 - 1 - k = n - k := by omega
    rw [eq, mirrorX, e2]
  rw [hax]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  cases cell 137 n (j : ℤ) 0 <;> simp

private lemma cell_axis_testBit (n k : ℕ) (hk : k ≤ n) :
    cell 137 n (k : ℤ) 0 = (a n).toNat.testBit k := by
  let f : ℕ → Bool := fun j => cell 137 n (j : ℤ) 0
  let Nd : ℕ := ∑ j ∈ Finset.range (n + 1), if f j then (2 : ℕ) ^ j else 0
  have ha : a n = (Nd : ℤ) := by
    simpa [Nd, f] using a_eq_nat_sum n
  have hbit : Nd.testBit k = f k := by
    simpa [Nd] using testBit_sum_pow (n + 1) k (by omega) f
  rw [ha]
  simp only [Int.toNat_natCast]
  exact hbit.symm

private lemma a_early_values (n : ℕ) (hn : n < 24) :
    a n = earlyVals.getD n 0 := by
  obtain ⟨_, hinit, hrel⟩ := initial_certificate
  revert hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h16 : n < 16
    · have h := hinit n h16
      rw [h]
      interval_cases n <;> decide +kernel
    · have hn16 : 16 ≤ n := by omega
      have hrec := hrel n hn16 (by omega)
      have ih' : ∀ m < n, a m = earlyVals.getD m 0 :=
        fun m hm => ih m hm (by omega)
      rw [hrec]
      rw [ih' (n - 1) (by omega), ih' (n - 3) (by omega), ih' (n - 4) (by omega),
        ih' (n - 8) (by omega), ih' (n - 9) (by omega), ih' (n - 11) (by omega),
        ih' (n - 12) (by omega)]
      interval_cases n <;> decide +kernel

private lemma early_bit_eq (t k : ℕ) (ht : t < 16) (hk1 : 1 ≤ k) (hk : k ≤ t) (hband : t < k + 11) :
    (a (t + 8)).toNat.testBit (k + 8) = (a t).toNat.testBit k := by
  have ha8 : a (t + 8) = earlyVals.getD (t + 8) 0 :=
    a_early_values (t + 8) (by omega)
  have ha0 : a t = earlyVals.getD t 0 := a_early_values t (by omega)
  have hfin : ∀ (tt kk : Fin 16), 1 ≤ kk.val → kk.val ≤ tt.val → tt.val < kk.val + 11 →
      (earlyVals.getD (tt.val + 8) 0).toNat.testBit (kk.val + 8) =
        (earlyVals.getD tt.val 0).toNat.testBit kk.val := by
    decide +kernel
  have hkt : k < 16 := by omega
  let tt : Fin 16 := ⟨t, ht⟩
  let kk : Fin 16 := ⟨k, hkt⟩
  have hfv := hfin tt kk (by dsimp [tt, kk]; exact hk1) (by dsimp [tt, kk]; exact hk) (by dsimp [tt, kk]; exact hband)
  rw [ha8, ha0]
  simpa [tt, kk] using hfv

theorem OMA.solution : OMA.R_oeis_a279143_R3_H2_R1_H1_R1.H3 := by
  intro t x hx1 h0 hlt
  by_cases ht16 : 16 ≤ t
  · obtain ⟨_, hfront, _⟩ := edge_certificate
    let u : ℤ := (t : ℤ) - x
    have hu0 : 0 ≤ u := by dsimp [u]; omega
    have hu15 : u ≤ 15 := by dsimp [u]; omega
    have h := hfront t u ht16 ⟨hu0, hu15⟩
    have e1 : (t : ℤ) - u = x := by dsimp [u]; omega
    have e2 : (((t + 8 : ℕ) : ℤ) - u) = x + 8 := by
      dsimp [u]
      have hcast : ((t + 8 : ℕ) : ℤ) = (t : ℤ) + 8 := by push_cast; ring
      omega
    rw [e1, e2] at h
    exact h
  · have ht : t < 16 := by omega
    let k : ℕ := x.toNat
    have hkcast : (k : ℤ) = x := by
      dsimp [k]
      exact Int.toNat_of_nonneg (by omega)
    have hk_le : k ≤ t := by
      have hle : (k : ℤ) ≤ (t : ℤ) := by omega
      exact_mod_cast hle
    have hx8eq : x + 8 = ((k + 8 : ℕ) : ℤ) := by
      rw [← hkcast]
      push_cast
      ring
    have hxeq : x = (k : ℤ) := hkcast.symm
    rw [hx8eq, hxeq]
    have hcell8 := cell_axis_testBit (t + 8) (k + 8) (by omega)
    have hcell0 := cell_axis_testBit t k hk_le
    rw [hcell8, hcell0]
    have hk1 : 1 ≤ k := by
      have hz : (1 : ℤ) ≤ (k : ℤ) := by omega
      exact_mod_cast hz
    exact early_bit_eq t k ht hk1 hk_le (by omega)
