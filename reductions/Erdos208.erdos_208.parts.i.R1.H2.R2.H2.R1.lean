import OMAReductions.R_Erdos208_erdos_208_parts_i_R1_H2_R2

/-!
A fixed-shift sieve for squarefree gaps. After sieving out small prime squares,
at least a quarter of the interval survives. In each block of eight positions
only the last survivor can avoid having another survivor within seven steps.
Thus a gap forces many solutions of q²b - p²a = d for one of seven fixed shifts.
The estimate counts starting positions only, without multiplicities.
-/

open Finset OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ x : ℕ, 4 * #({p ∈ range (2 * L + 1) | p.Prime}.biUnion
    (fun p => {n ∈ Ioc x (x + L) | p ^ 2 ∣ n})) ≤ 3 * L

/- Open two-point estimate for large prime squares. -/
open scoped Classical in
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N : ℕ, ∀ L : ℕ, N ≤ L → ∀ x : ℕ,
    L ^ k ≤ x → x < (L + 1) ^ k → ∀ d ∈ Icc 1 7,
      64 * #({n ∈ Ioc x (x + L) | n + d ≤ x + L ∧
        (∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p * p ∣ n) ∧
        (∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p * p ∣ (n + d))}) ≤ L

theorem small_bound : H1 := by
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp pi_two_mul_le
  refine ⟨L0, fun L hL x => ?_⟩
  have hpiL := hL0 L hL
  set I := Ioc x (x + L) with hI
  set S := {p ∈ range (2 * L + 1) | p.Prime} with hS
  set B1 := S.biUnion (fun p => {n ∈ I | p ^ 2 ∣ n}) with hB1
  have hB1card : #B1 ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
    calc #B1 ≤ ∑ p ∈ S, #{n ∈ I | p ^ 2 ∣ n} := card_biUnion_le
      _ ≤ ∑ p ∈ S, (L / p ^ 2 + 1) := by
          apply Finset.sum_le_sum; intro p hp
          have hpp : p.Prime := (Finset.mem_filter.mp hp).2
          exact card_mult_le x L (p ^ 2) (by have := hpp.pos; positivity)
  have hSn : #S = Nat.primeCounting (2 * L) := by
    rw [hS, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hSr : (#S : ℝ) = (Nat.primeCounting (2 * L) : ℝ) := by rw [hSn]
  have hsum1 := nat_sum_cast L S
  have hsum2 := small_sum L (2 * L)
  rw [← hS] at hsum2
  change 4 * #B1 ≤ 3 * L
  have hb : (#B1 : ℝ) ≤ ((∑ p ∈ S, (L / p ^ 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hB1card
  have hr : 4 * (#B1 : ℝ) ≤ 3 * (L : ℝ) := by linarith
  exact_mod_cast hr

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2.H2 := by
  rintro ⟨A, ha⟩ h k hk
  obtain ⟨B, hb⟩ := h k hk
  set M := max (max A B) 100 with hM
  refine ⟨M ^ k, fun x hx => ?_⟩
  classical
  set L := Nat.findGreatest (fun L => L ^ k ≤ x) x with hLdef
  have hLk : L ^ k ≤ x := by
    rw [hLdef]; exact Nat.findGreatest_spec (P := fun L => L ^ k ≤ x) (Nat.zero_le x) (by simp [show k ≠ 0 by omega])
  have hML : M ≤ L := by
    rw [hLdef]
    have hMx : M ≤ x := calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ x := hx
    exact Nat.le_findGreatest hMx hx
  have hxL : x < (L + 1) ^ k := by
    by_contra hc
    push Not at hc
    have hle : L + 1 ≤ x := by
      calc L + 1 ≤ (L + 1) ^ k := by
            calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
              _ ≤ (L + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ x := hc
    have := Nat.findGreatest_is_greatest (P := fun L => L ^ k ≤ x) (Nat.lt_succ_self L) hle
    exact this hc
  have hL100 : 100 ≤ L := le_trans (le_max_right _ _) hML
  clear_value L
  have hs := ha L (by omega) x
  have hp := hb L (by omega) x hLk hxL
  -- a squarefree number in `(x, x + L]`
  suffices hex : ∃ y, x < y ∧ y ≤ x + L ∧ Squarefree y by
    obtain ⟨y, h1, h2, h3⟩ := hex
    refine ⟨y, h1, h3, ?_⟩
    calc (y - x) ^ k ≤ L ^ k := Nat.pow_le_pow_left (by omega) k
      _ ≤ x := hLk
  by_contra hno
  push Not at hno
  set I := Ioc x (x + L) with hI
  let small := {p ∈ range (2 * L + 1) | p.Prime}.biUnion
      (fun p => {n ∈ Ioc x (x + L) | p ^ 2 ∣ n})
  let hit := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p * p ∣ n
  let pairs := fun d : ℕ => {n ∈ Ioc x (x + L) | n + d ≤ x + L ∧ hit n ∧ hit (n + d)}
  change 4 * #small ≤ 3 * L at hs
  let T := I \ small
  have ht : ∀ n ∈ T, hit n := by
    intro n hn
    obtain ⟨hi, ho⟩ := mem_sdiff.mp hn
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hn' := hno n hl hu
    rw [Nat.squarefree_iff_prime_squarefree] at hn'
    push Not at hn'
    obtain ⟨p, hpr, hd⟩ := hn'
    refine ⟨p, hpr, ?_, hd⟩
    by_contra! he
    exact ho (mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩,
      mem_filter.mpr ⟨hi, by rwa [pow_two]⟩⟩)
  let U := (Icc 1 7).biUnion pairs
  have hu : #U ≤ 7 * (L / 64) := by
    calc
      #U ≤ ∑ d ∈ Icc 1 7, #({n ∈ Ioc x (x + L) | n + d ≤ x + L ∧
        (∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p * p ∣ n) ∧
        (∃ p : ℕ, p.Prime ∧ 2 * L < p ∧ p * p ∣ (n + d))}) := card_biUnion_le
      _ ≤ ∑ _d ∈ Icc (1 : ℕ) 7, L / 64 := sum_le_sum fun d hd => by
        have hpair : 64 * #(pairs d) ≤ L := hp d hd
        change #(pairs d) ≤ L / 64
        omega
      _ = _ := by simp [Nat.card_Icc]
  have sep : ∀ n ∈ T \ U, ∀ m ∈ T, n < m → n + 8 ≤ m := by
    intro n hn m hm hlt
    obtain ⟨hnT, hnU⟩ := mem_sdiff.mp hn
    by_contra! he
    apply hnU
    refine mem_biUnion.mpr ⟨m - n, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    unfold pairs
    refine mem_filter.mpr ⟨(mem_sdiff.mp hnT).1, ?_⟩
    rw [show n + (m - n) = m by omega]
    exact ⟨(mem_Ioc.mp (mem_sdiff.mp hm).1).2, ht n hnT, ht m hm⟩
  have hr : #(T \ U) ≤ L / 8 + 1 := by
    rw [← card_range (L / 8 + 1)]
    apply card_le_card_of_injOn (fun n => (n - x) / 8)
    · intro n hn
      have hi := mem_Ioc.mp (mem_sdiff.mp (mem_sdiff.mp hn).1).1
      apply mem_range.mpr
      change (n - x) / 8 < L / 8 + 1
      omega
    · intro n hn m hm he
      change (n - x) / 8 = (m - x) / 8 at he
      have ni := mem_Ioc.mp (mem_sdiff.mp (mem_sdiff.mp hn).1).1
      have mi := mem_Ioc.mp (mem_sdiff.mp (mem_sdiff.mp hm).1).1
      have a := sep n hn m (mem_sdiff.mp hm).1
      have b := sep m hm n (mem_sdiff.mp hn).1
      omega
  have hi : #I = L := by rw [hI, Nat.card_Ioc]; omega
  have ht1 : #I - #(small) ≤ #T := le_card_sdiff _ _
  have ht2 : #T - #U ≤ #(T \ U) := le_card_sdiff _ _
  omega

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R2_H2_R1
