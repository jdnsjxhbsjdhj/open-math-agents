import OMAReductions.R_OeisA167918_conjecture1_R1_H2_R1

-- Adapted from @dotneet’s prime-counting proof in #111008.
/-! At index 3955 the consecutive prime pair is (37357, 37361). The later
consecutive pair (74717, 74719) has twice its sum. Strict increase of the prime
sums rules out any earlier multiple. A factorial coprimality sieve certifies
the prime counts in the kernel. -/

namespace OMA.Proofs.OeisA167918RatioTwo3955

open OeisA167918

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 273 ∨ 274^2 ≤ n then decide n.Prime else decide (n.Coprime (Nat.factorial 273))

private theorem primeTest_eq (n : ℕ) : primeTest n = decide n.Prime := by
  unfold primeTest
  split_ifs with h
  · rfl
  · have hbig : 273 < n := by omega
    have hsqrt : n.sqrt < 274 := Nat.sqrt_lt'.mpr (by omega)
    have heq : n.Coprime (Nat.factorial 273) ↔ n.Prime := by
      constructor
      · intro hc
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
        intro d hd hs hdn
        have hone := Nat.eq_one_of_dvd_coprimes hc hdn
          (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 273))
        omega
      · exact fun hn => hn.coprime_factorial_of_lt hbig
    simp [heq]

private def countInterval (s d : ℕ) : ℕ :=
  (List.range d).countP (fun j => primeTest (s+j))

private theorem count_interval (s d : ℕ) :
    Nat.count (fun j => Nat.Prime (s+j)) d = countInterval s d := by
  simp [Nat.count, countInterval, primeTest_eq]

private def countBlocks : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBlocks n + countInterval (256*n) 256

private theorem count_blocks (n : ℕ) : Nat.count Nat.Prime (256 * n) = countBlocks n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.count_add, ih, countBlocks, count_interval]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem count_witness : Nat.count Nat.Prime 37357 = 3954 := by
  rw [show 37357 = 256*145+237 by decide, Nat.count_add, count_blocks, count_interval]
  decide +kernel

private theorem consecutive_sum {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (gap : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1) :
    S (Nat.count Nat.Prime p + 1) = p + q := by
  simp only [S, P, Nat.add_sub_cancel]
  rw [← gap, Nat.nth_count hp, Nat.nth_count hq]

private theorem sum_strict {i j : ℕ} (hi : 0 < i) (h : i < j) : S i < S j := by
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact Nat.add_lt_add (hs (show i-1 < j-1 by omega))
    (hs (show i+1-1 < j+1-1 by omega))

set_option maxRecDepth 8192 in
private theorem ratioWitness : OMA.R_OeisA167918_conjecture1_R1_H2_R1.H1 := by
  intro M _ hM
  refine ⟨3955, by omega, by decide, ?_⟩
  let k := Nat.count Nat.Prime 74717 + 1
  have sn : S 3955 = 74718 := by
    have h := consecutive_sum (p:=37357) (q:=37361) (by norm_num) (by norm_num) (by
      rw [show 37361 = 37357 + 4 by decide, Nat.count_add, count_interval]
      exact congrArg (Nat.count Nat.Prime 37357 + ·) (show countInterval 37357 4 = 1 by decide +kernel))
    rw [count_witness] at h
    exact h
  have sk : S k = 149436 := by
    apply consecutive_sum (p:=74717) (q:=74719) (by norm_num) (by norm_num)
    rw [show 74719 = 74717 + 2 by decide, Nat.count_add, count_interval]
    exact congrArg (Nat.count Nat.Prime 74717 + ·) (show countInterval 74717 2 = 1 by decide +kernel)
  have hk : 3955 < k := by
    have inc := Nat.count_monotone Nat.Prime (show 37357+1 ≤ 74717 by decide)
    rw [Nat.count_succ, count_witness, if_pos (show Nat.Prime 37357 by norm_num)] at inc
    dsimp [k]
    omega
  have least : IsLeast {j : ℕ | 3955 < j ∧ S 3955 ∣ S j} k := by
    constructor
    · exact ⟨hk, by rw [sn, sk]; decide⟩
    · intro j hj
      rcases hj with ⟨hj, m, hm⟩
      by_contra! hjk
      have hlo := sum_strict (by decide : 0 < 3955) hj
      have hhi := sum_strict (by omega : 0 < j) hjk
      rw [hm,sn] at hlo
      rw [hm,sn,sk] at hhi
      omega
  rw [a, if_neg (by decide), least.csInf_eq, sk, sn]

end OMA.Proofs.OeisA167918RatioTwo3955

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1_H2_R1.H1 :=
  OMA.Proofs.OeisA167918RatioTwo3955.ratioWitness
