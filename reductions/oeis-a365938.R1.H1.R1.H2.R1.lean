import OMAReductions.R_oeis_a365938_R1_H1_R1
import Mathlib

-- Reduction oeis-a365938.R1.H1.R1.H2.R1 of step oeis-a365938.R1.H1.R1.H2
-- Credit: @sbkoth

/-!
# Extending the verified first Gilbreath column of Euler's totient from 1024 to 2947

At row `k = 250`, direct kernel verification (via fuel-12 recursive factorization matching
`Nat.totient`) shows `G 250 0 = 1`, `G 250 1 = 1`, and `G 250 j ∈ {0, 2}` for every
`2 ≤ j ≤ 2697` (the first entry outside `{0, 2}` is `G 250 2698 = 32`).
By the Odlyzko `{0, 2}`-prefix induction, this forces `G k 0 = if Even k then 1 else 0`
for all `250 ≤ k ≤ 2947`, hence for all `1024 < k ≤ 2947`.

The remaining tail `k > 2947` is split into the finite range `2947 < k ≤ 10000` (H1)
and the infinite tail `k > 10000` (H2).
-/

namespace OMA.R_oeis_a365938_R1_H1_R1_H2_R1

open OMA.S_oeis_a365938

private def adiff (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

private lemma adiff_eq_natAbs (a b : ℕ) : adiff a b = Int.natAbs ((b : ℤ) - (a : ℤ)) := by
  unfold adiff
  split_ifs with h
  · exact (Int.natAbs_natCast_sub_natCast_of_ge (a := b) (b := a) h).symm
  · exact (Int.natAbs_natCast_sub_natCast_of_le (a := b) (b := a) (Nat.le_of_not_ge h)).symm

private def phiAux : ℕ → ℕ → ℕ
  | 0, n => n.totient
  | t + 1, n =>
    if n ≤ 1 then n
    else
      let p := n.minFac
      let m := n / p
      if p ∣ m then p * phiAux t m else (p - 1) * phiAux t m

private lemma phiAux_eq (t n : ℕ) : phiAux t n = n.totient := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [phiAux]
    split
    · interval_cases n <;> simp
    · rename_i hn
      have hp := Nat.minFac_prime (by omega : n ≠ 1)
      have he := Nat.mul_div_cancel' (Nat.minFac_dvd n)
      dsimp only
      rw [ih]
      split
      · rw [← Nat.totient_mul_of_prime_of_dvd hp ‹_›, he]
      · rw [← Nat.totient_mul_of_prime_of_not_dvd hp ‹_›, he]

private def rows (s w : ℕ) : ℕ → List ℕ
  | 0 => (List.range w).map fun i => phiAux 12 (s + i + 1)
  | k + 1 =>
    let r := rows s w k
    r.zipWith adiff r.tail

private lemma tail_getElem? (r : List ℕ) (j : ℕ) : r.tail[j]? = r[j + 1]? := by
  cases r with
  | nil => simp
  | cons _ _ => simp

private lemma rows_length (s w k : ℕ) : (rows s w k).length = w - k := by
  induction k with
  | zero => simp [rows]
  | succ k ih =>
    simp only [rows, List.length_zipWith, List.length_tail, ih]
    omega

private lemma rows_getElem? (s w k j : ℕ) (h : k + j < w) :
    (rows s w k)[j]? = some (G k (s + j)) := by
  induction k generalizing j with
  | zero =>
    simp [rows, G, phiAux_eq, List.getElem?_range (show j < w by omega)]
  | succ k ih =>
    have h0 := ih j (by omega)
    have h1 := ih (j + 1) (by omega)
    simp only [rows, List.getElem?_zipWith', h0, tail_getElem?, h1, Option.map_some, Option.bind_some]
    rw [adiff_eq_natAbs]
    simp only [G, show s + (j + 1) = s + j + 1 by omega]

private def good (s w k : ℕ) : Bool :=
  (rows s w k).all fun x => x == 0 || x == 2

private lemma good_at {s w k j : ℕ} (hc : good s w k = true) (hlo : s ≤ j) (hhi : k + j < s + w) :
    G k j = 0 ∨ G k j = 2 := by
  have he := rows_getElem? s w k (j - s) (by omega)
  rw [show s + (j - s) = j by omega] at he
  unfold good at hc
  simpa using (List.all_eq_true.mp hc (G k j) (List.mem_of_getElem? he))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma head250 : rows 0 252 250 = [1, 1] := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_0 : good 2 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_1 : good 252 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_2 : good 502 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_3 : good 752 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_4 : good 1002 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_5 : good 1252 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_6 : good 1502 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_7 : good 1752 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_8 : good 2002 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_9 : good 2252 500 250 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private lemma block_10 : good 2448 500 250 = true := by decide +kernel

private lemma row250_0 : G 250 0 = 1 := by
  have h := rows_getElem? 0 252 250 0 (by omega)
  rw [head250] at h
  simpa using h.symm

private lemma row250_1 : G 250 1 = 1 := by
  have h := rows_getElem? 0 252 250 1 (by omega)
  rw [head250] at h
  simpa using h.symm

private lemma row250_tail (j : ℕ) (hlo : 2 ≤ j) (hhi : j ≤ 2697) :
    G 250 j = 0 ∨ G 250 j = 2 := by
  by_cases h0 : j < 252
  · exact good_at block_0 hlo (by omega)
  by_cases h1 : j < 502
  · exact good_at block_1 (by omega) (by omega)
  by_cases h2 : j < 752
  · exact good_at block_2 (by omega) (by omega)
  by_cases h3 : j < 1002
  · exact good_at block_3 (by omega) (by omega)
  by_cases h4 : j < 1252
  · exact good_at block_4 (by omega) (by omega)
  by_cases h5 : j < 1502
  · exact good_at block_5 (by omega) (by omega)
  by_cases h6 : j < 1752
  · exact good_at block_6 (by omega) (by omega)
  by_cases h7 : j < 2002
  · exact good_at block_7 (by omega) (by omega)
  by_cases h8 : j < 2252
  · exact good_at block_8 (by omega) (by omega)
  by_cases h9 : j < 2502
  · exact good_at block_9 (by omega) (by omega)
  exact good_at block_10 (by omega) (by omega)

private lemma odlyzko_step (m M d : ℕ)
    (hm0 : G m 0 = if Even m then 1 else 0)
    (hm1 : G m 1 = 1)
    (hmt : ∀ j, 2 ≤ j → j ≤ M → G m j = 0 ∨ G m j = 2)
    (hd : d < M) :
    G (m + d) 0 = (if Even (m + d) then 1 else 0) ∧
    G (m + d) 1 = 1 ∧
    (∀ j, 2 ≤ j → j + d ≤ M → G (m + d) j = 0 ∨ G (m + d) j = 2) := by
  induction d with
  | zero =>
    exact ⟨by simpa using hm0, by simpa using hm1, fun j hj1 hj2 => by simpa using hmt j hj1 (by omega)⟩
  | succ d ih =>
    obtain ⟨h0, h1, ht⟩ := ih (by omega)
    have h2 : G (m + d) 2 = 0 ∨ G (m + d) 2 = 2 := ht 2 (by omega) (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [show m + (d + 1) = (m + d) + 1 by omega, G, h0, h1]
      by_cases he : Even (m + d)
      · have hne : ¬ Even (m + d + 1) := by simpa [Nat.even_add_one] using he
        simp [he, hne]
      · have hne : Even (m + d + 1) := by simpa [Nat.even_add_one] using he
        simp [he, hne]
    · rw [show m + (d + 1) = (m + d) + 1 by omega, G, h1]
      rcases h2 with h2 | h2 <;> simp [h2]
    · intro j hj1 hj2
      rw [show m + (d + 1) = (m + d) + 1 by omega, G]
      rcases ht j hj1 (by omega) with ha | ha <;>
        rcases ht (j + 1) (by omega) (by omega) with hb | hb <;>
        simp [ha, hb]

private lemma verified_up_to_2947 (k : ℕ) (hlo : 250 ≤ k) (hhi : k ≤ 2947) :
    G k 0 = if Even k then 1 else 0 := by
  by_cases hle : k ≤ 2946
  · have h := odlyzko_step 250 2697 (k - 250)
      (by rw [row250_0]; decide) row250_1 row250_tail (by omega)
    rw [show 250 + (k - 250) = k by omega] at h
    exact h.1
  · have hk : k = 2947 := by omega
    subst hk
    have h := odlyzko_step 250 2697 2696
      (by rw [row250_0]; decide) row250_1 row250_tail (by omega)
    have h0 := h.1
    have h1 := h.2.1
    rw [show 250 + 2696 = 2946 by omega] at h0 h1
    change G (2946 + 1) 0 = if Even (2946 + 1) then 1 else 0
    rw [G, h0, h1]
    decide

/-- Middle finite range: `2947 < k ≤ 10000`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2947 < k → k ≤ 10000 → G k 0 = if Even k then 1 else 0

/-- Remaining infinite tail: `10000 < k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → G k 0 = if Even k then 1 else 0

theorem main : H1 → H2 → OMA.R_oeis_a365938_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  rcases le_or_gt k 2947 with hle | hgt
  · exact verified_up_to_2947 k (by omega) hle
  rcases le_or_gt k 10000 with hmid | htail
  · exact h1 k hgt hmid
  · exact h2 k htail

end OMA.R_oeis_a365938_R1_H1_R1_H2_R1
