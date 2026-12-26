import OMAReductions.R_oeis_a084162_R2_H1_R1

/-!
# A084162, prime windows through 300

Alexei Kourbatov's conjecture is recorded at https://oeis.org/A084162.
The statement is by Sudharsan Rajendiran. The prime-window reduction is by
zianyan233 (PR 203769) and the finite split by walterreade (receipt 140659).
sn31122 reported a longer numerical check in Left to Solve note 1819696.

In fact every integer p from 5 through 300 admits such an r. For each pair
(r,k) below the interval we use is cut out by
  r < p,  (11/4)^k < p²,  2p ≤ 2r + k².
Since exp(1) < 11/4, the second inequality gives k < 2 log p.
The last one then gives p - r < 2 (log p)².
-/

namespace PrimeWindows84162

private def windows : List (ℕ × ℕ) :=
  [(2,3), (5,3), (5,4), (13,5), (17,6), (29,7), (53,7),
   (73,8), (101,9), (137,9), (173,10), (197,10), (241,10), (281,11)]

set_option maxHeartbeats 2000000 in
private theorem cover :
    ∀ p : Fin 301, 5 ≤ p.val → ∃ w ∈ windows,
      w.1.Prime ∧ (w.1 = 2 ∨ w.1 % 4 = 1) ∧ w.1 < p.val ∧
      11^w.2 < 4^w.2 * p.val^2 ∧ 2*p.val ≤ 2*w.1 + w.2^2 := by
  decide +kernel

private theorem estimate {p r k : ℕ} (hp : 0 < p)
    (low : 11^k < 4^k * p^2) (high : 2*p ≤ 2*r + k^2) :
    (p : ℝ) - r < 2 * Real.log p ^ 2 := by
  have pos : (0 : ℝ) < p := by exact_mod_cast hp
  have h₀ : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have h : Real.exp (k : ℝ) < (p : ℝ)^2 := by
    calc
      Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (11/4 : ℝ)^k := pow_le_pow_left₀ (Real.exp_pos _).le h₀ _
      _ < (p : ℝ)^2 := by
        rw [div_pow, div_lt_iff₀ (by positivity), mul_comm]
        exact_mod_cast low
  have hlog := (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < (p : ℝ)^2)).mpr h
  rw [Real.log_pow] at hlog
  have hsq := pow_lt_pow_left₀ hlog (Nat.cast_nonneg k) (by decide : (2 : ℕ) ≠ 0)
  have gap : (2 : ℝ)*p ≤ 2*r + (k : ℝ)^2 := by exact_mod_cast high
  norm_num at hsq
  linarith

end PrimeWindows84162

open PrimeWindows84162

theorem OMA.solution : OMA.R_oeis_a084162_R2_H1_R1.H1 := by
  intro p hp prime hr
  have h₂ := prime.two_le
  have h₅ : 5 ≤ p := by omega
  obtain ⟨⟨r,k⟩, _, pr, good, lt, low, high⟩ := cover ⟨p, by omega⟩ h₅
  exact ⟨r, pr, good, lt, estimate (k := k) (by omega) low high⟩
