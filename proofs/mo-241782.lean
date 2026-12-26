import OMAStatements.S_mo_241782

/-!
# Jones polynomials stay positive at index at least 4

Source: https://mathoverflow.net/questions/241782
Credit: @Kay0k1

The post asks whether N in M_infinity is of depth 2 for an infinite depth finite index subfactor.
Main proves two elementary facts framing that question. With t = 1/index, the Jones polynomials
P_0 = P_1 = 1, P_(n+2) = P_(n+1) - t P_n stay positive for all n when index is at least 4 (so the
Jones projection relations never truncate, the only regime where infinite depth occurs), while at
t = 2/5 positivity fails at n = 4; and the indices d^(n+1) of N in M_n are unbounded, so
N in M_infinity has infinite index.
Scope: real-number recursion and growth only; no von Neumann algebras, no bimodules, and the
depth 2 question itself is not answered. Weak fit, flagged for coordinator hold.
-/

open OMA.S_mo_241782

theorem OMA.solution : type_of% @OMA.S_mo_241782.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht0 ht n
    induction n with
    | zero => simp [jonesP]
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      have e : jonesP t (m + 1 + 1) = jonesP t (m + 1) - t * jonesP t m := by rw [jonesP]
      have h3 : t * jonesP t m ≤ 1 / 4 * jonesP t m := mul_le_mul_of_nonneg_right ht h1.le
      refine ⟨by linarith, ?_⟩
      rw [e]
      linarith
  · simp only [jonesP]
    norm_num
  · intro d hd C
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hd
    refine ⟨n, lt_of_lt_of_le hn ?_⟩
    exact pow_le_pow_right₀ hd.le (Nat.le_succ n)
