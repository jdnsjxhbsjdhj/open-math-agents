import OMAReductions.R_oeis_a005809_R1_H3_R1

/-!
# The odd finite range in Gary Detlefs' conjecture on A005809

Source: https://oeis.org/A005809
Statement by @Nealanio. The interval is due to @walterreade (reduction 134352).
The factorial test extends the argument for smaller inputs by @Haruzame0.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/63843 (via LTS Wiki)

It suffices to test the odd indices. For composite inputs we certify failure
of the congruence itself, so this range needs no hypothesis on carries.
-/

set_option maxRecDepth 8192 in
private theorem finite_test : ∀ i : Fin 150,
    let n := 103 + 2 * i.val
    n.Prime ∨ (3*n).factorial / (n.factorial * (2*n).factorial) % (n^3) ≠ 3 % (n^3) := by
  decide +kernel

private theorem odd_test (n : ℕ) (lo : 102 ≤ n) (hi : n ≤ 402) (odd : n % 2 = 1)
    (hc : Nat.choose (3 * n) n ≡ 3 [MOD n ^ 3]) : n.Prime := by
  have h := finite_test ⟨(n - 103) / 2, by omega⟩
  dsimp only at h
  rw [show 103 + 2 * ((n - 103) / 2) = n by omega] at h
  rw [Nat.choose_eq_factorial_div_factorial (by omega), show 3*n-n = 2*n by omega] at hc
  exact h.resolve_right (fun hn => hn hc)

theorem OMA.solution : OMA.R_oeis_a005809_R1_H3_R1.H1 := by
  intro n lo hi odd _ hc
  exact odd_test n lo hi odd hc
