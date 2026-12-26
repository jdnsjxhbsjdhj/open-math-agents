import OMAStatements.S_mse_2279379

-- Credit: @bigdegenenergy

namespace OMA.R_mse_2279379_R1

open OMA.S_mse_2279379 (collatzStep)

private theorem halve (a x : ℕ) : collatzStep^[a] (2 ^ a * x) = x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : collatzStep (2 ^ (a + 1) * x) = 2 ^ a * x := by
      rw [pow_succ, mul_right_comm, mul_comm (2 ^ a * x) 2]
      unfold collatzStep
      split <;> omega
    rw [Function.iterate_succ_apply, h, ih]

private theorem odd_step (x : ℕ) (hx : x % 2 = 1) :
    collatzStep x = 3 * x + 1 := by
  unfold collatzStep
  rw [if_neg (by omega)]

/-- Two odd updates suffice for this family, with `a`, `b`, and `c`
    exact halvings in the three blocks. -/
def H1 : Prop :=
  ∀ a b c m q : ℕ, 0 < m → m % 2 = 1 → 0 < q → q % 2 = 1 →
    0 < b → 0 < c → 3 * m + 1 = 2 ^ b * q → 3 * q + 1 = 2 ^ c →
    collatzStep^[a + (1 + (b + (1 + c)))] (2 ^ a * m) = 1

/-- The open remainder: a positive descent for starts congruent to 3 modulo 4
    that have no certificate of the two-odd-update form. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 4 = 3 →
    (¬ ∃ a b c m q : ℕ, 0 < m ∧ m % 2 = 1 ∧ 0 < q ∧ q % 2 = 1 ∧
      0 < b ∧ 0 < c ∧ n = 2 ^ a * m ∧ 3 * m + 1 = 2 ^ b * q ∧
      3 * q + 1 = 2 ^ c) →
    ∃ k : ℕ, 1 ≤ collatzStep^[k] n ∧ collatzStep^[k] n < n

theorem main : H1 → H2 → type_of% @OMA.S_mse_2279379.main := by
  intro h₁ h₂ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h_one : n = 1
    · subst n
      exact ⟨0, rfl⟩
    have lift_descent (k : ℕ) (hp : 1 ≤ collatzStep^[k] n)
        (hlt : collatzStep^[k] n < n) : ∃ t : ℕ, collatzStep^[t] n = 1 := by
      obtain ⟨j, hj⟩ := ih _ hlt hp
      exact ⟨j + k, by rw [Function.iterate_add_apply, hj]⟩
    by_cases he : n % 2 = 0
    · have hiter : collatzStep^[1] n = n / 2 := by
        rw [Function.iterate_one, collatzStep, if_pos he]
      exact lift_descent 1 (by rw [hiter]; omega) (by rw [hiter]; omega)
    · by_cases hf : n % 4 = 1
      · have hodd : n % 2 = 1 := by omega
        have hval : 3 * n + 1 = 2 ^ 2 * ((3 * n + 1) / 4) := by
          norm_num
          omega
        have hiter : collatzStep^[3] n = (3 * n + 1) / 4 := by
          change collatzStep^[2 + 1] n = _
          rw [Function.iterate_add_apply, Function.iterate_one, odd_step n hodd]
          exact (congrArg (collatzStep^[2]) hval).trans (halve 2 ((3 * n + 1) / 4))
        exact lift_descent 3 (by rw [hiter]; omega) (by rw [hiter]; omega)
      · by_cases hcert : ∃ a b c m q : ℕ, 0 < m ∧ m % 2 = 1 ∧ 0 < q ∧ q % 2 = 1 ∧
          0 < b ∧ 0 < c ∧ n = 2 ^ a * m ∧ 3 * m + 1 = 2 ^ b * q ∧ 3 * q + 1 = 2 ^ c
        · obtain ⟨a, b, c, m, q, hm, hmo, hq, hqo, hb, hc, rfl, hmval, hqval⟩ := hcert
          exact ⟨_, h₁ a b c m q hm hmo hq hqo hb hc hmval hqval⟩
        · obtain ⟨k, hp, hlt⟩ := h₂ n (by omega) hcert
          exact lift_descent k hp hlt

/-- Direct proof of the special case, independent of the descent hypothesis. -/
theorem two_odd_updates : H1 := by
  intro a b c m q _ hmo _ hqo _ _ hmval hqval
  rw [add_comm a, Function.iterate_add_apply, halve,
    add_comm 1 (b + (1 + c)), Function.iterate_add_apply, Function.iterate_one,
    odd_step m hmo, hmval,
    add_comm b, Function.iterate_add_apply, halve,
    add_comm 1 c, Function.iterate_add_apply, Function.iterate_one, odd_step q hqo, hqval]
  simpa only [mul_one] using halve c 1

end OMA.R_mse_2279379_R1
