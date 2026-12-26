import OMAStatements.S_mo_426319

/-!
Source: https://mathoverflow.net/questions/426319
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the coefficient-recovery step of the divisor method. For a modular form
f = sum a_n q^n the divisor determines the logarithmic derivative
D = q f'/f = sum d_j q^j (Bruinier-Kohnen-Ono type formulas). Proved here: the
identity q f' = f D in coefficient form, n a_n = sum_j a_(n-j) d_j, with d_0 = 1,
a_0 = 0, a_1 = 1, forces the explicit recursion
a_(n+2) = (sum_(j<=n) a_(n+1-j) d_(j+1)) / (n+1), so the a_n are uniquely and
directly computable from D. The passage from the zeros q_i to D (which needs
modular functions for Gamma_0(N)) is not formalized.
-/

open OMA.S_mo_426319

theorem OMA.solution : type_of% @OMA.S_mo_426319.main := by
  intro d a hd ha0 ha1 hrec
  have rec_of : ∀ c : ℕ → ℂ, c 0 = 0 →
      (∀ n : ℕ, (n : ℂ) * c n = ∑ j ∈ Finset.range (n + 1), c (n - j) * d j) →
      ∀ n : ℕ, c (n + 2) =
        (∑ j ∈ Finset.range (n + 1), c (n + 1 - j) * d (j + 1)) / ((n : ℂ) + 1) := by
    intro c hc0 hc n
    have h := hc (n + 2)
    rw [Finset.sum_range_succ', Finset.sum_range_succ] at h
    simp only [hd, Nat.sub_zero, mul_one] at h
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [eq_div_iff hne]
    push_cast at h
    simp only [Nat.sub_self, hc0, zero_mul, add_zero] at h
    linear_combination h
  refine ⟨rec_of a ha0 hrec, ?_⟩
  intro b hb0 hb1 hbrec
  have hb := rec_of b hb0 hbrec
  have hae := rec_of a ha0 hrec
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [hb0, ha0]
    | 1, _ => rw [hb1, ha1]
    | (n + 2), ih =>
      rw [hb n, hae n]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [ih (n + 1 - j) (by omega)]
