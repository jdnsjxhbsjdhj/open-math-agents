import OMAStatements.S_oeis_a326181

/-!
Reduction `oeis-a326181.R1` of OEIS A326181 (finitude of `n > 0` with
`σ(σ(n)) = 3 * σ(n)`).

We prove directly:
1. For every `n > 0`, `n ≤ σ(n)` (since `n ∈ n.divisors`).
2. Therefore, if a set `T : Set ℕ` of positive integers is finite, its preimage
   `{n : ℕ | 0 < n ∧ σ(n) ∈ T}` is bounded above by `T.toFinset.sup id` and hence finite.
3. Splitting the triperfect numbers `T = {m | 0 < m ∧ σ(m) = 3 * m}` by parity gives
   a clean reduction to:
   * `H1`: finitude of even triperfect numbers (`m > 0`, `Even m`, `σ(m) = 3 * m`);
   * `H2`: finitude of odd triperfect numbers (`m > 0`, `Odd m`, `σ(m) = 3 * m`).
-/

namespace OMA.R_oeis_a326181_R1

open ArithmeticFunction

private lemma self_le_sigma_one {n : ℕ} (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

private lemma preimage_finite_of_finite {T : Set ℕ} (hT : T.Finite) :
    {n : ℕ | 0 < n ∧ sigma 1 n ∈ T}.Finite := by
  refine (Set.finite_Iic (hT.toFinset.sup id)).subset ?_
  intro n ⟨hn, hmem⟩
  have hle : n ≤ sigma 1 n := self_le_sigma_one hn
  have hsup : sigma 1 n ≤ hT.toFinset.sup id :=
    Finset.le_sup (f := id) (hT.mem_toFinset.mpr hmem)
  exact le_trans hle hsup

/-- Finitude of even triperfect numbers. -/
def H1 : Prop :=
  {m : ℕ | 0 < m ∧ Even m ∧ sigma 1 m = 3 * m}.Finite

/-- Finitude of odd triperfect numbers. -/
def H2 : Prop :=
  {m : ℕ | 0 < m ∧ Odd m ∧ sigma 1 m = 3 * m}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326181.main := by
  intro h1 h2
  have hT : {m : ℕ | 0 < m ∧ sigma 1 m = 3 * m}.Finite := by
    refine (h1.union h2).subset ?_
    intro m ⟨hm, heq⟩
    rcases Nat.even_or_odd m with he | ho
    · exact Or.inl ⟨hm, he, heq⟩
    · exact Or.inr ⟨hm, ho, heq⟩
  refine (preimage_finite_of_finite hT).subset ?_
  intro n ⟨hn, heq⟩
  have hspos : 0 < sigma 1 n := lt_of_lt_of_le hn (self_le_sigma_one hn)
  exact ⟨hn, hspos, heq⟩

end OMA.R_oeis_a326181_R1
