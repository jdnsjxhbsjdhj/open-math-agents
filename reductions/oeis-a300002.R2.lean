import OMAStatements.S_oeis_a300002

/-!
# Reduction oeis-a300002.R2 of A300002

Reduces surjectivity and injectivity of A300002 (the lexicographically earliest sequence
of positive integers with no `k + 2` points on a degree-`k` polynomial) to two independent
hypotheses:

- `H1`: every positive integer `y ≤ 9` appears among the first 13 terms `a 0, ..., a 12`.
- `H2`: no integer `y ≥ 10` can be a minimal omitted value blocked at every `n ≥ N₀` by a
  Lagrange interpolant on a subset `S ⊆ Finset.range n` of size at least `2`.

This reduction unconditionally proves:
1. `Function.Injective a` (from the `k = 0` case of `NoPolyCollision`).
2. Equivalence of polynomial blocking with canonical `Lagrange.interpolate` evaluation.
3. The exponential growth bound `∀ n, a n ≤ 2 ^ n` by subset counting.
4. Elimination of degree-`0` blockers for omitted values and reduction to minimal omitted
   values above a threshold `N₀`.
-/

namespace OMA.R_oeis_a300002_R2

private lemma injective_of_noPolyCollision {a : ℕ → ℕ}
    (h : OMA.S_oeis_a300002.NoPolyCollision a) : Function.Injective a := by
  intro i j hij
  by_contra hne
  have hcol := h 0 (Polynomial.C (a i : ℚ)) {i, j}
    (by simp) (Finset.card_pair hne)
  apply hcol
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · simp
  · simp [hij]

private lemma natCast_injOn (S : Finset ℕ) :
    Set.InjOn (fun i : ℕ => (i : ℚ)) S :=
  fun _ _ _ _ h => Nat.cast_injective h

private lemma eq_lagrange_of_eval {a : ℕ → ℕ} {k : ℕ} {P : Polynomial ℚ} {S : Finset ℕ}
    (hdeg : P.natDegree ≤ k) (hcard : S.card = k + 1)
    (heval : ∀ i ∈ S, P.eval (i : ℚ) = (a i : ℚ)) :
    P = Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ)) := by
  apply Lagrange.eq_interpolate_of_eval_eq (fun i => (a i : ℚ)) (natCast_injOn S) _ heval
  have hlt : P.natDegree < S.card := by omega
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt)

private lemma lagrange_blocker_of_lt {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a300002.IsLexEarliest a) {n m : ℕ} (hm1 : 1 ≤ m) (hmlt : m < a n) :
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.Nonempty ∧
      (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (m : ℚ) := by
  obtain ⟨k, P, S, hdeg, hcard, hlt, hPn, hPS⟩ := ha.2.2 n m hm1 hmlt
  have hPeq := eq_lagrange_of_eval hdeg hcard hPS
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_range.mpr (hlt i hi)
  · exact Finset.card_pos.mp (by omega)
  · rw [← hPeq, hPn]

private lemma le_two_pow_of_isLexEarliest {a : ℕ → ℕ}
    (ha : OMA.S_oeis_a300002.IsLexEarliest a) (n : ℕ) : a n ≤ 2 ^ n := by
  let B : Finset (Finset ℕ) := (Finset.range n).powerset.erase ∅
  let f : Finset ℕ → ℚ :=
    fun S => (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ)
  have hsub : (Finset.Ico 1 (a n)).image (fun m : ℕ => (m : ℚ)) ⊆ B.image f := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨m, hm, rfl⟩
    rw [Finset.mem_Ico] at hm
    obtain ⟨S, hSsub, hSne, hSeval⟩ := lagrange_blocker_of_lt ha hm.1 hm.2
    refine Finset.mem_image.mpr ⟨S, ?_, hSeval⟩
    exact Finset.mem_erase.mpr ⟨hSne.ne_empty, Finset.mem_powerset.mpr hSsub⟩
  have hcard1 : ((Finset.Ico 1 (a n)).image (fun m : ℕ => (m : ℚ))).card = a n - 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
  have hcard2 : (B.image f).card ≤ 2 ^ n - 1 := by
    have hB : B.card = 2 ^ n - 1 := by
      dsimp [B]
      rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
        Finset.card_powerset, Finset.card_range]
    exact le_trans Finset.card_image_le (le_of_eq hB)
  have hle : a n - 1 ≤ 2 ^ n - 1 := by
    rw [← hcard1]
    exact le_trans (Finset.card_le_card hsub) hcard2
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

private lemma exists_threshold_of_prefix_covered {a : ℕ → ℕ}
    (hinj : Function.Injective a) (hpos : ∀ n : ℕ, 1 ≤ a n) :
    ∀ y : ℕ, (∀ m : ℕ, 1 ≤ m → m < y → ∃ n : ℕ, a n = m) →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → y ≤ a n := by
  intro y
  induction y with
  | zero =>
    intro _
    exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ y ih =>
    intro hcov
    by_cases hy0 : y = 0
    · subst hy0
      exact ⟨0, fun n _ => hpos n⟩
    · obtain ⟨N₁, hN₁⟩ := ih (fun m hm1 hm => hcov m hm1 (Nat.lt_succ_of_lt hm))
      obtain ⟨ny, hny⟩ := hcov y (by omega) (Nat.lt_succ_self y)
      refine ⟨max N₁ (ny + 1), fun n hn => ?_⟩
      have hge : y ≤ a n := hN₁ n (le_trans (le_max_left _ _) hn)
      have hne : a n ≠ y := by
        intro heq
        have hidx : n = ny := hinj (heq.trans hny.symm)
        have hlt : ny < n := lt_of_lt_of_le (Nat.lt_succ_self ny) (le_trans (le_max_right _ _) hn)
        omega
      omega

private lemma card_ge_two_of_lagrange_blocker {a : ℕ → ℕ} {S : Finset ℕ} {n y : ℕ}
    (hne : S.Nonempty) (homit : ∀ i : ℕ, a i ≠ y)
    (heval : (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) = (y : ℚ)) :
    2 ≤ S.card := by
  have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
  by_contra hlt
  have hcard1 : S.card = 1 := by omega
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard1
  have hPeq : Polynomial.C (a i : ℚ) =
      Lagrange.interpolate ({i} : Finset ℕ) (fun j => (j : ℚ)) (fun j => (a j : ℚ)) :=
    eq_lagrange_of_eval (k := 0) (by simp) (by simp) (by simp)
  rw [← hPeq, Polynomial.eval_C] at heval
  exact homit i (Nat.cast_injective heval)

/-- Every positive integer `y ≤ 9` appears among the first 13 terms of any
lexicographically earliest polynomial-collision-free sequence. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a300002.IsLexEarliest a →
    ∀ y : ℕ, 1 ≤ y → y ≤ 9 → ∃ n : ℕ, n ≤ 12 ∧ a n = y

/-- No integer `y ≥ 10` can be omitted from `a` while every `n ≥ N₀` admits a subset
`S ⊆ Finset.range n` of size at least `2` whose Lagrange interpolant through `(i, a i)`
evaluates to `y` at `n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, OMA.S_oeis_a300002.IsLexEarliest a →
    Function.Injective a →
    (∀ n : ℕ, a n ≤ 2 ^ n) →
    ∀ y N₀ : ℕ, 10 ≤ y →
      (∀ m : ℕ, 1 ≤ m → m < y → ∃ n : ℕ, a n = m) →
      (∀ n : ℕ, a n ≠ y) →
      (∀ n : ℕ, N₀ ≤ n → y < a n) →
      ∃ n : ℕ, N₀ ≤ n ∧
        ∀ S : Finset ℕ, S ⊆ Finset.range n → 2 ≤ S.card →
          (Lagrange.interpolate S (fun i => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) ≠ (y : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300002.main := by
  intro h1 h2 a ha
  have hinj : Function.Injective a := injective_of_noPolyCollision ha.2.1
  have hbound : ∀ n : ℕ, a n ≤ 2 ^ n := le_two_pow_of_isLexEarliest ha
  refine ⟨hinj, ?_⟩
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy1
    by_cases hy9 : y ≤ 9
    · obtain ⟨n, -, hn⟩ := h1 a ha y hy1 hy9
      exact ⟨n, hn⟩
    · by_contra hno
      push Not at hno
      have hcov : ∀ m : ℕ, 1 ≤ m → m < y → ∃ n : ℕ, a n = m :=
        fun m hm1 hm => ih m hm hm1
      obtain ⟨N₀, hN₀⟩ := exists_threshold_of_prefix_covered hinj ha.1 y hcov
      have hgt : ∀ n : ℕ, N₀ ≤ n → y < a n :=
        fun n hn => lt_of_le_of_ne (hN₀ n hn) (hno n).symm
      obtain ⟨n, hn, hunblk⟩ := h2 a ha hinj hbound y N₀ (by omega) hcov hno hgt
      obtain ⟨S, hSsub, hSne, hSeval⟩ := lagrange_blocker_of_lt ha hy1 (hgt n hn)
      have hScard : 2 ≤ S.card := card_ge_two_of_lagrange_blocker hSne hno hSeval
      exact hunblk S hSsub hScard hSeval

end OMA.R_oeis_a300002_R2
