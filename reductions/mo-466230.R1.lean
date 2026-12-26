import OMAStatements.S_mo_466230
import Mathlib

-- Credit: @bigdegenenergy

/-!
Exact Reduction of Five-Twin-Prime Sums to Binary Twin-Prime Sums mod 6

Every lower twin prime `p` (where `p` and `p + 2` are both prime) satisfies either `p = 3` or
`p % 6 = 5`. For `n ≥ 23`, reducing `n` modulo 6 with the paired small-twin-prime prefixes
`([], [3, 3])`, `([3], [3, 3, 3])`, `([5], [11])`, `([3, 5], [3, 11])`, `([5, 5], [5, 11])`,
and `([3, 5, 5], [3, 5, 11])` reduces `OMA.S_mo_466230.main` without loss of generality to
showing that every `m ≥ 10` with `m % 6 = 4` satisfies `m = p + q` or `m - 6 = p + q` for
lower twin primes `p, q`.

We split this binary problem at the last known binary exception `m = 4204`:
* `H1`: finite verification for `10 ≤ m ≤ 4204` with `m % 6 = 4`.
* `H2`: asymptotic binary twin-prime sum property for `4204 < m` with `m % 6 = 4`.
-/

namespace OMA.R_mo_466230_R1
open OMA.S_mo_466230

/-- Finite range `10 ≤ m ≤ 4204`, `m % 6 = 4`: either `m` or `m - 6` is a sum of two lower twin primes. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m ≤ 4204 → m % 6 = 4 →
    (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m) ∨
    (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m - 6)

/-- Asymptotic range `4204 < m`, `m % 6 = 4`: either `m` or `m - 6` is a sum of two lower twin primes. -/
def H2 : Prop :=
  ∀ m : ℕ, 4204 < m → m % 6 = 4 →
    (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m) ∨
    (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m - 6)

lemma twin3 : Nat.Prime 3 ∧ Nat.Prime (3 + 2) := by norm_num
lemma twin5 : Nat.Prime 5 ∧ Nat.Prime (5 + 2) := by norm_num
lemma twin11 : Nat.Prime 11 ∧ Nat.Prime (11 + 2) := by norm_num
lemma twin17 : Nat.Prime 17 ∧ Nat.Prime (17 + 2) := by norm_num

lemma of_small {n : ℕ} (parts : List ℕ) (hlen : parts.length ≤ 5) (hsum : parts.sum = n)
    (htw : ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime) :
    ∃ l : List ℕ, l.length ≤ 5 ∧ l.sum = n ∧ ∀ p ∈ l, p.Prime ∧ (p + 2).Prime :=
  ⟨parts, hlen, hsum, htw⟩

lemma small_cases (n : ℕ) (h7 : 7 < n) (hle : n ≤ 22) :
    ∃ parts : List ℕ, parts.length ≤ 5 ∧ parts.sum = n ∧
      ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime := by
  interval_cases n
  · exact of_small [3, 5] (by decide) rfl (by simp [twin3, twin5])
  · exact of_small [3, 3, 3] (by decide) rfl (by simp [twin3])
  · exact of_small [5, 5] (by decide) rfl (by simp [twin5])
  · exact of_small [11] (by decide) rfl (by simp [twin11])
  · exact of_small [3, 3, 3, 3] (by decide) rfl (by simp [twin3])
  · exact of_small [3, 5, 5] (by decide) rfl (by simp [twin3, twin5])
  · exact of_small [3, 11] (by decide) rfl (by simp [twin3, twin11])
  · exact of_small [5, 5, 5] (by decide) rfl (by simp [twin5])
  · exact of_small [5, 11] (by decide) rfl (by simp [twin5, twin11])
  · exact of_small [17] (by decide) rfl (by simp [twin17])
  · exact of_small [3, 5, 5, 5] (by decide) rfl (by simp [twin3, twin5])
  · exact of_small [3, 5, 11] (by decide) rfl (by simp [twin3, twin5, twin11])
  · exact of_small [3, 17] (by decide) rfl (by simp [twin3, twin17])
  · exact of_small [5, 5, 11] (by decide) rfl (by simp [twin5, twin11])
  · exact of_small [11, 11] (by decide) rfl (by simp [twin11])

lemma of_prefix {n m : ℕ} (pref alt : List ℕ)
    (hpLen : pref.length ≤ 3) (haLen : alt.length ≤ 3)
    (hpSum : pref.sum + m = n) (haSum : alt.sum + (m - 6) = n)
    (hpTw : ∀ p ∈ pref, p.Prime ∧ (p + 2).Prime)
    (haTw : ∀ p ∈ alt, p.Prime ∧ (p + 2).Prime)
    (hm : (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m) ∨
          (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m - 6)) :
    ∃ parts : List ℕ, parts.length ≤ 5 ∧ parts.sum = n ∧
      ∀ p ∈ parts, p.Prime ∧ (p + 2).Prime := by
  rcases hm with ⟨p, q, hp, hp2, hq, hq2, hpq⟩ | ⟨p, q, hp, hp2, hq, hq2, hpq⟩
  · refine ⟨pref ++ [p, q], ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | rfl | rfl
      · exact hpTw x h
      · exact ⟨hp, hp2⟩
      · exact ⟨hq, hq2⟩
  · refine ⟨alt ++ [p, q], ?_, ?_, ?_⟩
    · simp; omega
    · simp; omega
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | rfl | rfl
      · exact haTw x h
      · exact ⟨hp, hp2⟩
      · exact ⟨hq, hq2⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_466230.main := by
  intro h1 h2 n h7
  by_cases hle : n ≤ 22
  · exact small_cases n h7 hle
  · have hAll : ∀ m : ℕ, 10 ≤ m → m % 6 = 4 →
        (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m) ∨
        (∃ p q : ℕ, p.Prime ∧ (p + 2).Prime ∧ q.Prime ∧ (q + 2).Prime ∧ p + q = m - 6) := by
      intro m hm10 hm6
      by_cases hm : m ≤ 4204
      · exact h1 m hm10 hm hm6
      · exact h2 m (by omega) hm6
    have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
    rcases (show n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 by omega)
      with hr | hr | hr | hr | hr | hr
    · exact of_prefix [3, 5] [3, 11] (by decide) (by decide)
        (by simp; omega) (by simp; omega)
        (by simp [twin3, twin5]) (by simp [twin3, twin11])
        (hAll (n - 8) (by omega) (by omega))
    · exact of_prefix [3] [3, 3, 3] (by decide) (by decide)
        (by simp; omega) (by simp; omega)
        (by simp [twin3]) (by simp [twin3])
        (hAll (n - 3) (by omega) (by omega))
    · exact of_prefix [5, 5] [5, 11] (by decide) (by decide)
        (by simp; omega) (by simp; omega)
        (by simp [twin5]) (by simp [twin5, twin11])
        (hAll (n - 10) (by omega) (by omega))
    · exact of_prefix [5] [11] (by decide) (by decide)
        (by simp; omega) (by simp; omega)
        (by simp [twin5]) (by simp [twin11])
        (hAll (n - 5) (by omega) (by omega))
    · exact of_prefix [] [3, 3] (by decide) (by decide)
        (by simp) (by simp; omega)
        (by simp) (by simp [twin3])
        (hAll n (by omega) hr)
    · exact of_prefix [3, 5, 5] [3, 5, 11] (by decide) (by decide)
        (by simp; omega) (by simp; omega)
        (by simp [twin3, twin5]) (by simp [twin3, twin5, twin11])
        (hAll (n - 13) (by omega) (by omega))

end OMA.R_mo_466230_R1
