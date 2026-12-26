import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1

namespace OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1

open scoped Classical

/-- Extract the primes of odd valuation from the powerful product.
Each such prime occurs at least three times. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Nat.Powerful n → Nat.Powerful (n + 1) →
    ∃ d y : ℕ, Squarefree d ∧ n * (n + 1) = d ^ 3 * y ^ 2

/-- Gap for a fixed Pell equation. Dividing two positive units of norm one
gives another unit whose real part is an integer at least two. -/
def H2 : Prop :=
  ∀ d a b u v : ℕ, 0 < a → a < b →
    a * (a + 1) = d * u ^ 2 → b * (b + 1) = d * v ^ 2 → 2 * a ≤ b

/-- Count only distinct squarefree coefficients admitting a small solution
of X² - d³ Y² = 1 with X odd and Y even, ignoring multiplicities. -/
def H3 : Prop :=
  ∃ k M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ S : Finset ℕ, S.card ≤ m ^ k ∧
      ∀ d n y : ℕ, Squarefree d → 0 < n → n ≤ 2 ^ m →
        n * (n + 1) = d ^ 3 * y ^ 2 → d ∈ S

theorem main : H1 → H2 → H3 → OMA.R_Erdos365_erdos_365_parts_ii_R1.H2 := by
  rintro rep gap ⟨k, M, bound⟩
  refine ⟨k + 2, max M 2, fun m hm => ?_⟩
  obtain ⟨S, hS, cover⟩ := bound m (by omega)
  let A := (Finset.Icc 1 (2 ^ m)).filter (fun n : ℕ =>
    Nat.Powerful n ∧ Nat.Powerful (n + 1))
  have facts (n : ℕ) (hn : n ∈ A) :
      (1 ≤ n ∧ n ≤ 2 ^ m) ∧ Nat.Powerful n ∧ Nat.Powerful (n + 1) := by
    simpa only [A, Finset.mem_filter, Finset.mem_Icc] using hn
  have exists_rep (n : ℕ) (hn : n ∈ A) :
      ∃ d y : ℕ, d ∈ S ∧ n * (n + 1) = d ^ 3 * y ^ 2 := by
    obtain ⟨⟨hp, hu⟩, h, h'⟩ := facts n hn
    obtain ⟨d, y, hd, e⟩ := rep n hp h h'
    exact ⟨d, y, cover d n y hd hp hu e, e⟩
  choose! D Y hD hY using exists_rep
  have sep (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hab : a < b)
      (e : D a = D b) (l : Nat.log 2 a = Nat.log 2 b) : False := by
    have hp := (facts a ha).1.1
    have eq := hY a ha
    rw [e] at eq
    have g := gap (D b ^ 3) a b (Y a) (Y b) hp hab eq (hY b hb)
    have ub := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
    rw [← l, pow_succ] at ub
    have lb := Nat.pow_log_le_self 2 (show a ≠ 0 by omega)
    omega
  calc
    A.card ≤ (S ×ˢ Finset.range (m + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n => (D n, Nat.log 2 n))
      · intro n hn
        have hl := Nat.log_mono_right (b := 2) (facts n hn).1.2
        rw [Nat.log_pow (by decide : 1 < 2)] at hl
        exact Finset.mem_product.mpr ⟨hD n hn, Finset.mem_range.mpr (by dsimp; omega)⟩
      · intro a ha b hb he
        obtain ⟨e, l⟩ := Prod.mk.inj he
        rcases lt_trichotomy a b with h | h | h
        · exact (sep a b ha hb h e l).elim
        · exact h
        · exact (sep b a hb ha h e.symm l.symm).elim
    _ ≤ m ^ (k + 2) := by
      rw [Finset.card_product, Finset.card_range, pow_add]
      exact Nat.mul_le_mul hS (by have : 2 ≤ m := by omega
                                  nlinarith)

end OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1
