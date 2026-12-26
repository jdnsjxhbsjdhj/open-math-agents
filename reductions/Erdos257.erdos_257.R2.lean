import FormalConjectures.ErdosProblems.«257»

/-!
# Even-Subsequence vs. Cofinite-Odd Split for Erdős Problem 257 (`R2`)

Splits `Erdos257.erdos_257` for any infinite set `A : Set ℕ` into:
- `H1`: `A` contains infinitely many even integers (`(A ∩ {n | Even n}).Infinite`).
- `H2`: `A` contains only finitely many even integers (hence infinitely many odd integers,
  unconditionally proved via `A ⊆ (A ∩ {n | Even n}) ∪ (A ∩ {n | Odd n})`).
-/

namespace OMA.R_Erdos257_erdos_257_R2

/-- Infinite sets containing infinitely many even integers in Erdős Problem 257. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (A ∩ {n : ℕ | Even n}).Infinite →
    Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1))

/-- Infinite sets with finitely many even elements and infinitely many odd elements. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (A ∩ {n : ℕ | Even n}).Finite → (A ∩ {n : ℕ | Odd n}).Infinite →
    Irrational (∑' n : A, (1 : ℝ) / (2 ^ n.1 - 1))

theorem main : H1 → H2 → type_of% @Erdos257.erdos_257 := by
  intro h1 h2 A hA
  by_cases hev : (A ∩ {n : ℕ | Even n}).Infinite
  · exact h1 A hev
  · have hfin : (A ∩ {n : ℕ | Even n}).Finite := Set.not_infinite.mp hev
    have hodd : (A ∩ {n : ℕ | Odd n}).Infinite := by
      intro hoddFin
      apply hA
      have hsub : A ⊆ (A ∩ {n : ℕ | Even n}) ∪ (A ∩ {n : ℕ | Odd n}) := by
        intro n hn
        rcases Nat.even_or_odd n with he | ho
        · exact Or.inl ⟨hn, he⟩
        · exact Or.inr ⟨hn, ho⟩
      exact (hfin.union hoddFin).subset hsub
    exact h2 A hfin hodd

end OMA.R_Erdos257_erdos_257_R2
