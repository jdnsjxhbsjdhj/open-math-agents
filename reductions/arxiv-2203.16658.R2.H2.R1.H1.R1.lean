import OMAReductions.R_arxiv_2203_16658_R2_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2203_16658_R2_H2_R1_H1_R1

open OMA.S_arxiv_2203_16658

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 5 ≤ n → ∀ B : Set (Fin n → ℤ),
    (∀ v ∈ B, ∃ l : List (Fin n), l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
        ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
          ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum = v) →
    (∀ l : List (Fin n), l.Nodup → (∀ a, a ∈ l) →
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
        ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
          ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum ∈ B) →
    ¬ ((∃ i : Fin n, Pi.single i (1 : ℤ) ∈ AddSubgroup.closure B) ∨
      ∃ i j : Fin n, i ≠ j ∧
        Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) ∈ AddSubgroup.closure B) →
    ∃ w : (Fin n → ℤ) →+ ℤ, (∀ v ∈ B, w v = 0) ∧
      ∃ i : Fin n, w (Pi.single i (1 : ℤ)) ≠ 0

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 5 ≤ n → ∀ B : Set (Fin n → ℤ),
    (∀ v ∈ B, ∃ l : List (Fin n), l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
        ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
          ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum = v) →
    (∀ l : List (Fin n), l.Nodup → (∀ a, a ∈ l) →
      ∃ i j : ℕ, i < j ∧ j ≤ l.length ∧ ¬ (i = 0 ∧ j = l.length) ∧
        ((l.take j).map (fun a => Pi.single a (1 : ℤ))).sum -
          ((l.take i).map (fun a => Pi.single a (1 : ℤ))).sum ∈ B) →
    ¬ ((∃ i : Fin n, Pi.single i (1 : ℤ) ∈ AddSubgroup.closure B) ∨
      ∃ i j : Fin n, i ≠ j ∧
        Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) ∈ AddSubgroup.closure B) →
    ∃ w : (Fin n → ℤ) →+ ℤ, (∀ v ∈ B, w v = 0) ∧
      ∃ i : Fin n, w (Pi.single i (1 : ℤ)) ≠ 0

theorem main : H1 → H2 → OMA.R_arxiv_2203_16658_R2_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2203_16658_R2_H2_R1_H1_R1
