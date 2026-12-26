import OMAReductions.R_mo_509392_R1

/-!
Split H1 at K = 300.
-/

namespace OMA.R_mo_509392_R1_H1_R1

open OMA.S_mo_509392
open scoped Classical

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∃ C : ℕ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
  ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q) →
    (((Finset.range n ×ˢ Finset.range n).filter fun p => m p=p).card≤K) →
    ∃ b : ℕ, ∃ l : List Cell, (∀ p∈l, onBoard n p ∧ m p≠p ∧ (p.1+p.2)%2=b) ∧
      l.Nodup ∧ l.IsChain (fun p q => adjacent (m p) q) ∧ n^2≤C*l.length

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∃ C : ℕ, 0<C ∧ ∃ N : ℕ, ∀ n : ℕ, N≤n →
  ∀ m : Cell → Cell, packing n m →
    (∀ p q, onBoard n p → onBoard n q → m p=p → m q=q → ¬ adjacent p q) →
    (((Finset.range n ×ˢ Finset.range n).filter fun p => m p=p).card≤K) →
    ∃ b : ℕ, ∃ l : List Cell, (∀ p∈l, onBoard n p ∧ m p≠p ∧ (p.1+p.2)%2=b) ∧
      l.Nodup ∧ l.IsChain (fun p q => adjacent (m p) q) ∧ n^2≤C*l.length

theorem main : H1 → H2 → OMA.R_mo_509392_R1.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_mo_509392_R1_H1_R1
