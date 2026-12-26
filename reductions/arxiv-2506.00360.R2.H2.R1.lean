import OMAReductions.R_arxiv_2506_00360_R2

/-!
Split tail 4 ≤ n at n = 304.
-/

namespace OMA.R_arxiv_2506_00360_R2_H2_R1

open OMA.S_arxiv_2506_00360 Equiv

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ T : Set (SymmetricGroup n),
    (T = insert 1 (transpositions n) ∨ T = transpositions n) →
    ∃ (m : ℕ) (f0 : Fin n → Fin m),
      (∃ g : SymmetricGroup n, g ≠ 1 ∧ Perm.sign g = 1 ∧ f0 ∘ ⇑g = f0) ∧
      ∀ ν : (Fin n → Fin m) → ℤˣ → ℕ, ¬ ∀ (f : Fin n → Fin m) (s : ℤˣ),
        ∑ᶠ (t : SymmetricGroup n) (_ : t ∈ T), ν (f ∘ ⇑t) ((Perm.sign t)⁻¹ * s) =
          {g : SymmetricGroup n | f ∘ ⇑g = f0 ∧ Perm.sign g = s}.ncard

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ T : Set (SymmetricGroup n),
    (T = insert 1 (transpositions n) ∨ T = transpositions n) →
    ∃ (m : ℕ) (f0 : Fin n → Fin m),
      (∃ g : SymmetricGroup n, g ≠ 1 ∧ Perm.sign g = 1 ∧ f0 ∘ ⇑g = f0) ∧
      ∀ ν : (Fin n → Fin m) → ℤˣ → ℕ, ¬ ∀ (f : Fin n → Fin m) (s : ℤˣ),
        ∑ᶠ (t : SymmetricGroup n) (_ : t ∈ T), ν (f ∘ ⇑t) ((Perm.sign t)⁻¹ * s) =
          {g : SymmetricGroup n | f ∘ ⇑g = f0 ∧ Perm.sign g = s}.ncard

theorem main : H1 → H2 → OMA.R_arxiv_2506_00360_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2506_00360_R2_H2_R1
