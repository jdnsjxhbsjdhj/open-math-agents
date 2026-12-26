import OMAReductions.R_AndrewsCurtis_andrews_curtis_conjecture_R3

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3_H1_R1

open AndrewsCurtis Function Relation Subgroup

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → ∀ r : RelatorTuple n, NormallyGenerates r →
    ∃ (s : RelatorTuple n) (m : ℕ) (e : Fin m → Fin n)
      (p : FreeGroup (Fin n) →* FreeGroup (Fin m)),
      Equivalent r s ∧ 2*m ≤ n ∧ Injective e ∧
      (∀ i, p (FreeGroup.of (e i)) = FreeGroup.of i) ∧
      p.ker ≤ normalClosure (FreeGroup.of '' (Set.range e)ᶜ) ∧
      NormallyGenerates (fun i => p (s (e i))) ∧
      ∀ j ∉ Set.range e, (s j)⁻¹ * FreeGroup.of j ∈ normalClosure (Set.range (s ∘ e))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ r : RelatorTuple n, NormallyGenerates r →
    ∃ (s : RelatorTuple n) (m : ℕ) (e : Fin m → Fin n)
      (p : FreeGroup (Fin n) →* FreeGroup (Fin m)),
      Equivalent r s ∧ 2*m ≤ n ∧ Injective e ∧
      (∀ i, p (FreeGroup.of (e i)) = FreeGroup.of i) ∧
      p.ker ≤ normalClosure (FreeGroup.of '' (Set.range e)ᶜ) ∧
      NormallyGenerates (fun i => p (s (e i))) ∧
      ∀ j ∉ Set.range e, (s j)⁻¹ * FreeGroup.of j ∈ normalClosure (Set.range (s ∘ e))

theorem main : H1 → H2 → OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_AndrewsCurtis_andrews_curtis_conjecture_R3_H1_R1
