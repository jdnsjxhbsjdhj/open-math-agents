import OMAReductions.R_oeis_a036685_R1_H2_R1
import Mathlib

open OMA.S_oeis_a036685

private lemma nat_xor_zero_iff (x y : ℕ) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun z : ℕ => z.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit, bne_eq_false_iff_eq] at hi
    exact hi
  · rintro rfl
    apply Nat.eq_of_testBit_eq
    intro i
    simp

theorem OMA.solution : OMA.R_oeis_a036685_R1_H2_R1.H1 := by
  constructor
  · intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · intro g hg n
    let S : Set ℕ := {m : ℕ | ∀ a b : ℕ, 1 ≤ a → a < b → a + b = n → (g a ^^^ g b) ≠ m}
    have hgn : g n = sInf S := hg n
    have hne : S.Nonempty := by
      let P := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
      let M := 1 + ∑ p ∈ P, (g p.1 ^^^ g p.2)
      refine ⟨M, fun a b ha1 hab hsum hEq => ?_⟩
      have hmem : (a, b) ∈ P :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hle : (g a ^^^ g b) ≤ ∑ p ∈ P, (g p.1 ^^^ g p.2) :=
        Finset.single_le_sum (f := fun p : ℕ × ℕ => g p.1 ^^^ g p.2) (fun _ _ => Nat.zero_le _) hmem
      omega
    rw [hgn]
    constructor
    · intro h0 a b ha1 hab hsum heq
      have hmem0 : (0 : ℕ) ∈ S := h0 ▸ Nat.sInf_mem hne
      exact hmem0 a b ha1 hab hsum ((nat_xor_zero_iff (g a) (g b)).mpr heq)
    · intro hall
      have h0S : (0 : ℕ) ∈ S := fun a b ha1 hab hsum hxor =>
        hall a b ha1 hab hsum ((nat_xor_zero_iff (g a) (g b)).mp hxor)
      exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0S)
