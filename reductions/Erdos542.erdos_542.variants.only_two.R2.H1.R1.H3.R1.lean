import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1

/-!
Minimize the small composite in a counterexample at fixed n. For each smaller
candidate d, delete exactly the tail elements whose multiples meet those of d.
If the deleted mass is at most 1/d - 1/a, inserting d preserves the violation.
For d ≤ 5 we may even delete n, since the small cases need no endpoint.
-/

namespace OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H3_R1

open OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1

/-- The known case with denominator 5, needed only from 36 on. -/
def H1 : Prop :=
  ∀ (n : ℕ) (B : Finset ℕ), 36 ≤ n → Erdos542.IsLcmFree n B → 5 ∈ B →
    (∑ b ∈ B, (1 : ℝ) / b) ≤ 1

/-- Only tails with a strict lower bound on every eligible deletion cost remain. -/
def H2 : Prop :=
  ∀ (n a : ℕ) (T : Finset ℕ), 6 ≤ a → ¬ a.Prime → a * a ≤ n →
    Erdos542.IsLcmFree n T → n ∈ T → (∀ b ∈ T, n < Nat.lcm a b) →
    (∀ d : ℕ, 2 ≤ d → d < a → (d ≤ 5 ∨ (6 ≤ d ∧ ¬ d.Prime ∧ n < Nat.lcm d n)) →
      (1 : ℝ) / d - 1 / a <
        ∑ b ∈ T.filter (fun b => Nat.lcm d b ≤ n), (1 : ℝ) / b) →
    (∑ b ∈ T, (1 : ℝ) / b) ≤ 1 - 1 / a

theorem main : H1 → H2 → OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1.H3 := by
  intro five tail n a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro A hn hA hnA hcomp ha haA hsq
    have hn36 : 36 ≤ n := (Nat.mul_le_mul ha ha).trans hsq
    have han : a < n := by nlinarith
    let T := A.erase a
    have sub : T ⊆ A := Finset.erase_subset _ _
    have free : Erdos542.IsLcmFree n T :=
      ⟨fun _ hb => hA.1 (sub hb), fun _ hb _ hc ne => hA.2 (sub hb) (sub hc) ne⟩
    have nt : n ∈ T := Finset.mem_erase.mpr ⟨han.ne', hnA⟩
    have sep : ∀ b ∈ T, n < Nat.lcm a b := fun _ hb =>
      hA.2 haA (sub hb) (Finset.mem_erase.mp hb).1.symm
    rw [← Finset.add_sum_erase A _ haA]
    change (1 : ℝ) / a + (∑ b ∈ T, (1 : ℝ) / b) ≤ 1
    by_contra! bad
    suffices bound : (∑ b ∈ T, (1 : ℝ) / b) ≤ 1 - 1 / a by linarith
    apply tail n a T ha hcomp hsq free nt sep
    intro d hd hda eligible
    let S := T.filter (fun b => ¬ Nat.lcm d b ≤ n)
    let B := insert d S
    have keep : ∀ b ∈ S, b ∈ T ∧ n < Nat.lcm d b := by
      intro b hb
      exact ⟨(Finset.mem_filter.mp hb).1, lt_of_not_ge (Finset.mem_filter.mp hb).2⟩
    have dn : d ≤ n := by omega
    have outside : d ∉ S := by
      intro h
      have := (keep d h).2
      rw [Nat.lcm_self] at this
      exact (not_lt_of_ge dn) this
    have db : d ∈ B := Finset.mem_insert_self _ _
    have fb : Erdos542.IsLcmFree n B := by
      constructor
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_Icc.mpr ⟨by omega, dn⟩
        · exact free.1 (keep x hx).1
      · intro x hx y hy ne
        rcases Finset.mem_insert.mp hx with rfl | hx <;>
          rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (ne rfl).elim
        · exact (keep _ hy).2
        · rw [Nat.lcm_comm]
          exact (keep _ hx).2
        · exact free.2 (keep _ hx).1 (keep _ hy).1 ne
    have bound : (∑ b ∈ B, (1 : ℝ) / b) ≤ 1 := by
      rcases eligible with small | ⟨large, np, hkeep⟩
      · interval_cases d
        · exact TwoThree.two_mem (by omega) fb db
        · have hb := TwoThree.three_mem_bound fb db
          have hnum := three_numeric n hn
          rw [← Finset.add_sum_erase B _ db]
          rw [show (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 by norm_num]
          linarith
        · have hq := Four.four_mem hn fb db
          have hc : (∑ b ∈ B, (1 : ℝ) / b) = ((∑ b ∈ B, (1 : ℚ) / b : ℚ) : ℝ) := by
            push_cast
            rfl
          rw [hc]
          exact_mod_cast hq
        · exact five n B hn36 fb db
      · exact ih d hda B hn fb (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨nt, not_le.mpr hkeep⟩)) np (by omega) db
          ((Nat.mul_le_mul hda.le hda.le).trans hsq)
    rw [show B = insert d S from rfl, Finset.sum_insert outside] at bound
    have splitSum := Finset.sum_filter_add_sum_filter_not T
      (fun b => Nat.lcm d b ≤ n) (fun b => (1 : ℝ) / b)
    dsimp only [S] at bound
    linarith

end OMA.R_Erdos542_erdos_542_variants_only_two_R2_H1_R1_H3_R1
