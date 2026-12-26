import OMAReductions.R_Erdos1056_erdos_1056_R1

/-! A fourth interval at 17 and a sufficient moment bound for longer chains. -/

namespace OMA.R_Erdos1056_erdos_1056_R1_H3_R2

open Erdos1056 Finset

-- Prepend the singleton {1} to Makowski's three intervals.
def H1 : Prop := AllModProdEqualsOne 17 ![1, 2, 6, 12, 16]

-- A fixed-order moment estimate averaged over primes up to some cutoff.
-- Each summand counts ordered k³-tuples with a common factorial residue.
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ N : ℕ,
    (∑ p ∈ (range N).filter Nat.Prime, p * k ^ (k ^ 3)) <
    ∑ p ∈ (range N).filter Nat.Prime,
      ∑ r ∈ range p, ((range p).filter fun n => Nat.factorial n % p = r).card ^ (k ^ 3)

theorem small : H1 := by
  unfold H1 AllModProdEqualsOne
  decide

theorem main : H1 → H2 → OMA.R_Erdos1056_erdos_1056_R1.H3 := by
  intro h₁ h₂ k hk
  by_cases he : k = 4
  · subst k
    exact ⟨17, by decide, ![1, 2, 6, 12, 16], by decide, h₁⟩
  obtain ⟨N, hN⟩ := h₂ k (by omega)
  have big : ∃ p : ℕ, p.Prime ∧ ∃ r : ℕ, k < ((range p).filter fun n => Nat.factorial n % p = r).card := by
    by_contra! h
    apply hN.not_ge
    refine sum_le_sum fun p hp => ?_
    calc
      _ ≤ ∑ _r ∈ range p, k ^ (k ^ 3) :=
        sum_le_sum fun r _ => Nat.pow_le_pow_left (h p (mem_filter.mp hp).2 r) _
      _ = _ := by simp
  obtain ⟨p, hp, r, hr⟩ := big
  obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (show k + 1 ≤ _ from hr)
  let q := s.orderEmbOfFin hc
  have info (i : Fin (k + 1)) : q i < p ∧ Nat.factorial (q i) % p = r := by
    simpa using hs (s.orderEmbOfFin_mem hc i)
  refine ⟨p, hp, fun i => q i + 1, fun _ _ h => Nat.succ_lt_succ (q.strictMono h), ?_⟩
  intro i
  have hi : i.castSucc < i.castSucc + 1 := by
    rw [Fin.lt_def, Fin.val_add_one_of_lt (Fin.castSucc_lt_last i)]
    exact Nat.lt_succ_self _
  have hq := q.strictMono hi
  have eq : Nat.factorial (q (i.castSucc + 1)) ≡ Nat.factorial (q i.castSucc) [MOD p] :=
    (info _).2.trans (info _).2.symm
  apply Nat.ModEq.cancel_left_of_coprime (hp.coprime_factorial_of_lt (info i.castSucc).1)
  rw [mul_one, ← Finset.prod_Ico_id_eq_factorial,
    Finset.prod_Ico_consecutive _ (by omega) (Nat.succ_le_succ hq.le),
    Finset.prod_Ico_id_eq_factorial, Finset.prod_Ico_id_eq_factorial]
  exact eq

end OMA.R_Erdos1056_erdos_1056_R1_H3_R2
