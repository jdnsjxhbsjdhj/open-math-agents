import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1_H1_R1

-- Only repeated prime factors need a multiplicity check once smoothness is known.
def H1 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ p : ℕ, p.Prime → p ∣ n.factorial.sqrt + 1 →
    p ≤ n ∧ (2 ≤ (n.factorial.sqrt + 1).factorization p →
      (n.factorial.sqrt + 1).factorization p ≤ n.factorial.factorization p)

-- A general divisibility criterion independent of the square root.
def H2 : Prop :=
  ∀ n d : ℕ, d ≠ 0 →
    (∀ p : ℕ, p.Prime → p ∣ d →
      p ≤ n ∧ (2 ≤ d.factorization p → d.factorization p ≤ n.factorial.factorization p)) →
    d ∣ n.factorial

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1.H1 := by
  intro hlocal hdiv N
  obtain ⟨n, hn, hp⟩ := hlocal (N + 1)
  let s := n.factorial.sqrt
  obtain ⟨q, hq⟩ := hdiv n (s + 1) (Nat.succ_ne_zero _) hp
  have hlo : s * s ≤ n.factorial := Nat.sqrt_le _
  have hhi : n.factorial < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hle : q ≤ s := by
    by_contra! h
    exact (not_le_of_gt hhi) (hq ▸ Nat.mul_le_mul_left (s + 1) h)
  have hge : s ≤ q := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (s + 1) (show q + 1 ≤ s from h)
    nlinarith
  have he := Nat.le_antisymm hle hge
  refine ⟨n, by omega, s, s + 1, by omega, ?_, ?_, by omega⟩
  · simp [Nat.Coprime]
  · rw [hq, he, Nat.mul_comm]

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1_H1_R1
