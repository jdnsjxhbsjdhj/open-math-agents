import OMAReductions.R_Erdos985_erdos_985_R2

namespace OMA.R_Erdos985_erdos_985_R2_H3_R1

/-- Finite certificates using integer comparisons and modular exponentiation. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 2791 < p → p ≤ 1000000 →
    ∃ q ∈ Finset.range p, q.Prime ∧ (q + 2)^2 < p ∧ (∀ r ∈ (p - 1).primeFactors, (q : ZMod p) ^ ((p - 1) / r) ≠ 1)

open scoped Classical in
/-- A quantitative first-order sieve estimate under GRH. The core S can be
chosen to absorb small factors for which a direct union bound loses too much.
Each remaining error term counts failure at just one additional factor. -/
def H2 : Prop :=
  (∀ (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2) →
  ∀ p : ℕ, p.Prime → 1000000 < p →
    ∃ S ⊆ (p - 1).primeFactors,
      let A := (Finset.range p).filter fun a =>
        IsPrimePow a ∧ (a + 2)^2 < p ∧
          (∀ r ∈ S, (a : ZMod p) ^ ((p - 1) / r) ≠ 1)
      Real.sqrt p / (Real.log p)^2 +
      (∑ r ∈ (p - 1).primeFactors \ S, ∑ a ∈ A,
        if (a : ZMod p) ^ ((p - 1) / r) = 1 then (1 : ℝ) else 0) ≤
      ∑ _a ∈ A, (1 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos985_erdos_985_R2.H3 := by
  classical
  intro small large grh p hp hbound
  have cert : ∃ q : ℕ, q.Prime ∧ (q + 2)^2 < p ∧ (∀ r ∈ (p - 1).primeFactors, (q : ZMod p) ^ ((p - 1) / r) ≠ 1) := by
    by_cases h : p ≤ 1000000
    · obtain ⟨q, _, hq⟩ := small p hp hbound h
      exact ⟨q, hq⟩
    obtain ⟨S, _, hsum⟩ := large grh p hp (by omega)
    let A := (Finset.range p).filter fun a =>
      IsPrimePow a ∧ (a + 2)^2 < p ∧
        (∀ r ∈ S, (a : ZMod p) ^ ((p - 1) / r) ≠ 1)
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpos : 0 < Real.sqrt p / (Real.log p)^2 :=
      div_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos (Real.log_pos hp') _)
    have good : ∃ a ∈ A, (∀ r ∈ (p - 1).primeFactors, (a : ZMod p) ^ ((p - 1) / r) ≠ 1) := by
      by_contra! bad
      apply (lt_of_lt_of_le (lt_add_of_pos_left _ hpos) hsum).not_ge
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro a ha
      have core := (Finset.mem_filter.mp ha).2.2.2
      have fail := bad a ha
      obtain ⟨r, hr, he⟩ := fail
      have mem := Finset.mem_sdiff.mpr ⟨hr, fun hs => core r hs he⟩
      exact le_trans (by simp [he] : (1 : ℝ) ≤ if (a : ZMod p) ^ ((p - 1) / r) = 1 then (1 : ℝ) else 0)
        (Finset.single_le_sum (f := fun t => if (a : ZMod p) ^ ((p - 1) / t) = 1 then (1 : ℝ) else 0)
          (fun t _ => by split <;> norm_num) mem)
    obtain ⟨a, ha, hall⟩ := good
    obtain ⟨hpow, hcut, _⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨q, k, hq, hk, rfl⟩ := ((isPrimePow_nat_iff a).mp hpow)
    have hle : q ≤ q ^ k := Nat.le_self_pow (by omega) q
    refine ⟨q, hq, lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right hle 2) 2) hcut, ?_⟩
    intro r hr he
    apply hall r hr
    rw [Nat.cast_pow, pow_right_comm, he, one_pow]
  obtain ⟨q, hq, hc, ht⟩ := cert
  have hl : (q : ℝ) + 2 < Real.sqrt p := by
    apply Real.lt_sqrt_of_sq_lt
    exact_mod_cast hc
  have hqp : q < p := by nlinarith
  letI : Fact p.Prime := ⟨hp⟩
  have hn : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hq.pos hqp
  refine ⟨q, hq, by linarith, orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one hn) ?_⟩
  intro r hr hd
  exact ht r (Nat.mem_primeFactors.mpr ⟨hr, hd, by omega⟩)

end OMA.R_Erdos985_erdos_985_R2_H3_R1
