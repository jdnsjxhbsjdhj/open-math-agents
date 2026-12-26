import OMAStatements.S_mo_343522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_343522.main := by
  intro p _ L _ _ d
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro h
      have hcont : Continuous (fun a : ℤ_[p] => algebraMap ℚ_[p] L (a : ℚ_[p])) :=
        (continuous_algebraMap ℚ_[p] L).comp continuous_subtype_val
      have hc : IsClosed (Set.range (fun a : ℤ_[p] => algebraMap ℚ_[p] L (a : ℚ_[p]))) :=
        (isCompact_range hcont).isClosed
      have key : ∀ i, ∃ a : ℤ_[p], x i = algebraMap ℚ_[p] L (a : ℚ_[p]) := by
        intro i
        have hm : x i ∈ closure (Set.range (fun a : ℤ_[p] => algebraMap ℚ_[p] L (a : ℚ_[p]))) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
          obtain ⟨a, ha⟩ := h n
          refine ⟨_, ⟨a i, rfl⟩, ?_⟩
          rw [dist_eq_norm]
          exact lt_of_le_of_lt (ha i) hn
        rw [hc.closure_eq] at hm
        obtain ⟨a, ha⟩ := hm
        exact ⟨a, ha.symm⟩
      choose a ha using key
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩ n
      refine ⟨a, fun i => ?_⟩
      rw [ha i, sub_self, norm_zero]
      positivity
  · rintro n x ⟨a, ha⟩
    refine ⟨a, fun i => (ha i).trans ?_⟩
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    apply zpow_le_zpow_right₀ hp
    push_cast
    omega
  · intro n a b
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
  · intro n
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, mul_comm]
