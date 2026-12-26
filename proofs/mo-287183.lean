import OMAStatements.S_mo_287183
import Mathlib

open OMA.S_mo_287183

theorem OMA.solution : type_of% @OMA.S_mo_287183.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Finite-group transfer averaging projection over Q
    intro Q _ _ V _ _ ρ
    have hcard_ne : (Fintype.card Q : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
    have hinv : ∀ g : Q, ∀ v : V, ρ g (transferOp ρ v) = transferOp ρ v := by
      intro g v
      unfold transferOp
      rw [map_smul, map_sum]
      congr 1
      have hmul : (∑ h : Q, ρ g (ρ h v)) = ∑ h : Q, ρ (g * h) v :=
        Finset.sum_congr rfl fun h _ => by rw [map_mul]; rfl
      rw [hmul]
      exact Equiv.sum_comp (Equiv.mulLeft g) (fun k : Q => ρ k v)
    refine ⟨hinv, ?_, ?_⟩
    · intro v
      unfold transferOp
      have hsum : (∑ g : Q, ρ g (transferOp ρ v)) = ∑ _ : Q, transferOp ρ v :=
        Finset.sum_congr rfl fun g _ => hinv g v
      unfold transferOp at hsum
      rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
          smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    · intro v
      constructor
      · intro hv g
        rw [← hv]; exact hinv g v
      · intro hfix
        unfold transferOp
        have hsum : (∑ g : Q, ρ g v) = ∑ _ : Q, v := Finset.sum_congr rfl fun g _ => hfix g
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ,
            smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  · -- (2) Trivial action invariant sets for finite-index subgroup
    intro Γ _ Γ' V _ _ ρ htriv
    constructor <;> (ext v; simp [htriv])
  · -- (3) Atiyah-Bott Poincare series product identity
    intro g n t hn _
    have hsplit : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
      ext k; simp [Finset.mem_Icc]; omega
    have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by simp [Finset.mem_Icc]; omega
    have hprod_eq : (∏ k ∈ Finset.Icc 1 n, (1 - t ^ (2 * k))⁻¹) *
        (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹) =
        ((∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k)) ^ 2) * (1 - t ^ (2 * n)))⁻¹ := by
      rw [hsplit, Finset.prod_insert hnotmem]
      have hsq : (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹) *
          (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹) =
          (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k)) ^ 2)⁻¹ := by
        rw [← Finset.prod_mul_distrib]
        have h1 : ∀ s : Finset ℕ,
            (∏ k ∈ s, (1 - t ^ (2 * k))⁻¹ * (1 - t ^ (2 * k))⁻¹) =
            (∏ k ∈ s, (1 - t ^ (2 * k)) ^ 2)⁻¹ := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, mul_inv, sq, mul_inv]
        exact h1 _
      calc (1 - t ^ (2 * n))⁻¹ * (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹) *
            (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹)
          = (1 - t ^ (2 * n))⁻¹ *
            ((∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹) *
             (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k))⁻¹)) := by ring
        _ = (1 - t ^ (2 * n))⁻¹ * (∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k)) ^ 2)⁻¹ := by
            rw [hsq]
        _ = ((∏ k ∈ Finset.Icc 1 (n - 1), (1 - t ^ (2 * k)) ^ 2) * (1 - t ^ (2 * n)))⁻¹ := by
            rw [mul_inv, mul_comm]
    rw [mul_assoc, hprod_eq, div_eq_mul_inv]
  · -- (4) Total Betti sum and real dimension of U(n)^{2g}
    intro g n
    constructor
    · rw [Finset.prod_const, Nat.card_Icc]
      have hc : n + 1 - 1 = n := by omega
      rw [hc, ← pow_mul]
    · ring
