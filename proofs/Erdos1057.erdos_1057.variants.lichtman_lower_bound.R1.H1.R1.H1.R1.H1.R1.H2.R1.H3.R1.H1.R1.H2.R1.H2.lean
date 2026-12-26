-- Credit: @longvvy
import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
Elementary upper bound for the proper prime-power contribution to the Chebyshev function:
for every natural number `N ≥ 2`,
`∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), Λ(n) ≤ 4 * Real.sqrt N * Real.log N`.
-/

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro N hN
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime)
  let P : Finset ℕ := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  let T : Finset ℕ := P.biUnion (fun p => (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k))
  have hS_eq : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S ∩ T, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left (fun n hnS hnST => ?_)
    by_contra hne
    apply hnST
    rw [Finset.mem_inter]
    refine ⟨hnS, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hnS
    obtain ⟨⟨_, hnN⟩, hnp⟩ := hnS
    have hpp : IsPrimePow n := by
      by_contra h
      exact hne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnp
      exact hnp hp
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := (sq p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := hnN
    have hp_mem : p ∈ P :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_sqrt.mpr hp_sq⟩, hp⟩
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    exact Finset.mem_biUnion.mpr
      ⟨p, hp_mem, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le⟩, rfl⟩⟩
  have hterm_le : ∀ p ∈ P,
      ∑ n ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n ≤
        Real.log (N : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hcard_le : ((Finset.Icc 2 (Nat.log p N)).card : ℝ) ≤ (Nat.log p N : ℝ) := by
      have : (Finset.Icc 2 (Nat.log p N)).card ≤ Nat.log p N := by
        simp only [Nat.card_Icc]
        omega
      exact_mod_cast this
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    calc ∑ n ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n
        ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ _k ∈ Finset.Icc 2 (Nat.log p N), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk0 : k ≠ 0 := by
            have := (Finset.mem_Icc.mp hk).1
            omega
          exact (ArithmeticFunction.vonMangoldt_apply_pow hk0).trans
            (ArithmeticFunction.vonMangoldt_apply_prime hp_prime)
      _ = ((Finset.Icc 2 (Nat.log p N)).card : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_le hlogp_nn
      _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
      _ ≤ Real.log (N : ℝ) := by
          apply Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _)
          exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hP_card : (P.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : P.card ≤ Nat.sqrt N := by
      calc P.card ≤ (Finset.Icc 2 (Nat.sqrt N)).card := Finset.card_filter_le _ _
        _ ≤ Nat.sqrt N := by
            simp only [Nat.card_Icc]
            omega
    have h2 : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      have hsq' : (Nat.sqrt N : ℝ) * (Nat.sqrt N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
      linarith [sq (Nat.sqrt N : ℝ)]
    exact le_trans (by exact_mod_cast h1) h2
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hsqrtN_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg (N : ℝ)
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ S ∩ T, ArithmeticFunction.vonMangoldt n := hS_eq
    _ ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ P, ∑ n ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_nonneg P
          (fun p => (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k))
          ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hP_card hlogN_nn
    _ ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by nlinarith
