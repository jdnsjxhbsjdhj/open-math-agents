import OMAStatements.S_mo_413729
import Mathlib

open OMA.S_mo_413729

private lemma dual_self_equiv (A : Type*) [CommRing A] :
    Nonempty (Module.Dual A A ≃ₗ[A] A) :=
  ⟨{ toFun := fun f => f 1
     invFun := fun r => LinearMap.mulLeft A r
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     left_inv := fun f => LinearMap.ext fun r => by
       have := map_smul f r 1; simpa [smul_eq_mul, mul_comm] using this.symm
     right_inv := fun r => mul_one r }⟩

theorem OMA.solution : type_of% @OMA.S_mo_413729.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ ω _ _ n
    refine ⟨fun i hi => ?_, ⟨Equiv.cast (by simp [shiftObj] : shiftObj k ω n n = ω)⟩⟩
    unfold shiftObj; rw [if_neg hi]; infer_instance
  · intro k _ n H _ _ _ pair hndL hndR i
    let j : Fin (n + 1) := ⟨n - i.1, by omega⟩
    have hij : i.1 + j.1 = n := by dsimp [j]; omega
    have hLinj : Function.Injective (pair i j hij) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx; rw [LinearMap.mem_ker] at hx
      exact hndL i j hij x (fun y => LinearMap.congr_fun hx y)
    have hRinj : Function.Injective (pair i j hij).flip := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro y hy; rw [LinearMap.mem_ker] at hy
      exact hndR i j hij y (fun x => LinearMap.congr_fun hy x)
    have h1 : Module.finrank k (H i) ≤ Module.finrank k (H j) := by
      have := LinearMap.finrank_le_finrank_of_injective hLinj
      rwa [Subspace.dual_finrank_eq] at this
    have h2 : Module.finrank k (H j) ≤ Module.finrank k (H i) := by
      have := LinearMap.finrank_le_finrank_of_injective hRinj
      rwa [Subspace.dual_finrank_eq] at this
    exact le_antisymm h1 h2
  · intro n b
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ => ⟨n - i.1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i1 _ i2 _ heq
      have h : n - i1.1 = n - i2.1 := congrArg Fin.val heq
      exact Fin.ext (by have := i1.2; have := i2.2; omega)
    · intro j _
      exact ⟨⟨n - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; have := j.2; omega)⟩
    · intro i _
      have hi : n - (n - i.1) = i.1 := by have := i.2; omega
      have hfin : (⟨n - (n - i.1), by omega⟩ : Fin (n + 1)) = i := Fin.ext hi
      rw [hfin, ← mul_assoc, ← pow_add]
      congr 1
      have hpar : Even (n + (n - i.1)) ↔ Even i.1 := by
        have h1 : (n + (n - i.1)) % 2 = i.1 % 2 := by have := i.2; omega
        simp only [Nat.even_iff, h1]
      by_cases h : Even i.1
      · rw [h.neg_one_pow, (hpar.mpr h).neg_one_pow]
      · have ho1 : Odd i.1 := Nat.not_even_iff_odd.mp h
        have ho2 : Odd (n + (n - i.1)) := Nat.not_even_iff_odd.mp (fun he => h (hpar.mp he))
        rw [ho1.neg_one_pow, ho2.neg_one_pow]
  · intro n b hodd hsym
    have h1 : ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b i =
        (-1 : ℤ) ^ n * ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b ⟨n - i.1, by omega⟩ := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => ⟨n - i.1, by omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i1 _ i2 _ heq
        have h : n - i1.1 = n - i2.1 := congrArg Fin.val heq
        exact Fin.ext (by have := i1.2; have := i2.2; omega)
      · intro j _
        exact ⟨⟨n - j.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; have := j.2; omega)⟩
      · intro i _
        have hi : n - (n - i.1) = i.1 := by have := i.2; omega
        have hfin : (⟨n - (n - i.1), by omega⟩ : Fin (n + 1)) = i := Fin.ext hi
        rw [hfin, ← mul_assoc, ← pow_add]
        congr 1
        have hpar : Even (n + (n - i.1)) ↔ Even i.1 := by
          have h2 : (n + (n - i.1)) % 2 = i.1 % 2 := by have := i.2; omega
          simp only [Nat.even_iff, h2]
        by_cases h : Even i.1
        · rw [h.neg_one_pow, (hpar.mpr h).neg_one_pow]
        · have ho1 : Odd i.1 := Nat.not_even_iff_odd.mp h
          have ho2 : Odd (n + (n - i.1)) := Nat.not_even_iff_odd.mp (fun he => h (hpar.mp he))
          rw [ho1.neg_one_pow, ho2.neg_one_pow]
    have h2 : ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b ⟨n - i.1, by omega⟩ =
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1 * b i := by
      apply Finset.sum_congr rfl; intro i _; rw [← hsym i]
    rw [h2, hodd.neg_one_pow] at h1
    omega
  · intro R _ S
    exact ⟨dual_self_equiv R, dual_self_equiv (Localization S)⟩
