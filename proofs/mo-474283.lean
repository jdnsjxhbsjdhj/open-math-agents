import OMAStatements.S_mo_474283
import Mathlib

open OMA.S_mo_474283

theorem OMA.solution : type_of% @OMA.S_mo_474283.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Finite-dimensional homology dimension drop: finrank H + 2 * rank d = finrank E
    intro K _ E _ _ _ d hd
    have hle : LinearMap.range d ≤ LinearMap.ker d := by
      rintro _ ⟨x, rfl⟩
      change d (d x) = 0
      exact congr_arg (fun f : E →ₗ[K] E => f x) hd
    have hq := Submodule.finrank_quotient_add_finrank ((LinearMap.range d).submoduleOf (LinearMap.ker d))
    have hsub : Module.finrank K ((LinearMap.range d).submoduleOf (LinearMap.ker d)) =
        Module.finrank K (LinearMap.range d) := by
      exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)
    have hrn := LinearMap.finrank_range_add_finrank_ker d
    omega
  · -- (2) Euler characteristic invariance across bounded cochain complexes
    intro n C H r hH hlast hrn
    have hsum_diff : (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * H k) -
        (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * C k) =
        -(∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * r k) -
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ ((k : ℕ) + 1) * r k.castSucc) := by
      rw [← Finset.sum_sub_distrib]
      have h1 : ∀ k : Fin (n + 2),
          (-1 : ℤ) ^ (k : ℕ) * H k - (-1 : ℤ) ^ (k : ℕ) * C k =
          -((-1 : ℤ) ^ (k : ℕ) * r k) -
          (if hk : k.val = 0 then 0 else (-1 : ℤ) ^ (k : ℕ) * r ⟨k.val - 1, by omega⟩) := by
        intro k
        by_cases hlast_k : k.val = n + 1
        · have hk : k = ⟨n + 1, by omega⟩ := Fin.ext hlast_k
          rw [hk]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
          rw [hlast, hrn]; ring
        · have hlt : k.val < n + 1 := by omega
          have hk : k = (⟨k.val, hlt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
          have h := hH ⟨k.val, hlt⟩
          rw [← hk] at h
          by_cases hk0 : k.val = 0
          · simp only [hk0, ↓reduceIte, ↓reduceDIte] at h ⊢
            rw [h]; ring
          · simp only [hk0, ↓reduceIte, ↓reduceDIte] at h ⊢
            rw [h]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel]
      rfl
    have htel : (∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) * r k) +
        (∑ k : Fin (n + 1), (-1 : ℤ) ^ ((k : ℕ) + 1) * r k.castSucc) = 0 := by
      have hrn' : r (Fin.last (n + 1)) = 0 := hrn
      rw [Fin.sum_univ_castSucc, hrn', mul_zero, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Fin.val_castSucc, pow_succ]; ring
    linarith
  · -- (3) Frolicher inequality and E_1-degeneration criterion
    intro n b h hle
    constructor
    · constructor
      · intro heq
        by_contra hne
        push Not at hne
        obtain ⟨k0, hk0⟩ := hne
        have hlt : b k0 < h k0 := lt_of_le_of_ne (hle k0) hk0
        have := Finset.sum_lt_sum (fun k _ => hle k) ⟨k0, Finset.mem_univ k0, hlt⟩
        omega
      · intro heq; exact Finset.sum_congr rfl fun k _ => heq k
    · rintro ⟨k0, hk0⟩
      exact Finset.sum_lt_sum (fun k _ => hle k) ⟨k0, Finset.mem_univ k0, hk0⟩
  · -- (4) Calabi-Eckmann S^3 x S^3 Betti/Euler mismatch
    dsimp only
    constructor
    · simp [Fin.sum_univ_succ]
    · decide
  · -- (5) Calabi-Eckmann complex dimension & Euler char
    intro p q _ _
    exact ⟨by omega, by norm_num⟩
