import OMAStatements.S_mo_271022
import Mathlib

open OMA.S_mo_271022

theorem OMA.solution : type_of% @OMA.S_mo_271022.main := by
  refine ⟨?_, ?_⟩
  · intro R _ m n GA GB M
    refine ⟨Matrix.det_fromBlocks_zero₂₁ GA M GB, ?_⟩
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  · intro d e c bX bS hc
    dsimp only
    set N := max d (e + 2 * (c - 1))
    have hsumX : ∀ (w : ℕ → ℤ),
        ∑ m ∈ Finset.range (N + 1), w m * (if hm : m ≤ d then bX ⟨m, by omega⟩ else 0) =
        ∑ i : Fin (d + 1), w i.1 * bX i := by
      intro w
      rw [← Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ N + 1))]
      · rw [← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _
        simp [show i.1 ≤ d by omega]
      · intro m hm hnot
        have hgt : ¬ m ≤ d := by
          simp only [Finset.mem_range] at hm hnot; omega
        simp [hgt]
    have hsumS' : ∀ (w : ℕ → ℤ) (j : ℕ), j ∈ Finset.Icc 1 (c - 1) →
        (∀ i : ℕ, w (i + 2 * j) = w i) →
        ∑ m ∈ Finset.range (N + 1),
          w m * (if hj : 2 * j ≤ m ∧ m - 2 * j ≤ e then bS ⟨m - 2 * j, by omega⟩ else 0) =
        ∑ i : Fin (e + 1), w i.1 * bS i := by
      intro w j hj hper
      have hjb := (Finset.mem_Icc.mp hj).2
      rw [← Finset.sum_subset (s₁ := (Finset.range (e + 1)).image (· + 2 * j))]
      · rw [Finset.sum_image (fun a _ b _ h => by omega), ← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl; intro i _
        simp only [show 2 * j ≤ i.1 + 2 * j by omega, Nat.add_sub_cancel,
          show i.1 ≤ e by omega, and_self, ↓reduceDIte, hper i.1]
      · intro m hm
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
        simp only [Finset.mem_range] at hk ⊢; omega
      · intro m hm hnot
        have hnc : ¬ (2 * j ≤ m ∧ m - 2 * j ≤ e) := by
          intro ⟨hlo, hhi⟩
          apply hnot
          exact Finset.mem_image.mpr ⟨m - 2 * j, Finset.mem_range.mpr (by omega), by omega⟩
        rw [dif_neg hnc, mul_zero]
    have hgen : ∀ (w : ℕ → ℤ), (∀ i j : ℕ, w (i + 2 * j) = w i) →
        ∑ m ∈ Finset.range (N + 1), w m * blowupBetti c bX bS m =
        (∑ i : Fin (d + 1), w i.1 * bX i) +
        ((c - 1 : ℕ) : ℤ) * (∑ i : Fin (e + 1), w i.1 * bS i) := by
      intro w hper
      unfold blowupBetti
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hsumX w, Finset.sum_comm]
      have hs : ∑ j ∈ Finset.Icc 1 (c - 1),
          ∑ m ∈ Finset.range (N + 1),
            w m * (if hj : 2 * j ≤ m ∧ m - 2 * j ≤ e then bS ⟨m - 2 * j, by omega⟩ else 0) =
          ∑ _j ∈ Finset.Icc 1 (c - 1), ∑ i : Fin (e + 1), w i.1 * bS i :=
        Finset.sum_congr rfl (fun j hj => hsumS' w j hj (fun i => hper i j))
      rw [hs, Finset.sum_const, Nat.card_Icc]
      rw [nsmul_eq_mul, ← Finset.mul_sum]
      simp
    refine ⟨?_, ?_⟩
    · have h := hgen (fun _ => 1) (fun _ _ => rfl)
      simpa using h
    · refine hgen (fun m => (-1 : ℤ) ^ m) (fun i j => ?_)
      rw [pow_add, pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, mul_one]
