import OMAStatements.S_mo_436466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_436466.main := by
  intro n h hS hL
  dsimp only
  let b := fun k : ℕ ↦ ∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0
  have hsym : ∀ p q : ℕ, p ≤ n → q ≤ n → h p q = h q p := fun p q hp hq ↦ by
    calc h p q = h (n - q) (n - p) := hL p q hp hq
      _ = h (n - (n - q)) (n - (n - p)) := hS (n - q) (n - p) (by omega) (by omega)
      _ = h q p := by congr 1 <;> omega
  have hb_eq : ∀ k : ℕ, b k = ∑ p ∈ Finset.range (n + 1), if p ≤ k ∧ k - p ≤ n then h p (k - p) else 0 := by
    intro k
    change (∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0) = _
    have h1 : (∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0) =
        ∑ p ∈ Finset.range (max k n + 1), if p ≤ k ∧ p ≤ n ∧ k - p ≤ n then h p (k - p) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ max k n + 1))]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpk : p ≤ k := by rw [Finset.mem_range] at hp; omega
        simp [hpk]
      · intro p _ hnp
        rw [Finset.mem_range] at hnp
        simp [show ¬ (p ≤ k) by omega]
    have h2 : (∑ p ∈ Finset.range (n + 1), if p ≤ k ∧ k - p ≤ n then h p (k - p) else 0) =
        ∑ p ∈ Finset.range (max k n + 1), if p ≤ k ∧ p ≤ n ∧ k - p ≤ n then h p (k - p) else 0 := by
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ max k n + 1))]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpn : p ≤ n := by rw [Finset.mem_range] at hp; omega
        simp [hpn]
      · intro p _ hnp
        rw [Finset.mem_range] at hnp
        simp [show ¬ (p ≤ n) by omega]
    exact h1.trans h2.symm
  have hbetti : ∀ k : ℕ, k ≤ 2 * n → b k = b (2 * n - k) := fun k hk ↦ by
    rw [hb_eq k, hb_eq (2 * n - k)]
    refine Finset.sum_bij (fun p _ ↦ n - p) ?_ ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_range] at hp ⊢; omega
    · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_range] at hp₁ hp₂; omega
    · intro q hq; rw [Finset.mem_range] at hq; exact ⟨n - q, Finset.mem_range.mpr (by omega), by omega⟩
    · intro p hp
      rw [Finset.mem_range] at hp
      have hcond : (p ≤ k ∧ k - p ≤ n) ↔ (n - p ≤ 2 * n - k ∧ 2 * n - k - (n - p) ≤ n) := by omega
      by_cases hc : p ≤ k ∧ k - p ≤ n
      · rw [if_pos hc, if_pos (hcond.mp hc), hS p (k - p) (by omega) hc.2]
        congr 1; omega
      · rw [if_neg hc, if_neg (fun h ↦ hc (hcond.mpr h))]
  have heven : ∀ k : ℕ, Odd k → Even (b k) := fun k ⟨m, hm⟩ ↦ by
    change Even (∑ p ∈ Finset.range (k + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0)
    have hsplit : Finset.range (k + 1) = Finset.range (m + 1) ∪ (Finset.range (m + 1)).image (fun p ↦ k - p) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases hx1 : x < m + 1
        · exact Or.inl hx1
        · exact Or.inr ⟨k - x, by omega, by omega⟩
      · rintro (hx | ⟨y, hy, rfl⟩) <;> omega
    have hdisj : Disjoint (Finset.range (m + 1)) ((Finset.range (m + 1)).image (fun p ↦ k - p)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_image] at hx1 hx2
      obtain ⟨y, hy, rfl⟩ := hx2
      omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a ha b hb hab ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb; omega)]
    have heq_sum : (∑ p ∈ Finset.range (m + 1), if k - p ≤ n ∧ k - (k - p) ≤ n then h (k - p) (k - (k - p)) else 0) =
        ∑ p ∈ Finset.range (m + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0 := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_range] at hp
      have hsub : k - (k - p) = p := by omega
      rw [hsub]
      by_cases hc : p ≤ n ∧ k - p ≤ n
      · rw [if_pos ⟨hc.2, hc.1⟩, if_pos hc, hsym (k - p) p hc.2 hc.1]
      · rw [if_neg (fun h' ↦ hc ⟨h'.2, h'.1⟩), if_neg hc]
    rw [heq_sum]
    exact ⟨∑ p ∈ Finset.range (m + 1), if p ≤ n ∧ k - p ≤ n then h p (k - p) else 0, rfl⟩
  have heuler : (∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (b k : ℤ)) =
      ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ (p + q) * (h p q : ℤ) := by
    calc (∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k * (b k : ℤ))
        = ∑ k ∈ Finset.range (2 * n + 1),
            ∑ p ∈ Finset.range (n + 1),
              if p ≤ k ∧ k - p ≤ n then (-1 : ℤ) ^ k * (h p (k - p) : ℤ) else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hb_eq k, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
      _ = ∑ p ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (2 * n + 1),
              if p ≤ k ∧ k - p ≤ n then (-1 : ℤ) ^ k * (h p (k - p) : ℤ) else 0 :=
          Finset.sum_comm
      _ = ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), (-1 : ℤ) ^ (p + q) * (h p q : ℤ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_range] at hp
          have hsub : (Finset.range (n + 1)).image (fun q ↦ p + q) ⊆ Finset.range (2 * n + 1) := by
            intro k hk; simp only [Finset.mem_image, Finset.mem_range] at hk ⊢
            obtain ⟨q, hq, rfl⟩ := hk; omega
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_image (fun a _ b _ hab ↦ by omega)]
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            rw [Finset.mem_range] at hq
            rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
          · intro k _ hnk
            simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hnk
            rw [if_neg]
            rintro ⟨hpk, hkn⟩
            exact hnk (k - p) (by omega) (by omega)
  refine ⟨hsym, hbetti, heven, heuler⟩
