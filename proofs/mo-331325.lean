import OMAStatements.S_mo_331325
import Mathlib

namespace OMA_Helpers

lemma inner (k s : ℕ) :
    ∑ x : Fin k, (if k + 1 ∣ ((x : ℕ) + 1) + s then (1 : ℤ) else 0)
      = 1 - if k + 1 ∣ s then 1 else 0 := by
  by_cases h : k + 1 ∣ s
  · rw [if_pos h, sub_self]
    refine Finset.sum_eq_zero fun x _ => if_neg fun h2 => ?_
    have h3 := Nat.le_of_dvd (Nat.succ_pos _) ((Nat.dvd_add_left h).1 h2)
    have := x.2
    omega
  · rw [if_neg h, sub_zero]
    have h0 : s % (k + 1) ≠ 0 := fun h1 => h (Nat.dvd_of_mod_eq_zero h1)
    have h1 : s % (k + 1) < k + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    have h2 := Nat.div_add_mod s (k + 1)
    rw [Finset.sum_eq_single (⟨k - s % (k + 1), by omega⟩ : Fin k)]
    · refine if_pos ⟨s / (k + 1) + 1, ?_⟩
      rw [mul_add]
      simp only
      omega
    · intro x _ hx
      refine if_neg fun h3 => hx (Fin.ext ?_)
      have hx2 := x.2
      have h4 : k + 1 ∣ (x : ℕ) + 1 + s % (k + 1) := by
        rw [← h2, ← add_assoc, add_right_comm] at h3
        exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 h3
      obtain ⟨c, hc⟩ := h4
      have hc1 : c = 1 := by
        have : c < 2 := by
          by_contra hcc
          have := Nat.mul_le_mul_left (k + 1) (not_lt.1 hcc)
          omega
        have : c ≠ 0 := by
          rintro rfl
          omega
        omega
      subst hc1
      simp only
      omega
    · intro h; exact absurd (Finset.mem_univ _) h

lemma count (k n : ℕ) :
    ((k : ℤ) + 1) * ∑ a : Fin n → Fin k, (if k + 1 ∣ ∑ i, ((a i : ℕ) + 1) then (1 : ℤ) else 0)
      = (k : ℤ) ^ n + (-1) ^ n * k := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [← (Fin.insertNthEquiv (fun _ => Fin k) 0).sum_comp, Fintype.sum_prod_type_right]
    have : ∀ y : Fin n → Fin k, ∑ x : Fin k,
        (if k + 1 ∣ ∑ i, (((Fin.insertNthEquiv (fun _ => Fin k) 0) (x, y) i : ℕ) + 1)
          then (1 : ℤ) else 0) = 1 - if k + 1 ∣ ∑ i, ((y i : ℕ) + 1) then 1 else 0 := by
      intro y
      rw [← inner]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.sum_univ_succ]
      simp [Fin.insertNthEquiv]
    have h2 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n → Fin k)) = _)
      fun y _ => this y
    refine (congrArg _ h2).trans ?_
    rw [Finset.sum_sub_distrib, mul_sub, ih]
    simp
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_331325.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have h := OMA_Helpers.count k (k + 1)
    unfold OMA.S_mo_331325.invariantCount
    rw [Finset.card_filter]
    push_cast
    simpa using h
  · intro d hd
    unfold OMA.S_mo_331325.invariantCount OMA.S_mo_331325.gradedCount
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨c, hc⟩
        have h1 : ∑ i : Fin d, ((a i : ℕ) + 1) ≤ d * (d - 1) := by
          calc _ ≤ ∑ i : Fin d, (d - 1) := Finset.sum_le_sum fun i _ => (a i).2
            _ = _ := by simp
        have h2 : d ≤ ∑ i : Fin d, ((a i : ℕ) + 1) := by
          calc d = ∑ i : Fin d, 1 := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.succ_pos _
        rw [hc] at h1 h2
        have h3 := Nat.le_of_mul_le_mul_left h1 (by omega)
        have h4 : c ≠ 0 := by
          rintro rfl
          omega
        exact ⟨c - 1, by omega, by rw [hc]; congr 1; omega⟩
      · rintro ⟨q, _, hq⟩
        exact ⟨_, hq⟩
    · intro p _ q _ hpq
      refine Finset.disjoint_left.2 fun a h1 h2 => hpq ?_
      have h1 := (Finset.mem_filter.1 h1).2
      have h2 := (Finset.mem_filter.1 h2).2
      have := Nat.eq_of_mul_eq_mul_left (by omega) (h1.symm.trans h2)
      omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
