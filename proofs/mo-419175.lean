import OMAStatements.S_mo_419175
import Mathlib

-- ID: mo-419175
-- UTC: 2026-12-25T12:44:47Z
-- SHA: 7923472387836b615b536e0c884d5cbb6b1224b6
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_419175.main := by
  classical
  intro A R _ _ _ ι s d E φ hs h1 hv hp
  have hm (a : A) (x : R) : φ (x * algebraMap A R a) = a * φ x := by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]
  simp_rw [sub_eq_add_neg, add_comm (algebraMap A R _)] at hp
  rw [Finset.prod_add] at hp
  have h := congrArg φ hp
  rw [map_sum, map_zero] at h
  have hl (n : ℕ) : φ ((-E)^n) = (-1)^n * φ (E^n) := by
    rw [neg_pow, ← hm, map_pow, map_neg, map_one, mul_comm]
  simp_rw [Finset.prod_const, ← map_prod, hm] at h
  simp_rw [hl] at h
  rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s),
      Finset.sum_eq_single_of_mem s (Finset.mem_erase.mpr
        ⟨hs.ne_empty, Finset.mem_powerset.mpr (Finset.Subset.refl s)⟩)] at h
  · simp [h1] at h
    have hh := congrArg (fun x : A => (-1)^s.card * x) h
    rw [mul_add, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
      mul_zero] at hh
    rw [pow_succ]
    linear_combination hh
  · intro t ht hn
    obtain ⟨hne, hsub⟩ := Finset.mem_erase.mp ht
    rw [hv _ (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
      (Finset.card_lt_card ⟨Finset.mem_powerset.mp hsub, fun hst =>
        hn (Finset.Subset.antisymm (Finset.mem_powerset.mp hsub) hst)⟩), mul_zero, mul_zero]
