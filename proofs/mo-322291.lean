import OMAStatements.S_mo_322291

open OMA.S_mo_322291

theorem OMA.solution : type_of% @OMA.S_mo_322291.main := by
  have evenForm (k : ℤ) : (∀ v : Fin 2 → ℤ, 2 ∣ hirzForm k v) ↔ 2 ∣ k := by
    constructor
    · intro h
      have hh := h ![0, 1]
      simp [hirzForm] at hh
      omega
    · rintro ⟨a, rfl⟩ v
      exact ⟨v 0 * v 1 - a * v 1 ^ 2, by unfold hirzForm; ring⟩
  have notCong (k : ℤ) (hk : 2 ∣ k) : ¬ IntCongruent (hirzMat 1) (hirzMat k) := by
    rintro ⟨P, hd, hP⟩
    obtain ⟨a, rfl⟩ := hk
    have dg (i : Fin 2) : 2 ∣ P 1 i := by
      have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M i i) hP
      apply even_iff_two_dvd.1
      by_contra hn
      obtain ⟨c, hc⟩ := Int.not_even_iff_odd.1 hn
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hirzMat] at he hc <;>
        rw [hc] at he <;> ring_nf at he <;> omega
    obtain ⟨a, ha⟩ := dg 0
    obtain ⟨b, hb⟩ := dg 1
    rw [Matrix.det_fin_two, ha, hb] at hd
    have he : P 0 0 * (2 * b) - P 0 1 * (2 * a) =
        2 * (P 0 0 * b - P 0 1 * a) := by ring
    rw [he] at hd
    omega
  refine ⟨fun k => ?_, fun k => ⟨by simp [hirzMat, Matrix.det_fin_two], evenForm k⟩,
    ⟨⟨Matrix.of ![![1, 0], ![1, -1]], by decide, by decide⟩,
      ⟨Matrix.of ![![1, 1], ![0, 1]], by decide, by decide⟩, notCong 0 (by decide), notCong 2 (by decide)⟩,
    ⟨fun v h => ?_, ?_, by intros; ring, fun x y z h => ?_⟩,
    fun a b z hz => (zpow_add₀ hz a b).symm, by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      first
      | simp [Matrix.det_fin_two, hirzRay]
      | funext i
        fin_cases i <;> simp [hirzRay] <;> ring
  · have := (evenForm 2).2 (by decide) v
    omega
  · ext v
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      have hp : v 1 * (v 0 - v 1) = -1 := by
        unfold hirzForm at h
        linarith
      rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hp with hv | hv <;> rw [hv] at hp <;>
        [left; right] <;> funext i <;> fin_cases i <;> simp [hv] <;> omega
    · rintro (rfl | rfl) <;> decide
  · obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x two_pos
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((mul_pow s t 2).trans h) with e | e
    · exact ⟨s, t, rfl, e, rfl⟩
    · exact ⟨s, -t, rfl, by linear_combination -e, by ring⟩
