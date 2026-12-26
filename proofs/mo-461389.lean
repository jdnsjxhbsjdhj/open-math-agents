import OMAStatements.S_mo_461389

open OMA.S_mo_461389
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_461389.main := by
  rintro Ω _ μ X t ht hi hv ⟨E, hE, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ w, E w ∂μ) / t)
  have h : (∫ w, ∑ i ∈ Finset.range n, X i w ^ 2 ∂μ) ≤ ∫ w, E w ∂μ :=
    MeasureTheory.integral_mono (MeasureTheory.integrable_finsetSum _ (fun i _ => hi i)) hE (hb n)
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => hi i)] at h
  exact (not_le_of_gt ((div_lt_iff₀ ht).mp hn)) (by simpa [hv] using h)
