import OMAReductions.R_oeis_a077982_R1_H2_R1

-- Credit: @nobody519
theorem OMA.solution : OMA.R_oeis_a077982_R1_H2_R1.H1 := by
  intro u v hu hv
  let pairs := u.divisors ×ˢ v.divisors
  have cover : (u * v).divisors ⊆ pairs.image (fun p => p.1 * p.2) := by
    intro d hd
    obtain ⟨a, b, ha, hb, rfl⟩ :=
      exists_dvd_and_dvd_of_dvd_mul (Nat.mem_divisors.mp hd).1
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha, hu.ne'⟩, Nat.mem_divisors.mpr ⟨hb, hv.ne'⟩⟩, rfl⟩
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans
    (le_of_eq (Finset.card_product _ _)))
