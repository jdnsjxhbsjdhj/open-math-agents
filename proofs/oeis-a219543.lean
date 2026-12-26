import OMAStatements.S_oeis_a219543
open Rat Nat Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a219543.main := by
  have H n (h : (bernoulli n).den % 9 = 3) : (bernoulli n).den % 4 = 2 := by
    obtain ⟨_ | k, rfl | rfl⟩ := n.even_or_odd' <;> try norm_num [bernoulli_one, bernoulli_eq_zero_of_odd ⟨_, rfl⟩] at h
    have p := prime_two
    obtain ⟨z, e⟩ := Bernoulli.vonStaudt_clausen (k + 1)
    rw [← add_sum_erase (a := 2)] at e
    · rw [eq_sub_of_add_eq e.symm]
      generalize i : Finset.sum (ι := ℕ) (M := ℚ) _ _ = r
      have o (h : 2 ∣ r.den) := (i ▸ h).trans (Rat.den_sum_dvd_prod_den _ _)
      have a := (dvd_trans (a := 4) · (add_den_dvd 2⁻¹ r))
      have b := sub_den_dvd (2⁻¹ + r) r
      simp [p.dvd_mul, p.prime.dvd_finsetProd_iff] at *
      grind [Prime.eq_one_or_self_of_dvd]
    simp [p]
  grind
