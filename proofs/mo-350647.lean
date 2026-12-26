import OMAStatements.S_mo_350647

open OMA.S_mo_350647

theorem OMA.solution : type_of% @OMA.S_mo_350647.main := by
  intro I _ _ x v hx
  constructor
  · constructor
    · intro h
      have hz := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (v i / x i - v j / x j)))).mp h
      obtain ⟨j⟩ := ‹Nonempty I›
      refine ⟨v j / x j, fun i => ?_⟩
      have he := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => sq_nonneg (v i / x i - v k / x k))).mp (hz i (Finset.mem_univ i)) j (Finset.mem_univ j)
      exact (div_eq_iff (hx i).ne').mp (sub_eq_zero.mp (sq_eq_zero_iff.mp he))
    · rintro ⟨c,hc⟩
      have hd (i : I) : v i / x i = c := (div_eq_iff (hx i).ne').mpr (hc i)
      simp [speed, hd]
  · intro a b ha
    have hd (i : I) : (a*v i+b*x i)/(a*x i) = v i/x i + b/a := by
      have hi := hx i
      field_simp
    simp [speed, hd]
