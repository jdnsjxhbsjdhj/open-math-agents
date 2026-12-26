import OMAStatements.S_mo_328053

open OMA.S_mo_328053

theorem OMA.solution : type_of% @OMA.S_mo_328053.main := by
  classical
  intro I V inst L x hc hu
  constructor
  · rintro ⟨S, hS⟩
    choose d hd he using hc
    refine ⟨∏ i ∈ S, d i, Finset.prod_ne_zero_iff.mpr (fun i _ => hd i), ?_⟩
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem d hi
      rw [hk, mul_comm, mul_smul]
      exact (L i).nsmul_mem (he i) k
    · exact (L i).nsmul_mem (hS i hi) _
  · rintro ⟨n, hn, h⟩
    obtain ⟨S, hS⟩ := hu n hn
    exact ⟨S, fun i hi => hS i hi (h i)⟩
