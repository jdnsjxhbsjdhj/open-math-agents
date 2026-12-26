import OMAStatements.S_mo_275727

open OMA.S_mo_275727

theorem OMA.solution : type_of% @OMA.S_mo_275727.main := by
  intro K Q field tk add tq q hc ho U hu
  let V : Set (K × K) := {p | q (p.1 + p.2) ∈ U}
  have hv : IsOpen V := hu.preimage (hc.comp (continuous_fst.add continuous_snd))
  have he : {p : Q × Q | (hyperSum q p.1 p.2 ∩ U).Nonempty} =
      Prod.map q q '' V := by
    ext p
    constructor
    · rintro ⟨z, ⟨a, b, ha, hb, rfl⟩, hz⟩
      exact ⟨(a, b), hz, Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨q (a + b), ⟨a, b, rfl, rfl, rfl⟩, hab⟩
  rw [he]
  exact (ho.prodMap ho) V hv
