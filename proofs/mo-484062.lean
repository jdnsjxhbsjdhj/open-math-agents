import OMAStatements.S_mo_484062
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484062.main := by
  intro K _ old new clubs more pair G d hd hmore hinter hpair hnew X hX C hC
  obtain ⟨B, hB, hBC⟩ := hmore C hC
  obtain ⟨Y, hY, b, hb, hXY, hbound⟩ := hnew X hX
  obtain ⟨a, ⟨haB, hap, hab⟩, ha⟩ :=
    hd Y hY _ (hinter B hB _ (hinter _ hpair _ hb))
  refine ⟨a, hBC haB, fun i hi => ?_⟩
  rw [hXY i]
  constructor
  · rintro ⟨_, p, hpG, hpa, hp⟩
    exact ⟨p, hpG, (ha _ (hap i hi p hpa)).1 hp⟩
  · rintro ⟨p, hpG, hp⟩
    have hpa : p < a := lt_of_le_of_lt (hbound i p hp) (hab i hi)
    exact ⟨hi, p, hpG, hpa, (ha _ (hap i hi p hpa)).2 hp⟩
