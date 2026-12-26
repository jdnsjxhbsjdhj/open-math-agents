import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro d _ χ hχ hd
  let m : ℕ := d / 2
  have hm : Odd m := by
    refine ⟨d / 4, ?_⟩
    dsimp [m]
    omega
  have hfac : 2 * m = d := by dsimp [m]; omega
  have hdiv : m ∣ d := ⟨2, by omega⟩
  have htwo : 2 ∣ d := ⟨m, hfac.symm⟩
  have hfactor : χ.FactorsThrough m := by
    apply (DirichletCharacter.factorsThrough_iff_ker_unitsMap hdiv).mpr
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have huone : u = 1 := by
      apply Units.ext
      let a := (u : ZMod d).val
      have hodd : Odd a := ((ZMod.val_coe_unit_coprime u).of_dvd_right htwo).odd_of_right
      have hmod2 : a ≡ 1 [MOD 2] := by
        obtain ⟨k, hk⟩ := hodd
        unfold Nat.ModEq
        omega
      have hmodm : a ≡ 1 [MOD m] := by
        apply (ZMod.natCast_eq_natCast_iff a 1 m).mp
        simpa only [a, ZMod.natCast_val, Nat.cast_one, ZMod.unitsMap_val, Units.val_one]
          using congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hu
      have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hm.coprime_two_left).mp ⟨hmod2, hmodm⟩
      rw [hfac] at hmod
      simpa only [a, ZMod.natCast_zmod_val, Nat.cast_one, Units.val_one]
        using (ZMod.natCast_eq_natCast_iff a 1 d).mpr hmod
    rw [huone, map_one]
  have hdvd : χ.conductor ∣ m :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet χ hfactor
  have hp : χ.conductor = d := hχ
  rw [hp] at hdvd
  have hmpos : 0 < m := by omega
  have := Nat.le_of_dvd hmpos hdvd
  omega
