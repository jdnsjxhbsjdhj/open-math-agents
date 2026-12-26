import OMAStatements.S_mo_429644

open OMA.S_mo_429644

namespace OMA.S_mo_429644

private lemma zmod_zero_of_inf_primes {z : ℤ}
    (hinf : Set.Infinite {p : ℕ | Nat.Prime p ∧ (z : ZMod p) = 0}) : z = 0 := by
  by_contra hz
  have hfin : {p : ℕ | p ∣ z.natAbs}.Finite := by
    apply Set.Finite.subset (Nat.divisors z.natAbs).finite_toSet
    intro p hp
    exact Nat.mem_divisors.mpr ⟨hp, Int.natAbs_ne_zero.mpr hz⟩
  apply hinf
  apply hfin.subset
  intro p ⟨_, h0⟩
  have hdiv : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp h0
  exact Int.natCast_dvd.mp hdiv

end OMA.S_mo_429644

theorem OMA.solution : type_of% @OMA.S_mo_429644.main := by
  constructor
  · intro d W L hLW c N v hN hNv hinf
    -- Show c ∈ W by showing every Q-linear functional vanishing on W vanishes on c
    by_contra hc
    have hdual : ∃ φ : (Fin d → ℚ) →ₗ[ℚ] ℚ, (∀ w ∈ W, φ w = 0) ∧ φ c ≠ 0 := by
      obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
      let proj := W'.projectionOnto W hcompl.symm
      let p : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) := W'.subtype.comp proj
      have hpW : ∀ w ∈ W, p w = 0 := by
        intro w hw
        have h0 : proj w = 0 := (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mpr hw
        simp [p, h0]
      have hpc_ne : p c ≠ 0 := by
        intro h0
        have h0' : proj c = 0 := by
          apply W'.subtype_injective
          simpa [p] using h0
        have hmem : c ∈ W := (Submodule.projectionOnto_apply_eq_zero_iff hcompl.symm).mp h0'
        exact hc hmem
      have hcoord : ∃ i0 : Fin d, p c i0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hpc_ne (funext hall)
      obtain ⟨i0, hi0⟩ := hcoord
      refine ⟨(LinearMap.proj i0).comp p, ?_, hi0⟩
      intro w hw
      simp [LinearMap.comp_apply, hpW w hw]
    -- Use explicit standard basis coordinates to clear denominators of φ
    obtain ⟨φ, hφW, hφc⟩ := hdual
    let coeffs : Fin d → ℚ := fun i => φ (Pi.single i 1)
    let denom : ℕ := ∏ i : Fin d, (coeffs i).den
    have hdenom_pos : 0 < denom := Finset.prod_pos fun i _ => (coeffs i).pos
    have hdenom_ne : (denom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdenom_pos)
    let a : Fin d → ℤ := fun i => (denom : ℤ) * (coeffs i).num / (coeffs i).den
    have ha_cast : ∀ i : Fin d, (a i : ℚ) = (denom : ℚ) * coeffs i := by
      intro i
      have hdvd : ((coeffs i).den : ℤ) ∣ (denom : ℤ) := by
        exact_mod_cast Finset.dvd_prod_of_mem (fun j => (coeffs j).den) (Finset.mem_univ i)
      have hmul_dvd : ((coeffs i).den : ℤ) ∣ (denom : ℤ) * (coeffs i).num :=
        dvd_mul_of_dvd_left hdvd _
      have hdiv_eq : (a i : ℚ) * (coeffs i).den = (denom : ℚ) * (coeffs i).num := by
        have := Int.ediv_mul_cancel hmul_dvd
        exact_mod_cast this
      have hden_ne : ((coeffs i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (coeffs i).den_nz
      have hq : coeffs i = (coeffs i).num / (coeffs i).den := (Rat.num_div_den (coeffs i)).symm
      rw [hq]
      field_simp [hden_ne] at hdiv_eq ⊢
      linarith
    have hdot_eq : ∀ x : Fin d → ℚ, ∑ i : Fin d, (a i : ℚ) * x i = (denom : ℚ) * φ x := by
      intro x
      have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : ℚ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul, ha_cast i]
      ring
    have hdot_W : ∀ w ∈ L, ∑ i : Fin d, a i * w i = 0 := by
      intro w hw
      have h0 : ∑ i : Fin d, (a i : ℚ) * (w i : ℚ) = 0 := by
        change ∑ i : Fin d, (a i : ℚ) * toRatVec d w i = 0
        rw [hdot_eq, hφW (toRatVec d w) (hLW w hw), mul_zero]
      exact_mod_cast h0
    have hdot_v_zero : ∑ i : Fin d, a i * v i = 0 := by
      apply zmod_zero_of_inf_primes
      apply hinf.mono
      intro p ⟨hp, w, hwL, hred⟩
      refine ⟨hp, ?_⟩
      have hcongr : ((∑ i : Fin d, a i * v i : ℤ) : ZMod p) =
          ((∑ i : Fin d, a i * w i : ℤ) : ZMod p) := by
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        have hi : (v i : ZMod p) = (w i : ZMod p) := congrFun hred i
        rw [hi]
      rw [hdot_W w hwL, Int.cast_zero] at hcongr
      exact hcongr
    have hdot_c_zero : (denom : ℚ) * ((N : ℚ) * φ c) = 0 := by
      have : ∑ i : Fin d, (a i : ℚ) * ((N : ℚ) * c i) = 0 := by
        conv_lhs =>
          arg 2; ext i
          rw [hNv i]
        exact_mod_cast hdot_v_zero
      have hfactor : ∑ i : Fin d, (a i : ℚ) * ((N : ℚ) * c i) =
          (N : ℚ) * ∑ i : Fin d, (a i : ℚ) * c i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _; ring
      rw [hfactor, hdot_eq] at this
      linarith
    have hN_ne : (N : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hN
    rcases mul_eq_zero.mp hdot_c_zero with h | h
    · exact hdenom_ne h
    · rcases mul_eq_zero.mp h with h | h
      · exact hN_ne h
      · exact hφc h
  · -- Counterexample with moving target L_p
    let W : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![1, 0]}
    let c : Fin 2 → ℚ := ![0, 1]
    let v : Fin 2 → ℤ := ![0, 1]
    refine ⟨W, c, v, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [c, v]
    · intro hc
      rw [Submodule.mem_span_singleton] at hc
      rcases hc with ⟨a, ha⟩
      have h1 := congrFun ha 1
      simp [c] at h1
    · intro p _
      refine ⟨AddSubgroup.zmultiples v, v, AddSubgroup.mem_zmultiples v, rfl⟩
