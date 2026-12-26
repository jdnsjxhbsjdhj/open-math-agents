import OMAStatements.S_mo_254476

open OMA.S_mo_254476

namespace OMA.P254476

open Module

theorem eig_of {H : Type} [AddCommGroup H] [Module ℂ H] (F : End ℂ H) (μ : ℂ) (v : H)
    (hv : v ≠ 0) (h : F v = μ • v) : F.HasEigenvalue μ :=
  End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.2 ⟨End.mem_eigenspace_iff.2 h, hv⟩)

theorem part1 (HV HX : Type) [AddCommGroup HV] [Module ℂ HV] [AddCommGroup HX] [Module ℂ HX]
    (FV : End ℂ HV) (FX : End ℂ HX) (a : HV →ₗ[ℂ] HX) (b : HX →ₗ[ℂ] HV) (d : ℕ)
    (hd : d ≠ 0) (hc : FX ∘ₗ a = a ∘ₗ FV) (hba : b ∘ₗ a = (d : ℂ) • LinearMap.id) :
    (∀ μ : ℂ, FV.HasEigenvalue μ → FX.HasEigenvalue μ) ∧
      (∀ (q : ℝ) (w : ℕ), Pure FX q w → Pure FV q w) := by
  have key : ∀ μ : ℂ, FV.HasEigenvalue μ → FX.HasEigenvalue μ := by
    intro μ hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hFv : FV v = μ • v := hv.apply_eq_smul
    have hav : a v ≠ 0 := by
      intro h0
      have h1 : b (a v) = (d : ℂ) • v := by
        have := congrArg (fun f => f v) hba
        simpa using this
      rw [h0, map_zero] at h1
      have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
      exact hv0 ((smul_eq_zero.1 h1.symm).resolve_left hd')
    refine eig_of FX μ (a v) hav ?_
    have := congrArg (fun f => f v) hc
    simp only [LinearMap.comp_apply] at this
    rw [this, hFv, map_smul]
  exact ⟨key, fun q w hX μ hμ => hX μ (key μ hμ)⟩

theorem part2 (HY HZ : Type) [AddCommGroup HY] [Module ℂ HY] [AddCommGroup HZ] [Module ℂ HZ]
    (FY : End ℂ HY) (FZ : End ℂ HZ) (q : ℝ) (w k : ℕ)
    (hq : 0 < q) (hk : 2 * k ≤ w) (hY : Pure FY q w) (hZ : Pure FZ q (w - 2 * k)) :
    Pure (LinearMap.prodMap FY (((q : ℂ) ^ k) • FZ)) q w := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hFv := hv.apply_eq_smul
  obtain ⟨u, z⟩ := v
  have h1 : FY u = μ • u := by
    have := congrArg Prod.fst hFv
    simpa using this
  have h2 : ((q : ℂ) ^ k) • FZ z = μ • z := by
    have := congrArg Prod.snd hFv
    simpa using this
  by_cases hu : u = 0
  · have hz : z ≠ 0 := by
      intro hz
      apply hv0
      rw [hu, hz]
      rfl
    have hqk : ((q : ℂ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
    have h3 : FZ z = (μ / (q : ℂ) ^ k) • z := by
      rw [div_eq_inv_mul, mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hqk, one_smul]
    have hn := hZ _ (eig_of FZ _ z hz h3)
    have hμ' : μ = (μ / (q : ℂ) ^ k) * (q : ℂ) ^ k := by field_simp
    rw [hμ', norm_mul, hn, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    have hsq : q ^ k = Real.sqrt q ^ (2 * k) := by rw [pow_mul, Real.sq_sqrt hq.le]
    rw [hsq, ← pow_add]
    congr 1
    omega
  · exact hY μ (eig_of FY μ u hu h1)

end OMA.P254476

open OMA.P254476 in
theorem OMA.solution : type_of% @OMA.S_mo_254476.main :=
  ⟨fun HV HX _ _ _ _ FV FX a b d hd hc hba => part1 HV HX FV FX a b d hd hc hba,
   fun HY HZ _ _ _ _ FY FZ q w k hq hk hY hZ => part2 HY HZ FY FZ q w k hq hk hY hZ⟩
