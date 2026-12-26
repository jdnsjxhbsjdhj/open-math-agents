import OMAStatements.S_arxiv_1801_02513
import Mathlib

theorem OMA.key {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    {J : Ideal A} (h : Module.support A M ⊆ PrimeSpectrum.zeroLocus J) {a : A} (ha : a ∈ J)
    (ψ : M →ₗ[A] M) (hψ : ⇑ψ = (a • ·)) (hd : ψ = 0 ∨ Function.Injective ψ) :
    a ∈ Module.annihilator A M := by
  rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff] at h
  obtain ⟨n, hn⟩ := h ha
  refine Module.mem_annihilator.2 fun m => ?_
  rcases hd with rfl | hi
  · exact (congrFun hψ m).symm
  · rw [hi.iterate n (by simp [hψ, Module.mem_annihilator.1 hn] : ψ^[n] m = ψ^[n] 0), smul_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_02513.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ h hd a ha => OMA.key h ha (a • LinearMap.id) rfl
      ((hd _).imp_right (·.1)), ?_,
    fun A _ I M _ _ => ⟨fun h => ⟨Module.IsTorsionBySet.module fun m a =>
      Module.mem_annihilator.1 (h a.2) m, fun _ _ => rfl⟩, fun ⟨_, h⟩ a ha =>
      Module.mem_annihilator.2 fun m => by rw [← h, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ α res hs hres _ hE i => Ideal.map_le_iff_le_comap.2 fun u hu =>
      OMA.key (hs i) (Ideal.mem_map_of_mem _ hu) _ (funext (hres i u)) ((hE (α u)).imp
      (fun h => by rw [h, map_zero]) fun h => ((Module.End.isUnit_iff _).1 (h.map _)).1), ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hc a ha
    obtain ⟨c, hc⟩ := hc (a • LinearMap.id)
    exact OMA.key h ha (c • LinearMap.id) (hc ▸ rfl)
      ((eq_or_ne c 0).imp (fun h => by rw [h, zero_smul]) (smul_right_injective _))
  · intro B I₂ I₁ A φ M₁
    generalize hI : @Module.mk A M₁ _ _ (_) _ _ = inst
    have hsm : ∀ p q, φ p • (Ideal.Quotient.mk I₁ q : M₁) = Ideal.Quotient.mk I₁ (p * q) :=
      hI ▸ fun _ _ => rfl
    have hann : Ideal.map φ I₁ ≤ Module.annihilator A M₁ := Ideal.map_le_iff_le_comap.2 fun p hp =>
      Module.mem_annihilator.2 (Ideal.Quotient.mk_surjective.forall.2 fun q =>
        (hsm p q).trans (Ideal.Quotient.eq_zero_iff_mem.2 (I₁.mul_mem_right q hp)))
    have : Nontrivial M₁ :=
      Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_eq_top.not.2 Polynomial.not_isUnit_X)
    refine ⟨this, .of_surjective (LinearMap.toSpanSingleton A M₁ (Ideal.Quotient.mk I₁ 1))
      (Ideal.Quotient.mk_surjective.forall.2 fun q => ⟨φ q, (hsm q 1).trans (by simp)⟩),
      fun p hp => hann.trans (Module.annihilator_le_of_mem_support hp), fun ψ => ?_, hann,
      Module.nontrivial A M₁, fun P _ => ?_, fun h => ?_⟩
    · obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ (Ideal.Quotient.mk I₁ 1))
      refine ⟨r.coeff 0, Ideal.Quotient.mk_surjective.forall.2 fun q => ?_⟩
      have := map_smul ψ (φ q) (Ideal.Quotient.mk I₁ 1)
      rw [hsm, mul_one, ← hr, hsm] at this
      rw [this]
      refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
      show _ ∣ q * r - r.coeff 0 • q
      rw [Polynomial.smul_eq_C_mul, mul_comm q, ← sub_mul]
      exact Polynomial.X_dvd_sub_C.mul_right _
    · show Ideal.map φ I₁ ≤ P.asIdeal
      rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
      exact P.2.mem_of_pow_mem 2 (by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        exact zero_mem _)
    · have := Module.mem_annihilator.1
        (h (Ideal.mem_map_of_mem φ (Ideal.mem_span_singleton_self _))) 1
      rw [smul_eq_mul, mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
      simpa using Polynomial.natDegree_le_of_dvd this Polynomial.X_ne_zero
