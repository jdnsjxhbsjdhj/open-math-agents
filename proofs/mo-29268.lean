import OMAStatements.S_mo_29268
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_29268.main := by
  refine ⟨fun {R} _ {ι} _ S _ _ _ hsurj _ => ?_, fun {R} _ _ _ => ⟨inferInstance, fun hN => ?_⟩, fun p hp hP => ?_⟩
  · classical
    cases nonempty_fintype ι
    have := Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R ι S).symm
    have := Module.FaithfullyFlat.of_comap_surjective (A := R) (B := ∀ i, S i) fun x => by
      obtain ⟨i, y, rfl⟩ := hsurj x
      exact ⟨.comap (Pi.evalRingHom S i) y, rfl⟩
    exact isNoetherian_mk (Monotone.strictMono_of_injective (fun _ _ => Ideal.map_mono)
      (Ideal.map_injective_of_faithfullyFlat (A := R) (B := ∀ i, S i))).wellFoundedGT
  · obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr hN ⟨fun k => Ideal.span (MvPolynomial.X '' Set.Iio k),
      fun a b h => Ideal.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
    have := (hn _ n.le_succ).ge (Ideal.subset_span ⟨n, n.lt_succ_self, rfl⟩)
    change _ ∈ Ideal.span _ at this
    simp [MvPolynomial.mem_ideal_span_X_image, MvPolynomial.support_X, Finsupp.single_apply] at this
  · refine ⟨?_, fun ho => ?_⟩
    · have hl (M : Submonoid ℤ) (hM : M ≤ nonZeroDivisors ℤ) (r : ℤ) (hr : r ≠ 0) (a b : Localization M)
          (h : algebraMap ℤ _ r * a = algebraMap ℤ _ r * b) : a = b :=
        have := IsLocalization.isDomain_localization hM
        mul_left_cancel₀ ((map_ne_zero_iff _ (IsLocalization.injective (Localization M) hM)).2 hr) h
      have := @Module.IsTorsionFree.mk ℤ (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)}))
          _ _ Algebra.toModule fun r hr a b h => by
        simp only [Algebra.smul_def] at h
        exact Prod.ext (hl _ (powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast hp.ne_zero)) r
          hr.ne_zero _ _ (congrArg Prod.fst h)) (hl _ (Ideal.primeCompl_le_nonZeroDivisors _) r hr.ne_zero _ _
          (congrArg Prod.snd h))
      rw [Subsingleton.elim (AddCommGroup.toIntModule
        (Localization.Away (p : ℤ) × Localization.AtPrime (Ideal.span {(p : ℤ)}))) Algebra.toModule]
      refine .of_comap_surjective fun x => ?_
      by_cases hpx : (p : ℤ) ∈ x.asIdeal
      · exact ⟨.comap (RingHom.snd _ _) ⊤, PrimeSpectrum.ext (Localization.AtPrime.under_maximalIdeal.trans
          ((hP.isMaximal (by simpa using hp.ne_zero)).eq_of_le x.2.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hpx)))⟩
      · obtain ⟨y, hy⟩ := (PrimeSpectrum.localization_away_comap_range (Localization.Away (p : ℤ)) (p : ℤ)).ge hpx
        exact ⟨.comap (RingHom.fst _ _) y, hy⟩
    · obtain ⟨_, ⟨n, rfl⟩, hn, hU⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.mem_nhds_iff.1
        ((ho _ (PrimeSpectrum.isOpen_basicOpen (a := (0, 1)))).mem_nhds ⟨.comap (RingHom.snd _ _) ⊤,
          (⊤ : PrimeSpectrum (Localization.AtPrime (Ideal.span {(p : ℤ)}))).2.one_notMem, rfl⟩)
      have h0 : n ≠ 0 := by rintro rfl; exact hn (zero_mem _)
      obtain ⟨q, hq, hq'⟩ := Nat.exists_infinite_primes (n.natAbs + p + 1)
      obtain ⟨y, hy, hyq⟩ := hU (show (⟨_, Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.1 hq')⟩ :
        PrimeSpectrum ℤ) ∈ (PrimeSpectrum.basicOpen n : Set _) from
          fun h => h0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Ideal.mem_span_singleton.1 h) (by omega)))
      obtain ⟨b, hb⟩ := ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {(p : ℤ)}))
        (Ideal.span {(p : ℤ)}) (q : ℤ)).2 fun h => by
          have := (Nat.prime_dvd_prime_iff_eq hp hq').1 (Int.natCast_dvd_natCast.1 (Ideal.mem_span_singleton.1 h))
          omega).exists_right_inv
      exact hy (by
        convert y.asIdeal.mul_mem_right (0, b) (Ideal.mem_comap.1 ((congrArg PrimeSpectrum.asIdeal hyq).ge
          (Ideal.mem_span_singleton_self _))) using 1
        simpa [Prod.ext_iff] using hb.symm)
