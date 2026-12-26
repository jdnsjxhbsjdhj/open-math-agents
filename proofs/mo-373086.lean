import OMAStatements.S_mo_373086

open OMA.S_mo_373086

namespace OMA.P373086

theorem domain_of_local (R : Type) [CommRing R] [IsNoetherianRing R] [Nontrivial R]
    (hc : ∀ e : R, e * e = e → e = 0 ∨ e = 1)
    (hl : ∀ (m : Ideal R) [m.IsMaximal], IsDomain (Localization.AtPrime m)) : IsDomain R := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  haveI := hM
  obtain ⟨P, hP, -⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := M) bot_le
  have hPprime : P.IsPrime := hP.1.1
  have hloc : ∀ (m : Ideal R) (_ : m.IsMaximal),
      Ideal.map (algebraMap R (Localization.AtPrime m)) P = ⊥ ∨
        Ideal.map (algebraMap R (Localization.AtPrime m)) P = ⊤ := by
    intro m hm
    haveI := hm
    haveI := hl m
    by_cases hle : P ≤ m
    · left
      have hbot : (⊥ : Ideal (Localization.AtPrime m)).IsPrime := Ideal.isPrime_bot
      have hq : ((⊥ : Ideal (Localization.AtPrime m)).comap
          (algebraMap R (Localization.AtPrime m))).IsPrime := Ideal.comap_isPrime _ _
      have hdisj : Disjoint (m.primeCompl : Set R) (P : Set R) :=
        Set.disjoint_left.2 fun x hx hxP => hx (hle hxP)
      have hcomap : (Ideal.map (algebraMap R (Localization.AtPrime m)) P).comap
          (algebraMap R (Localization.AtPrime m)) = P :=
        IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (Localization.AtPrime m)
          hPprime hdisj
      have hle2 : (⊥ : Ideal (Localization.AtPrime m)).comap
          (algebraMap R (Localization.AtPrime m)) ≤ P := by
        rw [← hcomap]
        exact Ideal.comap_mono bot_le
      have heq : P ≤ (⊥ : Ideal (Localization.AtPrime m)).comap
          (algebraMap R (Localization.AtPrime m)) := hP.2 ⟨hq, bot_le⟩ hle2
      have hPeq : P = (⊥ : Ideal (Localization.AtPrime m)).comap
          (algebraMap R (Localization.AtPrime m)) := le_antisymm heq hle2
      rw [hPeq]
      exact IsLocalization.map_under m.primeCompl (Localization.AtPrime m) ⊥
    · right
      exact IsLocalization.AtPrime.map_eq_top_of_not_le (S := Localization.AtPrime m) hle
  have hidem : P * P = P := by
    apply Ideal.eq_of_localization_maximal
    intro m hm
    rw [Ideal.map_mul]
    rcases hloc m hm with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  obtain ⟨e, he, hPe⟩ := (Ideal.isIdempotentElem_iff_of_fg P (IsNoetherian.noetherian P)).1 hidem
  rcases hc e he.eq with h0 | h1
  · have hPbot : P = ⊥ := by
      rw [hPe, h0]
      simp
    haveI : (⊥ : Ideal R).IsPrime := hPbot ▸ hPprime
    exact IsDomain.of_bot_isPrime R
  · exfalso
    apply hPprime.ne_top
    rw [hPe, h1]
    simp

end OMA.P373086

open OMA.P373086

theorem OMA.solution : type_of% @OMA.S_mo_373086.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    constructor
    · intro hd
      haveI := hd
      refine ⟨inferInstance, ?_, ?_⟩
      · intro e he
        have h1 : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
        rcases mul_eq_zero.1 h1 with h | h
        · exact Or.inl h
        · exact Or.inr (sub_eq_zero.1 h)
      · intro m _
        infer_instance
    · rintro ⟨hn, hc, hl⟩
      haveI := hn
      exact domain_of_local R hc hl
  · intro R _ _ _ hc hl
    have hd : IsDomain R := domain_of_local R hc hl
    haveI := hd
    refine ⟨inferInstance, ?_⟩
    intro hn
    exact IsIntegrallyClosed.of_localization_maximal fun p _ _ => hn p
  · intro R _ h
    exact isReduced_ofLocalizationMaximal R fun J hJ => by
      haveI := hJ
      exact h J
