import OMAStatements.S_mo_481130
import Mathlib

namespace OMA_Helpers

theorem prime_max {A : Type} [CommRing A] (h : ∀ a : A, a * a = a) (p : Ideal A)
    (hp : p.IsPrime) : p.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1), ?_⟩
  intro J x hJ hx hxJ
  have h0 : x * (1 - x) ∈ p := by
    have : x * (1 - x) = 0 := by rw [mul_sub, h x, mul_one, sub_self]
    rw [this]; exact p.zero_mem
  have h1 : 1 - x ∈ J := hJ ((hp.mem_or_mem h0).resolve_left hx)
  have h2 := J.add_mem h1 hxJ
  rwa [sub_add_cancel] at h2

theorem rad {A : Type} [CommRing A] (h : ∀ a : A, a * a = a) (I : Ideal A) :
    I.radical = I := by
  refine le_antisymm ?_ Ideal.le_radical
  rintro x ⟨n, hn⟩
  have h1 : x ^ (n + 1) = x := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, h x]
  rw [← h1, pow_succ]
  exact I.mul_mem_right _ hn

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_481130.main := by
  intro A _ hA
  refine ⟨OMA_Helpers.prime_max hA, ?_, ?_⟩
  · intro I J hIJ
    have h := congrArg PrimeSpectrum.vanishingIdeal hIJ
    rwa [PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical,
      OMA_Helpers.rad hA, OMA_Helpers.rad hA] at h
  · intro C _ hC φ I
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩ x hx
      exact hq hx
    · intro hp
      have hmin : p.asIdeal ∈ (I.comap φ).minimalPrimes := by
        refine ⟨⟨p.isPrime, hp⟩, ?_⟩
        rintro q ⟨hq, _⟩ hqp
        exact ((OMA_Helpers.prime_max hA q hq).eq_of_le p.isPrime.ne_top hqp).ge
      obtain ⟨q, hq, hIq, hqp⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes φ _ hmin
      exact ⟨⟨q, hq⟩, hIq, PrimeSpectrum.ext hqp⟩
