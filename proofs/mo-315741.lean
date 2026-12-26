import OMAStatements.S_mo_315741
import Mathlib

open OMA.S_mo_315741 in
theorem OMA.solution : type_of% @OMA.S_mo_315741.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ p q hp hq hpq
    rw [eq_bot_iff]
    rintro x ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have h1 := addOrderOf_dvd_of_nsmul_eq_zero hk
    have h2 := addOrderOf_dvd_of_nsmul_eq_zero hl
    have hc : Nat.Coprime (p ^ k) (q ^ l) :=
      Nat.Coprime.pow k l ((Nat.coprime_primes hp hq).2 hpq)
    have h3 := Nat.eq_one_of_dvd_coprimes hc h1 h2
    exact AddSubgroup.mem_bot.2 (AddMonoid.addOrderOf_eq_one_iff.1 h3)
  · intro A _ p k x hx
    exact ⟨k, by rw [← hx]; exact addOrderOf_nsmul_eq_zero x⟩
  · unfold spinFreeRank koFreeRank
    decide
  · unfold spinFreeRank koFreeRank
    decide
  · intro d
    omega
