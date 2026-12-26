import OMAStatements.S_mo_150507
import Mathlib

open OMA.S_mo_150507

theorem OMA.solution : type_of% @OMA.S_mo_150507.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    haveI : NeZero p := ⟨hp.ne_zero⟩
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    refine ⟨hcard, ?_⟩
    rw [hcard]
    have hcop : Nat.Coprime p (p - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      have hdvd : Nat.gcd p (p - 1) ∣ 1 := by
        have h1 := Nat.gcd_dvd_left p (p - 1)
        have h2 := Nat.gcd_dvd_right p (p - 1)
        have := Nat.dvd_sub h1 h2
        simpa [show p - (p - 1) = 1 by omega] using this
      exact Nat.eq_one_of_dvd_one hdvd
    exact hcop
  · intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    have hcardP : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hcardP2 : Fintype.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by omega : 0 < 2)]
      simp [pow_one]
    have hcardP2N : Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) := by
      rw [Nat.card_eq_fintype_card, hcardP2]
    have hsurj : Function.Surjective (redP2 p) := by
      intro u
      have hv_ne : (u.val.val : ZMod p) ≠ 0 := by
        rw [ZMod.natCast_zmod_val]; exact u.ne_zero
      have hcop_p : Nat.Coprime u.val.val p := by
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hdvd
        exact hv_ne ((ZMod.natCast_eq_zero_iff u.val.val p).mpr hdvd)
      have hcop_p2 : Nat.Coprime u.val.val (p ^ 2) := hcop_p.pow_right 2
      let v : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime u.val.val hcop_p2
      refine ⟨v, Units.ext ?_⟩
      change ZMod.castHom (dvd_pow_self p (by omega : 2 ≠ 0)) (ZMod p) (u.val.val : ZMod (p ^ 2)) = u.val
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hker_card : Nat.card (redP2 p).ker = p := by
      have hlag : Nat.card (ZMod (p ^ 2))ˣ = Nat.card (redP2 p).ker * Nat.card (redP2 p).range := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (redP2 p).ker
        have heq : Nat.card ((ZMod (p ^ 2))ˣ ⧸ (redP2 p).ker) = Nat.card (redP2 p).range :=
          Nat.card_congr (QuotientGroup.quotientKerEquivRange (redP2 p)).toEquiv
        rw [heq] at h; rw [h, mul_comm]
      have hr : Nat.card (redP2 p).range = p - 1 := by
        rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top, Nat.card_eq_fintype_card, hcardP]
      rw [Nat.card_eq_fintype_card, hcardP2, hr] at hlag
      have hpos : 0 < p - 1 := by have := hp.two_le; omega
      exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
    exact ⟨hcardP2N, hsurj, hker_card⟩
  · intro p q hp hq hpq
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    let eR : ZMod (p * q) ≃+* (ZMod p × ZMod q) := ZMod.chineseRemainder hcop
    let eU : (ZMod (p * q))ˣ ≃* ((ZMod p)ˣ × (ZMod q)ˣ) :=
      (Units.mapEquiv eR.toMulEquiv).trans MulEquiv.prodUnits
    have hcard : Nat.card (ZMod (p * q))ˣ = (p - 1) * (q - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_mul hcop,
        Nat.totient_prime hp, Nat.totient_prime hq]
    exact ⟨⟨eU⟩, hcard⟩
  · intro m hm
    haveI : NeZero m := ⟨by omega⟩
    have hne : (-1 : (ZMod m)ˣ) ≠ 1 := by
      intro h
      have hval : (-1 : ZMod m) = 1 := congrArg Units.val h
      have h2 : (2 : ZMod m) = 0 := by linear_combination -hval
      have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hsq : (-1 : (ZMod m)ˣ) ^ 2 = 1 := by simp
    have hord : orderOf (-1 : (ZMod m)ˣ) = 2 := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num) hsq
      intro p hp hdvd
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      subst hp2; simpa using hne
    have hdvd : 2 ∣ Nat.totient m := by
      rw [← hord, ← ZMod.card_units_eq_totient]
      exact orderOf_dvd_card
    exact ⟨hne, hsq, hdvd⟩
