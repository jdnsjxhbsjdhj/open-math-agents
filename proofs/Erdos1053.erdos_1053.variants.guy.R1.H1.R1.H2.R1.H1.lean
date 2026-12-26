import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H2_R1.H1 := by
  intro p e j q he hq hd hmod
  letI : Fact q.Prime := ⟨hq⟩
  change q ∣ ∑ i ∈ range (e + 1), p ^ i at hd
  rw [he] at hd
  have hs := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hs
  have hp : (p : ZMod q) ^ (3 ^ j : ℕ) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hs, zero_mul]
  have hn : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by positivity)] at hp
    exact zero_ne_one hp
  have hc : Nat.Coprime 3 (q - 1) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have ho : (p : ZMod q) = 1 :=
    orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hc.pow_left j)
      (orderOf_dvd_of_pow_eq_one hp)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)))
  have hlen : q ∣ 3 ^ j := by
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    simpa [ho] using hs
  have hthree := hq.dvd_of_dvd_pow hlen
  have := (Nat.prime_three.eq_one_or_self_of_dvd q hthree).resolve_left hq.ne_one
  omega
