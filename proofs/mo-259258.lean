import OMAStatements.S_mo_259258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259258.main := by
  intro p n hp hn
  dsimp only
  set ρ : ℤ_[p]ˣ →* (ZMod (p ^ n))ˣ := Units.map (PadicInt.toZModPow n).toMonoidHom
  have hker : ∀ u : ℤ_[p]ˣ, u ∈ ρ.ker ↔ ∃ a : ℤ_[p], u.1 = 1 + (p : ℤ_[p]) ^ n * a := by
    intro u
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change PadicInt.toZModPow n u.1 = 1 ↔ _
    rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow n), ← map_sub,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, by linear_combination ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by linear_combination ha⟩
  have hsurj : Function.Surjective ρ := by
    intro v
    have hcop : Nat.Coprime v.1.val (p ^ n) :=
      (ZMod.isUnit_iff_coprime v.1.val (p ^ n)).mp (by simp)
    have hunit : IsUnit ((v.1.val : ℕ) : ℤ_[p]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
      exact (hcop.coprime_dvd_right (dvd_pow_self p (by omega))).symm
    refine ⟨hunit.unit, ?_⟩
    ext
    simp [ρ]
  refine ⟨hker, hsurj, ⟨QuotientGroup.quotientKerEquivOfSurjective ρ hsurj⟩, ?_⟩
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ρ hsurj).toEquiv]
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out (by omega)]
