import OMAStatements.S_mo_298794
import Mathlib

open OMA.S_mo_298794

theorem OMA.solution : type_of% @OMA.S_mo_298794.main := by
  have hkummer : ∀ (G : Type _) [CommGroup G] [Finite G] (n : ℕ),
      let φ : G →* G := powMonoidHom n
      Nat.card (G ⧸ φ.range) = Nat.card φ.ker ∧
      (Nat.Coprime n (Nat.card G) → Nat.card φ.ker = 1 ∧ Nat.card (G ⧸ φ.range) = 1) := by
    intro G _ _ n
    dsimp only
    set φ : G →* G := powMonoidHom n
    have hpos_r : 0 < Nat.card φ.range := Nat.card_pos
    have h1 : Nat.card G = Nat.card (G ⧸ φ.ker) * Nat.card φ.ker :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    have h2 : Nat.card G = Nat.card (G ⧸ φ.range) * Nat.card φ.range :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup φ.range
    have hkr : Nat.card (G ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [hkr] at h1
    have heq : Nat.card (G ⧸ φ.range) = Nat.card φ.ker := by
      have : Nat.card (G ⧸ φ.range) * Nat.card φ.range = Nat.card φ.ker * Nat.card φ.range := by
        rw [← h2, h1, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hpos_r this
    refine ⟨heq, fun hcop => ?_⟩
    have hker1 : Nat.card φ.ker = 1 := by
      have hsub : Subsingleton φ.ker := by
        refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ?_⟩
        have hpow_a : a ^ n = 1 := ha
        have hpow_b : b ^ n = 1 := hb
        have hcard_a : a ^ Nat.card G = 1 := by
          have := Fintype.ofFinite G
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        have hcard_b : b ^ Nat.card G = 1 := by
          have := Fintype.ofFinite G
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        have h1a : a = 1 := by
          have hord : orderOf a ∣ Nat.gcd n (Nat.card G) :=
            Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_a) (orderOf_dvd_of_pow_eq_one hcard_a)
          rw [hcop.gcd_eq_one] at hord
          exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord)
        have h1b : b = 1 := by
          have hord : orderOf b ∣ Nat.gcd n (Nat.card G) :=
            Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow_b) (orderOf_dvd_of_pow_eq_one hcard_b)
          rw [hcop.gcd_eq_one] at hord
          exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord)
        exact h1a.trans h1b.symm
      exact Nat.card_unique
    exact ⟨hker1, heq.trans hker1⟩
  refine ⟨?_, hkummer, fun K _ _ n => (hkummer Kˣ n).1⟩
  intro R _ p hp _
  have hprime : p.Prime := hp.out
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨by rw [add_pow_char, ha, hb, add_zero], ?_⟩
    rw [neg_pow, ha, mul_zero]
  · intro hred x hx
    exact hred.eq_zero x ⟨p, hx⟩
  · intro hred x
    constructor
    · intro hx
      have hdiff : (x - 1) ^ p = 0 := by
        rw [sub_pow_char, hx, one_pow, sub_self]
      exact sub_eq_zero.mp (hred.eq_zero (x - 1) ⟨p, hdiff⟩)
    · rintro rfl; exact one_pow p
