import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Arithmetic Frobenius acts on the third roots of unity by the rational prime exponent. -/

-- Credit: @bigdegenenergy

open NumberField OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro L P hP p hp hp3 hpP g hg s hs δ hδ ha
  let I : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hPI : P.LiesOver I :=
    (Ideal.liesOver_span_iff hP.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hpP)
  have hcard : Nat.card (ℤ ⧸ P.under ℤ) = p := by
    rw [← hPI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  have h3P : (3 : 𝓞 L) ∉ P := by
    intro h
    have h' : (3 : ℤ) ∈ P.under ℤ := by simpa [Ideal.under] using h
    rw [← hPI.over] at h'
    have hd : p ∣ 3 := by
      change (3 : ℤ) ∈ Ideal.span {(p : ℤ)} at h'
      rw [Ideal.mem_span_singleton] at h'
      exact_mod_cast h'
    exact hp3 (((Nat.dvd_prime Nat.prime_three).mp hd).resolve_left hp.ne_one)
  let φ := (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toIntAlgHom
  have hφ : φ.IsArithFrobAt P := by
    intro x
    obtain ⟨y, hy, hyP⟩ := hg x
    have he : φ x = y := Subtype.ext hy.symm
    rw [hcard, he]
    exact hyP
  let ζ : L := (-1 + s) / 2
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    dsimp [ζ]
    linear_combination hs / 4
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  let z : 𝓞 L := ⟨ζ, IsIntegral.of_pow (R := ℤ) (by decide : 0 < (3 : ℕ))
    (hζ3 ▸ isIntegral_one)⟩
  have hz3 : z ^ 3 = 1 := Subtype.ext hζ3
  have hroot := hφ.apply_of_pow_eq_one hz3 (m := 3) (by simpa using h3P)
  rw [hcard] at hroot
  have hact : g ζ = ζ ^ p := congrArg Subtype.val hroot
  have hg_pos (h : δ = 1) : g ζ = ζ := by
    simp only [ζ, map_div₀, map_add, map_neg, map_one, map_ofNat, ha, h, Int.cast_one, one_mul]
  have hg_neg (h : δ = -1) : g ζ = ζ ^ 2 := by
    simp only [ζ, map_div₀, map_add, map_neg, map_one, map_ofNat, ha, h, Int.cast_neg, Int.cast_one]
    dsimp [ζ] at hζ
    linear_combination -hζ
  have hne : ζ ≠ ζ ^ 2 := by
    intro h
    have hz1 : ζ = 1 := by
      calc
        ζ = ζ * ζ ^ 3 := by rw [hζ3, mul_one]
        _ = ζ ^ 2 * ζ ^ 2 := by ring
        _ = ζ * ζ ^ 2 := by rw [← h]
        _ = 1 := by linear_combination hζ3
    norm_num [hz1] at hζ
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p :=
      fun hd => hp3 (((Nat.dvd_prime hp).mp hd).resolve_left (by decide)).symm
    have hn : p % 3 ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
    have hl := Nat.mod_lt p (by decide : 0 < 3)
    omega
  have hpmod : ζ ^ p = ζ ^ (p % 3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hζ3, one_pow, mul_one]
  rw [hpmod] at hact
  rcases hmod with hm | hm
  · rw [if_pos hm]
    rw [hm, pow_one] at hact
    rcases hδ with h | h
    · exact h
    · exact (hne (hact.symm.trans (hg_neg h))).elim
  · rw [if_neg (by omega)]
    rcases hδ with h | h
    · exact (hne ((hg_pos h).symm.trans (hm ▸ hact))).elim
    · exact h
