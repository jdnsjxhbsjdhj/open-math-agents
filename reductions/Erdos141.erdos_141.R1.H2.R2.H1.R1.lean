import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2

namespace OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1

open Finset

/-- Elementary exceptional set bound. Each proper prime power up to X has
base at most sqrt X and exponent at most log₂ X. -/
def H1 : Prop :=
  ∀ (X : ℕ) (S : Finset ℕ),
    (∀ n ∈ S, n ≤ X ∧ IsPrimePow n ∧ ¬ n.Prime) →
    S.card ≤ Nat.sqrt X * Nat.log 2 X

/-- A weak lower bound for prime-power correlations of admissible translates.
The expected order X / (log X)^k exceeds this threshold for fixed forms. -/
def H2 : Prop :=
  ∀ (k M : ℕ) (b : ℕ → ℕ), 0 < k → 0 < M → StrictMono b →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < k, ¬ p ∣ b i + M * t) →
    ∃ (X : ℕ) (T : Finset ℕ), k * (Nat.sqrt X * Nat.log 2 X) < T.card ∧
      ∀ t ∈ T, 2 ≤ t ∧ ∀ i < k, b i + M * t ≤ X ∧ IsPrimePow (b i + M * t)

theorem main : H1 → H2 → OMA.R_Erdos141_erdos_141_R1_H2_R2.H1 := by
  classical
  intro hsmall hlarge k a M hk hM hd hc
  let b := fun i : ℕ => a + i * primorial k
  have mono : StrictMono b := by
    intro i j hij
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij (primorial_pos k)) a
  have local_ok : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < k, ¬ p ∣ b i + M * t := by
    intro p hp
    by_cases hm : p ∣ M
    · refine ⟨0, fun i hi h => ?_⟩
      simp only [mul_zero, add_zero] at h
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt h hm (hc i hi)
    have hD : ¬ p ∣ primorial k := fun h => hm (dvd_trans h hd)
    have hkp : k < p := lt_of_not_ge (fun h => hD (hp.dvd_primorial_iff.mpr h))
    letI : Fact p.Prime := ⟨hp⟩
    have hmp : (M : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff M p).mp hm
    let u : ZMod p := ((primorial k : ZMod p) - a) / M
    refine ⟨u.val, fun i hi h => ?_⟩
    have hu : (M : ZMod p) * u = (primorial k : ZMod p) - a := by
      unfold u
      field_simp
    have hz := (ZMod.natCast_eq_zero_iff _ p).mpr h
    unfold b at hz
    push_cast at hz
    rw [ZMod.natCast_zmod_val, hu] at hz
    have he : p ∣ (i + 1) * primorial k := by
      apply (ZMod.natCast_eq_zero_iff _ p).mp
      push_cast
      linear_combination hz
    exact (show ¬ p ∣ i + 1 from fun hh => by
      have := Nat.le_of_dvd (by omega : 0 < i + 1) hh
      omega) ((hp.dvd_mul.mp he).resolve_right hD)
  obtain ⟨X, T, hT, ht⟩ := hlarge k M b (by omega) hM mono local_ok
  let bad := fun i : ℕ => T.filter fun t => ¬ (b i + M * t).Prime
  have bound : ∀ i ∈ range k, (bad i).card ≤ Nat.sqrt X * Nat.log 2 X := by
    intro i hi
    let f := fun t : ℕ => b i + M * t
    have inj : Function.Injective f := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel h)
    rw [← card_image_of_injective (bad i) inj]
    apply hsmall
    intro n hn
    obtain ⟨t, hbt, rfl⟩ := mem_image.mp hn
    obtain ⟨hmem, hnprime⟩ := mem_filter.mp hbt
    obtain ⟨hle, hpow⟩ := (ht t hmem).2 i (mem_range.mp hi)
    exact ⟨hle, hpow, hnprime⟩
  by_contra hnone
  apply (not_le.mpr hT)
  calc
    T.card ≤ ((range k).biUnion bad).card := by
      apply card_le_card
      intro t hmem
      by_contra hout
      apply hnone
      refine ⟨t, ?_, fun i hi => ?_⟩
      · have := Nat.mul_lt_mul_of_pos_left (show 1 < t from (ht t hmem).1) hM
        omega
      · rw [add_right_comm]
        by_contra hn
        exact hout (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨hmem, hn⟩⟩)
    _ ≤ ∑ i ∈ range k, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range k, Nat.sqrt X * Nat.log 2 X := sum_le_sum bound
    _ = _ := by simp

end OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1
