import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R2

/-!
# Proof of `Erdos357.erdos_357.variants.monotone.parts.i.R2.H2.R2.H1`

Given `M, J : ℕ` with `1 ≤ J`, we set `D := J ^ (M * J)` and prove by induction on
`t ≤ M * J` that whenever a monotone function `f : ℕ → ℕ` satisfies
`J * (f (s + L) - f s) ≤ t * L` on an interval `[s, s + L]` of length `L ≥ J ^ t * K`,
there exists a subinterval `[s', s' + L'] ⊆ [s, s + L]` with `K ≤ L'` and a slope
parameter `b ≤ t` such that `J * f (s' + i)` stays within `(M + 1) * L'` of
`J * f s' + b * i` for all `i < L'`.

At step `t + 1`, we test `b = t` on `[s, s + L]`:
- If some `i < L` lies above the strip, the suffix `[s + i, s + L]` has average slope
  at most `t / J` and monotonicity forces `L < J * (L - i)`, hence `L - i ≥ J ^ t * K`.
- If some `i < L` lies below the strip, the prefix `[s, s + i]` has average slope at most
  `t / J` and monotonicity forces `L < J * i`, hence `i ≥ J ^ t * K`.
In either case we descend to `t`.
-/

namespace Erdos357R2H2R2H1

private lemma descend (M J K : ℕ) (_hM : 1 ≤ M) (hJ : 1 ≤ J) (hK : 1 ≤ K)
    (f : ℕ → ℕ) (hf : Monotone f) :
    ∀ t : ℕ, t ≤ M * J →
      ∀ s L : ℕ, J ^ t * K ≤ L → J * (f (s + L) - f s) ≤ t * L →
        ∃ s' L' b : ℕ, K ≤ L' ∧ s ≤ s' ∧ s' + L' ≤ s + L ∧ b ≤ t ∧ ∀ i < L',
          J * f (s' + i) ≤ J * f s' + b * i + (M + 1) * L' ∧
          J * f s' + b * i ≤ J * f (s' + i) + (M + 1) * L' := by
  intro t
  induction t with
  | zero =>
    intro _ s L hL hslope
    have hL' : K ≤ L := by simpa using hL
    have hdiff : f (s + L) - f s = 0 := by
      have h0 : J * (f (s + L) - f s) = 0 := Nat.eq_zero_of_le_zero (by simpa using hslope)
      exact (Nat.mul_eq_zero.mp h0).resolve_left (by omega)
    have hconst : ∀ i < L, f (s + i) = f s := by
      intro i hi
      have h1 : f s ≤ f (s + i) := hf (Nat.le_add_right s i)
      have h2 : f (s + i) ≤ f (s + L) := hf (Nat.add_le_add_left (le_of_lt hi) s)
      omega
    refine ⟨s, L, 0, hL', le_rfl, le_rfl, le_rfl, fun i hi => ?_⟩
    rw [hconst i hi]
    omega
  | succ t ih =>
    intro ht s L hL hslope
    have hL_ge_K : K ≤ L := by
      have hpow : 1 ≤ J ^ (t + 1) := Nat.one_le_pow (t + 1) J hJ
      calc K = 1 * K := (one_mul K).symm
        _ ≤ J ^ (t + 1) * K := Nat.mul_le_mul_right K hpow
        _ ≤ L := hL
    by_cases hgood : ∀ i < L,
        J * f (s + i) ≤ J * f s + t * i + (M + 1) * L ∧
        J * f s + t * i ≤ J * f (s + i) + (M + 1) * L
    · exact ⟨s, L, t, hL_ge_K, le_rfl, le_rfl, Nat.le_succ t, hgood⟩
    · push Not at hgood
      obtain ⟨i, hiL, hbad⟩ := hgood
      have hfs_le_fi : f s ≤ f (s + i) := hf (Nat.le_add_right s i)
      have hfi_le_fL : f (s + i) ≤ f (s + L) := hf (Nat.add_le_add_left (le_of_lt hiL) s)
      have hL_split : J * J ^ t * K ≤ L := by
        simpa [pow_succ', mul_assoc] using hL
      by_cases hhi : J * f s + t * i + (M + 1) * L < J * f (s + i)
      · -- Point lies above the strip: descend to suffix [s + i, s + L]
        have h1 : J * (f (s + L) - f s) = J * (f (s + L) - f (s + i)) + J * (f (s + i) - f s) := by
          rw [← mul_add]; congr 1; omega
        have h2 : t * i + (M + 1) * L < J * (f (s + i) - f s) := by
          have : J * (f (s + i) - f s) + J * f s = J * f (s + i) := by
            rw [← mul_add, Nat.sub_add_cancel hfs_le_fi]
          omega
        have hslope_suf : J * (f ((s + i) + (L - i)) - f (s + i)) ≤ t * (L - i) := by
          have hsuf : (s + i) + (L - i) = s + L := by omega
          rw [hsuf]
          have hti : t * i + t * (L - i) = t * L := by
            rw [← mul_add, Nat.add_sub_of_le (le_of_lt hiL)]
          have hsucc : (t + 1) * L = t * L + L := by ring
          nlinarith
        have hlen_suf : J ^ t * K ≤ L - i := by
          have h3 : t * i + (M + 1) * L < (t + 1) * L := by omega
          have hti : t * i + t * (L - i) = t * L := by
            rw [← mul_add, Nat.add_sub_of_le (le_of_lt hiL)]
          have hsucc : (t + 1) * L = t * L + L := by ring
          have h4 : M * L < t * (L - i) := by nlinarith
          have h5 : t * (L - i) ≤ (M * J) * (L - i) :=
            Nat.mul_le_mul_right (L - i) (by omega)
          have h6 : M * L < M * (J * (L - i)) := by
            rw [← mul_assoc]; exact lt_of_lt_of_le h4 h5
          have h7 : L < J * (L - i) := Nat.lt_of_mul_lt_mul_left h6
          have h8 : J * (J ^ t * K) < J * (L - i) := by
            calc J * (J ^ t * K) = J * J ^ t * K := (mul_assoc _ _ _).symm
              _ ≤ L := hL_split
              _ < J * (L - i) := h7
          exact le_of_lt (Nat.lt_of_mul_lt_mul_left h8)
        obtain ⟨s', L', b, hK', hs', hEnd', hb', hstrip⟩ :=
          ih (by omega) (s + i) (L - i) hlen_suf hslope_suf
        exact ⟨s', L', b, hK', by omega, by omega, Nat.le_succ_of_le hb', hstrip⟩
      · -- Point lies below the strip: descend to prefix [s, s + i]
        have hlo : J * f (s + i) + (M + 1) * L < J * f s + t * i := hbad (not_lt.mp hhi)
        have hslope_pre : J * (f (s + i) - f s) ≤ t * i := by
          have : J * (f (s + i) - f s) + J * f s = J * f (s + i) := by
            rw [← mul_add, Nat.sub_add_cancel hfs_le_fi]
          omega
        have hlen_pre : J ^ t * K ≤ i := by
          have h1 : J * f s ≤ J * f (s + i) := Nat.mul_le_mul_left J hfs_le_fi
          have h2 : M * L < t * i := by nlinarith
          have h3 : t * i ≤ (M * J) * i := Nat.mul_le_mul_right i (by omega)
          have h4 : M * L < M * (J * i) := by
            rw [← mul_assoc]; exact lt_of_lt_of_le h2 h3
          have h5 : L < J * i := Nat.lt_of_mul_lt_mul_left h4
          have h6 : J * (J ^ t * K) < J * i := by
            calc J * (J ^ t * K) = J * J ^ t * K := (mul_assoc _ _ _).symm
              _ ≤ L := hL_split
              _ < J * i := h5
          exact le_of_lt (Nat.lt_of_mul_lt_mul_left h6)
        obtain ⟨s', L', b, hK', hs', hEnd', hb', hstrip⟩ :=
          ih (by omega) s i hlen_pre hslope_pre
        exact ⟨s', L', b, hK', hs', by omega, Nat.le_succ_of_le hb', hstrip⟩

end Erdos357R2H2R2H1

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R2_H2_R2.H1 := by
  intro M J hJ
  by_cases hM : M = 0
  · subst hM
    refine ⟨1, le_rfl, fun K hK f hf hbound => ?_⟩
    simp only [zero_mul, one_mul, Nat.le_zero] at hbound
    have hf0 : ∀ i < K, f i = 0 := fun i hi =>
      Nat.eq_zero_of_le_zero (by rw [← hbound]; exact hf (le_of_lt hi))
    refine ⟨0, K, 0, le_rfl, by omega, Nat.zero_le _, fun i hi => ?_⟩
    simp only [zero_add, hf0 i hi, hf0 0 (by omega)]
    omega
  · have hM1 : 1 ≤ M := by omega
    refine ⟨J ^ (M * J), Nat.one_le_pow (M * J) J hJ, fun K hK f hf hbound => ?_⟩
    have hslope : J * (f (0 + J ^ (M * J) * K) - f 0) ≤ (M * J) * (J ^ (M * J) * K) := by
      simp only [zero_add]
      have h1 : f (J ^ (M * J) * K) - f 0 ≤ M * (J ^ (M * J) * K) :=
        le_trans (Nat.sub_le _ _) hbound
      calc J * (f (J ^ (M * J) * K) - f 0)
          ≤ J * (M * (J ^ (M * J) * K)) := Nat.mul_le_mul_left J h1
        _ = (M * J) * (J ^ (M * J) * K) := by ring
    obtain ⟨s', L', b, hK', _, hEnd', hb', hstrip⟩ :=
      Erdos357R2H2R2H1.descend M J K hM1 hJ hK f hf (M * J) le_rfl 0 (J ^ (M * J) * K)
        le_rfl hslope
    exact ⟨s', L', b, hK', by simpa using hEnd', hb', hstrip⟩
