import OMAReductions.R_oeis_a332786_R1_H2_R2

-- Step oeis-a332786.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a332786.R1.H2.R2
-- Credit: @zepedroc
-- H1 := 

/-!
Write `q = p^J` and `S = -1/n + ∑_{k=1}^{n} 2^(k-1)/k`. We show `|q * S|_p = 1`.
Every `k < 3q` other than `q` and `2q` is not a multiple of `q`, hence `|q * c / k|_p < 1` when
`|c|_p ≤ 1`; this covers `q * (-1/n)` and the terms `k ≠ q, 2q`. The terms `k = q` and `k = 2q`
contribute `2^(q-1)`, respectively `2^(q-1) + (2^(q-1))^2`, which is `1`, respectively `2`, modulo
`p` by Fermat. So `q * S` is a `p`-adic unit plus something of norm `< 1`. If `p` divided the
numerator of `S`, then `|S|_p ≤ 1` and `|q * S|_p ≤ |q|_p < 1`.
-/

/-- `a + ∑_s f` is a unit when the part of the sum over `t` is a unit and everything else is small. -/
private lemma a332786_split {p : ℕ} [Fact p.Prime] {s t : Finset ℕ} {f : ℕ → ℚ} {a : ℚ}
    (ht : t ⊆ s) (h : ∀ k ∈ s \ t, padicNorm p (f k) < 1) (ha : padicNorm p a < 1)
    (hc : padicNorm p (∑ k ∈ t, f k) = 1) : padicNorm p (a + ∑ k ∈ s, f k) = 1 := by
  have hR := padicNorm.nonarchimedean.trans_lt (max_lt ha (padicNorm.sum_lt' h one_pos))
  rw [← Finset.sum_sdiff ht, ← add_assoc, padicNorm.add_eq_max_of_ne (by rw [hc]; exact hR.ne),
    hc, max_eq_right hR.le]

/-- If `p` divides the numerator of `x` then `x` is `p`-integral. -/
private lemma a332786_norm_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (h : (p : ℤ) ∣ x.num) :
    padicNorm p x ≤ 1 := by
  rw [← x.num_div_den, padicNorm.div, (padicNorm.nat_eq_one_iff _).2 fun hd =>
    Nat.not_coprime_of_dvd_of_dvd hp.1.one_lt (Int.natCast_dvd.1 h) hd x.reduced, div_one]
  exact padicNorm.of_int _

theorem OMA.solution : OMA.R_oeis_a332786_R1_H2_R2.H1 := by
  intro p J n hp hp2 hJ hlo hhi hne hdvd
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n])
  -- Fermat: `2^(p^J - 1) = 1` in `ZMod p`.
  have hx : (2 : ZMod p) ^ (p ^ J - 1) = 1 :=
    mul_right_cancel₀ h2 (by rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos J)]; simp)
  -- Terms `p^J * c / k` with `|c|_p ≤ 1`, `1 ≤ k ≤ n` and `k ≠ p^J, 2 p^J` are small: such `k`
  -- is not a multiple of `p^J`, since `n < 3 p^J`.
  have hD : ∀ k ∈ Finset.Icc 1 n \ {p ^ J, 2 * p ^ J}, ∀ c,
      padicNorm p c ≤ 1 → padicNorm p ((p ^ J : ℕ) * (c / k)) < 1 := by
    intro k hk c hc
    simp at hk
    have h3 : ¬ p ^ J ∣ k := by
      rintro ⟨j, rfl⟩
      have : j < 3 := Nat.lt_of_mul_lt_mul_left (a := p ^ J) (by omega)
      interval_cases j <;> omega
    have H : padicNorm p ((p ^ J : ℕ) : ℚ) < padicNorm p k :=
      mod_cast ((@padicNorm.dvd_iff_norm_le p _ J _).1 dvd_rfl).trans_lt
        (not_le.1 (mt (@padicNorm.dvd_iff_norm_le p _ J k).2 (mod_cast h3)))
    rw [mul_div_left_comm, padicNorm.mul]
    refine mul_lt_one_of_nonneg_of_lt_one_right hc (padicNorm.nonneg _) ?_
    rw [padicNorm.div, div_lt_one ((padicNorm.nonneg _).trans_lt H)]
    exact H
  -- `|q * S|_p ≤ |q|_p < 1`; it remains to show `|q * S|_p = 1`.
  refine (mul_lt_one_of_nonneg_of_lt_one_left (padicNorm.nonneg _)
    ((padicNorm.nat_lt_one_iff (p ^ J)).2 (dvd_pow_self p (by omega)))
    (a332786_norm_le_one hdvd)).ne ?_
  generalize p ^ J = q at *
  rw [← padicNorm.mul, mul_add, Finset.mul_sum]
  have hu : ∀ N : ℕ, (N : ZMod p) ≠ 0 → padicNorm p N = 1 := fun N h => by
    rwa [padicNorm.nat_eq_one_iff, ← ZMod.natCast_eq_zero_iff]
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn := hD n (by simp; omega) (-1) (by simp)
  obtain h | h := Ne.lt_or_gt hne
  · refine a332786_split (t := {q}) (by simp; omega)
      (fun k hk => hD k (by simp at hk ⊢; omega) _ (mod_cast padicNorm.of_nat (2 ^ (k - 1)))) hn ?_
    simpa [mul_div_cancel₀ _ hq'] using hu (2 ^ (q - 1)) (by simp [hx])
  · refine a332786_split (by simp [Finset.subset_iff]; omega)
      (fun k hk => hD k hk _ (mod_cast padicNorm.of_nat (2 ^ (k - 1)))) hn ?_
    rw [Finset.sum_pair (by omega), show 2 * q - 1 = (q - 1) * 2 + 1 by omega, pow_succ, pow_mul]
    convert hu (2 ^ (q - 1) + (2 ^ (q - 1)) ^ 2) (by norm_num [hx, h2]) using 2
    push_cast
    field_simp
