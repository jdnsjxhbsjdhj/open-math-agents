import OMAReductions.R_Erdos124_erdos124_ne_zero_R1_H2_R1

private theorem bezoutMod (m : ℕ) (w : ℕ → ℕ) (s : Finset ℕ) (z : ZMod m) :
    ∃ c : ℕ → ZMod m, (∑ d ∈ s, (w d : ZMod m) * c d) = (↑(s.gcd w) : ZMod m) * z := by
  induction s using Finset.induction_on generalizing z with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih ((Nat.gcdB (w a) (s.gcd w) : ZMod m) * z)
    refine ⟨Function.update c a ((Nat.gcdA (w a) (s.gcd w) : ZMod m) * z), ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, Finset.gcd_insert]
    have he := congrArg (fun x : ℤ => (x : ZMod m)) (Nat.gcd_eq_gcd_ab (w a) (s.gcd w))
    push_cast at he
    change _ = (Nat.gcd (w a) (s.gcd w) : ZMod m) * z
    rw [he, add_mul, mul_assoc, mul_assoc, ← hc]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [Function.update_of_ne (show d ≠ a from fun h => ha (h ▸ hd))]

theorem OMA.solution : OMA.R_Erdos124_erdos124_ne_zero_R1_H2_R1.H1 := by
  intro k D hd hg m hm B r
  letI : NeZero m := ⟨hm.ne'⟩
  -- Choose one power value recurring infinitely often for each base.
  have recurs (d : ℕ) : ∃ l : ℕ,
      {j : ℕ | (↑(d ^ (k+j)) : ZMod m) = ↑(d ^ (k+l))}.Infinite := by
    obtain ⟨y, hy⟩ := Finite.exists_infinite_fiber (fun j : ℕ => (↑(d ^ (k+j)) : ZMod m))
    have hi := Set.infinite_coe_iff.mp hy
    obtain ⟨l, hl⟩ := hi.nonempty
    change (↑(d ^ (k+l)) : ZMod m) = y at hl
    exact ⟨l, by rw [hl]; exact hi⟩
  choose l hl using recurs
  let w := fun d => d ^ (k + l d)
  have hw : D.gcd w = 1 := by
    by_contra h
    obtain ⟨p, hp, hdiv⟩ := Nat.exists_prime_and_dvd h
    have hpd : p ∣ D.gcd id := Finset.dvd_gcd fun d hD =>
      hp.dvd_of_dvd_pow (hdiv.trans (Finset.gcd_dvd hD))
    rw [hg] at hpd
    exact hp.not_dvd_one hpd
  obtain ⟨c, hc⟩ := bezoutMod m w D r
  rw [hw, Nat.cast_one, one_mul] at hc
  choose f hf hcard using fun d => (hl d).exists_subset_card_eq ((c d).val + m * B)
  refine ⟨f, ?_, ?_⟩
  · obtain ⟨d, hD⟩ := D.nonempty_iff_ne_empty.mpr (by
      intro h
      simp [h] at hg)
    have hd' : 0 < d := by have := hd d hD; omega
    calc
      B ≤ m * B := Nat.le_mul_of_pos_left B hm
      _ ≤ (f d).card := by rw [hcard]; omega
      _ = ∑ _j ∈ f d, (1 : ℕ) := by simp
      _ ≤ ∑ j ∈ f d, d ^ j := Finset.sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.mpr (pow_ne_zero j hd'.ne')
      _ ≤ d ^ k * (∑ j ∈ f d, d ^ j) := Nat.le_mul_of_pos_left _ (pow_pos hd' k)
      _ ≤ _ := Finset.single_le_sum (f := fun a => a ^ k * (∑ j ∈ f a, a ^ j))
        (fun _ _ => Nat.zero_le _) hD
  · apply (ZMod.natCast_eq_natCast_iff' _ _ m).mp
    rw [Nat.cast_sum, ← hc]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.mul_sum, Nat.cast_sum]
    calc
      _ = ∑ _j ∈ f d, (w d : ZMod m) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← pow_add]
        exact hf d hj
      _ = _ := by simp [hcard, nsmul_eq_mul, ZMod.natCast_val, mul_comm]
