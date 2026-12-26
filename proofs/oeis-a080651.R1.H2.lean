import OMAReductions.R_oeis_a080651_R1

-- Credit: @longvvy

open Finset

private theorem large_factor {n : ℕ} (hn : 5 ≤ n) (hc : ¬ n.Prime) :
    ∃ d, d ∣ n ∧ 3 ≤ d ∧ d < n := by
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega : 2 ≤ n)).mp hc
  by_cases h : 3 ≤ a
  · exact ⟨a, ⟨b, hab.symm⟩, h, ha⟩
  have hb' : 3 ≤ b := by
    by_contra h'
    have := Nat.mul_le_mul (by omega : a ≤ 2) (by omega : b ≤ 2)
    omega
  exact ⟨b, ⟨a, by rw [mul_comm, hab]⟩, hb', hb⟩

private theorem half_bound {d m : ℕ} (hd : d ∣ m) (hlt : d < m) : d ≤ m / 2 := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    by_contra h
    have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul_left d hk
  omega

-- The complementary divisor lies strictly between all proper-index values and F_m.
private theorem extra_factor {m d : ℕ} (hd : d ∣ m) (hd3 : 3 ≤ d)
    (hlt : d < m) :
    ∃ k, Nat.fib m = Nat.fib d * k ∧ Nat.fib (m / 2) < k ∧ k < Nat.fib m := by
  have hs : Nat.fib (m / 2) * Nat.fib (m / 2) < Nat.fib m := by
    refine lt_of_lt_of_le ?_ (Nat.fib_mono (show 2 * (m / 2) ≤ m by omega))
    rw [Nat.fib_two_mul]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.fib_pos.mpr (by omega))
    have := Nat.fib_lt_fib_succ (show 2 ≤ m / 2 by omega)
    omega
  obtain ⟨k, hk⟩ := Nat.fib_dvd d m hd
  have hbig : Nat.fib (m / 2) < k := by
    by_contra! h
    exact hs.not_ge (hk.le.trans (Nat.mul_le_mul (Nat.fib_mono (half_bound hd hlt)) h))
  have hf : 1 < Nat.fib d := by
    rw [← Nat.fib_two]
    exact (Nat.fib_lt_fib le_rfl).mpr hd3
  refine ⟨k, hk, hbig, ?_⟩
  rw [hk]
  simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hf (show 0 < k by omega)

theorem OMA.solution : OMA.R_oeis_a080651_R1.H2 := by
  intro m hm hc htwice heq
  have hm0 : m ≠ 0 := by omega
  have hf0 : Nat.fib m ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  let s := m.divisors.erase 1
  let t := s.image Nat.fib
  have lower : ∀ d ∈ s, 2 ≤ d := by
    intro d hd
    obtain ⟨hne, hmem⟩ := mem_erase.mp hd
    have := Nat.pos_of_mem_divisors hmem
    omega
  have hcard : t.card + 1 = (Nat.fib m).divisors.card := by
    have hinj : Set.InjOn Nat.fib s := by
      intro a ha b hb hab
      exact Nat.fib_strictMonoOn.injOn (lower a ha) (lower b hb) hab
    rw [← heq, show t.card = s.card from card_image_of_injOn hinj]
    exact card_erase_add_one (Nat.one_mem_divisors.mpr hm0)
  have hsub : t ⊆ (Nat.fib m).divisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.fib_dvd d m (Nat.dvd_of_mem_divisors
      (mem_erase.mp hd).2), hf0⟩
  have outside : ∀ k, Nat.fib (m / 2) < k → k < Nat.fib m → k ∉ t := by
    intro k hbig hsmall h
    obtain ⟨d, hd, rfl⟩ := mem_image.mp h
    have hdm := Nat.dvd_of_mem_divisors (mem_erase.mp hd).2
    have hlt : d < m := lt_of_not_ge fun hle => hsmall.not_ge (Nat.fib_mono hle)
    exact hbig.not_ge (Nat.fib_mono (half_bound hdm hlt))
  -- Under equality there is room for exactly one divisor outside t.
  have fill : ∀ k, k ∣ Nat.fib m → Nat.fib (m / 2) < k → k < Nat.fib m →
      insert k t = (Nat.fib m).divisors := by
    intro k hk hbig hsmall
    apply eq_of_subset_of_card_le (insert_subset (Nat.mem_divisors.mpr ⟨hk, hf0⟩) hsub)
    rw [card_insert_of_notMem (outside k hbig hsmall), hcard]
  have heven : 2 ∣ m := by
    obtain ⟨d, hd, hd3, hlt⟩ := large_factor (by omega : 5 ≤ m) hc
    obtain ⟨k, hk, hbig, hsmall⟩ := extra_factor hd hd3 hlt
    have hk' : k ∣ Nat.fib m := ⟨Nat.fib d, by rw [mul_comm, ← hk]⟩
    have h1 := Nat.one_mem_divisors.mpr hf0
    rw [← fill k hk' hbig hsmall, mem_insert] at h1
    have htwo := Nat.fib_mono (show 2 ≤ m / 2 by omega)
    rw [Nat.fib_two] at htwo
    obtain ⟨a, ha, ha1⟩ := mem_image.mp (h1.resolve_left (by omega))
    have ha2 := lower a ha
    have haeq : a = 2 := Nat.fib_strictMonoOn.injOn ha2 (Set.mem_Ici.mpr le_rfl) (ha1.trans Nat.fib_two.symm)
    rw [← haeq]
    exact Nat.dvd_of_mem_divisors (mem_erase.mp ha).2
  obtain ⟨q, hq⟩ := heven
  have hqm : q ∣ m := ⟨2, by rw [mul_comm, ← hq]⟩
  have hqc : ¬ q.Prime := fun hp => htwice q hp hq
  obtain ⟨d, hd, hd3, hlt⟩ := large_factor (by omega : 5 ≤ q) hqc
  obtain ⟨k, hk, hbig, hsmall⟩ := extra_factor hqm (by omega) (by omega)
  obtain ⟨l, hl, hbig', hsmall'⟩ := extra_factor (hd.trans hqm) hd3 (by omega)
  have hk' : k ∣ Nat.fib m := ⟨Nat.fib q, by rw [mul_comm, ← hk]⟩
  have hl' : l ∣ Nat.fib m := ⟨Nat.fib d, by rw [mul_comm, ← hl]⟩
  have h : l ∈ (Nat.fib m).divisors := Nat.mem_divisors.mpr ⟨hl', hf0⟩
  rw [← fill k hk' hbig hsmall, mem_insert] at h
  have hlk := h.resolve_right (outside l hbig' hsmall')
  subst l
  have hlt' := (Nat.fib_lt_fib (show 2 ≤ d by omega)).mpr hlt
  exact (Nat.mul_lt_mul_of_pos_right hlt' (show 0 < k by omega)).ne (hl.symm.trans hk)
