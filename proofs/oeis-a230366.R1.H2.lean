import OMAReductions.R_oeis_a230366_R1

-- Step oeis-a230366.R1.H2: hypothesis H2 of reduction oeis-a230366.R1
-- Credit: @markgoho

namespace OMA_oeis_a230366_R1_H2

open OMA.S_oeis_a230366

private def fullSum (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.range N, k ^ 2 % N

private lemma sq_sub_mod_eq {N k : ℕ} (hk : k ≤ N) :
    (N - k) ^ 2 % N = k ^ 2 % N := by
  have h1 : (N - k) ^ 2 + 2 * N * k = N * N + k ^ 2 := by
    zify [hk]
    ring
  have h2 : ((N - k) ^ 2 + 2 * N * k) % N = (N * N + k ^ 2) % N := congrArg (· % N) h1
  rw [show 2 * N * k = N * (2 * k) by ring, Nat.add_mul_mod_self_left,
      Nat.mul_add_mod] at h2
  exact h2

private lemma two_mul_a_eq_fullSum {N : ℕ} (hodd : Odd N) :
    2 * a N = fullSum N := by
  obtain ⟨m, rfl⟩ := hodd
  have hdiv : (2 * m + 1) / 2 = m := by omega
  unfold a fullSum
  rw [hdiv]
  have hsplit : Finset.range (2 * m + 1) =
      insert 0 (Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [Finset.sum_union hdisj]
  have hzero : 0 ^ 2 % (2 * m + 1) = 0 := by simp
  rw [hzero, zero_add]
  have hhi : ∑ k ∈ Finset.Icc (m + 1) (2 * m), k ^ 2 % (2 * m + 1) =
      ∑ k ∈ Finset.Icc 1 m, k ^ 2 % (2 * m + 1) := by
    refine Finset.sum_bij (fun k _ => 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k1 hk1 k2 hk2 h
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    · intro k hk
      refine ⟨2 * m + 1 - k, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at hk ⊢; omega
      · simp only [Finset.mem_Icc] at hk; omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact (sq_sub_mod_eq (by omega)).symm
  rw [hhi, two_mul]

private lemma card_units_pow_three (e : ℕ) (he : 1 ≤ e) :
    ((Finset.range (3 ^ e)).filter (fun k => ¬ 3 ∣ k)).card = 2 * 3 ^ (e - 1) := by
  have hpow : 3 ^ e = 3 * 3 ^ (e - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ e)) (p := fun k => 3 ∣ k)
  rw [Finset.card_range] at hpart
  have hdiv3 : ((Finset.range (3 ^ e)).filter (fun k => 3 ∣ k)).card = 3 ^ (e - 1) := by
    have heq : (Finset.range (3 ^ e)).filter (fun k => 3 ∣ k) =
        (Finset.range (3 ^ (e - 1))).image (fun m => 3 * m) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hx, ⟨m, rfl⟩⟩
        exact ⟨m, by omega, rfl⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨by omega, ⟨m, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  omega

private lemma sum_units_pow_three (e : ℕ) (he : 1 ≤ e) :
    ∑ k ∈ (Finset.range (3 ^ e)).filter (fun k => ¬ 3 ∣ k), k ^ 2 % (3 ^ e) =
      3 ^ (e - 1) * (3 ^ e - 1) := by
  set N := 3 ^ e
  set M := 3 ^ (e - 1)
  have hN : N = 3 * M := by
    change 3 ^ e = 3 * 3 ^ (e - 1)
    conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ']
  have hMpos : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hNodd : N % 2 = 1 := by
    change (3 ^ e) % 2 = 1
    rw [Nat.pow_mod]; norm_num
  set U := (Finset.range N).filter (fun k => ¬ 3 ∣ k)
  set Ulo := (Finset.Icc 1 (N / 2)).filter (fun k => ¬ 3 ∣ k)
  set Uhi := (Finset.Icc (N / 2 + 1) (N - 1)).filter (fun k => ¬ 3 ∣ k)
  have hU_split : U = Ulo ∪ Uhi := by
    ext k
    simp only [U, Ulo, Uhi, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hk, hnd⟩
      have hk0 : k ≠ 0 := by intro h; subst h; exact hnd (dvd_zero 3)
      by_cases hle : k ≤ N / 2
      · left; exact ⟨⟨by omega, hle⟩, hnd⟩
      · right; exact ⟨⟨by omega, by omega⟩, hnd⟩
    · rintro (⟨⟨_, _⟩, hnd⟩ | ⟨⟨_, _⟩, hnd⟩)
      · exact ⟨by omega, hnd⟩
      · exact ⟨by omega, hnd⟩
  have hU_disj : Disjoint Ulo Uhi := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Ulo, Uhi, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    omega
  have hhi_sum : ∑ k ∈ Uhi, k ^ 2 % N = ∑ k ∈ Ulo, k ^ 2 % N := by
    refine Finset.sum_bij (fun k _ => N - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Uhi, Ulo, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro h3
      exact hk.2 (by omega)
    · intro k1 hk1 k2 hk2 h
      simp only [Uhi, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
      omega
    · intro k hk
      simp only [Uhi, Ulo, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨N - k, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
      intro h3
      exact hk.2 (by omega)
    · intro k hk
      simp only [Uhi, Finset.mem_filter, Finset.mem_Icc] at hk
      exact (sq_sub_mod_eq (by omega)).symm
  have hUlo_card : Ulo.card = M := by
    have hhi_card : Uhi.card = Ulo.card := by
      refine Finset.card_bij (fun k _ => N - k) ?_ ?_ ?_
      · intro k hk
        simp only [Uhi, Ulo, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨by omega, by omega⟩, fun h3 => hk.2 (by omega)⟩
      · intro k1 hk1 k2 hk2 h
        simp only [Uhi, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
        omega
      · intro k hk
        simp only [Uhi, Ulo, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨N - k, ⟨⟨by omega, by omega⟩, fun h3 => hk.2 (by omega)⟩, by omega⟩
    have hUcard : U.card = 2 * M := card_units_pow_three e he
    rw [hU_split, Finset.card_union_of_disjoint hU_disj, hhi_card] at hUcard
    omega
  set Q := (Finset.range M).image (fun t => 3 * t + 1)
  have hQ_card : Q.card = M := by
    rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have himg_sub : Ulo.image (fun k => k ^ 2 % N) ⊆ Q := by
    intro r hr
    rw [Finset.mem_image] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    simp only [Ulo, Finset.mem_filter, Finset.mem_Icc] at hk
    have hlt : k ^ 2 % N < N := Nat.mod_lt _ (by omega)
    have hmod3 : (k ^ 2 % N) % 3 = 1 := by
      have h3N : 3 ∣ N := ⟨M, hN⟩
      rw [Nat.mod_mod_of_dvd _ h3N]
      have hk3 : k % 3 = 1 ∨ k % 3 = 2 := by
        have := hk.2
        omega
      rcases hk3 with h1 | h2
      · rw [Nat.pow_mod, h1]
      · rw [Nat.pow_mod, h2]
    rw [Finset.mem_image]
    refine ⟨(k ^ 2 % N) / 3, Finset.mem_range.mpr (by omega), by omega⟩
  have hinj : Set.InjOn (fun k => k ^ 2 % N) (Ulo : Set ℕ) := by
    intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_coe, Ulo, Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
    have haux : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ N / 2 → ¬ 3 ∣ b → a ^ 2 % N = b ^ 2 % N → a = b := by
      intro a b ha hab hb hnd hmod
      have hdvd : N ∣ (b - a) * (b + a) := by
        have hdiff : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by
          zify [hab, show a ^ 2 ≤ b ^ 2 from Nat.pow_le_pow_left hab 2]
          ring
        rw [← hdiff]
        exact (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hab 2)).mp hmod
      have hnotboth : ¬ (3 ∣ (b - a) ∧ 3 ∣ (b + a)) := by
        rintro ⟨h1, h2⟩
        have : 3 ∣ (b - a) + (b + a) := dvd_add h1 h2
        have h2b : (b - a) + (b + a) = 2 * b := by omega
        rw [h2b] at this
        exact hnd (by omega)
      have hcop_or : Nat.Coprime N (b - a) ∨ Nat.Coprime N (b + a) := by
        by_cases h1 : 3 ∣ (b - a)
        · right
          have h2 : ¬ 3 ∣ (b + a) := fun h => hnotboth ⟨h1, h⟩
          exact Nat.Coprime.pow_left e ((Nat.prime_three.coprime_iff_not_dvd).mpr h2)
        · left
          exact Nat.Coprime.pow_left e ((Nat.prime_three.coprime_iff_not_dvd).mpr h1)
      rcases hcop_or with hcop | hcop
      · have hsum : N ∣ b + a := hcop.dvd_of_dvd_mul_left hdvd
        have hle := Nat.le_of_dvd (by omega) hsum
        omega
      · have hsub : N ∣ b - a := hcop.dvd_of_dvd_mul_right hdvd
        by_cases h0 : b - a = 0
        · omega
        · have hle := Nat.le_of_dvd (by omega) hsub
          omega
    rcases le_total k1 k2 with hle | hle
    · exact haux k1 k2 hk1.1.1 hle hk2.1.2 hk2.2 heq
    · exact (haux k2 k1 hk2.1.1 hle hk1.1.2 hk1.2 heq.symm).symm
  have himg_eq : Ulo.image (fun k => k ^ 2 % N) = Q := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_image_of_injOn hinj, hUlo_card, hQ_card]
  have hUlo_sum : ∑ k ∈ Ulo, k ^ 2 % N = ∑ t ∈ Finset.range M, (3 * t + 1) := by
    have h1 : ∑ k ∈ Ulo, k ^ 2 % N = ∑ r ∈ Ulo.image (fun k => k ^ 2 % N), r := by
      rw [Finset.sum_image hinj]
    rw [h1, himg_eq, Finset.sum_image (fun a _ b _ h => by omega)]
  have hQ_sum : 2 * ∑ t ∈ Finset.range M, (3 * t + 1) = M * (3 * M - 1) := by
    clear hUlo_sum himg_eq hinj himg_sub hQ_card hUlo_card hhi_sum hU_disj hU_split hNodd hN hMpos
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      cases m with
      | zero => simp
      | succ m' =>
        zify [show 1 ≤ 3 * (m' + 1) by omega, show 1 ≤ 3 * (m' + 1 + 1) by omega]
        ring
  rw [hU_split, Finset.sum_union hU_disj, hhi_sum, ← two_mul, hUlo_sum, hQ_sum, ← hN]

private lemma fullSum_step (M : ℕ) (hM : 0 < M) :
    ∑ k ∈ (Finset.range (9 * M)).filter (fun k => 3 ∣ k), k ^ 2 % (9 * M) =
      27 * fullSum M := by
  have heq : (Finset.range (9 * M)).filter (fun k => 3 ∣ k) =
      (Finset.range (3 * M)).image (fun m => 3 * m) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hx, ⟨m, rfl⟩⟩
      exact ⟨m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨by omega, ⟨m, rfl⟩⟩
  rw [heq, Finset.sum_image (fun a _ b _ h => by omega)]
  have hterm : ∀ m : ℕ, (3 * m) ^ 2 % (9 * M) = 9 * (m ^ 2 % M) := by
    intro m
    rw [show (3 * m) ^ 2 = 9 * m ^ 2 by ring, Nat.mul_mod_mul_left]
  simp_rw [hterm, ← Finset.mul_sum]
  have h3M : ∑ m ∈ Finset.range (3 * M), m ^ 2 % M = 3 * fullSum M := by
    unfold fullSum
    have h1 : 3 * M = M + M + M := by ring
    rw [h1, Finset.sum_range_add, Finset.sum_range_add]
    have hper : ∀ c : ℕ, ∑ x ∈ Finset.range M, (c * M + x) ^ 2 % M =
        ∑ x ∈ Finset.range M, x ^ 2 % M := by
      intro c
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsq : (c * M + x) ^ 2 = M * (c ^ 2 * M + 2 * c * x) + x ^ 2 := by ring
      rw [hsq, Nat.mul_add_mod]
    have hp1 := hper 1
    have hp2 := hper 2
    simp only [one_mul] at hp1
    rw [show M + M = 2 * M by ring]
    rw [hp1, hp2]
    ring
  rw [h3M]
  ring

private lemma fullSum_pow_three (j : ℕ) :
    fullSum (3 ^ (2 * j + 1)) = 2 * (3 ^ j * (3 ^ (j + 1) - 1) / 2) ^ 2 := by
  induction j with
  | zero =>
    decide
  | succ j ih =>
    have hpow : 3 ^ (2 * (j + 1) + 1) = 9 * 3 ^ (2 * j + 1) := by
      rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, pow_add]
      ring
    have hsplit : fullSum (3 ^ (2 * (j + 1) + 1)) =
        (∑ k ∈ (Finset.range (3 ^ (2 * (j + 1) + 1))).filter (fun k => 3 ∣ k),
            k ^ 2 % (3 ^ (2 * (j + 1) + 1))) +
        (∑ k ∈ (Finset.range (3 ^ (2 * (j + 1) + 1))).filter (fun k => ¬ 3 ∣ k),
            k ^ 2 % (3 ^ (2 * (j + 1) + 1))) := by
      unfold fullSum
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have h1 : ∑ k ∈ (Finset.range (3 ^ (2 * (j + 1) + 1))).filter (fun k => 3 ∣ k),
        k ^ 2 % (3 ^ (2 * (j + 1) + 1)) = 27 * fullSum (3 ^ (2 * j + 1)) := by
      rw [hpow]
      exact fullSum_step (3 ^ (2 * j + 1)) (Nat.pos_of_ne_zero (pow_ne_zero _ (by decide)))
    have h2 : ∑ k ∈ (Finset.range (3 ^ (2 * (j + 1) + 1))).filter (fun k => ¬ 3 ∣ k),
        k ^ 2 % (3 ^ (2 * (j + 1) + 1)) =
          3 ^ (2 * (j + 1)) * (3 ^ (2 * (j + 1) + 1) - 1) := by
      have := sum_units_pow_three (2 * (j + 1) + 1) (by omega)
      simpa using this
    rw [h1, h2, ih]
    have heven1 : 2 ∣ 3 ^ j * (3 ^ (j + 1) - 1) := by
      apply dvd_mul_of_dvd_right
      have hodd : 3 ^ (j + 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    have heven2 : 2 ∣ 3 ^ (j + 1) * (3 ^ (j + 1 + 1) - 1) := by
      apply dvd_mul_of_dvd_right
      have hodd : 3 ^ (j + 1 + 1) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
      omega
    set A := 3 ^ j * (3 ^ (j + 1) - 1) / 2
    set B := 3 ^ (j + 1) * (3 ^ (j + 1 + 1) - 1) / 2
    have hA : 2 * A = 3 ^ j * (3 ^ (j + 1) - 1) := Nat.mul_div_cancel' heven1
    have hB : 2 * B = 3 ^ (j + 1) * (3 ^ (j + 1 + 1) - 1) := Nat.mul_div_cancel' heven2
    have h4 : 4 * (27 * (2 * A ^ 2) + 3 ^ (2 * (j + 1)) * (3 ^ (2 * (j + 1) + 1) - 1)) =
        4 * (2 * B ^ 2) := by
      have hA2 : 4 * A ^ 2 = (2 * A) ^ 2 := by ring
      have hB2 : 4 * B ^ 2 = (2 * B) ^ 2 := by ring
      have hp1 : 1 ≤ 3 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
      have hp2 : 1 ≤ 3 ^ (j + 1 + 1) := Nat.one_le_pow _ _ (by decide)
      have hp3 : 1 ≤ 3 ^ (2 * (j + 1) + 1) := Nat.one_le_pow _ _ (by decide)
      zify [hp1, hp2, hp3] at hA hB ⊢
      calc (4 : ℤ) * (27 * (2 * (A : ℤ) ^ 2) + (3 : ℤ) ^ (2 * (j + 1)) * ((3 : ℤ) ^ (2 * (j + 1) + 1) - 1))
        _ = 54 * (2 * (A : ℤ)) ^ 2 + 4 * (3 : ℤ) ^ (2 * (j + 1)) * ((3 : ℤ) ^ (2 * (j + 1) + 1) - 1) := by ring
        _ = 54 * ((3 : ℤ) ^ j * ((3 : ℤ) ^ (j + 1) - 1)) ^ 2 +
            4 * (3 : ℤ) ^ (2 * (j + 1)) * ((3 : ℤ) ^ (2 * (j + 1) + 1) - 1) := by rw [hA]
        _ = 2 * ((3 : ℤ) ^ (j + 1) * ((3 : ℤ) ^ (j + 1 + 1) - 1)) ^ 2 := by
            rw [show 2 * (j + 1) = j + j + 2 by omega]
            simp only [pow_add, pow_succ]
            ring
        _ = 2 * (2 * (B : ℤ)) ^ 2 := by rw [← hB]
        _ = 4 * (2 * (B : ℤ) ^ 2) := by ring
    omega

end OMA_oeis_a230366_R1_H2

theorem OMA.solution : OMA.R_oeis_a230366_R1.H2 := by
  intro j
  have hodd : Odd (3 ^ (2 * j + 1)) := Odd.pow (by decide)
  have h1 := OMA_oeis_a230366_R1_H2.two_mul_a_eq_fullSum hodd
  have h2 := OMA_oeis_a230366_R1_H2.fullSum_pow_three j
  omega
