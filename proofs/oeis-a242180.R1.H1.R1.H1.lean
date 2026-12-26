import OMAReductions.R_oeis_a242180_R1_H1_R1

-- Step oeis-a242180.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a242180.R1.H1.R1
-- Credit: @seionwon
-- H1 := ∀ n : ℕ, 1375 < n → n ≤ 2375 → (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n

open OMA.S_oeis_a242180 OMA.R_oeis_a242180_R1 Finset

private lemma my_geom_sum_lt (B : ℕ) (hB : 0 < B) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, (B - 1) * B ^ j < B ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := my_geom_sum_lt B hB k
    have hmul : (B - 1) * B ^ k + B ^ k = B * B ^ k := by
      cases B with
      | zero => omega
      | succ b => simp [add_mul]
    omega

private lemma weight_digit_of_bound {α : Type*} (s : Finset α) (w : α → ℕ) (B k : ℕ)
    (hB0 : 0 < B) (hsmall : ∀ j ≤ k, (s.filter (fun x => w x = j)).card < B) :
    (∑ x ∈ s, B ^ w x) / B ^ k % B = (s.filter (fun x => w x = k)).card := by
  classical
  let lo (x : α) := if w x < k then B ^ w x else 0
  let mid (x : α) := if w x = k then 1 else 0
  let hi (x : α) := if k < w x then B ^ (w x - (k + 1)) else 0
  have weight_eq (x : α) : B ^ w x = lo x + B ^ k * (mid x + B * hi x) := by
    rcases lt_trichotomy (w x) k with h | h | h
    · simp [lo, mid, hi, h, h.ne, h.not_gt]
    · simp [lo, mid, hi, h]
    · simp only [lo, mid, hi, if_neg h.not_gt, if_neg h.ne', if_pos h, zero_add]
      conv_lhs => rw [show w x = k + 1 + (w x - (k + 1)) by omega, pow_add, pow_succ]
      ring
  have hlo : (∑ x ∈ s, lo x) < B ^ k := by
    have hpart : ∑ x ∈ s, lo x = ∑ j ∈ Finset.range k, (s.filter (fun x => w x = j)).card * B ^ j := by
      rw [show (∑ x ∈ s, lo x) = ∑ x ∈ s.filter (fun x => w x < k), B ^ w x by
        rw [Finset.sum_filter]]
      rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := Finset.range k) (fun x hx => by
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have hfilt : (s.filter (fun x => w x < k)).filter (fun x => w x = j) =
          s.filter (fun x => w x = j) := by
        ext x; simp only [Finset.mem_filter]; constructor
        · rintro ⟨⟨hx, _⟩, heq⟩; exact ⟨hx, heq⟩
        · rintro ⟨hx, heq⟩; exact ⟨⟨hx, heq ▸ hj'⟩, heq⟩
      rw [hfilt]
      calc ∑ x ∈ s.filter (fun x => w x = j), B ^ w x
          = ∑ _x ∈ s.filter (fun x => w x = j), B ^ j := by
            apply Finset.sum_congr rfl; intro x hx; rw [(Finset.mem_filter.mp hx).2]
        _ = (s.filter (fun x => w x = j)).card * B ^ j := by simp
    rw [hpart]
    calc ∑ j ∈ Finset.range k, (s.filter (fun x => w x = j)).card * B ^ j
        ≤ ∑ j ∈ Finset.range k, (B - 1) * B ^ j := by
          apply Finset.sum_le_sum; intro j hj
          have hlt := hsmall j (le_of_lt (Finset.mem_range.mp hj))
          exact Nat.mul_le_mul_right _ (by omega)
      _ < B ^ k := my_geom_sum_lt B hB0 k
  have hmid : (∑ x ∈ s, mid x) = (s.filter (fun x => w x = k)).card := by
    simp [mid, Finset.sum_boole]
  simp_rw [weight_eq]
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, hmid,
    Nat.add_mul_div_left _ _ (pow_pos hB0 _), Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hsmall k le_rfl)]

private lemma subset_card_split (N M K k : ℕ) (hM : M ≤ N) (hK : k < (M + 1) * K) :
    ((Finset.Icc 1 N).powerset.filter (fun T => ∑ i ∈ T, i = k)).card ≤
      2 ^ M * ∑ r ∈ Finset.range K, Nat.choose (N - M) r := by
  let S := (Finset.Icc 1 N).powerset.filter (fun T => ∑ i ∈ T, i = k)
  let A := (Finset.Icc 1 M).powerset
  let B := (Finset.range K).biUnion (fun r => (Finset.Icc (M + 1) N).powersetCard r)
  have hinj : S.card ≤ (A ×ˢ B).card := by
    apply Finset.card_le_card_of_injOn (fun T => (T.filter (· ≤ M), T.filter (M < ·)))
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hTsum⟩
      have hTsub := Finset.mem_powerset.mp hTpow
      apply Finset.mem_product.mpr
      constructor
      · apply Finset.mem_powerset.mpr
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hiT, hile⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hTsub hiT)).1, hile⟩
      · let T2 := T.filter (M < ·)
        have hT2sub : T2 ⊆ Finset.Icc (M + 1) N := by
          intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hiT, higt⟩
          exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp (hTsub hiT)).2⟩
        have hcard : T2.card < K := by
          have h1 : (M + 1) * T2.card ≤ ∑ i ∈ T2, i := by
            calc (M + 1) * T2.card = ∑ _i ∈ T2, (M + 1) := by simp [mul_comm]
              _ ≤ ∑ i ∈ T2, i := Finset.sum_le_sum (fun i hi => by
                  have := (Finset.mem_filter.mp hi).2; omega)
          have h2 : ∑ i ∈ T2, i ≤ ∑ i ∈ T, i :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          have hlt : (M + 1) * T2.card < (M + 1) * K := by omega
          exact Nat.lt_of_mul_lt_mul_left hlt
        exact Finset.mem_biUnion.mpr ⟨T2.card, Finset.mem_range.mpr hcard,
          Finset.mem_powersetCard.mpr ⟨hT2sub, rfl⟩⟩
    · intro T₁ _ T₂ _ heq
      have h1 : T₁.filter (· ≤ M) = T₂.filter (· ≤ M) := congrArg Prod.fst heq
      have h2 : T₁.filter (M < ·) = T₂.filter (M < ·) := congrArg Prod.snd heq
      ext i
      by_cases hi : i ≤ M
      · have := Finset.ext_iff.mp h1 i
        simpa [Finset.mem_filter, hi] using this
      · have hgt : M < i := by omega
        have := Finset.ext_iff.mp h2 i
        simpa [Finset.mem_filter, hgt] using this
  have hA : A.card = 2 ^ M := by
    simp [A, Nat.card_Icc]
  have hB : B.card ≤ ∑ r ∈ Finset.range K, Nat.choose (N - M) r := by
    calc B.card ≤ ∑ r ∈ Finset.range K, ((Finset.Icc (M + 1) N).powersetCard r).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range K, Nat.choose (N - M) r := by
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.card_powersetCard, Nat.card_Icc]
          have : N + 1 - (M + 1) = N - M := by omega
          rw [this]
  calc S.card ≤ (A ×ˢ B).card := hinj
    _ = A.card * B.card := Finset.card_product A B
    _ ≤ 2 ^ M * ∑ r ∈ Finset.range K, Nat.choose (N - M) r := by
        rw [hA]; exact Nat.mul_le_mul_left _ hB

private lemma q_lt_pow_280 (k : ℕ) (hk : k ≤ 2375) : q k < 2 ^ 280 := by
  rw [q_eq_subset_count, powerset_sum_bounded k 2375 hk]
  have hle := subset_card_split 2375 118 20 k (by decide) (by omega)
  have hnum : 2 ^ 118 * (∑ r ∈ Finset.range 20, Nat.choose (2375 - 118) r) < 2 ^ 280 := by
    decide +kernel
  exact lt_of_le_of_lt hle hnum

private def eulerV : ℕ :=
  (List.range 2375).foldl (fun v i => (v + (v <<< (280 * (i + 1)))) % (2 ^ 280) ^ 2376) 1

private lemma q_eq_packed_aux (N bits n : ℕ) (hn : n ≤ N)
    (hsmall : ∀ j ≤ n, q j < 2 ^ bits) :
    q n = ((List.range N).foldl
      (fun v i => (v + (v <<< (bits * (i + 1)))) % (2 ^ bits) ^ (N + 1)) 1 / (2 ^ bits) ^ n) % 2 ^ bits := by
  have hB0 : 0 < 2 ^ bits := by positivity
  have hsmall' : ∀ j ≤ n, ((Finset.Icc 1 N).powerset.filter (fun T => ∑ i ∈ T, i = j)).card < 2 ^ bits := by
    intro j hj
    rw [← powerset_sum_bounded j N (hj.trans hn), ← q_eq_subset_count]
    exact hsmall j hj
  have h1 : q n = (∏ i ∈ Finset.Icc 1 N, ((2 ^ bits) ^ i + 1)) / (2 ^ bits) ^ n % 2 ^ bits := by
    rw [q_eq_subset_count, powerset_sum_bounded n N hn, Finset.prod_add_one]
    have hex (t : Finset ℕ) : (∏ i ∈ t, (2 ^ bits) ^ i) = (2 ^ bits) ^ (∑ i ∈ t, i) :=
      Finset.prod_pow_eq_pow_sum t id (2 ^ bits)
    simp_rw [hex]
    exact (weight_digit_of_bound _ (fun t => ∑ i ∈ t, i) (2 ^ bits) n hB0 hsmall').symm
  rw [h1, interval_euler_product]
  have hm := truncated_euler bits N N 1
  rw [one_mul] at hm
  exact packed_digit_congr hn hm.symm

private lemma q_eq_eulerV_digit (n : ℕ) (hn : n ≤ 2375) :
    q n = (eulerV / (2 ^ 280) ^ n) % 2 ^ 280 :=
  q_eq_packed_aux 2375 280 n hn (fun j hj => q_lt_pow_280 j (hj.trans hn))

private def lcmRange : ℕ → ℕ
  | 0 => 1
  | m + 1 => Nat.lcm (lcmRange m) (m + 1)

private lemma dvd_lcmRange : ∀ m d : ℕ, 1 ≤ d → d ≤ m → d ∣ lcmRange m
  | 0, _, h1, h2 => by omega
  | m + 1, d, h1, h2 => by
    unfold lcmRange
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact Nat.dvd_lcm_right _ _
    · exact dvd_trans (dvd_lcmRange m d h1 (by omega)) (Nat.dvd_lcm_left _ _)

private def stripRad (P : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x =>
    let g := Nat.gcd x P
    match Nat.beq g 1 with
    | true => x
    | false => stripRad P k (x / g)

private lemma stripRad_dvd (P : ℕ) : ∀ k x : ℕ, stripRad P k x ∣ x
  | 0, _ => dvd_refl _
  | k + 1, x => by
    unfold stripRad
    dsimp only
    cases h : Nat.beq (Nat.gcd x P) 1 with
    | true => exact dvd_refl _
    | false =>
      exact dvd_trans (stripRad_dvd P k (x / Nat.gcd x P)) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x P))

private def checkOne (P qn : ℕ) : Bool :=
  let r := stripRad P 4 qn
  Nat.blt 0 qn && Nat.beq (Nat.gcd r P) 1 && Nat.blt qn (r * r)

private lemma checkOne_sound {M n : ℕ} (hnM : n ≤ M)
    (h : checkOne (lcmRange M) (q n) = true) :
    (∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p) ^ 2 < q n := by
  classical
  unfold checkOne at h
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  rcases h with ⟨⟨hqpos, hgcd⟩, hlt⟩
  set r := stripRad (lcmRange M) 4 (q n)
  have hrdvd : r ∣ q n := stripRad_dvd (lcmRange M) 4 (q n)
  set S := ∏ p ∈ (q n).primeFactors with p ≤ n, p ^ (q n).factorization p
  have hSdvd : S ∣ q n := by
    have hst : S * (∏ p ∈ (q n).primeFactors with ¬ p ≤ n, p ^ (q n).factorization p) = q n :=
      (Finset.prod_filter_mul_prod_filter_not (q n).primeFactors (fun p => p ≤ n)
        (fun p => p ^ (q n).factorization p)).trans
        (Nat.prod_primeFactors_pow_factorization hqpos.ne').symm
    exact ⟨_, hst.symm⟩
  have hScop : Nat.Coprime S r := by
    apply Nat.Coprime.prod_left
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpMem, hple⟩
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpMem
    have hpLcm : p ∣ lcmRange M := dvd_lcmRange M p hpPrime.one_lt.le (hple.trans hnM)
    have hnot : ¬ p ∣ r := by
      intro hpr
      have hd := Nat.dvd_gcd hpr hpLcm
      rw [hgcd] at hd
      exact hpPrime.not_dvd_one hd
    exact (hpPrime.coprime_iff_not_dvd.mpr hnot).pow_left _
  have hmuldvd : S * r ∣ q n := hScop.mul_dvd_of_dvd_of_dvd hSdvd hrdvd
  have hle : S * r ≤ q n := Nat.le_of_dvd hqpos hmuldvd
  have hrpos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hrp
    · rw [hr0] at hlt; simp at hlt
    · exact hrp
  have hsq1 : S ^ 2 * (r * r) ≤ q n * q n := by
    have : (S * r) * (S * r) ≤ q n * q n := Nat.mul_le_mul hle hle
    linarith
  have hsq2 : q n * q n < q n * (r * r) := Nat.mul_lt_mul_of_pos_left hlt hqpos
  have hsq3 : S ^ 2 * (r * r) < q n * (r * r) := lt_of_le_of_lt hsq1 hsq2
  exact Nat.lt_of_mul_lt_mul_right hsq3

private def mask280 : ℕ := (1 <<< 280) - 1

private lemma land_mask280 (v : ℕ) : v &&& mask280 = v % 2 ^ 280 := by
  have hm : mask280 = 2 ^ 280 - 1 := by simp [mask280, Nat.shiftLeft_eq]
  rw [hm]
  exact Nat.and_two_pow_sub_one_eq_mod v 280

private def checkChunk (P : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, v =>
    match checkOne P (v &&& mask280) with
    | false => false
    | true => checkChunk P c (v >>> 280)

private lemma checkChunk_sound (P : ℕ) :
    ∀ c v j, j < c → checkChunk P c v = true →
      checkOne P ((v / (2 ^ 280) ^ j) % 2 ^ 280) = true
  | 0, _, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | c + 1, v, j, hj, h => by
    unfold checkChunk at h
    cases hc : checkOne P (v &&& mask280) with
    | false => rw [hc] at h; contradiction
    | true =>
      rw [hc] at h
      cases j with
      | zero =>
        rw [land_mask280] at hc
        simpa using hc
      | succ j =>
        have ih := checkChunk_sound P c (v >>> 280) j (by omega) h
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_succ'] at ih
        exact ih

private def checkAllWindows : Bool :=
  let v0 := eulerV >>> (280 * 1376)
  match checkChunk (lcmRange 1535) 160 v0 with
  | false => false
  | true =>
    let v1 := v0 >>> (280 * 160)
    match checkChunk (lcmRange 1663) 128 v1 with
    | false => false
    | true =>
      let v2 := v1 >>> (280 * 128)
      checkChunk (lcmRange 2375) 712 v2

private lemma checkAllWindows_ok : checkAllWindows = true := by decide +kernel

private lemma shift_shift (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

private lemma shift_div (x a b : ℕ) : (x >>> (280 * a)) / (2 ^ 280) ^ b = x / (2 ^ 280) ^ (a + b) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_mul, ← pow_add]

private lemma checkAllWindows_split :
    checkChunk (lcmRange 1535) 160 (eulerV >>> (280 * 1376)) = true ∧
    checkChunk (lcmRange 1663) 128 (eulerV >>> (280 * 1536)) = true ∧
    checkChunk (lcmRange 2375) 712 (eulerV >>> (280 * 1664)) = true := by
  have hmain := checkAllWindows_ok
  unfold checkAllWindows at hmain
  generalize eulerV = V at hmain ⊢
  dsimp only at hmain
  rcases Bool.eq_false_or_eq_true (checkChunk (lcmRange 1535) 160 (V >>> (280 * 1376))) with h1 | h1
  · rw [h1] at hmain
    dsimp only at hmain
    rcases Bool.eq_false_or_eq_true (checkChunk (lcmRange 1663) 128 (V >>> (280 * 1376) >>> (280 * 160))) with h2 | h2
    · rw [h2] at hmain
      dsimp only at hmain
      rw [shift_shift, show 280 * 1376 + 280 * 160 = 280 * 1536 by omega] at h2
      rw [shift_shift, shift_shift,
        show 280 * 1376 + 280 * 160 + 280 * 128 = 280 * 1664 by omega] at hmain
      exact ⟨h1, h2, hmain⟩
    · rw [h2] at hmain; contradiction
  · rw [h1] at hmain; contradiction

theorem OMA.solution : OMA.R_oeis_a242180_R1_H1_R1.H1 := by
  intro n hlo hhi
  obtain ⟨h1, h2, h3⟩ := checkAllWindows_split
  by_cases h1535 : n ≤ 1535
  · have hc := checkChunk_sound (lcmRange 1535) 160 (eulerV >>> (280 * 1376)) (n - 1376) (by omega) h1
    rw [shift_div, show 1376 + (n - 1376) = n by omega, ← q_eq_eulerV_digit n hhi] at hc
    exact checkOne_sound h1535 hc
  · by_cases h1663 : n ≤ 1663
    · have hc := checkChunk_sound (lcmRange 1663) 128 (eulerV >>> (280 * 1536)) (n - 1536) (by omega) h2
      rw [shift_div, show 1536 + (n - 1536) = n by omega, ← q_eq_eulerV_digit n hhi] at hc
      exact checkOne_sound h1663 hc
    · have hc := checkChunk_sound (lcmRange 2375) 712 (eulerV >>> (280 * 1664)) (n - 1664) (by omega) h3
      rw [shift_div, show 1664 + (n - 1664) = n by omega, ← q_eq_eulerV_digit n hhi] at hc
      exact checkOne_sound hhi hc
