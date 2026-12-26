import OMAReductions.R_Erdos32_erdos_32_R1_H2_R1

/-
Asymptotic density zero of `k` with `¬ 312018 ∣ catalan k`.

Since `312018 = 2 * 3 * 7 * 17 * 19 * 23` is squarefree, it suffices to show that for every prime
`p` and every `ε > 0`, the set `{k < t | ¬ p ∣ catalan k}` eventually has size at most `ε * t`.
Using `(k + 1) * catalan k = (2 * k).choose k` and Legendre's formula `padicValNat_factorial`,
each base-`p` digit `j` of `k` with `2 * ((k / p ^ j) % p) ≥ p` contributes at least `1` to
`padicValNat p ((2 * k).choose k)`. Choosing `R` with `2 / p ^ R ≤ ε / 2` and splitting `R * L`
digits into `R` disjoint blocks of length `L`, a union bound gives fraction at most
`R * (((p + 1) / 2 : ℝ) / p) ^ L → 0` of indices having fewer than `R` high digits.
-/

namespace OMA.Erdos32Catalan

open Filter Finset

private lemma digit_mod_pow (p m j k : ℕ) (hj : j < m) :
    ((k % p ^ m) / p ^ j) % p = (k / p ^ j) % p := by
  by_cases hp : p = 0
  · subst hp
    have hm : 0 < m := by omega
    simp [zero_pow hm.ne']
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hpow : p ^ m = p ^ j * p ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hj.le]
  have hk_div : k / p ^ j = k / p ^ m * p ^ (m - j) + (k % p ^ m) / p ^ j := by
    have h1 : k = p ^ j * (k / p ^ m * p ^ (m - j)) + k % p ^ m := by
      calc
        k = p ^ m * (k / p ^ m) + k % p ^ m := (Nat.div_add_mod k (p ^ m)).symm
        _ = (p ^ j * p ^ (m - j)) * (k / p ^ m) + k % p ^ m := by rw [hpow]
        _ = p ^ j * (k / p ^ m * p ^ (m - j)) + k % p ^ m := by ring
    conv_lhs => rw [h1]
    rw [Nat.mul_add_div (pow_pos hp_pos j)]
  have hmj : 1 ≤ m - j := by omega
  have hpdvd : p ∣ p ^ (m - j) := dvd_pow_self p (by omega)
  rw [hk_div, Nat.add_mod]
  have hzero : (k / p ^ m * p ^ (m - j)) % p = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hpdvd _)
  rw [hzero, zero_add, Nat.mod_mod]

private lemma two_mul_div_le_div_two_mul (k d : ℕ) :
    2 * (k / d) ≤ (2 * k) / d := by
  by_cases hd : d = 0
  · subst hd; simp
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  rw [Nat.le_div_iff_mul_le hd_pos]
  have h := Nat.div_mul_le_self k d
  nlinarith

private lemma carry_step (p k j : ℕ) (hp : p.Prime)
    (hdig : p ≤ 2 * ((k / p ^ j) % p)) :
    2 * (k / p ^ (j + 1)) + 1 ≤ (2 * k) / p ^ (j + 1) := by
  have hpos : 0 < p ^ (j + 1) := pow_pos hp.pos _
  rw [Nat.le_div_iff_mul_le hpos]
  have hq : k / p ^ (j + 1) = (k / p ^ j) / p := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have hdecomp : k / p ^ j = (k / p ^ j) / p * p + (k / p ^ j) % p := by
    rw [mul_comm]; exact (Nat.div_add_mod (k / p ^ j) p).symm
  have hk_ge : (k / p ^ j) * p ^ j ≤ k := Nat.div_mul_le_self k (p ^ j)
  have h1 : ((k / p ^ j) / p * p + (k / p ^ j) % p) * p ^ j ≤ k := by
    rw [← hdecomp]; exact hk_ge
  have hpow : p ^ (j + 1) = p * p ^ j := by rw [pow_succ, mul_comm]
  have hdig_mul : p * p ^ j ≤ 2 * ((k / p ^ j) % p) * p ^ j := Nat.mul_le_mul_right _ hdig
  rw [hq, hpow]
  nlinarith

private lemma high_digits_le_padicValNat_centralBinom (p m k : ℕ) (hp : p.Prime) :
    ((range m).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card ≤
      padicValNat p ((2 * k).choose k) := by
  have : Fact p.Prime := ⟨hp⟩
  let B := max (m + 1) (2 * k + 1)
  have h2k_lt : 2 * k < p ^ B := by
    have h1 : 2 * k < 2 ^ (2 * k + 1) := by
      have := Nat.lt_two_pow_self (n := 2 * k)
      have : 2 ^ (2 * k) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : 2 ^ (2 * k + 1) ≤ p ^ (2 * k + 1) := Nat.pow_le_pow_left hp.two_le _
    have h3 : p ^ (2 * k + 1) ≤ p ^ B := Nat.pow_le_pow_right hp.pos (le_max_right _ _)
    omega
  have hk_lt : k < p ^ B := by omega
  have hlog_2k : Nat.log p (2 * k) < B := by
    by_cases hk0 : k = 0
    · subst hk0; simp [B]
    · exact Nat.log_lt_of_lt_pow (by omega) h2k_lt
  have hlog_k : Nat.log p k < B := by
    by_cases hk0 : k = 0
    · subst hk0; simp [B]
    · exact Nat.log_lt_of_lt_pow hk0 hk_lt
  have hmul : (2 * k).choose k * (k.factorial * k.factorial) = (2 * k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    have hsub : 2 * k - k = k := by omega
    rw [hsub] at h
    simpa [mul_assoc] using h
  have hch_ne : (2 * k).choose k ≠ 0 := by
    rw [← Nat.centralBinom_eq_two_mul_choose]
    exact (Nat.centralBinom_pos k).ne'
  have hfac_ne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
  have hval := congrArg (padicValNat p) hmul
  rw [padicValNat.mul hch_ne (mul_ne_zero hfac_ne hfac_ne),
    padicValNat.mul hfac_ne hfac_ne,
    padicValNat_factorial hlog_2k, padicValNat_factorial hlog_k] at hval
  have hsub_le : ((range m).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card +
      2 * ∑ i ∈ Ico 1 B, k / p ^ i ≤ ∑ i ∈ Ico 1 B, (2 * k) / p ^ i := by
    have hcard_eq : ((range m).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card =
        ∑ i ∈ Ico 1 (m + 1), if p ≤ 2 * ((k / p ^ (i - 1)) % p) then 1 else 0 := by
      rw [card_filter]
      refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [mem_range] at hj
        rw [mem_Ico]
        omega
      · intro a _ b _ hab
        dsimp only at hab
        omega
      · intro i hi
        simp only [Finset.mem_coe, mem_Ico] at hi
        exact ⟨i - 1, by simp only [Finset.mem_coe, mem_range]; omega, by dsimp only; omega⟩
      · intro j _
        simp
    have hsplit : ∑ i ∈ Ico 1 B, (2 * k) / p ^ i =
        (∑ i ∈ Ico 1 (m + 1), (2 * k) / p ^ i) + (∑ i ∈ Ico (m + 1) B, (2 * k) / p ^ i) :=
      (Finset.sum_Ico_consecutive _ (by omega) (le_max_left _ _)).symm
    have hsplit2 : ∑ i ∈ Ico 1 B, k / p ^ i =
        (∑ i ∈ Ico 1 (m + 1), k / p ^ i) + (∑ i ∈ Ico (m + 1) B, k / p ^ i) :=
      (Finset.sum_Ico_consecutive _ (by omega) (le_max_left _ _)).symm
    have hpart1 : (∑ i ∈ Ico 1 (m + 1), if p ≤ 2 * ((k / p ^ (i - 1)) % p) then 1 else 0) +
        2 * ∑ i ∈ Ico 1 (m + 1), k / p ^ i ≤ ∑ i ∈ Ico 1 (m + 1), (2 * k) / p ^ i := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have hi1 : 1 ≤ i := (mem_Ico.mp hi).1
      split_ifs with hdig
      · have hstep := carry_step p k (i - 1) hp hdig
        have hi_eq : i - 1 + 1 = i := by omega
        rw [hi_eq] at hstep
        omega
      · have := two_mul_div_le_div_two_mul k (p ^ i)
        omega
    have hpart2 : 2 * ∑ i ∈ Ico (m + 1) B, k / p ^ i ≤ ∑ i ∈ Ico (m + 1) B, (2 * k) / p ^ i := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => two_mul_div_le_div_two_mul k (p ^ i)
    rw [hcard_eq, hsplit, hsplit2]
    omega
  omega

private lemma card_noHigh0 (p L : ℕ) :
    ((range (p ^ L)).filter (fun k => ∀ j < L, 2 * ((k / p ^ j) % p) < p)).card ≤
      ((p + 1) / 2) ^ L := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    let S := (range (p ^ (L + 1))).filter (fun k => ∀ j < L + 1, 2 * ((k / p ^ j) % p) < p)
    let T := range ((p + 1) / 2) ×ˢ
      ((range (p ^ L)).filter (fun k => ∀ j < L, 2 * ((k / p ^ j) % p) < p))
    have hinj : Set.InjOn (fun k => (k % p, k / p)) (S : Set ℕ) := by
      intro x _ y _ hxy
      simp only [Prod.mk.injEq] at hxy
      rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, hxy.1, hxy.2]
    have hmaps : Set.MapsTo (fun k => (k % p, k / p)) (S : Set ℕ) (T : Set (ℕ × ℕ)) := by
      intro k hk
      simp only [Finset.mem_coe, S, T, mem_filter, mem_range, mem_product] at hk ⊢
      refine ⟨?_, ?_, ?_⟩
      · have h0 := hk.2 0 (Nat.zero_lt_succ L)
        simp only [pow_zero, Nat.div_one] at h0
        omega
      · have hlt : k < p * p ^ L := by rw [pow_succ, mul_comm] at hk; exact hk.1
        exact Nat.div_lt_of_lt_mul hlt
      · intro j hj
        have hstep := hk.2 (j + 1) (by omega)
        rw [pow_succ, mul_comm (p ^ j) p, ← Nat.div_div_eq_div_mul] at hstep
        exact hstep
    have hle : S.card ≤ T.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hT : T.card ≤ ((p + 1) / 2) ^ (L + 1) := by
      rw [card_product, card_range, pow_succ']
      exact Nat.mul_le_mul_left _ ih
    exact hle.trans hT

private lemma card_noHighOn (p a L m : ℕ) (hp : 2 ≤ p) (hsum : a + L ≤ m) :
    ((range (p ^ m)).filter (fun k => ∀ j < L, 2 * ((k / p ^ (a + j)) % p) < p)).card ≤
      ((p + 1) / 2) ^ L * p ^ (m - L) := by
  let S := (range (p ^ m)).filter (fun k => ∀ j < L, 2 * ((k / p ^ (a + j)) % p) < p)
  let B := (range (p ^ L)).filter (fun r => ∀ j < L, 2 * ((r / p ^ j) % p) < p)
  let T := (range (p ^ a) ×ˢ range (p ^ (m - a - L))) ×ˢ B
  let f : ℕ → (ℕ × ℕ) × ℕ := fun k => ((k % p ^ a, k / p ^ (a + L)), (k / p ^ a) % p ^ L)
  have hp_pos : 0 < p := by omega
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro x _ y _ hxy
    simp only [f, Prod.mk.injEq] at hxy
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxy
    have hx1 := Nat.div_add_mod x (p ^ a)
    have hy1 := Nat.div_add_mod y (p ^ a)
    have hx2 := Nat.div_add_mod (x / p ^ a) (p ^ L)
    have hy2 := Nat.div_add_mod (y / p ^ a) (p ^ L)
    have hxa : (x / p ^ a) / p ^ L = x / p ^ (a + L) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    have hya : (y / p ^ a) / p ^ L = y / p ^ (a + L) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add]
    rw [hxa] at hx2
    rw [hya] at hy2
    have hdiv_eq : x / p ^ a = y / p ^ a := by rw [← hx2, ← hy2, h2, h3]
    rw [← hx1, ← hy1, hdiv_eq, h1]
  have hmaps : Set.MapsTo f (S : Set ℕ) (T : Set ((ℕ × ℕ) × ℕ)) := by
    intro k hk
    simp only [Finset.mem_coe, S, T, B, f, mem_filter, mem_range, mem_product] at hk ⊢
    refine ⟨⟨Nat.mod_lt k (pow_pos hp_pos a), ?_⟩, Nat.mod_lt _ (pow_pos hp_pos L), ?_⟩
    · have hpow : p ^ m = p ^ (a + L) * p ^ (m - a - L) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow] at hk
      exact Nat.div_lt_of_lt_mul hk.1
    · intro j hj
      rw [digit_mod_pow p L j (k / p ^ a) hj, Nat.div_div_eq_div_mul, ← pow_add]
      exact hk.2 j hj
  have hle : S.card ≤ T.card := Finset.card_le_card_of_injOn f hmaps hinj
  have hT : T.card ≤ ((p + 1) / 2) ^ L * p ^ (m - L) := by
    rw [card_product, card_product, card_range, card_range]
    have hpow : p ^ a * p ^ (m - a - L) = p ^ (m - L) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, mul_comm]
    exact Nat.mul_le_mul_right _ (card_noHigh0 p L)
  exact hle.trans hT

private lemma card_fewHighDigits (p R L : ℕ) (hp : 2 ≤ p) :
    ((range (p ^ (R * L))).filter
      (fun k => ((range (R * L)).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card < R)).card ≤
      R * ((p + 1) / 2) ^ L * p ^ (R * L - L) := by
  let M := p ^ (R * L)
  let S := (range M).filter
    (fun k => ((range (R * L)).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card < R)
  let G : ℕ → Finset ℕ := fun b =>
    (range M).filter (fun k => ∀ j < L, 2 * ((k / p ^ (b * L + j)) % p) < p)
  have hsub : S ⊆ (range R).biUnion G := by
    intro k hk
    obtain ⟨hkM, hlt⟩ := mem_filter.mp hk
    by_contra hnot
    have hex : ∀ b ∈ range R, ∃ j < L, p ≤ 2 * ((k / p ^ (b * L + j)) % p) := by
      intro b hb
      by_contra hno
      push Not at hno
      exact hnot (mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hkM, hno⟩⟩)
    choose j hjL hjdig using hex
    let H := (range (R * L)).filter (fun idx => p ≤ 2 * ((k / p ^ idx) % p))
    have hinj : Set.InjOn (fun b => if hb : b ∈ range R then b * L + j b hb else 0)
        (range R : Set ℕ) := by
      intro b1 hb1 b2 hb2 heq
      simp only [Finset.mem_coe] at hb1 hb2
      simp only [dif_pos hb1, dif_pos hb2] at heq
      have h1 := hjL b1 hb1
      have h2 := hjL b2 hb2
      by_cases hlt12 : b1 < b2
      · have : (b1 + 1) * L ≤ b2 * L := Nat.mul_le_mul_right L hlt12
        nlinarith
      · by_cases hlt21 : b2 < b1
        · have : (b2 + 1) * L ≤ b1 * L := Nat.mul_le_mul_right L hlt21
          nlinarith
        · omega
    have hmaps : Set.MapsTo (fun b => if hb : b ∈ range R then b * L + j b hb else 0)
        (range R : Set ℕ) (H : Set ℕ) := by
      intro b hb
      simp only [Finset.mem_coe] at hb
      change (if hb' : b ∈ range R then b * L + j b hb' else 0) ∈ H
      rw [dif_pos hb]
      simp only [H, mem_filter, mem_range]
      have hbR : b < R := mem_range.mp hb
      have hj1 := hjL b hb
      have hmul : (b + 1) * L ≤ R * L := Nat.mul_le_mul_right L hbR
      exact ⟨by nlinarith, hjdig b hb⟩
    have hge : R ≤ H.card := by
      simpa using Finset.card_le_card_of_injOn _ hmaps hinj
    dsimp only [H] at hge
    omega
  calc
    S.card ≤ ((range R).biUnion G).card := card_le_card hsub
    _ ≤ ∑ b ∈ range R, (G b).card := card_biUnion_le
    _ ≤ ∑ _b ∈ range R, ((p + 1) / 2) ^ L * p ^ (R * L - L) := by
      refine sum_le_sum fun b hb => ?_
      have hbR : b < R := mem_range.mp hb
      have hle : b * L + L ≤ R * L := by
        calc
          b * L + L = (b + 1) * L := by ring
          _ ≤ R * L := Nat.mul_le_mul_right L hbR
      exact card_noHighOn p (b * L) L (R * L) hp hle
    _ = R * ((p + 1) / 2) ^ L * p ^ (R * L - L) := by simp [mul_assoc]

private lemma card_fewHighDigits_range (p R L t : ℕ) (hp : 2 ≤ p) :
    ((range t).filter
      (fun k => ((range (R * L)).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card < R)).card ≤
      (t / p ^ (R * L) + 1) * (R * ((p + 1) / 2) ^ L * p ^ (R * L - L)) := by
  let M := p ^ (R * L)
  have hM : 0 < M := pow_pos (by omega) _
  let pred : ℕ → Prop := fun k =>
    ((range (R * L)).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card < R
  let S := (range t).filter pred
  let B := (range M).filter pred
  have hinj : Set.InjOn (fun k => (k / M, k % M)) (S : Set ℕ) := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Nat.div_add_mod x M, ← Nat.div_add_mod y M, hxy.1, hxy.2]
  have hmaps : Set.MapsTo (fun k => (k / M, k % M)) (S : Set ℕ)
      ((range (t / M + 1) ×ˢ B : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro k hk
    simp only [Finset.mem_coe, S, B, mem_filter, mem_range, mem_product] at hk ⊢
    refine ⟨?_, Nat.mod_lt k hM, ?_⟩
    · have : k / M ≤ t / M := Nat.div_le_div_right hk.1.le
      omega
    · have hcongr : (range (R * L)).filter (fun j => p ≤ 2 * (((k % M) / p ^ j) % p)) =
          (range (R * L)).filter (fun j => p ≤ 2 * ((k / p ^ j) % p)) := by
        refine filter_congr fun j hj => ?_
        rw [digit_mod_pow p (R * L) j k (mem_range.mp hj)]
      simpa [pred, hcongr] using hk.2
  have hle : S.card ≤ (range (t / M + 1) ×ˢ B).card :=
    Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_range] at hle
  exact hle.trans (Nat.mul_le_mul_left _ (card_fewHighDigits p R L hp))

private lemma card_dvd_succ_le (d t : ℕ) :
    ((range t).filter (fun k => d ∣ k + 1)).card ≤ t / d + 1 := by
  let S := (range t).filter (fun k => d ∣ k + 1)
  have hinj : Set.InjOn (fun k => (k + 1) / d) (S : Set ℕ) := by
    intro x hx y hy hxy
    have hdx : d ∣ x + 1 := (mem_filter.mp hx).2
    have hdy : d ∣ y + 1 := (mem_filter.mp hy).2
    have hx' : (x + 1) / d * d = x + 1 := Nat.div_mul_cancel hdx
    have hy' : (y + 1) / d * d = y + 1 := Nat.div_mul_cancel hdy
    dsimp only at hxy
    have hEq : x + 1 = y + 1 := by rw [← hx', ← hy', hxy]
    omega
  have hmaps : Set.MapsTo (fun k => (k + 1) / d) (S : Set ℕ) (range (t / d + 1) : Set ℕ) := by
    intro k hk
    simp only [Finset.mem_coe, S, mem_filter, mem_range] at hk ⊢
    have : (k + 1) / d ≤ t / d := Nat.div_le_div_right hk.1
    omega
  simpa using Finset.card_le_card_of_injOn _ hmaps hinj

private lemma prime_dvd_catalan_of_digits (p R m k : ℕ) (hp : p.Prime)
    (hndvd : ¬ p ^ R ∣ k + 1)
    (hdig : R ≤ ((range m).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card) :
    p ∣ catalan k := by
  have : Fact p.Prime := ⟨hp⟩
  have hcat_eq : (k + 1) * catalan k = (2 * k).choose k := by
    rw [← Nat.centralBinom_eq_two_mul_choose, catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom k)
  have hcat_ne : catalan k ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcat_eq
    have hpos : 0 < (2 * k).choose k := by
      rw [← Nat.centralBinom_eq_two_mul_choose]
      exact Nat.centralBinom_pos k
    omega
  have hval_eq : padicValNat p (k + 1) + padicValNat p (catalan k) =
      padicValNat p ((2 * k).choose k) := by
    rw [← padicValNat.mul (Nat.succ_ne_zero k) hcat_ne, hcat_eq]
  have hval_k1 : padicValNat p (k + 1) < R := by
    by_contra hge
    push Not at hge
    have hdvd1 : p ^ padicValNat p (k + 1) ∣ k + 1 := pow_padicValNat_dvd
    have hdvd2 : p ^ R ∣ p ^ padicValNat p (k + 1) := Nat.pow_dvd_pow p hge
    exact hndvd (hdvd2.trans hdvd1)
  have hval_ch : R ≤ padicValNat p ((2 * k).choose k) :=
    hdig.trans (high_digits_le_padicValNat_centralBinom p m k hp)
  have hval_pos : 1 ≤ padicValNat p (catalan k) := by omega
  have hdvd : p ^ 1 ∣ catalan k := (Nat.pow_dvd_pow p hval_pos).trans pow_padicValNat_dvd
  simpa using hdvd

private lemma prime_catalan_density (p : ℕ) (hp : p.Prime) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop,
      (((range t).filter (fun k : ℕ => ¬ p ∣ catalan k)).card : ℝ) ≤ ε * t := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR_pos : (0 : ℝ) < p := by positivity
  -- Pick R ≥ 1 such that 1 / p^R ≤ ε / 4
  have hinv_lt : (1 : ℝ) / p < 1 := by
    rw [div_lt_one hpR_pos]
    exact_mod_cast hp.one_lt
  have htendR : Tendsto (fun R : ℕ => ((1 : ℝ) / p) ^ R) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt
  obtain ⟨R0, hR0⟩ := Metric.tendsto_atTop.mp htendR (ε / 4) (by positivity)
  let R := max R0 1
  have hR_pos : 1 ≤ R := le_max_right _ _
  have hR_bound : (1 : ℝ) / (p : ℝ) ^ R ≤ ε / 4 := by
    have h := hR0 R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), one_div, inv_pow, ← one_div] at h
    exact h.le
  -- Pick L ≥ 1 such that R * (((p + 1) / 2 : ℝ) / p) ^ L ≤ ε / 4
  let q : ℝ := (((p + 1) / 2 : ℕ) : ℝ) / p
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp [q]
    rw [div_lt_one hpR_pos]
    have : (p + 1) / 2 < p := by omega
    exact_mod_cast this
  have htendL : Tendsto (fun L : ℕ => q ^ L) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
  have hR_real_pos : (0 : ℝ) < R := by positivity
  obtain ⟨L0, hL0⟩ := Metric.tendsto_atTop.mp htendL (ε / (4 * R)) (by positivity)
  let L := max L0 1
  have hL_pos : 1 ≤ L := le_max_right _ _
  have hL_bound : (R : ℝ) * q ^ L ≤ ε / 4 := by
    have h := hL0 L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn L)] at h
    have : (R : ℝ) * q ^ L ≤ (R : ℝ) * (ε / (4 * (R : ℝ))) :=
      mul_le_mul_of_nonneg_left h.le hR_real_pos.le
    calc
      (R : ℝ) * q ^ L ≤ (R : ℝ) * (ε / (4 * (R : ℝ))) := this
      _ = ε / 4 := by field_simp
  -- Pick threshold T so that (ε / 4) * M + 1 ≤ (ε / 2) * t
  obtain ⟨T, hT⟩ := exists_nat_gt (((p ^ (R * L) : ℕ) : ℝ) + 4 / ε)
  refine eventually_atTop.mpr ⟨T, fun t ht => ?_⟩
  let S := (range t).filter (fun k => ¬ p ∣ catalan k)
  let A := (range t).filter (fun k => p ^ R ∣ k + 1)
  let B := (range t).filter (fun k =>
    ((range (R * L)).filter (fun j => p ≤ 2 * ((k / p ^ j) % p))).card < R)
  have hsub : S ⊆ A ∪ B := by
    intro k hk
    obtain ⟨hkt, hndvd_cat⟩ := mem_filter.mp hk
    rw [mem_union]
    by_cases h1 : p ^ R ∣ k + 1
    · exact Or.inl (mem_filter.mpr ⟨hkt, h1⟩)
    · refine Or.inr (mem_filter.mpr ⟨hkt, ?_⟩)
      by_contra hge
      push Not at hge
      exact hndvd_cat (prime_dvd_catalan_of_digits p R (R * L) k hp h1 hge)
  have hA : (A.card : ℝ) ≤ (t : ℝ) / (p : ℝ) ^ R + 1 := by
    have hc : A.card ≤ t / p ^ R + 1 := card_dvd_succ_le (p ^ R) t
    have hdiv : ((t / p ^ R : ℕ) : ℝ) ≤ (t : ℝ) / (p : ℝ) ^ R := by
      rw [le_div_iff₀ (pow_pos hpR_pos R)]
      exact_mod_cast Nat.div_mul_le_self t (p ^ R)
    have hcR : (A.card : ℝ) ≤ ((t / p ^ R : ℕ) : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hB : (B.card : ℝ) ≤ (t : ℝ) * (ε / 4) + (ε / 4) * ((p ^ (R * L) : ℕ) : ℝ) := by
    have hc := card_fewHighDigits_range p R L t hp2
    have hM_pos : (0 : ℝ) < (p ^ (R * L) : ℕ) := by positivity
    have hpow_eq : ((p ^ (R * L - L) : ℕ) : ℝ) * ((p ^ L : ℕ) : ℝ) = ((p ^ (R * L) : ℕ) : ℝ) := by
      have hRL : L ≤ R * L := by
        calc
          L = 1 * L := (one_mul L).symm
          _ ≤ R * L := Nat.mul_le_mul_right L hR_pos
      norm_cast
      rw [← pow_add, Nat.sub_add_cancel hRL]
    have hblock : ((R * ((p + 1) / 2) ^ L * p ^ (R * L - L) : ℕ) : ℝ) ≤
        (ε / 4) * ((p ^ (R * L) : ℕ) : ℝ) := by
      have h1 : ((R * ((p + 1) / 2) ^ L * p ^ (R * L - L) : ℕ) : ℝ) =
          ((R : ℝ) * q ^ L) * ((p ^ (R * L) : ℕ) : ℝ) := by
        dsimp [q]
        rw [div_pow, ← hpow_eq]
        push_cast
        have hpL_ne : ((p : ℝ) ^ L) ≠ 0 := by positivity
        field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right hL_bound hM_pos.le
    have hdivM : ((t / p ^ (R * L) : ℕ) : ℝ) ≤ (t : ℝ) / ((p ^ (R * L) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      exact_mod_cast Nat.div_mul_le_self t (p ^ (R * L))
    have hcR : (B.card : ℝ) ≤
        (((t / p ^ (R * L) : ℕ) : ℝ) + 1) *
          ((R * ((p + 1) / 2) ^ L * p ^ (R * L - L) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hstep1 : (((t / p ^ (R * L) : ℕ) : ℝ) + 1) *
        ((R * ((p + 1) / 2) ^ L * p ^ (R * L - L) : ℕ) : ℝ) ≤
        ((t : ℝ) / ((p ^ (R * L) : ℕ) : ℝ) + 1) * ((ε / 4) * ((p ^ (R * L) : ℕ) : ℝ)) := by
      apply mul_le_mul (by linarith) hblock (by positivity) (by positivity)
    have hstep2 : ((t : ℝ) / ((p ^ (R * L) : ℕ) : ℝ) + 1) *
        ((ε / 4) * ((p ^ (R * L) : ℕ) : ℝ)) =
        (t : ℝ) * (ε / 4) + (ε / 4) * ((p ^ (R * L) : ℕ) : ℝ) := by
      have hM_ne : ((p ^ (R * L) : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
      field_simp
    linarith
  have hS : (S.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    have : S.card ≤ A.card + B.card := (card_le_card hsub).trans (card_union_le A B)
    exact_mod_cast this
  have hA2 : (t : ℝ) / (p : ℝ) ^ R ≤ (ε / 4) * (t : ℝ) := by
    rw [div_eq_mul_one_div]
    calc
      (t : ℝ) * (1 / (p : ℝ) ^ R) ≤ (t : ℝ) * (ε / 4) :=
        mul_le_mul_of_nonneg_left hR_bound (Nat.cast_nonneg t)
      _ = (ε / 4) * (t : ℝ) := by ring
  have ht_ge : ((p ^ (R * L) : ℕ) : ℝ) + 4 / ε ≤ (t : ℝ) :=
    le_trans hT.le (by exact_mod_cast ht)
  have hrem : (ε / 4) * ((p ^ (R * L) : ℕ) : ℝ) + 1 ≤ (ε / 2) * (t : ℝ) := by
    have hmul : (ε / 4) * (((p ^ (R * L) : ℕ) : ℝ) + 4 / ε) ≤ (ε / 4) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left ht_ge (by positivity)
    have hsimp : (ε / 4) * (((p ^ (R * L) : ℕ) : ℝ) + 4 / ε) =
        (ε / 4) * ((p ^ (R * L) : ℕ) : ℝ) + 1 := by
      field_simp
    have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  linarith

private lemma dvd_312018_of_primes {n : ℕ}
    (h2 : 2 ∣ n) (h3 : 3 ∣ n) (h7 : 7 ∣ n)
    (h17 : 17 ∣ n) (h19 : 19 ∣ n) (h23 : 23 ∣ n) :
    312018 ∣ n := by
  have h6 : 6 ∣ n := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
  have h42 : 42 ∣ n := (by decide : Nat.Coprime 6 7).mul_dvd_of_dvd_of_dvd h6 h7
  have h714 : 714 ∣ n := (by decide : Nat.Coprime 42 17).mul_dvd_of_dvd_of_dvd h42 h17
  have h13566 : 13566 ∣ n := (by decide : Nat.Coprime 714 19).mul_dvd_of_dvd_of_dvd h714 h19
  exact (by decide : Nat.Coprime 13566 23).mul_dvd_of_dvd_of_dvd h13566 h23

end OMA.Erdos32Catalan

open Filter Finset in
theorem OMA.solution : OMA.R_Erdos32_erdos_32_R1_H2_R1.H2 := by
  intro δ hδ
  have h2 := OMA.Erdos32Catalan.prime_catalan_density 2 (by norm_num) (δ / 6) (by positivity)
  have h3 := OMA.Erdos32Catalan.prime_catalan_density 3 (by norm_num) (δ / 6) (by positivity)
  have h7 := OMA.Erdos32Catalan.prime_catalan_density 7 (by norm_num) (δ / 6) (by positivity)
  have h17 := OMA.Erdos32Catalan.prime_catalan_density 17 (by norm_num) (δ / 6) (by positivity)
  have h19 := OMA.Erdos32Catalan.prime_catalan_density 19 (by norm_num) (δ / 6) (by positivity)
  have h23 := OMA.Erdos32Catalan.prime_catalan_density 23 (by norm_num) (δ / 6) (by positivity)
  filter_upwards [h2, h3, h7, h17, h19, h23] with t ht2 ht3 ht7 ht17 ht19 ht23
  let f (p : ℕ) := (range t).filter (fun k : ℕ => ¬ p ∣ catalan k)
  have hsub : (range t).filter (fun k : ℕ => ¬ 312018 ∣ catalan k) ⊆
      f 2 ∪ (f 3 ∪ (f 7 ∪ (f 17 ∪ (f 19 ∪ f 23)))) := by
    intro k hk
    obtain ⟨hkt, hndvd⟩ := mem_filter.mp hk
    by_contra hnot
    simp only [mem_union, f, mem_filter, hkt, true_and, not_or, not_not] at hnot
    obtain ⟨d2, d3, d7, d17, d19, d23⟩ := hnot
    exact hndvd (OMA.Erdos32Catalan.dvd_312018_of_primes d2 d3 d7 d17 d19 d23)
  have hcard : ((range t).filter (fun k : ℕ => ¬ 312018 ∣ catalan k)).card ≤
      (f 2).card + (f 3).card + (f 7).card + (f 17).card + (f 19).card + (f 23).card := by
    have h1 := card_le_card hsub
    have u1 := card_union_le (f 2) (f 3 ∪ (f 7 ∪ (f 17 ∪ (f 19 ∪ f 23))))
    have u2 := card_union_le (f 3) (f 7 ∪ (f 17 ∪ (f 19 ∪ f 23)))
    have u3 := card_union_le (f 7) (f 17 ∪ (f 19 ∪ f 23))
    have u4 := card_union_le (f 17) (f 19 ∪ f 23)
    have u5 := card_union_le (f 19) (f 23)
    omega
  have hcardR : (((range t).filter (fun k : ℕ => ¬ 312018 ∣ catalan k)).card : ℝ) ≤
      ((f 2).card : ℝ) + (f 3).card + (f 7).card + (f 17).card + (f 19).card + (f 23).card := by
    exact_mod_cast hcard
  linarith
