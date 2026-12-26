import OMAStatements.S_mo_506472

open OMA.S_mo_506472
open scoped BigOperators Classical

private lemma sum_Ico_nat_cast (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℚ) = (n : ℚ) * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih]
      push_cast
      ring

private lemma sum_Ico_sq_cast (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 n, (k : ℚ) ^ 2 = (n : ℚ) * (n - 1) * (2 * n - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih]
      push_cast
      ring

private lemma not_dvd_of_coprime_Ico {a c k : ℕ} (hcop : Nat.Coprime a c)
    (hk1 : 1 ≤ k) (hk2 : k < c) : ¬ (c ∣ a * k) := by
  intro hd
  have hkd : c ∣ k := hcop.symm.dvd_of_dvd_mul_left hd
  have : c ≤ k := Nat.le_of_dvd (by omega) hkd
  omega

private lemma sawtooth_div_eq {a c k : ℕ} (hc : 0 < c) (hnd : ¬ (c ∣ a * k)) :
    sawtooth ((a * k : ℚ) / c) = (a * k : ℚ) / c - ((a * k / c : ℕ) : ℚ) - 1 / 2 := by
  have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hnot_int : ¬ ∃ n : ℤ, (a * k : ℚ) / c = n := by
    rintro ⟨n, hn⟩
    have hn_mul : ((a * k : ℕ) : ℚ) = (c : ℚ) * (n : ℚ) := by
      push_cast; field_simp at hn; linarith
    have hn_int : ((a * k : ℕ) : ℤ) = (c : ℤ) * n := by exact_mod_cast hn_mul
    have hnn : 0 ≤ n := by
      have : 0 ≤ (c : ℤ) * n := by rw [← hn_int]; exact Int.natCast_nonneg _
      nlinarith [Int.natCast_pos.mpr hc]
    exact hnd ⟨n.toNat, by
      have := Int.toNat_of_nonneg hnn
      zify
      rw [this]
      exact hn_int⟩
  have hfl : ⌊(a * k : ℚ) / c⌋ = ((a * k / c : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ hc_pos]
      have h1 : (a * k / c) * c ≤ a * k := Nat.div_mul_le_self (a * k) c
      exact_mod_cast h1
    · rw [div_lt_iff₀ hc_pos]
      have h2 : a * k < (a * k / c + 1) * c := by
        have := Nat.div_add_mod (a * k) c
        have hlt := Nat.mod_lt (a * k) hc
        nlinarith
      exact_mod_cast h2
  unfold sawtooth
  rw [if_neg hnot_int, hfl]
  simp only [Int.cast_natCast]

private lemma sawtooth_k_div_eq {c k : ℕ} (hc : 0 < c) (hk1 : 1 ≤ k) (hk2 : k < c) :
    sawtooth ((k : ℚ) / c) = (k : ℚ) / c - 1 / 2 := by
  have hnd : ¬ (c ∣ 1 * k) := by
    rw [one_mul]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have h := sawtooth_div_eq (a := 1) hc hnd
  have hdiv : 1 * k / c = 0 := by
    rw [one_mul]
    exact Nat.div_eq_of_lt hk2
  rw [hdiv] at h
  simpa using h

private lemma sum_floor_eq {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) = (a - 1 : ℚ) * (c - 1) / 2 := by
  have htot :
      ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) +
      ∑ k ∈ Finset.Ico 1 c, ((a * (c - k) / c : ℕ) : ℚ) =
      ∑ k ∈ Finset.Ico 1 c, ((a - 1 : ℕ) : ℚ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    have hnd : ¬ (c ∣ a * k) := not_dvd_of_coprime_Ico hcop hk.1 hk.2
    have hrem_pos : 0 < a * k % c := Nat.pos_of_ne_zero fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hrem_lt : a * k % c < c := Nat.mod_lt _ hc
    have heq : a * k + a * (c - k) = a * c := by
      have : a * k + a * (c - k) = a * (k + (c - k)) := by ring
      rw [this, Nat.add_sub_cancel' hk.2.le]
    have hsum_nat : a * k / c + a * (c - k) / c = a - 1 := by
      have h1 : a * k = c * (a * k / c) + a * k % c := (Nat.div_add_mod _ _).symm
      have h2 : a * (c - k) = c * (a * (c - k) / c) + a * (c - k) % c := (Nat.div_add_mod _ _).symm
      have h3 : a * k % c + a * (c - k) % c = c := by
        have hmod : (a * k % c + a * (c - k) % c) % c = 0 := by
          rw [← Nat.add_mod, heq, mul_comm, Nat.mul_mod_right]
        have hpos : 0 < a * k % c + a * (c - k) % c := by omega
        have hlt : a * k % c + a * (c - k) % c < 2 * c := by
          have := Nat.mod_lt (a * (c - k)) hc
          omega
        rcases Nat.dvd_of_mod_eq_zero hmod with ⟨t, ht⟩
        have ht1 : t = 1 := by nlinarith
        rw [ht1, mul_one] at ht
        exact ht
      have : c * (a * k / c + a * (c - k) / c + 1) = c * a := by
        nlinarith [h1, h2, h3, heq]
      have := Nat.eq_of_mul_eq_mul_left hc this
      omega
    exact_mod_cast hsum_nat
  have hrev :
      ∑ k ∈ Finset.Ico 1 c, ((a * (c - k) / c : ℕ) : ℚ) =
      ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) := by
    refine Finset.sum_bij (fun k _ => c - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro j hj; refine ⟨c - j, ?_, ?_⟩ <;> (simp only [Finset.mem_Ico] at hj ⊢; omega)
    · intro _ _; rfl
  rw [hrev] at htot
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at htot
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ c)
  have hcasta : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
  rw [hcast, hcasta] at htot
  linarith

private lemma dedekindSum_formula {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    dedekindSum a c =
      (a : ℚ) * (c - 1) * (2 * c - 1) / (6 * c) -
      (1 / c : ℚ) * (∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
      (c - 1 : ℚ) / 4 := by
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold dedekindSum
  have hstep :
      ∀ k ∈ Finset.Ico 1 c,
        sawtooth ((k : ℚ) / c) * sawtooth ((a * k : ℚ) / c) =
        ((a : ℚ) / c ^ 2) * (k : ℚ) ^ 2
        - ((a : ℚ) / (2 * c) + 1 / (2 * c)) * (k : ℚ)
        - (1 / c : ℚ) * ((k : ℚ) * ((a * k / c : ℕ) : ℚ))
        + (1 / 2 : ℚ) * ((a * k / c : ℕ) : ℚ)
        + 1 / 4 := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    rw [sawtooth_k_div_eq hc hk.1 hk.2,
        sawtooth_div_eq hc (not_dvd_of_coprime_Ico hcop hk.1 hk.2)]
    ring
  rw [Finset.sum_congr rfl hstep]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [sum_Ico_sq_cast c, sum_Ico_nat_cast c, sum_floor_eq ha hc hcop]
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ c)
  rw [hcast]
  field_simp
  ring

private lemma squaring_identity {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    2 * (a : ℚ) * (∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
    (c : ℚ) * (∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2) =
    ((a : ℚ) ^ 2 - 1) * (c - 1) * (2 * c - 1) / 6 := by
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  have hperm :
      ∑ k ∈ Finset.Ico 1 c, ((a * k % c : ℕ) : ℚ) ^ 2 =
      ∑ k ∈ Finset.Ico 1 c, (k : ℚ) ^ 2 := by
    refine Finset.sum_bij (fun k _ => a * k % c) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk ⊢
      refine ⟨Nat.pos_of_ne_zero fun h =>
        not_dvd_of_coprime_Ico hcop hk.1 hk.2 (Nat.dvd_of_mod_eq_zero h), Nat.mod_lt _ hc⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Ico] at hk₁ hk₂
      have hmod : a * k₁ ≡ a * k₂ [MOD c] := heq
      have hmod' : k₁ ≡ k₂ [MOD c] := hmod.cancel_left_of_coprime hcop.symm
      exact Nat.ModEq.eq_of_lt_of_lt hmod' hk₁.2 hk₂.2
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      haveI : NeZero c := ⟨hc.ne'⟩
      have hu : IsUnit (a : ZMod c) := (ZMod.isUnit_iff_coprime a c).mpr hcop
      let k : ℕ := (hu.unit⁻¹.val * (j : ZMod c)).val
      have hk_lt : k < c := ZMod.val_lt _
      have hak : ((a * k : ℕ) : ZMod c) = (j : ZMod c) := by
        simp [k, ZMod.natCast_zmod_val, ← mul_assoc]
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero, Nat.cast_zero] at hak
        have hjd : c ∣ j := (ZMod.natCast_eq_zero_iff j c).mp hak.symm
        have := Nat.le_of_dvd (by omega) hjd
        omega
      refine ⟨k, Finset.mem_Ico.mpr ⟨hk_pos, hk_lt⟩, ?_⟩
      have hval := congrArg ZMod.val hak
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hj.2] at hval
      exact hval
    · intro _ _; rfl
  have hexpand :
      ∑ k ∈ Finset.Ico 1 c, ((a : ℚ) * k) ^ 2 =
      (c : ℚ) ^ 2 * (∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2) +
      2 * (c : ℚ) * (∑ k ∈ Finset.Ico 1 c, ((a * k % c : ℕ) : ℚ) * ((a * k / c : ℕ) : ℚ)) +
      ∑ k ∈ Finset.Ico 1 c, ((a * k % c : ℕ) : ℚ) ^ 2 := by
    have hpt : ∀ k : ℕ,
        ((a : ℚ) * k) ^ 2 =
        (c : ℚ) ^ 2 * ((a * k / c : ℕ) : ℚ) ^ 2 +
        2 * (c : ℚ) * (((a * k % c : ℕ) : ℚ) * ((a * k / c : ℕ) : ℚ)) +
        ((a * k % c : ℕ) : ℚ) ^ 2 := by
      intro k
      have hdiv : ((a * k : ℕ) : ℚ) = (c : ℚ) * ((a * k / c : ℕ) : ℚ) + ((a * k % c : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod (a * k) c).symm
      push_cast at hdiv
      rw [hdiv]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hmid :
      ∑ k ∈ Finset.Ico 1 c, ((a * k % c : ℕ) : ℚ) * ((a * k / c : ℕ) : ℚ) =
      (a : ℚ) * (∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
      (c : ℚ) * (∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2) := by
    have hpt : ∀ k : ℕ,
        ((a * k % c : ℕ) : ℚ) * ((a * k / c : ℕ) : ℚ) =
        (a : ℚ) * ((k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
        (c : ℚ) * ((a * k / c : ℕ) : ℚ) ^ 2 := by
      intro k
      have hdiv : ((a * k : ℕ) : ℚ) = (c : ℚ) * ((a * k / c : ℕ) : ℚ) + ((a * k % c : ℕ) : ℚ) := by
        exact_mod_cast (Nat.div_add_mod (a * k) c).symm
      push_cast at hdiv
      linear_combination -hdiv * ((a * k / c : ℕ) : ℚ)
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hperm, hmid] at hexpand
  have hleft : ∑ k ∈ Finset.Ico 1 c, ((a : ℚ) * k) ^ 2 = (a : ℚ) ^ 2 * ∑ k ∈ Finset.Ico 1 c, (k : ℚ) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum]
  rw [hleft, sum_Ico_sq_cast c] at hexpand
  have hmul_c : (c : ℚ) * (2 * (a : ℚ) * (∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ)) -
      (c : ℚ) * (∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2)) =
      (c : ℚ) * (((a : ℚ) ^ 2 - 1) * (c - 1) * (2 * c - 1) / 6) := by
    linarith [hexpand]
  exact mul_left_cancel₀ hc_q hmul_c

private lemma sq_sum_eq_rect (a c : ℕ) (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2 =
      2 * (∑ p ∈ (Finset.Ico 1 c ×ˢ Finset.Ico 1 a).filter (fun p => c * p.2 < a * p.1), (p.2 : ℚ)) -
      ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) := by
  have hpt : ∀ k ∈ Finset.Ico 1 c,
      ((a * k / c : ℕ) : ℚ) ^ 2 + ((a * k / c : ℕ) : ℚ) =
      2 * ∑ j ∈ Finset.Ico 1 (a * k / c + 1), (j : ℚ) := by
    intro k _
    have h := sum_Ico_nat_cast (a * k / c + 1)
    rw [h]
    push_cast
    ring
  have hsum :
      ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) ^ 2 +
      ∑ k ∈ Finset.Ico 1 c, ((a * k / c : ℕ) : ℚ) =
      2 * ∑ k ∈ Finset.Ico 1 c, ∑ j ∈ Finset.Ico 1 (a * k / c + 1), (j : ℚ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl hpt
  have hrect :
      ∑ k ∈ Finset.Ico 1 c, ∑ j ∈ Finset.Ico 1 (a * k / c + 1), (j : ℚ) =
      ∑ p ∈ (Finset.Ico 1 c ×ˢ Finset.Ico 1 a).filter (fun p => c * p.2 < a * p.1), (p.2 : ℚ) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter]
    constructor
    · rintro ⟨hj1, hj2⟩
      have hjle : j ≤ a * k / c := by omega
      have hcj_le : c * j ≤ a * k := by
        calc c * j ≤ c * (a * k / c) := Nat.mul_le_mul_left c hjle
          _ ≤ a * k := Nat.mul_div_le (a * k) c
      have hcj_lt : c * j < a * k := by
        refine lt_of_le_of_ne hcj_le ?_
        intro heq
        exact not_dvd_of_coprime_Ico hcop hk.1 hk.2 ⟨j, heq.symm⟩
      have hj_lt_a : j < a := by nlinarith [hk.2]
      exact ⟨⟨hj1, hj_lt_a⟩, hcj_lt⟩
    · rintro ⟨⟨hj1, _⟩, hcj_lt⟩
      have hjle : j ≤ a * k / c := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; exact hcj_lt.le)
      omega
  rw [hrect] at hsum
  linarith

private lemma lin_sum_eq_rect (a c : ℕ) (ha : 0 < a) (hc : 0 < c) (hcop : Nat.Coprime a c) :
    ∑ k ∈ Finset.Ico 1 c, (k : ℚ) * ((a * k / c : ℕ) : ℚ) =
      ∑ p ∈ (Finset.Ico 1 c ×ˢ Finset.Ico 1 a).filter (fun p => c * p.2 < a * p.1), (p.1 : ℚ) := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  rw [← Finset.sum_filter]
  have hflt : (Finset.Ico 1 a).filter (fun j => c * j < a * k) = Finset.Ico 1 (a * k / c + 1) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hj1, _⟩, hcj_lt⟩
      have hjle : j ≤ a * k / c := (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; exact hcj_lt.le)
      omega
    · rintro ⟨hj1, hj2⟩
      have hjle : j ≤ a * k / c := by omega
      have hcj_le : c * j ≤ a * k := by
        calc c * j ≤ c * (a * k / c) := Nat.mul_le_mul_left c hjle
          _ ≤ a * k := Nat.mul_div_le (a * k) c
      have hcj_lt : c * j < a * k := by
        refine lt_of_le_of_ne hcj_le ?_
        intro heq
        exact not_dvd_of_coprime_Ico hcop hk.1 hk.2 ⟨j, heq.symm⟩
      have hj_lt_a : j < a := by nlinarith [hk.2]
      exact ⟨⟨hj1, hj_lt_a⟩, hcj_lt⟩
  rw [hflt]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_506472.main := by
  intro a c ha hc hcop
  have ha_q : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc_q : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  let R := Finset.Ico 1 c ×ˢ Finset.Ico 1 a
  let R1 := R.filter (fun p => c * p.2 < a * p.1)
  let R2 := R.filter (fun p => a * p.1 < c * p.2)
  have hdisj : Disjoint R1 R2 := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  have hunion : R1 ∪ R2 = R := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, R1, R2, R, Finset.mem_product, Finset.mem_Ico]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      by_cases heq : c * p.2 = a * p.1
      · exfalso
        exact not_dvd_of_coprime_Ico hcop hp.1.1 hp.1.2 ⟨p.2, heq.symm⟩
      · omega
  have hpart1 : ∑ p ∈ R1, (p.1 : ℚ) + ∑ p ∈ R2, (p.1 : ℚ) = (a - 1 : ℚ) * c * (c - 1) / 2 := by
    rw [← Finset.sum_union hdisj, hunion, Finset.sum_product]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
    rw [sum_Ico_nat_cast c]
    have hcasta : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ a)
    rw [hcasta]; ring
  have hpart2 : ∑ p ∈ R1, (p.2 : ℚ) + ∑ p ∈ R2, (p.2 : ℚ) = (c - 1 : ℚ) * a * (a - 1) / 2 := by
    rw [← Finset.sum_union hdisj, hunion, Finset.sum_product]
    simp_rw [sum_Ico_nat_cast a]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum]
    have hcastc : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ c)
    rw [hcastc]; ring
  have hswap1 :
      ∑ p ∈ (Finset.Ico 1 a ×ˢ Finset.Ico 1 c).filter (fun p => a * p.2 < c * p.1), (p.1 : ℚ) =
      ∑ p ∈ R2, (p.2 : ℚ) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [R2, R, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro p hp; simp only [R2, R, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro _ _; rfl
  have hswap2 :
      ∑ p ∈ (Finset.Ico 1 a ×ˢ Finset.Ico 1 c).filter (fun p => a * p.2 < c * p.1), (p.2 : ℚ) =
      ∑ p ∈ R2, (p.1 : ℚ) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [R2, R, Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ h; ext <;> [exact congrArg Prod.snd h; exact congrArg Prod.fst h]
    · intro p hp; simp only [R2, R, Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    · intro _ _; rfl
  have hsq1 := squaring_identity ha hc hcop
  have hsq2 := squaring_identity hc ha hcop.symm
  rw [lin_sum_eq_rect a c ha hc hcop, sq_sum_eq_rect a c ha hc hcop, sum_floor_eq ha hc hcop] at hsq1
  rw [lin_sum_eq_rect c a hc ha hcop.symm, sq_sum_eq_rect c a hc ha hcop.symm, sum_floor_eq hc ha hcop.symm,
      hswap1, hswap2] at hsq2
  rw [dedekindSum_formula ha hc hcop, dedekindSum_formula hc ha hcop.symm]
  rw [lin_sum_eq_rect a c ha hc hcop, lin_sum_eq_rect c a hc ha hcop.symm, hswap1]
  have hS1 : ∑ p ∈ (Finset.Ico 1 c ×ˢ Finset.Ico 1 a).filter (fun p => c * p.2 < a * p.1), (p.1 : ℚ) =
      ∑ p ∈ R1, (p.1 : ℚ) := rfl
  rw [hS1]
  have hsum_comb :
      4 * ((a : ℚ) * (∑ p ∈ R1, (p.1 : ℚ)) + (c : ℚ) * (∑ p ∈ R2, (p.2 : ℚ))) =
      (((a : ℚ) ^ 2 - 1) * (c - 1) * (2 * c - 1) / 6 - (c : ℚ) * ((a - 1 : ℚ) * (c - 1) / 2)) +
      (((c : ℚ) ^ 2 - 1) * (a - 1) * (2 * a - 1) / 6 - (a : ℚ) * ((c - 1 : ℚ) * (a - 1) / 2)) +
      2 * (a : ℚ) * ((a - 1 : ℚ) * c * (c - 1) / 2) +
      2 * (c : ℚ) * ((c - 1 : ℚ) * a * (a - 1) / 2) := by
    have h1 : 2 * (a : ℚ) * (∑ p ∈ R1, (p.1 : ℚ)) -
        (c : ℚ) * (2 * (∑ p ∈ R1, (p.2 : ℚ)) - (a - 1 : ℚ) * (c - 1) / 2) =
        ((a : ℚ) ^ 2 - 1) * (c - 1) * (2 * c - 1) / 6 := hsq1
    have h2 : 2 * (c : ℚ) * (∑ p ∈ R2, (p.2 : ℚ)) -
        (a : ℚ) * (2 * (∑ p ∈ R2, (p.1 : ℚ)) - (c - 1 : ℚ) * (a - 1) / 2) =
        ((c : ℚ) ^ 2 - 1) * (a - 1) * (2 * a - 1) / 6 := hsq2
    linear_combination h1 + h2 + 2 * (a : ℚ) * hpart1 + 2 * (c : ℚ) * hpart2
  field_simp
  linear_combination -72 * hsum_comb
