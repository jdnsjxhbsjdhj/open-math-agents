import OMAStatements.S_mo_383089

/-!
# Proof for Shioda supersingularity density 1 - 2^(-nu_2(q - 1))

Source: https://mathoverflow.net/questions/383089
Credit: @Kay0k1
-/

open scoped Classical

private lemma neg_one_ne_one_units (q : ℕ) [Fact (Nat.Prime q)] (hq2 : q ≠ 2) :
    (-1 : (ZMod q)ˣ) ≠ 1 := by
  intro h
  have hval : (-1 : ZMod q) = 1 := congrArg Units.val h
  have h2 : (2 : ZMod q) = 0 := by
    have : (1 : ZMod q) + 1 = 0 := by
      have := congrArg (· + 1) hval
      simpa using this.symm
    simpa [one_add_one_eq_two] using this
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  have hq : Nat.Prime q := Fact.out
  have hle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ q := hq.two_le
  exact hq2 (le_antisymm hle hge)

private lemma eq_neg_one_of_sq_eq_one_ne_one (q : ℕ) [Fact (Nat.Prime q)]
    (x : (ZMod q)ˣ) (hsq : x ^ 2 = 1) (hne : x ≠ 1) : x = -1 := by
  have hval : (x : ZMod q) ^ 2 = 1 := by
    have := congrArg Units.val hsq
    simpa [Units.val_pow_eq_pow_val] using this
  have hmul : ((x : ZMod q) - 1) * ((x : ZMod q) + 1) = 0 := by
    linear_combination hval
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exfalso; apply hne; ext; exact sub_eq_zero.mp h1
  · ext
    have : (x : ZMod q) = -1 := eq_neg_of_add_eq_zero_left h2
    exact this

private lemma exists_pow_neg_one_iff_even_order (q : ℕ) [Fact (Nat.Prime q)] (hq2 : q ≠ 2)
    (a : (ZMod q)ˣ) : (∃ r : ℕ, a ^ r = -1) ↔ Even (orderOf a) := by
  constructor
  · rintro ⟨r, hr⟩
    have hneg : (-1 : (ZMod q)ˣ) ≠ 1 := neg_one_ne_one_units q hq2
    have hsq : a ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, hr]; simp
    have hdvd : orderOf a ∣ 2 * r := orderOf_dvd_of_pow_eq_one hsq
    by_contra hnot_even
    have hodd : Odd (orderOf a) := Nat.not_even_iff_odd.mp hnot_even
    have hcop : Nat.Coprime (orderOf a) 2 := hodd.coprime_two_right
    have hdvd_r : orderOf a ∣ r := hcop.dvd_of_dvd_mul_left hdvd
    have h1 : a ^ r = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_r
    rw [hr] at h1
    exact hneg h1
  · rintro ⟨k, hk⟩
    have hord_pos : 0 < orderOf a := orderOf_pos a
    have hk_pos : 0 < k := by omega
    refine ⟨k, ?_⟩
    have hsq : (a ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, two_mul, ← hk]
      exact pow_orderOf_eq_one a
    have hne : a ^ k ≠ 1 := by
      intro h1
      have hdvd : orderOf a ∣ k := orderOf_dvd_of_pow_eq_one h1
      have hle : orderOf a ≤ k := Nat.le_of_dvd hk_pos hdvd
      omega
    exact eq_neg_one_of_sq_eq_one_ne_one q (a ^ k) hsq hne

private lemma odd_order_iff_pow_odd_part (q : ℕ) [Fact (Nat.Prime q)]
    (a : (ZMod q)ˣ) :
    Odd (orderOf a) ↔ a ^ ((q - 1) / 2 ^ padicValNat 2 (q - 1)) = 1 := by
  set n := q - 1
  set e := padicValNat 2 n
  set m := n / 2 ^ e
  have hcard : Fintype.card (ZMod q)ˣ = n := ZMod.card_units q
  have hn_pos : 0 < n := by
    have hq : Nat.Prime q := Fact.out
    have := hq.two_le; omega
  have hpow_dvd : 2 ^ e ∣ n := pow_padicValNat_dvd
  have hfact : 2 ^ e * m = n := Nat.mul_div_cancel' hpow_dvd
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have hsucc : 2 ^ (e + 1) ∣ n := by
      rw [pow_succ, ← hfact]
      exact Nat.mul_dvd_mul_left (2 ^ e) h2m
    have hle : e + 1 ≤ e := (padicValNat_dvd_iff_le hn_pos.ne').mp hsucc
    omega
  constructor
  · intro hodd
    rw [← orderOf_dvd_iff_pow_eq_one]
    have hdvd_n : orderOf a ∣ n := by rw [← hcard]; exact orderOf_dvd_card
    rw [← hfact] at hdvd_n
    have hcop : Nat.Coprime (orderOf a) (2 ^ e) := hodd.coprime_two_right.pow_right e
    exact hcop.dvd_of_dvd_mul_left hdvd_n
  · intro h1
    have hdvd_m : orderOf a ∣ m := orderOf_dvd_of_pow_eq_one h1
    exact hm_odd.of_dvd_nat hdvd_m

private lemma card_pow_eq_one_cyclic (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G]
    (m : ℕ) (hm : m ∣ Fintype.card G) :
    (Finset.univ.filter (fun a : G => a ^ m = 1)).card = m := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  set n := Fintype.card G
  have hord : orderOf g = n := by
    simpa [n, Nat.card_eq_fintype_card] using orderOf_eq_card_of_forall_mem_zpowers hg
  obtain ⟨k, hk⟩ := hm
  have hm_pos : 0 < m := by
    have : 0 < n := Fintype.card_pos
    exact Nat.pos_of_dvd_of_pos ⟨k, hk⟩ this
  have hmem_iff : ∀ a : G, a ^ m = 1 ↔ ∃ i : Fin m, a = (g ^ k) ^ (i : ℕ) := by
    intro a
    constructor
    · intro ha
      have ha_mem : a ∈ Subgroup.zpowers g := hg a
      obtain ⟨j, rfl⟩ := ha_mem
      have hord_dvd : (n : ℤ) ∣ j * m := by
        rw [← hord]
        exact orderOf_dvd_iff_zpow_eq_one.mpr (by simpa [zpow_mul] using ha)
      have hk_dvd : (k : ℤ) ∣ j := by
        have hk_cast : (n : ℤ) = (m : ℤ) * (k : ℤ) := by exact_mod_cast hk
        rw [hk_cast] at hord_dvd
        have hm_ne : (m : ℤ) ≠ 0 := by omega
        exact (mul_dvd_mul_iff_left hm_ne).mp (by simpa [mul_comm] using hord_dvd)
      obtain ⟨q, rfl⟩ := hk_dvd
      have hmod : (g ^ k) ^ (q % (m : ℤ)).toNat = g ^ ((k : ℤ) * q) := by
        have hnonneg : 0 ≤ q % (m : ℤ) := Int.emod_nonneg q (by omega)
        have hgk_ord : (g ^ k) ^ m = 1 := by
          rw [← pow_mul, mul_comm, ← hk, ← hord]; exact pow_orderOf_eq_one g
        calc (g ^ k) ^ (q % (m : ℤ)).toNat
            = (g ^ k) ^ (q % (m : ℤ)) := by
              rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg]
          _ = (g ^ k) ^ q := by
              have hq_eq : q = q % (m : ℤ) + (m : ℤ) * (q / (m : ℤ)) :=
                (Int.emod_add_mul_ediv q (m : ℤ)).symm
              conv_rhs => rw [hq_eq]
              rw [zpow_add, zpow_mul, zpow_natCast, hgk_ord, one_zpow, mul_one]
          _ = g ^ ((k : ℤ) * q) := by
              rw [← zpow_natCast, ← zpow_mul]
      refine ⟨⟨(q % (m : ℤ)).toNat, ?_⟩, hmod.symm⟩
      have hlt : q % (m : ℤ) < m := Int.emod_lt_of_pos q (by omega)
      have hnn : 0 ≤ q % (m : ℤ) := Int.emod_nonneg q (by omega)
      omega
    · rintro ⟨i, rfl⟩
      calc ((g ^ k) ^ (i : ℕ)) ^ m
          = g ^ (k * (i : ℕ) * m) := by rw [← pow_mul, ← pow_mul, mul_assoc]
        _ = g ^ (n * (i : ℕ)) := by congr 1; rw [hk]; ring
        _ = (g ^ n) ^ (i : ℕ) := by rw [pow_mul]
        _ = 1 := by rw [← hord, pow_orderOf_eq_one, one_pow]
  have hinj : Function.Injective (fun i : Fin m => (g ^ k) ^ (i : ℕ)) := by
    intro i j hij
    have hgk_ord : orderOf (g ^ k) = m := by
      have hk_pos : 0 < k := by
        have : 0 < n := Fintype.card_pos
        rw [hk] at this
        exact Nat.pos_of_mul_pos_left this
      rw [orderOf_pow g, hord, hk, Nat.gcd_eq_right (dvd_mul_left k m)]
      exact Nat.mul_div_cancel m hk_pos
    ext
    have heq := (pow_eq_pow_iff_modEq.mp hij)
    rw [hgk_ord] at heq
    have hi : (i : ℕ) % m = i := Nat.mod_eq_of_lt i.isLt
    have hj : (j : ℕ) % m = j := Nat.mod_eq_of_lt j.isLt
    rw [Nat.ModEq, hi, hj] at heq
    exact heq
  have hset : Finset.univ.filter (fun a : G => a ^ m = 1) =
      Finset.univ.image (fun i : Fin m => (g ^ k) ^ (i : ℕ)) := by
    ext a
    simp [hmem_iff a, eq_comm]
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_fin]

theorem OMA.solution : type_of% @OMA.S_mo_383089.main := by
  have h1 : ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      ∀ (a : (ZMod q)ˣ), (∃ r : ℕ, a ^ r = -1) ↔ Even (orderOf a) :=
    fun q _ hq2 a => exists_pow_neg_one_iff_even_order q hq2 a
  have h2 : ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      (Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card =
        (q - 1) - (q - 1) / 2 ^ padicValNat 2 (q - 1) := by
    intro q _ hq2
    set m := (q - 1) / 2 ^ padicValNat 2 (q - 1)
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
    have hm_dvd : m ∣ Fintype.card (ZMod q)ˣ := by
      rw [hcard]; exact Nat.div_dvd_of_dvd pow_padicValNat_dvd
    have hcompl :
        (Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card +
        (Finset.univ.filter (fun a : (ZMod q)ˣ => a ^ m = 1)).card =
        Fintype.card (ZMod q)ˣ := by
      rw [← Finset.card_univ]
      have hiff : ∀ a : (ZMod q)ˣ, ¬ (∃ r : ℕ, a ^ r = -1) ↔ a ^ m = 1 := by
        intro a
        rw [h1 q hq2 a, Nat.not_even_iff_odd, odd_order_iff_pow_odd_part q a]
      have := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)
      have hfilter_eq :
          Finset.univ.filter (fun a : (ZMod q)ˣ => ¬ ∃ r : ℕ, a ^ r = -1) =
          Finset.univ.filter (fun a : (ZMod q)ˣ => a ^ m = 1) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hiff a
      rw [hfilter_eq] at this
      exact this
    have hm_card : (Finset.univ.filter (fun a : (ZMod q)ˣ => a ^ m = 1)).card = m := by
      convert card_pow_eq_one_cyclic (ZMod q)ˣ m hm_dvd
    omega
  have h3 : ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      ((Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card : ℚ) / (q - 1 : ℚ) =
        1 - (2 : ℚ)⁻¹ ^ padicValNat 2 (q - 1) := by
    intro q _ hq2
    rw [h2 q hq2]
    set n := q - 1
    set e := padicValNat 2 n
    have hn_pos : 0 < n := by
      have hq : Nat.Prime q := Fact.out
      have := hq.two_le; omega
    have hpow_dvd : 2 ^ e ∣ n := pow_padicValNat_dvd
    have hdiv_le : n / 2 ^ e ≤ n := Nat.div_le_self n _
    have hcast_sub : ((n - n / 2 ^ e : ℕ) : ℚ) = (n : ℚ) - ((n / 2 ^ e : ℕ) : ℚ) :=
      Nat.cast_sub hdiv_le
    have hdiv_cast : ((n / 2 ^ e : ℕ) : ℚ) = (n : ℚ) / (2 : ℚ) ^ e := by
      have hmul : (n / 2 ^ e) * 2 ^ e = n := Nat.div_mul_cancel hpow_dvd
      have hne : (2 : ℚ) ^ e ≠ 0 := by positivity
      field_simp [hne]
      exact_mod_cast hmul
    have hq_cast : ((q : ℚ) - 1) = (n : ℚ) := by
      have hq1 : 1 ≤ q := by
        have hq : Nat.Prime q := Fact.out
        have := hq.two_le; omega
      have hsub : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
        rw [Nat.cast_sub hq1, Nat.cast_one]
      simpa [n] using hsub.symm
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    rw [hcast_sub, hdiv_cast, hq_cast, inv_pow]
    field_simp [hn_ne]
  have h4 : ∀ ε : ℚ, 0 < ε →
      ∃ m : ℕ, 1 ≤ m ∧ ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → 2 ^ m ∣ (q - 1) →
        1 - ε < ((Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card : ℚ) /
          (q - 1 : ℚ) := by
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨max k 1, le_max_right k 1, ?_⟩
    intro q _ hq2 hdvd
    rw [h3 q hq2]
    set m := max k 1
    have hq : Nat.Prime q := Fact.out
    have hn_ne : q - 1 ≠ 0 := by have := hq.two_le; omega
    have hm_le : m ≤ padicValNat 2 (q - 1) := (padicValNat_dvd_iff_le hn_ne).mp hdvd
    have hpow_le : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ padicValNat 2 (q - 1) := by
      exact pow_le_pow_right₀ (by norm_num) hm_le
    have hinv_le : (2 : ℚ)⁻¹ ^ padicValNat 2 (q - 1) ≤ (2 : ℚ)⁻¹ ^ m := by
      rw [inv_pow, inv_pow]
      exact inv_anti₀ (by positivity) hpow_le
    have hgt : (1 : ℚ) / ε < (2 : ℚ) ^ m := by
      have hm_lt : (m : ℚ) < (2 : ℚ) ^ m := by
        exact_mod_cast Nat.lt_two_pow_self (n := m)
      have hk_le : (k : ℚ) ≤ (m : ℚ) := by exact_mod_cast le_max_left k 1
      linarith
    have hinv_lt : (2 : ℚ)⁻¹ ^ m < ε := by
      rw [inv_pow]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      have := (div_lt_iff₀ hε).mp hgt
      rw [inv_lt_iff_one_lt_mul₀ hpos]
      linarith
    linarith
  exact ⟨h1, h2, h3, h4⟩
