import OMAReductions.R_oeis_a090483_R1_H2_R1_H2_R1
import Mathlib

private lemma tau_one : OMA.S_oeis_a090483.tau 1 = 1 := by
  simp [OMA.S_oeis_a090483.tau]

private lemma tau_mul_pow_prime {p e m : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) :
    OMA.S_oeis_a090483.tau (p ^ e * m) = (e + 1) * OMA.S_oeis_a090483.tau m := by
  unfold OMA.S_oeis_a090483.tau
  have hcop : Nat.Coprime (p ^ e) m := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
  rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma prime_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {fs : List (ℕ × ℕ)}, (∀ pe ∈ fs, pe.1.Prime) →
      q ∣ fs.foldr (fun pe acc => pe.1 ^ pe.2 * acc) 1 →
      ∃ pe ∈ fs, q = pe.1
  | [], _, hd => absurd (Nat.eq_one_of_dvd_one hd) hq.ne_one
  | (p, e) :: rest, hall, hd => by
    have hp : p.Prime := hall (p, e) (by simp)
    rw [List.foldr_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨(p, e), by simp, (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1)⟩
    · rcases prime_of_dvd_prod hq (fun pe h => hall pe (by simp [h])) h2 with ⟨pe, hmem, heq⟩
      exact ⟨pe, by simp [hmem], heq⟩

private lemma prime_of_lucas {p a : ℕ} (hp : 1 < p) {fs : List (ℕ × ℕ)}
    (hprod : fs.foldr (fun pe acc => pe.1 ^ pe.2 * acc) 1 = p - 1)
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (h1 : a ^ (p - 1) % p = 1)
    (h2 : ∀ pe ∈ fs, a ^ ((p - 1) / pe.1) % p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have : Fact (1 < p) := ⟨hp⟩
  have hx : (a : ZMod p) ^ (p - 1) = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  have hunit : IsUnit (a : ZMod p) :=
    isUnit_iff_exists_inv.mpr ⟨(a : ZMod p) ^ (p - 2), by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, hx]⟩
  let u : (ZMod p)ˣ := hunit.unit
  have hu_pow : u ^ (p - 1) = 1 := by
    apply Units.ext
    simpa [u] using hx
  have hdvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
    rcases hdvd with ⟨k, hk⟩
    have hk_gt : 1 < k := by
      by_contra h
      have h1k : k = 0 ∨ k = 1 := by omega
      rcases h1k with rfl | rfl <;> omega
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
    have hqp : q ∣ p - 1 := by rw [hk]; exact dvd_mul_of_dvd_right hqk _
    have hord_dvd : orderOf u ∣ (p - 1) / q := by
      rcases hqk with ⟨m, rfl⟩
      exact ⟨m, by
        rw [hk, show orderOf u * (q * m) = q * (orderOf u * m) by ring,
            Nat.mul_div_cancel_left _ hq.pos]⟩
    have huq : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd
    have haq : (a : ZMod p) ^ ((p - 1) / q) = 1 := by
      simpa [u] using congrArg Units.val huq
    have hmodq : a ^ ((p - 1) / q) % p = 1 := by
      rw [← Nat.cast_pow, ← ZMod.natCast_mod] at haq
      have hltp : a ^ ((p - 1) / q) % p < p := Nat.mod_lt _ (by omega)
      have := congrArg ZMod.val haq
      rw [ZMod.val_natCast_of_lt hltp, ZMod.val_one] at this
      exact this
    rw [← hprod] at hqp
    obtain ⟨pe, hmem, rfl⟩ := prime_of_dvd_prod hq hprime hqp
    exact h2 pe hmem hmodq
  have hdvd_tot : p - 1 ∣ Nat.totient p := by
    rw [← hord, ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  have hge : p - 1 ≤ Nat.totient p := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) hdvd_tot
  have hlt : Nat.totient p < p := Nat.totient_lt p hp
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else powModAux m fuel ((b * b) % m) (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

private lemma powModAux_eq (m : ℕ) : ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
    powModAux m fuel b e acc % m = (acc * b ^ e) % m
  | 0, b, e, acc, he => by
    have : e = 0 := by omega
    subst this; simp [powModAux]
  | fuel + 1, b, e, acc, he => by
    unfold powModAux
    by_cases h0 : e = 0
    · subst h0; simp
    · rw [if_neg h0]
      have he' : e / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at he; omega
      rw [powModAux_eq m fuel ((b * b) % m) (e / 2) _ he']
      have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · rw [if_pos hodd, Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        conv_rhs => rw [hdecomp, hodd]
        rw [pow_add, pow_one, two_mul, pow_add, ← mul_assoc]
        have : (acc * b) * (b * b) ^ (e / 2) = acc * (b ^ (e / 2) * b ^ (e / 2)) * b := by
          rw [mul_pow]; ring
        rw [this]
      · have heven : e % 2 = 0 := by omega
        rw [if_neg hodd, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        conv_rhs => rw [hdecomp, heven]
        rw [add_zero, two_mul, pow_add, mul_pow]

private lemma lucas_cert {p a : ℕ} (hp : 1 < p) {fs : List (ℕ × ℕ)}
    (hbound : p - 1 < 2 ^ 50)
    (hprod : fs.foldr (fun pe acc => pe.1 ^ pe.2 * acc) 1 = p - 1)
    (hprime : ∀ pe ∈ fs, pe.1.Prime)
    (h1 : powModAux p 50 (a % p) (p - 1) 1 = 1)
    (h2 : fs.all (fun pe => powModAux p 50 (a % p) ((p - 1) / pe.1) 1 != 1) = true) :
    p.Prime := by
  apply prime_of_lucas hp hprod hprime
  · have h := powModAux_eq p 50 (a % p) (p - 1) 1 hbound
    rw [h1, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod] at h
    rw [← h, Nat.mod_eq_of_lt hp]
  · intro pe hmem heq
    have hall := List.all_eq_true.mp h2 pe hmem
    have hlt_b : (p - 1) / pe.1 < 2 ^ 50 := lt_of_le_of_lt (Nat.div_le_self _ _) hbound
    have h := powModAux_eq p 50 (a % p) ((p - 1) / pe.1) 1 hlt_b
    rw [one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, heq] at h
    have hne : powModAux p 50 (a % p) ((p - 1) / pe.1) 1 ≠ 1 := by simpa using hall
    have hmod_lt : ∀ f b e acc, acc < p → powModAux p f b e acc < p := by
      intro f
      induction f with
      | zero => intro _ _ _ h; exact h
      | succ f ih =>
        intro b e acc hacc
        unfold powModAux
        by_cases h0 : e = 0
        · simp [h0, hacc]
        · rw [if_neg h0]
          apply ih
          split_ifs <;> [exact Nat.mod_lt _ (by omega); exact hacc]
    have hlt_res : powModAux p 50 (a % p) ((p - 1) / pe.1) 1 < p :=
      hmod_lt 50 (a % p) ((p - 1) / pe.1) 1 hp
    rw [Nat.mod_eq_of_lt hlt_res] at h
    exact hne h

private lemma hp_0 : Nat.Prime 128521 :=
  lucas_cert (a := 22) (fs := [(2, 3), (3, 3), (5, 1), (7, 1), (17, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_1 : Nat.Prime 132589 :=
  lucas_cert (a := 6) (fs := [(2, 2), (3, 2), (29, 1), (127, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_2 : Nat.Prime 137573 :=
  lucas_cert (a := 2) (fs := [(2, 2), (163, 1), (211, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_3 : Nat.Prime 139291 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (5, 1), (4643, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_4 : Nat.Prime 141221 :=
  lucas_cert (a := 2) (fs := [(2, 2), (5, 1), (23, 1), (307, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_5 : Nat.Prime 148933 :=
  lucas_cert (a := 6) (fs := [(2, 2), (3, 3), (7, 1), (197, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_6 : Nat.Prime 161911 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 2), (5, 1), (7, 1), (257, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_7 : Nat.Prime 164587 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (27431, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_8 : Nat.Prime 171571 :=
  lucas_cert (a := 10) (fs := [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (43, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_9 : Nat.Prime 176597 :=
  lucas_cert (a := 2) (fs := [(2, 2), (7, 2), (17, 1), (53, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_10 : Nat.Prime 189467 :=
  lucas_cert (a := 2) (fs := [(2, 1), (61, 1), (1553, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_11 : Nat.Prime 191441 :=
  lucas_cert (a := 3) (fs := [(2, 4), (5, 1), (2393, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_12 : Nat.Prime 219433 :=
  lucas_cert (a := 5) (fs := [(2, 3), (3, 1), (41, 1), (223, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_13 : Nat.Prime 226799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (13, 2), (61, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_14 : Nat.Prime 255209 :=
  lucas_cert (a := 3) (fs := [(2, 3), (19, 1), (23, 1), (73, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_15 : Nat.Prime 270269 :=
  lucas_cert (a := 2) (fs := [(2, 2), (67567, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩) rfl rfl

private lemma hp_16 : Nat.Prime 310823 :=
  lucas_cert (a := 5) (fs := [(2, 1), (23, 1), (29, 1), (233, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_17 : Nat.Prime 335381 :=
  lucas_cert (a := 2) (fs := [(2, 2), (5, 1), (41, 1), (409, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_18 : Nat.Prime 356113 :=
  lucas_cert (a := 5) (fs := [(2, 4), (3, 2), (2473, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_19 : Nat.Prime 390289 :=
  lucas_cert (a := 17) (fs := [(2, 4), (3, 1), (47, 1), (173, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_20 : Nat.Prime 393121 :=
  lucas_cert (a := 23) (fs := [(2, 5), (3, 3), (5, 1), (7, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_21 : Nat.Prime 401417 :=
  lucas_cert (a := 3) (fs := [(2, 3), (50177, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩) rfl rfl

private lemma hp_22 : Nat.Prime 415799 :=
  lucas_cert (a := 13) (fs := [(2, 1), (127, 1), (1637, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_23 : Nat.Prime 415801 :=
  lucas_cert (a := 31) (fs := [(2, 3), (3, 3), (5, 2), (7, 1), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_24 : Nat.Prime 437653 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 2), (12157, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_25 : Nat.Prime 438133 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (29, 1), (1259, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_26 : Nat.Prime 453599 :=
  lucas_cert (a := 11) (fs := [(2, 1), (226799, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_13⟩) rfl rfl

private lemma hp_27 : Nat.Prime 478801 :=
  lucas_cert (a := 29) (fs := [(2, 4), (3, 2), (5, 2), (7, 1), (19, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_28 : Nat.Prime 540539 :=
  lucas_cert (a := 2) (fs := [(2, 1), (270269, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_15⟩) rfl rfl

private lemma hp_29 : Nat.Prime 571339 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 2), (31741, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_30 : Nat.Prime 648649 :=
  lucas_cert (a := 17) (fs := [(2, 3), (3, 4), (7, 1), (11, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_31 : Nat.Prime 657127 :=
  lucas_cert (a := 6) (fs := [(2, 1), (3, 3), (43, 1), (283, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_32 : Nat.Prime 658349 :=
  lucas_cert (a := 2) (fs := [(2, 2), (164587, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_7⟩) rfl rfl

private lemma hp_33 : Nat.Prime 665279 :=
  lucas_cert (a := 23) (fs := [(2, 1), (17, 2), (1151, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_34 : Nat.Prime 670763 :=
  lucas_cert (a := 2) (fs := [(2, 1), (335381, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_17⟩) rfl rfl

private lemma hp_35 : Nat.Prime 737753 :=
  lucas_cert (a := 3) (fs := [(2, 3), (92219, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num⟩) rfl rfl

private lemma hp_36 : Nat.Prime 776159 :=
  lucas_cert (a := 13) (fs := [(2, 1), (23, 1), (47, 1), (359, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_37 : Nat.Prime 777041 :=
  lucas_cert (a := 3) (fs := [(2, 4), (5, 1), (11, 1), (883, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_38 : Nat.Prime 778903 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (43, 1), (3019, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_39 : Nat.Prime 785299 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (17, 1), (7699, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_40 : Nat.Prime 786241 :=
  lucas_cert (a := 53) (fs := [(2, 6), (3, 3), (5, 1), (7, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_41 : Nat.Prime 810809 :=
  lucas_cert (a := 3) (fs := [(2, 3), (43, 1), (2357, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_42 : Nat.Prime 826607 :=
  lucas_cert (a := 5) (fs := [(2, 1), (11, 1), (37573, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_43 : Nat.Prime 831239 :=
  lucas_cert (a := 13) (fs := [(2, 1), (79, 1), (5261, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_44 : Nat.Prime 831599 :=
  lucas_cert (a := 13) (fs := [(2, 1), (415799, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_22⟩) rfl rfl

private lemma hp_45 : Nat.Prime 907199 :=
  lucas_cert (a := 13) (fs := [(2, 1), (453599, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_26⟩) rfl rfl

private lemma hp_46 : Nat.Prime 942479 :=
  lucas_cert (a := 23) (fs := [(2, 1), (397, 1), (1187, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_47 : Nat.Prime 957599 :=
  lucas_cert (a := 11) (fs := [(2, 1), (521, 1), (919, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_48 : Nat.Prime 957601 :=
  lucas_cert (a := 22) (fs := [(2, 5), (3, 2), (5, 2), (7, 1), (19, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_49 : Nat.Prime 970201 :=
  lucas_cert (a := 13) (fs := [(2, 3), (3, 2), (5, 2), (7, 2), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_50 : Nat.Prime 982801 :=
  lucas_cert (a := 17) (fs := [(2, 4), (3, 3), (5, 2), (7, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_51 : Nat.Prime 1069199 :=
  lucas_cert (a := 29) (fs := [(2, 1), (13, 1), (17, 1), (41, 1), (59, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_52 : Nat.Prime 1081079 :=
  lucas_cert (a := 19) (fs := [(2, 1), (540539, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_28⟩) rfl rfl

private lemma hp_53 : Nat.Prime 1122659 :=
  lucas_cert (a := 2) (fs := [(2, 1), (83, 1), (6763, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_54 : Nat.Prime 1148647 :=
  lucas_cert (a := 11) (fs := [(2, 1), (3, 1), (191441, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_11⟩) rfl rfl

private lemma hp_55 : Nat.Prime 1201201 :=
  lucas_cert (a := 31) (fs := [(2, 4), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_56 : Nat.Prime 1244879 :=
  lucas_cert (a := 11) (fs := [(2, 1), (337, 1), (1847, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_57 : Nat.Prime 1285199 :=
  lucas_cert (a := 11) (fs := [(2, 1), (19, 1), (31, 1), (1091, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_58 : Nat.Prime 1297297 :=
  lucas_cert (a := 10) (fs := [(2, 4), (3, 4), (7, 1), (11, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_59 : Nat.Prime 1315441 :=
  lucas_cert (a := 22) (fs := [(2, 4), (3, 4), (5, 1), (7, 1), (29, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_60 : Nat.Prime 1316699 :=
  lucas_cert (a := 2) (fs := [(2, 1), (658349, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_32⟩) rfl rfl

private lemma hp_61 : Nat.Prime 1354321 :=
  lucas_cert (a := 13) (fs := [(2, 4), (3, 4), (5, 1), (11, 1), (19, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_62 : Nat.Prime 1391041 :=
  lucas_cert (a := 26) (fs := [(2, 6), (3, 3), (5, 1), (7, 1), (23, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_63 : Nat.Prime 1425601 :=
  lucas_cert (a := 38) (fs := [(2, 6), (3, 4), (5, 2), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_64 : Nat.Prime 1438093 :=
  lucas_cert (a := 5) (fs := [(2, 2), (3, 2), (43, 1), (929, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_65 : Nat.Prime 1441439 :=
  lucas_cert (a := 19) (fs := [(2, 1), (31, 1), (67, 1), (347, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_66 : Nat.Prime 1621619 :=
  lucas_cert (a := 2) (fs := [(2, 1), (810809, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_41⟩) rfl rfl

private lemma hp_67 : Nat.Prime 1637863 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (29, 1), (9413, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_68 : Nat.Prime 1670761 :=
  lucas_cert (a := 19) (fs := [(2, 3), (3, 3), (5, 1), (7, 1), (13, 1), (17, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_69 : Nat.Prime 1684801 :=
  lucas_cert (a := 14) (fs := [(2, 6), (3, 4), (5, 2), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_70 : Nat.Prime 1701859 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (89, 1), (3187, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_71 : Nat.Prime 1707551 :=
  lucas_cert (a := 31) (fs := [(2, 1), (5, 2), (13, 1), (37, 1), (71, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_72 : Nat.Prime 1713601 :=
  lucas_cert (a := 26) (fs := [(2, 6), (3, 2), (5, 2), (7, 1), (17, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_73 : Nat.Prime 1912679 :=
  lucas_cert (a := 13) (fs := [(2, 1), (37, 1), (25847, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_74 : Nat.Prime 1940399 :=
  lucas_cert (a := 13) (fs := [(2, 1), (79, 1), (12281, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_75 : Nat.Prime 1940401 :=
  lucas_cert (a := 13) (fs := [(2, 4), (3, 2), (5, 2), (7, 2), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_76 : Nat.Prime 1961441 :=
  lucas_cert (a := 3) (fs := [(2, 5), (5, 1), (13, 1), (23, 1), (41, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_77 : Nat.Prime 1995841 :=
  lucas_cert (a := 37) (fs := [(2, 6), (3, 4), (5, 1), (7, 1), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_78 : Nat.Prime 2012407 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (30491, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_79 : Nat.Prime 2056319 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (151, 1), (619, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_80 : Nat.Prime 2228657 :=
  lucas_cert (a := 3) (fs := [(2, 4), (139291, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_3⟩) rfl rfl

private lemma hp_81 : Nat.Prime 2233481 :=
  lucas_cert (a := 7) (fs := [(2, 3), (5, 1), (55837, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_82 : Nat.Prime 2245319 :=
  lucas_cert (a := 13) (fs := [(2, 1), (1122659, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_53⟩) rfl rfl

private lemma hp_83 : Nat.Prime 2285357 :=
  lucas_cert (a := 2) (fs := [(2, 2), (571339, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_29⟩) rfl rfl

private lemma hp_84 : Nat.Prime 2328479 :=
  lucas_cert (a := 17) (fs := [(2, 1), (113, 1), (10303, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_85 : Nat.Prime 2356199 :=
  lucas_cert (a := 19) (fs := [(2, 1), (13, 2), (6971, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_86 : Nat.Prime 2402401 :=
  lucas_cert (a := 19) (fs := [(2, 5), (3, 1), (5, 2), (7, 1), (11, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_87 : Nat.Prime 2480057 :=
  lucas_cert (a := 3) (fs := [(2, 3), (127, 1), (2441, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_88 : Nat.Prime 2489759 :=
  lucas_cert (a := 17) (fs := [(2, 1), (1244879, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_56⟩) rfl rfl

private lemma hp_89 : Nat.Prime 2592253 :=
  lucas_cert (a := 7) (fs := [(2, 2), (3, 2), (13, 1), (29, 1), (191, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_90 : Nat.Prime 2633399 :=
  lucas_cert (a := 13) (fs := [(2, 1), (1316699, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_60⟩) rfl rfl

private lemma hp_91 : Nat.Prime 2825551 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 3), (5, 2), (7, 1), (13, 1), (23, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_92 : Nat.Prime 2827439 :=
  lucas_cert (a := 19) (fs := [(2, 1), (977, 1), (1447, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_93 : Nat.Prime 2920193 :=
  lucas_cert (a := 3) (fs := [(2, 8), (11, 1), (17, 1), (61, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_94 : Nat.Prime 2995199 :=
  lucas_cert (a := 11) (fs := [(2, 1), (19, 1), (23, 2), (149, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_95 : Nat.Prime 3049201 :=
  lucas_cert (a := 37) (fs := [(2, 4), (3, 2), (5, 2), (7, 1), (11, 2)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_96 : Nat.Prime 3243239 :=
  lucas_cert (a := 23) (fs := [(2, 1), (1621619, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_66⟩) rfl rfl

private lemma hp_97 : Nat.Prime 3245761 :=
  lucas_cert (a := 19) (fs := [(2, 6), (3, 2), (5, 1), (7, 2), (23, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_98 : Nat.Prime 3326399 :=
  lucas_cert (a := 13) (fs := [(2, 1), (23, 1), (72313, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_99 : Nat.Prime 3390661 :=
  lucas_cert (a := 11) (fs := [(2, 2), (3, 4), (5, 1), (7, 1), (13, 1), (23, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_100 : Nat.Prime 3492719 :=
  lucas_cert (a := 19) (fs := [(2, 1), (17, 1), (43, 1), (2389, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_101 : Nat.Prime 3537551 :=
  lucas_cert (a := 19) (fs := [(2, 1), (5, 2), (139, 1), (509, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_102 : Nat.Prime 3617059 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (139, 1), (4337, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_103 : Nat.Prime 3683921 :=
  lucas_cert (a := 3) (fs := [(2, 4), (5, 1), (46049, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_104 : Nat.Prime 3825359 :=
  lucas_cert (a := 13) (fs := [(2, 1), (1912679, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_73⟩) rfl rfl

private lemma hp_105 : Nat.Prime 3912481 :=
  lucas_cert (a := 21) (fs := [(2, 5), (3, 2), (5, 1), (11, 1), (13, 1), (19, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_106 : Nat.Prime 3963959 :=
  lucas_cert (a := 23) (fs := [(2, 1), (17, 1), (23, 1), (37, 1), (137, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_107 : Nat.Prime 4082401 :=
  lucas_cert (a := 53) (fs := [(2, 5), (3, 6), (5, 2), (7, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_108 : Nat.Prime 4084081 :=
  lucas_cert (a := 19) (fs := [(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_109 : Nat.Prime 4092479 :=
  lucas_cert (a := 31) (fs := [(2, 1), (13, 1), (17, 1), (47, 1), (197, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_110 : Nat.Prime 4309199 :=
  lucas_cert (a := 11) (fs := [(2, 1), (137, 1), (15727, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_111 : Nat.Prime 4318271 :=
  lucas_cert (a := 11) (fs := [(2, 1), (5, 1), (11, 1), (37, 1), (1061, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_112 : Nat.Prime 4324321 :=
  lucas_cert (a := 17) (fs := [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_113 : Nat.Prime 4390849 :=
  lucas_cert (a := 13) (fs := [(2, 6), (3, 4), (7, 1), (11, 2)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_114 : Nat.Prime 4455001 :=
  lucas_cert (a := 19) (fs := [(2, 3), (3, 4), (5, 4), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_115 : Nat.Prime 4490639 :=
  lucas_cert (a := 23) (fs := [(2, 1), (2245319, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_82⟩) rfl rfl

private lemma hp_116 : Nat.Prime 4520881 :=
  lucas_cert (a := 11) (fs := [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (23, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_117 : Nat.Prime 4569577 :=
  lucas_cert (a := 5) (fs := [(2, 3), (3, 1), (11, 1), (19, 1), (911, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_118 : Nat.Prime 4590367 :=
  lucas_cert (a := 6) (fs := [(2, 1), (3, 1), (11, 1), (157, 1), (443, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_119 : Nat.Prime 4594589 :=
  lucas_cert (a := 2) (fs := [(2, 2), (1148647, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_54⟩) rfl rfl

private lemma hp_120 : Nat.Prime 4762801 :=
  lucas_cert (a := 23) (fs := [(2, 4), (3, 5), (5, 2), (7, 2)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_121 : Nat.Prime 4790749 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (113, 1), (3533, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_122 : Nat.Prime 4907647 :=
  lucas_cert (a := 5) (fs := [(2, 1), (3, 2), (47, 1), (5801, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_123 : Nat.Prime 4979519 :=
  lucas_cert (a := 31) (fs := [(2, 1), (2489759, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_88⟩) rfl rfl

private lemma hp_124 : Nat.Prime 4989599 :=
  lucas_cert (a := 17) (fs := [(2, 1), (37, 1), (67427, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_125 : Nat.Prime 5236981 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (5, 1), (7, 1), (37, 1), (337, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_126 : Nat.Prime 5241601 :=
  lucas_cert (a := 11) (fs := [(2, 8), (3, 2), (5, 2), (7, 1), (13, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_127 : Nat.Prime 5266799 :=
  lucas_cert (a := 13) (fs := [(2, 1), (2633399, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_90⟩) rfl rfl

private lemma hp_128 : Nat.Prime 5294953 :=
  lucas_cert (a := 14) (fs := [(2, 3), (3, 2), (13, 1), (5657, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_129 : Nat.Prime 5451601 :=
  lucas_cert (a := 34) (fs := [(2, 4), (3, 1), (5, 2), (7, 1), (11, 1), (59, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_130 : Nat.Prime 5483521 :=
  lucas_cert (a := 22) (fs := [(2, 10), (3, 2), (5, 1), (7, 1), (17, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_131 : Nat.Prime 5703431 :=
  lucas_cert (a := 13) (fs := [(2, 1), (5, 1), (29, 1), (71, 1), (277, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_132 : Nat.Prime 5870591 :=
  lucas_cert (a := 22) (fs := [(2, 1), (5, 1), (11, 1), (83, 1), (643, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_133 : Nat.Prime 6239707 :=
  lucas_cert (a := 11) (fs := [(2, 1), (3, 1), (11, 1), (94541, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_134 : Nat.Prime 6320159 :=
  lucas_cert (a := 23) (fs := [(2, 1), (13, 1), (17, 1), (79, 1), (181, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_135 : Nat.Prime 6486479 :=
  lucas_cert (a := 17) (fs := [(2, 1), (3243239, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_96⟩) rfl rfl

private lemma hp_136 : Nat.Prime 6652799 :=
  lucas_cert (a := 19) (fs := [(2, 1), (3326399, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_98⟩) rfl rfl

private lemma hp_137 : Nat.Prime 6846841 :=
  lucas_cert (a := 23) (fs := [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_138 : Nat.Prime 7002449 :=
  lucas_cert (a := 3) (fs := [(2, 4), (437653, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_24⟩) rfl rfl

private lemma hp_139 : Nat.Prime 7029961 :=
  lucas_cert (a := 23) (fs := [(2, 3), (3, 1), (5, 1), (7, 1), (8369, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_140 : Nat.Prime 7093561 :=
  lucas_cert (a := 7) (fs := [(2, 3), (3, 1), (5, 1), (59113, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_141 : Nat.Prime 7373521 :=
  lucas_cert (a := 29) (fs := [(2, 4), (3, 2), (5, 1), (7, 2), (11, 1), (19, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_142 : Nat.Prime 7600319 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (37, 1), (9337, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_143 : Nat.Prime 7650719 :=
  lucas_cert (a := 13) (fs := [(2, 1), (3825359, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_104⟩) rfl rfl

private lemma hp_144 : Nat.Prime 7761599 :=
  lucas_cert (a := 17) (fs := [(2, 1), (13, 1), (137, 1), (2179, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_145 : Nat.Prime 8081399 :=
  lucas_cert (a := 7) (fs := [(2, 1), (13, 1), (310823, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_16⟩) rfl rfl

private lemma hp_146 : Nat.Prime 8164799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (983, 1), (4153, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_147 : Nat.Prime 8164801 :=
  lucas_cert (a := 11) (fs := [(2, 6), (3, 6), (5, 2), (7, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_148 : Nat.Prime 8910001 :=
  lucas_cert (a := 19) (fs := [(2, 4), (3, 4), (5, 4), (11, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_149 : Nat.Prime 8981279 :=
  lucas_cert (a := 13) (fs := [(2, 1), (4490639, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_115⟩) rfl rfl

private lemma hp_150 : Nat.Prime 9192959 :=
  lucas_cert (a := 17) (fs := [(2, 1), (373, 1), (12323, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_151 : Nat.Prime 9195709 :=
  lucas_cert (a := 10) (fs := [(2, 2), (3, 1), (17, 1), (45077, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_152 : Nat.Prime 9346837 :=
  lucas_cert (a := 6) (fs := [(2, 2), (3, 1), (778903, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_38⟩) rfl rfl

private lemma hp_153 : Nat.Prime 9390683 :=
  lucas_cert (a := 2) (fs := [(2, 1), (7, 1), (670763, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_34⟩) rfl rfl

private lemma hp_154 : Nat.Prime 9473351 :=
  lucas_cert (a := 29) (fs := [(2, 1), (5, 2), (189467, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_10⟩) rfl rfl

private lemma hp_155 : Nat.Prime 9480239 :=
  lucas_cert (a := 13) (fs := [(2, 1), (59, 1), (80341, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_156 : Nat.Prime 9752399 :=
  lucas_cert (a := 13) (fs := [(2, 1), (1907, 1), (2557, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_157 : Nat.Prime 9759361 :=
  lucas_cert (a := 35) (fs := [(2, 7), (3, 1), (5, 1), (13, 1), (17, 1), (23, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_158 : Nat.Prime 9827179 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (1637863, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_67⟩) rfl rfl

private lemma hp_159 : Nat.Prime 10005929 :=
  lucas_cert (a := 3) (fs := [(2, 3), (17, 1), (29, 1), (43, 1), (59, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_160 : Nat.Prime 10206541 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 3), (5, 1), (41, 1), (461, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_161 : Nat.Prime 10533599 :=
  lucas_cert (a := 13) (fs := [(2, 1), (5266799, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_127⟩) rfl rfl

private lemma hp_162 : Nat.Prime 10700353 :=
  lucas_cert (a := 10) (fs := [(2, 6), (3, 2), (13, 1), (1429, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_163 : Nat.Prime 11867657 :=
  lucas_cert (a := 3) (fs := [(2, 3), (43, 1), (34499, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_164 : Nat.Prime 13400887 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (2233481, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_81⟩) rfl rfl

private lemma hp_165 : Nat.Prime 14435723 :=
  lucas_cert (a := 2) (fs := [(2, 1), (7, 1), (751, 1), (1373, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_166 : Nat.Prime 14880343 :=
  lucas_cert (a := 5) (fs := [(2, 1), (3, 1), (2480057, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_87⟩) rfl rfl

private lemma hp_167 : Nat.Prime 15015659 :=
  lucas_cert (a := 2) (fs := [(2, 1), (7, 2), (17, 1), (9013, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_168 : Nat.Prime 15301439 :=
  lucas_cert (a := 17) (fs := [(2, 1), (7650719, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_143⟩) rfl rfl

private lemma hp_169 : Nat.Prime 16162799 :=
  lucas_cert (a := 7) (fs := [(2, 1), (8081399, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_145⟩) rfl rfl

private lemma hp_170 : Nat.Prime 17829257 :=
  lucas_cert (a := 3) (fs := [(2, 3), (2228657, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_80⟩) rfl rfl

private lemma hp_171 : Nat.Prime 17962559 :=
  lucas_cert (a := 19) (fs := [(2, 1), (8981279, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_149⟩) rfl rfl

private lemma hp_172 : Nat.Prime 18282857 :=
  lucas_cert (a := 3) (fs := [(2, 3), (2285357, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_83⟩) rfl rfl

private lemma hp_173 : Nat.Prime 18385919 :=
  lucas_cert (a := 13) (fs := [(2, 1), (9192959, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_150⟩) rfl rfl

private lemma hp_174 : Nat.Prime 19504799 :=
  lucas_cert (a := 13) (fs := [(2, 1), (9752399, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_156⟩) rfl rfl

private lemma hp_175 : Nat.Prime 20199191 :=
  lucas_cert (a := 11) (fs := [(2, 1), (5, 1), (11, 1), (47, 1), (3907, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_176 : Nat.Prime 20422309 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (1701859, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_70⟩) rfl rfl

private lemma hp_177 : Nat.Prime 21520799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (13, 2), (63671, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_178 : Nat.Prime 21719303 :=
  lucas_cert (a := 5) (fs := [(2, 1), (11, 1), (17, 1), (58073, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_179 : Nat.Prime 22342319 :=
  lucas_cert (a := 23) (fs := [(2, 1), (17, 1), (657127, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_31⟩) rfl rfl

private lemma hp_180 : Nat.Prime 29704859 :=
  lucas_cert (a := 2) (fs := [(2, 1), (37, 1), (401417, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_21⟩) rfl rfl

private lemma hp_181 : Nat.Prime 29757853 :=
  lucas_cert (a := 6) (fs := [(2, 2), (3, 2), (826607, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_42⟩) rfl rfl

private lemma hp_182 : Nat.Prime 29847551 :=
  lucas_cert (a := 13) (fs := [(2, 1), (5, 2), (673, 1), (887, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_183 : Nat.Prime 30031319 :=
  lucas_cert (a := 13) (fs := [(2, 1), (15015659, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_167⟩) rfl rfl

private lemma hp_184 : Nat.Prime 30067537 :=
  lucas_cert (a := 7) (fs := [(2, 4), (3, 1), (53, 2), (223, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_185 : Nat.Prime 36915709 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (19, 1), (161911, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_6⟩) rfl rfl

private lemma hp_186 : Nat.Prime 37387349 :=
  lucas_cert (a := 2) (fs := [(2, 2), (9346837, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_152⟩) rfl rfl

private lemma hp_187 : Nat.Prime 39009599 :=
  lucas_cert (a := 13) (fs := [(2, 1), (19504799, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_174⟩) rfl rfl

private lemma hp_188 : Nat.Prime 40043489 :=
  lucas_cert (a := 3) (fs := [(2, 5), (19, 1), (67, 1), (983, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_189 : Nat.Prime 40398383 :=
  lucas_cert (a := 5) (fs := [(2, 1), (20199191, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_175⟩) rfl rfl

private lemma hp_190 : Nat.Prime 41476049 :=
  lucas_cert (a := 3) (fs := [(2, 4), (2592253, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_89⟩) rfl rfl

private lemma hp_191 : Nat.Prime 43041599 :=
  lucas_cert (a := 19) (fs := [(2, 1), (21520799, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_177⟩) rfl rfl

private lemma hp_192 : Nat.Prime 44728769 :=
  lucas_cert (a := 6) (fs := [(2, 6), (7, 2), (17, 1), (839, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_193 : Nat.Prime 47011387 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (37, 1), (421, 1), (503, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_194 : Nat.Prime 51284707 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (777041, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_37⟩) rfl rfl

private lemma hp_195 : Nat.Prime 52949531 :=
  lucas_cert (a := 2) (fs := [(2, 1), (5, 1), (5294953, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_128⟩) rfl rfl

private lemma hp_196 : Nat.Prime 53603549 :=
  lucas_cert (a := 2) (fs := [(2, 2), (13400887, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_164⟩) rfl rfl

private lemma hp_197 : Nat.Prime 55119487 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (379, 1), (24239, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_198 : Nat.Prime 55553629 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (13, 1), (356113, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_18⟩) rfl rfl

private lemma hp_199 : Nat.Prime 57488989 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (4790749, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_121⟩) rfl rfl

private lemma hp_200 : Nat.Prime 66877649 :=
  lucas_cert (a := 3) (fs := [(2, 4), (37, 1), (173, 1), (653, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_201 : Nat.Prime 70084633 :=
  lucas_cert (a := 5) (fs := [(2, 3), (3, 1), (2920193, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_93⟩) rfl rfl

private lemma hp_202 : Nat.Prime 76473989 :=
  lucas_cert (a := 2) (fs := [(2, 2), (23, 1), (831239, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_43⟩) rfl rfl

private lemma hp_203 : Nat.Prime 80067487 :=
  lucas_cert (a := 5) (fs := [(2, 1), (3, 1), (97, 1), (137573, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_2⟩) rfl rfl

private lemma hp_204 : Nat.Prime 85122733 :=
  lucas_cert (a := 2) (fs := [(2, 2), (3, 1), (7093561, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_140⟩) rfl rfl

private lemma hp_205 : Nat.Prime 89457539 :=
  lucas_cert (a := 2) (fs := [(2, 1), (44728769, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_192⟩) rfl rfl

private lemma hp_206 : Nat.Prime 94941257 :=
  lucas_cert (a := 3) (fs := [(2, 3), (11867657, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_163⟩) rfl rfl

private lemma hp_207 : Nat.Prime 97984687 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (67, 1), (71, 1), (3433, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_208 : Nat.Prime 112162049 :=
  lucas_cert (a := 3) (fs := [(2, 8), (438133, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_25⟩) rfl rfl

private lemma hp_209 : Nat.Prime 114234119 :=
  lucas_cert (a := 19) (fs := [(2, 1), (17, 1), (19, 2), (41, 1), (227, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_210 : Nat.Prime 120270149 :=
  lucas_cert (a := 2) (fs := [(2, 2), (30067537, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_184⟩) rfl rfl

private lemma hp_211 : Nat.Prime 128794049 :=
  lucas_cert (a := 3) (fs := [(2, 6), (2012407, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_78⟩) rfl rfl

private lemma hp_212 : Nat.Prime 129455107 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (11, 1), (1961441, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_76⟩) rfl rfl

private lemma hp_213 : Nat.Prime 133755299 :=
  lucas_cert (a := 2) (fs := [(2, 1), (66877649, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_200⟩) rfl rfl

private lemma hp_214 : Nat.Prime 133959607 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (11, 1), (197, 1), (10303, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_215 : Nat.Prime 142531199 :=
  lucas_cert (a := 13) (fs := [(2, 1), (19, 1), (509, 1), (7369, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_216 : Nat.Prime 142634057 :=
  lucas_cert (a := 3) (fs := [(2, 3), (17829257, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_170⟩) rfl rfl

private lemma hp_217 : Nat.Prime 152947979 :=
  lucas_cert (a := 2) (fs := [(2, 1), (76473989, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_202⟩) rfl rfl

private lemma hp_218 : Nat.Prime 158630399 :=
  lucas_cert (a := 7) (fs := [(2, 1), (101, 1), (785299, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_39⟩) rfl rfl

private lemma hp_219 : Nat.Prime 163026161 :=
  lucas_cert (a := 3) (fs := [(2, 4), (5, 1), (11, 1), (61, 1), (3037, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_220 : Nat.Prime 166859999 :=
  lucas_cert (a := 11) (fs := [(2, 1), (17, 1), (4907647, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_122⟩) rfl rfl

private lemma hp_221 : Nat.Prime 167420137 :=
  lucas_cert (a := 7) (fs := [(2, 3), (3, 1), (13, 1), (67, 1), (8009, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_222 : Nat.Prime 171205649 :=
  lucas_cert (a := 3) (fs := [(2, 4), (10700353, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_162⟩) rfl rfl

private lemma hp_223 : Nat.Prime 173618833 :=
  lucas_cert (a := 5) (fs := [(2, 4), (3, 1), (3617059, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_102⟩) rfl rfl

private lemma hp_224 : Nat.Prime 179366399 :=
  lucas_cert (a := 7) (fs := [(2, 1), (4451, 1), (20149, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_225 : Nat.Prime 188045549 :=
  lucas_cert (a := 2) (fs := [(2, 2), (47011387, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_193⟩) rfl rfl

private lemma hp_226 : Nat.Prime 202305599 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (9195709, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_151⟩) rfl rfl

private lemma hp_227 : Nat.Prime 220477949 :=
  lucas_cert (a := 2) (fs := [(2, 2), (55119487, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_197⟩) rfl rfl

private lemma hp_228 : Nat.Prime 224629453 :=
  lucas_cert (a := 5) (fs := [(2, 2), (3, 2), (6239707, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_133⟩) rfl rfl

private lemma hp_229 : Nat.Prime 228468239 :=
  lucas_cert (a := 17) (fs := [(2, 1), (114234119, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_209⟩) rfl rfl

private lemma hp_230 : Nat.Prime 229117169 :=
  lucas_cert (a := 6) (fs := [(2, 4), (7, 1), (23, 1), (29, 1), (3067, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_231 : Nat.Prime 244157759 :=
  lucas_cert (a := 29) (fs := [(2, 1), (13, 1), (9390683, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_153⟩) rfl rfl

private lemma hp_232 : Nat.Prime 255959999 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 1), (18282857, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_172⟩) rfl rfl

private lemma hp_233 : Nat.Prime 267510599 :=
  lucas_cert (a := 11) (fs := [(2, 1), (133755299, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_213⟩) rfl rfl

private lemma hp_234 : Nat.Prime 285062399 :=
  lucas_cert (a := 13) (fs := [(2, 1), (142531199, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_215⟩) rfl rfl

private lemma hp_235 : Nat.Prime 287558701 :=
  lucas_cert (a := 17) (fs := [(2, 2), (3, 1), (5, 2), (11, 1), (13, 1), (6703, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_236 : Nat.Prime 292452929 :=
  lucas_cert (a := 3) (fs := [(2, 6), (4569577, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_117⟩) rfl rfl

private lemma hp_237 : Nat.Prime 293783489 :=
  lucas_cert (a := 3) (fs := [(2, 6), (4590367, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_118⟩) rfl rfl

private lemma hp_238 : Nat.Prime 317260799 :=
  lucas_cert (a := 7) (fs := [(2, 1), (158630399, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_218⟩) rfl rfl

private lemma hp_239 : Nat.Prime 317697187 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (52949531, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_195⟩) rfl rfl

private lemma hp_240 : Nat.Prime 320269949 :=
  lucas_cert (a := 2) (fs := [(2, 2), (80067487, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_203⟩) rfl rfl

private lemma hp_241 : Nat.Prime 325271953 :=
  lucas_cert (a := 5) (fs := [(2, 4), (3, 2), (43, 1), (131, 1), (401, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_242 : Nat.Prime 333719999 :=
  lucas_cert (a := 7) (fs := [(2, 1), (166859999, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_220⟩) rfl rfl

private lemma hp_243 : Nat.Prime 346679999 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 2), (3537551, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_101⟩) rfl rfl

private lemma hp_244 : Nat.Prime 358732799 :=
  lucas_cert (a := 17) (fs := [(2, 1), (179366399, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_224⟩) rfl rfl

private lemma hp_245 : Nat.Prime 365969707 :=
  lucas_cert (a := 3) (fs := [(2, 1), (3, 1), (239, 1), (255209, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_14⟩) rfl rfl

private lemma hp_246 : Nat.Prime 375328799 :=
  lucas_cert (a := 17) (fs := [(2, 1), (13, 1), (14435723, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_165⟩) rfl rfl

private lemma hp_247 : Nat.Prime 391938749 :=
  lucas_cert (a := 2) (fs := [(2, 2), (97984687, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_207⟩) rfl rfl

private lemma hp_248 : Nat.Prime 399787387 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (3449, 1), (19319, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_249 : Nat.Prime 401643119 :=
  lucas_cert (a := 11) (fs := [(2, 1), (107, 1), (131, 1), (14327, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_250 : Nat.Prime 443074381 :=
  lucas_cert (a := 10) (fs := [(2, 2), (3, 1), (5, 1), (7, 1), (167, 1), (6317, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_251 : Nat.Prime 449290799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (20422309, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_176⟩) rfl rfl

private lemma hp_252 : Nat.Prime 458234339 :=
  lucas_cert (a := 2) (fs := [(2, 1), (229117169, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_230⟩) rfl rfl

private lemma hp_253 : Nat.Prime 476125649 :=
  lucas_cert (a := 3) (fs := [(2, 4), (29757853, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_181⟩) rfl rfl

private lemma hp_254 : Nat.Prime 535021199 :=
  lucas_cert (a := 11) (fs := [(2, 1), (267510599, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_233⟩) rfl rfl

private lemma hp_255 : Nat.Prime 582059519 :=
  lucas_cert (a := 13) (fs := [(2, 1), (79, 1), (3683921, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_103⟩) rfl rfl

private lemma hp_256 : Nat.Prime 669680549 :=
  lucas_cert (a := 2) (fs := [(2, 2), (167420137, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_221⟩) rfl rfl

private lemma hp_257 : Nat.Prime 808139951 :=
  lucas_cert (a := 11) (fs := [(2, 1), (5, 2), (16162799, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_169⟩) rfl rfl

private lemma hp_258 : Nat.Prime 812145599 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (36915709, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_185⟩) rfl rfl

private lemma hp_259 : Nat.Prime 860219999 :=
  lucas_cert (a := 7) (fs := [(2, 1), (11, 1), (53, 1), (737753, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_35⟩) rfl rfl

private lemma hp_260 : Nat.Prime 889283441 :=
  lucas_cert (a := 3) (fs := [(2, 4), (5, 1), (41, 1), (137, 1), (1979, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_261 : Nat.Prime 929008079 :=
  lucas_cert (a := 19) (fs := [(2, 1), (17, 1), (19, 1), (1438093, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_64⟩) rfl rfl

private lemma hp_262 : Nat.Prime 1089292049 :=
  lucas_cert (a := 3) (fs := [(2, 4), (13, 1), (5236981, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_125⟩) rfl rfl

private lemma hp_263 : Nat.Prime 1127790907 :=
  lucas_cert (a := 2) (fs := [(2, 1), (3, 1), (11, 3), (141221, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_4⟩) rfl rfl

private lemma hp_264 : Nat.Prime 1133905177 :=
  lucas_cert (a := 10) (fs := [(2, 3), (3, 3), (1549, 1), (3389, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩) rfl rfl

private lemma hp_265 : Nat.Prime 1164119039 :=
  lucas_cert (a := 13) (fs := [(2, 1), (582059519, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_255⟩) rfl rfl

private lemma hp_266 : Nat.Prime 1222179839 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (55553629, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_198⟩) rfl rfl

private lemma hp_267 : Nat.Prime 1264757759 :=
  lucas_cert (a := 13) (fs := [(2, 1), (11, 1), (57488989, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_199⟩) rfl rfl

private lemma hp_268 : Nat.Prime 1270788749 :=
  lucas_cert (a := 2) (fs := [(2, 2), (317697187, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_239⟩) rfl rfl

private lemma hp_269 : Nat.Prime 1281391649 :=
  lucas_cert (a := 3) (fs := [(2, 5), (40043489, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_188⟩) rfl rfl

private lemma hp_270 : Nat.Prime 1329177599 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 1), (94941257, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_206⟩) rfl rfl

private lemma hp_271 : Nat.Prime 1610235703 :=
  lucas_cert (a := 5) (fs := [(2, 1), (3, 2), (89457539, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_205⟩) rfl rfl

private lemma hp_272 : Nat.Prime 1720439999 :=
  lucas_cert (a := 11) (fs := [(2, 1), (860219999, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_259⟩) rfl rfl

private lemma hp_273 : Nat.Prime 1725352207 :=
  lucas_cert (a := 6) (fs := [(2, 1), (3, 1), (287558701, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_235⟩) rfl rfl

private lemma hp_274 : Nat.Prime 1763325703 :=
  lucas_cert (a := 21) (fs := [(2, 1), (3, 2), (251, 1), (390289, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_19⟩) rfl rfl

private lemma hp_275 : Nat.Prime 1819538437 :=
  lucas_cert (a := 5) (fs := [(2, 2), (3, 1), (691, 1), (219433, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_12⟩) rfl rfl

private lemma hp_276 : Nat.Prime 1927759679 :=
  lucas_cert (a := 17) (fs := [(2, 1), (13, 2), (5703431, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_131⟩) rfl rfl

private lemma hp_277 : Nat.Prime 1996876799 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 1), (142634057, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_216⟩) rfl rfl

private lemma hp_278 : Nat.Prime 2019919151 :=
  lucas_cert (a := 17) (fs := [(2, 1), (5, 2), (40398383, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_189⟩) rfl rfl

private lemma hp_279 : Nat.Prime 3201992639 :=
  lucas_cert (a := 17) (fs := [(2, 1), (13, 2), (9473351, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_154⟩) rfl rfl

private lemma hp_280 : Nat.Prime 3282221249 :=
  lucas_cert (a := 3) (fs := [(2, 6), (51284707, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_194⟩) rfl rfl

private lemma hp_281 : Nat.Prime 3594071249 :=
  lucas_cert (a := 3) (fs := [(2, 4), (224629453, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_228⟩) rfl rfl

private lemma hp_282 : Nat.Prime 4343613119 :=
  lucas_cert (a := 29) (fs := [(2, 1), (13, 1), (17, 1), (9827179, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_158⟩) rfl rfl

private lemma hp_283 : Nat.Prime 4346922857 :=
  lucas_cert (a := 3) (fs := [(2, 3), (3167, 1), (171571, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_8⟩) rfl rfl

private lemma hp_284 : Nat.Prime 5204351249 :=
  lucas_cert (a := 3) (fs := [(2, 4), (325271953, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_241⟩) rfl rfl

private lemma hp_285 : Nat.Prime 7267579199 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 2), (30031319, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_183⟩) rfl rfl

private lemma hp_286 : Nat.Prime 7278153749 :=
  lucas_cert (a := 2) (fs := [(2, 2), (1819538437, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_275⟩) rfl rfl

private lemma hp_287 : Nat.Prime 8079721649 :=
  lucas_cert (a := 3) (fs := [(2, 4), (17, 1), (29704859, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_180⟩) rfl rfl

private lemma hp_288 : Nat.Prime 8285126849 :=
  lucas_cert (a := 3) (fs := [(2, 6), (129455107, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_212⟩) rfl rfl

private lemma hp_289 : Nat.Prime 8573414849 :=
  lucas_cert (a := 3) (fs := [(2, 6), (133959607, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_214⟩) rfl rfl

private lemma hp_290 : Nat.Prime 9035230049 :=
  lucas_cert (a := 3) (fs := [(2, 5), (13, 1), (21719303, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_178⟩) rfl rfl

private lemma hp_291 : Nat.Prime 10088472239 :=
  lucas_cert (a := 23) (fs := [(2, 1), (13, 2), (29847551, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_182⟩) rfl rfl

private lemma hp_292 : Nat.Prime 11002651199 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 2), (11, 1), (10206541, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_160⟩) rfl rfl

private lemma hp_293 : Nat.Prime 14663498849 :=
  lucas_cert (a := 3) (fs := [(2, 5), (458234339, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_252⟩) rfl rfl

private lemma hp_294 : Nat.Prime 17941666049 :=
  lucas_cert (a := 3) (fs := [(2, 8), (70084633, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_201⟩) rfl rfl

private lemma hp_295 : Nat.Prime 21791419649 :=
  lucas_cert (a := 3) (fs := [(2, 8), (85122733, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_204⟩) rfl rfl

private lemma hp_296 : Nat.Prime 23422061249 :=
  lucas_cert (a := 3) (fs := [(2, 6), (365969707, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_245⟩) rfl rfl

private lemma hp_297 : Nat.Prime 25763771249 :=
  lucas_cert (a := 3) (fs := [(2, 4), (1610235703, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_271⟩) rfl rfl

private lemma hp_298 : Nat.Prime 28213211249 :=
  lucas_cert (a := 3) (fs := [(2, 4), (1763325703, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_274⟩) rfl rfl

private lemma hp_299 : Nat.Prime 41601850289 :=
  lucas_cert (a := 3) (fs := [(2, 4), (17, 1), (152947979, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_217⟩) rfl rfl

private lemma hp_300 : Nat.Prime 44446421249 :=
  lucas_cert (a := 3) (fs := [(2, 8), (173618833, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_223⟩) rfl rfl

private lemma hp_301 : Nat.Prime 48648826799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 1), (13, 1), (17, 1), (10005929, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hp_159⟩) rfl rfl

private lemma hp_302 : Nat.Prime 59037612479 :=
  lucas_cert (a := 31) (fs := [(2, 1), (13, 1), (17, 1), (19, 1), (7029961, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hp_139⟩) rfl rfl

private lemma hp_303 : Nat.Prime 60856919999 :=
  lucas_cert (a := 13) (fs := [(2, 1), (7, 1), (4346922857, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_283⟩) rfl rfl

private lemma hp_304 : Nat.Prime 61567257599 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 1), (11, 1), (399787387, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_248⟩) rfl rfl

private lemma hp_305 : Nat.Prime 72178618049 :=
  lucas_cert (a := 3) (fs := [(2, 6), (1127790907, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_263⟩) rfl rfl

private lemma hp_306 : Nat.Prime 85502450879 :=
  lucas_cert (a := 37) (fs := [(2, 1), (13, 2), (17, 1), (14880343, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, by norm_num, hp_166⟩) rfl rfl

private lemma hp_307 : Nat.Prime 92159471249 :=
  lucas_cert (a := 3) (fs := [(2, 4), (13, 1), (443074381, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_250⟩) rfl rfl

private lemma hp_308 : Nat.Prime 97197634799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (11, 2), (401643119, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_249⟩) rfl rfl

private lemma hp_309 : Nat.Prime 110422541249 :=
  lucas_cert (a := 3) (fs := [(2, 6), (1725352207, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_273⟩) rfl rfl

private lemma hp_310 : Nat.Prime 197952076799 :=
  lucas_cert (a := 11) (fs := [(2, 1), (7, 2), (2019919151, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_278⟩) rfl rfl

private lemma hp_311 : Nat.Prime 967540383809 :=
  lucas_cert (a := 3) (fs := [(2, 6), (17, 1), (889283441, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_260⟩) rfl rfl

private lemma hp_312 : Nat.Prime 1161118901249 :=
  lucas_cert (a := 3) (fs := [(2, 10), (1133905177, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, hp_264⟩) rfl rfl

private lemma hp_313 : Nat.Prime 190153714190399 :=
  lucas_cert (a := 7) (fs := [(2, 1), (7, 6), (808139951, 1)]) (by norm_num) (by norm_num) (by norm_num) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨by norm_num, by norm_num, hp_257⟩) rfl rfl

private lemma batch_0 (k : Fin 30) :
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = 202 + 2 * k.val := by
  fin_cases k
  · refine ⟨2825551, hp_91, ?_⟩; rw [show (2825551 - 1 : ℕ) = 2825550 by norm_num, show (2825551 + 1 : ℕ) = 2825552 by norm_num]; rw [show (2825550 : ℕ) = 2 ^ 1 * 1412775 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1412775 : ℕ) = 3 ^ 3 * 52325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (52325 : ℕ) = 5 ^ 2 * 2093 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2093 : ℕ) = 7 ^ 1 * 299 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (299 : ℕ) = 13 ^ 1 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2825552 : ℕ) = 2 ^ 4 * 176597 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (176597 : ℕ) = 176597 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_9 (by norm_num), tau_one]; norm_num
  · refine ⟨1297297, hp_58, ?_⟩; rw [show (1297297 - 1 : ℕ) = 1297296 by norm_num, show (1297297 + 1 : ℕ) = 1297298 by norm_num]; rw [show (1297296 : ℕ) = 2 ^ 4 * 81081 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (81081 : ℕ) = 3 ^ 4 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1297298 : ℕ) = 2 ^ 1 * 648649 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (648649 : ℕ) = 648649 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_30 (by norm_num), tau_one]; norm_num
  · refine ⟨1315441, hp_59, ?_⟩; rw [show (1315441 - 1 : ℕ) = 1315440 by norm_num, show (1315441 + 1 : ℕ) = 1315442 by norm_num]; rw [show (1315440 : ℕ) = 2 ^ 4 * 82215 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (82215 : ℕ) = 3 ^ 4 * 1015 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1015 : ℕ) = 5 ^ 1 * 203 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (203 : ℕ) = 7 ^ 1 * 29 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29 : ℕ) = 29 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1315442 : ℕ) = 2 ^ 1 * 657721 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (657721 : ℕ) = 811 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨415801, hp_23, ?_⟩; rw [show (415801 - 1 : ℕ) = 415800 by norm_num, show (415801 + 1 : ℕ) = 415802 by norm_num]; rw [show (415800 : ℕ) = 2 ^ 3 * 51975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51975 : ℕ) = 3 ^ 3 * 1925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1925 : ℕ) = 5 ^ 2 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (415802 : ℕ) = 2 ^ 1 * 207901 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (207901 : ℕ) = 29 ^ 1 * 7169 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7169 : ℕ) = 67 ^ 1 * 107 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (107 : ℕ) = 107 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1707551, hp_71, ?_⟩; rw [show (1707551 - 1 : ℕ) = 1707550 by norm_num, show (1707551 + 1 : ℕ) = 1707552 by norm_num]; rw [show (1707550 : ℕ) = 2 ^ 1 * 853775 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (853775 : ℕ) = 5 ^ 2 * 34151 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (34151 : ℕ) = 13 ^ 1 * 2627 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2627 : ℕ) = 37 ^ 1 * 71 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (71 : ℕ) = 71 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1707552 : ℕ) = 2 ^ 5 * 53361 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (53361 : ℕ) = 3 ^ 2 * 5929 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5929 : ℕ) = 7 ^ 2 * 121 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121 : ℕ) = 11 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1069199, hp_51, ?_⟩; rw [show (1069199 - 1 : ℕ) = 1069198 by norm_num, show (1069199 + 1 : ℕ) = 1069200 by norm_num]; rw [show (1069198 : ℕ) = 2 ^ 1 * 534599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (534599 : ℕ) = 13 ^ 1 * 41123 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (41123 : ℕ) = 17 ^ 1 * 2419 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2419 : ℕ) = 41 ^ 1 * 59 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (59 : ℕ) = 59 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1069200 : ℕ) = 2 ^ 4 * 66825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (66825 : ℕ) = 3 ^ 5 * 275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (275 : ℕ) = 5 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨907199, hp_45, ?_⟩; rw [show (907199 - 1 : ℕ) = 907198 by norm_num, show (907199 + 1 : ℕ) = 907200 by norm_num]; rw [show (907198 : ℕ) = 2 ^ 1 * 453599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (453599 : ℕ) = 453599 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_26 (by norm_num), tau_one]; rw [show (907200 : ℕ) = 2 ^ 6 * 14175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14175 : ℕ) = 3 ^ 4 * 175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (175 : ℕ) = 5 ^ 2 * 7 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7 : ℕ) = 7 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1354321, hp_61, ?_⟩; rw [show (1354321 - 1 : ℕ) = 1354320 by norm_num, show (1354321 + 1 : ℕ) = 1354322 by norm_num]; rw [show (1354320 : ℕ) = 2 ^ 4 * 84645 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (84645 : ℕ) = 3 ^ 4 * 1045 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1045 : ℕ) = 5 ^ 1 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1354322 : ℕ) = 2 ^ 1 * 677161 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (677161 : ℕ) = 17 ^ 1 * 39833 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (39833 : ℕ) = 61 ^ 1 * 653 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (653 : ℕ) = 653 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1425601, hp_63, ?_⟩; rw [show (1425601 - 1 : ℕ) = 1425600 by norm_num, show (1425601 + 1 : ℕ) = 1425602 by norm_num]; rw [show (1425600 : ℕ) = 2 ^ 6 * 22275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (22275 : ℕ) = 3 ^ 4 * 275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (275 : ℕ) = 5 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1425602 : ℕ) = 2 ^ 1 * 712801 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (712801 : ℕ) = 89 ^ 1 * 8009 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8009 : ℕ) = 8009 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨957601, hp_48, ?_⟩; rw [show (957601 - 1 : ℕ) = 957600 by norm_num, show (957601 + 1 : ℕ) = 957602 by norm_num]; rw [show (957600 : ℕ) = 2 ^ 5 * 29925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29925 : ℕ) = 3 ^ 2 * 3325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3325 : ℕ) = 5 ^ 2 * 133 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (133 : ℕ) = 7 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (957602 : ℕ) = 2 ^ 1 * 478801 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (478801 : ℕ) = 478801 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_27 (by norm_num), tau_one]; norm_num
  · refine ⟨2995199, hp_94, ?_⟩; rw [show (2995199 - 1 : ℕ) = 2995198 by norm_num, show (2995199 + 1 : ℕ) = 2995200 by norm_num]; rw [show (2995198 : ℕ) = 2 ^ 1 * 1497599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1497599 : ℕ) = 19 ^ 1 * 78821 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (78821 : ℕ) = 23 ^ 2 * 149 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (149 : ℕ) = 149 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2995200 : ℕ) = 2 ^ 10 * 2925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2925 : ℕ) = 3 ^ 2 * 325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (325 : ℕ) = 5 ^ 2 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨957599, hp_47, ?_⟩; rw [show (957599 - 1 : ℕ) = 957598 by norm_num, show (957599 + 1 : ℕ) = 957600 by norm_num]; rw [show (957598 : ℕ) = 2 ^ 1 * 478799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (478799 : ℕ) = 521 ^ 1 * 919 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (919 : ℕ) = 919 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (957600 : ℕ) = 2 ^ 5 * 29925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29925 : ℕ) = 3 ^ 2 * 3325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3325 : ℕ) = 5 ^ 2 * 133 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (133 : ℕ) = 7 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1684801, hp_69, ?_⟩; rw [show (1684801 - 1 : ℕ) = 1684800 by norm_num, show (1684801 + 1 : ℕ) = 1684802 by norm_num]; rw [show (1684800 : ℕ) = 2 ^ 6 * 26325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (26325 : ℕ) = 3 ^ 4 * 325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (325 : ℕ) = 5 ^ 2 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1684802 : ℕ) = 2 ^ 1 * 842401 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (842401 : ℕ) = 7 ^ 1 * 120343 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (120343 : ℕ) = 17 ^ 1 * 7079 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7079 : ℕ) = 7079 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨786241, hp_40, ?_⟩; rw [show (786241 - 1 : ℕ) = 786240 by norm_num, show (786241 + 1 : ℕ) = 786242 by norm_num]; rw [show (786240 : ℕ) = 2 ^ 6 * 12285 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (12285 : ℕ) = 3 ^ 3 * 455 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (455 : ℕ) = 5 ^ 1 * 91 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (91 : ℕ) = 7 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (786242 : ℕ) = 2 ^ 1 * 393121 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (393121 : ℕ) = 393121 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_20 (by norm_num), tau_one]; norm_num
  · refine ⟨5870591, hp_132, ?_⟩; rw [show (5870591 - 1 : ℕ) = 5870590 by norm_num, show (5870591 + 1 : ℕ) = 5870592 by norm_num]; rw [show (5870590 : ℕ) = 2 ^ 1 * 2935295 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2935295 : ℕ) = 5 ^ 1 * 587059 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (587059 : ℕ) = 11 ^ 1 * 53369 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (53369 : ℕ) = 83 ^ 1 * 643 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (643 : ℕ) = 643 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (5870592 : ℕ) = 2 ^ 10 * 5733 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5733 : ℕ) = 3 ^ 2 * 637 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (637 : ℕ) = 7 ^ 2 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨776159, hp_36, ?_⟩; rw [show (776159 - 1 : ℕ) = 776158 by norm_num, show (776159 + 1 : ℕ) = 776160 by norm_num]; rw [show (776158 : ℕ) = 2 ^ 1 * 388079 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (388079 : ℕ) = 23 ^ 1 * 16873 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16873 : ℕ) = 47 ^ 1 * 359 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (359 : ℕ) = 359 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (776160 : ℕ) = 2 ^ 5 * 24255 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (24255 : ℕ) = 3 ^ 2 * 2695 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2695 : ℕ) = 5 ^ 1 * 539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4390849, hp_113, ?_⟩; rw [show (4390849 - 1 : ℕ) = 4390848 by norm_num, show (4390849 + 1 : ℕ) = 4390850 by norm_num]; rw [show (4390848 : ℕ) = 2 ^ 6 * 68607 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (68607 : ℕ) = 3 ^ 4 * 847 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (847 : ℕ) = 7 ^ 1 * 121 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121 : ℕ) = 11 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4390850 : ℕ) = 2 ^ 1 * 2195425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2195425 : ℕ) = 5 ^ 2 * 87817 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (87817 : ℕ) = 137 ^ 1 * 641 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (641 : ℕ) = 641 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨665279, hp_33, ?_⟩; rw [show (665279 - 1 : ℕ) = 665278 by norm_num, show (665279 + 1 : ℕ) = 665280 by norm_num]; rw [show (665278 : ℕ) = 2 ^ 1 * 332639 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (332639 : ℕ) = 17 ^ 2 * 1151 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1151 : ℕ) = 1151 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (665280 : ℕ) = 2 ^ 6 * 10395 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10395 : ℕ) = 3 ^ 3 * 385 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (385 : ℕ) = 5 ^ 1 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨292452929, hp_236, ?_⟩; rw [show (292452929 - 1 : ℕ) = 292452928 by norm_num, show (292452929 + 1 : ℕ) = 292452930 by norm_num]; rw [show (292452928 : ℕ) = 2 ^ 6 * 4569577 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4569577 : ℕ) = 4569577 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_117 (by norm_num), tau_one]; rw [show (292452930 : ℕ) = 2 ^ 1 * 146226465 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (146226465 : ℕ) = 3 ^ 6 * 200585 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (200585 : ℕ) = 5 ^ 1 * 40117 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (40117 : ℕ) = 7 ^ 1 * 5731 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5731 : ℕ) = 11 ^ 1 * 521 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (521 : ℕ) = 521 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1391041, hp_62, ?_⟩; rw [show (1391041 - 1 : ℕ) = 1391040 by norm_num, show (1391041 + 1 : ℕ) = 1391042 by norm_num]; rw [show (1391040 : ℕ) = 2 ^ 6 * 21735 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (21735 : ℕ) = 3 ^ 3 * 805 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (805 : ℕ) = 5 ^ 1 * 161 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (161 : ℕ) = 7 ^ 1 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1391042 : ℕ) = 2 ^ 1 * 695521 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (695521 : ℕ) = 17 ^ 1 * 40913 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (40913 : ℕ) = 163 ^ 1 * 251 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (251 : ℕ) = 251 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4318271, hp_111, ?_⟩; rw [show (4318271 - 1 : ℕ) = 4318270 by norm_num, show (4318271 + 1 : ℕ) = 4318272 by norm_num]; rw [show (4318270 : ℕ) = 2 ^ 1 * 2159135 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2159135 : ℕ) = 5 ^ 1 * 431827 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (431827 : ℕ) = 11 ^ 1 * 39257 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (39257 : ℕ) = 37 ^ 1 * 1061 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1061 : ℕ) = 1061 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4318272 : ℕ) = 2 ^ 6 * 67473 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (67473 : ℕ) = 3 ^ 4 * 833 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (833 : ℕ) = 7 ^ 2 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨831599, hp_44, ?_⟩; rw [show (831599 - 1 : ℕ) = 831598 by norm_num, show (831599 + 1 : ℕ) = 831600 by norm_num]; rw [show (831598 : ℕ) = 2 ^ 1 * 415799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (415799 : ℕ) = 415799 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_22 (by norm_num), tau_one]; rw [show (831600 : ℕ) = 2 ^ 4 * 51975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51975 : ℕ) = 3 ^ 3 * 1925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1925 : ℕ) = 5 ^ 2 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨982801, hp_50, ?_⟩; rw [show (982801 - 1 : ℕ) = 982800 by norm_num, show (982801 + 1 : ℕ) = 982802 by norm_num]; rw [show (982800 : ℕ) = 2 ^ 4 * 61425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (61425 : ℕ) = 3 ^ 3 * 2275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2275 : ℕ) = 5 ^ 2 * 91 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (91 : ℕ) = 7 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (982802 : ℕ) = 2 ^ 1 * 491401 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (491401 : ℕ) = 701 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨942479, hp_46, ?_⟩; rw [show (942479 - 1 : ℕ) = 942478 by norm_num, show (942479 + 1 : ℕ) = 942480 by norm_num]; rw [show (942478 : ℕ) = 2 ^ 1 * 471239 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (471239 : ℕ) = 397 ^ 1 * 1187 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1187 : ℕ) = 1187 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (942480 : ℕ) = 2 ^ 4 * 58905 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (58905 : ℕ) = 3 ^ 2 * 6545 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6545 : ℕ) = 5 ^ 1 * 1309 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1309 : ℕ) = 7 ^ 1 * 187 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (187 : ℕ) = 11 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨7002449, hp_138, ?_⟩; rw [show (7002449 - 1 : ℕ) = 7002448 by norm_num, show (7002449 + 1 : ℕ) = 7002450 by norm_num]; rw [show (7002448 : ℕ) = 2 ^ 4 * 437653 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (437653 : ℕ) = 437653 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_24 (by norm_num), tau_one]; rw [show (7002450 : ℕ) = 2 ^ 1 * 3501225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3501225 : ℕ) = 3 ^ 4 * 43225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (43225 : ℕ) = 5 ^ 2 * 1729 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1729 : ℕ) = 7 ^ 1 * 247 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (247 : ℕ) = 13 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3390661, hp_99, ?_⟩; rw [show (3390661 - 1 : ℕ) = 3390660 by norm_num, show (3390661 + 1 : ℕ) = 3390662 by norm_num]; rw [show (3390660 : ℕ) = 2 ^ 2 * 847665 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (847665 : ℕ) = 3 ^ 4 * 10465 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10465 : ℕ) = 5 ^ 1 * 2093 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2093 : ℕ) = 7 ^ 1 * 299 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (299 : ℕ) = 13 ^ 1 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3390662 : ℕ) = 2 ^ 1 * 1695331 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1695331 : ℕ) = 11 ^ 2 * 14011 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14011 : ℕ) = 14011 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨8910001, hp_148, ?_⟩; rw [show (8910001 - 1 : ℕ) = 8910000 by norm_num, show (8910001 + 1 : ℕ) = 8910002 by norm_num]; rw [show (8910000 : ℕ) = 2 ^ 4 * 556875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (556875 : ℕ) = 3 ^ 4 * 6875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6875 : ℕ) = 5 ^ 4 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (8910002 : ℕ) = 2 ^ 1 * 4455001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4455001 : ℕ) = 4455001 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_114 (by norm_num), tau_one]; norm_num
  · refine ⟨1285199, hp_57, ?_⟩; rw [show (1285199 - 1 : ℕ) = 1285198 by norm_num, show (1285199 + 1 : ℕ) = 1285200 by norm_num]; rw [show (1285198 : ℕ) = 2 ^ 1 * 642599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (642599 : ℕ) = 19 ^ 1 * 33821 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (33821 : ℕ) = 31 ^ 1 * 1091 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1091 : ℕ) = 1091 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1285200 : ℕ) = 2 ^ 4 * 80325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (80325 : ℕ) = 3 ^ 3 * 2975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2975 : ℕ) = 5 ^ 2 * 119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (119 : ℕ) = 7 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨5451601, hp_129, ?_⟩; rw [show (5451601 - 1 : ℕ) = 5451600 by norm_num, show (5451601 + 1 : ℕ) = 5451602 by norm_num]; rw [show (5451600 : ℕ) = 2 ^ 4 * 340725 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (340725 : ℕ) = 3 ^ 1 * 113575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (113575 : ℕ) = 5 ^ 2 * 4543 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4543 : ℕ) = 7 ^ 1 * 649 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (649 : ℕ) = 11 ^ 1 * 59 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (59 : ℕ) = 59 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (5451602 : ℕ) = 2 ^ 1 * 2725801 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2725801 : ℕ) = 13 ^ 2 * 16129 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16129 : ℕ) = 127 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1081079, hp_52, ?_⟩; rw [show (1081079 - 1 : ℕ) = 1081078 by norm_num, show (1081079 + 1 : ℕ) = 1081080 by norm_num]; rw [show (1081078 : ℕ) = 2 ^ 1 * 540539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (540539 : ℕ) = 540539 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_28 (by norm_num), tau_one]; rw [show (1081080 : ℕ) = 2 ^ 3 * 135135 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (135135 : ℕ) = 3 ^ 3 * 5005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5005 : ℕ) = 5 ^ 1 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num

private lemma batch_1 (k : Fin 30) :
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = 262 + 2 * k.val := by
  fin_cases k
  · refine ⟨4594589, hp_119, ?_⟩; rw [show (4594589 - 1 : ℕ) = 4594588 by norm_num, show (4594589 + 1 : ℕ) = 4594590 by norm_num]; rw [show (4594588 : ℕ) = 2 ^ 2 * 1148647 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1148647 : ℕ) = 1148647 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_54 (by norm_num), tau_one]; rw [show (4594590 : ℕ) = 2 ^ 1 * 2297295 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2297295 : ℕ) = 3 ^ 3 * 85085 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (85085 : ℕ) = 5 ^ 1 * 17017 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17017 : ℕ) = 7 ^ 1 * 2431 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2431 : ℕ) = 11 ^ 1 * 221 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (221 : ℕ) = 13 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1670761, hp_68, ?_⟩; rw [show (1670761 - 1 : ℕ) = 1670760 by norm_num, show (1670761 + 1 : ℕ) = 1670762 by norm_num]; rw [show (1670760 : ℕ) = 2 ^ 3 * 208845 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (208845 : ℕ) = 3 ^ 3 * 7735 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7735 : ℕ) = 5 ^ 1 * 1547 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1547 : ℕ) = 7 ^ 1 * 221 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (221 : ℕ) = 13 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1670762 : ℕ) = 2 ^ 1 * 835381 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (835381 : ℕ) = 59 ^ 1 * 14159 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14159 : ℕ) = 14159 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨9759361, hp_157, ?_⟩; rw [show (9759361 - 1 : ℕ) = 9759360 by norm_num, show (9759361 + 1 : ℕ) = 9759362 by norm_num]; rw [show (9759360 : ℕ) = 2 ^ 7 * 76245 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (76245 : ℕ) = 3 ^ 1 * 25415 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (25415 : ℕ) = 5 ^ 1 * 5083 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5083 : ℕ) = 13 ^ 1 * 391 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (391 : ℕ) = 17 ^ 1 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (9759362 : ℕ) = 2 ^ 1 * 4879681 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4879681 : ℕ) = 47 ^ 4 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3245761, hp_97, ?_⟩; rw [show (3245761 - 1 : ℕ) = 3245760 by norm_num, show (3245761 + 1 : ℕ) = 3245762 by norm_num]; rw [show (3245760 : ℕ) = 2 ^ 6 * 50715 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (50715 : ℕ) = 3 ^ 2 * 5635 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5635 : ℕ) = 5 ^ 1 * 1127 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1127 : ℕ) = 7 ^ 2 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3245762 : ℕ) = 2 ^ 1 * 1622881 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1622881 : ℕ) = 13 ^ 1 * 124837 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (124837 : ℕ) = 31 ^ 1 * 4027 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4027 : ℕ) = 4027 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨293783489, hp_237, ?_⟩; rw [show (293783489 - 1 : ℕ) = 293783488 by norm_num, show (293783489 + 1 : ℕ) = 293783490 by norm_num]; rw [show (293783488 : ℕ) = 2 ^ 6 * 4590367 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4590367 : ℕ) = 4590367 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_118 (by norm_num), tau_one]; rw [show (293783490 : ℕ) = 2 ^ 1 * 146891745 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (146891745 : ℕ) = 3 ^ 3 * 5440435 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5440435 : ℕ) = 5 ^ 1 * 1088087 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1088087 : ℕ) = 7 ^ 1 * 155441 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (155441 : ℕ) = 11 ^ 1 * 14131 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14131 : ℕ) = 13 ^ 1 * 1087 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1087 : ℕ) = 1087 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨2056319, hp_79, ?_⟩; rw [show (2056319 - 1 : ℕ) = 2056318 by norm_num, show (2056319 + 1 : ℕ) = 2056320 by norm_num]; rw [show (2056318 : ℕ) = 2 ^ 1 * 1028159 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1028159 : ℕ) = 11 ^ 1 * 93469 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (93469 : ℕ) = 151 ^ 1 * 619 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (619 : ℕ) = 619 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2056320 : ℕ) = 2 ^ 7 * 16065 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16065 : ℕ) = 3 ^ 3 * 595 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (595 : ℕ) = 5 ^ 1 * 119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (119 : ℕ) = 7 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1940401, hp_75, ?_⟩; rw [show (1940401 - 1 : ℕ) = 1940400 by norm_num, show (1940401 + 1 : ℕ) = 1940402 by norm_num]; rw [show (1940400 : ℕ) = 2 ^ 4 * 121275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121275 : ℕ) = 3 ^ 2 * 13475 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13475 : ℕ) = 5 ^ 2 * 539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1940402 : ℕ) = 2 ^ 1 * 970201 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (970201 : ℕ) = 970201 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_49 (by norm_num), tau_one]; norm_num
  · refine ⟨1713601, hp_72, ?_⟩; rw [show (1713601 - 1 : ℕ) = 1713600 by norm_num, show (1713601 + 1 : ℕ) = 1713602 by norm_num]; rw [show (1713600 : ℕ) = 2 ^ 6 * 26775 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (26775 : ℕ) = 3 ^ 2 * 2975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2975 : ℕ) = 5 ^ 2 * 119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (119 : ℕ) = 7 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1713602 : ℕ) = 2 ^ 1 * 856801 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (856801 : ℕ) = 11 ^ 2 * 7081 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7081 : ℕ) = 73 ^ 1 * 97 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (97 : ℕ) = 97 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1940399, hp_74, ?_⟩; rw [show (1940399 - 1 : ℕ) = 1940398 by norm_num, show (1940399 + 1 : ℕ) = 1940400 by norm_num]; rw [show (1940398 : ℕ) = 2 ^ 1 * 970199 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (970199 : ℕ) = 79 ^ 1 * 12281 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (12281 : ℕ) = 12281 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1940400 : ℕ) = 2 ^ 4 * 121275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121275 : ℕ) = 3 ^ 2 * 13475 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13475 : ℕ) = 5 ^ 2 * 539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨5483521, hp_130, ?_⟩; rw [show (5483521 - 1 : ℕ) = 5483520 by norm_num, show (5483521 + 1 : ℕ) = 5483522 by norm_num]; rw [show (5483520 : ℕ) = 2 ^ 10 * 5355 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5355 : ℕ) = 3 ^ 2 * 595 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (595 : ℕ) = 5 ^ 1 * 119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (119 : ℕ) = 7 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (5483522 : ℕ) = 2 ^ 1 * 2741761 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2741761 : ℕ) = 11 ^ 1 * 249251 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (249251 : ℕ) = 23 ^ 1 * 10837 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10837 : ℕ) = 10837 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4762801, hp_120, ?_⟩; rw [show (4762801 - 1 : ℕ) = 4762800 by norm_num, show (4762801 + 1 : ℕ) = 4762802 by norm_num]; rw [show (4762800 : ℕ) = 2 ^ 4 * 297675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (297675 : ℕ) = 3 ^ 5 * 1225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1225 : ℕ) = 5 ^ 2 * 49 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (49 : ℕ) = 7 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4762802 : ℕ) = 2 ^ 1 * 2381401 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2381401 : ℕ) = 11 ^ 2 * 19681 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19681 : ℕ) = 19681 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4092479, hp_109, ?_⟩; rw [show (4092479 - 1 : ℕ) = 4092478 by norm_num, show (4092479 + 1 : ℕ) = 4092480 by norm_num]; rw [show (4092478 : ℕ) = 2 ^ 1 * 2046239 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2046239 : ℕ) = 13 ^ 1 * 157403 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (157403 : ℕ) = 17 ^ 1 * 9259 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9259 : ℕ) = 47 ^ 1 * 197 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (197 : ℕ) = 197 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4092480 : ℕ) = 2 ^ 6 * 63945 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (63945 : ℕ) = 3 ^ 2 * 7105 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7105 : ℕ) = 5 ^ 1 * 1421 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1421 : ℕ) = 7 ^ 2 * 29 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29 : ℕ) = 29 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3049201, hp_95, ?_⟩; rw [show (3049201 - 1 : ℕ) = 3049200 by norm_num, show (3049201 + 1 : ℕ) = 3049202 by norm_num]; rw [show (3049200 : ℕ) = 2 ^ 4 * 190575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (190575 : ℕ) = 3 ^ 2 * 21175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (21175 : ℕ) = 5 ^ 2 * 847 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (847 : ℕ) = 7 ^ 1 * 121 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121 : ℕ) = 11 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3049202 : ℕ) = 2 ^ 1 * 1524601 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1524601 : ℕ) = 13 ^ 1 * 117277 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (117277 : ℕ) = 23 ^ 1 * 5099 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5099 : ℕ) = 5099 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1995841, hp_77, ?_⟩; rw [show (1995841 - 1 : ℕ) = 1995840 by norm_num, show (1995841 + 1 : ℕ) = 1995842 by norm_num]; rw [show (1995840 : ℕ) = 2 ^ 6 * 31185 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (31185 : ℕ) = 3 ^ 4 * 385 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (385 : ℕ) = 5 ^ 1 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1995842 : ℕ) = 2 ^ 1 * 997921 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (997921 : ℕ) = 31 ^ 1 * 32191 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (32191 : ℕ) = 32191 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨28213211249, hp_298, ?_⟩; rw [show (28213211249 - 1 : ℕ) = 28213211248 by norm_num, show (28213211249 + 1 : ℕ) = 28213211250 by norm_num]; rw [show (28213211248 : ℕ) = 2 ^ 4 * 1763325703 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1763325703 : ℕ) = 1763325703 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_274 (by norm_num), tau_one]; rw [show (28213211250 : ℕ) = 2 ^ 1 * 14106605625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14106605625 : ℕ) = 3 ^ 6 * 19350625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19350625 : ℕ) = 5 ^ 4 * 30961 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30961 : ℕ) = 7 ^ 1 * 4423 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4423 : ℕ) = 4423 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨2402401, hp_86, ?_⟩; rw [show (2402401 - 1 : ℕ) = 2402400 by norm_num, show (2402401 + 1 : ℕ) = 2402402 by norm_num]; rw [show (2402400 : ℕ) = 2 ^ 5 * 75075 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (75075 : ℕ) = 3 ^ 1 * 25025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (25025 : ℕ) = 5 ^ 2 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2402402 : ℕ) = 2 ^ 1 * 1201201 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1201201 : ℕ) = 1201201 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_55 (by norm_num), tau_one]; norm_num
  · refine ⟨37387349, hp_186, ?_⟩; rw [show (37387349 - 1 : ℕ) = 37387348 by norm_num, show (37387349 + 1 : ℕ) = 37387350 by norm_num]; rw [show (37387348 : ℕ) = 2 ^ 2 * 9346837 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9346837 : ℕ) = 9346837 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_152 (by norm_num), tau_one]; rw [show (37387350 : ℕ) = 2 ^ 1 * 18693675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (18693675 : ℕ) = 3 ^ 2 * 2077075 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2077075 : ℕ) = 5 ^ 2 * 83083 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (83083 : ℕ) = 7 ^ 1 * 11869 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11869 : ℕ) = 11 ^ 1 * 1079 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1079 : ℕ) = 13 ^ 1 * 83 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (83 : ℕ) = 83 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨2328479, hp_84, ?_⟩; rw [show (2328479 - 1 : ℕ) = 2328478 by norm_num, show (2328479 + 1 : ℕ) = 2328480 by norm_num]; rw [show (2328478 : ℕ) = 2 ^ 1 * 1164239 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1164239 : ℕ) = 113 ^ 1 * 10303 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10303 : ℕ) = 10303 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2328480 : ℕ) = 2 ^ 5 * 72765 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (72765 : ℕ) = 3 ^ 3 * 2695 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2695 : ℕ) = 5 ^ 1 * 539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨8164801, hp_147, ?_⟩; rw [show (8164801 - 1 : ℕ) = 8164800 by norm_num, show (8164801 + 1 : ℕ) = 8164802 by norm_num]; rw [show (8164800 : ℕ) = 2 ^ 6 * 127575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (127575 : ℕ) = 3 ^ 6 * 175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (175 : ℕ) = 5 ^ 2 * 7 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7 : ℕ) = 7 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (8164802 : ℕ) = 2 ^ 1 * 4082401 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4082401 : ℕ) = 4082401 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_107 (by norm_num), tau_one]; norm_num
  · refine ⟨2356199, hp_85, ?_⟩; rw [show (2356199 - 1 : ℕ) = 2356198 by norm_num, show (2356199 + 1 : ℕ) = 2356200 by norm_num]; rw [show (2356198 : ℕ) = 2 ^ 1 * 1178099 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1178099 : ℕ) = 13 ^ 2 * 6971 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6971 : ℕ) = 6971 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2356200 : ℕ) = 2 ^ 3 * 294525 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (294525 : ℕ) = 3 ^ 2 * 32725 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (32725 : ℕ) = 5 ^ 2 * 1309 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1309 : ℕ) = 7 ^ 1 * 187 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (187 : ℕ) = 11 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨8164799, hp_146, ?_⟩; rw [show (8164799 - 1 : ℕ) = 8164798 by norm_num, show (8164799 + 1 : ℕ) = 8164800 by norm_num]; rw [show (8164798 : ℕ) = 2 ^ 1 * 4082399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4082399 : ℕ) = 983 ^ 1 * 4153 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4153 : ℕ) = 4153 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (8164800 : ℕ) = 2 ^ 6 * 127575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (127575 : ℕ) = 3 ^ 6 * 175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (175 : ℕ) = 5 ^ 2 * 7 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7 : ℕ) = 7 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1441439, hp_65, ?_⟩; rw [show (1441439 - 1 : ℕ) = 1441438 by norm_num, show (1441439 + 1 : ℕ) = 1441440 by norm_num]; rw [show (1441438 : ℕ) = 2 ^ 1 * 720719 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (720719 : ℕ) = 31 ^ 1 * 23249 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23249 : ℕ) = 67 ^ 1 * 347 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (347 : ℕ) = 347 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (1441440 : ℕ) = 2 ^ 5 * 45045 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (45045 : ℕ) = 3 ^ 2 * 5005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5005 : ℕ) = 5 ^ 1 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨391938749, hp_247, ?_⟩; rw [show (391938749 - 1 : ℕ) = 391938748 by norm_num, show (391938749 + 1 : ℕ) = 391938750 by norm_num]; rw [show (391938748 : ℕ) = 2 ^ 2 * 97984687 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (97984687 : ℕ) = 97984687 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_207 (by norm_num), tau_one]; rw [show (391938750 : ℕ) = 2 ^ 1 * 195969375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (195969375 : ℕ) = 3 ^ 4 * 2419375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2419375 : ℕ) = 5 ^ 4 * 3871 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3871 : ℕ) = 7 ^ 2 * 79 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (79 : ℕ) = 79 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4309199, hp_110, ?_⟩; rw [show (4309199 - 1 : ℕ) = 4309198 by norm_num, show (4309199 + 1 : ℕ) = 4309200 by norm_num]; rw [show (4309198 : ℕ) = 2 ^ 1 * 2154599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2154599 : ℕ) = 137 ^ 1 * 15727 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (15727 : ℕ) = 15727 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4309200 : ℕ) = 2 ^ 4 * 269325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (269325 : ℕ) = 3 ^ 4 * 3325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3325 : ℕ) = 5 ^ 2 * 133 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (133 : ℕ) = 7 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨5204351249, hp_284, ?_⟩; rw [show (5204351249 - 1 : ℕ) = 5204351248 by norm_num, show (5204351249 + 1 : ℕ) = 5204351250 by norm_num]; rw [show (5204351248 : ℕ) = 2 ^ 4 * 325271953 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (325271953 : ℕ) = 325271953 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_241 (by norm_num), tau_one]; rw [show (5204351250 : ℕ) = 2 ^ 1 * 2602175625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2602175625 : ℕ) = 3 ^ 4 * 32125625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (32125625 : ℕ) = 5 ^ 4 * 51401 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51401 : ℕ) = 7 ^ 2 * 1049 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1049 : ℕ) = 1049 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3912481, hp_105, ?_⟩; rw [show (3912481 - 1 : ℕ) = 3912480 by norm_num, show (3912481 + 1 : ℕ) = 3912482 by norm_num]; rw [show (3912480 : ℕ) = 2 ^ 5 * 122265 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (122265 : ℕ) = 3 ^ 2 * 13585 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13585 : ℕ) = 5 ^ 1 * 2717 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2717 : ℕ) = 11 ^ 1 * 247 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (247 : ℕ) = 13 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3912482 : ℕ) = 2 ^ 1 * 1956241 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1956241 : ℕ) = 7 ^ 1 * 279463 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (279463 : ℕ) = 17 ^ 2 * 967 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (967 : ℕ) = 967 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨23422061249, hp_296, ?_⟩; rw [show (23422061249 - 1 : ℕ) = 23422061248 by norm_num, show (23422061249 + 1 : ℕ) = 23422061250 by norm_num]; rw [show (23422061248 : ℕ) = 2 ^ 6 * 365969707 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (365969707 : ℕ) = 365969707 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_245 (by norm_num), tau_one]; rw [show (23422061250 : ℕ) = 2 ^ 1 * 11711030625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11711030625 : ℕ) = 3 ^ 4 * 144580625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (144580625 : ℕ) = 5 ^ 4 * 231329 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (231329 : ℕ) = 7 ^ 2 * 4721 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4721 : ℕ) = 4721 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3492719, hp_100, ?_⟩; rw [show (3492719 - 1 : ℕ) = 3492718 by norm_num, show (3492719 + 1 : ℕ) = 3492720 by norm_num]; rw [show (3492718 : ℕ) = 2 ^ 1 * 1746359 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1746359 : ℕ) = 17 ^ 1 * 102727 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (102727 : ℕ) = 43 ^ 1 * 2389 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2389 : ℕ) = 2389 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3492720 : ℕ) = 2 ^ 4 * 218295 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (218295 : ℕ) = 3 ^ 4 * 2695 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2695 : ℕ) = 5 ^ 1 * 539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨11002651199, hp_292, ?_⟩; rw [show (11002651199 - 1 : ℕ) = 11002651198 by norm_num, show (11002651199 + 1 : ℕ) = 11002651200 by norm_num]; rw [show (11002651198 : ℕ) = 2 ^ 1 * 5501325599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5501325599 : ℕ) = 7 ^ 2 * 112271951 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (112271951 : ℕ) = 11 ^ 1 * 10206541 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10206541 : ℕ) = 10206541 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_160 (by norm_num), tau_one]; rw [show (11002651200 : ℕ) = 2 ^ 6 * 171916425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (171916425 : ℕ) = 3 ^ 6 * 235825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (235825 : ℕ) = 5 ^ 2 * 9433 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9433 : ℕ) = 9433 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3963959, hp_106, ?_⟩; rw [show (3963959 - 1 : ℕ) = 3963958 by norm_num, show (3963959 + 1 : ℕ) = 3963960 by norm_num]; rw [show (3963958 : ℕ) = 2 ^ 1 * 1981979 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1981979 : ℕ) = 17 ^ 1 * 116587 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (116587 : ℕ) = 23 ^ 1 * 5069 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5069 : ℕ) = 37 ^ 1 * 137 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (137 : ℕ) = 137 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3963960 : ℕ) = 2 ^ 3 * 495495 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (495495 : ℕ) = 3 ^ 2 * 55055 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (55055 : ℕ) = 5 ^ 1 * 11011 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11011 : ℕ) = 7 ^ 1 * 1573 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1573 : ℕ) = 11 ^ 2 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num

private lemma batch_2 (k : Fin 30) :
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = 322 + 2 * k.val := by
  fin_cases k
  · refine ⟨190153714190399, hp_313, ?_⟩; rw [show (190153714190399 - 1 : ℕ) = 190153714190398 by norm_num, show (190153714190399 + 1 : ℕ) = 190153714190400 by norm_num]; rw [show (190153714190398 : ℕ) = 2 ^ 1 * 95076857095199 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (95076857095199 : ℕ) = 7 ^ 6 * 808139951 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (808139951 : ℕ) = 808139951 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_257 (by norm_num), tau_one]; rw [show (190153714190400 : ℕ) = 2 ^ 6 * 2971151784225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2971151784225 : ℕ) = 3 ^ 6 * 4075654025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4075654025 : ℕ) = 5 ^ 2 * 163026161 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (163026161 : ℕ) = 163026161 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_219 (by norm_num), tau_one]; norm_num
  · refine ⟨3243239, hp_96, ?_⟩; rw [show (3243239 - 1 : ℕ) = 3243238 by norm_num, show (3243239 + 1 : ℕ) = 3243240 by norm_num]; rw [show (3243238 : ℕ) = 2 ^ 1 * 1621619 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1621619 : ℕ) = 1621619 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_66 (by norm_num), tau_one]; rw [show (3243240 : ℕ) = 2 ^ 3 * 405405 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (405405 : ℕ) = 3 ^ 4 * 5005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5005 : ℕ) = 5 ^ 1 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4084081, hp_108, ?_⟩; rw [show (4084081 - 1 : ℕ) = 4084080 by norm_num, show (4084081 + 1 : ℕ) = 4084082 by norm_num]; rw [show (4084080 : ℕ) = 2 ^ 4 * 255255 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (255255 : ℕ) = 3 ^ 1 * 85085 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (85085 : ℕ) = 5 ^ 1 * 17017 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17017 : ℕ) = 7 ^ 1 * 2431 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2431 : ℕ) = 11 ^ 1 * 221 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (221 : ℕ) = 13 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4084082 : ℕ) = 2 ^ 1 * 2042041 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2042041 : ℕ) = 1429 ^ 2 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨2827439, hp_92, ?_⟩; rw [show (2827439 - 1 : ℕ) = 2827438 by norm_num, show (2827439 + 1 : ℕ) = 2827440 by norm_num]; rw [show (2827438 : ℕ) = 2 ^ 1 * 1413719 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1413719 : ℕ) = 977 ^ 1 * 1447 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1447 : ℕ) = 1447 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (2827440 : ℕ) = 2 ^ 4 * 176715 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (176715 : ℕ) = 3 ^ 3 * 6545 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6545 : ℕ) = 5 ^ 1 * 1309 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1309 : ℕ) = 7 ^ 1 * 187 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (187 : ℕ) = 11 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨669680549, hp_256, ?_⟩; rw [show (669680549 - 1 : ℕ) = 669680548 by norm_num, show (669680549 + 1 : ℕ) = 669680550 by norm_num]; rw [show (669680548 : ℕ) = 2 ^ 2 * 167420137 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (167420137 : ℕ) = 167420137 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_221 (by norm_num), tau_one]; rw [show (669680550 : ℕ) = 2 ^ 1 * 334840275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (334840275 : ℕ) = 3 ^ 2 * 37204475 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (37204475 : ℕ) = 5 ^ 2 * 1488179 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1488179 : ℕ) = 7 ^ 2 * 30371 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30371 : ℕ) = 11 ^ 2 * 251 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (251 : ℕ) = 251 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨5241601, hp_126, ?_⟩; rw [show (5241601 - 1 : ℕ) = 5241600 by norm_num, show (5241601 + 1 : ℕ) = 5241602 by norm_num]; rw [show (5241600 : ℕ) = 2 ^ 8 * 20475 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (20475 : ℕ) = 3 ^ 2 * 2275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2275 : ℕ) = 5 ^ 2 * 91 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (91 : ℕ) = 7 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (5241602 : ℕ) = 2 ^ 1 * 2620801 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2620801 : ℕ) = 157 ^ 1 * 16693 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16693 : ℕ) = 16693 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨358732799, hp_244, ?_⟩; rw [show (358732799 - 1 : ℕ) = 358732798 by norm_num, show (358732799 + 1 : ℕ) = 358732800 by norm_num]; rw [show (358732798 : ℕ) = 2 ^ 1 * 179366399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (179366399 : ℕ) = 179366399 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_224 (by norm_num), tau_one]; rw [show (358732800 : ℕ) = 2 ^ 10 * 350325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (350325 : ℕ) = 3 ^ 4 * 4325 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4325 : ℕ) = 5 ^ 2 * 173 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (173 : ℕ) = 173 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4520881, hp_116, ?_⟩; rw [show (4520881 - 1 : ℕ) = 4520880 by norm_num, show (4520881 + 1 : ℕ) = 4520882 by norm_num]; rw [show (4520880 : ℕ) = 2 ^ 4 * 282555 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (282555 : ℕ) = 3 ^ 3 * 10465 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10465 : ℕ) = 5 ^ 1 * 2093 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2093 : ℕ) = 7 ^ 1 * 299 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (299 : ℕ) = 13 ^ 1 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4520882 : ℕ) = 2 ^ 1 * 2260441 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2260441 : ℕ) = 37 ^ 1 * 61093 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (61093 : ℕ) = 199 ^ 1 * 307 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (307 : ℕ) = 307 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1329177599, hp_270, ?_⟩; rw [show (1329177599 - 1 : ℕ) = 1329177598 by norm_num, show (1329177599 + 1 : ℕ) = 1329177600 by norm_num]; rw [show (1329177598 : ℕ) = 2 ^ 1 * 664588799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (664588799 : ℕ) = 7 ^ 1 * 94941257 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (94941257 : ℕ) = 94941257 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_206 (by norm_num), tau_one]; rw [show (1329177600 : ℕ) = 2 ^ 10 * 1298025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1298025 : ℕ) = 3 ^ 4 * 16025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16025 : ℕ) = 5 ^ 2 * 641 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (641 : ℕ) = 641 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4979519, hp_123, ?_⟩; rw [show (4979519 - 1 : ℕ) = 4979518 by norm_num, show (4979519 + 1 : ℕ) = 4979520 by norm_num]; rw [show (4979518 : ℕ) = 2 ^ 1 * 2489759 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2489759 : ℕ) = 2489759 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_88 (by norm_num), tau_one]; rw [show (4979520 : ℕ) = 2 ^ 6 * 77805 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77805 : ℕ) = 3 ^ 2 * 8645 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8645 : ℕ) = 5 ^ 1 * 1729 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1729 : ℕ) = 7 ^ 1 * 247 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (247 : ℕ) = 13 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨188045549, hp_225, ?_⟩; rw [show (188045549 - 1 : ℕ) = 188045548 by norm_num, show (188045549 + 1 : ℕ) = 188045550 by norm_num]; rw [show (188045548 : ℕ) = 2 ^ 2 * 47011387 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (47011387 : ℕ) = 47011387 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_193 (by norm_num), tau_one]; rw [show (188045550 : ℕ) = 2 ^ 1 * 94022775 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (94022775 : ℕ) = 3 ^ 6 * 128975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (128975 : ℕ) = 5 ^ 2 * 5159 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5159 : ℕ) = 7 ^ 1 * 737 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (737 : ℕ) = 11 ^ 1 * 67 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (67 : ℕ) = 67 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3326399, hp_98, ?_⟩; rw [show (3326399 - 1 : ℕ) = 3326398 by norm_num, show (3326399 + 1 : ℕ) = 3326400 by norm_num]; rw [show (3326398 : ℕ) = 2 ^ 1 * 1663199 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1663199 : ℕ) = 23 ^ 1 * 72313 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (72313 : ℕ) = 72313 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (3326400 : ℕ) = 2 ^ 6 * 51975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51975 : ℕ) = 3 ^ 3 * 1925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1925 : ℕ) = 5 ^ 2 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨171205649, hp_222, ?_⟩; rw [show (171205649 - 1 : ℕ) = 171205648 by norm_num, show (171205649 + 1 : ℕ) = 171205650 by norm_num]; rw [show (171205648 : ℕ) = 2 ^ 4 * 10700353 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10700353 : ℕ) = 10700353 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_162 (by norm_num), tau_one]; rw [show (171205650 : ℕ) = 2 ^ 1 * 85602825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (85602825 : ℕ) = 3 ^ 6 * 117425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (117425 : ℕ) = 5 ^ 2 * 4697 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4697 : ℕ) = 7 ^ 1 * 671 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (671 : ℕ) = 11 ^ 1 * 61 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (61 : ℕ) = 61 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1927759679, hp_276, ?_⟩; rw [show (1927759679 - 1 : ℕ) = 1927759678 by norm_num, show (1927759679 + 1 : ℕ) = 1927759680 by norm_num]; rw [show (1927759678 : ℕ) = 2 ^ 1 * 963879839 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (963879839 : ℕ) = 13 ^ 2 * 5703431 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5703431 : ℕ) = 5703431 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_131 (by norm_num), tau_one]; rw [show (1927759680 : ℕ) = 2 ^ 6 * 30121245 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30121245 : ℕ) = 3 ^ 2 * 3346805 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3346805 : ℕ) = 5 ^ 1 * 669361 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (669361 : ℕ) = 7 ^ 1 * 95623 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (95623 : ℕ) = 11 ^ 1 * 8693 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8693 : ℕ) = 8693 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨72178618049, hp_305, ?_⟩; rw [show (72178618049 - 1 : ℕ) = 72178618048 by norm_num, show (72178618049 + 1 : ℕ) = 72178618050 by norm_num]; rw [show (72178618048 : ℕ) = 2 ^ 6 * 1127790907 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1127790907 : ℕ) = 1127790907 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_263 (by norm_num), tau_one]; rw [show (72178618050 : ℕ) = 2 ^ 1 * 36089309025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (36089309025 : ℕ) = 3 ^ 6 * 49505225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (49505225 : ℕ) = 5 ^ 2 * 1980209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1980209 : ℕ) = 7 ^ 1 * 282887 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (282887 : ℕ) = 11 ^ 1 * 25717 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (25717 : ℕ) = 25717 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨7600319, hp_142, ?_⟩; rw [show (7600319 - 1 : ℕ) = 7600318 by norm_num, show (7600319 + 1 : ℕ) = 7600320 by norm_num]; rw [show (7600318 : ℕ) = 2 ^ 1 * 3800159 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3800159 : ℕ) = 11 ^ 1 * 345469 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (345469 : ℕ) = 37 ^ 1 * 9337 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9337 : ℕ) = 9337 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (7600320 : ℕ) = 2 ^ 6 * 118755 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (118755 : ℕ) = 3 ^ 2 * 13195 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13195 : ℕ) = 5 ^ 1 * 2639 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2639 : ℕ) = 7 ^ 1 * 377 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (377 : ℕ) = 13 ^ 1 * 29 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29 : ℕ) = 29 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨333719999, hp_242, ?_⟩; rw [show (333719999 - 1 : ℕ) = 333719998 by norm_num, show (333719999 + 1 : ℕ) = 333720000 by norm_num]; rw [show (333719998 : ℕ) = 2 ^ 1 * 166859999 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (166859999 : ℕ) = 166859999 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_220 (by norm_num), tau_one]; rw [show (333720000 : ℕ) = 2 ^ 6 * 5214375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5214375 : ℕ) = 3 ^ 4 * 64375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (64375 : ℕ) = 5 ^ 4 * 103 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (103 : ℕ) = 103 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨18385919, hp_173, ?_⟩; rw [show (18385919 - 1 : ℕ) = 18385918 by norm_num, show (18385919 + 1 : ℕ) = 18385920 by norm_num]; rw [show (18385918 : ℕ) = 2 ^ 1 * 9192959 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9192959 : ℕ) = 9192959 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_150 (by norm_num), tau_one]; rw [show (18385920 : ℕ) = 2 ^ 10 * 17955 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17955 : ℕ) = 3 ^ 3 * 665 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (665 : ℕ) = 5 ^ 1 * 133 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (133 : ℕ) = 7 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨255959999, hp_232, ?_⟩; rw [show (255959999 - 1 : ℕ) = 255959998 by norm_num, show (255959999 + 1 : ℕ) = 255960000 by norm_num]; rw [show (255959998 : ℕ) = 2 ^ 1 * 127979999 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (127979999 : ℕ) = 7 ^ 1 * 18282857 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (18282857 : ℕ) = 18282857 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_172 (by norm_num), tau_one]; rw [show (255960000 : ℕ) = 2 ^ 6 * 3999375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3999375 : ℕ) = 3 ^ 4 * 49375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (49375 : ℕ) = 5 ^ 4 * 79 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (79 : ℕ) = 79 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1264757759, hp_267, ?_⟩; rw [show (1264757759 - 1 : ℕ) = 1264757758 by norm_num, show (1264757759 + 1 : ℕ) = 1264757760 by norm_num]; rw [show (1264757758 : ℕ) = 2 ^ 1 * 632378879 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (632378879 : ℕ) = 11 ^ 1 * 57488989 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (57488989 : ℕ) = 57488989 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_199 (by norm_num), tau_one]; rw [show (1264757760 : ℕ) = 2 ^ 10 * 1235115 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1235115 : ℕ) = 3 ^ 3 * 45745 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (45745 : ℕ) = 5 ^ 1 * 9149 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9149 : ℕ) = 7 ^ 1 * 1307 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1307 : ℕ) = 1307 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨346679999, hp_243, ?_⟩; rw [show (346679999 - 1 : ℕ) = 346679998 by norm_num, show (346679999 + 1 : ℕ) = 346680000 by norm_num]; rw [show (346679998 : ℕ) = 2 ^ 1 * 173339999 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (173339999 : ℕ) = 7 ^ 2 * 3537551 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3537551 : ℕ) = 3537551 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_101 (by norm_num), tau_one]; rw [show (346680000 : ℕ) = 2 ^ 6 * 5416875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5416875 : ℕ) = 3 ^ 4 * 66875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (66875 : ℕ) = 5 ^ 4 * 107 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (107 : ℕ) = 107 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨5266799, hp_127, ?_⟩; rw [show (5266799 - 1 : ℕ) = 5266798 by norm_num, show (5266799 + 1 : ℕ) = 5266800 by norm_num]; rw [show (5266798 : ℕ) = 2 ^ 1 * 2633399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2633399 : ℕ) = 2633399 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_90 (by norm_num), tau_one]; rw [show (5266800 : ℕ) = 2 ^ 4 * 329175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (329175 : ℕ) = 3 ^ 2 * 36575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (36575 : ℕ) = 5 ^ 2 * 1463 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1463 : ℕ) = 7 ^ 1 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨220477949, hp_227, ?_⟩; rw [show (220477949 - 1 : ℕ) = 220477948 by norm_num, show (220477949 + 1 : ℕ) = 220477950 by norm_num]; rw [show (220477948 : ℕ) = 2 ^ 2 * 55119487 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (55119487 : ℕ) = 55119487 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_197 (by norm_num), tau_one]; rw [show (220477950 : ℕ) = 2 ^ 1 * 110238975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (110238975 : ℕ) = 3 ^ 4 * 1360975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1360975 : ℕ) = 5 ^ 2 * 54439 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (54439 : ℕ) = 7 ^ 2 * 1111 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1111 : ℕ) = 11 ^ 1 * 101 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (101 : ℕ) = 101 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4989599, hp_124, ?_⟩; rw [show (4989599 - 1 : ℕ) = 4989598 by norm_num, show (4989599 + 1 : ℕ) = 4989600 by norm_num]; rw [show (4989598 : ℕ) = 2 ^ 1 * 2494799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2494799 : ℕ) = 37 ^ 1 * 67427 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (67427 : ℕ) = 67427 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4989600 : ℕ) = 2 ^ 5 * 155925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (155925 : ℕ) = 3 ^ 4 * 1925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1925 : ℕ) = 5 ^ 2 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨41476049, hp_190, ?_⟩; rw [show (41476049 - 1 : ℕ) = 41476048 by norm_num, show (41476049 + 1 : ℕ) = 41476050 by norm_num]; rw [show (41476048 : ℕ) = 2 ^ 4 * 2592253 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2592253 : ℕ) = 2592253 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_89 (by norm_num), tau_one]; rw [show (41476050 : ℕ) = 2 ^ 1 * 20738025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (20738025 : ℕ) = 3 ^ 4 * 256025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (256025 : ℕ) = 5 ^ 2 * 10241 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10241 : ℕ) = 7 ^ 2 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1281391649, hp_269, ?_⟩; rw [show (1281391649 - 1 : ℕ) = 1281391648 by norm_num, show (1281391649 + 1 : ℕ) = 1281391650 by norm_num]; rw [show (1281391648 : ℕ) = 2 ^ 5 * 40043489 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (40043489 : ℕ) = 40043489 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_188 (by norm_num), tau_one]; rw [show (1281391650 : ℕ) = 2 ^ 1 * 640695825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (640695825 : ℕ) = 3 ^ 4 * 7909825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7909825 : ℕ) = 5 ^ 2 * 316393 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (316393 : ℕ) = 7 ^ 2 * 6457 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6457 : ℕ) = 11 ^ 1 * 587 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (587 : ℕ) = 587 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨128794049, hp_211, ?_⟩; rw [show (128794049 - 1 : ℕ) = 128794048 by norm_num, show (128794049 + 1 : ℕ) = 128794050 by norm_num]; rw [show (128794048 : ℕ) = 2 ^ 6 * 2012407 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2012407 : ℕ) = 2012407 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_78 (by norm_num), tau_one]; rw [show (128794050 : ℕ) = 2 ^ 1 * 64397025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (64397025 : ℕ) = 3 ^ 4 * 795025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (795025 : ℕ) = 5 ^ 2 * 31801 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (31801 : ℕ) = 7 ^ 2 * 649 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (649 : ℕ) = 11 ^ 1 * 59 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (59 : ℕ) = 59 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨7373521, hp_141, ?_⟩; rw [show (7373521 - 1 : ℕ) = 7373520 by norm_num, show (7373521 + 1 : ℕ) = 7373522 by norm_num]; rw [show (7373520 : ℕ) = 2 ^ 4 * 460845 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (460845 : ℕ) = 3 ^ 2 * 51205 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51205 : ℕ) = 5 ^ 1 * 10241 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10241 : ℕ) = 7 ^ 2 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (7373522 : ℕ) = 2 ^ 1 * 3686761 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3686761 : ℕ) = 13 ^ 1 * 283597 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (283597 : ℕ) = 41 ^ 1 * 6917 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6917 : ℕ) = 6917 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨17941666049, hp_294, ?_⟩; rw [show (17941666049 - 1 : ℕ) = 17941666048 by norm_num, show (17941666049 + 1 : ℕ) = 17941666050 by norm_num]; rw [show (17941666048 : ℕ) = 2 ^ 8 * 70084633 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (70084633 : ℕ) = 70084633 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_201 (by norm_num), tau_one]; rw [show (17941666050 : ℕ) = 2 ^ 1 * 8970833025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8970833025 : ℕ) = 3 ^ 4 * 110751025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (110751025 : ℕ) = 5 ^ 2 * 4430041 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4430041 : ℕ) = 7 ^ 2 * 90409 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (90409 : ℕ) = 11 ^ 1 * 8219 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8219 : ℕ) = 8219 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1089292049, hp_262, ?_⟩; rw [show (1089292049 - 1 : ℕ) = 1089292048 by norm_num, show (1089292049 + 1 : ℕ) = 1089292050 by norm_num]; rw [show (1089292048 : ℕ) = 2 ^ 4 * 68080753 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (68080753 : ℕ) = 13 ^ 1 * 5236981 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5236981 : ℕ) = 5236981 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_125 (by norm_num), tau_one]; rw [show (1089292050 : ℕ) = 2 ^ 1 * 544646025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (544646025 : ℕ) = 3 ^ 4 * 6724025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6724025 : ℕ) = 5 ^ 2 * 268961 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (268961 : ℕ) = 7 ^ 2 * 5489 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5489 : ℕ) = 11 ^ 1 * 499 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (499 : ℕ) = 499 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num

private lemma batch_3 (k : Fin 30) :
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = 382 + 2 * k.val := by
  fin_cases k
  · refine ⟨43041599, hp_191, ?_⟩; rw [show (43041599 - 1 : ℕ) = 43041598 by norm_num, show (43041599 + 1 : ℕ) = 43041600 by norm_num]; rw [show (43041598 : ℕ) = 2 ^ 1 * 21520799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (21520799 : ℕ) = 21520799 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_177 (by norm_num), tau_one]; rw [show (43041600 : ℕ) = 2 ^ 6 * 672525 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (672525 : ℕ) = 3 ^ 2 * 74725 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (74725 : ℕ) = 5 ^ 2 * 2989 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2989 : ℕ) = 7 ^ 2 * 61 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (61 : ℕ) = 61 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨9035230049, hp_290, ?_⟩; rw [show (9035230049 - 1 : ℕ) = 9035230048 by norm_num, show (9035230049 + 1 : ℕ) = 9035230050 by norm_num]; rw [show (9035230048 : ℕ) = 2 ^ 5 * 282350939 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (282350939 : ℕ) = 13 ^ 1 * 21719303 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (21719303 : ℕ) = 21719303 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_178 (by norm_num), tau_one]; rw [show (9035230050 : ℕ) = 2 ^ 1 * 4517615025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4517615025 : ℕ) = 3 ^ 4 * 55773025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (55773025 : ℕ) = 5 ^ 2 * 2230921 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2230921 : ℕ) = 7 ^ 2 * 45529 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (45529 : ℕ) = 11 ^ 1 * 4139 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4139 : ℕ) = 4139 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨812145599, hp_258, ?_⟩; rw [show (812145599 - 1 : ℕ) = 812145598 by norm_num, show (812145599 + 1 : ℕ) = 812145600 by norm_num]; rw [show (812145598 : ℕ) = 2 ^ 1 * 406072799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (406072799 : ℕ) = 11 ^ 1 * 36915709 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (36915709 : ℕ) = 36915709 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_185 (by norm_num), tau_one]; rw [show (812145600 : ℕ) = 2 ^ 6 * 12689775 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (12689775 : ℕ) = 3 ^ 2 * 1409975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1409975 : ℕ) = 5 ^ 2 * 56399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (56399 : ℕ) = 7 ^ 2 * 1151 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1151 : ℕ) = 1151 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨6652799, hp_136, ?_⟩; rw [show (6652799 - 1 : ℕ) = 6652798 by norm_num, show (6652799 + 1 : ℕ) = 6652800 by norm_num]; rw [show (6652798 : ℕ) = 2 ^ 1 * 3326399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3326399 : ℕ) = 3326399 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_98 (by norm_num), tau_one]; rw [show (6652800 : ℕ) = 2 ^ 7 * 51975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51975 : ℕ) = 3 ^ 3 * 1925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1925 : ℕ) = 5 ^ 2 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨120270149, hp_210, ?_⟩; rw [show (120270149 - 1 : ℕ) = 120270148 by norm_num, show (120270149 + 1 : ℕ) = 120270150 by norm_num]; rw [show (120270148 : ℕ) = 2 ^ 2 * 30067537 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30067537 : ℕ) = 30067537 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_184 (by norm_num), tau_one]; rw [show (120270150 : ℕ) = 2 ^ 1 * 60135075 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (60135075 : ℕ) = 3 ^ 3 * 2227225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2227225 : ℕ) = 5 ^ 2 * 89089 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (89089 : ℕ) = 7 ^ 1 * 12727 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (12727 : ℕ) = 11 ^ 1 * 1157 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1157 : ℕ) = 13 ^ 1 * 89 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (89 : ℕ) = 89 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4324321, hp_112, ?_⟩; rw [show (4324321 - 1 : ℕ) = 4324320 by norm_num, show (4324321 + 1 : ℕ) = 4324322 by norm_num]; rw [show (4324320 : ℕ) = 2 ^ 5 * 135135 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (135135 : ℕ) = 3 ^ 3 * 5005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5005 : ℕ) = 5 ^ 1 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (4324322 : ℕ) = 2 ^ 1 * 2162161 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2162161 : ℕ) = 23 ^ 1 * 94007 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (94007 : ℕ) = 94007 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨7761599, hp_144, ?_⟩; rw [show (7761599 - 1 : ℕ) = 7761598 by norm_num, show (7761599 + 1 : ℕ) = 7761600 by norm_num]; rw [show (7761598 : ℕ) = 2 ^ 1 * 3880799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3880799 : ℕ) = 13 ^ 1 * 298523 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (298523 : ℕ) = 137 ^ 1 * 2179 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2179 : ℕ) = 2179 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (7761600 : ℕ) = 2 ^ 6 * 121275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121275 : ℕ) = 3 ^ 2 * 13475 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13475 : ℕ) = 5 ^ 2 * 539 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (539 : ℕ) = 7 ^ 2 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨17962559, hp_171, ?_⟩; rw [show (17962559 - 1 : ℕ) = 17962558 by norm_num, show (17962559 + 1 : ℕ) = 17962560 by norm_num]; rw [show (17962558 : ℕ) = 2 ^ 1 * 8981279 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8981279 : ℕ) = 8981279 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_149 (by norm_num), tau_one]; rw [show (17962560 : ℕ) = 2 ^ 6 * 280665 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (280665 : ℕ) = 3 ^ 6 * 385 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (385 : ℕ) = 5 ^ 1 * 77 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (77 : ℕ) = 7 ^ 1 * 11 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11 : ℕ) = 11 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨8285126849, hp_288, ?_⟩; rw [show (8285126849 - 1 : ℕ) = 8285126848 by norm_num, show (8285126849 + 1 : ℕ) = 8285126850 by norm_num]; rw [show (8285126848 : ℕ) = 2 ^ 6 * 129455107 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (129455107 : ℕ) = 129455107 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_212 (by norm_num), tau_one]; rw [show (8285126850 : ℕ) = 2 ^ 1 * 4142563425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4142563425 : ℕ) = 3 ^ 3 * 153428275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (153428275 : ℕ) = 5 ^ 2 * 6137131 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6137131 : ℕ) = 7 ^ 1 * 876733 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (876733 : ℕ) = 11 ^ 1 * 79703 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (79703 : ℕ) = 13 ^ 1 * 6131 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6131 : ℕ) = 6131 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨6846841, hp_137, ?_⟩; rw [show (6846841 - 1 : ℕ) = 6846840 by norm_num, show (6846841 + 1 : ℕ) = 6846842 by norm_num]; rw [show (6846840 : ℕ) = 2 ^ 3 * 855855 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (855855 : ℕ) = 3 ^ 2 * 95095 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (95095 : ℕ) = 5 ^ 1 * 19019 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19019 : ℕ) = 7 ^ 1 * 2717 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2717 : ℕ) = 11 ^ 1 * 247 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (247 : ℕ) = 13 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (6846842 : ℕ) = 2 ^ 1 * 3423421 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3423421 : ℕ) = 29 ^ 1 * 118049 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (118049 : ℕ) = 97 ^ 1 * 1217 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1217 : ℕ) = 1217 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨112162049, hp_208, ?_⟩; rw [show (112162049 - 1 : ℕ) = 112162048 by norm_num, show (112162049 + 1 : ℕ) = 112162050 by norm_num]; rw [show (112162048 : ℕ) = 2 ^ 8 * 438133 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (438133 : ℕ) = 438133 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_25 (by norm_num), tau_one]; rw [show (112162050 : ℕ) = 2 ^ 1 * 56081025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (56081025 : ℕ) = 3 ^ 3 * 2077075 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2077075 : ℕ) = 5 ^ 2 * 83083 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (83083 : ℕ) = 7 ^ 1 * 11869 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11869 : ℕ) = 11 ^ 1 * 1079 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1079 : ℕ) = 13 ^ 1 * 83 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (83 : ℕ) = 83 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨6486479, hp_135, ?_⟩; rw [show (6486479 - 1 : ℕ) = 6486478 by norm_num, show (6486479 + 1 : ℕ) = 6486480 by norm_num]; rw [show (6486478 : ℕ) = 2 ^ 1 * 3243239 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3243239 : ℕ) = 3243239 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_96 (by norm_num), tau_one]; rw [show (6486480 : ℕ) = 2 ^ 4 * 405405 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (405405 : ℕ) = 3 ^ 4 * 5005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5005 : ℕ) = 5 ^ 1 * 1001 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1001 : ℕ) = 7 ^ 1 * 143 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (143 : ℕ) = 11 ^ 1 * 13 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13 : ℕ) = 13 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1270788749, hp_268, ?_⟩; rw [show (1270788749 - 1 : ℕ) = 1270788748 by norm_num, show (1270788749 + 1 : ℕ) = 1270788750 by norm_num]; rw [show (1270788748 : ℕ) = 2 ^ 2 * 317697187 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (317697187 : ℕ) = 317697187 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_239 (by norm_num), tau_one]; rw [show (1270788750 : ℕ) = 2 ^ 1 * 635394375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (635394375 : ℕ) = 3 ^ 4 * 7844375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7844375 : ℕ) = 5 ^ 4 * 12551 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (12551 : ℕ) = 7 ^ 1 * 1793 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1793 : ℕ) = 11 ^ 1 * 163 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (163 : ℕ) = 163 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨9480239, hp_155, ?_⟩; rw [show (9480239 - 1 : ℕ) = 9480238 by norm_num, show (9480239 + 1 : ℕ) = 9480240 by norm_num]; rw [show (9480238 : ℕ) = 2 ^ 1 * 4740119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4740119 : ℕ) = 59 ^ 1 * 80341 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (80341 : ℕ) = 80341 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (9480240 : ℕ) = 2 ^ 4 * 592515 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (592515 : ℕ) = 3 ^ 4 * 7315 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7315 : ℕ) = 5 ^ 1 * 1463 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1463 : ℕ) = 7 ^ 1 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3594071249, hp_281, ?_⟩; rw [show (3594071249 - 1 : ℕ) = 3594071248 by norm_num, show (3594071249 + 1 : ℕ) = 3594071250 by norm_num]; rw [show (3594071248 : ℕ) = 2 ^ 4 * 224629453 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (224629453 : ℕ) = 224629453 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_228 (by norm_num), tau_one]; rw [show (3594071250 : ℕ) = 2 ^ 1 * 1797035625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1797035625 : ℕ) = 3 ^ 4 * 22185625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (22185625 : ℕ) = 5 ^ 4 * 35497 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (35497 : ℕ) = 7 ^ 1 * 5071 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5071 : ℕ) = 11 ^ 1 * 461 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (461 : ℕ) = 461 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨10088472239, hp_291, ?_⟩; rw [show (10088472239 - 1 : ℕ) = 10088472238 by norm_num, show (10088472239 + 1 : ℕ) = 10088472240 by norm_num]; rw [show (10088472238 : ℕ) = 2 ^ 1 * 5044236119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5044236119 : ℕ) = 13 ^ 2 * 29847551 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29847551 : ℕ) = 29847551 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_182 (by norm_num), tau_one]; rw [show (10088472240 : ℕ) = 2 ^ 4 * 630529515 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (630529515 : ℕ) = 3 ^ 4 * 7784315 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7784315 : ℕ) = 5 ^ 1 * 1556863 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1556863 : ℕ) = 7 ^ 1 * 222409 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (222409 : ℕ) = 11 ^ 1 * 20219 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (20219 : ℕ) = 20219 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3282221249, hp_280, ?_⟩; rw [show (3282221249 - 1 : ℕ) = 3282221248 by norm_num, show (3282221249 + 1 : ℕ) = 3282221250 by norm_num]; rw [show (3282221248 : ℕ) = 2 ^ 6 * 51284707 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (51284707 : ℕ) = 51284707 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_194 (by norm_num), tau_one]; rw [show (3282221250 : ℕ) = 2 ^ 1 * 1641110625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1641110625 : ℕ) = 3 ^ 4 * 20260625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (20260625 : ℕ) = 5 ^ 4 * 32417 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (32417 : ℕ) = 7 ^ 1 * 4631 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4631 : ℕ) = 11 ^ 1 * 421 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (421 : ℕ) = 421 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨6320159, hp_134, ?_⟩; rw [show (6320159 - 1 : ℕ) = 6320158 by norm_num, show (6320159 + 1 : ℕ) = 6320160 by norm_num]; rw [show (6320158 : ℕ) = 2 ^ 1 * 3160079 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3160079 : ℕ) = 13 ^ 1 * 243083 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (243083 : ℕ) = 17 ^ 1 * 14299 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14299 : ℕ) = 79 ^ 1 * 181 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (181 : ℕ) = 181 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; rw [show (6320160 : ℕ) = 2 ^ 5 * 197505 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (197505 : ℕ) = 3 ^ 3 * 7315 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7315 : ℕ) = 5 ^ 1 * 1463 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1463 : ℕ) = 7 ^ 1 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨44446421249, hp_300, ?_⟩; rw [show (44446421249 - 1 : ℕ) = 44446421248 by norm_num, show (44446421249 + 1 : ℕ) = 44446421250 by norm_num]; rw [show (44446421248 : ℕ) = 2 ^ 8 * 173618833 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (173618833 : ℕ) = 173618833 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_223 (by norm_num), tau_one]; rw [show (44446421250 : ℕ) = 2 ^ 1 * 22223210625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (22223210625 : ℕ) = 3 ^ 4 * 274360625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (274360625 : ℕ) = 5 ^ 4 * 438977 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (438977 : ℕ) = 7 ^ 1 * 62711 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (62711 : ℕ) = 11 ^ 1 * 5701 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5701 : ℕ) = 5701 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨92159471249, hp_307, ?_⟩; rw [show (92159471249 - 1 : ℕ) = 92159471248 by norm_num, show (92159471249 + 1 : ℕ) = 92159471250 by norm_num]; rw [show (92159471248 : ℕ) = 2 ^ 4 * 5759966953 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5759966953 : ℕ) = 13 ^ 1 * 443074381 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (443074381 : ℕ) = 443074381 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_250 (by norm_num), tau_one]; rw [show (92159471250 : ℕ) = 2 ^ 1 * 46079735625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (46079735625 : ℕ) = 3 ^ 4 * 568885625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (568885625 : ℕ) = 5 ^ 4 * 910217 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (910217 : ℕ) = 7 ^ 1 * 130031 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (130031 : ℕ) = 11 ^ 1 * 11821 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11821 : ℕ) = 11821 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1161118901249, hp_312, ?_⟩; rw [show (1161118901249 - 1 : ℕ) = 1161118901248 by norm_num, show (1161118901249 + 1 : ℕ) = 1161118901250 by norm_num]; rw [show (1161118901248 : ℕ) = 2 ^ 10 * 1133905177 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1133905177 : ℕ) = 1133905177 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_264 (by norm_num), tau_one]; rw [show (1161118901250 : ℕ) = 2 ^ 1 * 580559450625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (580559450625 : ℕ) = 3 ^ 4 * 7167400625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7167400625 : ℕ) = 5 ^ 4 * 11467841 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11467841 : ℕ) = 7 ^ 1 * 1638263 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1638263 : ℕ) = 11 ^ 1 * 148933 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (148933 : ℕ) = 148933 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_5 (by norm_num), tau_one]; norm_num
  · refine ⟨39009599, hp_187, ?_⟩; rw [show (39009599 - 1 : ℕ) = 39009598 by norm_num, show (39009599 + 1 : ℕ) = 39009600 by norm_num]; rw [show (39009598 : ℕ) = 2 ^ 1 * 19504799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19504799 : ℕ) = 19504799 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_174 (by norm_num), tau_one]; rw [show (39009600 : ℕ) = 2 ^ 6 * 609525 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (609525 : ℕ) = 3 ^ 4 * 7525 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7525 : ℕ) = 5 ^ 2 * 301 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (301 : ℕ) = 7 ^ 1 * 43 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (43 : ℕ) = 43 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨7278153749, hp_286, ?_⟩; rw [show (7278153749 - 1 : ℕ) = 7278153748 by norm_num, show (7278153749 + 1 : ℕ) = 7278153750 by norm_num]; rw [show (7278153748 : ℕ) = 2 ^ 2 * 1819538437 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1819538437 : ℕ) = 1819538437 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_275 (by norm_num), tau_one]; rw [show (7278153750 : ℕ) = 2 ^ 1 * 3639076875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3639076875 : ℕ) = 3 ^ 6 * 4991875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4991875 : ℕ) = 5 ^ 4 * 7987 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7987 : ℕ) = 7 ^ 2 * 163 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (163 : ℕ) = 163 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨202305599, hp_226, ?_⟩; rw [show (202305599 - 1 : ℕ) = 202305598 by norm_num, show (202305599 + 1 : ℕ) = 202305600 by norm_num]; rw [show (202305598 : ℕ) = 2 ^ 1 * 101152799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (101152799 : ℕ) = 11 ^ 1 * 9195709 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9195709 : ℕ) = 9195709 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_151 (by norm_num), tau_one]; rw [show (202305600 : ℕ) = 2 ^ 6 * 3161025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3161025 : ℕ) = 3 ^ 4 * 39025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (39025 : ℕ) = 5 ^ 2 * 1561 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1561 : ℕ) = 7 ^ 1 * 223 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (223 : ℕ) = 223 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨25763771249, hp_297, ?_⟩; rw [show (25763771249 - 1 : ℕ) = 25763771248 by norm_num, show (25763771249 + 1 : ℕ) = 25763771250 by norm_num]; rw [show (25763771248 : ℕ) = 2 ^ 4 * 1610235703 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1610235703 : ℕ) = 1610235703 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_271 (by norm_num), tau_one]; rw [show (25763771250 : ℕ) = 2 ^ 1 * 12881885625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (12881885625 : ℕ) = 3 ^ 6 * 17670625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17670625 : ℕ) = 5 ^ 4 * 28273 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (28273 : ℕ) = 7 ^ 2 * 577 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (577 : ℕ) = 577 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨7267579199, hp_285, ?_⟩; rw [show (7267579199 - 1 : ℕ) = 7267579198 by norm_num, show (7267579199 + 1 : ℕ) = 7267579200 by norm_num]; rw [show (7267579198 : ℕ) = 2 ^ 1 * 3633789599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3633789599 : ℕ) = 11 ^ 2 * 30031319 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30031319 : ℕ) = 30031319 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_183 (by norm_num), tau_one]; rw [show (7267579200 : ℕ) = 2 ^ 6 * 113555925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (113555925 : ℕ) = 3 ^ 4 * 1401925 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1401925 : ℕ) = 5 ^ 2 * 56077 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (56077 : ℕ) = 7 ^ 1 * 8011 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8011 : ℕ) = 8011 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨110422541249, hp_309, ?_⟩; rw [show (110422541249 - 1 : ℕ) = 110422541248 by norm_num, show (110422541249 + 1 : ℕ) = 110422541250 by norm_num]; rw [show (110422541248 : ℕ) = 2 ^ 6 * 1725352207 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1725352207 : ℕ) = 1725352207 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_273 (by norm_num), tau_one]; rw [show (110422541250 : ℕ) = 2 ^ 1 * 55211270625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (55211270625 : ℕ) = 3 ^ 6 * 75735625 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (75735625 : ℕ) = 5 ^ 4 * 121177 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (121177 : ℕ) = 7 ^ 2 * 2473 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2473 : ℕ) = 2473 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨10533599, hp_161, ?_⟩; rw [show (10533599 - 1 : ℕ) = 10533598 by norm_num, show (10533599 + 1 : ℕ) = 10533600 by norm_num]; rw [show (10533598 : ℕ) = 2 ^ 1 * 5266799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5266799 : ℕ) = 5266799 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_127 (by norm_num), tau_one]; rw [show (10533600 : ℕ) = 2 ^ 5 * 329175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (329175 : ℕ) = 3 ^ 2 * 36575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (36575 : ℕ) = 5 ^ 2 * 1463 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1463 : ℕ) = 7 ^ 1 * 209 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (209 : ℕ) = 11 ^ 1 * 19 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19 : ℕ) = 19 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨53603549, hp_196, ?_⟩; rw [show (53603549 - 1 : ℕ) = 53603548 by norm_num, show (53603549 + 1 : ℕ) = 53603550 by norm_num]; rw [show (53603548 : ℕ) = 2 ^ 2 * 13400887 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13400887 : ℕ) = 13400887 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_164 (by norm_num), tau_one]; rw [show (53603550 : ℕ) = 2 ^ 1 * 26801775 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (26801775 : ℕ) = 3 ^ 2 * 2977975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2977975 : ℕ) = 5 ^ 2 * 119119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (119119 : ℕ) = 7 ^ 2 * 2431 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2431 : ℕ) = 11 ^ 1 * 221 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (221 : ℕ) = 13 ^ 1 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨375328799, hp_246, ?_⟩; rw [show (375328799 - 1 : ℕ) = 375328798 by norm_num, show (375328799 + 1 : ℕ) = 375328800 by norm_num]; rw [show (375328798 : ℕ) = 2 ^ 1 * 187664399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (187664399 : ℕ) = 13 ^ 1 * 14435723 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14435723 : ℕ) = 14435723 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_165 (by norm_num), tau_one]; rw [show (375328800 : ℕ) = 2 ^ 5 * 11729025 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11729025 : ℕ) = 3 ^ 2 * 1303225 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1303225 : ℕ) = 5 ^ 2 * 52129 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (52129 : ℕ) = 7 ^ 1 * 7447 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7447 : ℕ) = 11 ^ 1 * 677 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (677 : ℕ) = 677 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num

private lemma batch_4 (k : Fin 30) :
    ∃ p : ℕ, p.Prime ∧ OMA.S_oeis_a090483.tau (p - 1) + OMA.S_oeis_a090483.tau (p + 1) = 442 + 2 * k.val := by
  fin_cases k
  · refine ⟨476125649, hp_253, ?_⟩; rw [show (476125649 - 1 : ℕ) = 476125648 by norm_num, show (476125649 + 1 : ℕ) = 476125650 by norm_num]; rw [show (476125648 : ℕ) = 2 ^ 4 * 29757853 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29757853 : ℕ) = 29757853 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_181 (by norm_num), tau_one]; rw [show (476125650 : ℕ) = 2 ^ 1 * 238062825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (238062825 : ℕ) = 3 ^ 2 * 26451425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (26451425 : ℕ) = 5 ^ 2 * 1058057 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1058057 : ℕ) = 7 ^ 2 * 21593 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (21593 : ℕ) = 11 ^ 1 * 1963 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1963 : ℕ) = 13 ^ 1 * 151 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (151 : ℕ) = 151 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1164119039, hp_265, ?_⟩; rw [show (1164119039 - 1 : ℕ) = 1164119038 by norm_num, show (1164119039 + 1 : ℕ) = 1164119040 by norm_num]; rw [show (1164119038 : ℕ) = 2 ^ 1 * 582059519 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (582059519 : ℕ) = 582059519 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_255 (by norm_num), tau_one]; rw [show (1164119040 : ℕ) = 2 ^ 10 * 1136835 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1136835 : ℕ) = 3 ^ 4 * 14035 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14035 : ℕ) = 5 ^ 1 * 2807 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2807 : ℕ) = 7 ^ 1 * 401 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (401 : ℕ) = 401 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨8573414849, hp_289, ?_⟩; rw [show (8573414849 - 1 : ℕ) = 8573414848 by norm_num, show (8573414849 + 1 : ℕ) = 8573414850 by norm_num]; rw [show (8573414848 : ℕ) = 2 ^ 6 * 133959607 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (133959607 : ℕ) = 133959607 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_214 (by norm_num), tau_one]; rw [show (8573414850 : ℕ) = 2 ^ 1 * 4286707425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4286707425 : ℕ) = 3 ^ 2 * 476300825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (476300825 : ℕ) = 5 ^ 2 * 19052033 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (19052033 : ℕ) = 7 ^ 2 * 388817 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (388817 : ℕ) = 11 ^ 1 * 35347 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (35347 : ℕ) = 13 ^ 1 * 2719 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2719 : ℕ) = 2719 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1222179839, hp_266, ?_⟩; rw [show (1222179839 - 1 : ℕ) = 1222179838 by norm_num, show (1222179839 + 1 : ℕ) = 1222179840 by norm_num]; rw [show (1222179838 : ℕ) = 2 ^ 1 * 611089919 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (611089919 : ℕ) = 11 ^ 1 * 55553629 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (55553629 : ℕ) = 55553629 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_198 (by norm_num), tau_one]; rw [show (1222179840 : ℕ) = 2 ^ 10 * 1193535 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1193535 : ℕ) = 3 ^ 4 * 14735 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14735 : ℕ) = 5 ^ 1 * 2947 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2947 : ℕ) = 7 ^ 1 * 421 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (421 : ℕ) = 421 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨21791419649, hp_295, ?_⟩; rw [show (21791419649 - 1 : ℕ) = 21791419648 by norm_num, show (21791419649 + 1 : ℕ) = 21791419650 by norm_num]; rw [show (21791419648 : ℕ) = 2 ^ 8 * 85122733 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (85122733 : ℕ) = 85122733 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_204 (by norm_num), tau_one]; rw [show (21791419650 : ℕ) = 2 ^ 1 * 10895709825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10895709825 : ℕ) = 3 ^ 2 * 1210634425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1210634425 : ℕ) = 5 ^ 2 * 48425377 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (48425377 : ℕ) = 7 ^ 2 * 988273 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (988273 : ℕ) = 11 ^ 1 * 89843 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (89843 : ℕ) = 13 ^ 1 * 6911 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6911 : ℕ) = 6911 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨15301439, hp_168, ?_⟩; rw [show (15301439 - 1 : ℕ) = 15301438 by norm_num, show (15301439 + 1 : ℕ) = 15301440 by norm_num]; rw [show (15301438 : ℕ) = 2 ^ 1 * 7650719 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7650719 : ℕ) = 7650719 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_143 (by norm_num), tau_one]; rw [show (15301440 : ℕ) = 2 ^ 6 * 239085 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (239085 : ℕ) = 3 ^ 3 * 8855 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (8855 : ℕ) = 5 ^ 1 * 1771 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1771 : ℕ) = 7 ^ 1 * 253 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (253 : ℕ) = 11 ^ 1 * 23 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (23 : ℕ) = 23 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨535021199, hp_254, ?_⟩; rw [show (535021199 - 1 : ℕ) = 535021198 by norm_num, show (535021199 + 1 : ℕ) = 535021200 by norm_num]; rw [show (535021198 : ℕ) = 2 ^ 1 * 267510599 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (267510599 : ℕ) = 267510599 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_233 (by norm_num), tau_one]; rw [show (535021200 : ℕ) = 2 ^ 4 * 33438825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (33438825 : ℕ) = 3 ^ 4 * 412825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (412825 : ℕ) = 5 ^ 2 * 16513 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16513 : ℕ) = 7 ^ 2 * 337 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (337 : ℕ) = 337 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨244157759, hp_231, ?_⟩; rw [show (244157759 - 1 : ℕ) = 244157758 by norm_num, show (244157759 + 1 : ℕ) = 244157760 by norm_num]; rw [show (244157758 : ℕ) = 2 ^ 1 * 122078879 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (122078879 : ℕ) = 13 ^ 1 * 9390683 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9390683 : ℕ) = 9390683 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_153 (by norm_num), tau_one]; rw [show (244157760 : ℕ) = 2 ^ 6 * 3814965 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3814965 : ℕ) = 3 ^ 3 * 141295 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (141295 : ℕ) = 5 ^ 1 * 28259 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (28259 : ℕ) = 7 ^ 1 * 4037 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4037 : ℕ) = 11 ^ 1 * 367 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (367 : ℕ) = 367 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨449290799, hp_251, ?_⟩; rw [show (449290799 - 1 : ℕ) = 449290798 by norm_num, show (449290799 + 1 : ℕ) = 449290800 by norm_num]; rw [show (449290798 : ℕ) = 2 ^ 1 * 224645399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (224645399 : ℕ) = 11 ^ 1 * 20422309 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (20422309 : ℕ) = 20422309 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_176 (by norm_num), tau_one]; rw [show (449290800 : ℕ) = 2 ^ 4 * 28080675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (28080675 : ℕ) = 3 ^ 4 * 346675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (346675 : ℕ) = 5 ^ 2 * 13867 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (13867 : ℕ) = 7 ^ 2 * 283 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (283 : ℕ) = 283 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨3201992639, hp_279, ?_⟩; rw [show (3201992639 - 1 : ℕ) = 3201992638 by norm_num, show (3201992639 + 1 : ℕ) = 3201992640 by norm_num]; rw [show (3201992638 : ℕ) = 2 ^ 1 * 1600996319 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1600996319 : ℕ) = 13 ^ 2 * 9473351 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9473351 : ℕ) = 9473351 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_154 (by norm_num), tau_one]; rw [show (3201992640 : ℕ) = 2 ^ 6 * 50031135 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (50031135 : ℕ) = 3 ^ 3 * 1853005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1853005 : ℕ) = 5 ^ 1 * 370601 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (370601 : ℕ) = 7 ^ 1 * 52943 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (52943 : ℕ) = 11 ^ 1 * 4813 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4813 : ℕ) = 4813 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨97197634799, hp_308, ?_⟩; rw [show (97197634799 - 1 : ℕ) = 97197634798 by norm_num, show (97197634799 + 1 : ℕ) = 97197634800 by norm_num]; rw [show (97197634798 : ℕ) = 2 ^ 1 * 48598817399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (48598817399 : ℕ) = 11 ^ 2 * 401643119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (401643119 : ℕ) = 401643119 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_249 (by norm_num), tau_one]; rw [show (97197634800 : ℕ) = 2 ^ 4 * 6074852175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6074852175 : ℕ) = 3 ^ 4 * 74998175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (74998175 : ℕ) = 5 ^ 2 * 2999927 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2999927 : ℕ) = 7 ^ 2 * 61223 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (61223 : ℕ) = 61223 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨4343613119, hp_282, ?_⟩; rw [show (4343613119 - 1 : ℕ) = 4343613118 by norm_num, show (4343613119 + 1 : ℕ) = 4343613120 by norm_num]; rw [show (4343613118 : ℕ) = 2 ^ 1 * 2171806559 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2171806559 : ℕ) = 13 ^ 1 * 167062043 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (167062043 : ℕ) = 17 ^ 1 * 9827179 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9827179 : ℕ) = 9827179 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_158 (by norm_num), tau_one]; rw [show (4343613120 : ℕ) = 2 ^ 6 * 67868955 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (67868955 : ℕ) = 3 ^ 3 * 2513665 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2513665 : ℕ) = 5 ^ 1 * 502733 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (502733 : ℕ) = 7 ^ 1 * 71819 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (71819 : ℕ) = 11 ^ 1 * 6529 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6529 : ℕ) = 6529 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨317260799, hp_238, ?_⟩; rw [show (317260799 - 1 : ℕ) = 317260798 by norm_num, show (317260799 + 1 : ℕ) = 317260800 by norm_num]; rw [show (317260798 : ℕ) = 2 ^ 1 * 158630399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (158630399 : ℕ) = 158630399 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_218 (by norm_num), tau_one]; rw [show (317260800 : ℕ) = 2 ^ 10 * 309825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (309825 : ℕ) = 3 ^ 6 * 425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (425 : ℕ) = 5 ^ 2 * 17 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (17 : ℕ) = 17 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨41601850289, hp_299, ?_⟩; rw [show (41601850289 - 1 : ℕ) = 41601850288 by norm_num, show (41601850289 + 1 : ℕ) = 41601850290 by norm_num]; rw [show (41601850288 : ℕ) = 2 ^ 4 * 2600115643 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2600115643 : ℕ) = 17 ^ 1 * 152947979 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (152947979 : ℕ) = 152947979 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_217 (by norm_num), tau_one]; rw [show (41601850290 : ℕ) = 2 ^ 1 * 20800925145 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (20800925145 : ℕ) = 3 ^ 6 * 28533505 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (28533505 : ℕ) = 5 ^ 1 * 5706701 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5706701 : ℕ) = 7 ^ 1 * 815243 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (815243 : ℕ) = 11 ^ 1 * 74113 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (74113 : ℕ) = 13 ^ 1 * 5701 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (5701 : ℕ) = 5701 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1996876799, hp_277, ?_⟩; rw [show (1996876799 - 1 : ℕ) = 1996876798 by norm_num, show (1996876799 + 1 : ℕ) = 1996876800 by norm_num]; rw [show (1996876798 : ℕ) = 2 ^ 1 * 998438399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (998438399 : ℕ) = 7 ^ 1 * 142634057 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (142634057 : ℕ) = 142634057 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_216 (by norm_num), tau_one]; rw [show (1996876800 : ℕ) = 2 ^ 10 * 1950075 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1950075 : ℕ) = 3 ^ 6 * 2675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2675 : ℕ) = 5 ^ 2 * 107 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (107 : ℕ) = 107 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨85502450879, hp_306, ?_⟩; rw [show (85502450879 - 1 : ℕ) = 85502450878 by norm_num, show (85502450879 + 1 : ℕ) = 85502450880 by norm_num]; rw [show (85502450878 : ℕ) = 2 ^ 1 * 42751225439 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (42751225439 : ℕ) = 13 ^ 2 * 252965831 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (252965831 : ℕ) = 17 ^ 1 * 14880343 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14880343 : ℕ) = 14880343 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_166 (by norm_num), tau_one]; rw [show (85502450880 : ℕ) = 2 ^ 6 * 1335975795 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1335975795 : ℕ) = 3 ^ 3 * 49480585 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (49480585 : ℕ) = 5 ^ 1 * 9896117 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (9896117 : ℕ) = 7 ^ 1 * 1413731 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1413731 : ℕ) = 11 ^ 1 * 128521 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (128521 : ℕ) = 128521 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_0 (by norm_num), tau_one]; norm_num
  · refine ⟨197952076799, hp_310, ?_⟩; rw [show (197952076799 - 1 : ℕ) = 197952076798 by norm_num, show (197952076799 + 1 : ℕ) = 197952076800 by norm_num]; rw [show (197952076798 : ℕ) = 2 ^ 1 * 98976038399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (98976038399 : ℕ) = 7 ^ 2 * 2019919151 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2019919151 : ℕ) = 2019919151 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_278 (by norm_num), tau_one]; rw [show (197952076800 : ℕ) = 2 ^ 10 * 193312575 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (193312575 : ℕ) = 3 ^ 6 * 265175 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (265175 : ℕ) = 5 ^ 2 * 10607 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10607 : ℕ) = 10607 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨967540383809, hp_311, ?_⟩; rw [show (967540383809 - 1 : ℕ) = 967540383808 by norm_num, show (967540383809 + 1 : ℕ) = 967540383810 by norm_num]; rw [show (967540383808 : ℕ) = 2 ^ 6 * 15117818497 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (15117818497 : ℕ) = 17 ^ 1 * 889283441 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (889283441 : ℕ) = 889283441 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_260 (by norm_num), tau_one]; rw [show (967540383810 : ℕ) = 2 ^ 1 * 483770191905 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (483770191905 : ℕ) = 3 ^ 6 * 663607945 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (663607945 : ℕ) = 5 ^ 1 * 132721589 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (132721589 : ℕ) = 7 ^ 1 * 18960227 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (18960227 : ℕ) = 11 ^ 1 * 1723657 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1723657 : ℕ) = 13 ^ 1 * 132589 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (132589 : ℕ) = 132589 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_1 (by norm_num), tau_one]; norm_num
  · refine ⟨61567257599, hp_304, ?_⟩; rw [show (61567257599 - 1 : ℕ) = 61567257598 by norm_num, show (61567257599 + 1 : ℕ) = 61567257600 by norm_num]; rw [show (61567257598 : ℕ) = 2 ^ 1 * 30783628799 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30783628799 : ℕ) = 7 ^ 1 * 4397661257 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4397661257 : ℕ) = 11 ^ 1 * 399787387 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (399787387 : ℕ) = 399787387 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_248 (by norm_num), tau_one]; rw [show (61567257600 : ℕ) = 2 ^ 10 * 60124275 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (60124275 : ℕ) = 3 ^ 6 * 82475 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (82475 : ℕ) = 5 ^ 2 * 3299 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3299 : ℕ) = 3299 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨59037612479, hp_302, ?_⟩; rw [show (59037612479 - 1 : ℕ) = 59037612478 by norm_num, show (59037612479 + 1 : ℕ) = 59037612480 by norm_num]; rw [show (59037612478 : ℕ) = 2 ^ 1 * 29518806239 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29518806239 : ℕ) = 13 ^ 1 * 2270677403 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2270677403 : ℕ) = 17 ^ 1 * 133569259 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (133569259 : ℕ) = 19 ^ 1 * 7029961 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7029961 : ℕ) = 7029961 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_139 (by norm_num), tau_one]; rw [show (59037612480 : ℕ) = 2 ^ 6 * 922462695 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (922462695 : ℕ) = 3 ^ 3 * 34165285 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (34165285 : ℕ) = 5 ^ 1 * 6833057 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6833057 : ℕ) = 7 ^ 1 * 976151 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (976151 : ℕ) = 11 ^ 1 * 88741 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (88741 : ℕ) = 88741 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨48648826799, hp_301, ?_⟩; rw [show (48648826799 - 1 : ℕ) = 48648826798 by norm_num, show (48648826799 + 1 : ℕ) = 48648826800 by norm_num]; rw [show (48648826798 : ℕ) = 2 ^ 1 * 24324413399 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (24324413399 : ℕ) = 11 ^ 1 * 2211310309 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2211310309 : ℕ) = 13 ^ 1 * 170100793 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (170100793 : ℕ) = 17 ^ 1 * 10005929 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (10005929 : ℕ) = 10005929 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_159 (by norm_num), tau_one]; rw [show (48648826800 : ℕ) = 2 ^ 4 * 3040551675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3040551675 : ℕ) = 3 ^ 4 * 37537675 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (37537675 : ℕ) = 5 ^ 2 * 1501507 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1501507 : ℕ) = 7 ^ 2 * 30643 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30643 : ℕ) = 30643 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨228468239, hp_229, ?_⟩; rw [show (228468239 - 1 : ℕ) = 228468238 by norm_num, show (228468239 + 1 : ℕ) = 228468240 by norm_num]; rw [show (228468238 : ℕ) = 2 ^ 1 * 114234119 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (114234119 : ℕ) = 114234119 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_209 (by norm_num), tau_one]; rw [show (228468240 : ℕ) = 2 ^ 4 * 14279265 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (14279265 : ℕ) = 3 ^ 2 * 1586585 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1586585 : ℕ) = 5 ^ 1 * 317317 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (317317 : ℕ) = 7 ^ 1 * 45331 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (45331 : ℕ) = 11 ^ 1 * 4121 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4121 : ℕ) = 13 ^ 1 * 317 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (317 : ℕ) = 317 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨320269949, hp_240, ?_⟩; rw [show (320269949 - 1 : ℕ) = 320269948 by norm_num, show (320269949 + 1 : ℕ) = 320269950 by norm_num]; rw [show (320269948 : ℕ) = 2 ^ 2 * 80067487 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (80067487 : ℕ) = 80067487 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_203 (by norm_num), tau_one]; rw [show (320269950 : ℕ) = 2 ^ 1 * 160134975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (160134975 : ℕ) = 3 ^ 4 * 1976975 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1976975 : ℕ) = 5 ^ 2 * 79079 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (79079 : ℕ) = 7 ^ 1 * 11297 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11297 : ℕ) = 11 ^ 1 * 1027 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1027 : ℕ) = 13 ^ 1 * 79 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (79 : ℕ) = 79 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨22342319, hp_179, ?_⟩; rw [show (22342319 - 1 : ℕ) = 22342318 by norm_num, show (22342319 + 1 : ℕ) = 22342320 by norm_num]; rw [show (22342318 : ℕ) = 2 ^ 1 * 11171159 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (11171159 : ℕ) = 17 ^ 1 * 657127 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (657127 : ℕ) = 657127 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_31 (by norm_num), tau_one]; rw [show (22342320 : ℕ) = 2 ^ 4 * 1396395 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1396395 : ℕ) = 3 ^ 2 * 155155 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (155155 : ℕ) = 5 ^ 1 * 31031 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (31031 : ℕ) = 7 ^ 1 * 4433 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4433 : ℕ) = 11 ^ 1 * 403 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (403 : ℕ) = 13 ^ 1 * 31 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (31 : ℕ) = 31 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨285062399, hp_234, ?_⟩; rw [show (285062399 - 1 : ℕ) = 285062398 by norm_num, show (285062399 + 1 : ℕ) = 285062400 by norm_num]; rw [show (285062398 : ℕ) = 2 ^ 1 * 142531199 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (142531199 : ℕ) = 142531199 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_215 (by norm_num), tau_one]; rw [show (285062400 : ℕ) = 2 ^ 8 * 1113525 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1113525 : ℕ) = 3 ^ 2 * 123725 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (123725 : ℕ) = 5 ^ 2 * 4949 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4949 : ℕ) = 7 ^ 2 * 101 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (101 : ℕ) = 101 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨14663498849, hp_293, ?_⟩; rw [show (14663498849 - 1 : ℕ) = 14663498848 by norm_num, show (14663498849 + 1 : ℕ) = 14663498850 by norm_num]; rw [show (14663498848 : ℕ) = 2 ^ 5 * 458234339 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (458234339 : ℕ) = 458234339 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_252 (by norm_num), tau_one]; rw [show (14663498850 : ℕ) = 2 ^ 1 * 7331749425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (7331749425 : ℕ) = 3 ^ 4 * 90515425 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (90515425 : ℕ) = 5 ^ 2 * 3620617 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3620617 : ℕ) = 7 ^ 1 * 517231 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (517231 : ℕ) = 11 ^ 1 * 47021 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (47021 : ℕ) = 13 ^ 1 * 3617 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (3617 : ℕ) = 3617 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨1720439999, hp_272, ?_⟩; rw [show (1720439999 - 1 : ℕ) = 1720439998 by norm_num, show (1720439999 + 1 : ℕ) = 1720440000 by norm_num]; rw [show (1720439998 : ℕ) = 2 ^ 1 * 860219999 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (860219999 : ℕ) = 860219999 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_259 (by norm_num), tau_one]; rw [show (1720440000 : ℕ) = 2 ^ 6 * 26881875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (26881875 : ℕ) = 3 ^ 6 * 36875 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (36875 : ℕ) = 5 ^ 4 * 59 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (59 : ℕ) = 59 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨929008079, hp_261, ?_⟩; rw [show (929008079 - 1 : ℕ) = 929008078 by norm_num, show (929008079 + 1 : ℕ) = 929008080 by norm_num]; rw [show (929008078 : ℕ) = 2 ^ 1 * 464504039 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (464504039 : ℕ) = 17 ^ 1 * 27323767 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (27323767 : ℕ) = 19 ^ 1 * 1438093 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1438093 : ℕ) = 1438093 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_64 (by norm_num), tau_one]; rw [show (929008080 : ℕ) = 2 ^ 4 * 58063005 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (58063005 : ℕ) = 3 ^ 2 * 6451445 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (6451445 : ℕ) = 5 ^ 1 * 1290289 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1290289 : ℕ) = 7 ^ 1 * 184327 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (184327 : ℕ) = 11 ^ 1 * 16757 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (16757 : ℕ) = 13 ^ 1 * 1289 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1289 : ℕ) = 1289 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨60856919999, hp_303, ?_⟩; rw [show (60856919999 - 1 : ℕ) = 60856919998 by norm_num, show (60856919999 + 1 : ℕ) = 60856920000 by norm_num]; rw [show (60856919998 : ℕ) = 2 ^ 1 * 30428459999 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (30428459999 : ℕ) = 7 ^ 1 * 4346922857 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4346922857 : ℕ) = 4346922857 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_283 (by norm_num), tau_one]; rw [show (60856920000 : ℕ) = 2 ^ 6 * 950889375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (950889375 : ℕ) = 3 ^ 6 * 1304375 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1304375 : ℕ) = 5 ^ 4 * 2087 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (2087 : ℕ) = 2087 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num
  · refine ⟨8079721649, hp_287, ?_⟩; rw [show (8079721649 - 1 : ℕ) = 8079721648 by norm_num, show (8079721649 + 1 : ℕ) = 8079721650 by norm_num]; rw [show (8079721648 : ℕ) = 2 ^ 4 * 504982603 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (504982603 : ℕ) = 17 ^ 1 * 29704859 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (29704859 : ℕ) = 29704859 ^ 1 * 1 by norm_num, tau_mul_pow_prime hp_180 (by norm_num), tau_one]; rw [show (8079721650 : ℕ) = 2 ^ 1 * 4039860825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (4039860825 : ℕ) = 3 ^ 4 * 49874825 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (49874825 : ℕ) = 5 ^ 2 * 1994993 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1994993 : ℕ) = 7 ^ 1 * 284999 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (284999 : ℕ) = 11 ^ 1 * 25909 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (25909 : ℕ) = 13 ^ 1 * 1993 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num)]; rw [show (1993 : ℕ) = 1993 ^ 1 * 1 by norm_num, tau_mul_pow_prime (by norm_num) (by norm_num), tau_one]; norm_num

theorem OMA.solution : OMA.R_oeis_a090483_R1_H2_R1_H2_R1.H1 := by
  intro n hgt hle heven
  rcases heven with ⟨m, rfl⟩
  by_cases h0 : m ≤ 130
  · have := batch_0 ⟨m - 101, by omega⟩
    rwa [show 202 + 2 * (m - 101) = m + m by omega] at this
  · by_cases h1 : m ≤ 160
    · have := batch_1 ⟨m - 131, by omega⟩
      rwa [show 262 + 2 * (m - 131) = m + m by omega] at this
    · by_cases h2 : m ≤ 190
      · have := batch_2 ⟨m - 161, by omega⟩
        rwa [show 322 + 2 * (m - 161) = m + m by omega] at this
      · by_cases h3 : m ≤ 220
        · have := batch_3 ⟨m - 191, by omega⟩
          rwa [show 382 + 2 * (m - 191) = m + m by omega] at this
        · have := batch_4 ⟨m - 221, by omega⟩
          rwa [show 442 + 2 * (m - 221) = m + m by omega] at this
