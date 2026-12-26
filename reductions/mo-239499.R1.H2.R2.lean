import OMAReductions.R_mo_239499_R1
import Mathlib

-- Reduction mo-239499.R1.H2.R2 of step mo-239499.R1.H2
-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2

private theorem candidate_mod_eight {n : ℕ} (hn : n % 2 = 1) :
    (4 + n ^ 2) % 8 = 5 := by
  have h : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private theorem local_neg_one {d N : ℕ} (hd : d ∣ N)
    (hpass : N ∣ 2 ^ ((N - 1) / 2) + 1) :
    (2 : ZMod d) ^ ((N - 1) / 2) = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hpass)
  push_cast at hz
  linear_combination hz

private theorem factor_mod_four {n p : ℕ} (hn : n % 2 = 1) (hp : p.Prime)
    (hdiv : p ∣ 4 + n ^ 2) : p % 4 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hN8 := candidate_mod_eight hn
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(n : ZMod p) / 2, ?_⟩
    field_simp [htwo]
    linear_combination -hz
  have hne3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  omega

private theorem order_dvd_and_mod_eight {n p : ℕ} (hn : n % 2 = 1) (hp : p.Prime)
    (hdiv : p ∣ 4 + n ^ 2) (hpass : 4 + n ^ 2 ∣ 2 ^ ((4 + n ^ 2 - 1) / 2) + 1) :
    orderOf (2 : ZMod p) ∣ n ^ 2 + 3 ∧ orderOf (2 : ZMod p) % 8 = 4 := by
  have hN8 := candidate_mod_eight hn
  have hneg := local_neg_one hdiv hpass
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hdvd : orderOf (2 : ZMod p) ∣ n ^ 2 + 3 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show n ^ 2 + 3 = (4 + n ^ 2 - 1) / 2 * 2 by omega, pow_mul, hneg, neg_one_sq]
  have hnot : ¬ orderOf (2 : ZMod p) ∣ (4 + n ^ 2 - 1) / 2 := by
    intro hd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [hneg] at h1
    have h0 : (2 : ZMod p) = 0 := by linear_combination -h1
    exact htwo h0
  refine ⟨hdvd, ?_⟩
  set d := orderOf (2 : ZMod p)
  set k := (n ^ 2 + 3) / 4
  have hk_odd : k % 2 = 1 := by omega
  have h4k : n ^ 2 + 3 = 4 * k := by omega
  have h2k : (4 + n ^ 2 - 1) / 2 = 2 * k := by omega
  rw [h4k] at hdvd
  rw [h2k] at hnot
  have hnot8 : ¬ 8 ∣ d := by
    intro h8
    have := Nat.mod_eq_zero_of_dvd (h8.trans hdvd)
    omega
  have h4 : 4 ∣ d := by
    by_contra hnot4
    have hcase : d % 2 = 1 ∨ d % 4 = 2 := by omega
    rcases hcase with hodd | h2
    · have hcop : Nat.Coprime d 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have hdvd' : d ∣ 2 * (2 * k) := by rwa [show 2 * (2 * k) = 4 * k by omega]
      have : d ∣ 2 * k := hcop.dvd_of_dvd_mul_left hdvd'
      exact hnot this
    · obtain ⟨u, hu⟩ : ∃ u, d = 2 * u := ⟨d / 2, by omega⟩
      have hu_odd : u % 2 = 1 := by omega
      have hu_dvd : u ∣ 2 * k := by
        rw [hu, show 4 * k = 2 * (2 * k) by omega] at hdvd
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd
      have hcop : Nat.Coprime u 2 := by
        rw [Nat.coprime_comm]
        exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      have huk : u ∣ k := hcop.dvd_of_dvd_mul_left hu_dvd
      have hdk : d ∣ 2 * k := by
        rw [hu]
        exact Nat.mul_dvd_mul_left 2 huk
      exact hnot hdk
  omega

private theorem valid_odd_part_of_dvd_sq_add_three {n m : ℕ} (hm : m % 2 = 1)
    (hd : m ∣ n ^ 2 + 3) :
    ¬ 9 ∣ m ∧ ∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1 := by
  refine ⟨?_, ?_⟩
  · intro h9
    have hmod : (n ^ 2 + 3) % 9 = 0 := Nat.mod_eq_zero_of_dvd (h9.trans hd)
    rw [Nat.add_mod, Nat.pow_mod] at hmod
    have hr : n % 9 < 9 := Nat.mod_lt n (by decide)
    interval_cases (n % 9) <;> norm_num at hmod
  · intro r hr hrm
    have hrd : r ∣ n ^ 2 + 3 := hrm.trans hd
    have hr2 : r ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd hrm
      omega
    by_cases hr3 : r = 3
    · exact Or.inl hr3
    · right
      have hr_not_dvd3 : r % 3 ≠ 0 := by
        intro h0
        have h3r : 3 ∣ r := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp h3r
        exact hr3 this.symm
      by_contra hne1
      have hrmod3 : r % 3 = 2 := by omega
      let _ : Fact r.Prime := ⟨hr⟩
      have h3ne0 : (3 : ZMod r) ≠ 0 := by
        intro h
        have h3d := (ZMod.natCast_eq_zero_iff 3 r).mp (by simpa using h)
        have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).mp h3d
        exact hr3 this
      have hneg3ne0 : ((-3 : ℤ) : ZMod r) ≠ 0 := by
        push_cast
        exact neg_ne_zero.mpr h3ne0
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
      push_cast at hz
      have hsq : IsSquare ((-3 : ℤ) : ZMod r) := by
        refine ⟨(n : ZMod r), ?_⟩
        push_cast
        linear_combination -hz
      have hleg1 : legendreSym r (-3) = 1 :=
        (legendreSym.eq_one_iff r hneg3ne0).mpr hsq
      have hleg_neg : legendreSym r (-3) = ZMod.χ₄ r * legendreSym r 3 :=
        legendreSym.at_neg hr2 3
      have hleg3r : legendreSym 3 (r : ℤ) = -1 := by
        have hcast : ((r : ℤ) : ZMod 3) = (2 : ZMod 3) := by
          have := (ZMod.natCast_eq_natCast_iff r 2 3).mpr (by simpa [Nat.ModEq] using hrmod3)
          simpa using this
        change quadraticChar (ZMod 3) ((r : ℤ) : ZMod 3) = -1
        rw [hcast]
        decide
      have hodd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
      have hmod4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
      rcases hmod4 with h1 | h3
      · have hchi : ZMod.χ₄ (r : ZMod 4) = 1 := by
          have hcast : (r : ZMod 4) = 1 :=
            (ZMod.natCast_eq_natCast_iff r 1 4).mpr (by simpa [Nat.ModEq] using h1)
          rw [hcast]
          decide
        have hqr : legendreSym r 3 = legendreSym 3 r :=
          (legendreSym.quadratic_reciprocity_one_mod_four (p := r) (q := 3) h1 (by decide)).symm
        rw [hqr, hleg3r, hchi] at hleg_neg
        omega
      · have hchi : ZMod.χ₄ (r : ZMod 4) = -1 := by
          have hcast : (r : ZMod 4) = 3 :=
            (ZMod.natCast_eq_natCast_iff r 3 4).mpr (by simpa [Nat.ModEq] using h3)
          rw [hcast]
          decide
        have hqr : legendreSym r 3 = -legendreSym 3 r :=
          legendreSym.quadratic_reciprocity_three_mod_four (p := 3) (q := r) (by decide) h3
        rw [hqr, hleg3r, hchi] at hleg_neg
        omega

private theorem order_dvd_cofactor_sub_one {N p : ℕ} (hN : N % 2 = 1) (hp : p.Prime)
    (hdiv : p ∣ N) (hdvd : orderOf (2 : ZMod p) ∣ N - 1) :
    orderOf (2 : ZMod p) ∣ N / p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hdiv
    omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have := hp.two_le
    omega
  have hfermat : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
  have hmul : p * (N / p) = N := Nat.mul_div_cancel' hdiv
  have hpos : 1 ≤ N / p :=
    Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hmul; omega)
  have hpmul : orderOf (2 : ZMod p) ∣ (p - 1) * (N / p) :=
    dvd_mul_of_dvd_left hfermat (N / p)
  have hsub := Nat.dvd_sub hdvd hpmul
  have heq : N - 1 - (p - 1) * (N / p) = N / p - 1 := by
    have hp1 : 1 ≤ p := hp.one_le
    have hmul' : (p - 1) * (N / p) + N / p = N := by
      calc (p - 1) * (N / p) + N / p = (p - 1 + 1) * (N / p) := by ring
        _ = p * (N / p) := by rw [Nat.sub_add_cancel hp1]
        _ = N := hmul
    omega
  rwa [heq] at hsub

private theorem prime_dvd_two_pow_add_one {p m : ℕ} (hp : p.Prime)
    (hord : orderOf (2 : ZMod p) % 8 = 4) (hm : m % 2 = 1)
    (hdvd : orderOf (2 : ZMod p) ∣ 4 * m) :
    p ∣ 2 ^ (2 * m) + 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  set d := orderOf (2 : ZMod p)
  set mp := d / 4
  have hd_eq : d = 4 * mp := by omega
  have hmp_pos : 0 < mp := by omega
  have hmp_dvd : mp ∣ m := by
    rw [hd_eq] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hdvd
  obtain ⟨t, ht⟩ := hmp_dvd
  have ht_odd : Odd t := by
    rw [Nat.odd_iff]
    by_contra h
    have h2t : 2 ∣ t := Nat.dvd_of_mod_eq_zero (by omega)
    have h2m : 2 ∣ m := ht ▸ dvd_mul_of_dvd_right h2t mp
    have := Nat.mod_eq_zero_of_dvd h2m
    omega
  have hsq : ((2 : ZMod p) ^ (2 * mp)) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * mp * 2 = d by omega]
    exact pow_orderOf_eq_one (2 : ZMod p)
  have hne1 : (2 : ZMod p) ^ (2 * mp) ≠ 1 := by
    intro h1
    have hle := orderOf_le_of_pow_eq_one (by omega : 0 < 2 * mp) h1
    omega
  have hneg1 : (2 : ZMod p) ^ (2 * mp) = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left hne1
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [show 2 * m = (2 * mp) * t by rw [ht]; ring, pow_mul, hneg1, ht_odd.neg_one_pow, neg_add_cancel]

private theorem repeated_prime_wieferich {N p : ℕ} (hodd : N % 2 = 1) (hp : p.Prime)
    (hsq : p ^ 2 ∣ N) (hpass : N ∣ 2 ^ ((N - 1) / 2) + 1) :
    (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have hdiv : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
  have hc : Nat.Coprime 2 (p ^ 2) := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have := Nat.mod_eq_zero_of_dvd (hd.trans hsq)
    omega
  let d := orderOf (2 : ZMod (p ^ 2))
  have hN : d ∣ N - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show N - 1 = (N - 1) / 2 * 2 by omega, pow_mul, local_neg_one hsq hpass, neg_one_sq]
  have hphi : d ∣ p * (p - 1) := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
    push_cast at he
    have he' := orderOf_dvd_of_pow_eq_one he
    simpa [d, Nat.totient_prime_pow_succ hp 1] using he'
  have hcop : Nat.Coprime p (N - 1) := hp.coprime_iff_not_dvd.mpr fun hd => by
    have hone := Nat.dvd_sub hdiv hd
    rw [show N - (N - 1) = 1 by omega] at hone
    exact hp.not_dvd_one hone
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((Nat.Coprime.of_dvd_right hN hcop).symm.dvd_of_dvd_mul_left hphi)

private theorem split_composite {m : ℕ} (hm : 2 ≤ m) (hprime : ¬ m.Prime) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a * b = m := by
  obtain ⟨a, b, ha, hb, he⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp hprime
  refine ⟨a, b, ?_, ?_, he⟩
  · by_contra! h
    have hz : a = 0 ∨ a = 1 := by omega
    rcases hz with rfl | rfl <;> simp_all
  · by_contra! h
    have hz : b = 0 ∨ b = 1 := by omega
    rcases hz with rfl | rfl <;> simp_all

/-- Semiprimes `p * q = 4 + n ^ 2` with small order-lcm odd part `m ≤ 79`. -/
def H1 : Prop := ∀ m p q n : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) → m ≤ 79 →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  p ∣ 2 ^ (2 * m) + 1 → q ∣ 2 ^ (2 * m) + 1 →
  p * q ≠ 4 + n ^ 2

/-- Semiprimes `p * q = 4 + n ^ 2` with large order-lcm odd part `79 < m`. -/
def H2 : Prop := ∀ m p q n : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) → 79 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  p ∣ 2 ^ (2 * m) + 1 → q ∣ 2 ^ (2 * m) + 1 →
  p * q ≠ 4 + n ^ 2

/-- No prime `p ≤ 10000` with `p % 4 = 1` and `p ≠ 1093` is a base-2 Wieferich prime. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → p ≤ 10000 → p % 4 = 1 → p ≠ 1093 →
  (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1

/-- Composites with at least three prime factors (with multiplicity), carrying full
order-admissibility, quadratic-reciprocity, cofactor, and Wieferich constraints. -/
def H4 : Prop := ∀ n a b c : ℕ, n % 2 = 1 →
  2 ≤ a → 2 ≤ b → 2 ≤ c → 4 + n ^ 2 = a * b * c →
  (∀ p : ℕ, p.Prime → p ∣ 4 + n ^ 2 →
    p % 4 = 1 ∧
    orderOf (2 : ZMod p) % 8 = 4 ∧
    ¬ 9 ∣ orderOf (2 : ZMod p) / 4 ∧
    (∀ r : ℕ, r.Prime → r ∣ orderOf (2 : ZMod p) / 4 → r = 3 ∨ r % 3 = 1) ∧
    orderOf (2 : ZMod p) ∣ n ^ 2 + 3 ∧
    orderOf (2 : ZMod p) ∣ (4 + n ^ 2) / p - 1) →
  (∀ p : ℕ, p.Prime → p ^ 2 ∣ 4 + n ^ 2 →
    (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 ∧ (p = 1093 ∨ 10000 < p)) →
  ¬ (4 + n ^ 2 ∣ 2 ^ ((4 + n ^ 2 - 1) / 2) + 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_239499_R1.H2 := by
  intro hsemi_small hsemi_large hwieferich hthree n hn
  dsimp only
  intro _ hpass
  let N := 4 + n ^ 2
  change N ∣ 2 ^ ((N - 1) / 2) + 1 at hpass
  change N.Prime
  have hN8 : N % 8 = 5 := candidate_mod_eight hn
  have hNodd : N % 2 = 1 := by omega
  have hNge : 2 ≤ N := by dsimp [N]; omega
  have hadm : ∀ p : ℕ, p.Prime → p ∣ N →
      p % 4 = 1 ∧
      orderOf (2 : ZMod p) % 8 = 4 ∧
      ¬ 9 ∣ orderOf (2 : ZMod p) / 4 ∧
      (∀ r : ℕ, r.Prime → r ∣ orderOf (2 : ZMod p) / 4 → r = 3 ∨ r % 3 = 1) ∧
      orderOf (2 : ZMod p) ∣ n ^ 2 + 3 ∧
      orderOf (2 : ZMod p) ∣ N / p - 1 := by
    intro p hp hdiv
    have h4 := factor_mod_four hn hp hdiv
    obtain ⟨hdvd, h8⟩ := order_dvd_and_mod_eight hn hp hdiv hpass
    obtain ⟨h9, hr3⟩ := valid_odd_part_of_dvd_sq_add_three
      (by omega : (orderOf (2 : ZMod p) / 4) % 2 = 1)
      ((Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero (by omega : orderOf (2 : ZMod p) % 4 = 0))).trans hdvd)
    have hcof := order_dvd_cofactor_sub_one hNodd hp hdiv
      (by rw [show N - 1 = n ^ 2 + 3 by dsimp [N]; omega]; exact hdvd)
    exact ⟨h4, h8, h9, hr3, hdvd, hcof⟩
  by_contra hcomp
  obtain ⟨a, b, ha, hb, hab⟩ := split_composite hNge hcomp
  have handle_semi : ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q → p * q = N → False := by
    intro p q hp hq hpq hmul
    have hpN : p ∣ N := hmul ▸ dvd_mul_right p q
    have hqN : q ∣ N := hmul ▸ dvd_mul_left q p
    obtain ⟨hp4, hdp8, _, _, hdp_sq, hdp_cof⟩ := hadm p hp hpN
    obtain ⟨hq4, hdq8, _, _, hdq_sq, hdq_cof⟩ := hadm q hq hqN
    have hpltq : p < q := by
      rcases lt_or_eq_of_le hpq with hlt | rfl
      · exact hlt
      · have hsq : p ^ 2 = 4 + n ^ 2 := by simpa [N, pow_two] using hmul
        have hnp : n < p := by nlinarith
        have hle : (n + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hnp 2
        have hn_pos : 1 ≤ n := by omega
        have hn1 : n = 1 := by nlinarith
        subst hn1
        have hp2 : p ^ 2 = 5 := by omega
        have hp3 : p ≤ 2 := by nlinarith
        interval_cases p <;> norm_num at hp2
    have hmod8_ne : p % 8 ≠ q % 8 := by
      intro heq
      have hmul8 : (p * q) % 8 = 5 := by rwa [hmul]
      rw [Nat.mul_mod] at hmul8
      have hcase : p % 8 = 1 ∨ p % 8 = 5 := by omega
      rcases hcase with h1 | h5
      · rw [← heq, h1] at hmul8; norm_num at hmul8
      · rw [← heq, h5] at hmul8; norm_num at hmul8
    set dp := orderOf (2 : ZMod p)
    set dq := orderOf (2 : ZMod q)
    set L := Nat.lcm dp dq
    have hL_dvd_sq : L ∣ n ^ 2 + 3 := Nat.lcm_dvd hdp_sq hdq_sq
    have h4_L : 4 ∣ L :=
      (Nat.dvd_of_mod_eq_zero (by omega : dp % 4 = 0)).trans (Nat.dvd_lcm_left dp dq)
    have hnot8_L : ¬ 8 ∣ L := by
      intro h8
      have := Nat.mod_eq_zero_of_dvd (h8.trans hL_dvd_sq)
      omega
    have hL8 : L % 8 = 4 := by omega
    set m := L / 4
    have h4m : 4 * m = L := by omega
    have hm_odd : m % 2 = 1 := by omega
    obtain ⟨hm9, hmr3⟩ := valid_odd_part_of_dvd_sq_add_three hm_odd
      ((by rw [← h4m]; exact dvd_mul_left m 4 : m ∣ L).trans hL_dvd_sq)
    have hNdivp : N / p = q := by
      rw [← hmul, Nat.mul_div_cancel_left q hp.pos]
    have hNdivq : N / q = p := by
      rw [← hmul, Nat.mul_div_cancel p hq.pos]
    have hdp_p : dp ∣ p - 1 := by
      let _ : Fact p.Prime := ⟨hp⟩
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        have := hp.two_le
        omega
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
    have hdq_q : dq ∣ q - 1 := by
      let _ : Fact q.Prime := ⟨hq⟩
      have htwo : (2 : ZMod q) ≠ 0 := by
        intro h
        have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        have := hq.two_le
        omega
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one htwo)
    have h4m_p : 4 * m ∣ p - 1 := by
      rw [h4m]
      exact Nat.lcm_dvd hdp_p (by rwa [hNdivq] at hdq_cof)
    have h4m_q : 4 * m ∣ q - 1 := by
      rw [h4m]
      exact Nat.lcm_dvd (by rwa [hNdivp] at hdp_cof) hdq_q
    have hp_pow : p ∣ 2 ^ (2 * m) + 1 :=
      prime_dvd_two_pow_add_one hp hdp8 hm_odd (h4m ▸ Nat.dvd_lcm_left dp dq)
    have hq_pow : q ∣ 2 ^ (2 * m) + 1 :=
      prime_dvd_two_pow_add_one hq hdq8 hm_odd (h4m ▸ Nat.dvd_lcm_right dp dq)
    rcases le_or_gt m 79 with hle | hgt
    · exact hsemi_small m p q n hn hm_odd hm9 hmr3 hle hp hq hpltq hmod8_ne h4m_p h4m_q hp_pow hq_pow hmul
    · exact hsemi_large m p q n hn hm_odd hm9 hmr3 hgt hp hq hp4 hq4 hdp8 hdq8 hpltq hmod8_ne h4m_p h4m_q hp_pow hq_pow hmul
  have hwief_all : ∀ p : ℕ, p.Prime → p ^ 2 ∣ N →
      (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 ∧ (p = 1093 ∨ 10000 < p) := by
    intro p hp hsq
    have hpN : p ∣ N := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hsq
    have hw := repeated_prime_wieferich hNodd hp hsq hpass
    refine ⟨hw, ?_⟩
    by_cases h1093 : p = 1093
    · exact Or.inl h1093
    · right
      by_contra! hle
      exact hwieferich p hp hle (hadm p hp hpN).1 h1093 hw
  by_cases hpa : a.Prime
  · by_cases hpb : b.Prime
    · rcases le_total a b with hle | hle
      · exact handle_semi a b hpa hpb hle hab
      · exact handle_semi b a hpb hpa hle (mul_comm b a ▸ hab)
    · obtain ⟨u, v, hu, hv, huv⟩ := split_composite hb hpb
      exact hthree n a u v hn ha hu hv (by rw [mul_assoc, huv]; exact hab.symm) hadm hwief_all hpass
  · obtain ⟨u, v, hu, hv, huv⟩ := split_composite ha hpa
    exact hthree n u v b hn hu hv hb (by rw [huv]; exact hab.symm) hadm hwief_all hpass

end OMA.R_mo_239499_R1_H2_R2
