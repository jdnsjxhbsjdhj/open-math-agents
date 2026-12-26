import OMAReductions.R_OeisA234360_conjecture_3_R1_H2_R1

-- Step OeisA234360.conjecture_3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA234360.conjecture_3.R1.H2.R1
-- Credit: @Stewasev
-- H1 := ∀ n : ℕ, 60 < n → n ≤ 360 → ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1)

namespace OMA.A234360c3H1

def powMod16 (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => 1 % m
  | fuel + 1, e, m =>
    if e = 0 then 1 % m
    else
      let h := powMod16 a fuel (e / 16) m
      let s1 := (h * h) % m
      let s2 := (s1 * s1) % m
      let s3 := (s2 * s2) % m
      let s4 := (s3 * s3) % m
      (s4 * (a ^ (e % 16) % m)) % m

lemma powMod16_eq (a m : ℕ) : ∀ fuel e : ℕ, e < 16 ^ fuel → powMod16 a fuel e m = a ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powMod16]
  | fuel + 1, e, he => by
    unfold powMod16
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hlt : e / 16 < 16 ^ fuel := by
        have : 16 ^ (fuel + 1) = 16 * 16 ^ fuel := by ring
        omega
      rw [powMod16_eq a m fuel (e / 16) hlt]
      have hs1 : (a ^ (e / 16) % m * (a ^ (e / 16) % m)) % m = a ^ (2 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add, two_mul]
      have hs2 : (a ^ (2 * (e / 16)) % m * (a ^ (2 * (e / 16)) % m)) % m = a ^ (4 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]; ring_nf
      have hs3 : (a ^ (4 * (e / 16)) % m * (a ^ (4 * (e / 16)) % m)) % m = a ^ (8 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]; ring_nf
      have hs4 : (a ^ (8 * (e / 16)) % m * (a ^ (8 * (e / 16)) % m)) % m = a ^ (16 * (e / 16)) % m := by
        rw [← Nat.mul_mod, ← pow_add]; ring_nf
      rw [hs1, hs2, hs3, hs4, ← Nat.mul_mod, ← pow_add]
      have hdiv : 16 * (e / 16) + e % 16 = e := Nat.div_add_mod e 16
      rw [hdiv]

lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ l : List ℕ, q ∣ l.prod → ∃ x ∈ l, q ∣ x
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hq.two_le; omega)
  | x :: xs, h => by
    simp only [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hx | hxs
    · exact ⟨x, by simp, hx⟩
    · rcases prime_dvd_list_prod hq xs hxs with ⟨y, hy, hqy⟩
      exact ⟨y, by simp [hy], hqy⟩

lemma prime_of_lucas (p a fuel : ℕ) (hp : 1 < p) (hfuel : p - 1 < 16 ^ fuel)
    (hfermat : powMod16 a fuel (p - 1) p = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ∣ p - 1 → powMod16 a fuel ((p - 1) / q) p ≠ 1) :
    Nat.Prime p := by
  have : NeZero p := ⟨by omega⟩
  rw [powMod16_eq a p fuel (p - 1) hfuel] at hfermat
  have hcop : Nat.Coprime a p := by
    by_contra hnc
    have hg : 1 < Nat.gcd a p := by
      have hpos : 0 < Nat.gcd a p := Nat.gcd_pos_of_pos_right a (by omega)
      unfold Nat.Coprime at hnc; omega
    have h1 : Nat.gcd a p ∣ a ^ (p - 1) := dvd_pow (Nat.gcd_dvd_left a p) (by omega)
    have h2 : Nat.gcd a p ∣ p := Nat.gcd_dvd_right a p
    have h3 : Nat.gcd a p ∣ a ^ (p - 1) % p := (Nat.dvd_mod_iff h2).mpr h1
    rw [hfermat] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : ∀ e : ℕ, ((u ^ e : (ZMod p)ˣ) : ZMod p) = (a ^ e : ℕ) := by
    intro e
    simp [u, ZMod.coe_unitOfCoprime]
  have hup1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    rw [hu_pow, Units.val_one]
    have hmod : ((a ^ (p - 1) : ℕ) : ZMod p) = ((a ^ (p - 1) % p : ℕ) : ZMod p) := by
      rw [ZMod.natCast_mod]
    rw [hmod, hfermat, Nat.cast_one]
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hup1
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hord_dvd) hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm1 : 1 < m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hm; omega
      · rcases eq_or_ne m 1 with rfl | hm1
        · simp at hm; omega
        · omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hqp : q ∣ p - 1 := hm ▸ dvd_mul_of_dvd_right hqm _
    have hord_div : orderOf u ∣ (p - 1) / q := by
      obtain ⟨r, rfl⟩ := hqm
      have hre : p - 1 = q * (orderOf u * r) := by rw [hm]; ring
      rw [hre, Nat.mul_div_cancel_left _ hq.pos]
      exact dvd_mul_right _ _
    have h1 : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_div
    have h1z : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = 1 := by
      rw [← hu_pow, h1, Units.val_one]
    have hmod1 : a ^ ((p - 1) / q) % p = 1 := by
      have : ((a ^ ((p - 1) / q) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        rw [ZMod.natCast_mod, h1z, Nat.cast_one]
      have hlt1 : a ^ ((p - 1) / q) % p < p := Nat.mod_lt _ (by omega)
      exact (ZMod.val_natCast_of_lt hlt1).symm.trans
        ((congrArg ZMod.val this).trans (ZMod.val_natCast_of_lt hp))
    have hfuelq : (p - 1) / q < 16 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    exact hdiv q hq hqp (by rw [powMod16_eq a p fuel _ hfuelq]; exact hmod1)
  have hle : p - 1 ≤ p.totient := by
    rw [← hord_eq, ← ZMod.card_units_eq_totient]
    exact orderOf_le_card_univ
  by_contra hnp
  obtain ⟨d, hd_dvd, hd1, hdp⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hnp
  have hsub : (Finset.range p).filter (Nat.Coprime p) ⊆ ((Finset.range p).erase 0).erase d := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase] at hx ⊢
    refine ⟨?_, ?_, hx.1⟩
    · intro hxd
      rw [hxd] at hx
      have hgd : d ∣ Nat.gcd p d := Nat.dvd_gcd hd_dvd (dvd_refl d)
      rw [hx.2.gcd_eq_one] at hgd
      have := Nat.le_of_dvd (by decide) hgd; omega
    · intro hx0
      rw [hx0] at hx
      have : Nat.Coprime p 0 := hx.2
      simp only [Nat.coprime_zero_right] at this
      omega
  have hcard : p.totient ≤ (((Finset.range p).erase 0).erase d).card := by
    rw [Nat.totient]
    exact Finset.card_le_card hsub
  have hd_mem : d ∈ (Finset.range p).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]
    exact ⟨by omega, hdp⟩
  have h0_mem : 0 ∈ Finset.range p := by simp; omega
  rw [Finset.card_erase_of_mem hd_mem, Finset.card_erase_of_mem h0_mem, Finset.card_range] at hcard
  omega

lemma prime_of_facs (k u a fuel : ℕ) (qs : List (ℕ × ℕ))
    (hk : 0 < k)
    (hfuel : k * (k + 1) ^ u < 16 ^ fuel)
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = k * (k + 1))
    (hprimes : ∀ x ∈ qs, x.1.Prime)
    (hfermat : powMod16 a fuel (k * (k + 1) ^ u) (k * (k + 1) ^ u + 1) = 1)
    (hchecks : ∀ x ∈ qs, powMod16 a fuel (k * (k + 1) ^ u / x.1) (k * (k + 1) ^ u + 1) ≠ 1) :
    Nat.Prime (k * (k + 1) ^ u + 1) := by
  have hpos : 0 < k * (k + 1) ^ u := Nat.mul_pos hk (pow_pos (Nat.succ_pos k) u)
  apply prime_of_lucas (k * (k + 1) ^ u + 1) a fuel (by omega) (by simpa using hfuel)
  · simpa using hfermat
  · intro q hq hqdvd
    simp only [Nat.add_sub_cancel] at hqdvd ⊢
    have hqkk : q ∣ k * (k + 1) := by
      rcases hq.dvd_mul.mp hqdvd with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right (hq.dvd_of_dvd_pow h2) _
    rw [← hprod] at hqkk
    rcases prime_dvd_list_prod hq _ hqkk with ⟨y, hy, hqy⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hqx1 : q ∣ x.1 := hq.dvd_of_dvd_pow hqy
    have hqeq : q = x.1 := (Nat.prime_dvd_prime_iff_eq hq (hprimes x hx)).mp hqx1
    rw [hqeq]
    exact hchecks x hx

theorem key (n k u a fuel : ℕ) (qs : List (ℕ × ℕ))
    (h1 : 0 < k := by decide) (h2 : k < n := by decide)
    (hu : (n - k).totient = u := by decide)
    (hfuel : k * (k + 1) ^ u < 16 ^ fuel := by decide)
    (hprod : (qs.map (fun x => x.1 ^ x.2)).prod = k * (k + 1) := by decide)
    (hprimes : ∀ x ∈ qs, x.1.Prime := by decide)
    (hfermat : powMod16 a fuel (k * (k + 1) ^ u) (k * (k + 1) ^ u + 1) = 1 := by decide)
    (hchecks : ∀ x ∈ qs, powMod16 a fuel (k * (k + 1) ^ u / x.1) (k * (k + 1) ^ u + 1) ≠ 1 := by decide) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) :=
  ⟨k, h1, h2, hu ▸ prime_of_facs k u a fuel qs h1 hfuel hprod hprimes hfermat hchecks⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma block_0 (n : ℕ) (hlo : 60 < n) (hhi : n ≤ 110) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  interval_cases n
  · exact key 61 59 1 7 4 [(2, 2), (3, 1), (5, 1), (59, 1)]
  · exact key 62 2 16 2 8 [(2, 1), (3, 1)]
  · exact key 63 62 1 2 4 [(2, 1), (3, 2), (7, 1), (31, 1)]
  · exact key 64 62 1 2 4 [(2, 1), (3, 2), (7, 1), (31, 1)]
  · exact key 65 55 4 3 9 [(2, 3), (5, 1), (7, 1), (11, 1)]
  · exact key 66 16 20 3 23 [(2, 4), (17, 1)]
  · exact key 67 66 1 3 5 [(2, 1), (3, 1), (11, 1), (67, 1)]
  · exact key 68 66 1 3 5 [(2, 1), (3, 1), (11, 1), (67, 1)]
  · exact key 69 60 6 2 12 [(2, 2), (3, 1), (5, 1), (61, 1)]
  · exact key 70 69 1 3 5 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]
  · exact key 71 69 1 3 5 [(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]
  · exact key 72 71 1 19 5 [(2, 3), (3, 2), (71, 1)]
  · exact key 73 71 1 19 5 [(2, 3), (3, 2), (71, 1)]
  · exact key 74 62 4 3 9 [(2, 1), (3, 2), (7, 1), (31, 1)]
  · exact key 75 70 4 7 9 [(2, 1), (5, 1), (7, 1), (71, 1)]
  · exact key 76 75 1 2 5 [(2, 2), (3, 1), (5, 2), (19, 1)]
  · exact key 77 75 1 2 5 [(2, 2), (3, 1), (5, 2), (19, 1)]
  · exact key 78 77 1 3 5 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]
  · exact key 79 77 1 3 5 [(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]
  · exact key 80 78 1 3 5 [(2, 1), (3, 1), (13, 1), (79, 1)]
  · exact key 81 80 1 7 5 [(2, 4), (3, 4), (5, 1)]
  · exact key 82 80 1 7 5 [(2, 4), (3, 4), (5, 1)]
  · exact key 83 79 2 6 6 [(2, 4), (5, 1), (79, 1)]
  · exact key 84 74 4 3 9 [(2, 1), (3, 1), (5, 2), (37, 1)]
  · exact key 85 79 2 6 6 [(2, 4), (5, 1), (79, 1)]
  · exact key 86 82 2 2 6 [(2, 1), (41, 1), (83, 1)]
  · exact key 87 79 4 6 9 [(2, 4), (5, 1), (79, 1)]
  · exact key 88 82 2 2 6 [(2, 1), (41, 1), (83, 1)]
  · exact key 89 79 4 6 9 [(2, 4), (5, 1), (79, 1)]
  · exact key 90 89 1 14 5 [(2, 1), (3, 2), (5, 1), (89, 1)]
  · exact key 91 89 1 14 5 [(2, 1), (3, 2), (5, 1), (89, 1)]
  · exact key 92 90 1 17 5 [(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]
  · exact key 93 89 2 6 6 [(2, 1), (3, 2), (5, 1), (89, 1)]
  · exact key 94 88 2 3 6 [(2, 3), (11, 1), (89, 1)]
  · exact key 95 89 2 6 6 [(2, 1), (3, 2), (5, 1), (89, 1)]
  · exact key 96 92 2 2 6 [(2, 2), (3, 1), (23, 1), (31, 1)]
  · exact key 97 89 4 7 10 [(2, 1), (3, 2), (5, 1), (89, 1)]
  · exact key 98 92 2 2 6 [(2, 2), (3, 1), (23, 1), (31, 1)]
  · exact key 99 95 2 14 6 [(2, 5), (3, 1), (5, 1), (19, 1)]
  · exact key 100 99 1 2 5 [(2, 2), (3, 2), (5, 2), (11, 1)]
  · exact key 101 99 1 2 5 [(2, 2), (3, 2), (5, 2), (11, 1)]
  · exact key 102 101 1 3 5 [(2, 1), (3, 1), (17, 1), (101, 1)]
  · exact key 103 101 1 3 5 [(2, 1), (3, 1), (17, 1), (101, 1)]
  · exact key 104 98 2 2 6 [(2, 1), (3, 2), (7, 2), (11, 1)]
  · exact key 105 99 2 7 6 [(2, 2), (3, 2), (5, 2), (11, 1)]
  · exact key 106 105 1 2 5 [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]
  · exact key 107 105 1 2 5 [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]
  · exact key 108 93 8 7 16 [(2, 1), (3, 1), (31, 1), (47, 1)]
  · exact key 109 103 2 3 7 [(2, 3), (13, 1), (103, 1)]
  · exact key 110 99 10 13 20 [(2, 2), (3, 2), (5, 2), (11, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma block_1 (n : ℕ) (hlo : 110 < n) (hhi : n ≤ 160) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  interval_cases n
  · exact key 111 110 1 2 5 [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]
  · exact key 112 110 1 2 5 [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]
  · exact key 113 111 1 13 5 [(2, 4), (3, 1), (7, 1), (37, 1)]
  · exact key 114 110 2 3 7 [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]
  · exact key 115 109 2 3 7 [(2, 1), (5, 1), (11, 1), (109, 1)]
  · exact key 116 110 2 3 7 [(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]
  · exact key 117 114 2 2 7 [(2, 1), (3, 1), (5, 1), (19, 1), (23, 1)]
  · exact key 118 117 1 5 5 [(2, 1), (3, 2), (13, 1), (59, 1)]
  · exact key 119 117 1 5 5 [(2, 1), (3, 2), (13, 1), (59, 1)]
  · exact key 120 119 1 19 5 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]
  · exact key 121 119 1 19 5 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]
  · exact key 122 119 2 26 7 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]
  · exact key 123 117 2 6 7 [(2, 1), (3, 2), (13, 1), (59, 1)]
  · exact key 124 120 2 19 7 [(2, 3), (3, 1), (5, 1), (11, 2)]
  · exact key 125 119 2 26 7 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]
  · exact key 126 120 2 19 7 [(2, 3), (3, 1), (5, 1), (11, 2)]
  · exact key 127 123 2 11 7 [(2, 2), (3, 1), (31, 1), (41, 1)]
  · exact key 128 117 10 11 20 [(2, 1), (3, 2), (13, 1), (59, 1)]
  · exact key 129 123 2 11 7 [(2, 2), (3, 1), (31, 1), (41, 1)]
  · exact key 130 125 4 26 10 [(2, 1), (3, 2), (5, 3), (7, 1)]
  · exact key 131 120 10 7 21 [(2, 3), (3, 1), (5, 1), (11, 2)]
  · exact key 132 131 1 7 5 [(2, 2), (3, 1), (11, 1), (131, 1)]
  · exact key 133 131 1 7 5 [(2, 2), (3, 1), (11, 1), (131, 1)]
  · exact key 134 120 6 34 14 [(2, 3), (3, 1), (5, 1), (11, 2)]
  · exact key 135 132 2 2 7 [(2, 2), (3, 1), (7, 1), (11, 1), (19, 1)]
  · exact key 136 132 2 2 7 [(2, 2), (3, 1), (7, 1), (11, 1), (19, 1)]
  · exact key 137 134 2 19 7 [(2, 1), (3, 3), (5, 1), (67, 1)]
  · exact key 138 132 2 2 7 [(2, 2), (3, 1), (7, 1), (11, 1), (19, 1)]
  · exact key 139 138 1 3 5 [(2, 1), (3, 1), (23, 1), (139, 1)]
  · exact key 140 138 1 3 5 [(2, 1), (3, 1), (23, 1), (139, 1)]
  · exact key 141 137 2 7 7 [(2, 1), (3, 1), (23, 1), (137, 1)]
  · exact key 142 141 1 3 5 [(2, 1), (3, 1), (47, 1), (71, 1)]
  · exact key 143 141 1 3 5 [(2, 1), (3, 1), (47, 1), (71, 1)]
  · exact key 144 143 1 5 5 [(2, 4), (3, 2), (11, 1), (13, 1)]
  · exact key 145 143 1 5 5 [(2, 4), (3, 2), (11, 1), (13, 1)]
  · exact key 146 104 12 37 23 [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1)]
  · exact key 147 142 4 5 10 [(2, 1), (11, 1), (13, 1), (71, 1)]
  · exact key 148 147 1 5 5 [(2, 2), (3, 1), (7, 2), (37, 1)]
  · exact key 149 147 1 5 5 [(2, 2), (3, 1), (7, 2), (37, 1)]
  · exact key 150 147 2 11 7 [(2, 2), (3, 1), (7, 2), (37, 1)]
  · exact key 151 150 1 3 5 [(2, 1), (3, 1), (5, 2), (151, 1)]
  · exact key 152 150 1 3 5 [(2, 1), (3, 1), (5, 2), (151, 1)]
  · exact key 153 147 2 11 7 [(2, 2), (3, 1), (7, 2), (37, 1)]
  · exact key 154 153 1 2 5 [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]
  · exact key 155 153 1 2 5 [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]
  · exact key 156 155 1 17 5 [(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]
  · exact key 157 155 1 17 5 [(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]
  · exact key 158 146 4 7 10 [(2, 1), (3, 1), (7, 2), (73, 1)]
  · exact key 159 134 20 11 39 [(2, 1), (3, 3), (5, 1), (67, 1)]
  · exact key 160 150 4 6 11 [(2, 1), (3, 1), (5, 2), (151, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma block_2 (n : ℕ) (hlo : 160 < n) (hhi : n ≤ 210) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  interval_cases n
  · exact key 161 153 4 23 11 [(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]
  · exact key 162 161 1 7 5 [(2, 1), (3, 4), (7, 1), (23, 1)]
  · exact key 163 161 1 7 5 [(2, 1), (3, 4), (7, 1), (23, 1)]
  · exact key 164 162 1 5 5 [(2, 1), (3, 4), (163, 1)]
  · exact key 165 164 1 2 5 [(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)]
  · exact key 166 164 1 2 5 [(2, 2), (3, 1), (5, 1), (11, 1), (41, 1)]
  · exact key 167 137 8 5 17 [(2, 1), (3, 1), (23, 1), (137, 1)]
  · exact key 168 167 1 5 5 [(2, 3), (3, 1), (7, 1), (167, 1)]
  · exact key 169 167 1 5 5 [(2, 3), (3, 1), (7, 1), (167, 1)]
  · exact key 170 168 1 15 5 [(2, 3), (3, 1), (7, 1), (13, 2)]
  · exact key 171 151 8 3 18 [(2, 3), (19, 1), (151, 1)]
  · exact key 172 169 2 3 7 [(2, 1), (5, 1), (13, 2), (17, 1)]
  · exact key 173 169 2 3 7 [(2, 1), (5, 1), (13, 2), (17, 1)]
  · exact key 174 173 1 3 5 [(2, 1), (3, 1), (29, 1), (173, 1)]
  · exact key 175 173 1 3 5 [(2, 1), (3, 1), (29, 1), (173, 1)]
  · exact key 176 172 2 2 7 [(2, 2), (43, 1), (173, 1)]
  · exact key 177 176 1 10 5 [(2, 4), (3, 1), (11, 1), (59, 1)]
  · exact key 178 176 1 10 5 [(2, 4), (3, 1), (11, 1), (59, 1)]
  · exact key 179 168 10 23 22 [(2, 3), (3, 1), (7, 1), (13, 2)]
  · exact key 180 175 4 3 11 [(2, 4), (5, 2), (7, 1), (11, 1)]
  · exact key 181 151 8 3 18 [(2, 3), (19, 1), (151, 1)]
  · exact key 182 173 6 7 15 [(2, 1), (3, 1), (29, 1), (173, 1)]
  · exact key 183 180 2 7 7 [(2, 2), (3, 2), (5, 1), (181, 1)]
  · exact key 184 180 2 7 7 [(2, 2), (3, 2), (5, 1), (181, 1)]
  · exact key 185 175 4 3 11 [(2, 4), (5, 2), (7, 1), (11, 1)]
  · exact key 186 180 2 7 7 [(2, 2), (3, 2), (5, 1), (181, 1)]
  · exact key 187 175 4 3 11 [(2, 4), (5, 2), (7, 1), (11, 1)]
  · exact key 188 2 60 3 26 [(2, 1), (3, 1)]
  · exact key 189 188 1 2 5 [(2, 2), (3, 3), (7, 1), (47, 1)]
  · exact key 190 188 1 2 5 [(2, 2), (3, 3), (7, 1), (47, 1)]
  · exact key 191 189 1 12 5 [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]
  · exact key 192 189 2 2 7 [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]
  · exact key 193 192 1 5 5 [(2, 6), (3, 1), (193, 1)]
  · exact key 194 192 1 5 5 [(2, 6), (3, 1), (193, 1)]
  · exact key 195 194 1 3 5 [(2, 1), (3, 1), (5, 1), (13, 1), (97, 1)]
  · exact key 196 194 1 3 5 [(2, 1), (3, 1), (5, 1), (13, 1), (97, 1)]
  · exact key 197 193 2 2 7 [(2, 1), (97, 1), (193, 1)]
  · exact key 198 194 2 3 7 [(2, 1), (3, 1), (5, 1), (13, 1), (97, 1)]
  · exact key 199 193 2 2 7 [(2, 1), (97, 1), (193, 1)]
  · exact key 200 194 2 3 7 [(2, 1), (3, 1), (5, 1), (13, 1), (97, 1)]
  · exact key 201 189 4 26 11 [(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]
  · exact key 202 194 4 3 11 [(2, 1), (3, 1), (5, 1), (13, 1), (97, 1)]
  · exact key 203 200 2 7 7 [(2, 3), (3, 1), (5, 2), (67, 1)]
  · exact key 204 203 1 6 5 [(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)]
  · exact key 205 203 1 6 5 [(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)]
  · exact key 206 200 2 7 7 [(2, 3), (3, 1), (5, 2), (67, 1)]
  · exact key 207 206 1 2 5 [(2, 1), (3, 2), (23, 1), (103, 1)]
  · exact key 208 206 1 2 5 [(2, 1), (3, 2), (23, 1), (103, 1)]
  · exact key 209 203 2 31 7 [(2, 2), (3, 1), (7, 1), (17, 1), (29, 1)]
  · exact key 210 209 1 3 5 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma block_3 (n : ℕ) (hlo : 210 < n) (hhi : n ≤ 260) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  interval_cases n
  · exact key 211 209 1 3 5 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]
  · exact key 212 208 2 3 7 [(2, 4), (11, 1), (13, 1), (19, 1)]
  · exact key 213 210 2 7 7 [(2, 1), (3, 1), (5, 1), (7, 1), (211, 1)]
  · exact key 214 208 2 3 7 [(2, 4), (11, 1), (13, 1), (19, 1)]
  · exact key 215 210 4 2 11 [(2, 1), (3, 1), (5, 1), (7, 1), (211, 1)]
  · exact key 216 215 1 7 5 [(2, 3), (3, 3), (5, 1), (43, 1)]
  · exact key 217 215 1 7 5 [(2, 3), (3, 3), (5, 1), (43, 1)]
  · exact key 218 214 2 22 7 [(2, 1), (5, 1), (43, 1), (107, 1)]
  · exact key 219 218 1 3 5 [(2, 1), (3, 1), (73, 1), (109, 1)]
  · exact key 220 218 1 3 5 [(2, 1), (3, 1), (73, 1), (109, 1)]
  · exact key 221 215 2 19 7 [(2, 3), (3, 3), (5, 1), (43, 1)]
  · exact key 222 210 4 2 11 [(2, 1), (3, 1), (5, 1), (7, 1), (211, 1)]
  · exact key 223 211 4 3 11 [(2, 2), (53, 1), (211, 1)]
  · exact key 224 212 4 5 11 [(2, 2), (3, 1), (53, 1), (71, 1)]
  · exact key 225 99 36 58 63 [(2, 2), (3, 2), (5, 2), (11, 1)]
  · exact key 226 223 2 3 7 [(2, 5), (7, 1), (223, 1)]
  · exact key 227 223 2 3 7 [(2, 5), (7, 1), (223, 1)]
  · exact key 228 225 2 2 7 [(2, 1), (3, 2), (5, 2), (113, 1)]
  · exact key 229 223 2 3 7 [(2, 5), (7, 1), (223, 1)]
  · exact key 230 100 48 2 83 [(2, 2), (5, 2), (101, 1)]
  · exact key 231 225 2 2 7 [(2, 1), (3, 2), (5, 2), (113, 1)]
  · exact key 232 231 1 5 5 [(2, 3), (3, 1), (7, 1), (11, 1), (29, 1)]
  · exact key 233 231 1 5 5 [(2, 3), (3, 1), (7, 1), (11, 1), (29, 1)]
  · exact key 234 118 56 7 100 [(2, 1), (7, 1), (17, 1), (59, 1)]
  · exact key 235 229 2 2 7 [(2, 1), (5, 1), (23, 1), (229, 1)]
  · exact key 236 204 16 6 34 [(2, 2), (3, 1), (5, 1), (17, 1), (41, 1)]
  · exact key 237 236 1 2 5 [(2, 2), (3, 1), (59, 1), (79, 1)]
  · exact key 238 236 1 2 5 [(2, 2), (3, 1), (59, 1), (79, 1)]
  · exact key 239 230 6 11 15 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1)]
  · exact key 240 230 4 6 11 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1)]
  · exact key 241 236 4 6 11 [(2, 2), (3, 1), (59, 1), (79, 1)]
  · exact key 242 230 4 6 11 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1)]
  · exact key 243 235 4 6 11 [(2, 2), (5, 1), (47, 1), (59, 1)]
  · exact key 244 236 4 6 11 [(2, 2), (3, 1), (59, 1), (79, 1)]
  · exact key 245 235 4 6 11 [(2, 2), (5, 1), (47, 1), (59, 1)]
  · exact key 246 245 1 3 5 [(2, 1), (3, 1), (5, 1), (7, 2), (41, 1)]
  · exact key 247 245 1 3 5 [(2, 1), (3, 1), (5, 1), (7, 2), (41, 1)]
  · exact key 248 246 1 3 5 [(2, 1), (3, 1), (13, 1), (19, 1), (41, 1)]
  · exact key 249 241 4 3 11 [(2, 1), (11, 2), (241, 1)]
  · exact key 250 166 24 5 48 [(2, 1), (83, 1), (167, 1)]
  · exact key 251 241 4 3 11 [(2, 1), (11, 2), (241, 1)]
  · exact key 252 244 4 10 11 [(2, 2), (5, 1), (7, 2), (61, 1)]
  · exact key 253 241 4 3 11 [(2, 1), (11, 2), (241, 1)]
  · exact key 254 244 4 10 11 [(2, 2), (5, 1), (7, 2), (61, 1)]
  · exact key 255 252 2 10 7 [(2, 2), (3, 2), (7, 1), (11, 1), (23, 1)]
  · exact key 256 252 2 10 7 [(2, 2), (3, 2), (7, 1), (11, 1), (23, 1)]
  · exact key 257 253 2 2 7 [(2, 1), (11, 1), (23, 1), (127, 1)]
  · exact key 258 252 2 10 7 [(2, 2), (3, 2), (7, 1), (11, 1), (23, 1)]
  · exact key 259 253 2 2 7 [(2, 1), (11, 1), (23, 1), (127, 1)]
  · exact key 260 257 2 2 8 [(2, 1), (3, 1), (43, 1), (257, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma block_4 (n : ℕ) (hlo : 260 < n) (hhi : n ≤ 310) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  interval_cases n
  · exact key 261 257 2 2 8 [(2, 1), (3, 1), (43, 1), (257, 1)]
  · exact key 262 258 2 2 8 [(2, 1), (3, 1), (7, 1), (37, 1), (43, 1)]
  · exact key 263 257 2 2 8 [(2, 1), (3, 1), (43, 1), (257, 1)]
  · exact key 264 258 2 2 8 [(2, 1), (3, 1), (7, 1), (37, 1), (43, 1)]
  · exact key 265 259 2 3 8 [(2, 2), (5, 1), (7, 1), (13, 1), (37, 1)]
  · exact key 266 254 4 6 11 [(2, 1), (3, 1), (5, 1), (17, 1), (127, 1)]
  · exact key 267 266 1 6 6 [(2, 1), (3, 1), (7, 1), (19, 1), (89, 1)]
  · exact key 268 266 1 6 6 [(2, 1), (3, 1), (7, 1), (19, 1), (89, 1)]
  · exact key 269 265 2 2 8 [(2, 1), (5, 1), (7, 1), (19, 1), (53, 1)]
  · exact key 270 258 4 2 12 [(2, 1), (3, 1), (7, 1), (37, 1), (43, 1)]
  · exact key 271 265 2 2 8 [(2, 1), (5, 1), (7, 1), (19, 1), (53, 1)]
  · exact key 272 254 6 6 15 [(2, 1), (3, 1), (5, 1), (17, 1), (127, 1)]
  · exact key 273 272 1 5 6 [(2, 4), (3, 1), (7, 1), (13, 1), (17, 1)]
  · exact key 274 272 1 5 6 [(2, 4), (3, 1), (7, 1), (13, 1), (17, 1)]
  · exact key 275 260 8 2 20 [(2, 2), (3, 2), (5, 1), (13, 1), (29, 1)]
  · exact key 276 273 2 2 8 [(2, 1), (3, 1), (7, 1), (13, 1), (137, 1)]
  · exact key 277 273 2 2 8 [(2, 1), (3, 1), (7, 1), (13, 1), (137, 1)]
  · exact key 278 269 6 47 16 [(2, 1), (3, 3), (5, 1), (269, 1)]
  · exact key 279 278 1 2 6 [(2, 1), (3, 2), (31, 1), (139, 1)]
  · exact key 280 278 1 2 6 [(2, 1), (3, 2), (31, 1), (139, 1)]
  · exact key 281 279 1 11 6 [(2, 3), (3, 2), (5, 1), (7, 1), (31, 1)]
  · exact key 282 278 2 3 8 [(2, 1), (3, 2), (31, 1), (139, 1)]
  · exact key 283 277 2 2 8 [(2, 1), (139, 1), (277, 1)]
  · exact key 284 278 2 3 8 [(2, 1), (3, 2), (31, 1), (139, 1)]
  · exact key 285 267 6 11 16 [(2, 2), (3, 1), (67, 1), (89, 1)]
  · exact key 286 280 2 3 8 [(2, 3), (5, 1), (7, 1), (281, 1)]
  · exact key 287 284 2 2 8 [(2, 2), (3, 1), (5, 1), (19, 1), (71, 1)]
  · exact key 288 287 1 10 6 [(2, 5), (3, 2), (7, 1), (41, 1)]
  · exact key 289 287 1 10 6 [(2, 5), (3, 2), (7, 1), (41, 1)]
  · exact key 290 288 1 7 6 [(2, 5), (3, 2), (17, 2)]
  · exact key 291 290 1 3 6 [(2, 1), (3, 1), (5, 1), (29, 1), (97, 1)]
  · exact key 292 290 1 3 6 [(2, 1), (3, 1), (5, 1), (29, 1), (97, 1)]
  · exact key 293 215 24 7 50 [(2, 3), (3, 3), (5, 1), (43, 1)]
  · exact key 294 293 1 3 6 [(2, 1), (3, 1), (7, 2), (293, 1)]
  · exact key 295 293 1 3 6 [(2, 1), (3, 1), (7, 2), (293, 1)]
  · exact key 296 293 2 10 8 [(2, 1), (3, 1), (7, 2), (293, 1)]
  · exact key 297 293 2 10 8 [(2, 1), (3, 1), (7, 2), (293, 1)]
  · exact key 298 286 4 5 12 [(2, 1), (7, 1), (11, 1), (13, 1), (41, 1)]
  · exact key 299 293 2 10 8 [(2, 1), (3, 1), (7, 2), (293, 1)]
  · exact key 300 295 4 3 12 [(2, 3), (5, 1), (37, 1), (59, 1)]
  · exact key 301 294 6 3 16 [(2, 1), (3, 1), (5, 1), (7, 2), (59, 1)]
  · exact key 302 299 2 7 8 [(2, 2), (3, 1), (5, 2), (13, 1), (23, 1)]
  · exact key 303 299 2 7 8 [(2, 2), (3, 1), (5, 2), (13, 1), (23, 1)]
  · exact key 304 300 2 2 8 [(2, 2), (3, 1), (5, 2), (7, 1), (43, 1)]
  · exact key 305 299 2 7 8 [(2, 2), (3, 1), (5, 2), (13, 1), (23, 1)]
  · exact key 306 300 2 2 8 [(2, 2), (3, 1), (5, 2), (7, 1), (43, 1)]
  · exact key 307 295 4 3 12 [(2, 3), (5, 1), (37, 1), (59, 1)]
  · exact key 308 298 4 2 12 [(2, 1), (13, 1), (23, 1), (149, 1)]
  · exact key 309 299 4 21 12 [(2, 2), (3, 1), (5, 2), (13, 1), (23, 1)]
  · exact key 310 309 1 3 6 [(2, 1), (3, 1), (5, 1), (31, 1), (103, 1)]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma block_5 (n : ℕ) (hlo : 310 < n) (hhi : n ≤ 360) :
    ∃ k, 0 < k ∧ k < n ∧ Nat.Prime (k * (k + 1) ^ (n - k).totient + 1) := by
  interval_cases n
  · exact key 311 309 1 3 6 [(2, 1), (3, 1), (5, 1), (31, 1), (103, 1)]
  · exact key 312 308 2 10 8 [(2, 2), (3, 1), (7, 1), (11, 1), (103, 1)]
  · exact key 313 310 2 37 8 [(2, 1), (5, 1), (31, 1), (311, 1)]
  · exact key 314 308 2 10 8 [(2, 2), (3, 1), (7, 1), (11, 1), (103, 1)]
  · exact key 315 314 1 12 6 [(2, 1), (3, 2), (5, 1), (7, 1), (157, 1)]
  · exact key 316 314 1 12 6 [(2, 1), (3, 2), (5, 1), (7, 1), (157, 1)]
  · exact key 317 312 4 5 12 [(2, 3), (3, 1), (13, 1), (313, 1)]
  · exact key 318 308 4 6 12 [(2, 2), (3, 1), (7, 1), (11, 1), (103, 1)]
  · exact key 319 311 4 11 12 [(2, 3), (3, 1), (13, 1), (311, 1)]
  · exact key 320 317 2 2 8 [(2, 1), (3, 1), (53, 1), (317, 1)]
  · exact key 321 317 2 2 8 [(2, 1), (3, 1), (53, 1), (317, 1)]
  · exact key 322 319 2 3 8 [(2, 6), (5, 1), (11, 1), (29, 1)]
  · exact key 323 317 2 2 8 [(2, 1), (3, 1), (53, 1), (317, 1)]
  · exact key 324 320 2 14 8 [(2, 6), (3, 1), (5, 1), (107, 1)]
  · exact key 325 319 2 3 8 [(2, 6), (5, 1), (11, 1), (29, 1)]
  · exact key 326 320 2 14 8 [(2, 6), (3, 1), (5, 1), (107, 1)]
  · exact key 327 324 2 2 8 [(2, 2), (3, 4), (5, 2), (13, 1)]
  · exact key 328 322 2 2 8 [(2, 1), (7, 1), (17, 1), (19, 1), (23, 1)]
  · exact key 329 317 4 5 12 [(2, 1), (3, 1), (53, 1), (317, 1)]
  · exact key 330 329 1 3 6 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (47, 1)]
  · exact key 331 329 1 3 6 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (47, 1)]
  · exact key 332 329 2 17 8 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (47, 1)]
  · exact key 333 332 1 2 6 [(2, 2), (3, 2), (37, 1), (83, 1)]
  · exact key 334 332 1 2 6 [(2, 2), (3, 2), (37, 1), (83, 1)]
  · exact key 335 329 2 17 8 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (47, 1)]
  · exact key 336 333 2 2 8 [(2, 1), (3, 2), (37, 1), (167, 1)]
  · exact key 337 336 1 5 6 [(2, 4), (3, 1), (7, 1), (337, 1)]
  · exact key 338 336 1 5 6 [(2, 4), (3, 1), (7, 1), (337, 1)]
  · exact key 339 333 2 2 8 [(2, 1), (3, 2), (37, 1), (167, 1)]
  · exact key 340 330 4 3 12 [(2, 1), (3, 1), (5, 1), (11, 1), (331, 1)]
  · exact key 341 335 2 13 8 [(2, 4), (3, 1), (5, 1), (7, 1), (67, 1)]
  · exact key 342 330 4 3 12 [(2, 1), (3, 1), (5, 1), (11, 1), (331, 1)]
  · exact key 343 342 1 5 6 [(2, 1), (3, 2), (7, 3), (19, 1)]
  · exact key 344 342 1 5 6 [(2, 1), (3, 2), (7, 3), (19, 1)]
  · exact key 345 344 1 14 6 [(2, 3), (3, 1), (5, 1), (23, 1), (43, 1)]
  · exact key 346 344 1 14 6 [(2, 3), (3, 1), (5, 1), (23, 1), (43, 1)]
  · exact key 347 343 2 3 8 [(2, 3), (7, 3), (43, 1)]
  · exact key 348 330 6 7 16 [(2, 1), (3, 1), (5, 1), (11, 1), (331, 1)]
  · exact key 349 348 1 6 6 [(2, 2), (3, 1), (29, 1), (349, 1)]
  · exact key 350 348 1 6 6 [(2, 2), (3, 1), (29, 1), (349, 1)]
  · exact key 351 347 2 17 8 [(2, 2), (3, 1), (29, 1), (347, 1)]
  · exact key 352 351 1 5 6 [(2, 5), (3, 3), (11, 1), (13, 1)]
  · exact key 353 351 1 5 6 [(2, 5), (3, 3), (11, 1), (13, 1)]
  · exact key 354 348 2 2 8 [(2, 2), (3, 1), (29, 1), (349, 1)]
  · exact key 355 352 2 3 8 [(2, 5), (11, 1), (353, 1)]
  · exact key 356 352 2 3 8 [(2, 5), (11, 1), (353, 1)]
  · exact key 357 354 2 2 8 [(2, 1), (3, 1), (5, 1), (59, 1), (71, 1)]
  · exact key 358 357 1 3 6 [(2, 1), (3, 1), (7, 1), (17, 1), (179, 1)]
  · exact key 359 357 1 3 6 [(2, 1), (3, 1), (7, 1), (17, 1), (179, 1)]
  · exact key 360 354 2 2 8 [(2, 1), (3, 1), (5, 1), (59, 1), (71, 1)]

end OMA.A234360c3H1

theorem OMA.solution : OMA.R_OeisA234360_conjecture_3_R1_H2_R1.H1 := by
  intro n hlo hhi
  by_cases h1 : n ≤ 110
  · exact OMA.A234360c3H1.block_0 n hlo h1
  by_cases h2 : n ≤ 160
  · exact OMA.A234360c3H1.block_1 n (by omega) h2
  by_cases h3 : n ≤ 210
  · exact OMA.A234360c3H1.block_2 n (by omega) h3
  by_cases h4 : n ≤ 260
  · exact OMA.A234360c3H1.block_3 n (by omega) h4
  by_cases h5 : n ≤ 310
  · exact OMA.A234360c3H1.block_4 n (by omega) h5
  · exact OMA.A234360c3H1.block_5 n (by omega) hhi
