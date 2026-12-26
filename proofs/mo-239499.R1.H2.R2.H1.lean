import OMAReductions.R_mo_239499_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R2_H1

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | fuel + 1, b, e, m =>
    if e == 0 then 1 % m
    else
      let half := powModFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 == 1 then (sq * (b % m)) % m else sq

private theorem powModFuel_zmod (fuel b e m : ℕ) (he : e < 2 ^ fuel) :
    ((powModFuel fuel b e m : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0
      simp [ZMod.natCast_mod]
    · have hbeq : (e == 0) = false := beq_false_of_ne h0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have ih' := ih (e / 2) hlt
      by_cases hodd : e % 2 = 1
      · have hmod1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hmod1, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]
      · have hmod0 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hmod0, Bool.false_eq_true, ↓reduceIte, ZMod.natCast_mod, Nat.cast_mul, ih']
        rw [← pow_add, show e / 2 + e / 2 = e by omega]

private def powListProd (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun x => x.1 ^ x.2)).prod

private theorem prime_mem_powList {q : ℕ} (hq : q.Prime) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, x.1.Prime) (hd : q ∣ powListProd L) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil =>
    exact (hq.not_dvd_one hd).elim
  | cons x xs ih =>
    simp only [powListProd, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · have hqx : q ∣ x.1 := hq.dvd_of_dvd_pow h
      have hx : x.1.Prime := hL x (by simp)
      exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hq hx).mp hqx⟩
    · obtain ⟨y, hy, hqy⟩ := ih (fun z hz => hL z (by simp [hz])) h
      exact ⟨y, by simp [hy], hqy⟩

private theorem prime_of_pratt (fuel p a : ℕ) (L : List (ℕ × ℕ))
    (hp1 : 1 < p) (hfuel : p - 1 < 2 ^ fuel)
    (hprod : powListProd L = p - 1)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hfermat : powModFuel fuel a (p - 1) p % p = 1)
    (hcheck : L.all (fun x => powModFuel fuel a ((p - 1) / x.1) p % p != 1) = true) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← powModFuel_zmod fuel a (p - 1) p hfuel]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 _).mpr (by rw [Nat.ModEq, hfermat, Nat.mod_eq_of_lt hp1])
  · intro q hq hqdvd
    obtain ⟨x, hx, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdvd)
    rw [List.all_eq_true] at hcheck
    have hne := hcheck x hx
    simp only [bne_iff_ne, ne_eq] at hne
    intro h1
    have hqlt : (p - 1) / x.1 < 2 ^ fuel := lt_of_le_of_lt (Nat.div_le_self _ _) hfuel
    have hz := powModFuel_zmod fuel a ((p - 1) / x.1) p hqlt
    rw [h1] at hz
    have hmodEq := (ZMod.natCast_eq_natCast_iff _ 1 _).mp (by simpa using hz)
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp1] at hmodEq
    exact hne hmodEq

private def checkPair (m p q : ℕ) : Bool :=
  !(p < q && p % 8 != q % 8 && (p - 1) % (4 * m) == 0 && (q - 1) % (4 * m) == 0) ||
  (p * q - 4).sqrt ^ 2 != p * q - 4

private def checkPairs (m : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  L.all (fun x => L.all (fun y => checkPair m x.1 y.1))

private theorem elim_case {m : ℕ} (L : List (ℕ × ℕ))
    (hprod : powListProd L = 2 ^ (2 * m) + 1)
    (hL : ∀ x ∈ L, x.1.Prime)
    (hchk : checkPairs m L = true) :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
      p ∣ 2 ^ (2 * m) + 1 → q ∣ 2 ^ (2 * m) + 1 →
      p * q ≠ 4 + n ^ 2 := by
  intro p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv heq
  obtain ⟨x, hx, rfl⟩ := prime_mem_powList hp L hL (hprod ▸ hpdiv)
  obtain ⟨y, hy, rfl⟩ := prime_mem_powList hq L hL (hprod ▸ hqdiv)
  unfold checkPairs at hchk
  rw [List.all_eq_true] at hchk
  have hchk' := hchk x hx
  rw [List.all_eq_true] at hchk'
  have hpair := hchk' y hy
  unfold checkPair at hpair
  have hltb : decide (x.1 < y.1) = true := decide_eq_true hlt
  have hmod8b : (x.1 % 8 != y.1 % 8) = true := bne_iff_ne.mpr hmod8
  have h4pb : ((x.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4p)
  have h4qb : ((y.1 - 1) % (4 * m) == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd h4q)
  simp only [hltb, hmod8b, h4pb, h4qb, Bool.and_true, Bool.not_true, Bool.false_or,
    bne_iff_ne, ne_eq] at hpair
  have hsub : x.1 * y.1 - 4 = n ^ 2 := by omega
  rw [hsub, Nat.sqrt_eq'] at hpair
  exact hpair rfl

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_11 : Nat.Prime 11 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_37 : Nat.Prime 37 := by norm_num
private theorem prime_41 : Nat.Prime 41 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_293 : Nat.Prime 293 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_317 : Nat.Prime 317 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_733 : Nat.Prime 733 := by norm_num
private theorem prime_1049 : Nat.Prime 1049 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1709 : Nat.Prime 1709 := by norm_num
private theorem prime_1951 : Nat.Prime 1951 := by norm_num
private theorem prime_2371 : Nat.Prime 2371 := by norm_num
private theorem prime_2503 : Nat.Prime 2503 := by norm_num
private theorem prime_2621 : Nat.Prime 2621 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3461 : Nat.Prime 3461 := by norm_num
private theorem prime_5233 : Nat.Prime 5233 := by norm_num
private theorem prime_5303 : Nat.Prime 5303 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_5581 : Nat.Prime 5581 := by norm_num
private theorem prime_8191 : Nat.Prime 8191 := by norm_num
private theorem prime_8681 : Nat.Prime 8681 := by norm_num
private theorem prime_9929 : Nat.Prime 9929 := by norm_num

private theorem prime_10607 : Nat.Prime 10607 := by
  apply prime_of_pratt 15 10607 5 [(2, 1), (5303, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5303
  · decide +kernel
  · decide +kernel

private theorem prime_12503 : Nat.Prime 12503 := by
  apply prime_of_pratt 15 12503 5 [(2, 1), (7, 1), (19, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_12973 : Nat.Prime 12973 := by
  apply prime_of_pratt 15 12973 14 [(2, 2), (3, 1), (23, 1), (47, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_47
  · decide +kernel
  · decide +kernel

private theorem prime_14449 : Nat.Prime 14449 := by
  apply prime_of_pratt 15 14449 22 [(2, 4), (3, 1), (7, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_15727 : Nat.Prime 15727 := by
  apply prime_of_pratt 15 15727 3 [(2, 1), (3, 1), (2621, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2621
  · decide +kernel
  · decide +kernel

private theorem prime_21841 : Nat.Prime 21841 := by
  apply prime_of_pratt 16 21841 11 [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_38767 : Nat.Prime 38767 := by
  apply prime_of_pratt 17 38767 5 [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_71
  · decide +kernel
  · decide +kernel

private theorem prime_49477 : Nat.Prime 49477 := by
  apply prime_of_pratt 17 49477 11 [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_83761 : Nat.Prime 83761 := by
  apply prime_of_pratt 18 83761 11 [(2, 4), (3, 1), (5, 1), (349, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_349
  · decide +kernel
  · decide +kernel

private theorem prime_101653 : Nat.Prime 101653 := by
  apply prime_of_pratt 18 101653 5 [(2, 2), (3, 1), (43, 1), (197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_197
  · decide +kernel
  · decide +kernel

private theorem prime_109097 : Nat.Prime 109097 := by
  apply prime_of_pratt 18 109097 3 [(2, 3), (13, 1), (1049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1049
  · decide +kernel
  · decide +kernel

private theorem prime_121369 : Nat.Prime 121369 := by
  apply prime_of_pratt 18 121369 7 [(2, 3), (3, 1), (13, 1), (389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_389
  · decide +kernel
  · decide +kernel

private theorem prime_131101 : Nat.Prime 131101 := by
  apply prime_of_pratt 19 131101 17 [(2, 2), (3, 1), (5, 2), (19, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_19
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_148471 : Nat.Prime 148471 := by
  apply prime_of_pratt 19 148471 3 [(2, 1), (3, 1), (5, 1), (7, 2), (101, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_101
  · decide +kernel
  · decide +kernel

private theorem prime_160969 : Nat.Prime 160969 := by
  apply prime_of_pratt 19 160969 11 [(2, 3), (3, 1), (19, 1), (353, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_353
  · decide +kernel
  · decide +kernel

private theorem prime_174763 : Nat.Prime 174763 := by
  apply prime_of_pratt 19 174763 17 [(2, 1), (3, 2), (7, 1), (19, 1), (73, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_73
  · decide +kernel
  · decide +kernel

private theorem prime_281651 : Nat.Prime 281651 := by
  apply prime_of_pratt 20 281651 6 [(2, 1), (5, 2), (43, 1), (131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_43
    · exact prime_131
  · decide +kernel
  · decide +kernel

private theorem prime_384773 : Nat.Prime 384773 := by
  apply prime_of_pratt 20 384773 3 [(2, 2), (29, 1), (31, 1), (107, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
    · exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_500177 : Nat.Prime 500177 := by
  apply prime_of_pratt 20 500177 3 [(2, 4), (43, 1), (727, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_43
    · exact prime_727
  · decide +kernel
  · decide +kernel

private theorem prime_525313 : Nat.Prime 525313 := by
  apply prime_of_pratt 21 525313 5 [(2, 10), (3, 3), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_3456749 : Nat.Prime 3456749 := by
  apply prime_of_pratt 23 3456749 3 [(2, 2), (31, 1), (61, 1), (457, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_31
    · exact prime_61
    · exact prime_457
  · decide +kernel
  · decide +kernel

private theorem prime_15152453 : Nat.Prime 15152453 := by
  apply prime_of_pratt 25 15152453 11 [(2, 2), (7, 1), (41, 1), (67, 1), (197, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_41
    · exact prime_67
    · exact prime_197
  · decide +kernel
  · decide +kernel

private theorem prime_36558773 : Nat.Prime 36558773 := by
  apply prime_of_pratt 27 36558773 2 [(2, 2), (17, 1), (43, 1), (12503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_43
    · exact prime_12503
  · decide +kernel
  · decide +kernel

private theorem prime_42875177 : Nat.Prime 42875177 := by
  apply prime_of_pratt 27 42875177 3 [(2, 3), (41, 1), (67, 1), (1951, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_67
    · exact prime_1951
  · decide +kernel
  · decide +kernel

private theorem prime_184481113 : Nat.Prime 184481113 := by
  apply prime_of_pratt 29 184481113 15 [(2, 3), (3, 1), (37, 1), (83, 1), (2503, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_83
    · exact prime_2503
  · decide +kernel
  · decide +kernel

private theorem prime_231769777 : Nat.Prime 231769777 := by
  apply prime_of_pratt 29 231769777 5 [(2, 4), (3, 1), (7, 1), (37, 1), (103, 1), (181, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_37
    · exact prime_103
    · exact prime_181
  · decide +kernel
  · decide +kernel

private theorem prime_916978591 : Nat.Prime 916978591 := by
  apply prime_of_pratt 31 916978591 11 [(2, 1), (3, 3), (5, 1), (11, 1), (59, 1), (5233, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_59
    · exact prime_5233
  · decide +kernel
  · decide +kernel

private theorem prime_2559066073 : Nat.Prime 2559066073 := by
  apply prime_of_pratt 33 2559066073 15 [(2, 3), (3, 1), (19, 1), (67, 1), (83761, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_67
    · exact prime_83761
  · decide +kernel
  · decide +kernel

private theorem prime_19707683773 : Nat.Prime 19707683773 := by
  apply prime_of_pratt 36 19707683773 5 [(2, 2), (3, 1), (7, 3), (17, 1), (281651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_281651
  · decide +kernel
  · decide +kernel

private theorem prime_275415303169 : Nat.Prime 275415303169 := by
  apply prime_of_pratt 40 275415303169 7 [(2, 10), (3, 4), (19, 1), (174763, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_174763
  · decide +kernel
  · decide +kernel

private theorem prime_368140581013 : Nat.Prime 368140581013 := by
  apply prime_of_pratt 40 368140581013 6 [(2, 2), (3, 1), (61, 1), (12973, 1), (38767, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_12973
    · exact prime_38767
  · decide +kernel
  · decide +kernel

private theorem prime_667055378149 : Nat.Prime 667055378149 := by
  apply prime_of_pratt 41 667055378149 6 [(2, 2), (3, 1), (61, 1), (251, 1), (1049, 1), (3461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_61
    · exact prime_251
    · exact prime_1049
    · exact prime_3461
  · decide +kernel
  · decide +kernel

private theorem prime_1759217765581 : Nat.Prime 1759217765581 := by
  apply prime_of_pratt 42 1759217765581 6 [(2, 2), (3, 3), (5, 1), (11, 1), (31, 1), (41, 1), (43, 1), (5419, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_31
    · exact prime_41
    · exact prime_43
    · exact prime_5419
  · decide +kernel
  · decide +kernel

private theorem prime_4981857697937 : Nat.Prime 4981857697937 := by
  apply prime_of_pratt 44 4981857697937 5 [(2, 4), (7, 2), (127, 1), (337, 1), (148471, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_127
    · exact prime_337
    · exact prime_148471
  · decide +kernel
  · decide +kernel

private theorem prime_9739278030221 : Nat.Prime 9739278030221 := by
  apply prime_of_pratt 45 9739278030221 3 [(2, 2), (5, 1), (17, 2), (67, 1), (2371, 1), (10607, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_67
    · exact prime_2371
    · exact prime_10607
  · decide +kernel
  · decide +kernel

private theorem prime_649301712182209 : Nat.Prime 649301712182209 := by
  apply prime_of_pratt 51 649301712182209 13 [(2, 6), (3, 4), (73, 1), (15727, 1), (109097, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_73
    · exact prime_15727
    · exact prime_109097
  · decide +kernel
  · decide +kernel

private theorem prime_381364611866507317969 : Nat.Prime 381364611866507317969 := by
  apply prime_of_pratt 70 381364611866507317969 11 [(2, 4), (3, 2), (79, 1), (36558773, 1), (916978591, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_36558773
    · exact prime_916978591
  · decide +kernel
  · decide +kernel

private theorem prime_9444732965601851473921 : Nat.Prime 9444732965601851473921 := by
  apply prime_of_pratt 74 9444732965601851473921 23 [(2, 37), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_19
    · exact prime_37
    · exact prime_73
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_604462909806215075725313 : Nat.Prime 604462909806215075725313 := by
  apply prime_of_pratt 80 604462909806215075725313 3 [(2, 40), (7, 1), (79, 1), (8191, 1), (121369, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_79
    · exact prime_8191
    · exact prime_121369
  · decide +kernel
  · decide +kernel

private theorem case_m_1 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 1 ∣ p - 1 → 4 * 1 ∣ q - 1 →
      p ∣ 2 ^ (2 * 1) + 1 → q ∣ 2 ^ (2 * 1) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact prime_5
  · decide +kernel

private theorem case_m_3 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 3 ∣ p - 1 → 4 * 3 ∣ q - 1 →
      p ∣ 2 ^ (2 * 3) + 1 → q ∣ 2 ^ (2 * 3) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_5
    · exact prime_13
  · decide +kernel

private theorem case_m_7 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 7 ∣ p - 1 → 4 * 7 ∣ q - 1 →
      p ∣ 2 ^ (2 * 7) + 1 → q ∣ 2 ^ (2 * 7) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (29, 1), (113, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_113
  · decide +kernel

private theorem case_m_13 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 13 ∣ p - 1 → 4 * 13 ∣ q - 1 →
      p ∣ 2 ^ (2 * 13) + 1 → q ∣ 2 ^ (2 * 13) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (53, 1), (157, 1), (1613, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_53
    · exact prime_157
    · exact prime_1613
  · decide +kernel

private theorem case_m_19 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 19 ∣ p - 1 → 4 * 19 ∣ q - 1 →
      p ∣ 2 ^ (2 * 19) + 1 → q ∣ 2 ^ (2 * 19) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (229, 1), (457, 1), (525313, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_229
    · exact prime_457
    · exact prime_525313
  · decide +kernel

private theorem case_m_21 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 21 ∣ p - 1 → 4 * 21 ∣ q - 1 →
      p ∣ 2 ^ (2 * 21) + 1 → q ∣ 2 ^ (2 * 21) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1), (29, 1), (113, 1), (1429, 1), (14449, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_29
    · exact prime_113
    · exact prime_1429
    · exact prime_14449
  · decide +kernel

private theorem case_m_31 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 31 ∣ p - 1 → 4 * 31 ∣ q - 1 →
      p ∣ 2 ^ (2 * 31) + 1 → q ∣ 2 ^ (2 * 31) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (5581, 1), (8681, 1), (49477, 1), (384773, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_5581
    · exact prime_8681
    · exact prime_49477
    · exact prime_384773
  · decide +kernel

private theorem case_m_37 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 37 ∣ p - 1 → 4 * 37 ∣ q - 1 →
      p ∣ 2 ^ (2 * 37) + 1 → q ∣ 2 ^ (2 * 37) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (149, 1), (593, 1), (184481113, 1), (231769777, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_149
    · exact prime_593
    · exact prime_184481113
    · exact prime_231769777
  · decide +kernel

private theorem case_m_39 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 39 ∣ p - 1 → 4 * 39 ∣ q - 1 →
      p ∣ 2 ^ (2 * 39) + 1 → q ∣ 2 ^ (2 * 39) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 2), (53, 1), (157, 1), (313, 1), (1249, 1), (1613, 1), (3121, 1), (21841, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_53
    · exact prime_157
    · exact prime_313
    · exact prime_1249
    · exact prime_1613
    · exact prime_3121
    · exact prime_21841
  · decide +kernel

private theorem case_m_43 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 43 ∣ p - 1 → 4 * 43 ∣ q - 1 →
      p ∣ 2 ^ (2 * 43) + 1 → q ∣ 2 ^ (2 * 43) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (173, 1), (101653, 1), (500177, 1), (1759217765581, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_173
    · exact prime_101653
    · exact prime_500177
    · exact prime_1759217765581
  · decide +kernel

private theorem case_m_49 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 49 ∣ p - 1 → 4 * 49 ∣ q - 1 →
      p ∣ 2 ^ (2 * 49) + 1 → q ∣ 2 ^ (2 * 49) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (29, 1), (113, 1), (197, 1), (19707683773, 1), (4981857697937, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_113
    · exact prime_197
    · exact prime_19707683773
    · exact prime_4981857697937
  · decide +kernel

private theorem case_m_57 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 57 ∣ p - 1 → 4 * 57 ∣ q - 1 →
      p ∣ 2 ^ (2 * 57) + 1 → q ∣ 2 ^ (2 * 57) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1), (229, 1), (457, 1), (131101, 1), (160969, 1), (525313, 1), (275415303169, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_229
    · exact prime_457
    · exact prime_131101
    · exact prime_160969
    · exact prime_525313
    · exact prime_275415303169
  · decide +kernel

private theorem case_m_61 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 61 ∣ p - 1 → 4 * 61 ∣ q - 1 →
      p ∣ 2 ^ (2 * 61) + 1 → q ∣ 2 ^ (2 * 61) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (733, 1), (1709, 1), (3456749, 1), (368140581013, 1), (667055378149, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_733
    · exact prime_1709
    · exact prime_3456749
    · exact prime_368140581013
    · exact prime_667055378149
  · decide +kernel

private theorem case_m_67 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 67 ∣ p - 1 → 4 * 67 ∣ q - 1 →
      p ∣ 2 ^ (2 * 67) + 1 → q ∣ 2 ^ (2 * 67) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (269, 1), (15152453, 1), (42875177, 1), (2559066073, 1), (9739278030221, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_269
    · exact prime_15152453
    · exact prime_42875177
    · exact prime_2559066073
    · exact prime_9739278030221
  · decide +kernel

private theorem case_m_73 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 73 ∣ p - 1 → 4 * 73 ∣ q - 1 →
      p ∣ 2 ^ (2 * 73) + 1 → q ∣ 2 ^ (2 * 73) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (293, 1), (9929, 1), (649301712182209, 1), (9444732965601851473921, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_293
    · exact prime_9929
    · exact prime_649301712182209
    · exact prime_9444732965601851473921
  · decide +kernel

private theorem case_m_79 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 79 ∣ p - 1 → 4 * 79 ∣ q - 1 →
      p ∣ 2 ^ (2 * 79) + 1 → q ∣ 2 ^ (2 * 79) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (317, 1), (381364611866507317969, 1), (604462909806215075725313, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_317
    · exact prime_381364611866507317969
    · exact prime_604462909806215075725313
  · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_m_mem : ∀ m : Fin 80,
    m.val % 2 = 1 → ¬ 9 ∣ m.val → (∀ r ∈ badPrimes, ¬ r ∣ m.val) →
    m.val ∈ [1, 3, 7, 13, 19, 21, 31, 37, 39, 43, 49, 57, 61, 67, 73, 79] := by
  decide +kernel

end OMA.P_mo_239499_R1_H2_R2_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R2.H1 := by
  intro m p q n _ hm_odd hm9 hmr3 hm_le hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  have hnbad : ∀ r ∈ OMA.P_mo_239499_R1_H2_R2_H1.badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := OMA.P_mo_239499_R1_H2_R2_H1.badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := OMA.P_mo_239499_R1_H2_R2_H1.valid_m_mem ⟨m, by omega⟩ hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_1 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_3 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_7 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_13 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_19 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_21 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_31 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_37 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_39 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_43 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_49 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_57 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_61 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_67 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_73 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R2_H1.case_m_79 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
