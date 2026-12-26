import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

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
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_61 : Nat.Prime 61 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_71 : Nat.Prime 71 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_101 : Nat.Prime 101 := by norm_num
private theorem prime_103 : Nat.Prime 103 := by norm_num
private theorem prime_107 : Nat.Prime 107 := by norm_num
private theorem prime_109 : Nat.Prime 109 := by norm_num
private theorem prime_113 : Nat.Prime 113 := by norm_num
private theorem prime_127 : Nat.Prime 127 := by norm_num
private theorem prime_131 : Nat.Prime 131 := by norm_num
private theorem prime_137 : Nat.Prime 137 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_149 : Nat.Prime 149 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_157 : Nat.Prime 157 := by norm_num
private theorem prime_163 : Nat.Prime 163 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_173 : Nat.Prime 173 := by norm_num
private theorem prime_181 : Nat.Prime 181 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_223 : Nat.Prime 223 := by norm_num
private theorem prime_229 : Nat.Prime 229 := by norm_num
private theorem prime_239 : Nat.Prime 239 := by norm_num
private theorem prime_241 : Nat.Prime 241 := by norm_num
private theorem prime_269 : Nat.Prime 269 := by norm_num
private theorem prime_277 : Nat.Prime 277 := by norm_num
private theorem prime_281 : Nat.Prime 281 := by norm_num
private theorem prime_307 : Nat.Prime 307 := by norm_num
private theorem prime_311 : Nat.Prime 311 := by norm_num
private theorem prime_313 : Nat.Prime 313 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_373 : Nat.Prime 373 := by norm_num
private theorem prime_379 : Nat.Prime 379 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_439 : Nat.Prime 439 := by norm_num
private theorem prime_443 : Nat.Prime 443 := by norm_num
private theorem prime_457 : Nat.Prime 457 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_467 : Nat.Prime 467 := by norm_num
private theorem prime_509 : Nat.Prime 509 := by norm_num
private theorem prime_557 : Nat.Prime 557 := by norm_num
private theorem prime_577 : Nat.Prime 577 := by norm_num
private theorem prime_593 : Nat.Prime 593 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_653 : Nat.Prime 653 := by norm_num
private theorem prime_677 : Nat.Prime 677 := by norm_num
private theorem prime_691 : Nat.Prime 691 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_727 : Nat.Prime 727 := by norm_num
private theorem prime_739 : Nat.Prime 739 := by norm_num
private theorem prime_769 : Nat.Prime 769 := by norm_num
private theorem prime_929 : Nat.Prime 929 := by norm_num
private theorem prime_971 : Nat.Prime 971 := by norm_num
private theorem prime_1087 : Nat.Prime 1087 := by norm_num
private theorem prime_1093 : Nat.Prime 1093 := by norm_num
private theorem prime_1163 : Nat.Prime 1163 := by norm_num
private theorem prime_1249 : Nat.Prime 1249 := by norm_num
private theorem prime_1381 : Nat.Prime 1381 := by norm_num
private theorem prime_1423 : Nat.Prime 1423 := by norm_num
private theorem prime_1429 : Nat.Prime 1429 := by norm_num
private theorem prime_1447 : Nat.Prime 1447 := by norm_num
private theorem prime_1483 : Nat.Prime 1483 := by norm_num
private theorem prime_1543 : Nat.Prime 1543 := by norm_num
private theorem prime_1597 : Nat.Prime 1597 := by norm_num
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
private theorem prime_1801 : Nat.Prime 1801 := by norm_num
private theorem prime_1979 : Nat.Prime 1979 := by norm_num
private theorem prime_2089 : Nat.Prime 2089 := by norm_num
private theorem prime_2129 : Nat.Prime 2129 := by norm_num
private theorem prime_2153 : Nat.Prime 2153 := by norm_num
private theorem prime_2239 : Nat.Prime 2239 := by norm_num
private theorem prime_2309 : Nat.Prime 2309 := by norm_num
private theorem prime_2333 : Nat.Prime 2333 := by norm_num
private theorem prime_2423 : Nat.Prime 2423 := by norm_num
private theorem prime_2447 : Nat.Prime 2447 := by norm_num
private theorem prime_2503 : Nat.Prime 2503 := by norm_num
private theorem prime_2539 : Nat.Prime 2539 := by norm_num
private theorem prime_2609 : Nat.Prime 2609 := by norm_num
private theorem prime_2621 : Nat.Prime 2621 := by norm_num
private theorem prime_2683 : Nat.Prime 2683 := by norm_num
private theorem prime_2713 : Nat.Prime 2713 := by norm_num
private theorem prime_2741 : Nat.Prime 2741 := by norm_num
private theorem prime_2753 : Nat.Prime 2753 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2953 : Nat.Prime 2953 := by norm_num
private theorem prime_3109 : Nat.Prime 3109 := by norm_num
private theorem prime_3121 : Nat.Prime 3121 := by norm_num
private theorem prime_3229 : Nat.Prime 3229 := by norm_num
private theorem prime_3617 : Nat.Prime 3617 := by norm_num
private theorem prime_3631 : Nat.Prime 3631 := by norm_num
private theorem prime_3691 : Nat.Prime 3691 := by norm_num
private theorem prime_3881 : Nat.Prime 3881 := by norm_num
private theorem prime_3947 : Nat.Prime 3947 := by norm_num
private theorem prime_4027 : Nat.Prime 4027 := by norm_num
private theorem prime_4657 : Nat.Prime 4657 := by norm_num
private theorem prime_4733 : Nat.Prime 4733 := by norm_num
private theorem prime_5051 : Nat.Prime 5051 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_5569 : Nat.Prime 5569 := by norm_num
private theorem prime_5581 : Nat.Prime 5581 := by norm_num
private theorem prime_5659 : Nat.Prime 5659 := by norm_num
private theorem prime_5669 : Nat.Prime 5669 := by norm_num
private theorem prime_5821 : Nat.Prime 5821 := by norm_num
private theorem prime_5987 : Nat.Prime 5987 := by norm_num
private theorem prime_6947 : Nat.Prime 6947 := by norm_num
private theorem prime_7433 : Nat.Prime 7433 := by norm_num
private theorem prime_7703 : Nat.Prime 7703 := by norm_num
private theorem prime_8293 : Nat.Prime 8293 := by norm_num
private theorem prime_8681 : Nat.Prime 8681 := by norm_num
private theorem prime_9781 : Nat.Prime 9781 := by norm_num

private theorem prime_10103 : Nat.Prime 10103 := by
  apply prime_of_pratt 15 10103 5 [(2, 1), (5051, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5051
  · decide +kernel
  · decide +kernel

private theorem prime_10531 : Nat.Prime 10531 := by
  apply prime_of_pratt 15 10531 3 [(2, 1), (3, 4), (5, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_10733 : Nat.Prime 10733 := by
  apply prime_of_pratt 15 10733 2 [(2, 2), (2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_12697 : Nat.Prime 12697 := by
  apply prime_of_pratt 15 12697 7 [(2, 3), (3, 1), (23, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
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

private theorem prime_14831 : Nat.Prime 14831 := by
  apply prime_of_pratt 15 14831 11 [(2, 1), (5, 1), (1483, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1483
  · decide +kernel
  · decide +kernel

private theorem prime_16301 : Nat.Prime 16301 := by
  apply prime_of_pratt 15 16301 2 [(2, 2), (5, 2), (163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_16519 : Nat.Prime 16519 := by
  apply prime_of_pratt 16 16519 3 [(2, 1), (3, 1), (2753, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_2753
  · decide +kernel
  · decide +kernel

private theorem prime_17029 : Nat.Prime 17029 := by
  apply prime_of_pratt 16 17029 10 [(2, 2), (3, 2), (11, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_18061 : Nat.Prime 18061 := by
  apply prime_of_pratt 16 18061 6 [(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_18439 : Nat.Prime 18439 := by
  apply prime_of_pratt 16 18439 3 [(2, 1), (3, 1), (7, 1), (439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_439
  · decide +kernel
  · decide +kernel

private theorem prime_18797 : Nat.Prime 18797 := by
  apply prime_of_pratt 16 18797 3 [(2, 2), (37, 1), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_37
    · exact prime_127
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

private theorem prime_22277 : Nat.Prime 22277 := by
  apply prime_of_pratt 16 22277 2 [(2, 2), (5569, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_5569
  · decide +kernel
  · decide +kernel

private theorem prime_25391 : Nat.Prime 25391 := by
  apply prime_of_pratt 16 25391 7 [(2, 1), (5, 1), (2539, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2539
  · decide +kernel
  · decide +kernel

private theorem prime_26417 : Nat.Prime 26417 := by
  apply prime_of_pratt 16 26417 3 [(2, 4), (13, 1), (127, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_127
  · decide +kernel
  · decide +kernel

private theorem prime_31393 : Nat.Prime 31393 := by
  apply prime_of_pratt 16 31393 5 [(2, 5), (3, 2), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_32603 : Nat.Prime 32603 := by
  apply prime_of_pratt 16 32603 2 [(2, 1), (16301, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_16301
  · decide +kernel
  · decide +kernel

private theorem prime_34283 : Nat.Prime 34283 := by
  apply prime_of_pratt 17 34283 2 [(2, 1), (61, 1), (281, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_61
    · exact prime_281
  · decide +kernel
  · decide +kernel

private theorem prime_39367 : Nat.Prime 39367 := by
  apply prime_of_pratt 17 39367 3 [(2, 1), (3, 9)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_39937 : Nat.Prime 39937 := by
  apply prime_of_pratt 17 39937 5 [(2, 10), (3, 1), (13, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_41201 : Nat.Prime 41201 := by
  apply prime_of_pratt 17 41201 3 [(2, 4), (5, 2), (103, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_103
  · decide +kernel
  · decide +kernel

private theorem prime_46957 : Nat.Prime 46957 := by
  apply prime_of_pratt 17 46957 5 [(2, 2), (3, 1), (7, 1), (13, 1), (43, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_47581 : Nat.Prime 47581 := by
  apply prime_of_pratt 17 47581 2 [(2, 2), (3, 1), (5, 1), (13, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_61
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

private theorem prime_50789 : Nat.Prime 50789 := by
  apply prime_of_pratt 17 50789 2 [(2, 2), (12697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_12697
  · decide +kernel
  · decide +kernel

private theorem prime_51521 : Nat.Prime 51521 := by
  apply prime_of_pratt 17 51521 3 [(2, 6), (5, 1), (7, 1), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_52837 : Nat.Prime 52837 := by
  apply prime_of_pratt 17 52837 2 [(2, 2), (3, 1), (7, 1), (17, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_55511 : Nat.Prime 55511 := by
  apply prime_of_pratt 17 55511 11 [(2, 1), (5, 1), (7, 1), (13, 1), (61, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_61
  · decide +kernel
  · decide +kernel

private theorem prime_65699 : Nat.Prime 65699 := by
  apply prime_of_pratt 18 65699 2 [(2, 1), (107, 1), (307, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_107
    · exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_68567 : Nat.Prime 68567 := by
  apply prime_of_pratt 18 68567 5 [(2, 1), (34283, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_34283
  · decide +kernel
  · decide +kernel

private theorem prime_78941 : Nat.Prime 78941 := by
  apply prime_of_pratt 18 78941 2 [(2, 2), (5, 1), (3947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_3947
  · decide +kernel
  · decide +kernel

private theorem prime_87211 : Nat.Prime 87211 := by
  apply prime_of_pratt 18 87211 13 [(2, 1), (3, 3), (5, 1), (17, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_100801 : Nat.Prime 100801 := by
  apply prime_of_pratt 18 100801 11 [(2, 6), (3, 2), (5, 2), (7, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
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

private theorem prime_101863 : Nat.Prime 101863 := by
  apply prime_of_pratt 18 101863 3 [(2, 1), (3, 2), (5659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5659
  · decide +kernel
  · decide +kernel

private theorem prime_107843 : Nat.Prime 107843 := by
  apply prime_of_pratt 18 107843 2 [(2, 1), (7, 1), (7703, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_7703
  · decide +kernel
  · decide +kernel

private theorem prime_109717 : Nat.Prime 109717 := by
  apply prime_of_pratt 18 109717 5 [(2, 2), (3, 1), (41, 1), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_41
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_127681 : Nat.Prime 127681 := by
  apply prime_of_pratt 18 127681 13 [(2, 6), (3, 1), (5, 1), (7, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
  · decide +kernel
  · decide +kernel

private theorem prime_135433 : Nat.Prime 135433 := by
  apply prime_of_pratt 19 135433 5 [(2, 3), (3, 4), (11, 1), (19, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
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

private theorem prime_162751 : Nat.Prime 162751 := by
  apply prime_of_pratt 19 162751 3 [(2, 1), (3, 1), (5, 3), (7, 1), (31, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_31
  · decide +kernel
  · decide +kernel

private theorem prime_162917 : Nat.Prime 162917 := by
  apply prime_of_pratt 19 162917 2 [(2, 2), (13, 2), (241, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_241
  · decide +kernel
  · decide +kernel

private theorem prime_182821 : Nat.Prime 182821 := by
  apply prime_of_pratt 19 182821 6 [(2, 2), (3, 1), (5, 1), (11, 1), (277, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_11
    · exact prime_277
  · decide +kernel
  · decide +kernel

private theorem prime_185243 : Nat.Prime 185243 := by
  apply prime_of_pratt 19 185243 2 [(2, 1), (23, 1), (4027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_4027
  · decide +kernel
  · decide +kernel

private theorem prime_210599 : Nat.Prime 210599 := by
  apply prime_of_pratt 19 210599 7 [(2, 1), (29, 1), (3631, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_3631
  · decide +kernel
  · decide +kernel

private theorem prime_213641 : Nat.Prime 213641 := by
  apply prime_of_pratt 19 213641 3 [(2, 3), (5, 1), (7, 2), (109, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_109
  · decide +kernel
  · decide +kernel

private theorem prime_215687 : Nat.Prime 215687 := by
  apply prime_of_pratt 19 215687 5 [(2, 1), (107843, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_107843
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

private theorem prime_302663 : Nat.Prime 302663 := by
  apply prime_of_pratt 20 302663 5 [(2, 1), (41, 1), (3691, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_3691
  · decide +kernel
  · decide +kernel

private theorem prime_327023 : Nat.Prime 327023 := by
  apply prime_of_pratt 20 327023 5 [(2, 1), (113, 1), (1447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_113
    · exact prime_1447
  · decide +kernel
  · decide +kernel

private theorem prime_362953 : Nat.Prime 362953 := by
  apply prime_of_pratt 20 362953 5 [(2, 3), (3, 2), (71, 2)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_71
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

private theorem prime_405659 : Nat.Prime 405659 := by
  apply prime_of_pratt 20 405659 2 [(2, 1), (11, 1), (18439, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_18439
  · decide +kernel
  · decide +kernel

private theorem prime_427877 : Nat.Prime 427877 := by
  apply prime_of_pratt 20 427877 2 [(2, 2), (41, 1), (2609, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_2609
  · decide +kernel
  · decide +kernel

private theorem prime_442243 : Nat.Prime 442243 := by
  apply prime_of_pratt 20 442243 5 [(2, 1), (3, 2), (79, 1), (311, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_79
    · exact prime_311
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

private theorem prime_506797 : Nat.Prime 506797 := by
  apply prime_of_pratt 20 506797 2 [(2, 2), (3, 1), (157, 1), (269, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_157
    · exact prime_269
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

private theorem prime_540961 : Nat.Prime 540961 := by
  apply prime_of_pratt 21 540961 13 [(2, 5), (3, 1), (5, 1), (7, 2), (23, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_593627 : Nat.Prime 593627 := by
  apply prime_of_pratt 21 593627 2 [(2, 1), (11, 3), (223, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_631529 : Nat.Prime 631529 := by
  apply prime_of_pratt 21 631529 3 [(2, 3), (78941, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_78941
  · decide +kernel
  · decide +kernel

private theorem prime_635263 : Nat.Prime 635263 := by
  apply prime_of_pratt 21 635263 5 [(2, 1), (3, 1), (239, 1), (443, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_239
    · exact prime_443
  · decide +kernel
  · decide +kernel

private theorem prime_653651 : Nat.Prime 653651 := by
  apply prime_of_pratt 21 653651 2 [(2, 1), (5, 2), (17, 1), (769, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17
    · exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_654047 : Nat.Prime 654047 := by
  apply prime_of_pratt 21 654047 5 [(2, 1), (327023, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_327023
  · decide +kernel
  · decide +kernel

private theorem prime_658303 : Nat.Prime 658303 := by
  apply prime_of_pratt 21 658303 6 [(2, 1), (3, 1), (109717, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_109717
  · decide +kernel
  · decide +kernel

private theorem prime_855739 : Nat.Prime 855739 := by
  apply prime_of_pratt 21 855739 2 [(2, 1), (3, 3), (13, 1), (23, 1), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_23
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_1061959 : Nat.Prime 1061959 := by
  apply prime_of_pratt 22 1061959 3 [(2, 1), (3, 1), (379, 1), (467, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_379
    · exact prime_467
  · decide +kernel
  · decide +kernel

private theorem prime_1066133 : Nat.Prime 1066133 := by
  apply prime_of_pratt 22 1066133 2 [(2, 2), (193, 1), (1381, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_193
    · exact prime_1381
  · decide +kernel
  · decide +kernel

private theorem prime_1408349 : Nat.Prime 1408349 := by
  apply prime_of_pratt 22 1408349 3 [(2, 2), (17, 1), (139, 1), (149, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_139
    · exact prime_149
  · decide +kernel
  · decide +kernel

private theorem prime_1574681 : Nat.Prime 1574681 := by
  apply prime_of_pratt 22 1574681 3 [(2, 3), (5, 1), (39367, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_39367
  · decide +kernel
  · decide +kernel

private theorem prime_1725497 : Nat.Prime 1725497 := by
  apply prime_of_pratt 22 1725497 3 [(2, 3), (215687, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_215687
  · decide +kernel
  · decide +kernel

private theorem prime_1916977 : Nat.Prime 1916977 := by
  apply prime_of_pratt 22 1916977 7 [(2, 4), (3, 1), (39937, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_39937
  · decide +kernel
  · decide +kernel

private theorem prime_2852249 : Nat.Prime 2852249 := by
  apply prime_of_pratt 23 2852249 3 [(2, 3), (7, 1), (31, 2), (53, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_5690317 : Nat.Prime 5690317 := by
  apply prime_of_pratt 24 5690317 2 [(2, 2), (3, 1), (173, 1), (2741, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_173
    · exact prime_2741
  · decide +kernel
  · decide +kernel

private theorem prime_5704499 : Nat.Prime 5704499 := by
  apply prime_of_pratt 24 5704499 2 [(2, 1), (2852249, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_2852249
  · decide +kernel
  · decide +kernel

private theorem prime_6030677 : Nat.Prime 6030677 := by
  apply prime_of_pratt 24 6030677 2 [(2, 2), (19, 1), (73, 1), (1087, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_19
    · exact prime_73
    · exact prime_1087
  · decide +kernel
  · decide +kernel

private theorem prime_6396799 : Nat.Prime 6396799 := by
  apply prime_of_pratt 24 6396799 3 [(2, 1), (3, 1), (1066133, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_1066133
  · decide +kernel
  · decide +kernel

private theorem prime_7807049 : Nat.Prime 7807049 := by
  apply prime_of_pratt 24 7807049 3 [(2, 3), (163, 1), (5987, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_163
    · exact prime_5987
  · decide +kernel
  · decide +kernel

private theorem prime_10567201 : Nat.Prime 10567201 := by
  apply prime_of_pratt 25 10567201 11 [(2, 5), (3, 1), (5, 2), (7, 1), (17, 1), (37, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_17
    · exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_15767761 : Nat.Prime 15767761 := by
  apply prime_of_pratt 25 15767761 19 [(2, 4), (3, 1), (5, 1), (65699, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_65699
  · decide +kernel
  · decide +kernel

private theorem prime_17325013 : Nat.Prime 17325013 := by
  apply prime_of_pratt 26 17325013 7 [(2, 2), (3, 1), (103, 1), (107, 1), (131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_103
    · exact prime_107
    · exact prime_131
  · decide +kernel
  · decide +kernel

private theorem prime_17852677 : Nat.Prime 17852677 := by
  apply prime_of_pratt 26 17852677 2 [(2, 2), (3, 1), (691, 1), (2153, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_691
    · exact prime_2153
  · decide +kernel
  · decide +kernel

private theorem prime_25173179 : Nat.Prime 25173179 := by
  apply prime_of_pratt 26 25173179 2 [(2, 1), (23, 1), (31, 1), (127, 1), (139, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_23
    · exact prime_31
    · exact prime_127
    · exact prime_139
  · decide +kernel
  · decide +kernel

private theorem prime_32575469 : Nat.Prime 32575469 := by
  apply prime_of_pratt 26 32575469 2 [(2, 2), (17, 1), (29, 1), (16519, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_29
    · exact prime_16519
  · decide +kernel
  · decide +kernel

private theorem prime_53090113 : Nat.Prime 53090113 := by
  apply prime_of_pratt 27 53090113 5 [(2, 6), (3, 1), (113, 1), (2447, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_113
    · exact prime_2447
  · decide +kernel
  · decide +kernel

private theorem prime_72118729 : Nat.Prime 72118729 := by
  apply prime_of_pratt 28 72118729 13 [(2, 3), (3, 3), (11, 1), (127, 1), (239, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_127
    · exact prime_239
  · decide +kernel
  · decide +kernel

private theorem prime_136319461 : Nat.Prime 136319461 := by
  apply prime_of_pratt 29 136319461 2 [(2, 2), (3, 1), (5, 1), (43, 1), (52837, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
    · exact prime_52837
  · decide +kernel
  · decide +kernel

private theorem prime_140385293 : Nat.Prime 140385293 := by
  apply prime_of_pratt 29 140385293 3 [(2, 2), (103, 1), (127, 1), (2683, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_127
    · exact prime_2683
  · decide +kernel
  · decide +kernel

private theorem prime_178526771 : Nat.Prime 178526771 := by
  apply prime_of_pratt 29 178526771 2 [(2, 1), (5, 1), (17852677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_17852677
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

private theorem prime_272010961 : Nat.Prime 272010961 := by
  apply prime_of_pratt 30 272010961 11 [(2, 4), (3, 4), (5, 1), (13, 1), (3229, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_13
    · exact prime_3229
  · decide +kernel
  · decide +kernel

private theorem prime_311570027 : Nat.Prime 311570027 := by
  apply prime_of_pratt 30 311570027 2 [(2, 1), (29, 1), (31, 1), (149, 1), (1163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_29
    · exact prime_31
    · exact prime_149
    · exact prime_1163
  · decide +kernel
  · decide +kernel

private theorem prime_364940567 : Nat.Prime 364940567 := by
  apply prime_of_pratt 30 364940567 5 [(2, 1), (10103, 1), (18061, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_10103
    · exact prime_18061
  · decide +kernel
  · decide +kernel

private theorem prime_520379897 : Nat.Prime 520379897 := by
  apply prime_of_pratt 30 520379897 3 [(2, 3), (103, 1), (631529, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_631529
  · decide +kernel
  · decide +kernel

private theorem prime_530901131 : Nat.Prime 530901131 := by
  apply prime_of_pratt 30 530901131 2 [(2, 1), (5, 1), (53090113, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_53090113
  · decide +kernel
  · decide +kernel

private theorem prime_568210697 : Nat.Prime 568210697 := by
  apply prime_of_pratt 31 568210697 3 [(2, 3), (83, 1), (855739, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_83
    · exact prime_855739
  · decide +kernel
  · decide +kernel

private theorem prime_666184021 : Nat.Prime 666184021 := by
  apply prime_of_pratt 31 666184021 7 [(2, 2), (3, 1), (5, 1), (109, 1), (101863, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_109
    · exact prime_101863
  · decide +kernel
  · decide +kernel

private theorem prime_715827883 : Nat.Prime 715827883 := by
  apply prime_of_pratt 31 715827883 5 [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (151, 1), (331, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_31
    · exact prime_151
    · exact prime_331
  · decide +kernel
  · decide +kernel

private theorem prime_1061802263 : Nat.Prime 1061802263 := by
  apply prime_of_pratt 31 1061802263 5 [(2, 1), (530901131, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_530901131
  · decide +kernel
  · decide +kernel

private theorem prime_1071160627 : Nat.Prime 1071160627 := by
  apply prime_of_pratt 31 1071160627 2 [(2, 1), (3, 1), (178526771, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_178526771
  · decide +kernel
  · decide +kernel

private theorem prime_1398316729 : Nat.Prime 1398316729 := by
  apply prime_of_pratt 32 1398316729 7 [(2, 3), (3, 1), (37, 1), (1574681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_1574681
  · decide +kernel
  · decide +kernel

private theorem prime_1445711081 : Nat.Prime 1445711081 := by
  apply prime_of_pratt 32 1445711081 3 [(2, 3), (5, 1), (11, 1), (1423, 1), (2309, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_11
    · exact prime_1423
    · exact prime_2309
  · decide +kernel
  · decide +kernel

private theorem prime_1715373901 : Nat.Prime 1715373901 := by
  apply prime_of_pratt 32 1715373901 2 [(2, 2), (3, 2), (5, 2), (101, 1), (113, 1), (167, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_101
    · exact prime_113
    · exact prime_167
  · decide +kernel
  · decide +kernel

private theorem prime_2790467761 : Nat.Prime 2790467761 := by
  apply prime_of_pratt 33 2790467761 41 [(2, 4), (3, 1), (5, 1), (103, 1), (157, 1), (719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_103
    · exact prime_157
    · exact prime_719
  · decide +kernel
  · decide +kernel

private theorem prime_2997507839 : Nat.Prime 2997507839 := by
  apply prime_of_pratt 33 2997507839 7 [(2, 1), (13, 1), (2423, 1), (47581, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_2423
    · exact prime_47581
  · decide +kernel
  · decide +kernel

private theorem prime_3555339061 : Nat.Prime 3555339061 := by
  apply prime_of_pratt 33 3555339061 6 [(2, 2), (3, 1), (5, 1), (7, 3), (13, 1), (97, 1), (137, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_13
    · exact prime_97
    · exact prime_137
  · decide +kernel
  · decide +kernel

private theorem prime_4345052821 : Nat.Prime 4345052821 := by
  apply prime_of_pratt 34 4345052821 6 [(2, 2), (3, 1), (5, 1), (23, 1), (37, 1), (43, 1), (1979, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_37
    · exact prime_43
    · exact prime_1979
  · decide +kernel
  · decide +kernel

private theorem prime_4826612561 : Nat.Prime 4826612561 := by
  apply prime_of_pratt 34 4826612561 29 [(2, 4), (5, 1), (7, 1), (11, 2), (19, 1), (23, 1), (163, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_7
    · exact prime_11
    · exact prime_19
    · exact prime_23
    · exact prime_163
  · decide +kernel
  · decide +kernel

private theorem prime_4959325597 : Nat.Prime 4959325597 := by
  apply prime_of_pratt 34 4959325597 6 [(2, 2), (3, 1), (23, 1), (97, 1), (185243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_97
    · exact prime_185243
  · decide +kernel
  · decide +kernel

private theorem prime_12606615239 : Nat.Prime 12606615239 := by
  apply prime_of_pratt 35 12606615239 11 [(2, 1), (7, 2), (23, 1), (107, 1), (167, 1), (313, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_23
    · exact prime_107
    · exact prime_167
    · exact prime_313
  · decide +kernel
  · decide +kernel

private theorem prime_15736774913 : Nat.Prime 15736774913 := by
  apply prime_of_pratt 35 15736774913 3 [(2, 8), (139, 1), (442243, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_139
    · exact prime_442243
  · decide +kernel
  · decide +kernel

private theorem prime_17142571871 : Nat.Prime 17142571871 := by
  apply prime_of_pratt 35 17142571871 17 [(2, 1), (5, 1), (2621, 1), (654047, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2621
    · exact prime_654047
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

private theorem prime_19839734921 : Nat.Prime 19839734921 := by
  apply prime_of_pratt 36 19839734921 11 [(2, 3), (5, 1), (2713, 1), (182821, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_2713
    · exact prime_182821
  · decide +kernel
  · decide +kernel

private theorem prime_22754797097 : Nat.Prime 22754797097 := by
  apply prime_of_pratt 36 22754797097 3 [(2, 3), (22277, 1), (127681, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_22277
    · exact prime_127681
  · decide +kernel
  · decide +kernel

private theorem prime_22850839129 : Nat.Prime 22850839129 := by
  apply prime_of_pratt 36 22850839129 7 [(2, 3), (3, 1), (13, 1), (2333, 1), (31393, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_13
    · exact prime_2333
    · exact prime_31393
  · decide +kernel
  · decide +kernel

private theorem prime_46531191151 : Nat.Prime 46531191151 := by
  apply prime_of_pratt 37 46531191151 6 [(2, 1), (3, 4), (5, 2), (223, 1), (51521, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_223
    · exact prime_51521
  · decide +kernel
  · decide +kernel

private theorem prime_394563864677 : Nat.Prime 394563864677 := by
  apply prime_of_pratt 40 394563864677 3 [(2, 2), (97, 1), (14831, 1), (68567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_97
    · exact prime_14831
    · exact prime_68567
  · decide +kernel
  · decide +kernel

private theorem prime_492717674609 : Nat.Prime 492717674609 := by
  apply prime_of_pratt 40 492717674609 3 [(2, 4), (17, 1), (61, 1), (139, 1), (213641, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_17
    · exact prime_61
    · exact prime_139
    · exact prime_213641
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

private theorem prime_2792688414613 : Nat.Prime 2792688414613 := by
  apply prime_of_pratt 43 2792688414613 5 [(2, 2), (3, 1), (31, 1), (67, 1), (127, 2), (6947, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_67
    · exact prime_127
    · exact prime_6947
  · decide +kernel
  · decide +kernel

private theorem prime_4746181497403 : Nat.Prime 4746181497403 := by
  apply prime_of_pratt 44 4746181497403 3 [(2, 1), (3, 1), (17, 1), (46531191151, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_46531191151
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

private theorem prime_5364759977671 : Nat.Prime 5364759977671 := by
  apply prime_of_pratt 44 5364759977671 6 [(2, 1), (3, 1), (5, 1), (37, 1), (2801, 1), (1725497, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_2801
    · exact prime_1725497
  · decide +kernel
  · decide +kernel

private theorem prime_7390441040441 : Nat.Prime 7390441040441 := by
  apply prime_of_pratt 44 7390441040441 3 [(2, 3), (5, 1), (593, 1), (311570027, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_593
    · exact prime_311570027
  · decide +kernel
  · decide +kernel

private theorem prime_8988357880501 : Nat.Prime 8988357880501 := by
  apply prime_of_pratt 45 8988357880501 6 [(2, 2), (3, 1), (5, 3), (127, 1), (929, 1), (50789, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_127
    · exact prime_929
    · exact prime_50789
  · decide +kernel
  · decide +kernel

private theorem prime_12763660054721 : Nat.Prime 12763660054721 := by
  apply prime_of_pratt 45 12763660054721 3 [(2, 6), (5, 1), (139, 1), (439, 1), (653651, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_139
    · exact prime_439
    · exact prime_653651
  · decide +kernel
  · decide +kernel

private theorem prime_14780882080883 : Nat.Prime 14780882080883 := by
  apply prime_of_pratt 45 14780882080883 2 [(2, 1), (7390441040441, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact prime_2
    · exact prime_7390441040441
  · decide +kernel
  · decide +kernel

private theorem prime_17637260034881 : Nat.Prime 17637260034881 := by
  apply prime_of_pratt 46 17637260034881 3 [(2, 6), (5, 1), (97, 1), (568210697, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_97
    · exact prime_568210697
  · decide +kernel
  · decide +kernel

private theorem prime_23439624889459 : Nat.Prime 23439624889459 := by
  apply prime_of_pratt 46 23439624889459 11 [(2, 1), (3, 1), (31, 1), (53, 1), (2239, 1), (1061959, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_53
    · exact prime_2239
    · exact prime_1061959
  · decide +kernel
  · decide +kernel

private theorem prime_36721157293049 : Nat.Prime 36721157293049 := by
  apply prime_of_pratt 47 36721157293049 3 [(2, 3), (739, 1), (971, 1), (6396799, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_739
    · exact prime_971
    · exact prime_6396799
  · decide +kernel
  · decide +kernel

private theorem prime_74323515777853 : Nat.Prime 74323515777853 := by
  apply prime_of_pratt 48 74323515777853 5 [(2, 2), (3, 1), (11, 1), (19, 1), (79, 1), (109, 1), (463, 1), (7433, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_19
    · exact prime_79
    · exact prime_109
    · exact prime_463
    · exact prime_7433
  · decide +kernel
  · decide +kernel

private theorem prime_82324334351173 : Nat.Prime 82324334351173 := by
  apply prime_of_pratt 48 82324334351173 5 [(2, 2), (3, 1), (210599, 1), (32575469, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_210599
    · exact prime_32575469
  · decide +kernel
  · decide +kernel

private theorem prime_126848469231149 : Nat.Prime 126848469231149 := by
  apply prime_of_pratt 48 126848469231149 3 [(2, 2), (7, 1), (19, 1), (139, 1), (1715373901, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_19
    · exact prime_139
    · exact prime_1715373901
  · decide +kernel
  · decide +kernel

private theorem prime_410598520605907 : Nat.Prime 410598520605907 := by
  apply prime_of_pratt 50 410598520605907 2 [(2, 1), (3, 1), (83, 1), (193, 1), (10531, 1), (405659, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_83
    · exact prime_193
    · exact prime_10531
    · exact prime_405659
  · decide +kernel
  · decide +kernel

private theorem prime_679253585011429 : Nat.Prime 679253585011429 := by
  apply prime_of_pratt 51 679253585011429 6 [(2, 2), (3, 1), (7, 1), (19, 2), (577, 1), (3617, 1), (10733, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_19
    · exact prime_577
    · exact prime_3617
    · exact prime_10733
  · decide +kernel
  · decide +kernel

private theorem prime_951088215727633 : Nat.Prime 951088215727633 := by
  apply prime_of_pratt 51 951088215727633 5 [(2, 4), (3, 1), (31, 1), (25391, 1), (25173179, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_31
    · exact prime_25391
    · exact prime_25173179
  · decide +kernel
  · decide +kernel

private theorem prime_1049450347964387 : Nat.Prime 1049450347964387 := by
  apply prime_of_pratt 51 1049450347964387 2 [(2, 1), (362953, 1), (1445711081, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_362953
    · exact prime_1445711081
  · decide +kernel
  · decide +kernel

private theorem prime_3457622042749267 : Nat.Prime 3457622042749267 := by
  apply prime_of_pratt 53 3457622042749267 2 [(2, 1), (3, 1), (7, 1), (82324334351173, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_82324334351173
  · decide +kernel
  · decide +kernel

private theorem prime_5941035366826969 : Nat.Prime 5941035366826969 := by
  apply prime_of_pratt 54 5941035366826969 7 [(2, 3), (3, 2), (23, 1), (157, 1), (22850839129, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_23
    · exact prime_157
    · exact prime_22850839129
  · decide +kernel
  · decide +kernel

private theorem prime_8861085190774909 : Nat.Prime 8861085190774909 := by
  apply prime_of_pratt 54 8861085190774909 6 [(2, 2), (3, 2), (7, 1), (13, 1), (1543, 1), (2953, 1), (593627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_13
    · exact prime_1543
    · exact prime_2953
    · exact prime_593627
  · decide +kernel
  · decide +kernel

private theorem prime_85596630163086389 : Nat.Prime 85596630163086389 := by
  apply prime_of_pratt 58 85596630163086389 2 [(2, 2), (8293, 1), (427877, 1), (6030677, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_8293
    · exact prime_427877
    · exact prime_6030677
  · decide +kernel
  · decide +kernel

private theorem prime_96758771543686753 : Nat.Prime 96758771543686753 := by
  apply prime_of_pratt 58 96758771543686753 5 [(2, 5), (3, 1), (43, 1), (23439624889459, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_23439624889459
  · decide +kernel
  · decide +kernel

private theorem prime_211183720451069147 : Nat.Prime 211183720451069147 := by
  apply prime_of_pratt 59 211183720451069147 2 [(2, 1), (11, 1), (2089, 1), (2539, 1), (32603, 1), (55511, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_2089
    · exact prime_2539
    · exact prime_32603
    · exact prime_55511
  · decide +kernel
  · decide +kernel

private theorem prime_473000157711296729 : Nat.Prime 473000157711296729 := by
  apply prime_of_pratt 60 473000157711296729 3 [(2, 3), (103, 1), (107, 1), (5364759977671, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_103
    · exact prime_107
    · exact prime_5364759977671
  · decide +kernel
  · decide +kernel

private theorem prime_556338525912325157 : Nat.Prime 556338525912325157 := by
  apply prime_of_pratt 60 556338525912325157 3 [(2, 2), (7, 1), (11, 1), (13, 1), (37, 1), (658303, 1), (5704499, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_11
    · exact prime_13
    · exact prime_37
    · exact prime_658303
    · exact prime_5704499
  · decide +kernel
  · decide +kernel

private theorem prime_1746518852140345553 : Nat.Prime 1746518852140345553 := by
  apply prime_of_pratt 62 1746518852140345553 3 [(2, 4), (109, 1), (211, 1), (4746181497403, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_109
    · exact prime_211
    · exact prime_4746181497403
  · decide +kernel
  · decide +kernel

private theorem prime_2956572086314968059 : Nat.Prime 2956572086314968059 := by
  apply prime_of_pratt 63 2956572086314968059 2 [(2, 1), (7, 1), (211183720451069147, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_211183720451069147
  · decide +kernel
  · decide +kernel

private theorem prime_4611545283086450689 : Nat.Prime 4611545283086450689 := by
  apply prime_of_pratt 63 4611545283086450689 11 [(2, 16), (3, 1), (7, 1), (31, 1), (151, 1), (715827883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_31
    · exact prime_151
    · exact prime_715827883
  · decide +kernel
  · decide +kernel

private theorem prime_29571380222412571427 : Nat.Prime 29571380222412571427 := by
  apply prime_of_pratt 66 29571380222412571427 2 [(2, 1), (13, 1), (1061802263, 1), (1071160627, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_13
    · exact prime_1061802263
    · exact prime_1071160627
  · decide +kernel
  · decide +kernel

private theorem prime_40544859693521152369 : Nat.Prime 40544859693521152369 := by
  apply prime_of_pratt 67 40544859693521152369 61 [(2, 4), (3, 2), (7, 2), (1916977, 1), (2997507839, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_1916977
    · exact prime_2997507839
  · decide +kernel
  · decide +kernel

private theorem prime_171857646012809566969 : Nat.Prime 171857646012809566969 := by
  apply prime_of_pratt 69 171857646012809566969 7 [(2, 3), (3, 1), (19, 1), (109, 1), (3457622042749267, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_109
    · exact prime_3457622042749267
  · decide +kernel
  · decide +kernel

private theorem prime_1453030298001690873541 : Nat.Prime 1453030298001690873541 := by
  apply prime_of_pratt 72 1453030298001690873541 6 [(2, 2), (3, 1), (5, 1), (37, 1), (109, 1), (302663, 1), (19839734921, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_37
    · exact prime_109
    · exact prime_302663
    · exact prime_19839734921
  · decide +kernel
  · decide +kernel

private theorem prime_2203942033439148343973 : Nat.Prime 2203942033439148343973 := by
  apply prime_of_pratt 72 2203942033439148343973 3 [(2, 2), (41, 1), (157, 1), (85596630163086389, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_41
    · exact prime_157
    · exact prime_85596630163086389
  · decide +kernel
  · decide +kernel

private theorem prime_4373689270176379261201 : Nat.Prime 4373689270176379261201 := by
  apply prime_of_pratt 73 4373689270176379261201 31 [(2, 4), (3, 1), (5, 2), (23, 1), (151, 1), (1049450347964387, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_23
    · exact prime_151
    · exact prime_1049450347964387
  · decide +kernel
  · decide +kernel

private theorem prime_90133566917913517709497 : Nat.Prime 90133566917913517709497 := by
  apply prime_of_pratt 78 90133566917913517709497 7 [(2, 3), (3, 1), (127, 1), (29571380222412571427, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_127
    · exact prime_29571380222412571427
  · decide +kernel
  · decide +kernel

private theorem prime_117070097457656623005977 : Nat.Prime 117070097457656623005977 := by
  apply prime_of_pratt 78 117070097457656623005977 3 [(2, 3), (59, 1), (103, 1), (162917, 1), (14780882080883, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_59
    · exact prime_103
    · exact prime_162917
    · exact prime_14780882080883
  · decide +kernel
  · decide +kernel

private theorem prime_130530323901899210670077 : Nat.Prime 130530323901899210670077 := by
  apply prime_of_pratt 78 130530323901899210670077 3 [(2, 2), (151, 1), (12606615239, 1), (17142571871, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_151
    · exact prime_12606615239
    · exact prime_17142571871
  · decide +kernel
  · decide +kernel

private theorem prime_5951631966296685834686149 : Nat.Prime 5951631966296685834686149 := by
  apply prime_of_pratt 84 5951631966296685834686149 10 [(2, 2), (3, 2), (43, 1), (139, 2), (5419, 1), (36721157293049, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_43
    · exact prime_139
    · exact prime_5419
    · exact prime_36721157293049
  · decide +kernel
  · decide +kernel

private theorem prime_9716134201585679932947173 : Nat.Prime 9716134201585679932947173 := by
  apply prime_of_pratt 85 9716134201585679932947173 3 [(2, 2), (163, 1), (223, 1), (162751, 1), (410598520605907, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_163
    · exact prime_223
    · exact prime_162751
    · exact prime_410598520605907
  · decide +kernel
  · decide +kernel

private theorem prime_17059410504738323992180849 : Nat.Prime 17059410504738323992180849 := by
  apply prime_of_pratt 85 17059410504738323992180849 37 [(2, 4), (3, 1), (7, 2), (17, 1), (43, 1), (127, 1), (337, 1), (635263, 1), (364940567, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_43
    · exact prime_127
    · exact prime_337
    · exact prime_635263
    · exact prime_364940567
  · decide +kernel
  · decide +kernel

private theorem prime_449329386292232535250647435097 : Nat.Prime 449329386292232535250647435097 := by
  apply prime_of_pratt 100 449329386292232535250647435097 5 [(2, 3), (3, 1), (7, 1), (17, 1), (19, 1), (677, 1), (5690317, 1), (15767761, 1), (136319461, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_17
    · exact prime_19
    · exact prime_677
    · exact prime_5690317
    · exact prime_15767761
    · exact prime_136319461
  · decide +kernel
  · decide +kernel

private theorem prime_4440229063165570528694341031719 : Nat.Prime 4440229063165570528694341031719 := by
  apply prime_of_pratt 103 4440229063165570528694341031719 11 [(2, 1), (3, 1), (11, 1), (22754797097, 1), (2956572086314968059, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_11
    · exact prime_22754797097
    · exact prime_2956572086314968059
  · decide +kernel
  · decide +kernel

private theorem prime_1251163891299967635860272509229764287909 : Nat.Prime 1251163891299967635860272509229764287909 := by
  apply prime_of_pratt 131 1251163891299967635860272509229764287909 3 [(2, 2), (139, 1), (506797, 1), (4440229063165570528694341031719, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_139
    · exact prime_506797
    · exact prime_4440229063165570528694341031719
  · decide +kernel
  · decide +kernel

private theorem prime_2854495385411919762116496381035264358442074113 : Nat.Prime 2854495385411919762116496381035264358442074113 := by
  apply prime_of_pratt 152 2854495385411919762116496381035264358442074113 3 [(2, 76), (7, 1), (31, 1), (151, 1), (601, 1), (1801, 1), (100801, 1), (10567201, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_7
    · exact prime_31
    · exact prime_151
    · exact prime_601
    · exact prime_1801
    · exact prime_100801
    · exact prime_10567201
  · decide +kernel
  · decide +kernel

private theorem prime_182687704666362864775461208552445184771578920961 : Nat.Prime 182687704666362864775461208552445184771578920961 := by
  apply prime_of_pratt 159 182687704666362864775461208552445184771578920961 3 [(2, 79), (5, 1), (13, 2), (53, 1), (157, 1), (313, 1), (1249, 1), (1613, 1), (3121, 1), (21841, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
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
  · decide +kernel

private theorem prime_11692013098647223345629483497433542615764159168513 : Nat.Prime 11692013098647223345629483497433542615764159168513 := by
  apply prime_of_pratt 165 11692013098647223345629483497433542615764159168513 11 [(2, 82), (3, 5), (19, 1), (163, 1), (87211, 1), (135433, 1), (272010961, 1)]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_19
    · exact prime_163
    · exact prime_87211
    · exact prime_135433
    · exact prime_272010961
  · decide +kernel
  · decide +kernel

private theorem case_m_91 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 91 ∣ p - 1 → 4 * 91 ∣ q - 1 →
      p ∣ 2 ^ (2 * 91) + 1 → q ∣ 2 ^ (2 * 91) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (29, 1), (53, 1), (113, 1), (157, 1), (1093, 2), (1613, 1), (4733, 1), (8861085190774909, 1), (556338525912325157, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_53
    · exact prime_113
    · exact prime_157
    · exact prime_1093
    · exact prime_1613
    · exact prime_4733
    · exact prime_8861085190774909
    · exact prime_556338525912325157
  · decide +kernel

private theorem case_m_93 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 93 ∣ p - 1 → 4 * 93 ∣ q - 1 →
      p ∣ 2 ^ (2 * 93) + 1 → q ∣ 2 ^ (2 * 93) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1), (373, 1), (5581, 1), (8681, 1), (49477, 1), (384773, 1), (951088215727633, 1), (4611545283086450689, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_373
    · exact prime_5581
    · exact prime_8681
    · exact prime_49477
    · exact prime_384773
    · exact prime_951088215727633
    · exact prime_4611545283086450689
  · decide +kernel

private theorem case_m_97 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 97 ∣ p - 1 → 4 * 97 ∣ q - 1 →
      p ∣ 2 ^ (2 * 97) + 1 → q ∣ 2 ^ (2 * 97) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (389, 1), (3881, 1), (4657, 1), (5821, 1), (3555339061, 1), (4959325597, 1), (394563864677, 1), (17637260034881, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_389
    · exact prime_3881
    · exact prime_4657
    · exact prime_5821
    · exact prime_3555339061
    · exact prime_4959325597
    · exact prime_394563864677
    · exact prime_17637260034881
  · decide +kernel

private theorem case_m_103 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 103 ∣ p - 1 → 4 * 103 ∣ q - 1 →
      p ∣ 2 ^ (2 * 103) + 1 → q ∣ 2 ^ (2 * 103) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (41201, 1), (17325013, 1), (520379897, 1), (473000157711296729, 1), (117070097457656623005977, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_41201
    · exact prime_17325013
    · exact prime_520379897
    · exact prime_473000157711296729
    · exact prime_117070097457656623005977
  · decide +kernel

private theorem case_m_109 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 109 ∣ p - 1 → 4 * 109 ∣ q - 1 →
      p ∣ 2 ^ (2 * 109) + 1 → q ∣ 2 ^ (2 * 109) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (5669, 1), (666184021, 1), (74323515777853, 1), (1746518852140345553, 1), (171857646012809566969, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_5669
    · exact prime_666184021
    · exact prime_74323515777853
    · exact prime_1746518852140345553
    · exact prime_171857646012809566969
  · decide +kernel

private theorem case_m_111 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 111 ∣ p - 1 → 4 * 111 ∣ q - 1 →
      p ∣ 2 ^ (2 * 111) + 1 → q ∣ 2 ^ (2 * 111) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1), (149, 1), (593, 1), (3109, 1), (184481113, 1), (231769777, 1), (1398316729, 1), (4345052821, 1), (1453030298001690873541, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_149
    · exact prime_593
    · exact prime_3109
    · exact prime_184481113
    · exact prime_231769777
    · exact prime_1398316729
    · exact prime_4345052821
    · exact prime_1453030298001690873541
  · decide +kernel

private theorem case_m_127 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 127 ∣ p - 1 → 4 * 127 ∣ q - 1 →
      p ∣ 2 ^ (2 * 127) + 1 → q ∣ 2 ^ (2 * 127) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (509, 1), (18797, 1), (26417, 1), (72118729, 1), (140385293, 1), (2792688414613, 1), (8988357880501, 1), (90133566917913517709497, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_509
    · exact prime_18797
    · exact prime_26417
    · exact prime_72118729
    · exact prime_140385293
    · exact prime_2792688414613
    · exact prime_8988357880501
    · exact prime_90133566917913517709497
  · decide +kernel

private theorem case_m_129 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 129 ∣ p - 1 → 4 * 129 ∣ q - 1 →
      p ∣ 2 ^ (2 * 129) + 1 → q ∣ 2 ^ (2 * 129) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1), (173, 1), (17029, 1), (46957, 1), (101653, 1), (500177, 1), (1759217765581, 1), (96758771543686753, 1), (5951631966296685834686149, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_173
    · exact prime_17029
    · exact prime_46957
    · exact prime_101653
    · exact prime_500177
    · exact prime_1759217765581
    · exact prime_96758771543686753
    · exact prime_5951631966296685834686149
  · decide +kernel

private theorem case_m_133 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 133 ∣ p - 1 → 4 * 133 ∣ q - 1 →
      p ∣ 2 ^ (2 * 133) + 1 → q ∣ 2 ^ (2 * 133) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (29, 1), (113, 1), (229, 1), (457, 1), (1597, 1), (2129, 1), (525313, 1), (126848469231149, 1), (679253585011429, 1), (449329386292232535250647435097, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_29
    · exact prime_113
    · exact prime_229
    · exact prime_457
    · exact prime_1597
    · exact prime_2129
    · exact prime_525313
    · exact prime_126848469231149
    · exact prime_679253585011429
    · exact prime_449329386292232535250647435097
  · decide +kernel

private theorem case_m_139 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 139 ∣ p - 1 → 4 * 139 ∣ q - 1 →
      p ∣ 2 ^ (2 * 139) + 1 → q ∣ 2 ^ (2 * 139) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (557, 1), (1408349, 1), (15736774913, 1), (492717674609, 1), (12763660054721, 1), (1251163891299967635860272509229764287909, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_557
    · exact prime_1408349
    · exact prime_15736774913
    · exact prime_492717674609
    · exact prime_12763660054721
    · exact prime_1251163891299967635860272509229764287909
  · decide +kernel

private theorem case_m_147 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 147 ∣ p - 1 → 4 * 147 ∣ q - 1 →
      p ∣ 2 ^ (2 * 147) + 1 → q ∣ 2 ^ (2 * 147) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (13, 1), (29, 1), (113, 1), (197, 1), (1429, 1), (14449, 1), (540961, 1), (19707683773, 1), (4981857697937, 1), (40544859693521152369, 1), (17059410504738323992180849, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_13
    · exact prime_29
    · exact prime_113
    · exact prime_197
    · exact prime_1429
    · exact prime_14449
    · exact prime_540961
    · exact prime_19707683773
    · exact prime_4981857697937
    · exact prime_40544859693521152369
    · exact prime_17059410504738323992180849
  · decide +kernel

private theorem case_m_151 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 151 ∣ p - 1 → 4 * 151 ∣ q - 1 →
      p ∣ 2 ^ (2 * 151) + 1 → q ∣ 2 ^ (2 * 151) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (4373689270176379261201, 1), (130530323901899210670077, 1), (2854495385411919762116496381035264358442074113, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_4373689270176379261201
    · exact prime_130530323901899210670077
    · exact prime_2854495385411919762116496381035264358442074113
  · decide +kernel

private theorem case_m_157 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 157 ∣ p - 1 → 4 * 157 ∣ q - 1 →
      p ∣ 2 ^ (2 * 157) + 1 → q ∣ 2 ^ (2 * 157) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (2790467761, 1), (5941035366826969, 1), (2203942033439148343973, 1), (182687704666362864775461208552445184771578920961, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_2790467761
    · exact prime_5941035366826969
    · exact prime_2203942033439148343973
    · exact prime_182687704666362864775461208552445184771578920961
  · decide +kernel

private theorem case_m_163 :
    ∀ p q n : ℕ, p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
      4 * 163 ∣ p - 1 → 4 * 163 ∣ q - 1 →
      p ∣ 2 ^ (2 * 163) + 1 → q ∣ 2 ^ (2 * 163) + 1 → p * q ≠ 4 + n ^ 2 := by
  apply elim_case [(5, 1), (653, 1), (9781, 1), (7807049, 1), (4826612561, 1), (9716134201585679932947173, 1), (11692013098647223345629483497433542615764159168513, 1)]
  · decide +kernel
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_5
    · exact prime_653
    · exact prime_9781
    · exact prime_7807049
    · exact prime_4826612561
    · exact prime_9716134201585679932947173
    · exact prime_11692013098647223345629483497433542615764159168513
  · decide +kernel

private def badPrimes : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149]

private theorem badPrimes_prop : ∀ r ∈ badPrimes, r.Prime ∧ r ≠ 3 ∧ r % 3 ≠ 1 := by
  intro r hr
  simp only [badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private theorem valid_m_mem : ∀ m : Fin 164,
    79 < m.val → m.val % 2 = 1 → ¬ 9 ∣ m.val → (∀ r ∈ badPrimes, ¬ r ∣ m.val) →
    m.val ∈ [91, 93, 97, 103, 109, 111, 127, 129, 133, 139, 147, 151, 157, 163] := by
  decide +kernel

end OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m p q n _ hm_odd hm9 hmr3 hm79 hm_le hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  have hnbad : ∀ r ∈ OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.badPrimes, ¬ r ∣ m := by
    intro r hr hrm
    obtain ⟨hrp, hr3, hrmod⟩ := OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.badPrimes_prop r hr
    rcases hmr3 r hrp hrm with h | h
    · exact hr3 h
    · exact hrmod h
  have hmem := OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.valid_m_mem ⟨m, by omega⟩ hm79 hm_odd hm9 hnbad
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_91 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_93 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_97 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_103 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_109 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_111 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_127 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_129 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_133 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_139 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_147 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_151 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_157 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
  · exact OMA.P_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.case_m_163 p q n hp hq hlt hmod8 h4p h4q hpdiv hqdiv
