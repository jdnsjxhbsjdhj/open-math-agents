import OMAReductions.R_oeis_a120292_R2_H1_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step oeis-a120292.R2.H1.R1.H1
-- Credit: @TurtlesMaster1

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux a m fuel (e / 2)
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (a % m)) % m

private lemma powModAux_lt (a m : ℕ) (hm : 0 < m) :
    ∀ fuel e, powModAux a m fuel e < m
  | 0, _ => Nat.mod_lt _ hm
  | fuel + 1, e => by
    simp only [powModAux]
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma powModAux_spec (a m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → ((powModAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux, ZMod.natCast_mod]
  | fuel + 1, e, he => by
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private lemma mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, (∀ r ∈ l, r.Prime) → q ∣ l.prod → q ∈ l
  | [], _, hd => by
    simp at hd
    exact absurd hd hq.ne_one
  | r :: rs, hall, hd => by
    rw [List.prod_cons] at hd
    have hr : r.Prime := hall r (List.mem_cons.mpr (Or.inl rfl))
    rcases hq.dvd_mul.mp hd with hqr | hqrs
    · have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq hr).mp hqr
      exact List.mem_cons.mpr (Or.inl heq)
    · exact List.mem_cons.mpr (Or.inr (mem_of_prime_dvd_prod hq
        (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))) hqrs))

private lemma prime_of_pratt (p a : ℕ) (qs : List ℕ)
    (hp1 : 1 < p) (hp_lt : p < 2 ^ 32)
    (hprod : qs.prod = p - 1)
    (hqs : ∀ q ∈ qs, q.Prime)
    (ha : powModAux a p 32 (p - 1) = 1)
    (hd : ∀ q ∈ qs, powModAux a p 32 ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← powModAux_spec a p 32 (p - 1) (by omega), ha, Nat.cast_one]
  · intro q hq hqdvd
    have hq_mem : q ∈ qs := mem_of_prime_dvd_prod hq hqs (hprod.symm ▸ hqdvd)
    have hne := hd q hq_mem
    have hdiv_lt : (p - 1) / q < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
    have hlt : powModAux a p 32 ((p - 1) / q) < p := powModAux_lt a p (by omega) 32 ((p - 1) / q)
    intro heq
    rw [← powModAux_spec a p 32 ((p - 1) / q) hdiv_lt] at heq
    have hmod : powModAux a p 32 ((p - 1) / q) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' (powModAux a p 32 ((p - 1) / q)) 1 p).mp (by simpa using heq)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at hmod
    exact hne hmod

private lemma prime_523 : Nat.Prime 523 :=
  prime_of_pratt 523 2 [2, 3, 3, 29] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_541 : Nat.Prime 541 :=
  prime_of_pratt 541 2 [2, 2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_547 : Nat.Prime 547 :=
  prime_of_pratt 547 2 [2, 3, 7, 13] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_617 : Nat.Prime 617 :=
  prime_of_pratt 617 3 [2, 2, 2, 7, 11] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_641 : Nat.Prime 641 :=
  prime_of_pratt 641 3 [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_653 : Nat.Prime 653 :=
  prime_of_pratt 653 2 [2, 2, 163] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_677 : Nat.Prime 677 :=
  prime_of_pratt 677 2 [2, 2, 13, 13] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_691 : Nat.Prime 691 :=
  prime_of_pratt 691 3 [2, 3, 5, 23] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_761 : Nat.Prime 761 :=
  prime_of_pratt 761 6 [2, 2, 2, 5, 19] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_787 : Nat.Prime 787 :=
  prime_of_pratt 787 2 [2, 3, 131] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_907 : Nat.Prime 907 :=
  prime_of_pratt 907 2 [2, 3, 151] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_977 : Nat.Prime 977 :=
  prime_of_pratt 977 3 [2, 2, 2, 2, 61] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1009 : Nat.Prime 1009 :=
  prime_of_pratt 1009 11 [2, 2, 2, 2, 3, 3, 7] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1021 : Nat.Prime 1021 :=
  prime_of_pratt 1021 10 [2, 2, 3, 5, 17] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1051 : Nat.Prime 1051 :=
  prime_of_pratt 1051 7 [2, 3, 5, 5, 7] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1123 : Nat.Prime 1123 :=
  prime_of_pratt 1123 2 [2, 3, 11, 17] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1171 : Nat.Prime 1171 :=
  prime_of_pratt 1171 2 [2, 3, 3, 5, 13] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1423 : Nat.Prime 1423 :=
  prime_of_pratt 1423 3 [2, 3, 3, 79] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1433 : Nat.Prime 1433 :=
  prime_of_pratt 1433 3 [2, 2, 2, 179] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1447 : Nat.Prime 1447 :=
  prime_of_pratt 1447 3 [2, 3, 241] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1489 : Nat.Prime 1489 :=
  prime_of_pratt 1489 14 [2, 2, 2, 2, 3, 31] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1543 : Nat.Prime 1543 :=
  prime_of_pratt 1543 5 [2, 3, 257] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1613 : Nat.Prime 1613 :=
  prime_of_pratt 1613 3 [2, 2, 13, 31] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1669 : Nat.Prime 1669 :=
  prime_of_pratt 1669 2 [2, 2, 3, 139] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1697 : Nat.Prime 1697 :=
  prime_of_pratt 1697 3 [2, 2, 2, 2, 2, 53] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1783 : Nat.Prime 1783 :=
  prime_of_pratt 1783 10 [2, 3, 3, 3, 3, 11] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1789 : Nat.Prime 1789 :=
  prime_of_pratt 1789 6 [2, 2, 3, 149] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1811 : Nat.Prime 1811 :=
  prime_of_pratt 1811 6 [2, 5, 181] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3011 : Nat.Prime 3011 :=
  prime_of_pratt 3011 2 [2, 5, 7, 43] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3083 : Nat.Prime 3083 :=
  prime_of_pratt 3083 2 [2, 23, 67] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3323 : Nat.Prime 3323 :=
  prime_of_pratt 3323 2 [2, 11, 151] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3373 : Nat.Prime 3373 :=
  prime_of_pratt 3373 5 [2, 2, 3, 281] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3727 : Nat.Prime 3727 :=
  prime_of_pratt 3727 3 [2, 3, 3, 3, 3, 23] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_4201 : Nat.Prime 4201 :=
  prime_of_pratt 4201 11 [2, 2, 2, 3, 5, 5, 7] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private def smallP (q : ℕ) : ℕ :=
  match q with
  | 3 => 5
  | 5 => 19
  | 7 => 13
  | 11 => 43
  | 13 => 103
  | 17 => 67
  | 19 => 37
  | 23 => 137
  | 29 => 173
  | 31 => 61
  | 37 => 73
  | 41 => 163
  | 43 => 257
  | 47 => 281
  | 53 => 211
  | 59 => 353
  | 61 => 487
  | 67 => 401
  | 71 => 283
  | 79 => 157
  | 83 => 331
  | 97 => 193
  | 139 => 277
  | 157 => 313
  | 199 => 397
  | 211 => 421
  | 229 => 457
  | _ => 0

private def bigQs : List ℕ := [73, 89, 101, 103, 107, 109, 113, 127, 131, 137, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 223, 227, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293]

private abbrev SmallCheck (q : ℕ) : Prop :=
  q.Prime → q % 2 = 1 → q ∈ bigQs ∨ ((smallP q).Prime ∧ q ∣ smallP q + 1 ∧ (smallP q + 1) ^ 2 ≤ 8 * q ^ 3)

private lemma check_0 : ∀ k < 50, SmallCheck (0 + k) := by decide +kernel
private lemma check_1 : ∀ k < 50, SmallCheck (50 + k) := by decide +kernel
private lemma check_2 : ∀ k < 50, SmallCheck (100 + k) := by decide +kernel
private lemma check_3 : ∀ k < 50, SmallCheck (150 + k) := by decide +kernel
private lemma check_4 : ∀ k < 50, SmallCheck (200 + k) := by decide +kernel
private lemma check_5 : ∀ k < 51, SmallCheck (250 + k) := by decide +kernel

private lemma solve_big (q : ℕ) (hq : q ∈ bigQs) : ∃ p : ℕ, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ 3 := by
  simp only [bigQs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1021, prime_1021, by decide, by decide⟩
  · exact ⟨1423, prime_1423, by decide, by decide⟩
  · exact ⟨1009, prime_1009, by decide, by decide⟩
  · exact ⟨617, prime_617, by decide, by decide⟩
  · exact ⟨641, prime_641, by decide, by decide⟩
  · exact ⟨653, prime_653, by decide, by decide⟩
  · exact ⟨677, prime_677, by decide, by decide⟩
  · exact ⟨761, prime_761, by decide, by decide⟩
  · exact ⟨523, prime_523, by decide, by decide⟩
  · exact ⟨547, prime_547, by decide, by decide⟩
  · exact ⟨1489, prime_1489, by decide, by decide⟩
  · exact ⟨1811, prime_1811, by decide, by decide⟩
  · exact ⟨977, prime_977, by decide, by decide⟩
  · exact ⟨1669, prime_1669, by decide, by decide⟩
  · exact ⟨691, prime_691, by decide, by decide⟩
  · exact ⟨1789, prime_1789, by decide, by decide⟩
  · exact ⟨1447, prime_1447, by decide, by decide⟩
  · exact ⟨4201, prime_4201, by decide, by decide⟩
  · exact ⟨1543, prime_1543, by decide, by decide⟩
  · exact ⟨787, prime_787, by decide, by decide⟩
  · exact ⟨1783, prime_1783, by decide, by decide⟩
  · exact ⟨907, prime_907, by decide, by decide⟩
  · exact ⟨3727, prime_3727, by decide, by decide⟩
  · exact ⟨1433, prime_1433, by decide, by decide⟩
  · exact ⟨3373, prime_3373, by decide, by decide⟩
  · exact ⟨3011, prime_3011, by decide, by decide⟩
  · exact ⟨3083, prime_3083, by decide, by decide⟩
  · exact ⟨1051, prime_1051, by decide, by decide⟩
  · exact ⟨1613, prime_1613, by decide, by decide⟩
  · exact ⟨541, prime_541, by decide, by decide⟩
  · exact ⟨3323, prime_3323, by decide, by decide⟩
  · exact ⟨1123, prime_1123, by decide, by decide⟩
  · exact ⟨1697, prime_1697, by decide, by decide⟩
  · exact ⟨1171, prime_1171, by decide, by decide⟩

theorem OMA.solution : OMA.R_oeis_a120292_R2_H1_R1.H1 := by
  intro q hle hqp hqodd
  have hmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
  have hchk : SmallCheck q := by
    by_cases h0 : q < 50
    · have := check_0 q h0; simpa using this
    · by_cases h1 : q < 100
      · have := check_1 (q - 50) (by omega); rwa [show 50 + (q - 50) = q by omega] at this
      · by_cases h2 : q < 150
        · have := check_2 (q - 100) (by omega); rwa [show 100 + (q - 100) = q by omega] at this
        · by_cases h3 : q < 200
          · have := check_3 (q - 150) (by omega); rwa [show 150 + (q - 150) = q by omega] at this
          · by_cases h4 : q < 250
            · have := check_4 (q - 200) (by omega); rwa [show 200 + (q - 200) = q by omega] at this
            · have := check_5 (q - 250) (by omega); rwa [show 250 + (q - 250) = q by omega] at this
  rcases hchk hqp hmod with hbig | hsm
  · exact solve_big q hbig
  · exact ⟨smallP q, hsm⟩
