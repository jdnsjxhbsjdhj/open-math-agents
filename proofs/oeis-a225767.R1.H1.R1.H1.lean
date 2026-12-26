import OMAReductions.R_oeis_a225767_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step oeis-a225767.R1.H1.R1.H1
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

private lemma prime_503 : Nat.Prime 503 :=
  prime_of_pratt 503 5 [2, 251] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_509 : Nat.Prime 509 :=
  prime_of_pratt 509 2 [2, 2, 127] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_521 : Nat.Prime 521 :=
  prime_of_pratt 521 3 [2, 2, 2, 5, 13] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_541 : Nat.Prime 541 :=
  prime_of_pratt 541 2 [2, 2, 3, 3, 3, 5] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_601 : Nat.Prime 601 :=
  prime_of_pratt 601 7 [2, 2, 2, 3, 5, 5] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_607 : Nat.Prime 607 :=
  prime_of_pratt 607 3 [2, 3, 101] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_617 : Nat.Prime 617 :=
  prime_of_pratt 617 3 [2, 2, 2, 7, 11] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_823 : Nat.Prime 823 :=
  prime_of_pratt 823 3 [2, 3, 137] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_853 : Nat.Prime 853 :=
  prime_of_pratt 853 2 [2, 2, 3, 71] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1021 : Nat.Prime 1021 :=
  prime_of_pratt 1021 10 [2, 2, 3, 5, 17] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1031 : Nat.Prime 1031 :=
  prime_of_pratt 1031 14 [2, 5, 103] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1033 : Nat.Prime 1033 :=
  prime_of_pratt 1033 5 [2, 2, 2, 3, 43] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1151 : Nat.Prime 1151 :=
  prime_of_pratt 1151 17 [2, 5, 5, 23] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1223 : Nat.Prime 1223 :=
  prime_of_pratt 1223 5 [2, 13, 47] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1613 : Nat.Prime 1613 :=
  prime_of_pratt 1613 3 [2, 2, 13, 31] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1699 : Nat.Prime 1699 :=
  prime_of_pratt 1699 3 [2, 3, 283] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2063 : Nat.Prime 2063 :=
  prime_of_pratt 2063 5 [2, 1031] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · exact prime_1031)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2423 : Nat.Prime 2423 :=
  prime_of_pratt 2423 5 [2, 7, 173] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2467 : Nat.Prime 2467 :=
  prime_of_pratt 2467 2 [2, 3, 3, 137] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2689 : Nat.Prime 2689 :=
  prime_of_pratt 2689 19 [2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2851 : Nat.Prime 2851 :=
  prime_of_pratt 2851 2 [2, 3, 5, 5, 19] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3169 : Nat.Prime 3169 :=
  prime_of_pratt 3169 7 [2, 2, 2, 2, 2, 3, 3, 11] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3181 : Nat.Prime 3181 :=
  prime_of_pratt 3181 7 [2, 2, 3, 5, 53] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3187 : Nat.Prime 3187 :=
  prime_of_pratt 3187 2 [2, 3, 3, 3, 59] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3209 : Nat.Prime 3209 :=
  prime_of_pratt 3209 3 [2, 2, 2, 401] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3217 : Nat.Prime 3217 :=
  prime_of_pratt 3217 5 [2, 2, 2, 2, 3, 67] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3253 : Nat.Prime 3253 :=
  prime_of_pratt 3253 2 [2, 2, 3, 271] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3257 : Nat.Prime 3257 :=
  prime_of_pratt 3257 3 [2, 2, 2, 11, 37] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3259 : Nat.Prime 3259 :=
  prime_of_pratt 3259 3 [2, 3, 3, 181] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3299 : Nat.Prime 3299 :=
  prime_of_pratt 3299 2 [2, 17, 97] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3307 : Nat.Prime 3307 :=
  prime_of_pratt 3307 2 [2, 3, 19, 29] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3319 : Nat.Prime 3319 :=
  prime_of_pratt 3319 6 [2, 3, 7, 79] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3329 : Nat.Prime 3329 :=
  prime_of_pratt 3329 3 [2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3359 : Nat.Prime 3359 :=
  prime_of_pratt 3359 11 [2, 23, 73] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3371 : Nat.Prime 3371 :=
  prime_of_pratt 3371 2 [2, 5, 337] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3389 : Nat.Prime 3389 :=
  prime_of_pratt 3389 3 [2, 2, 7, 11, 11] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3413 : Nat.Prime 3413 :=
  prime_of_pratt 3413 2 [2, 2, 853] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_853)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3643 : Nat.Prime 3643 :=
  prime_of_pratt 3643 2 [2, 3, 607] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_607)
    (by decide +kernel) (by decide +kernel)

private lemma prime_4273 : Nat.Prime 4273 :=
  prime_of_pratt 4273 5 [2, 2, 2, 2, 3, 89] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_4733 : Nat.Prime 4733 :=
  prime_of_pratt 4733 5 [2, 2, 7, 13, 13] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_11519 : Nat.Prime 11519 :=
  prime_of_pratt 11519 7 [2, 13, 443] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16831 : Nat.Prime 16831 :=
  prime_of_pratt 16831 6 [2, 3, 3, 5, 11, 17] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16883 : Nat.Prime 16883 :=
  prime_of_pratt 16883 2 [2, 23, 367] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16921 : Nat.Prime 16921 :=
  prime_of_pratt 16921 17 [2, 2, 2, 3, 3, 5, 47] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16927 : Nat.Prime 16927 :=
  prime_of_pratt 16927 6 [2, 3, 7, 13, 31] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16993 : Nat.Prime 16993 :=
  prime_of_pratt 16993 10 [2, 2, 2, 2, 2, 3, 3, 59] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_17093 : Nat.Prime 17093 :=
  prime_of_pratt 17093 2 [2, 2, 4273] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_4273)
    (by decide +kernel) (by decide +kernel)

private lemma prime_17107 : Nat.Prime 17107 :=
  prime_of_pratt 17107 3 [2, 3, 2851] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_2851)
    (by decide +kernel) (by decide +kernel)

private lemma prime_23321 : Nat.Prime 23321 :=
  prime_of_pratt 23321 3 [2, 2, 2, 5, 11, 53] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_23473 : Nat.Prime 23473 :=
  prime_of_pratt 23473 5 [2, 2, 2, 2, 3, 3, 163] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_27847 : Nat.Prime 27847 :=
  prime_of_pratt 27847 6 [2, 3, 3, 7, 13, 17] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_59167 : Nat.Prime 59167 :=
  prime_of_pratt 59167 3 [2, 3, 3, 19, 173] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_59209 : Nat.Prime 59209 :=
  prime_of_pratt 59209 11 [2, 2, 2, 3, 2467] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2467)
    (by decide +kernel) (by decide +kernel)

private lemma prime_59219 : Nat.Prime 59219 :=
  prime_of_pratt 59219 2 [2, 29, 1021] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_1021)
    (by decide +kernel) (by decide +kernel)

private lemma prime_59233 : Nat.Prime 59233 :=
  prime_of_pratt 59233 5 [2, 2, 2, 2, 2, 3, 617] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_617)
    (by decide +kernel) (by decide +kernel)

private lemma prime_59333 : Nat.Prime 59333 :=
  prime_of_pratt 59333 2 [2, 2, 7, 13, 163] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_80651 : Nat.Prime 80651 :=
  prime_of_pratt 80651 2 [2, 5, 5, 1613] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1613)
    (by decide +kernel) (by decide +kernel)

private lemma prime_141991 : Nat.Prime 141991 :=
  prime_of_pratt 141991 3 [2, 3, 5, 4733] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_4733)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161137 : Nat.Prime 161137 :=
  prime_of_pratt 161137 5 [2, 2, 2, 2, 3, 3, 3, 373] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161141 : Nat.Prime 161141 :=
  prime_of_pratt 161141 3 [2, 2, 5, 7, 1151] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1151)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161149 : Nat.Prime 161149 :=
  prime_of_pratt 161149 2 [2, 2, 3, 13, 1033] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1033)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161263 : Nat.Prime 161263 :=
  prime_of_pratt 161263 5 [2, 3, 3, 17, 17, 31] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161267 : Nat.Prime 161267 :=
  prime_of_pratt 161267 2 [2, 7, 11519] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_11519)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161281 : Nat.Prime 161281 :=
  prime_of_pratt 161281 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161303 : Nat.Prime 161303 :=
  prime_of_pratt 161303 5 [2, 80651] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · exact prime_80651)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161309 : Nat.Prime 161309 :=
  prime_of_pratt 161309 2 [2, 2, 7, 7, 823] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_823)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161323 : Nat.Prime 161323 :=
  prime_of_pratt 161323 3 [2, 3, 7, 23, 167] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_161341 : Nat.Prime 161341 :=
  prime_of_pratt 161341 2 [2, 2, 3, 5, 2689] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2689)
    (by decide +kernel) (by decide +kernel)

private lemma prime_371341 : Nat.Prime 371341 :=
  prime_of_pratt 371341 7 [2, 2, 3, 3, 5, 2063] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2063)
    (by decide +kernel) (by decide +kernel)

private lemma prime_371587 : Nat.Prime 371587 :=
  prime_of_pratt 371587 2 [2, 3, 17, 3643] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_3643)
    (by decide +kernel) (by decide +kernel)

private lemma prime_759617 : Nat.Prime 759617 :=
  prime_of_pratt 759617 3 [2, 2, 2, 2, 2, 2, 11, 13, 83] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1419911 : Nat.Prime 1419911 :=
  prime_of_pratt 1419911 11 [2, 5, 141991] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_141991)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1420009 : Nat.Prime 1420009 :=
  prime_of_pratt 1420009 11 [2, 2, 2, 3, 59167] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_59167)
    (by decide +kernel) (by decide +kernel)

private lemma prime_1503739 : Nat.Prime 1503739 :=
  prime_of_pratt 1503739 2 [2, 3, 3, 3, 27847] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_27847)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2476307 : Nat.Prime 2476307 :=
  prime_of_pratt 2476307 2 [2, 7, 73, 2423] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2423)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2917891 : Nat.Prime 2917891 :=
  prime_of_pratt 2917891 3 [2, 3, 3, 3, 5, 101, 107] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_3062681 : Nat.Prime 3062681 :=
  prime_of_pratt 3062681 3 [2, 2, 2, 5, 23, 3329] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_3329)
    (by decide +kernel) (by decide +kernel)

private lemma prime_4084303 : Nat.Prime 4084303 :=
  prime_of_pratt 4084303 3 [2, 3, 29, 23473] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_23473)
    (by decide +kernel) (by decide +kernel)

private lemma prime_4084397 : Nat.Prime 4084397 :=
  prime_of_pratt 4084397 2 [2, 2, 601, 1699] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_601
    · exact prime_1699)
    (by decide +kernel) (by decide +kernel)

private lemma prime_6125363 : Nat.Prime 6125363 :=
  prime_of_pratt 6125363 2 [2, 3062681] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · exact prime_3062681)
    (by decide +kernel) (by decide +kernel)

private lemma prime_6436597 : Nat.Prime 6436597 :=
  prime_of_pratt 6436597 2 [2, 2, 3, 23, 23321] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_23321)
    (by decide +kernel) (by decide +kernel)

private lemma prime_7088833 : Nat.Prime 7088833 :=
  prime_of_pratt 7088833 5 [2, 2, 2, 2, 2, 2, 3, 3, 31, 397] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_9765793 : Nat.Prime 9765793 :=
  prime_of_pratt 9765793 5 [2, 2, 2, 2, 2, 3, 3, 3, 89, 127] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_16479493 : Nat.Prime 16479493 :=
  prime_of_pratt 16479493 2 [2, 2, 3, 43, 109, 293] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private lemma prime_36752179 : Nat.Prime 36752179 :=
  prime_of_pratt 36752179 2 [2, 3, 6125363] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_6125363)
    (by decide +kernel) (by decide +kernel)

private lemma prime_52522039 : Nat.Prime 52522039 :=
  prime_of_pratt 52522039 3 [2, 3, 3, 2917891] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_2917891)
    (by decide +kernel) (by decide +kernel)

private lemma prime_69344101 : Nat.Prime 69344101 :=
  prime_of_pratt 69344101 10 [2, 2, 3, 3, 3, 3, 5, 5, 7, 1223] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1223)
    (by decide +kernel) (by decide +kernel)

private lemma prime_90224341 : Nat.Prime 90224341 :=
  prime_of_pratt 90224341 6 [2, 2, 3, 5, 1503739] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_1503739)
    (by decide +kernel) (by decide +kernel)

private lemma prime_147008717 : Nat.Prime 147008717 :=
  prime_of_pratt 147008717 2 [2, 2, 36752179] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_36752179)
    (by decide +kernel) (by decide +kernel)

private lemma prime_496218311 : Nat.Prime 496218311 :=
  prime_of_pratt 496218311 7 [2, 5, 7, 7088833] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_7088833)
    (by decide +kernel) (by decide +kernel)

private lemma prime_593261749 : Nat.Prime 593261749 :=
  prime_of_pratt 593261749 2 [2, 2, 3, 3, 16479493] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact prime_16479493)
    (by decide +kernel) (by decide +kernel)

private lemma prime_992436623 : Nat.Prime 992436623 :=
  prime_of_pratt 992436623 5 [2, 496218311] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · exact prime_496218311)
    (by decide +kernel) (by decide +kernel)

private lemma prime_2373046997 : Nat.Prime 2373046997 :=
  prime_of_pratt 2373046997 2 [2, 2, 593261749] (by decide) (by decide) (by decide)
    (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact prime_593261749)
    (by decide +kernel) (by decide +kernel)

private def smallK (n : ℕ) : ℕ :=
  match n with
  | 2 => 1
  | 4 => 1
  | 6 => 1
  | 8 => 3
  | 10 => 1
  | 12 => 1
  | 14 => 3
  | 16 => 1
  | 18 => 1
  | 20 => 3
  | 22 => 1
  | 26 => 3
  | 28 => 1
  | 30 => 1
  | 34 => 3
  | 36 => 1
  | 38 => 3
  | 40 => 1
  | 42 => 1
  | 46 => 1
  | 50 => 3
  | 52 => 1
  | 58 => 1
  | 60 => 1
  | 64 => 3
  | 66 => 1
  | 68 => 3
  | 70 => 1
  | 72 => 1
  | 74 => 3
  | 78 => 1
  | 82 => 1
  | 88 => 1
  | 94 => 3
  | 96 => 1
  | 100 => 1
  | 102 => 1
  | 104 => 3
  | 106 => 1
  | 108 => 1
  | 110 => 3
  | 112 => 1
  | 116 => 3
  | 124 => 3
  | 126 => 1
  | 130 => 1
  | 136 => 1
  | 138 => 1
  | 140 => 3
  | 146 => 3
  | 148 => 1
  | 150 => 1
  | 154 => 3
  | 156 => 1
  | 158 => 3
  | 162 => 1
  | 166 => 1
  | 172 => 1
  | 176 => 3
  | 178 => 1
  | 180 => 1
  | 188 => 3
  | 190 => 1
  | 192 => 1
  | 196 => 1
  | 198 => 1
  | 200 => 3
  | 206 => 3
  | 210 => 1
  | 214 => 3
  | 218 => 3
  | 220 => 3
  | 222 => 1
  | 224 => 3
  | 226 => 1
  | 228 => 1
  | 232 => 1
  | 236 => 3
  | 238 => 1
  | 240 => 1
  | 244 => 3
  | 248 => 3
  | 250 => 1
  | 256 => 1
  | 262 => 1
  | 268 => 1
  | 270 => 1
  | 276 => 1
  | 280 => 1
  | 282 => 1
  | 292 => 1
  | _ => 0

private def bigNs : List ℕ := [24, 44, 48, 54, 56, 62, 76, 80, 84, 86, 90, 92, 98, 114, 118, 120, 122, 128, 132, 134, 142, 144, 152, 160, 164, 168, 170, 174, 182, 184, 186, 194, 202, 204, 208, 212, 216, 230, 234, 242, 246, 252, 254, 258, 260, 264, 266, 272, 274, 278, 284, 286, 288, 290, 294, 296, 298, 300]

private abbrev SmallCheck (n : ℕ) : Prop :=
  n = 0 ∨ n = 32 ∨ n ∈ bigNs ∨ (0 < smallK n ∧ (smallK n ^ 5 + n).Prime)

private lemma check_0 : ∀ j < 25, SmallCheck (2 * (0 + j)) := by decide +kernel
private lemma check_1 : ∀ j < 25, SmallCheck (2 * (25 + j)) := by decide +kernel
private lemma check_2 : ∀ j < 25, SmallCheck (2 * (50 + j)) := by decide +kernel
private lemma check_3 : ∀ j < 25, SmallCheck (2 * (75 + j)) := by decide +kernel
private lemma check_4 : ∀ j < 25, SmallCheck (2 * (100 + j)) := by decide +kernel
private lemma check_5 : ∀ j < 26, SmallCheck (2 * (125 + j)) := by decide +kernel

private lemma solve_big (n : ℕ) (hn : n ∈ bigNs) : ∃ k : ℕ, 0 < k ∧ (k ^ 5 + n).Prime := by
  simp only [bigNs, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 24 = 16831 by norm_num]; exact prime_16831⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 44 = 3169 by norm_num]; exact prime_3169⟩
  · exact ⟨13, by decide, by rw [show 13 ^ 5 + 48 = 371341 by norm_num]; exact prime_371341⟩
  · exact ⟨17, by decide, by rw [show 17 ^ 5 + 54 = 1419911 by norm_num]; exact prime_1419911⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 56 = 3181 by norm_num]; exact prime_3181⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 62 = 3187 by norm_num]; exact prime_3187⟩
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 76 = 16883 by norm_num]; exact prime_16883⟩
  · exact ⟨63, by decide, by rw [show 63 ^ 5 + 80 = 992436623 by norm_num]; exact prime_992436623⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 84 = 3209 by norm_num]; exact prime_3209⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 86 = 161137 by norm_num]; exact prime_161137⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 90 = 161141 by norm_num]; exact prime_161141⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 92 = 3217 by norm_num]; exact prime_3217⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 98 = 161149 by norm_num]; exact prime_161149⟩
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 114 = 16921 by norm_num]; exact prime_16921⟩
  · exact ⟨9, by decide, by rw [show 9 ^ 5 + 118 = 59167 by norm_num]; exact prime_59167⟩
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 120 = 16927 by norm_num]; exact prime_16927⟩
  · exact ⟨75, by decide, by rw [show 75 ^ 5 + 122 = 2373046997 by norm_num]; exact prime_2373046997⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 128 = 3253 by norm_num]; exact prime_3253⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 132 = 3257 by norm_num]; exact prime_3257⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 134 = 3259 by norm_num]; exact prime_3259⟩
  · exact ⟨39, by decide, by rw [show 39 ^ 5 + 142 = 90224341 by norm_num]; exact prime_90224341⟩
  · exact ⟨37, by decide, by rw [show 37 ^ 5 + 144 = 69344101 by norm_num]; exact prime_69344101⟩
  · exact ⟨17, by decide, by rw [show 17 ^ 5 + 152 = 1420009 by norm_num]; exact prime_1420009⟩
  · exact ⟨9, by decide, by rw [show 9 ^ 5 + 160 = 59209 by norm_num]; exact prime_59209⟩
  · exact ⟨35, by decide, by rw [show 35 ^ 5 + 164 = 52522039 by norm_num]; exact prime_52522039⟩
  · exact ⟨25, by decide, by rw [show 25 ^ 5 + 168 = 9765793 by norm_num]; exact prime_9765793⟩
  · exact ⟨9, by decide, by rw [show 9 ^ 5 + 170 = 59219 by norm_num]; exact prime_59219⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 174 = 3299 by norm_num]; exact prime_3299⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 182 = 3307 by norm_num]; exact prime_3307⟩
  · exact ⟨9, by decide, by rw [show 9 ^ 5 + 184 = 59233 by norm_num]; exact prime_59233⟩
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 186 = 16993 by norm_num]; exact prime_16993⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 194 = 3319 by norm_num]; exact prime_3319⟩
  · exact ⟨21, by decide, by rw [show 21 ^ 5 + 202 = 4084303 by norm_num]; exact prime_4084303⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 204 = 3329 by norm_num]; exact prime_3329⟩
  · exact ⟨19, by decide, by rw [show 19 ^ 5 + 208 = 2476307 by norm_num]; exact prime_2476307⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 212 = 161263 by norm_num]; exact prime_161263⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 216 = 161267 by norm_num]; exact prime_161267⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 230 = 161281 by norm_num]; exact prime_161281⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 234 = 3359 by norm_num]; exact prime_3359⟩
  · exact ⟨15, by decide, by rw [show 15 ^ 5 + 242 = 759617 by norm_num]; exact prime_759617⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 246 = 3371 by norm_num]; exact prime_3371⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 252 = 161303 by norm_num]; exact prime_161303⟩
  · exact ⟨23, by decide, by rw [show 23 ^ 5 + 254 = 6436597 by norm_num]; exact prime_6436597⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 258 = 161309 by norm_num]; exact prime_161309⟩
  · exact ⟨3, by decide, by rw [show 3 ^ 5 + 260 = 503 by norm_num]; exact prime_503⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 264 = 3389 by norm_num]; exact prime_3389⟩
  · exact ⟨3, by decide, by rw [show 3 ^ 5 + 266 = 509 by norm_num]; exact prime_509⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 272 = 161323 by norm_num]; exact prime_161323⟩
  · exact ⟨43, by decide, by rw [show 43 ^ 5 + 274 = 147008717 by norm_num]; exact prime_147008717⟩
  · exact ⟨3, by decide, by rw [show 3 ^ 5 + 278 = 521 by norm_num]; exact prime_521⟩
  · exact ⟨9, by decide, by rw [show 9 ^ 5 + 284 = 59333 by norm_num]; exact prime_59333⟩
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 286 = 17093 by norm_num]; exact prime_17093⟩
  · exact ⟨5, by decide, by rw [show 5 ^ 5 + 288 = 3413 by norm_num]; exact prime_3413⟩
  · exact ⟨11, by decide, by rw [show 11 ^ 5 + 290 = 161341 by norm_num]; exact prime_161341⟩
  · exact ⟨13, by decide, by rw [show 13 ^ 5 + 294 = 371587 by norm_num]; exact prime_371587⟩
  · exact ⟨21, by decide, by rw [show 21 ^ 5 + 296 = 4084397 by norm_num]; exact prime_4084397⟩
  · exact ⟨3, by decide, by rw [show 3 ^ 5 + 298 = 541 by norm_num]; exact prime_541⟩
  · exact ⟨7, by decide, by rw [show 7 ^ 5 + 300 = 17107 by norm_num]; exact prime_17107⟩

theorem OMA.solution : OMA.R_oeis_a225767_R1_H1_R1.H1 := by
  intro n hle h5 heven
  obtain ⟨j, hj⟩ := heven
  have hn2j : n = 2 * j := by omega
  have hcheck : SmallCheck n := by
    rw [hn2j]
    by_cases h0 : j < 25
    · have := check_0 j h0; simpa using this
    · by_cases h1 : j < 50
      · have := check_1 (j - 25) (by omega); rwa [show 25 + (j - 25) = j by omega] at this
      · by_cases h2 : j < 75
        · have := check_2 (j - 50) (by omega); rwa [show 50 + (j - 50) = j by omega] at this
        · by_cases h3 : j < 100
          · have := check_3 (j - 75) (by omega); rwa [show 75 + (j - 75) = j by omega] at this
          · by_cases h4 : j < 125
            · have := check_4 (j - 100) (by omega); rwa [show 100 + (j - 100) = j by omega] at this
            · have := check_5 (j - 125) (by omega); rwa [show 125 + (j - 125) = j by omega] at this
  rcases hcheck with rfl | rfl | hbig | ⟨hk, hp⟩
  · exact absurd (by norm_num) (h5 0)
  · exact absurd (by norm_num) (h5 2)
  · exact solve_big n hbig
  · exact ⟨smallK n, hk, hp⟩
