import OMAReductions.R_oeis_a160023_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step oeis-a160023.R1.H2.R1.H1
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
    (hp1 : 1 < p) (hp_lt : p < 2 ^ 40)
    (hprod : qs.prod = p - 1)
    (hqs : ∀ q ∈ qs, q.Prime)
    (ha : powModAux a p 40 (p - 1) = 1)
    (hd : ∀ q ∈ qs, powModAux a p 40 ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← powModAux_spec a p 40 (p - 1) (by omega), ha, Nat.cast_one]
  · intro q hq hqdvd
    have hq_mem : q ∈ qs := mem_of_prime_dvd_prod hq hqs (hprod.symm ▸ hqdvd)
    have hne := hd q hq_mem
    have hdiv_lt : (p - 1) / q < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self (p - 1) q) (by omega)
    have hlt : powModAux a p 40 ((p - 1) / q) < p := powModAux_lt a p (by omega) 40 ((p - 1) / q)
    intro heq
    rw [← powModAux_spec a p 40 ((p - 1) / q) hdiv_lt] at heq
    have hmod : powModAux a p 40 ((p - 1) / q) % p = 1 % p :=
      (ZMod.natCast_eq_natCast_iff' (powModAux a p 40 ((p - 1) / q)) 1 p).mp (by simpa using heq)
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at hmod
    exact hne hmod

private lemma prime_38959 : Nat.Prime 38959 :=
  prime_of_pratt 38959 3 [2, 3, 43, 151] (by decide) (by decide) (by decide)
    (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
private lemma prime_389591 : Nat.Prime 389591 :=
  prime_of_pratt 389591 11 [2, 5, 38959] (by decide) (by decide) (by decide)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · exact prime_38959)
    (by decide +kernel) (by decide +kernel)
private lemma prime_10316369681 : Nat.Prime 10316369681 :=
  prime_of_pratt 10316369681 3 [2, 2, 2, 2, 5, 331, 389591] (by decide) (by decide) (by decide)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact prime_389591)
    (by decide +kernel) (by decide +kernel)
private lemma prime_20632739363 : Nat.Prime 20632739363 :=
  prime_of_pratt 20632739363 2 [2, 10316369681] (by decide) (by decide) (by decide)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · decide +kernel
      · exact prime_10316369681)
    (by decide +kernel) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a160023_R1_H2_R1.H1 := by
  intro n hn
  refine ⟨379, by omega, by decide +kernel, ?_⟩
  rw [show (379 : ℕ) ^ 4 + 7 ^ 4 + 3 ^ 4 = 20632739363 by decide]
  exact prime_20632739363
