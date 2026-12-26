import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

-- Step Erdos936.erdos_936.variants.two_pow_add_one.R2.H3.R1.H2.R1.H1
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

private lemma prime_354689 : Nat.Prime 354689 :=
  prime_of_pratt 354689 3 [2, 2, 2, 2, 2, 2, 2, 17, 163] (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H3_R1_H2_R1.H1 := by
  intro bound hbound
  refine Filter.eventually_atTop.mpr ⟨1, fun exponent hexp _ _ h354 _ hfac => ?_⟩
  have hmem : 354689 ∈ exponent.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_354689, h354, by omega⟩
  have hle : 354689 ≤ bound := hfac 354689 hmem
  omega
