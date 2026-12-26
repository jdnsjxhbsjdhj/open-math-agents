import OMAStatements.S_oeis_a291438

-- Reduction oeis-a291438.R1 of OEIS A291438 (the least even base 3 Sierpinski number).
-- Credit: @v3ai

/-!
# A291438: the covering-set half, proved; the minimality half, split by size

The parent states that `125050976086` is the least positive even `k` with `k * 3 ^ m + 1`
composite for every `m`, and that consequently `a(62525488043) = -1`.

* Proved here: `125050976086 * 3 ^ m + 1` is composite for every `m`. The exponent modulo `144`
  determines a prime of the covering set `{5, 7, 13, 17, 19, 37, 41, 73, 193, 757}` dividing it
  (each of these primes divides `3 ^ 144 - 1`), checked for the `144` residues by the kernel. This
  gives membership in the set and the value `a(62525488043) = -1`.
* Left open: no smaller positive even `k` has the property, that is, every positive even
  `k < 125050976086` has some prime `k * 3 ^ m + 1`. `H1` is the finite range `k < 1000` (there
  the least exponent giving a prime is at most `80`, reached at `k = 160`, a prime of 41 digits),
  and `H2` is the rest, the open base 3 Sierpinski problem.
-/

namespace OMA.R_oeis_a291438_R1

open OMA.S_oeis_a291438

/-- Small even `k`: every positive even `k < 1000` has a prime of the form `k * 3 ^ m + 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → Even k → k < 1000 → ∃ m : ℕ, (k * 3 ^ m + 1).Prime

/-- The remaining range: every even `k` with `1000 ≤ k < 125050976086` has a prime of the form
`k * 3 ^ m + 1` (the open base 3 Sierpinski problem). -/
def H2 : Prop :=
  ∀ k : ℕ, Even k → 1000 ≤ k → k < 125050976086 → ∃ m : ℕ, (k * 3 ^ m + 1).Prime

/-- The covering set: for each residue `r` of the exponent modulo `144`, one of ten primes `p`
with `3 ^ 144 ≡ 1 (mod p)` divides `125050976086 * 3 ^ r + 1`. -/
theorem cover : ∀ r < 144, ∃ p ∈ ([5, 7, 13, 17, 19, 37, 41, 73, 193, 757] : List ℕ),
    3 ^ 144 % p = 1 ∧ (125050976086 * 3 ^ r + 1) % p = 0 := by
  decide +kernel

theorem cover_primes : ∀ p ∈ ([5, 7, 13, 17, 19, 37, 41, 73, 193, 757] : List ℕ), p.Prime := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem cover_small : ∀ p ∈ ([5, 7, 13, 17, 19, 37, 41, 73, 193, 757] : List ℕ), p ≤ 757 := by
  decide

/-- `125050976086 * 3 ^ m + 1` is composite for every `m` (the known half). -/
theorem composite (m : ℕ) : ¬ (125050976086 * 3 ^ m + 1).Prime := by
  intro hprime
  obtain ⟨p, hp, h144, hr⟩ := cover (m % 144) (Nat.mod_lt _ (by norm_num))
  have hpP : p.Prime := cover_primes p hp
  have hle : p ≤ 757 := cover_small p hp
  have hpow : 3 ^ m = (3 ^ 144) ^ (m / 144) * 3 ^ (m % 144) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hmod : (125050976086 * 3 ^ m + 1) % p = (125050976086 * 3 ^ (m % 144) + 1) % p := by
    have h1 : (3 ^ 144) ^ (m / 144) % p = 1 := by
      rw [Nat.pow_mod, h144, one_pow, Nat.one_mod_eq_one.mpr hpP.ne_one]
    have h2 : 3 ^ m % p = 3 ^ (m % 144) % p := by
      rw [hpow, Nat.mul_mod, h1, one_mul, Nat.mod_mod]
    rw [Nat.add_mod, Nat.mul_mod, h2, ← Nat.mul_mod, ← Nat.add_mod]
  have hdvd : p ∣ 125050976086 * 3 ^ m + 1 := Nat.dvd_of_mod_eq_zero (hmod.trans hr)
  have hbig : 757 < 125050976086 * 3 ^ m + 1 := by
    have : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h | h
  · exact hpP.ne_one h
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a291438.main := by
  intro h1 h2
  refine ⟨⟨⟨by norm_num, by decide, composite⟩, ?_⟩, ?_⟩
  · rintro k ⟨hk, hev, hcomp⟩
    by_contra hlt'
    have hlt : k < 125050976086 := not_le.mp hlt'
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (k * 3 ^ m + 1).Prime := by
      by_cases hs : k < 1000
      · exact h1 k hk hev hs
      · exact h2 k hev (by omega) hlt
    exact hcomp m hm
  · unfold a
    rw [if_neg]
    rintro ⟨m, hm⟩
    exact composite m (by simpa using hm)

end OMA.R_oeis_a291438_R1
