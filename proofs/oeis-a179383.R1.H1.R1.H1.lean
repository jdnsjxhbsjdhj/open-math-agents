import OMAReductions.R_oeis_a179383_R1_H1_R1

-- Credit: @kumagi
-- A finite interval cover for the primitive-root condition of @minimumnz.
namespace RecordCover

def primes : List ℕ := [5,11,13,19,29,37,53,67,83,107,139,181,227,293]

/-- Test the order by checking that the first positive return occurs at p - 1. -/
def test (p : ℕ) : Bool :=
  decide (3 ≤ p) && decide p.Prime && (2^(p-1) % p == 1) &&
    (List.range (p-1)).all (fun i => i == 0 || !(2^i % p == 1))

lemma residue (p i : ℕ) (hp : 3 ≤ p) :
    (2 : ZMod p)^i = 1 ↔ 2^i % p = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' (2^i) 1 p
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.mod_eq_of_lt (show 1 < p by omega)]
    using h

lemma certified (p : ℕ) (hp : p ∈ primes) :
    p.Prime ∧ 3 ≤ p ∧ orderOf (2 : ZMod p) = p-1 := by
  have ok : primes.all test = true := by decide +kernel
  have h := List.all_eq_true.mp ok p hp
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨lo, prime⟩, eq⟩, small⟩ := h
  refine ⟨prime, lo, (orderOf_eq_iff (by omega : 0 < p-1)).mpr
    ⟨(residue p _ lo).mpr eq, ?_⟩⟩
  intro i hi hpos he
  exact ((small i (List.mem_range.mpr hi)).resolve_left hpos.ne') ((residue p i lo).mp he)

/-- The generic upper bound from φ(d) ≤ d-1 fails to give a witness at 9.
There φ(9) = 6, so the required lower endpoint is exactly 5. -/
def lower (d : ℕ) := if d = 9 then 5 else (d-1)/2 + d/4

lemma lower_bound (d : ℕ) (hd : 5 ≤ d) : d.totient/2 + d/4 ≤ lower d := by
  unfold lower
  split
  · next h =>
      subst d
      have h9 : Nat.totient 9 = 6 := by decide +kernel
      rw [h9]
  · have := Nat.totient_lt d (by omega)
    omega

lemma cover (d : ℕ) (hd : 5 ≤ d) (hi : d ≤ 305) (ho : Odd d) :
    ∃ q ∈ primes, lower d ≤ q ∧ q ≤ d := by
  have table : (List.range 306).all (fun n => decide (n < 5) || (n % 2 == 0) ||
      primes.any (fun q => decide (lower n ≤ q) && decide (q ≤ n))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp table d (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨k,hk⟩ := ho
  exact h.resolve_left (by omega)

end RecordCover

theorem OMA.solution : OMA.R_oeis_a179383_R1_H1_R1.H1 := by
  intro d hd hi ho
  obtain ⟨q, hq, hlo, hhi⟩ := RecordCover.cover d hd hi ho
  obtain ⟨prime, ge, ord⟩ := RecordCover.certified q hq
  exact ⟨q, prime, ge, ord, (RecordCover.lower_bound d hd).trans hlo, hhi⟩
