import OMAStatements.S_oeis_a279419

/-!
Every integer of the form 2310j + 478 belongs to A284919, and its successor belongs to A277688.
In either putative triple of primes, reduction modulo 3 forces one of the primes to be 3, and the
remaining possibilities have divisors 5, 7 or 11. Shorter version of the merged proof: both
memberships are closed by one tactic chain.
-/

open OMA.S_oeis_a279419 in
theorem OMA.solution : type_of% @OMA.S_oeis_a279419.main := by
  have r {p} (q) (hp : p.Prime) (h : 1 < q := by decide) : q ∣ p → p = q :=
    fun h' => (((Nat.dvd_prime hp).1 h').resolve_left (by omega)).symm
  refine Set.infinite_of_forall_exists_gt fun N => ⟨2310 * N + 478,
    ⟨⟨⟨1155 * N + 239, by omega⟩, ?_⟩, .inr ⟨⟨1155 * N + 239, by omega⟩, ?_⟩⟩, by omega⟩ <;>
  rintro ⟨p, hl, hp, hm, ha⟩ <;> have := r 3 hp <;> have := r 3 hm <;> have := r 3 ha <;>
  have := r 5 hp <;> have := r 5 hm <;> have := r 7 hp <;> have := r 11 hm <;>
  rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h <;> omega
