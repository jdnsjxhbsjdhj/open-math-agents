import OMAStatements.S_oeis_a268466

-- The power-of-two family and order argument were noted by Sungsoo Na.
-- Source: https://oeis.org/A268466
open OMA.S_oeis_a268466 in
theorem OMA.solution : type_of% @OMA.S_oeis_a268466.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 ^ (k+1))
    (fun _ _ h => by simpa using Nat.pow_right_injective (le_refl 2) h) ?_
  intro k
  let n := 2^(k+1)
  have hn : 2 ≤ n := by unfold n; rw [pow_succ]; have := Nat.one_le_two_pow (n:=k); omega
  refine ⟨hn, ?_⟩
  have cand : n+1 ∈ {m : ℕ | 1 < m ∧ m^m ≡ 1 [MOD n]} :=
    ⟨by omega, by simpa using (show n+1 ≡ 1 [MOD n] by simp [Nat.ModEq]).pow (n+1)⟩
  have least : a n = n+1 := by
    refine le_antisymm (Nat.sInf_le cand) (le_csInf ⟨_,cand⟩ ?_)
    rintro m ⟨hm,h⟩
    have co : m.Coprime n := Nat.Coprime.of_dvd_left (dvd_pow_self _ (by omega : m ≠ 0))
      (by simp [Nat.Coprime,h.gcd_eq])
    have ord (i : ℕ) (hi : m^i ≡ 1 [MOD n]) : orderOf (m : ZMod n) ∣ i :=
      orderOf_dvd_of_pow_eq_one (by simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi)
    have key := ord _ (Nat.ModEq.pow_totient co)
    rw [show n.totient = 2^k by unfold n; rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp] at key
    have e := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
      ((Nat.dvd_gcd (ord _ h) (key.trans (pow_dvd_pow 2 k.le_succ))).trans co.dvd))
    have e' : (1 : ℕ) ≡ m [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using e.symm)
    have := Nat.le_of_dvd (by omega : 0 < m-1) e'.dvd'
    omega
  rw [least, (even_two.pow_of_ne_zero (by omega) : Even (2^(k+1))).neg_one_pow]
  simp [n]
