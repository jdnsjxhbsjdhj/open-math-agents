import OMAStatements.S_oeis_a056606
import Mathlib.NumberTheory.Chebyshev

-- Credit: @Volkopat (first proof, #34969)
-- Credit: @StarrySky123123 (shortening)
-- Source: https://oeis.org/A056606
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a85fd08eaef545752298d180a3b8d45eea327ef/proofs/oeis-a056606.lean
-- Following the previous shortening (#130989), use the consecutive binomial identity.

open OMA.S_oeis_a056606 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a056606.main := by
  intro n h
  let L := (range (n+1)).lcm n.choose
  have up : L ∣ Nat.lcmUpto n :=
    lcm_dvd fun k hk => Chebyshev.choose_dvd_lcmUpto (by simpa using hk)
  have nz := ne_zero_of_dvd_ne_zero (Nat.lcmUpto_ne_zero n) up
  have odd : ¬2 ∣ L := fun e => h.not_two_dvd_nat
    (dvd_prod_of_mem id (Nat.prime_two.mem_primeFactors e nz))
  have low (d : ℕ) (hd : 0<d) (le : d≤n+1) : d ∣ (n+1)*L := by
    cases d with
    | zero => omega
    | succ i =>
      apply dvd_trans _ (Nat.mul_dvd_mul_left (n+1) (dvd_lcm (f:=n.choose) (mem_range.mpr le)))
      rw [Nat.add_one_mul_choose_eq]
      exact dvd_mul_left _ _
  have eq : n+1 = 2^Nat.log 2 (n+1) := by
    refine Nat.eq_of_dvd_of_lt_two_mul (by omega)
      (((Nat.prime_two.coprime_iff_not_dvd.mpr odd).pow_left _).dvd_of_dvd_mul_right
        (low _ (by positivity) (Nat.pow_log_le_self _ (by omega)))) ?_
    simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) (n+1)
  refine ⟨n,?_⟩
  change (∏ p ∈ L.primeFactors, p) = _
  congr 1
  ext p
  rw [mem_filter,mem_range]
  constructor
  · intro e
    have a := Nat.primeFactors_mono up (Nat.lcmUpto_ne_zero n) e
    rw [Nat.primeFactors_lcmUpto,Nat.mem_primesLE] at a
    have : p≠2 := by rintro rfl;exact odd (Nat.dvd_of_mem_primeFactors e)
    exact ⟨by omega,a.2,by have := a.2.two_le;omega⟩
  · rintro ⟨lt,hp,gt⟩
    refine hp.mem_primeFactors ((hp.dvd_mul.mp (low p hp.pos lt.le)).resolve_left ?_) nz
    rw [eq]
    exact fun e => gt.not_ge (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow e))
