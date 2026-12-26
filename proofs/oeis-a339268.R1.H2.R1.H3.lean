import OMAReductions.R_oeis_a339268_R1_H2_R1

/-!
Choose a period divisible by l-1 for every odd prime l ≤ B.
The uncovered residue then remains free of each such divisor by Fermat's theorem.
The divisor 2 is excluded independently by the oddness of c.
-/
theorem OMA.solution : OMA.R_oeis_a339268_R1_H2_R1.H3 := by
  intro c odd no B
  let T := (B+1).factorial
  have ht : 0 < T := Nat.factorial_pos _
  obtain ⟨r,_,free⟩ := no T ht
  let k := T*(B+c+1)+r
  have big : B+c+1 ≤ k := le_trans (Nat.le_mul_of_pos_left _ ht) (Nat.le_add_right _ _)
  let j := k-1
  have ej : j+1=k := by dsimp [j]; omega
  have cj : c ≤ j := by dsimp [j]; omega
  have size : c ≤ 2^j := cj.trans (Nat.lt_two_pow_self (n:=j)).le
  refine ⟨j,by dsimp [j]; omega,size,?_⟩
  intro l hl hB hd
  have low : c ≤ 2^(j+1) := size.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hit : c ≡ 2^(j+1) [MOD l] := (Nat.modEq_iff_dvd' low).mpr hd
  by_cases two : l=2
  · subst l
    have o := Nat.odd_iff.mp odd
    have zero : 2 ∣ 2^(j+1) := dvd_pow_self 2 (Nat.succ_ne_zero _)
    have bad := hit.trans zero.modEq_zero_nat
    change c % 2 = 0 % 2 at bad
    omega
  · have cop : Nat.Coprime 2 l := (Nat.coprime_primes Nat.prime_two hl).2 (Ne.symm two)
    have ft := Nat.ModEq.pow_totient cop
    rw [Nat.totient_prime hl] at ft
    have div : l-1 ∣ T := Nat.dvd_factorial (by have := hl.two_le; omega) (by omega)
    obtain ⟨t,dt⟩ := div
    have period : 2^T ≡ 1 [MOD l] := by rw [dt,pow_mul]; simpa using ft.pow t
    have periodicAt : 2^k ≡ 2^r [MOD l] := by
      dsimp [k]; rw [pow_add,pow_mul]; simpa using (period.pow (B+c+1)).mul_right (2^r)
    have dl : l ∣ 2^T-1 := period.symm.dvd'
    rw [ej] at hit
    exact free l hl dl (periodicAt.symm.trans hit.symm)
