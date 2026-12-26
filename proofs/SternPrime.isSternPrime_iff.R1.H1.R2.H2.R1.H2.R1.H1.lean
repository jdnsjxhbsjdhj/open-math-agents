import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1

-- Factorial sieve specialized from oeis-a259764.R1.H1.
private theorem sieve {x : ℕ} (lo : 52 < x) (hi : x ≤ 52^2) :
    x.gcd (Nat.factorial 52) = 1 ↔ x.Prime := by
  constructor
  · intro h
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega : 0 < x) hn
    have hp := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
    have hl : x.minFac ≤ 52 := by nlinarith
    have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (Nat.dvd_factorial (by omega) hl)
    rw [h] at hd
    have := Nat.dvd_one.mp hd
    omega
  · intro hp
    exact hp.coprime_iff_not_dvd.mpr (fun h => lo.not_ge (hp.dvd_factorial.mp h))

-- Every prime in this progression has a witness, including those excluded
-- by the two square hypotheses. It suffices to try b through 9.
set_option maxHeartbeats 4000000 in
private theorem window : ∀ i : Fin 333, let q := 1646 + 3*i.val
    q.gcd (Nat.factorial 52) = 1 → ∃ b : Fin 10, 0 < b.val ∧ (18*b.val^2) % 5 ≠ q % 5 ∧
      52 < q - 18*b.val^2 ∧ (q - 18*b.val^2).gcd (Nat.factorial 52) = 1 := by decide +kernel

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro q lo hi hp hr _ _
  let i : Fin 333 := ⟨(q-1646)/3, by omega⟩
  have he : q = 1646 + 3*i.val := by simp only [i]; omega
  have hg := (sieve (x := q) (by omega) (by omega)).mpr hp
  rw [he] at hg ⊢
  obtain ⟨b,hb,hm,hl,hg'⟩ := window i hg
  exact ⟨b.val,hb,hm,(sieve hl (by omega)).mp hg'⟩
