import OMAReductions.R_Erdos1059_erdos_1059_R1

open scoped Nat

namespace OMA.R_Erdos1059_erdos_1059_R1_H2_R1

/-- A finite covering problem. The same divisor of the modulus may cover many
factorial indices. The power bound measures how much compression is needed. -/
def H1 : Prop :=
  ∀ C B : ℕ, ∃ n m r : ℕ, B ≤ m ∧ n ≤ m ∧ m ^ C ≤ (n + 1)! ∧
    r.Coprime m ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ d : ℕ, 2 ≤ d ∧ d ∣ m ∧ k ! ≡ r [MOD d]

/-- A polynomial bound for finding many primes in a reduced residue class.
A least-prime bound of Linnik type suffices by lifting to a larger modulus. -/
def H2 : Prop :=
  ∃ C B : ℕ, ∀ m r : ℕ, B ≤ m → r.Coprime m →
    ∃ S : Finset ℕ, m < S.card ∧
      ∀ p ∈ S, m ≤ p ∧ p ≤ m ^ C ∧ p.Prime ∧ p ≡ r [MOD m]

theorem main : H1 → H2 → OMA.R_Erdos1059_erdos_1059_R1.H2 := by
  intro cover primes N
  obtain ⟨C, B, hp⟩ := primes
  obtain ⟨n, m, r, hm, hn, hsize, hr, hc⟩ := cover C (max N B)
  obtain ⟨S, hS, hs⟩ := hp m r (by omega) hr
  let I := Finset.Icc 1 n
  have hall : ∀ k ∈ I, ∃ d : ℕ, 2 ≤ d ∧ d ∣ m ∧ k ! ≡ r [MOD d] := by
    intro k hk
    exact hc k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  choose! d hd using hall
  -- For each index only one candidate can give a cofactor of one.
  let E := I.image (fun k => k ! + d k)
  have hsmall : E.card < S.card := by
    have hi : I.card = n := by simp [I, Nat.card_Icc]
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  obtain ⟨p, hmem, hout⟩ : ∃ p ∈ S, p ∉ E := by
    by_contra! h
    exact hsmall.not_ge (Finset.card_le_card h)
  obtain ⟨hlo, hup, hprime, hmod⟩ := hs p hmem
  refine ⟨p, by omega, hprime, ?_⟩
  intro k hk hkp
  have hkn : k ≤ n := by
    by_contra! h
    exact hkp.not_ge (hup.trans (hsize.trans (Nat.factorial_le (by omega))))
  have hki : k ∈ I := Finset.mem_Icc.mpr ⟨hk, hkn⟩
  obtain ⟨hd2, hdvd, heq⟩ := hd k hki
  have hdiv : d k ∣ p - k ! :=
    (Nat.modEq_iff_dvd' hkp.le).mp (heq.trans (hmod.of_dvd hdvd).symm)
  obtain ⟨b, hb⟩ := hdiv
  refine ⟨d k, b, hd2, ?_, hb.symm⟩
  by_contra! h
  have hne : p ≠ k ! + d k := fun e => hout (Finset.mem_image.mpr ⟨k, hki, e.symm⟩)
  interval_cases b <;> simp at hb <;> omega

end OMA.R_Erdos1059_erdos_1059_R1_H2_R1
