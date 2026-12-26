import OMAReductions.R_oeis_a053033_R1

namespace OMA.R_oeis_a053033_R1_H2_R1

open OMA.S_oeis_a053033

/-- For any prime `p ≥ 5` and `m > p` with `p ∤ m`, every prime `q ≤ m` with `2m - q` prime
    either equals `p` or avoids both residue classes `0` and `2m` modulo `p`. -/
def H1 : Prop :=
  ∀ p m : ℕ, p.Prime → 5 ≤ p → p < m → ¬ (p ∣ m) →
    r m ≤ 1 + ((Finset.Icc 1 m).filter
      (fun q => q.Prime ∧ q % p ≠ 0 ∧ q % p ≠ (2 * m) % p)).card

/-- For every prime `p ≥ 5`, all sufficiently large `m` with `p ∤ m` are dominated in `r`
    by some smaller positive integer `t < m`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ k : ℕ, p < k ∧ ∀ m : ℕ, k ≤ m → ¬ (p ∣ m) →
    ∃ t : ℕ, 0 < t ∧ t < m ∧
      1 + ((Finset.Icc 1 m).filter
        (fun q => q.Prime ∧ q % p ≠ 0 ∧ q % p ≠ (2 * m) % p)).card ≤ r t

theorem main : H1 → H2 → OMA.R_oeis_a053033_R1.H2 := by
  intro h1 h2 p hp hp5
  obtain ⟨k, hpk, hk⟩ := h2 p hp hp5
  refine ⟨k, fun m hterm hkm => ?_⟩
  by_contra hndvd
  obtain ⟨t, ht0, htm, hle_rt⟩ := hk m hkm hndvd
  have hle_rm := h1 p m hp hp5 (by omega) hndvd
  have hlt := hterm.2 t ht0 htm
  omega

end OMA.R_oeis_a053033_R1_H2_R1
