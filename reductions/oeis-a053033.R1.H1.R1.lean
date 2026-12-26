import OMAReductions.R_oeis_a053033_R1

namespace OMA.R_oeis_a053033_R1_H1_R1

open OMA.S_oeis_a053033

/-- When `m > 3` is not divisible by `3`, every prime `p ≤ m` with `2m - p` prime satisfies
    `p = 3` or `p ≡ m (mod 3)`, bounding `r(m)` by one residue class modulo `3`. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 < m → ¬ (3 ∣ m) →
    r m ≤ 1 + ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = m % 3)).card

/-- For all sufficiently large `m` not divisible by `3`, some smaller positive integer `t < m`
    has `r(t)` at least `1 + |{p ≤ m : p prime, p ≡ m (mod 3)}|`. -/
def H2 : Prop :=
  ∃ k : ℕ, 4 ≤ k ∧ ∀ m : ℕ, k ≤ m → ¬ (3 ∣ m) →
    ∃ t : ℕ, 0 < t ∧ t < m ∧
      1 + ((Finset.Icc 1 m).filter (fun p => p.Prime ∧ p % 3 = m % 3)).card ≤ r t

theorem main : H1 → H2 → OMA.R_oeis_a053033_R1.H1 := by
  intro h1 h2
  obtain ⟨k, hk4, hk⟩ := h2
  refine ⟨k, fun m hterm hkm => ?_⟩
  by_contra hndvd
  obtain ⟨t, ht0, htm, hle_rt⟩ := hk m hkm hndvd
  have hle_rm := h1 m (by omega) hndvd
  have hlt := hterm.2 t ht0 htm
  omega

end OMA.R_oeis_a053033_R1_H1_R1
