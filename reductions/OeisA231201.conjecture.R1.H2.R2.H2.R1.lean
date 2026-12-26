import OMAReductions.R_OeisA231201_conjecture_R1_H2_R2

/-!
For each n the first hypothesis is a finite arithmetic problem. Reduce the
addend modulo q. If its original prime divides q then the addend was already
less than q. Otherwise the reduced candidate is coprime to q.

For an exponent above q², the second hypothesis supplies a repeated pair of
residues. The decrease in the power of two can be added to the other summand,
preserving the prime itself.
-/

namespace OMA.R_OeisA231201_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 60 < n →
    let q := (2 ^ n + n).factorial
    ∀ x : ℕ, n ≤ x → x ≤ q * q → ∀ r : ℕ, r < q → x + r ≡ n [MOD q] →
      ((2 ^ x + r).Prime ∨ (2 ^ x + r).Coprime q) →
      ∃ u : ℕ, 0 < u ∧ u < n ∧ (2 ^ u + (n - u)).Prime

def H2 : Prop :=
  ∀ q x : ℕ, 0 < q → q * q < x →
    ∃ u : ℕ, 0 < u ∧ u < x ∧ u ≡ x [MOD q] ∧ 2 ^ u ≡ 2 ^ x [MOD q]

theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1_H2_R2.H2 := by
  intro bounded repeatState n hn x y hnx hy hxy hp
  let q := (2 ^ n + n).factorial
  have hq : 0 < q := Nat.factorial_pos _
  change x + y ≡ n [MOD q] at hxy
  by_cases small : x ≤ q * q
  · let r := y % q
    have hr : r < q := Nat.mod_lt _ hq
    have hres : r ≡ y [MOD q] := Nat.mod_modEq y q
    have htest : (2 ^ x + r).Prime ∨ (2 ^ x + r).Coprime q := by
      by_cases hd : 2 ^ x + y ∣ q
      · have hle := Nat.le_of_dvd hq hd
        have hpow : 0 < 2 ^ x := by positivity
        have hlt : y < q := by omega
        left
        simpa [r, Nat.mod_eq_of_lt hlt] using hp
      · right
        exact ((hres.add_left (2 ^ x)).gcd_eq).trans (hp.coprime_iff_not_dvd.mpr hd)
    obtain ⟨u, hu, hun, hprime⟩ :=
      bounded n hn x hnx small r hr ((hres.add_left x).trans hxy) htest
    exact ⟨u, n-u, hu, by omega, by omega, by rw [Nat.add_sub_of_le hun.le], hprime⟩
  · obtain ⟨u, hu, hux, hi, hpow⟩ := repeatState q x hq (by omega)
    have hle : 2 ^ u ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) hux.le
    let v := 2 ^ x + y - 2 ^ u
    have heq : 2 ^ u + v = 2 ^ x + y := by dsimp [v]; omega
    have hv : v ≡ y [MOD q] := hpow.add_left_cancel (by rw [heq])
    exact ⟨u, v, hu, hux, by dsimp [v]; omega, (hi.add hv).trans hxy, heq.symm ▸ hp⟩

end OMA.R_OeisA231201_conjecture_R1_H2_R2_H2_R1
