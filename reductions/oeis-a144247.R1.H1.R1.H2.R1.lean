import OMAReductions.R_oeis_a144247_R1_H1_R1
import Mathlib.Data.Nat.ModEq

/-!
Between exponents 41 and 160 the odd powers can be checked directly.
In the remaining range, four residue classes force a proper prime factor
of (11^k-10).
-/

namespace OMA.R_oeis_a144247_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 40 < k → k ≤ 160 → Odd k →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10)

def H2 : Prop :=
  ∀ k : ℕ, 160 < k → Odd k → (11 ^ k - 10).Prime →
    Odd (Nat.digits 10 (11 ^ k - 10)).length →
    k % 16 ≠ 5 → k % 22 ≠ 15 → k % 28 ≠ 11 → k % 46 ≠ 29 →
    (Nat.digits 10 (11 ^ k - 10)).reverse ≠ Nat.digits 10 (11 ^ k - 10)

private theorem power_residue (d t r k : ℕ) (hd : 1 < d)
    (ht : (11 : ℕ) ^ t % d = 1) (hr : k % t = r) :
    (11 : ℕ) ^ k % d = 11 ^ r % d := by
  have he : k = t * (k / t) + r := by
    rw [← hr]
    exact (Nat.div_add_mod k t).symm
  have hp : ((11 : ℕ) ^ t) ^ (k / t) % d = 1 := by
    rw [Nat.pow_mod, ht, one_pow, Nat.mod_eq_of_lt hd]
  calc
    _ = (11 : ℕ) ^ (t * (k / t) + r) % d :=
      congrArg (fun n : ℕ => 11 ^ n % d) he
    _ = _ := by rw [pow_add, pow_mul, Nat.mul_mod, hp, one_mul, Nat.mod_mod]

private theorem no_residue (d t r k : ℕ) (hd : 1 < d) (hd' : d ≤ 100)
    (ht : (11 : ℕ) ^ t % d = 1) (hr : (11 : ℕ) ^ r % d = 10)
    (hk : 40 < k) (hp : (11 ^ k - 10).Prime) : k % t ≠ r := by
  intro hkmod
  have hrem := (power_residue d t r k hd ht hkmod).trans hr
  have hdecomp := Nat.div_add_mod ((11 : ℕ) ^ k) d
  rw [hrem] at hdecomp
  have hdiv : d ∣ 11 ^ k - 10 := ⟨11 ^ k / d, by omega⟩
  have hbig : 121 ≤ 11 ^ k := by
    calc
      121 = (11 : ℕ) ^ 2 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a144247_R1_H1_R1.H2 := by
  intro hlow htail k hk ho hp hlen
  by_cases hb : k ≤ 160
  · exact hlow k hk hb ho
  · exact htail k (by omega) ho hp hlen
      (no_residue 17 16 5 k (by decide) (by decide) (by decide) (by decide) hk hp)
      (no_residue 23 22 15 k (by decide) (by decide) (by decide) (by decide) hk hp)
      (no_residue 29 28 11 k (by decide) (by decide) (by decide) (by decide) hk hp)
      (no_residue 47 46 29 k (by decide) (by decide) (by decide) (by decide) hk hp)

end OMA.R_oeis_a144247_R1_H1_R1_H2_R1
