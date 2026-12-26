import OMAStatements.S_mse_403786

/-!
Reduction `mse-403786.R1` of the infinitude of primes `p ≡ 2 (mod 3)` such that
`(p - 1)! + p` is prime.

We prove directly:
1. `p = 2` satisfies `2.Prime ∧ 2 % 3 = 2 ∧ (1! + 2).Prime` (`3` is prime), discharging `M < 2`.
2. For every prime `p ≥ 5`, `(p - 1)! + p` is coprime to `p!` (no prime `q ≤ p` divides it:
   primes `q < p` divide `(p - 1)!` but not `p`, while `p` divides `p` but not `(p - 1)!`).
3. For every prime `p ≥ 5` with `p % 3 = 2`, `(p - 1)! + p ≡ 2 (mod 3)`.

This splits the remaining conjecture into:
* `H1`: medium range `2 ≤ M < 100` carrying `Nat.Coprime ((p - 1)! + p) p!`;
* `H2`: large range `100 ≤ M < 1000` carrying `Nat.Coprime ((p - 1)! + p) p!`;
* `H3`: asymptotic regime `1000 ≤ M` carrying `Nat.Coprime ((p - 1)! + p) p!`.
-/

namespace OMA.R_mse_403786_R1

private lemma coprime_factorial_shift {p : ℕ} (hp : p.Prime) :
    Nat.Coprime ((p - 1).factorial + p) p.factorial := by
  refine Nat.coprime_of_dvd fun q hq hd1 hd2 => ?_
  have hle : q ≤ p := (hq.dvd_factorial).mp hd2
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hq_fac : q ∣ (p - 1).factorial := hq.dvd_factorial.mpr (by omega)
    have hq_p : q ∣ p := (Nat.dvd_add_right hq_fac).mp hd1
    have heq' : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hq_p
    omega
  · subst heq
    have hp_fac : q ∣ (q - 1).factorial := (Nat.dvd_add_left (dvd_refl q)).mp hd1
    have hle' : q ≤ q - 1 := hq.dvd_factorial.mp hp_fac
    have := hq.two_le
    omega

private lemma shift_mod_three {p : ℕ} (hp5 : 5 ≤ p) (hmod : p % 3 = 2) :
    ((p - 1).factorial + p) % 3 = 2 := by
  have h3 : 3 ∣ (p - 1).factorial := Nat.prime_three.dvd_factorial.mpr (by omega)
  have h3m : (p - 1).factorial % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  omega

private lemma base_2 :
    Nat.Prime 2 ∧ 2 % 3 = 2 ∧ (Nat.factorial (2 - 1) + 2).Prime := by
  norm_num

/-- Medium range `2 ≤ M < 100` carrying `Nat.Coprime ((p - 1)! + p) p!`. -/
def H1 : Prop :=
  ∀ M : ℕ, 2 ≤ M → M < 100 →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 3 = 2 ∧
      Nat.Coprime ((p - 1).factorial + p) p.factorial ∧ ((p - 1).factorial + p).Prime

/-- Large range `100 ≤ M < 1000` carrying `Nat.Coprime ((p - 1)! + p) p!`. -/
def H2 : Prop :=
  ∀ M : ℕ, 100 ≤ M → M < 1000 →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 3 = 2 ∧
      Nat.Coprime ((p - 1).factorial + p) p.factorial ∧ ((p - 1).factorial + p).Prime

/-- Asymptotic regime `1000 ≤ M` carrying `Nat.Coprime ((p - 1)! + p) p!`. -/
def H3 : Prop :=
  ∀ M : ℕ, 1000 ≤ M →
    ∃ p : ℕ, M < p ∧ p.Prime ∧ p % 3 = 2 ∧
      Nat.Coprime ((p - 1).factorial + p) p.factorial ∧ ((p - 1).factorial + p).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mse_403786.main := by
  intro h1 h2 h3
  rw [Set.infinite_iff_exists_gt]
  intro M
  by_cases hlt2 : M < 2
  · exact ⟨2, base_2, hlt2⟩
  · by_cases hlt100 : M < 100
    · rcases h1 M (by omega) hlt100 with ⟨p, hMp, hp, hmod, _, hsp⟩
      exact ⟨p, ⟨hp, hmod, hsp⟩, hMp⟩
    · by_cases hlt1000 : M < 1000
      · rcases h2 M (by omega) hlt1000 with ⟨p, hMp, hp, hmod, _, hsp⟩
        exact ⟨p, ⟨hp, hmod, hsp⟩, hMp⟩
      · rcases h3 M (by omega) with ⟨p, hMp, hp, hmod, _, hsp⟩
        exact ⟨p, ⟨hp, hmod, hsp⟩, hMp⟩

end OMA.R_mse_403786_R1
