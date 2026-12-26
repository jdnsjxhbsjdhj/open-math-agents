import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1

/-!
# A prime power sieve for the gap of three

If three consecutive integers have product b!, the least is the integer
cube root t of b!. One term must absorb all but at most one factor of 2.
This test alone eliminates the indices from 33 through 256.

For larger indices passing that test, look for an odd prime p such that
none of t, t+1, t+2 is a multiple of p raised to the rounded-up two thirds
of its exponent in b!. The exponent comes from the size of the gap between
consecutive cubes.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H2_R1

-- Newton iteration only supplies guesses. The two inequalities certify each root.
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem check_roots : (List.range' 33 224).all (fun b =>
    let n := Nat.factorial b
    let t := Nat.nthRoot.go 1 n 16 (1 <<< (n.log2 / 3 + 1))
    let q := 2 ^ (b / 2 - 1)
    decide (t ^ 3 ≤ n ∧ n < (t + 1) ^ 3 ∧ ¬ (q ∣ t ∨ q ∣ t + 1 ∨ q ∣ t + 2))) = true := by
  decide

/-- Throughout the finite range even a lower bound on the exponent of 2 suffices. -/
def H1 : Prop :=
  ∀ b : ℕ, 32 < b → b ≤ 256 →
    let t := Nat.nthRoot 3 b.factorial
    let q := 2 ^ (b / 2 - 1)
    ¬ (q ∣ t ∨ q ∣ t + 1 ∨ q ∣ t + 2)

/-- An odd prime power obstruction for the indices surviving the test at 2. -/
def H2 : Prop :=
  ∀ b : ℕ, 256 < b →
    let t := Nat.nthRoot 3 b.factorial
    let q := 2 ^ (b.factorial.factorization 2 - 1)
    (q ∣ t ∨ q ∣ t + 1 ∨ q ∣ t + 2) →
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ b ∧
      let r := p ^ ((2 * b.factorial.factorization p + 2) / 3)
      ¬ (r ∣ t ∨ r ∣ t + 1 ∨ r ∣ t + 2)

theorem finite_sieve : H1 := by
  intro b hb hb'
  have hmem : b ∈ List.range' 33 224 := by rw [List.mem_range'_1]; omega
  have h := of_decide_eq_true (List.all_eq_true.mp check_roots b hmem)
  rw [Nat.nthRoot_eq_of_le_of_lt h.1 h.2.1]
  exact h.2.2

private theorem two_bound (b : ℕ) : b / 2 ≤ b.factorial.factorization 2 := by
  have h := Nat.factorization_le_factorization_of_dvd_right (a := 2)
    (Nat.factorial_dvd_factorial (show 2 * (b / 2) ≤ b by omega))
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_factorial_mul Nat.prime_two] at h
  omega

private theorem split_power {p k x y : ℕ} (hp : p.Prime)
    (hne : ¬ (p ∣ x ∧ p ∣ y)) (h : p ^ k ∣ x * y) : p ^ k ∣ x ∨ p ^ k ∣ y := by
  by_cases hx : p ∣ x
  · have hy : ¬ p ∣ y := fun hy => hne ⟨hx, hy⟩
    exact .inl (((hp.coprime_iff_not_dvd.mpr hy).pow_left k).dvd_of_dvd_mul_right h)
  · exact .inr (((hp.coprime_iff_not_dvd.mpr hx).pow_left k).dvd_of_dvd_mul_left h)

private theorem middle_or_ends {p k t : ℕ} (hp : p.Prime)
    (h : p ^ k ∣ t * (t + 1) * (t + 2)) :
    p ^ k ∣ t + 1 ∨ p ^ k ∣ t * (t + 2) := by
  rw [mul_comm t, mul_assoc] at h
  apply split_power hp _ h
  rintro ⟨hm, he⟩
  rcases hp.dvd_mul.mp he with hl | hr
  · exact hp.not_dvd_one ((Nat.dvd_add_iff_right hl).mpr hm)
  · exact hp.not_dvd_one ((Nat.dvd_add_iff_right hm).mpr hr)

private theorem two_hit {t k : ℕ} (hk : 2 ≤ k)
    (h : 2 ^ k ∣ t * (t + 1) * (t + 2)) :
    2 ^ (k - 1) ∣ t ∨ 2 ^ (k - 1) ∣ t + 1 ∨ 2 ^ (k - 1) ∣ t + 2 := by
  rcases middle_or_ends Nat.prime_two h with hm | he
  · exact .inr (.inl ((Nat.pow_dvd_pow 2 (Nat.sub_le k 1)).trans hm))
  have ht : 2 ∣ t := by
    have ht' : 2 ∣ t * (t + 2) := (dvd_pow_self 2 (by omega : k ≠ 0)).trans he
    exact (Nat.prime_two.dvd_mul.mp ht').elim id (Nat.dvd_add_iff_left (dvd_refl 2)).mpr
  obtain ⟨u, rfl⟩ := ht
  have hu : 2 ^ (k - 2) ∣ u * (u + 1) := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2 ^ 2)
    rw [← pow_add, show 2 + (k - 2) = k by omega,
      show 2 ^ 2 * (u * (u + 1)) = 2 * u * (2 * u + 2) by ring]
    exact he
  have hne : ¬ (2 ∣ u ∧ 2 ∣ u + 1) := by omega
  rw [show k - 1 = 1 + (k - 2) by omega, pow_add, pow_one]
  rcases split_power Nat.prime_two hne hu with hl | hr
  · exact .inl (mul_dvd_mul_left 2 hl)
  · exact .inr (.inr (by simpa [mul_add] using mul_dvd_mul_left 2 hr))

private theorem odd_hit {p t k : ℕ} (hp : p.Prime) (hp' : 2 < p)
    (h : p ^ k ∣ t * (t + 1) * (t + 2)) :
    p ^ k ∣ t ∨ p ^ k ∣ t + 1 ∨ p ^ k ∣ t + 2 := by
  rcases middle_or_ends hp h with hm | he
  · exact .inr (.inl hm)
  have hne : ¬ (p ∣ t ∧ p ∣ t + 2) := by
    rintro ⟨hl, hr⟩
    exact hp'.not_ge (Nat.le_of_dvd (by decide) ((Nat.dvd_add_iff_right hl).mpr hr))
  exact (split_power hp hne he).imp_right Or.inr

private theorem hit_dvd {q t : ℕ} (h : q ∣ t ∨ q ∣ t + 1 ∨ q ∣ t + 2) :
    q ∣ t * (t + 1) * (t + 2) := by
  rcases h with h | h | h
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd h _) _
  · exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd h _) _
  · exact Nat.dvd_mul_left_of_dvd h _

private theorem index_bound {b : ℕ} (hb : 7 ≤ b) : (b + 1) ^ 3 ≤ b.factorial := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    calc
      (b + 1 + 1) ^ 3 ≤ (2 * (b + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ = 8 * (b + 1) ^ 3 := by ring
      _ ≤ (b + 1) * b.factorial := Nat.mul_le_mul (by omega) ih
      _ = _ := (Nat.factorial_succ b).symm

/-- Passing every local test forces equality. Indeed, for a nonzero discrepancy
D the tests would give 64 (b!)² ∣ D³, whereas the cube bounds give D < 4 t². -/
theorem solution_of_hits {b : ℕ} (hb : 32 < b) :
    let t := Nat.nthRoot 3 b.factorial
    let q := 2 ^ (b.factorial.factorization 2 - 1)
    (q ∣ t ∨ q ∣ t + 1 ∨ q ∣ t + 2) →
    (∀ p : ℕ, p.Prime → 2 < p → p ≤ b →
      let r := p ^ ((2 * b.factorial.factorization p + 2) / 3)
      r ∣ t ∨ r ∣ t + 1 ∨ r ∣ t + 2) →
    b + 1 ≤ t ∧ t * (t + 1) * (t + 2) = b.factorial := by
  intro t q htwo hodd
  have ht : b + 1 ≤ t :=
    (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (index_bound (by omega))
  refine ⟨ht, ?_⟩
  have hlo : t ^ 3 ≤ b.factorial := Nat.pow_nthRoot_le_iff.mpr (.inl (by decide))
  have hhi : b.factorial < (t + 1) ^ 3 := Nat.lt_pow_nthRoot_add_one (by decide) _
  let m := t * (t + 1) * (t + 2)
  let d := Nat.dist m b.factorial
  have hd : d < 4 * t ^ 2 := by
    have h₁ : m < b.factorial + 4 * t ^ 2 := by
      dsimp only [m]
      nlinarith [show 3 ≤ t by omega]
    have h₂ : b.factorial < m + 4 * t ^ 2 := by
      dsimp only [m]
      nlinarith [show 3 ≤ t by omega]
    unfold d Nat.dist
    omega
  have hdist : ∀ r : ℕ, r ∣ m → r ∣ b.factorial → r ∣ d :=
    fun _ hm hn => Nat.dvd_add (Nat.dvd_sub hm hn) (Nat.dvd_sub hn hm)
  by_contra hne
  have hdpos : 0 < d := Nat.dist_pos_of_ne hne
  have hdiv : 2 ^ 6 * b.factorial ^ 2 ∣ d ^ 3 := by
    apply (Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)).mp
    intro p hp
    rw [Nat.factorization_mul (by decide) (by positivity)]
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rcases eq_or_ne p 2 with rfl | hp2
    · have hq : q ∣ b.factorial :=
        (hp.pow_dvd_iff_le_factorization b.factorial_ne_zero).mpr (Nat.sub_le _ _)
      have hv := (hp.pow_dvd_iff_le_factorization hdpos.ne').mp (hdist q (hit_dvd htwo) hq)
      rw [hp.factorization_self]
      have := two_bound b
      unfold q at hv
      omega
    · have hgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hgt)]
      by_cases hpb : p ≤ b
      · let r := p ^ ((2 * b.factorial.factorization p + 2) / 3)
        have hr : r ∣ b.factorial :=
          (hp.pow_dvd_iff_le_factorization b.factorial_ne_zero).mpr (by omega)
        have hv := (hp.pow_dvd_iff_le_factorization hdpos.ne').mp
          (hdist r (hit_dvd (hodd p hp hgt hpb)) hr)
        omega
      · rw [Nat.factorization_factorial_eq_zero_of_lt (by omega : b < p)]
        omega
  have hlt : d ^ 3 < 2 ^ 6 * b.factorial ^ 2 := calc
    d ^ 3 < (4 * t ^ 2) ^ 3 := Nat.pow_lt_pow_left hd (by decide)
    _ = 2 ^ 6 * (t ^ 3) ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlo _)
  exact hlt.not_ge (Nat.le_of_dvd (by positivity) hdiv)

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R1.H2 := by
  intro small large a b hb _ he
  let t := a + 1
  have hprod : t * (t + 1) * (t + 2) = b.factorial := he
  have hroot : Nat.nthRoot 3 b.factorial = t := by
    rw [← hprod]
    apply Nat.nthRoot_eq_of_le_of_lt <;> nlinarith
  have h2 := two_bound b
  by_cases hsmall : b ≤ 256
  · have hs := small b hb hsmall
    rw [hroot] at hs
    apply hs
    apply two_hit (by omega : 2 ≤ b / 2)
    rw [hprod]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization b.factorial_ne_zero).mpr h2
  have hl := large b (by omega)
  rw [hroot] at hl
  have hd : 2 ^ b.factorial.factorization 2 ∣ t * (t + 1) * (t + 2) := by
    rw [hprod]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization b.factorial_ne_zero).mpr le_rfl
  obtain ⟨p, hp, hp', _, hmiss⟩ := hl (two_hit (by omega) hd)
  apply hmiss
  apply odd_hit hp hp'
  rw [hprod]
  exact (hp.pow_dvd_iff_le_factorization b.factorial_ne_zero).mpr (by omega)

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H2_R1
