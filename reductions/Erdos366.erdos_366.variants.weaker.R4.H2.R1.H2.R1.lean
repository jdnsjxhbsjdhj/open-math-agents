import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1_H2_R1

/-- A cube times a divisor of its base squared has no prime of multiplicity one or two. -/
def H1 : Prop :=
  ∀ a r : ℕ, r ∣ a ^ 2 → Nat.Full 3 (a ^ 3 * r)

/-- Search for a Bezout identity between cubes with coefficients drawn from
the divisor sets of the opposite squares. For fixed bases both lists are finite. -/
def H2 : Prop :=
  ∃ a b r s : ℕ, 0 < a ∧ 0 < r ∧ r ∣ a ^ 2 ∧ s ∣ b ^ 2 ∧
    a ^ 3 * r + 1 = b ^ 3 * s

theorem divisor_criterion : H1 := by
  intro a r hr p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have ha : p ∣ a := by
    rcases hprime.dvd_mul.mp hd with h | h
    · exact hprime.dvd_of_dvd_pow h
    · exact hprime.dvd_of_dvd_pow (dvd_trans h hr)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 3) r

/-- Taking the largest cube divisor leaves exponents at most two.
Fullness ensures that each residual prime already divides the cube base. -/
theorem split_cube {m : ℕ} (hm : 0 < m) (hf : Nat.Full 3 m) :
    ∃ a r : ℕ, 0 < a ∧ 0 < r ∧ r ∣ a ^ 2 ∧ m = a ^ 3 * r := by
  let P := m.primeFactors
  let e := m.factorization
  let A := fun p : ℕ => p ^ (e p / 3)
  let R := fun p : ℕ => p ^ (e p % 3)
  have hpP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  refine ⟨∏ p ∈ P, A p, ∏ p ∈ P, R p,
    Finset.prod_pos (fun p hp => pow_pos (hpP p hp).pos _),
    Finset.prod_pos (fun p hp => pow_pos (hpP p hp).pos _), ?_, ?_⟩
  · rw [← Finset.prod_pow]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have he : 3 ≤ e p := ((hpP p hp).pow_dvd_iff_le_factorization hm.ne').mp (hf p hp)
    dsimp [R, A]
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    change (∏ p ∈ P, p ^ e p) = _
    refine Finset.prod_congr rfl fun p hp => ?_
    dsimp [A, R]
    rw [← pow_mul, ← pow_add]
    congr 1
    omega

theorem search_of_pair {n : ℕ} (hn : 0 < n) (hf : Nat.Full 3 n)
    (hg : Nat.Full 3 (n + 1)) : H2 := by
  obtain ⟨a, r, ha, hr, hd, he⟩ := split_cube hn hf
  obtain ⟨b, s, _, _, hd', he'⟩ := split_cube (Nat.succ_pos n) hg
  exact ⟨a, b, r, s, ha, hr, hd, hd', (congrArg Nat.succ he.symm).trans he'⟩

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1.H2 := by
  rintro h ⟨a, b, r, s, ha, hr, hd, hd', he⟩
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1.hyperelliptic_of_r4h2
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R4.pell_of_weaker
  refine ⟨a ^ 3 * r, by positivity, h a r hd, ?_⟩
  rw [he]
  exact h b s hd'

end OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1_H2_R1
