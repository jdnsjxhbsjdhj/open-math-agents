import OMAReductions.R_Erdos770_erdos_770_parts_ii_R2

namespace OMA.R_Erdos770_erdos_770_parts_ii_R2_H2_R1

/-- Large prime exponents. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ B : ℕ, ∀ p : ℕ, p.Prime → B ≤ p →
    ∃ d : ℕ, 1 < d ∧ ∀ i : ℕ, 2 ≤ i → i ≤ M → d ∣ i ^ p - 1

/-- Each fixed prime needs just one successful power. -/
def H2 : Prop :=
  ∀ M p : ℕ, p.Prime → ∃ k : ℕ,
    ∃ d : ℕ, 1 < d ∧ ∀ i : ℕ, 2 ≤ i → i ≤ M → d ∣ i ^ (p ^ k) - 1

/-- Avoiding a prescribed power of every small prime and all large primes
bounds the integer. -/
def H3 : Prop :=
  ∀ (B : ℕ) (k : ℕ → ℕ), ∃ N : ℕ, ∀ n ≥ N,
    ∃ p : ℕ, p.Prime ∧ ((B ≤ p ∧ p ∣ n) ∨ p ^ k p ∣ n)

theorem escape : H3 := by
  intro B k
  let C := (Finset.range B).sup (fun p => p ^ k p) + 1
  refine ⟨C ^ B + 1, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  by_contra h
  have small (p : ℕ) (hp : p ∈ n.primeFactors) :
      p < B ∧ p ^ n.factorization p ≤ C := by
    obtain ⟨pr, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have lt : p < B := lt_of_not_ge fun he => h ⟨p, pr, Or.inl ⟨he, hd⟩⟩
    have hk : n.factorization p < k p := lt_of_not_ge fun he =>
      h ⟨p, pr, Or.inr ((pr.pow_dvd_iff_le_factorization hn0).mpr he)⟩
    refine ⟨lt, (Nat.pow_le_pow_right pr.pos hk.le).trans ?_⟩
    exact (Finset.le_sup (f := fun q : ℕ => q ^ k q) (Finset.mem_range.mpr lt)).trans
      (Nat.le_succ _)
  have sub : n.primeFactors ⊆ Finset.range B := fun p hp =>
    Finset.mem_range.mpr (small p hp).1
  have bound : n ≤ C ^ B := calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization hn0
    _ ≤ ∏ _p ∈ n.primeFactors, C :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (small p hp).2)
    _ = C ^ n.primeFactors.card := Finset.prod_const _
    _ ≤ C ^ B := Nat.pow_le_pow_right (Nat.succ_pos _) (by
      simpa using Finset.card_le_card sub)
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos770_erdos_770_parts_ii_R2.H2 := by
  intro h1 h2 h3 M
  obtain ⟨B, hb⟩ := h1 M
  choose! k hk using h2 M
  obtain ⟨N, hN⟩ := h3 B k
  refine ⟨N, ?_⟩
  intro n hn m _ hm
  obtain ⟨p, hp, hor⟩ := hN n hn
  have ex : ∃ r : ℕ, r ∣ n ∧
    ∃ d : ℕ, 1 < d ∧ ∀ i : ℕ, 2 ≤ i → i ≤ M → d ∣ i ^ r - 1 := by
    rcases hor with ⟨le, hd⟩ | hd
    · exact ⟨p, hd, hb p hp le⟩
    · exact ⟨p ^ k p, hd, hk p hp⟩
  obtain ⟨r, hr, d, hd, hdiv⟩ := ex
  intro he
  have hone : d ∣ 1 := by
    rw [← he]
    apply Finset.dvd_gcd
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨lo, up⟩ := Finset.mem_Icc.mp hi
    exact (hdiv i lo (up.trans hm)).trans (Nat.pow_sub_one_dvd_pow_sub_one i hr)
  exact (ne_of_gt hd) (Nat.eq_one_of_dvd_one hone)

end OMA.R_Erdos770_erdos_770_parts_ii_R2_H2_R1
