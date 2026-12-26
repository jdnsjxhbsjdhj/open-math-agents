import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

namespace OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R3

/-- Elementary sieve. Each prime p removes at most h/p² + 1 positions.
The sum of reciprocal prime squares is below 3/4 and π(h) is o(h). -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ h : ℕ, A ≤ h → ∀ x : ℕ, ∃ S : Finset ℕ,
    h ≤ 4 * S.card ∧ ∀ i ∈ S, 1 ≤ i ∧ i ≤ h ∧
      ∀ p : ℕ, p.Prime → p ≤ h → ¬ p * p ∣ x + i

/-- Large prime square estimate. Count distinct primes above the interval
length with a multiple of their square in the interval, uniformly for
starting points of polynomial size. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ h : ℕ, B ≤ h → ∀ x : ℕ, x < (h + 1) ^ k →
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ h < p ∧
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ h ∧ p * p ∣ x + i) → 4 * P.card < h

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_i_R1.H2 := by
  rintro ⟨A, sieve⟩ large k hk
  obtain ⟨B, bound⟩ := large k hk
  let m := max A (max B 1)
  refine ⟨m ^ k, ?_⟩
  intro x hx
  have hm : 1 ≤ m := le_trans (le_max_right B 1) (le_max_right _ _)
  have mx : m ≤ x := (le_self_pow₀ hm (by omega : k ≠ 0)).trans hx
  let h := Nat.findGreatest (fun n : ℕ => n ^ k ≤ x) x
  have mh : m ≤ h := Nat.le_findGreatest (P := fun n : ℕ => n ^ k ≤ x) mx hx
  have hp : h ^ k ≤ x := Nat.findGreatest_spec (P := fun n : ℕ => n ^ k ≤ x) mx hx
  have upper : x < (h + 1) ^ k := by
    by_contra! he
    have le : h + 1 ≤ x := (le_self_pow₀ (by omega : 1 ≤ h + 1) (by omega : k ≠ 0)).trans he
    have : h + 1 ≤ h := Nat.le_findGreatest (P := fun n : ℕ => n ^ k ≤ x) le he
    omega
  obtain ⟨S, size, good⟩ := sieve h ((le_max_left _ _).trans mh) x
  by_contra fail
  have bad : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ h < p ∧ p * p ∣ x + i := by
    intro i hi
    obtain ⟨pos, small, avoid⟩ := good i hi
    by_contra! no
    apply fail
    refine ⟨x + i, by omega, Nat.squarefree_iff_prime_squarefree.mpr ?_, ?_⟩
    · intro p prime
      exact if le : p ≤ h then avoid p prime le else no p prime (by omega)
    · rw [Nat.add_sub_cancel_left]
      exact (Nat.pow_le_pow_left small k).trans hp
  choose! f hf using bad
  have few := bound h (((le_max_left B 1).trans (le_max_right A _)).trans mh) x upper
    (S.image f) (by
      intro p pp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp pp
      exact ⟨(hf i hi).1, (hf i hi).2.1, i, (good i hi).1, (good i hi).2.1, (hf i hi).2.2⟩)
  have inj : Set.InjOn f S := by
    intro i hi j hj eq
    have di := dvd_trans (dvd_mul_right (f i) (f i)) (hf i hi).2.2
    have dj := dvd_trans (dvd_mul_right (f j) (f j)) (hf j hj).2.2
    rw [← eq] at dj
    have big := (hf i hi).2.1
    have a := (good i hi).2.1
    have b := (good j hj).2.1
    rcases lt_trichotomy i j with lt | same | gt
    · have := Nat.le_of_dvd (show 0 < (x + j) - (x + i) by omega) (Nat.dvd_sub dj di)
      omega
    · exact same
    · have := Nat.le_of_dvd (show 0 < (x + i) - (x + j) by omega) (Nat.dvd_sub di dj)
      omega
  rw [Finset.card_image_of_injOn inj] at few
  omega

end OMA.R_Erdos208_erdos_208_parts_i_R1_H2_R3
