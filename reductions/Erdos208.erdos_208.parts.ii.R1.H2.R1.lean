import OMAReductions.R_Erdos208_erdos_208_parts_ii_R1

namespace OMA.R_Erdos208_erdos_208_parts_ii_R1_H2_R1

open Real Finset

lemma unique_hit {x n d a b : ℕ} (hd : n < d)
    (ha : a ∈ Ioc x (x + n)) (hb : b ∈ Ioc x (x + n))
    (da : d ∣ a) (db : d ∣ b) : a = b := by
  rw [mem_Ioc] at ha hb
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub db da)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub da db)
    omega

/-- Small-square sieve at the chosen width. The expected main term is
(1 + 1/k) times the scale. One can first sieve by a fixed finite set of primes
using periodicity, then bound the tail by summing n/p² + 1 up to √n. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    let n := ⌊(1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * (log (x : ℝ) / log (log (x : ℝ)))⌋₊
    ∃ S : Finset ℕ, (1 + 1 / (2 * (k : ℝ))) * (log (x : ℝ) / log (log (x : ℝ))) < (S.card : ℝ) ∧
      ∀ y ∈ S, y ∈ Ioc x (x + n) ∧
        ∀ p : ℕ, p.Prime → p * p ≤ n → ¬ p * p ∣ y

/-- Large-square estimate, counting distinct primes anywhere in the interval,
including hits at positions already removed by the small-square sieve. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    let n := ⌊(1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * (log (x : ℝ) / log (log (x : ℝ)))⌋₊
    ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ n < p * p ∧
      ∃ y ∈ Ioc x (x + n), p * p ∣ y) →
    (P.card : ℝ) ≤ (1 + 1 / (2 * (k : ℝ))) * (log (x : ℝ) / log (log (x : ℝ)))

theorem main : H1 → H2 → OMA.R_Erdos208_erdos_208_parts_ii_R1.H2 := by
  classical
  intro small large k hk
  obtain ⟨A, hA⟩ := small k hk
  obtain ⟨B, hB⟩ := large k hk
  refine ⟨max A B, fun x hx => ?_⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp hx
  let n := ⌊(1 + 1 / (k : ℝ)) * (π ^ 2 / 6) * (log (x : ℝ) / log (log (x : ℝ)))⌋₊
  obtain ⟨S, lower, hs⟩ := hA x ha
  have inside : ∀ y ∈ S, y ∈ Ioc x (x + n) :=
    fun y hy => (hs y hy).1
  by_cases good : ∃ y ∈ S, Squarefree y
  · obtain ⟨y, hy, sq⟩ := good
    obtain ⟨lt, le⟩ := mem_Ioc.mp (inside y hy)
    refine ⟨y, lt, sq, ?_⟩
    have diff : y - x ≤ n := by omega
    have pos : 0 < n := by omega
    have bound := Nat.floor_le (le_trans (by norm_num : (0 : ℝ) ≤ 1) (Nat.floor_pos.mp pos))
    rw [mul_div_assoc]
    exact (Nat.cast_le.mpr diff).trans bound
  push Not at good
  have witnesses : ∀ y ∈ S, ∃ p : ℕ, p.Prime ∧ n < p * p ∧ p * p ∣ y := by
    intro y hy
    have bad := good y hy
    rw [Nat.squarefree_iff_prime_squarefree] at bad
    push Not at bad
    obtain ⟨p, hp, dvd⟩ := bad
    exact ⟨p, hp, lt_of_not_ge fun le => (hs y hy).2 p hp le dvd, dvd⟩
  choose! f hf using witnesses
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha' b hb' eq
    exact unique_hit (hf a ha').2.1 (inside a ha') (inside b hb')
      (hf a ha').2.2 (by rw [eq]; exact (hf b hb').2.2)
  have upper := hB x hb (S.image f) (by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    exact ⟨(hf y hy).1, (hf y hy).2.1, y, inside y hy, (hf y hy).2.2⟩)
  rw [card_image_of_injOn inj] at upper
  exact False.elim ((not_lt_of_ge upper) lower)

end OMA.R_Erdos208_erdos_208_parts_ii_R1_H2_R1
