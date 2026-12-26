import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3

open scoped Nat
open OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3

private abbrev prodFact (l : List ℕ) := (l.map Nat.factorial).prod

private lemma extractFactor (l : List ℕ) (p : ℕ) (hp : p.Prime)
    (hd : p ∣ prodFact l) :
    ∃ a : ℕ, ∃ t : List ℕ, p ≤ a ∧ prodFact l = a ! * prodFact t := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa [prodFact] using hd)).elim
  | cons b l ih =>
    change p ∣ b ! * prodFact l at hd
    rcases hp.dvd_mul.mp hd with hb | hl
    · exact ⟨b, l, hp.dvd_factorial.mp hb, rfl⟩
    · obtain ⟨a, t, ha, he⟩ := ih hl
      refine ⟨a, b :: t, ha, ?_⟩
      change b ! * prodFact l = a ! * (b ! * prodFact t)
      rw [he, mul_left_comm]

private lemma excludeNine (l : List ℕ) (h : prodFact l = 9) : False := by
  have hd : 3 ! ∣ prodFact l := prime_block l 3 (by decide) (by
    change 3 ∣ prodFact l
    rw [h]
    decide)
  rw [h] at hd
  exact (by decide : ¬ 3 ! ∣ 9) hd

private lemma exclude54 (l : List ℕ) (h : prodFact l = 54) : False := by
  obtain ⟨a, t, ha, he⟩ := extractFactor l 3 (by decide) (by rw [h]; decide)
  have hu : a < 4 := by
    by_contra! hn
    have hd := dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hn) (prodFact t)
    rw [← he, h] at hd
    exact (by decide : ¬ 4 ! ∣ 54) hd
  have : a = 3 := by omega
  rw [this, h, show 3 ! = 6 by decide] at he
  exact excludeNine t (by omega)

theorem OMA.solution : OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R3.H2 := by
  intro l _
  change prodFact l ≠ 600 ∧ prodFact l ≠ 6480 ∧ prodFact l ≠ 50400
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨a, t, ha, he⟩ := extractFactor l 5 (by decide) (by rw [h]; decide)
    have hu : a < 6 := by
      by_contra! hn
      have hd := dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hn) (prodFact t)
      rw [← he, h] at hd
      exact (by decide : ¬ 6 ! ∣ 600) hd
    rw [show a = 5 by omega, h, show 5 ! = 120 by decide] at he
    have ht : prodFact t = 5 := by omega
    have hd : 5 ! ∣ prodFact t := prime_block t 5 (by decide) (by
      change 5 ∣ prodFact t
      rw [ht])
    rw [ht] at hd
    exact (by decide : ¬ 5 ! ∣ 5) hd
  · obtain ⟨a, t, ha, he⟩ := extractFactor l 5 (by decide) (by rw [h]; decide)
    have hu : a < 7 := by
      by_contra! hn
      have hd := dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hn) (prodFact t)
      rw [← he, h] at hd
      exact (by decide : ¬ 7 ! ∣ 6480) hd
    rw [h] at he
    rcases show a = 5 ∨ a = 6 by omega with rfl | rfl
    · rw [show 5 ! = 120 by decide] at he
      exact exclude54 t (by omega)
    · rw [show 6 ! = 720 by decide] at he
      exact excludeNine t (by omega)
  · obtain ⟨a, t, ha, he⟩ := extractFactor l 7 (by decide) (by rw [h]; decide)
    have hu : a < 8 := by
      by_contra! hn
      have hd := dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hn) (prodFact t)
      rw [← he, h] at hd
      exact (by decide : ¬ 8 ! ∣ 50400) hd
    rw [show a = 7 by omega, h, show 7 ! = 5040 by decide] at he
    have ht : prodFact t = 10 := by omega
    have hd : 5 ! ∣ prodFact t := prime_block t 5 (by decide) (by
      change 5 ∣ prodFact t
      rw [ht]
      decide)
    rw [ht] at hd
    exact (by decide : ¬ 5 ! ∣ 10) hd
