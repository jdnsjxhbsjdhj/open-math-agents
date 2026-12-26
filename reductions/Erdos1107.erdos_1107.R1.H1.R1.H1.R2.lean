import OMAReductions.R_Erdos1107_erdos_1107_R1_H1_R1

namespace OMA.R_Erdos1107_erdos_1107_R1_H1_R1_H1_R2

open Filter Erdos1107

/-- The two forms cover the squarefree residue classes at 2. -/
def H1 : Prop := ∀ r : Fin 8, r.val % 4 ≠ 0 →
  (∃ u v : Fin 4, (1 + u.val ^ 2 + 1 * v.val ^ 2) % 8 = r.val % 8) ∨ (∃ u v : Fin 4, (1 + u.val ^ 2 + 125 * v.val ^ 2) % 8 = r.val % 8)

/-- The squarefree case of the three-square theorem with an odd coordinate locally. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, Squarefree n → (∃ u v : Fin 4, (1 + u.val ^ 2 + 1 * v.val ^ 2) % 8 = n % 8) →
  ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n

/-- The remaining progression uses the fixed ternary form of determinant 125.
At 5 the binary part splits, and the third summand is a cube times a square. -/
def H3 : Prop := ∀ᶠ n : ℕ in atTop, Squarefree n → n % 8 = 7 →
  (∃ u v : Fin 4, (1 + u.val ^ 2 + 125 * v.val ^ 2) % 8 = n % 8) → ∃ x y z : ℕ, x ^ 2 + y ^ 2 + 125 * z ^ 2 = n

theorem residue_cover : H1 := by
  unfold H1
  decide

lemma of_form (a x y z n : ℕ) (h : x ^ 2 + y ^ 2 + a ^ 3 * z ^ 2 = n) :
    SumOfRPowerful 2 n := by
  have cube : Nat.Full 2 (a ^ 3) := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact dvd_trans (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hd) 2)
      (pow_dvd_pow a (by decide : 2 ≤ 3))
  have sq (t : ℕ) : Nat.Full 2 (t ^ 2) := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hd) 2
  refine ⟨[x ^ 2, y ^ 2, a ^ 3 * z ^ 2], by simp, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro b (rfl | rfl | rfl)
    · exact sq x
    · exact sq y
    · rw [mul_comm]
      exact OMA.R_Erdos1107_erdos_1107_R1_H1_R1.scale_term z _ cube
  · simpa [add_assoc] using h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1107_erdos_1107_R1_H1_R1.H1 := by
  intro cover three twisted
  unfold H2 at three
  unfold H3 at twisted
  unfold OMA.R_Erdos1107_erdos_1107_R1_H1_R1.H1
  filter_upwards [three, twisted] with n hn ht
  intro sf
  have h4 : ¬ 4 ∣ n := fun hd => (show ¬ IsUnit (2 : ℕ) by simp) (sf 2 hd)
  let r : Fin 8 := ⟨n % 8, by omega⟩
  have hr : r.val % 4 ≠ 0 := by dsimp [r]; omega
  have liftLocal (c : ℕ) (hc : (∃ u v : Fin 4, (1 + u.val ^ 2 + c * v.val ^ 2) % 8 = r.val % 8)) : (∃ u v : Fin 4, (1 + u.val ^ 2 + c * v.val ^ 2) % 8 = n % 8) := by
    simpa [r] using hc
  by_cases ha : (∃ u v : Fin 4, (1 + u.val ^ 2 + 1 * v.val ^ 2) % 8 = n % 8)
  · obtain ⟨x, y, z, h⟩ := hn sf ha
    exact of_form 1 x y z n (by simpa using h)
  have seven : ∀ i : Fin 8, i.val % 4 ≠ 0 → ¬ (∃ u v : Fin 4, (1 + u.val ^ 2 + 1 * v.val ^ 2) % 8 = i.val % 8) → i.val = 7 := by
    decide
  have hnlocal : ¬ (∃ u v : Fin 4, (1 + u.val ^ 2 + 1 * v.val ^ 2) % 8 = r.val % 8) := fun h => ha (liftLocal 1 h)
  obtain ⟨x, y, z, h⟩ := ht sf (seven r hr hnlocal)
    (liftLocal 125 ((cover r hr).resolve_left hnlocal))
  exact of_form 5 x y z n h

end OMA.R_Erdos1107_erdos_1107_R1_H1_R1_H1_R2
