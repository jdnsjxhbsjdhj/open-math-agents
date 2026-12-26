import OMAReductions.R_oeis_a191677_R1_H1_R1

namespace A191677H1Proof

private def failPairs : List (ℕ × ℕ) :=
  [(21, 7), (39, 13), (57, 19), (75, 5), (93, 31), (111, 37), (129, 43), (147, 7),
   (165, 5), (183, 61), (201, 67), (219, 73), (237, 79), (255, 17), (273, 7), (291, 97)]

private lemma check_pairs : ∀ x ∈ failPairs,
    x.2.Prime ∧ x.2 ∣ x.1 ∧ ¬ ((x.2 - 1) ∣ (x.1 - 1) ∧ x.2 ∣ (x.1 / x.2 - 1)) := by
  decide

private lemma mem_failPairs (n : ℕ) (h1 : 4 ≤ n) (h2 : n ≤ 301) (h3 : n % 18 = 3) :
    ∃ x ∈ failPairs, x.1 = n := by
  have hcases : n = 21 ∨ n = 39 ∨ n = 57 ∨ n = 75 ∨ n = 93 ∨ n = 111 ∨ n = 129 ∨ n = 147 ∨
      n = 165 ∨ n = 183 ∨ n = 201 ∨ n = 219 ∨ n = 237 ∨ n = 255 ∨ n = 273 ∨ n = 291 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

end A191677H1Proof

theorem OMA.solution : OMA.R_oeis_a191677_R1_H1_R1.H1 := by
  intro n hgt hle hnp hodd h3 hall
  have hne3 : n ≠ 3 := by
    intro rfl
    exact hnp (by decide)
  have h3c := (hall 3 (by decide) h3).2
  rcases h3 with ⟨k, rfl⟩
  have hk1 : 1 < k := by omega
  have hdiv : 3 * k / 3 = k := by omega
  rw [hdiv] at h3c
  rcases h3c with ⟨m, hm⟩
  rcases hodd with ⟨r, hr⟩
  have hmod18 : (3 * k) % 18 = 3 := by omega
  rcases A191677H1Proof.mem_failPairs (3 * k) (by omega) hle hmod18 with ⟨x, hmem, hfst⟩
  rcases A191677H1Proof.check_pairs x hmem with ⟨hp, hpn, hbad⟩
  rw [hfst] at hpn hbad
  exact hbad (hall x.2 hp hpn)
