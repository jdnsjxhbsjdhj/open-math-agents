import OMAReductions.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1

-- Step SternPrime.stern_primes_finite.R1.H1.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private def witnessB (q : ℕ) : ℕ :=
  match q with
  | 5 => 1
  | 7 => 1
  | 11 => 2
  | 13 => 1
  | 19 => 1
  | 23 => 3
  | 29 => 3
  | 31 => 1
  | 37 => 2
  | 41 => 3
  | 43 => 1
  | 47 => 3
  | 53 => 5
  | 59 => 3
  | 61 => 1
  | 67 => 2
  | 71 => 3
  | 73 => 1
  | 79 => 2
  | 83 => 6
  | 89 => 3
  | 97 => 2
  | 101 => 3
  | 103 => 1
  | 107 => 3
  | 109 => 1
  | 113 => 6
  | 127 => 3
  | 131 => 3
  | 139 => 1
  | 149 => 3
  | 151 => 1
  | 157 => 2
  | 163 => 4
  | 167 => 3
  | 173 => 6
  | 179 => 6
  | 181 => 1
  | 191 => 3
  | 193 => 1
  | 197 => 3
  | 199 => 1
  | 211 => 3
  | 223 => 4
  | 229 => 1
  | 233 => 9
  | 239 => 6
  | 241 => 1
  | 251 => 3
  | 257 => 3
  | 263 => 6
  | 269 => 3
  | 271 => 1
  | 277 => 2
  | 281 => 3
  | 283 => 1
  | 293 => 9
  | _ => 0

private abbrev CheckProp (q : ℕ) : Prop :=
  q.Prime →
    (q = 2 ∨ q = 3 ∨ q = 17 ∨ q = 137 ∨ q = 227) ∨
    (1 ≤ witnessB q ∧ 2 * witnessB q ^ 2 < q ∧ (q - 2 * witnessB q ^ 2).Prime)

private lemma check_0 : ∀ k < 50, CheckProp k := by decide +kernel
private lemma check_1 : ∀ k < 50, CheckProp (50 + k) := by decide +kernel
private lemma check_2 : ∀ k < 50, CheckProp (100 + k) := by decide +kernel
private lemma check_3 : ∀ k < 50, CheckProp (150 + k) := by decide +kernel
private lemma check_4 : ∀ k < 50, CheckProp (200 + k) := by decide +kernel
private lemma check_5 : ∀ k < 51, CheckProp (250 + k) := by decide +kernel

private lemma check_le_300 (q : ℕ) (hq : q ≤ 300) : CheckProp q := by
  by_cases h0 : q < 50
  · exact check_0 q h0
  · by_cases h1 : q < 100
    · have := check_1 (q - 50) (by omega)
      rwa [show 50 + (q - 50) = q by omega] at this
    · by_cases h2 : q < 150
      · have := check_2 (q - 100) (by omega)
        rwa [show 100 + (q - 100) = q by omega] at this
      · by_cases h3 : q < 200
        · have := check_3 (q - 150) (by omega)
          rwa [show 150 + (q - 150) = q by omega] at this
        · by_cases h4 : q < 250
          · have := check_4 (q - 200) (by omega)
            rwa [show 200 + (q - 200) = q by omega] at this
          · have := check_5 (q - 250) (by omega)
            rwa [show 250 + (q - 250) = q by omega] at this

theorem OMA.solution : OMA.R_SternPrime_stern_primes_finite_R1_H1_R1_H1_R1.H1 := by
  intro q hle hstern
  have h := check_le_300 q hle hstern.1
  rcases h with (rfl | rfl | rfl | rfl | rfl) | ⟨hb, hlt, hp⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · exfalso
    exact hstern.2 ⟨q - 2 * witnessB q ^ 2, witnessB q, hp, hb, by omega⟩
