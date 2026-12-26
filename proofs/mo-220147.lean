import OMAStatements.S_mo_220147

/-!
Source: https://mathoverflow.net/questions/220147
Credit: @Kay0k1

Gromov link conditions and combinatorial Gauss-Bonnet obstruction for
2-dimensional cube (square) complexes modeling hyperbolic surfaces:
for the cyclic vertex link C_n (n >= 3), the CAT(0) link condition
(triangle-free) holds iff n >= 4, and the CAT(-1) link condition
(triangle-free and 4-cycle-free) holds iff n >= 5. Consequently, for any
finite 2D square complex with V vertices, E edges, and F squares satisfying
2*E = 4*F, if every vertex has degree >= 5 (the CAT(-1) link condition) then
4 * (V - E + F) <= -V (strictly negative Euler characteristic when V > 0).
-/

open OMA.S_mo_220147

private lemma zmod_ne_zero (n : ℕ) (k : ℕ) (hk : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro h
  have hdvd : n ∣ k := (ZMod.natCast_eq_zero_iff k n).mp h
  have hle : n ≤ k := Nat.le_of_dvd hk hdvd
  omega

private lemma ne_zero_of_eq (n k : ℕ) (hk : 0 < k) (hkn : k < n) (h : (k : ZMod n) = 0) :
    False :=
  zmod_ne_zero n k hk hkn h

private lemma adj_diff {n : ℕ} {a b : ZMod n} (h : (cycleG n).Adj a b) :
    b - a = 1 ∨ b - a = -1 := by
  rcases h.2 with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linear_combination -h1)

theorem OMA.solution : type_of% @OMA.S_mo_220147.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    constructor
    · intro htri
      by_contra hlt
      have hn3 : n = 3 := by omega
      subst hn3
      exact htri 0 1 2 ⟨by decide, Or.inl (by decide)⟩
        ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inl (by decide)⟩
    · intro hn4 a b c hab hbc hca
      have hsum : (b - a) + (c - b) + (a - c) = 0 := by ring
      rcases adj_diff hab with h1 | h1 <;> rcases adj_diff hbc with h2 | h2 <;>
        rcases adj_diff hca with h3 | h3 <;> rw [h1, h2, h3] at hsum
      · exact ne_zero_of_eq n 3 (by omega) (by omega) (by push_cast; linear_combination hsum)
      · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination hsum)
      · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination hsum)
      · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination -hsum)
      · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination hsum)
      · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination -hsum)
      · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination -hsum)
      · exact ne_zero_of_eq n 3 (by omega) (by omega) (by push_cast; linear_combination -hsum)
  · intro n hn
    constructor
    · intro ⟨htri, hfour⟩
      by_contra hlt
      interval_cases n
      · exact htri 0 1 2 ⟨by decide, Or.inl (by decide)⟩
          ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inl (by decide)⟩
      · exact hfour 0 1 2 3 (by decide) (by decide)
          ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inl (by decide)⟩
          ⟨by decide, Or.inl (by decide)⟩ ⟨by decide, Or.inl (by decide)⟩
    · intro hn5
      constructor
      · intro a b c hab hbc hca
        have hsum : (b - a) + (c - b) + (a - c) = 0 := by ring
        rcases adj_diff hab with h1 | h1 <;> rcases adj_diff hbc with h2 | h2 <;>
          rcases adj_diff hca with h3 | h3 <;> rw [h1, h2, h3] at hsum
        · exact ne_zero_of_eq n 3 (by omega) (by omega) (by push_cast; linear_combination hsum)
        · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination hsum)
        · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination hsum)
        · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination -hsum)
        · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination hsum)
        · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination -hsum)
        · exact ne_zero_of_eq n 1 (by omega) (by omega) (by push_cast; linear_combination -hsum)
        · exact ne_zero_of_eq n 3 (by omega) (by omega) (by push_cast; linear_combination -hsum)
      · intro a b c d hac hbd hab hbc hcd hda
        have hsum : (b - a) + (c - b) + (d - c) + (a - d) = 0 := by ring
        rcases adj_diff hab with h1 | h1 <;> rcases adj_diff hbc with h2 | h2 <;>
          rcases adj_diff hcd with h3 | h3 <;> rcases adj_diff hda with h4 | h4 <;>
          first
          | exact hac (by linear_combination -h1 - h2)
          | exact hbd (by linear_combination -h2 - h3)
          | exact ne_zero_of_eq n 4 (by omega) (by omega) (by rw [h1, h2, h3, h4] at hsum; push_cast; linear_combination hsum)
          | exact ne_zero_of_eq n 4 (by omega) (by omega) (by rw [h1, h2, h3, h4] at hsum; push_cast; linear_combination -hsum)
          | exact ne_zero_of_eq n 2 (by omega) (by omega) (by rw [h1, h2, h3, h4] at hsum; push_cast; linear_combination hsum)
          | exact ne_zero_of_eq n 2 (by omega) (by omega) (by rw [h1, h2, h3, h4] at hsum; push_cast; linear_combination -hsum)
  · intro V E F deg hE hdeg hge5
    have hsum : 5 * V ≤ ∑ v : Fin V, deg v := by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin V))) (fun v _ => hge5 v)
      simpa [mul_comm] using this
    omega
