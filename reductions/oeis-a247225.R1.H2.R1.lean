import OMAReductions.R_oeis_a247225_R1

-- Reduction oeis-a247225.R1.H2.R1 of step oeis-a247225.R1.H2
-- Credit: @John-A-McMahon

namespace OMA.R_oeis_a247225_R1_H2_R1

open OMA.S_oeis_a247225

-- Local well-definedness and coprimality of the greedy construction.
def H1 : Prop := ∀ k : ℕ,
  Nat.Coprime ((terms k).getD 2 0)
    ((terms k).getD 0 0 * (terms k).getD 1 0) ∧
  0 < next (terms k) ∧ next (terms k) ∉ terms k ∧
  1 < Nat.gcd (next (terms k)) ((terms k).getD 2 0) ∧
  Nat.Coprime (next (terms k))
    ((terms k).getD 0 0 * (terms k).getD 1 0)

-- Odd prime factors of an even anchor have already appeared.
def H2 : Prop := ∀ n p : ℕ,
  Even ((terms (3*n)).getD 2 0) → p.Prime → Odd p →
  p ∣ (terms (3*n)).getD 2 0 → p ∈ terms (3*n)

-- A composite odd competitor leaves an unused dyadic multiple of a divisor
-- below itself. Its divisor automatically preserves the coprimality condition.
def H3 : Prop := ∀ n m : ℕ,
  Even ((terms (3*n)).getD 2 0) → 0 < m → Odd m → ¬ m.Prime →
  m ∉ terms (3*n) → 1 < Nat.gcd m ((terms (3*n)).getD 2 0) →
  Nat.Coprime m ((terms (3*n)).getD 0 0 * (terms (3*n)).getD 1 0) →
  ∃ d r : ℕ, 0 < d ∧ d ∣ m ∧ 0 < r ∧
    2^r*d < m ∧ 2^r*d ∉ terms (3*n)

lemma terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

lemma reverse_terms_succ (n : ℕ) :
    (terms (n+1)).reverse = (terms n).reverse ++ [next (terms n)] := by
  simp [terms]

lemma reverse_terms_prefix {n m : ℕ} (h : n ≤ m) :
    (terms n).reverse <+: (terms m).reverse := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [reverse_terms_succ]
    exact ih.trans (List.prefix_append ..)

lemma reverse_terms_getD {n m i : ℕ} (h : n ≤ m) (hi : i < n+4) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  obtain ⟨tail, he⟩ := reverse_terms_prefix h
  rw [← he, List.getD_append]
  simpa [terms_length] using hi

lemma a_from_terms {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k+4) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · symm
    exact reverse_terms_getD h (by omega)
  · exact reverse_terms_getD h (by omega)

lemma a_from_front (k i : ℕ) (hi : i < k+4) :
    (terms k).getD i 0 = a (k+4-i) := by
  rw [a_from_terms (k := k) (by omega) (by omega), List.getD_reverse]
  · rw [terms_length, show k+4-1-(k+4-i-1)=i by omega]
  · rw [terms_length]; omega

lemma next_even (h₁ : H1) (h₂ : H2) (h₃ : H3) (n : ℕ)
    (he : Even ((terms (3*n)).getD 2 0)) : Even (next (terms (3*n))) := by
  obtain ⟨hco, hp, hnew, hg, hmc⟩ := h₁ (3*n)
  have htwo : Nat.Coprime 2
      ((terms (3*n)).getD 0 0 * (terms (3*n)).getD 1 0) :=
    hco.of_dvd_left (even_iff_two_dvd.mp he)
  by_contra hn
  have ho : Odd (next (terms (3*n))) := Nat.not_even_iff_odd.mp hn
  by_cases hprime : (next (terms (3*n))).Prime
  · have hd : next (terms (3*n)) ∣ (terms (3*n)).getD 2 0 := by
      by_contra hnd
      have hc := hprime.coprime_iff_not_dvd.mpr hnd
      rw [hc.gcd_eq_one] at hg
      omega
    exact hnew (h₂ n _ he hprime ho hd)
  · obtain ⟨d, r, hdpos, hd, hr, hlt, hfresh⟩ :=
      h₃ n _ he hp ho hprime hnew hg hmc
    have hepos : 0 < 2^r*d := Nat.mul_pos (by positivity) hdpos
    have hdiv : 2 ∣ 2^r*d := (dvd_pow_self 2 (by omega)).trans (dvd_mul_right _ _)
    have hgdiv : 2 ∣ Nat.gcd (2^r*d) ((terms (3*n)).getD 2 0) :=
      Nat.dvd_gcd hdiv (even_iff_two_dvd.mp he)
    have hgood : 1 < Nat.gcd (2^r*d) ((terms (3*n)).getD 2 0) := by
      have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hepos) hgdiv
      omega
    have hcand : Nat.Coprime (2^r*d)
        ((terms (3*n)).getD 0 0 * (terms (3*n)).getD 1 0) :=
      (htwo.pow_left r).mul_left (hmc.of_dvd_left hd)
    have hle : next (terms (3*n)) ≤ 2^r*d :=
      Nat.sInf_le ⟨hepos, hfresh, hgood, hcand⟩
    omega

lemma block_anchor_even (h₁ : H1) (h₂ : H2) (h₃ : H3) :
    ∀ n : ℕ, Even ((terms (3*n)).getD 2 0) := by
  intro n
  induction n with
  | zero => change Even 2; decide
  | succ n ih =>
    have h := next_even h₁ h₂ h₃ n ih
    simpa only [show 3*(n+1) = (3*n+1)+1+1 by omega, terms,
      List.getD_cons_succ, List.getD_cons_zero] using h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a247225_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  have h := block_anchor_even h₁ h₂ h₃ (n-1)
  rw [a_from_front (3*(n-1)) 2 (by omega)] at h
  simpa only [show 3*(n-1)+4-2 = 3*n-1 by omega] using h

end OMA.R_oeis_a247225_R1_H2_R1
