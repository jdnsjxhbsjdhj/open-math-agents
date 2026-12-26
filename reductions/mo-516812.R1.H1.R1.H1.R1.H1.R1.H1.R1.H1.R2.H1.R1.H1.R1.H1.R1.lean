import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1 of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Length-42 and length-44 near-repunits for bases with 7420738134810 | b - 1

The step asks, for an odd base `b >= 19` with every prime from `3` to `31`
and also `37` dividing `b - 1`, and both length-4 candidates composite, for a
prime `R n b - b^k` with `42 <= n` and `1 <= k <= n-2`. Witnesses for odd
bases have even length, and a witness of length `n` needs
`gcd (b-1) (n-1) = 1`. So length 46 never helps (`3 | 45`). Testing lengths
42 and 44 pushes any remaining witness to `48 <= n`.

When `41 | b - 1`, all forty length-42 candidates are multiples of 41, and
when `43 | b - 1`, all forty-two length-44 candidates are multiples of 43.
Splitting on `41 | b - 1` and `43 | b - 1` yields four leaves `H1` through `H4`,
all asking for a witness with `48 <= n`. The converse records that all four
leaves follow from the parent target.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

/-- Bases with `41 | b - 1` and `43 | b - 1`: lengths 42 and 44 never give a prime. -/
def H1 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    31 ∣ b - 1 → 37 ∣ b - 1 → 41 ∣ b - 1 → 43 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    ∃ n k : ℕ, 48 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `41 | b - 1` and `¬ 43 | b - 1`, where all length-44 candidates
are composite. -/
def H2 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    31 ∣ b - 1 → 37 ∣ b - 1 → 41 ∣ b - 1 → ¬ 43 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 42 → ¬ (R 44 b - b^k).Prime) →
    ∃ n k : ℕ, 48 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 41 | b - 1` and `43 | b - 1`, where all length-42 candidates
are composite. -/
def H3 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    31 ∣ b - 1 → 37 ∣ b - 1 → ¬ 41 ∣ b - 1 → 43 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ¬ (R 42 b - b^k).Prime) →
    ∃ n k : ℕ, 48 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

/-- Bases with `¬ 41 | b - 1` and `¬ 43 | b - 1`, where all length-42 and all
length-44 candidates are composite. -/
def H4 : Prop := ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
    11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
    31 ∣ b - 1 → 37 ∣ b - 1 → ¬ 41 ∣ b - 1 → ¬ 43 ∣ b - 1 →
    ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
    (∀ k : ℕ, 1 ≤ k → k ≤ 40 → ¬ (R 42 b - b^k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ 42 → ¬ (R 44 b - b^k).Prime) →
    ∃ n k : ℕ, 48 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc
  by_cases w42 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 40 ∧ (R 42 b - b^k).Prime
  · obtain ⟨k, hk, hk40, hp⟩ := w42
    exact ⟨42, k, le_refl _, hk, hk40, hp⟩
  by_cases w44 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 42 ∧ (R 44 b - b^k).Prime
  · obtain ⟨k, hk, hk42, hp⟩ := w44
    exact ⟨44, k, by norm_num, hk, hk42, hp⟩
  have c42 : ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ¬ (R 42 b - b^k).Prime :=
    fun k hk hk' hp ↦ w42 ⟨k, hk, hk', hp⟩
  have c44 : ∀ k : ℕ, 1 ≤ k → k ≤ 42 → ¬ (R 44 b - b^k).Prime :=
    fun k hk hk' hp ↦ w44 ⟨k, hk, hk', hp⟩
  have lift : (∃ n k : ℕ, 48 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime) →
      ∃ n k : ℕ, 42 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    rintro ⟨n, k, hn, hk, hkn, hp⟩
    exact ⟨n, k, (by norm_num : 42 ≤ 48).trans hn, hk, hkn, hp⟩
  by_cases h41 : 41 ∣ b - 1 <;> by_cases h43 : 43 ∣ b - 1
  · exact lift (h1 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 ha hc)
  · exact lift (h2 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 ha hc c44)
  · exact lift (h3 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 ha hc c42)
  · exact lift (h4 b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 ha hc c42 c44)

theorem even_window48 {n : ℕ} (hev : Even n) (h1 : 42 ≤ n) (h2 : n < 48) :
    n = 42 ∨ n = 44 ∨ n = 46 := by
  obtain ⟨m, rfl⟩ := hev
  omega

theorem no_len_dvd {b n k d : ℕ} (hb : 19 ≤ b) (hn : 3 ≤ n) (hd : 1 < d)
    (hdb : d ∣ b - 1) (hdn : d ∣ n - 1) (hkn : k ≤ n - 2)
    (hp : (R n b - b^k).Prime) : False :=
  Nat.not_coprime_of_dvd_of_dvd hd hdb hdn (gcd_base_length (by omega) hn hkn hp)

/-- All four leaves follow from the parent target. -/
theorem converse (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1) :
    H1 ∧ H2 ∧ H3 ∧ H4 := by
  have key : ∀ b : ℕ, 19 ≤ b → Odd b → 5 ∣ b - 1 → 7 ∣ b - 1 → 3 ∣ b - 1 →
      11 ∣ b - 1 → 13 ∣ b - 1 → 17 ∣ b - 1 → 19 ∣ b - 1 → 23 ∣ b - 1 → 29 ∣ b - 1 →
      31 ∣ b - 1 → 37 ∣ b - 1 →
      ¬ (b^3 + b^2 + 1).Prime → ¬ (b^3 + b + 1).Prime →
      (41 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 40 → ¬ (R 42 b - b^k).Prime) →
      (43 ∣ b - 1 ∨ ∀ k : ℕ, 1 ≤ k → k ≤ 42 → ¬ (R 44 b - b^k).Prime) →
      ∃ n k : ℕ, 48 ≤ n ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b^k).Prime := by
    intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc e42 e44
    obtain ⟨n, k, hn, hk, hkn, hp⟩ :=
      h b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc
    have hev := even_length_of_odd_base ((by norm_num : 2 ≤ 19).trans hb) ho
      ((by norm_num : 3 ≤ 42).trans hn) hkn hp
    refine ⟨n, k, ?_, hk, hkn, hp⟩
    by_contra! hlt
    rcases even_window48 hev hn hlt with rfl | rfl | rfl
    · rcases e42 with e | e
      · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 41) e (by norm_num) hkn hp
      · exact e k hk hkn hp
    · rcases e44 with e | e
      · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 43) e (by norm_num) hkn hp
      · exact e k hk hkn hp
    · exact no_len_dvd hb (by norm_num) (by norm_num : 1 < 3) hd3 (by norm_num) hkn hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 ha hc
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc (Or.inl h41) (Or.inl h43)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 h41 _ ha hc c44
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc (Or.inl h41) (Or.inr c44)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 _ h43 ha hc c42
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc (Or.inr c42) (Or.inl h43)
  · intro b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 _ _ ha hc c42 c44
    exact key b hb ho h5 h7 hd3 h11 h13 h17 h19 h23 h29 h31 h37 ha hc (Or.inr c42) (Or.inr c44)

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
