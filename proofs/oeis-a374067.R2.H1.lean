import OMAReductions.R_oeis_a374067_R2

/-!
# Cubic permanent comparison for prime Toeplitz matrices (OEIS A374067 R2.H1)

Proves `OMA.R_oeis_a374067_R2.H1`: for every `n > 0` and every permutation `σ : Equiv.Perm (Fin n)`,
the degree-3 permanent expansion `cubic (Equiv.refl _) ≤ cubic σ`.

We prove this for every monotone nonnegative off-diagonal weight vector `w : Fin n → ℕ`:
1. Express `6 * cubic τ = (n - 2)! * ∑_{a, b, c} N(n, a, b, c) * w(a) * w(b) * w(c)`, where
   `N(n, a, b, c)` counts ordered triples of non-attacking off-diagonal cells in
   `Fin (n + 1) × Fin (n + 1)` of distances `a, b, c ∈ {1, ..., n}`.
2. Derive the exact symmetric closed-form formula `Nsym(n, a, b, c)` by two-step pointwise
   inclusion-exclusion in terms of four elementary 1D interval-length sums `L`, `P2`, `P3`, `Q0`.
3. Prove all four adjacent-swap dominance inequalities (`u` vs `u + 1`) from `Nsym`:
   `N(u, x, y) ≥ N(u+1, x, y)`, `N(u, u, x) ≥ N(u+1, u+1, x)`,
   `N(u, u, u) ≥ N(u+1, u+1, u+1)`, and `N(u, u, u+1) ≥ N(u+1, u+1, u)`.
4. Conclude by strong induction on the inversion count of `σ` via adjacent swaps.
-/

namespace OMA.Proof_oeis_a374067_R2_H1

open Finset OMA.S_oeis_a374067

/-! ### Part 1: Closed-form symmetric formula and adjacent-swap dominance -/

private def pos (x : ℤ) : ℤ := max 0 x

private def L (n a : ℤ) : ℤ := 2 * (n + 1 - a)

private def P2 (n a b : ℤ) : ℤ :=
  2 * (n + 1 - max a b) + 2 * pos (n + 1 - a - b)

private def P3 (n a b c : ℤ) : ℤ :=
  2 * (n + 1 - max a (max b c)) +
  2 * pos (n + 1 - max a b - c) +
  2 * pos (n + 1 - max a c - b) +
  2 * pos (n + 1 - max b c - a)

private def Q0 (n a b c : ℤ) : ℤ :=
  2 * (pos (n + 1 - max (a + c) b) +
       pos (n + 1 - max a (b + c)) +
       pos (n + 1 - a - b - c) +
       pos (n + 1 + c - max a c - max b c))

private def Nsym (n a b c : ℤ) : ℤ :=
  L n a * L n b * L n c
  - 2 * (L n a * P2 n b c + L n b * P2 n a c + L n c * P2 n a b)
  + 4 * P3 n a b c
  + 2 * (Q0 n b c a + Q0 n a c b + Q0 n a b c)
  + (if a = b then L n a * L n c - 4 * P2 n a c else 0)
  + (if a = c then L n a * L n b - 4 * P2 n a b else 0)
  + (if b = c then L n b * L n a - 4 * P2 n a b else 0)
  + (if a = b ∧ b = c then 4 * L n a else 0)

private lemma P2_comm (n a b : ℤ) : P2 n a b = P2 n b a := by
  unfold P2 pos; omega

private lemma P3_comm12 (n a b c : ℤ) : P3 n a b c = P3 n b a c := by
  unfold P3 pos; omega

private lemma P3_comm23 (n a b c : ℤ) : P3 n a b c = P3 n a c b := by
  unfold P3 pos; omega

private lemma Q0_comm12 (n a b c : ℤ) : Q0 n a b c = Q0 n b a c := by
  unfold Q0
  have h1 : max (a + c) b = max b (a + c) := max_comm _ _
  have h2 : max a (b + c) = max (b + c) a := max_comm _ _
  have h3 : n + 1 - a - b - c = n + 1 - b - a - c := by ring
  have h4 : n + 1 + c - max a c - max b c = n + 1 + c - max b c - max a c := by ring
  rw [h1, h2, h3, h4]
  ring

private lemma Nsym_comm12 (n a b c : ℤ) : Nsym n a b c = Nsym n b a c := by
  unfold Nsym
  rw [P2_comm n b a, P3_comm12 n a b c, Q0_comm12 n a b c]
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac; simp
    · simp [hac]
  · have hba : b ≠ a := Ne.symm hab
    by_cases hac : a = c
    · subst hac; simp [hab, hba]; ring
    · by_cases hbc : b = c
      · subst hbc; simp [hab, hba]; ring
      · simp [hab, hba, hac, hbc]; ring

private lemma Nsym_comm23 (n a b c : ℤ) : Nsym n a b c = Nsym n a c b := by
  unfold Nsym
  rw [P2_comm n c b, P3_comm23 n a b c, Q0_comm12 n b c a]
  by_cases hbc : b = c
  · subst hbc
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  · have hcb : c ≠ b := Ne.symm hbc
    by_cases hab : a = b
    · subst hab; simp [hbc, hcb]; ring
    · by_cases hac : a = c
      · subst hac; simp [hbc, hcb]; ring
      · simp [hbc, hcb, hab, hac]; ring

private lemma P2_nonneg {n a b : ℤ} (ha : a ≤ n) (hb : b ≤ n) : 0 ≤ P2 n a b := by
  unfold P2 pos; omega

private lemma P2_le_left {n a b : ℤ} (h1a : 1 ≤ a) (ha : a ≤ n) (h1b : 1 ≤ b) (_hb : b ≤ n) :
    P2 n a b ≤ 4 * (n + 1 - a) := by
  unfold P2 pos; omega

private lemma P2_le_right {n a b : ℤ} (h1a : 1 ≤ a) (_ha : a ≤ n) (h1b : 1 ≤ b) (hb : b ≤ n) :
    P2 n a b ≤ 4 * (n + 1 - b) := by
  unfold P2 pos; omega

private lemma P2_le_sum {n a b : ℤ} (h1a : 1 ≤ a) (ha : a ≤ n) (_h1b : 1 ≤ b) (hb : b ≤ n) :
    P2 n a b ≤ 2 * (n + 1 - a) + 2 * (n + 1 - b) := by
  unfold P2 pos; omega

private lemma P2_step {n u y : ℤ} :
    0 ≤ P2 n u y - P2 n (u + 1) y ∧ P2 n u y - P2 n (u + 1) y ≤ 4 := by
  unfold P2 pos; omega

private lemma P2_diag_step {n u : ℤ} :
    0 ≤ P2 n u u - P2 n (u + 1) (u + 1) ∧ P2 n u u - P2 n (u + 1) (u + 1) ≤ 6 := by
  unfold P2 pos; omega

private lemma P3_mono1 {n u b c : ℤ} : P3 n (u + 1) b c ≤ P3 n u b c := by
  unfold P3 pos; omega

private lemma P3_mono2 {n a u c : ℤ} : P3 n a (u + 1) c ≤ P3 n a u c := by
  unfold P3 pos; omega

private lemma P3_mono3 {n a b u : ℤ} : P3 n a b (u + 1) ≤ P3 n a b u := by
  unfold P3 pos; omega

private lemma Q0_mono1 {n u b c : ℤ} : Q0 n (u + 1) b c ≤ Q0 n u b c := by
  have h1 : pos (n + 1 - max (u + 1 + c) b) ≤ pos (n + 1 - max (u + c) b) := by unfold pos; omega
  have h2 : pos (n + 1 - max (u + 1) (b + c)) ≤ pos (n + 1 - max u (b + c)) := by unfold pos; omega
  have h3 : pos (n + 1 - (u + 1) - b - c) ≤ pos (n + 1 - u - b - c) := by unfold pos; omega
  have h4 : pos (n + 1 + c - max (u + 1) c - max b c) ≤ pos (n + 1 + c - max u c - max b c) := by
    unfold pos; omega
  unfold Q0; linarith

private lemma Q0_mono2 {n a u c : ℤ} : Q0 n a (u + 1) c ≤ Q0 n a u c := by
  rw [Q0_comm12 n a (u + 1) c, Q0_comm12 n a u c]
  exact Q0_mono1

private lemma Q0_step3 {n a b u : ℤ} :
    -2 ≤ Q0 n a b u - Q0 n a b (u + 1) ∧ Q0 n a b u - Q0 n a b (u + 1) ≤ 8 := by
  have h1 : 0 ≤ pos (n + 1 - max (a + u) b) - pos (n + 1 - max (a + (u + 1)) b) ∧
      pos (n + 1 - max (a + u) b) - pos (n + 1 - max (a + (u + 1)) b) ≤ 1 := by unfold pos; omega
  have h2 : 0 ≤ pos (n + 1 - max a (b + u)) - pos (n + 1 - max a (b + (u + 1))) ∧
      pos (n + 1 - max a (b + u)) - pos (n + 1 - max a (b + (u + 1))) ≤ 1 := by unfold pos; omega
  have h3 : 0 ≤ pos (n + 1 - a - b - u) - pos (n + 1 - a - b - (u + 1)) ∧
      pos (n + 1 - a - b - u) - pos (n + 1 - a - b - (u + 1)) ≤ 1 := by unfold pos; omega
  have h4arg :
      -1 ≤ (n + 1 + u - max a u - max b u) - (n + 1 + (u + 1) - max a (u + 1) - max b (u + 1)) ∧
      (n + 1 + u - max a u - max b u) - (n + 1 + (u + 1) - max a (u + 1) - max b (u + 1)) ≤ 1 := by
    omega
  have h4 :
      -1 ≤ pos (n + 1 + u - max a u - max b u) - pos (n + 1 + (u + 1) - max a (u + 1) - max b (u + 1)) ∧
      pos (n + 1 + u - max a u - max b u) - pos (n + 1 + (u + 1) - max a (u + 1) - max b (u + 1)) ≤ 1 := by
    unfold pos; omega
  unfold Q0
  constructor <;> linarith

private def Nnear (A B C : ℤ) : ℤ :=
  8 * A * B * C
  - 2 * (2 * A * (2 * min B C) + 2 * B * (2 * min A C) + 2 * C * (2 * min A B))
  + 4 * (2 * min A (min B C))
  + 2 * (2 * pos (min B A + min C A - A)
       + 2 * pos (min A B + min C B - B)
       + 2 * pos (min A C + min B C - C))
  + (if A = B then 4 * A * C - 8 * min A C else 0)
  + (if A = C then 4 * A * B - 8 * min A B else 0)
  + (if B = C then 4 * B * A - 8 * min A B else 0)
  + (if A = B ∧ B = C then 8 * A else 0)

private lemma Nsym_eq_Nnear {n A B C : ℤ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 1 ≤ C)
    (hAB : A + B ≤ n + 1) (hAC : A + C ≤ n + 1) (hBC : B + C ≤ n + 1) :
    Nsym n (n + 1 - A) (n + 1 - B) (n + 1 - C) = Nnear A B C := by
  have hL : ∀ X : ℤ, L n (n + 1 - X) = 2 * X := fun X => by unfold L; ring
  have hP2 : ∀ X Y : ℤ, X + Y ≤ n + 1 → P2 n (n + 1 - X) (n + 1 - Y) = 2 * min X Y := by
    intro X Y hXY; unfold P2 pos; omega
  have hP3 : P3 n (n + 1 - A) (n + 1 - B) (n + 1 - C) = 2 * min A (min B C) := by
    have t1 : n + 1 - max (n + 1 - A) (max (n + 1 - B) (n + 1 - C)) = min A (min B C) := by omega
    have t2 : pos (n + 1 - max (n + 1 - A) (n + 1 - B) - (n + 1 - C)) = 0 := by unfold pos; omega
    have t3 : pos (n + 1 - max (n + 1 - A) (n + 1 - C) - (n + 1 - B)) = 0 := by unfold pos; omega
    have t4 : pos (n + 1 - max (n + 1 - B) (n + 1 - C) - (n + 1 - A)) = 0 := by unfold pos; omega
    unfold P3; rw [t1, t2, t3, t4]; ring
  have hQ0 : ∀ X Y Z : ℤ, 1 ≤ X → 1 ≤ Y → 1 ≤ Z →
      X + Z ≤ n + 1 → Y + Z ≤ n + 1 → X + Y ≤ n + 1 →
      Q0 n (n + 1 - X) (n + 1 - Y) (n + 1 - Z) = 2 * pos (min X Z + min Y Z - Z) := by
    intro X Y Z hX hY hZ hXZ hYZ hXY
    have t1 : pos (n + 1 - max (n + 1 - X + (n + 1 - Z)) (n + 1 - Y)) = 0 := by unfold pos; omega
    have t2 : pos (n + 1 - max (n + 1 - X) (n + 1 - Y + (n + 1 - Z))) = 0 := by unfold pos; omega
    have t3 : pos (n + 1 - (n + 1 - X) - (n + 1 - Y) - (n + 1 - Z)) = 0 := by unfold pos; omega
    have t4 : n + 1 + (n + 1 - Z) - max (n + 1 - X) (n + 1 - Z) - max (n + 1 - Y) (n + 1 - Z) =
        min X Z + min Y Z - Z := by omega
    unfold Q0; rw [t1, t2, t3, t4]; ring
  unfold Nsym Nnear
  rw [hL A, hL B, hL C, hP2 B C hBC, hP2 A C hAC, hP2 A B hAB, hP3,
    hQ0 B C A hB hC hA (by omega) (by omega) hBC,
    hQ0 A C B hA hC hB hAB (by omega) hAC,
    hQ0 A B C hA hB hC hAC hBC hAB]
  have heq1 : (n + 1 - A = n + 1 - B) ↔ (A = B) := by omega
  have heq2 : (n + 1 - A = n + 1 - C) ↔ (A = C) := by omega
  have heq3 : (n + 1 - B = n + 1 - C) ↔ (B = C) := by omega
  simp only [heq1, heq2, heq3]
  split_ifs <;> ring

private def Dsmall (u A B : ℤ) : ℤ :=
  8 * A * B - 8 * min A B
  - 8 * A * (pos (B - u) - pos (B - u - 1))
  - 8 * B * (pos (A - u) - pos (A - u - 1))
  + 8 * (pos (min A B - u) - pos (min A B - u - 1))
  + 4 * (pos (min (A - u) B) + pos (min A (B - u))
       - pos (min (A - u - 1) B) - pos (min A (B - u - 1)))
  + 4 * (pos (min (A - u) B) - pos (min (A - u - 1) B))
  + 4 * (pos (min (B - u) A) - pos (min (B - u - 1) A))
  + (if A = B then 4 * A - 8 * (pos (A - u) - pos (A - u - 1)) else 0)

private lemma Nsym_diff_eq_Dsmall {n u A B : ℤ}
    (hu1 : 1 ≤ u) (hu4 : u ≤ 4) (hA1 : 1 ≤ A) (hA5 : A ≤ 5) (hB1 : 1 ≤ B) (hB6 : B ≤ 6)
    (hn16 : 16 ≤ n) :
    Nsym n u (n + 1 - A) (n + 1 - B) - Nsym n (u + 1) (n + 1 - A) (n + 1 - B) =
    Dsmall u A B := by
  have h1 : ¬ u = n + 1 - A := by omega
  have h2 : ¬ u = n + 1 - B := by omega
  have h3 : ¬ u + 1 = n + 1 - A := by omega
  have h4 : ¬ u + 1 = n + 1 - B := by omega
  have hdiff :
      Nsym n u (n + 1 - A) (n + 1 - B) - Nsym n (u + 1) (n + 1 - A) (n + 1 - B) =
      2 * L n (n + 1 - A) * L n (n + 1 - B)
      - 4 * P2 n (n + 1 - A) (n + 1 - B)
      - 2 * L n (n + 1 - A) * (P2 n u (n + 1 - B) - P2 n (u + 1) (n + 1 - B))
      - 2 * L n (n + 1 - B) * (P2 n u (n + 1 - A) - P2 n (u + 1) (n + 1 - A))
      + 4 * (P3 n u (n + 1 - A) (n + 1 - B) - P3 n (u + 1) (n + 1 - A) (n + 1 - B))
      + 2 * (Q0 n (n + 1 - A) (n + 1 - B) u - Q0 n (n + 1 - A) (n + 1 - B) (u + 1))
      + 2 * (Q0 n u (n + 1 - B) (n + 1 - A) - Q0 n (u + 1) (n + 1 - B) (n + 1 - A))
      + 2 * (Q0 n u (n + 1 - A) (n + 1 - B) - Q0 n (u + 1) (n + 1 - A) (n + 1 - B))
      + (if n + 1 - A = n + 1 - B then
          2 * L n (n + 1 - A) - 4 * (P2 n u (n + 1 - A) - P2 n (u + 1) (n + 1 - A))
         else 0) := by
    unfold Nsym L
    simp only [h1, h2, h3, h4, false_and, ite_false]
    split_ifs <;> ring
  rw [hdiff]
  have hL : ∀ X : ℤ, L n (n + 1 - X) = 2 * X := fun X => by unfold L; ring
  have hP2xy : P2 n (n + 1 - A) (n + 1 - B) = 2 * min A B := by unfold P2 pos; omega
  have hP2v : ∀ v X : ℤ, 1 ≤ v → v ≤ 5 → 1 ≤ X → X ≤ 6 →
      P2 n v (n + 1 - X) = 2 * X + 2 * pos (X - v) := by
    intro v X hv1 hv5 hX1 hX6; unfold P2 pos; omega
  have hP3v : ∀ v : ℤ, 1 ≤ v → v ≤ 5 →
      P3 n v (n + 1 - A) (n + 1 - B) = 2 * min A B + 2 * pos (min A B - v) := by
    intro v hv1 hv5
    have t1 : n + 1 - max v (max (n + 1 - A) (n + 1 - B)) = min A B := by omega
    have t2 : pos (n + 1 - max v (n + 1 - A) - (n + 1 - B)) = 0 := by unfold pos; omega
    have t3 : pos (n + 1 - max v (n + 1 - B) - (n + 1 - A)) = 0 := by unfold pos; omega
    have t4 : n + 1 - max (n + 1 - A) (n + 1 - B) - v = min A B - v := by omega
    unfold P3; rw [t1, t2, t3, t4]; ring
  have hQ1v : ∀ v : ℤ, 1 ≤ v → v ≤ 5 →
      Q0 n (n + 1 - A) (n + 1 - B) v = 2 * (pos (min (A - v) B) + pos (min A (B - v))) := by
    intro v hv1 hv5
    have t1 : n + 1 - max (n + 1 - A + v) (n + 1 - B) = min (A - v) B := by omega
    have t2 : n + 1 - max (n + 1 - A) (n + 1 - B + v) = min A (B - v) := by omega
    have t3 : pos (n + 1 - (n + 1 - A) - (n + 1 - B) - v) = 0 := by unfold pos; omega
    have t4 : pos (n + 1 + v - max (n + 1 - A) v - max (n + 1 - B) v) = 0 := by unfold pos; omega
    unfold Q0; rw [t1, t2, t3, t4]; ring
  have hQ2v : ∀ v X Y : ℤ, 1 ≤ v → v ≤ 5 → 1 ≤ X → X ≤ 6 → 1 ≤ Y → Y ≤ 6 →
      Q0 n v (n + 1 - Y) (n + 1 - X) = 2 * (pos (min (X - v) Y) + min X Y) := by
    intro v X Y hv1 hv5 hX1 hX6 hY1 hY6
    have t1 : n + 1 - max (v + (n + 1 - X)) (n + 1 - Y) = min (X - v) Y := by omega
    have t2 : pos (n + 1 - max v (n + 1 - Y + (n + 1 - X))) = 0 := by unfold pos; omega
    have t3 : pos (n + 1 - v - (n + 1 - Y) - (n + 1 - X)) = 0 := by unfold pos; omega
    have t4 : pos (n + 1 + (n + 1 - X) - max v (n + 1 - X) - max (n + 1 - Y) (n + 1 - X)) =
        min X Y := by unfold pos; omega
    unfold Q0; rw [t1, t2, t3, t4]; ring
  rw [hL A, hL B, hP2xy,
    hP2v u B hu1 (by omega) hB1 hB6, hP2v (u + 1) B (by omega) (by omega) hB1 hB6,
    hP2v u A hu1 (by omega) hA1 (by omega), hP2v (u + 1) A (by omega) (by omega) hA1 (by omega),
    hP3v u hu1 (by omega), hP3v (u + 1) (by omega) (by omega),
    hQ1v u hu1 (by omega), hQ1v (u + 1) (by omega) (by omega),
    hQ2v u A B hu1 (by omega) hA1 (by omega) hB1 hB6,
    hQ2v (u + 1) A B (by omega) (by omega) hA1 (by omega) hB1 hB6,
    hQ2v u B A hu1 (by omega) hB1 hB6 hA1 (by omega),
    hQ2v (u + 1) B A (by omega) (by omega) hB1 hB6 hA1 (by omega)]
  have heq : (n + 1 - A = n + 1 - B) ↔ (A = B) := by omega
  have hs1 : B - (u + 1) = B - u - 1 := by ring
  have hs2 : A - (u + 1) = A - u - 1 := by ring
  have hs3 : min A B - (u + 1) = min A B - u - 1 := by ring
  simp only [heq, hs1, hs2, hs3]
  unfold Dsmall
  split_ifs <;> ring

private lemma Dsmall_nonneg_dec :
    ∀ (u : Fin 5) (A : Fin 6) (B : Fin 7),
      1 ≤ u.val → 1 ≤ A.val → A.val ≤ B.val → 0 ≤ Dsmall u.val A.val B.val := by
  decide

private lemma Nnear_step_xy_dec :
    ∀ (U : Fin 6) (A : Fin 6) (B : Fin 7),
      2 ≤ U.val → 1 ≤ A.val → A.val ≤ B.val →
      A.val ≠ U.val → A.val ≠ U.val - 1 → B.val ≠ U.val → B.val ≠ U.val - 1 →
      Nnear ((U.val : ℤ) - 1) A.val B.val ≤ Nnear U.val A.val B.val := by
  decide

private lemma Nnear_step_uux_dec :
    ∀ (U : Fin 7) (A : Fin 6),
      2 ≤ U.val → 1 ≤ A.val → A.val ≠ U.val → A.val ≠ U.val - 1 →
      Nnear ((U.val : ℤ) - 1) ((U.val : ℤ) - 1) A.val ≤ Nnear U.val U.val A.val := by
  decide

private lemma Nnear_step_uuu_dec :
    ∀ (U : Fin 6), 2 ≤ U.val →
      Nnear ((U.val : ℤ) - 1) ((U.val : ℤ) - 1) ((U.val : ℤ) - 1) ≤ Nnear U.val U.val U.val := by
  decide

private lemma Nnear_step_uuv_dec :
    ∀ (U : Fin 8), 2 ≤ U.val →
      Nnear ((U.val : ℤ) - 1) ((U.val : ℤ) - 1) U.val ≤ Nnear U.val U.val ((U.val : ℤ) - 1) := by
  decide

private lemma Nsym_step_xy_u1_dec :
    ∀ (n : Fin 16) (A : Fin 6) (B : Fin 7),
      2 ≤ n.val → 1 ≤ A.val → A.val ≤ B.val → B.val ≤ n.val →
      (n.val : ℤ) + 1 - A.val ≠ 1 → (n.val : ℤ) + 1 - A.val ≠ 2 →
      (n.val : ℤ) + 1 - B.val ≠ 1 → (n.val : ℤ) + 1 - B.val ≠ 2 →
      Nsym n.val 2 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) ≤
      Nsym n.val 1 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) := by
  decide

private lemma Nsym_step_xy_u2_dec :
    ∀ (n : Fin 16) (A : Fin 6) (B : Fin 7),
      3 ≤ n.val → 1 ≤ A.val → A.val ≤ B.val → B.val ≤ n.val →
      (n.val : ℤ) + 1 - A.val ≠ 2 → (n.val : ℤ) + 1 - A.val ≠ 3 →
      (n.val : ℤ) + 1 - B.val ≠ 2 → (n.val : ℤ) + 1 - B.val ≠ 3 →
      Nsym n.val 3 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) ≤
      Nsym n.val 2 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) := by
  decide

private lemma Nsym_step_xy_u3_dec :
    ∀ (n : Fin 16) (A : Fin 6) (B : Fin 7),
      4 ≤ n.val → 1 ≤ A.val → A.val ≤ B.val → B.val ≤ n.val →
      (n.val : ℤ) + 1 - A.val ≠ 3 → (n.val : ℤ) + 1 - A.val ≠ 4 →
      (n.val : ℤ) + 1 - B.val ≠ 3 → (n.val : ℤ) + 1 - B.val ≠ 4 →
      Nsym n.val 4 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) ≤
      Nsym n.val 3 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) := by
  decide

private lemma Nsym_step_xy_u4_dec :
    ∀ (n : Fin 16) (A : Fin 6) (B : Fin 7),
      5 ≤ n.val → 1 ≤ A.val → A.val ≤ B.val → B.val ≤ n.val →
      (n.val : ℤ) + 1 - A.val ≠ 4 → (n.val : ℤ) + 1 - A.val ≠ 5 →
      (n.val : ℤ) + 1 - B.val ≠ 4 → (n.val : ℤ) + 1 - B.val ≠ 5 →
      Nsym n.val 5 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) ≤
      Nsym n.val 4 ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) := by
  decide

private lemma Nsym_step_xy_U_dec :
    ∀ (n : Fin 10) (U : Fin 6) (A : Fin 6) (B : Fin 7),
      2 ≤ U.val → U.val ≤ n.val → 1 ≤ A.val → A.val ≤ B.val → B.val ≤ n.val →
      A.val ≠ U.val → A.val ≠ U.val - 1 → B.val ≠ U.val → B.val ≠ U.val - 1 →
      Nsym n.val ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) ≤
      Nsym n.val ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - A.val) ((n.val : ℤ) + 1 - B.val) := by
  decide

private lemma Nsym_step_uux_small_dec :
    ∀ (n : Fin 11) (U : Fin 7) (A : Fin 6),
      2 ≤ U.val → U.val ≤ n.val → 1 ≤ A.val → A.val ≤ n.val →
      A.val ≠ U.val → A.val ≠ U.val - 1 →
      Nsym n.val ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - A.val) ≤
      Nsym n.val ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - A.val) := by
  decide

private lemma Nsym_step_uuu_small_dec :
    ∀ (n : Fin 9) (U : Fin 6),
      2 ≤ U.val → U.val ≤ n.val →
      Nsym n.val ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - U.val + 1) ≤
      Nsym n.val ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - U.val) := by
  decide

private lemma Nsym_step_uuv_small_dec :
    ∀ (n : Fin 13) (U : Fin 8),
      2 ≤ U.val → U.val ≤ n.val →
      Nsym n.val ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - U.val + 1) ((n.val : ℤ) + 1 - U.val) ≤
      Nsym n.val ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - U.val) ((n.val : ℤ) + 1 - U.val + 1) := by
  decide

private lemma Nsym_step_xy_boundary {n u x y : ℤ}
    (hu1 : 1 ≤ u) (hun : u + 1 ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hyx : y ≤ x)
    (hxu : x ≠ u) (hxv : x ≠ u + 1) (hyu : y ≠ u) (hyv : y ≠ u + 1)
    (hA5 : n + 1 - x ≤ 5) (hB6 : n + 1 - y ≤ 6)
    (hnotmid : ¬ (5 ≤ u ∧ 6 ≤ n + 1 - u)) :
    Nsym n (u + 1) x y ≤ Nsym n u x y := by
  set A : ℕ := (n + 1 - x).toNat with hA_def
  set B : ℕ := (n + 1 - y).toNat with hB_def
  have hA_lo : 1 ≤ A := by omega
  have hA_hi : A ≤ 5 := by omega
  have hB_lo : A ≤ B := by omega
  have hB_hi : B ≤ 6 := by omega
  have hx_eq : x = n + 1 - (A : ℤ) := by omega
  have hy_eq : y = n + 1 - (B : ℤ) := by omega
  by_cases hu4 : u ≤ 4
  · by_cases hn16 : 16 ≤ n
    · rw [hx_eq, hy_eq]
      have hd := Nsym_diff_eq_Dsmall (n := n) (u := u) (A := (A : ℤ)) (B := (B : ℤ))
        hu1 hu4 (by omega) (by omega) (by omega) (by omega) hn16
      have hu1_nat : 1 ≤ u.toNat := by omega
      have hpos := Dsmall_nonneg_dec ⟨u.toNat, by omega⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
        hu1_nat hA_lo hB_lo
      have hu_cast : ((u.toNat : ℕ) : ℤ) = u := by omega
      dsimp at hpos
      rw [hu_cast] at hpos
      linarith
    · set nn : ℕ := n.toNat with hnn_def
      have hnn : (nn : ℤ) = n := by omega
      have hnn_lt : nn < 16 := by omega
      set uu : ℕ := u.toNat with huu_def
      have huu : (uu : ℤ) = u := by omega
      have huu_lo : 1 ≤ uu := by omega
      have huu_hi : uu ≤ 4 := by omega
      have hB_nn : B ≤ nn := by omega
      rw [hx_eq, hy_eq, ← hnn, ← huu]
      interval_cases uu
      · have h1 : 2 ≤ nn := by omega
        have h2 : (nn : ℤ) + 1 - A ≠ 1 := by omega
        have h3 : (nn : ℤ) + 1 - A ≠ 2 := by omega
        have h4 : (nn : ℤ) + 1 - B ≠ 1 := by omega
        have h5 : (nn : ℤ) + 1 - B ≠ 2 := by omega
        rw [show ((1 : ℕ) : ℤ) + 1 = 2 by norm_num, show ((1 : ℕ) : ℤ) = 1 by norm_num]
        exact Nsym_step_xy_u1_dec ⟨nn, hnn_lt⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
          h1 hA_lo hB_lo hB_nn h2 h3 h4 h5
      · have h1 : 3 ≤ nn := by omega
        have h2 : (nn : ℤ) + 1 - A ≠ 2 := by omega
        have h3 : (nn : ℤ) + 1 - A ≠ 3 := by omega
        have h4 : (nn : ℤ) + 1 - B ≠ 2 := by omega
        have h5 : (nn : ℤ) + 1 - B ≠ 3 := by omega
        rw [show ((2 : ℕ) : ℤ) + 1 = 3 by norm_num, show ((2 : ℕ) : ℤ) = 2 by norm_num]
        exact Nsym_step_xy_u2_dec ⟨nn, hnn_lt⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
          h1 hA_lo hB_lo hB_nn h2 h3 h4 h5
      · have h1 : 4 ≤ nn := by omega
        have h2 : (nn : ℤ) + 1 - A ≠ 3 := by omega
        have h3 : (nn : ℤ) + 1 - A ≠ 4 := by omega
        have h4 : (nn : ℤ) + 1 - B ≠ 3 := by omega
        have h5 : (nn : ℤ) + 1 - B ≠ 4 := by omega
        rw [show ((3 : ℕ) : ℤ) + 1 = 4 by norm_num, show ((3 : ℕ) : ℤ) = 3 by norm_num]
        exact Nsym_step_xy_u3_dec ⟨nn, hnn_lt⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
          h1 hA_lo hB_lo hB_nn h2 h3 h4 h5
      · have h1 : 5 ≤ nn := by omega
        have h2 : (nn : ℤ) + 1 - A ≠ 4 := by omega
        have h3 : (nn : ℤ) + 1 - A ≠ 5 := by omega
        have h4 : (nn : ℤ) + 1 - B ≠ 4 := by omega
        have h5 : (nn : ℤ) + 1 - B ≠ 5 := by omega
        rw [show ((4 : ℕ) : ℤ) + 1 = 5 by norm_num, show ((4 : ℕ) : ℤ) = 4 by norm_num]
        exact Nsym_step_xy_u4_dec ⟨nn, hnn_lt⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
          h1 hA_lo hB_lo hB_nn h2 h3 h4 h5
  · have hU5 : n + 1 - u ≤ 5 := by omega
    set U : ℕ := (n + 1 - u).toNat with hU_def
    have hU_lo : 2 ≤ U := by omega
    have hU_hi : U ≤ 5 := by omega
    have hu_eq : u = n + 1 - (U : ℤ) := by omega
    have hAU : A ≠ U := by omega
    have hAU1 : A ≠ U - 1 := by omega
    have hBU : B ≠ U := by omega
    have hBU1 : B ≠ U - 1 := by omega
    by_cases hn10 : 10 ≤ n
    · have hv_eq : u + 1 = n + 1 - ((U : ℤ) - 1) := by omega
      rw [hv_eq, hu_eq, hx_eq, hy_eq]
      rw [Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact Nnear_step_xy_dec ⟨U, by omega⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
        hU_lo hA_lo hB_lo hAU hAU1 hBU hBU1
    · set nn : ℕ := n.toNat with hnn_def
      have hnn : (nn : ℤ) = n := by omega
      have hnn_lt : nn < 10 := by omega
      have hU_nn : U ≤ nn := by omega
      have hB_nn : B ≤ nn := by omega
      rw [hu_eq, hx_eq, hy_eq, ← hnn]
      exact Nsym_step_xy_U_dec ⟨nn, hnn_lt⟩ ⟨U, by omega⟩ ⟨A, by omega⟩ ⟨B, by omega⟩
        hU_lo hU_nn hA_lo hB_lo hB_nn hAU hAU1 hBU hBU1

private lemma Nsym_step_xy_ordered {n u x y : ℤ}
    (hu1 : 1 ≤ u) (hun : u + 1 ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hyx : y ≤ x)
    (hxu : x ≠ u) (hxv : x ≠ u + 1) (hyu : y ≠ u) (hyv : y ≠ u + 1) :
    Nsym n (u + 1) x y ≤ Nsym n u x y := by
  have hdiff :
      Nsym n u x y - Nsym n (u + 1) x y =
      2 * L n x * L n y
      - 4 * P2 n x y
      - 2 * L n x * (P2 n u y - P2 n (u + 1) y)
      - 2 * L n y * (P2 n u x - P2 n (u + 1) x)
      + 4 * (P3 n u x y - P3 n (u + 1) x y)
      + 2 * (Q0 n x y u - Q0 n x y (u + 1))
      + 2 * (Q0 n u y x - Q0 n (u + 1) y x)
      + 2 * (Q0 n u x y - Q0 n (u + 1) x y)
      + (if x = y then 2 * L n x - 4 * (P2 n u x - P2 n (u + 1) x) else 0) := by
    unfold Nsym L
    have h1 : ¬ u = x := Ne.symm hxu
    have h2 : ¬ u = y := Ne.symm hyu
    have h3 : ¬ u + 1 = x := Ne.symm hxv
    have h4 : ¬ u + 1 = y := Ne.symm hyv
    simp only [h1, h2, h3, h4, false_and, ite_false]
    split_ifs <;> ring
  have hcore_suff :
      4 ≤ 2 * L n x * L n y - 4 * P2 n x y
          - 2 * L n x * (P2 n u y - P2 n (u + 1) y)
          - 2 * L n y * (P2 n u x - P2 n (u + 1) x)
          + (if x = y then 2 * L n x - 4 * (P2 n u x - P2 n (u + 1) x) else 0) →
      Nsym n (u + 1) x y ≤ Nsym n u x y := by
    intro hcore
    have hP3 := P3_mono1 (n := n) (u := u) (b := x) (c := y)
    have hQ1 := (Q0_step3 (n := n) (a := x) (b := y) (u := u)).1
    have hQ2 := Q0_mono1 (n := n) (u := u) (b := y) (c := x)
    have hQ3 := Q0_mono1 (n := n) (u := u) (b := x) (c := y)
    linarith
  by_cases hA7 : 7 ≤ n + 1 - x
  · apply hcore_suff
    have hA : 7 ≤ n + 1 - x := hA7
    have hB : 7 ≤ n + 1 - y := by omega
    have hP2xy := P2_le_sum hx1 hxn hy1 hyn
    have hP2uy := P2_step (n := n) (u := u) (y := y)
    have hP2ux := P2_step (n := n) (u := u) (y := x)
    have hLx : L n x = 2 * (n + 1 - x) := rfl
    have hLy : L n y = 2 * (n + 1 - y) := rfl
    rw [hLx, hLy]
    split_ifs <;> nlinarith
  · by_cases hA6 : n + 1 - x = 6
    · apply hcore_suff
      have hLx : L n x = 12 := by unfold L; omega
      have hP2ux_val :
          P2 n u x - P2 n (u + 1) x =
            (if x ≤ u then 2 else 0) + (if u + x ≤ n then 2 else 0) := by
        unfold P2 pos; omega
      have hP2uy_val :
          P2 n u y - P2 n (u + 1) y =
            (if y ≤ u then 2 else 0) + (if u + y ≤ n then 2 else 0) := by
        unfold P2 pos; omega
      have hP2xy_val :
          P2 n x y = 2 * (n + 1 - x) + 2 * pos (n + 1 - x - y) := by
        unfold P2; rw [max_eq_left hyx]
      rw [hLx, hP2ux_val, hP2uy_val, hP2xy_val]
      by_cases h1 : x ≤ u <;> by_cases h2 : u + x ≤ n
      all_goals
        simp only [h1, h2, ite_true, ite_false]
        by_cases hxy : x = y
        · rw [if_pos hxy]; unfold L pos; omega
        · rw [if_neg hxy]; unfold L pos; omega
    · by_cases hB7 : 7 ≤ n + 1 - y
      · apply hcore_suff
        set A : ℕ := (n + 1 - x).toNat with hA_def
        have hA_lo : 1 ≤ A := by omega
        have hA_hi : A ≤ 5 := by omega
        have hx_eq : x = n + 1 - (A : ℤ) := by omega
        have hLx : L n x = 2 * (A : ℤ) := by unfold L; omega
        have hxy : x ≠ y := by omega
        have hP2ux_val :
            P2 n u x - P2 n (u + 1) x =
              (if x ≤ u then 2 else 0) + (if u + x ≤ n then 2 else 0) := by
          unfold P2 pos; omega
        have hP2uy_val :
            P2 n u y - P2 n (u + 1) y =
              (if y ≤ u then 2 else 0) + (if u + y ≤ n then 2 else 0) := by
          unfold P2 pos; omega
        have hP2xy_val :
            P2 n x y = 2 * (n + 1 - x) + 2 * pos (n + 1 - x - y) := by
          unfold P2; rw [max_eq_left hyx]
        rw [hLx, hP2ux_val, hP2uy_val, hP2xy_val, if_neg hxy]
        by_cases h1 : x ≤ u <;> by_cases h2 : u + x ≤ n
        all_goals
          simp only [h1, h2, ite_true, ite_false]
          interval_cases A
          all_goals
            unfold L pos; omega
      · by_cases hmid : 5 ≤ u ∧ 6 ≤ n + 1 - u
        · apply hcore_suff
          have hd0 : P2 n u x - P2 n (u + 1) x = 0 := by unfold P2 pos; omega
          have hP2uy_val :
              P2 n u y - P2 n (u + 1) y =
                (if y ≤ u then 2 else 0) + (if u + y ≤ n then 2 else 0) := by
            unfold P2 pos; omega
          have hP2xy_val :
              P2 n x y = 2 * (n + 1 - x) + 2 * pos (n + 1 - x - y) := by
            unfold P2; rw [max_eq_left hyx]
          set A : ℕ := (n + 1 - x).toNat with hA_def
          have hA_lo : 1 ≤ A := by omega
          have hA_hi : A ≤ 5 := by omega
          have hx_eq : x = n + 1 - (A : ℤ) := by omega
          have hLx : L n x = 2 * (A : ℤ) := by unfold L; omega
          rw [hLx, hd0, hP2uy_val, hP2xy_val]
          by_cases hxy : x = y
          · rw [if_pos hxy]
            interval_cases A
            all_goals
              unfold L pos; omega
          · rw [if_neg hxy]
            interval_cases A
            all_goals
              unfold L pos; omega
        · exact Nsym_step_xy_boundary hu1 hun hx1 hxn hy1 hyn hyx hxu hxv hyu hyv
            (by omega) (by omega) hmid

private lemma Nsym_step_xy {n u x y : ℤ}
    (hu1 : 1 ≤ u) (hun : u + 1 ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hxu : x ≠ u) (hxv : x ≠ u + 1) (hyu : y ≠ u) (hyv : y ≠ u + 1) :
    Nsym n (u + 1) x y ≤ Nsym n u x y := by
  rcases le_total y x with hyx | hxy
  · exact Nsym_step_xy_ordered hu1 hun hx1 hxn hy1 hyn hyx hxu hxv hyu hyv
  · rw [Nsym_comm23 n (u + 1) x y, Nsym_comm23 n u x y]
    exact Nsym_step_xy_ordered hu1 hun hy1 hyn hx1 hxn hxy hyu hyv hxu hxv

private lemma Nsym_step_uux {n u x : ℤ}
    (hu1 : 1 ≤ u) (hun : u + 1 ≤ n)
    (hx1 : 1 ≤ x) (hxn : x ≤ n)
    (hxu : x ≠ u) (hxv : x ≠ u + 1) :
    Nsym n (u + 1) (u + 1) x ≤ Nsym n u u x := by
  have hdiff :
      Nsym n u u x - Nsym n (u + 1) (u + 1) x =
      4 * (2 * (n + 1 - u) - 1) * L n x
      - 8 * P2 n u x
      - 4 * L n (u + 1) * (P2 n u x - P2 n (u + 1) x)
      - 2 * L n x * (P2 n u u - P2 n (u + 1) (u + 1))
      + 4 * (P3 n u u x - P3 n (u + 1) (u + 1) x)
      + 4 * (Q0 n u x u - Q0 n (u + 1) x (u + 1))
      + 2 * (Q0 n u u x - Q0 n (u + 1) (u + 1) x)
      + 2 * L n x
      - 4 * (P2 n u x - P2 n (u + 1) x) := by
    unfold Nsym L
    have h1 : ¬ u = x := Ne.symm hxu
    have h2 : ¬ u + 1 = x := Ne.symm hxv
    simp only [ite_true, h1, h2, ite_false, and_false]
    rw [Q0_comm12 n u x u, Q0_comm12 n (u + 1) x (u + 1)]
    ring
  have hcore_suff :
      8 ≤ 4 * (2 * (n + 1 - u) - 1) * L n x
          - 8 * P2 n u x
          - 4 * L n (u + 1) * (P2 n u x - P2 n (u + 1) x)
          - 2 * L n x * (P2 n u u - P2 n (u + 1) (u + 1))
          + 2 * L n x
          - 4 * (P2 n u x - P2 n (u + 1) x) →
      Nsym n (u + 1) (u + 1) x ≤ Nsym n u u x := by
    intro hcore
    have hP3 : P3 n (u + 1) (u + 1) x ≤ P3 n u u x :=
      (P3_mono2 (n := n) (a := u + 1) (u := u) (c := x)).trans
        (P3_mono1 (n := n) (u := u) (b := u) (c := x))
    have hQ1 : -2 ≤ Q0 n u x u - Q0 n (u + 1) x (u + 1) := by
      have ha := Q0_mono1 (n := n) (u := u) (b := x) (c := u)
      have hb := (Q0_step3 (n := n) (a := u + 1) (b := x) (u := u)).1
      omega
    have hQ2 : Q0 n (u + 1) (u + 1) x ≤ Q0 n u u x :=
      (Q0_mono2 (n := n) (a := u + 1) (u := u) (c := x)).trans
        (Q0_mono1 (n := n) (u := u) (b := u) (c := x))
    linarith
  by_cases hU : 7 ≤ n + 1 - u
  · by_cases hA : 6 ≤ n + 1 - x
    · apply hcore_suff
      have hP2ux_le := P2_le_right (n := n) (a := u) (b := x) hu1 (by omega) hx1 hxn
      have hP2ux_step := P2_step (n := n) (u := u) (y := x)
      have hP2uu_step := P2_diag_step (n := n) (u := u)
      have hLx : L n x = 2 * (n + 1 - x) := rfl
      have hLv : L n (u + 1) = 2 * (n - u) := by unfold L; ring
      rw [hLx, hLv]
      nlinarith
    · apply hcore_suff
      set A : ℕ := (n + 1 - x).toNat with hA_def
      have hA_lo : 1 ≤ A := by omega
      have hA_hi : A ≤ 5 := by omega
      have hx_eq : x = n + 1 - (A : ℤ) := by omega
      have hLx : L n x = 2 * (A : ℤ) := by unfold L; omega
      have hP2ux_val :
          P2 n u x - P2 n (u + 1) x =
            (if x ≤ u then 2 else 0) + (if u + x ≤ n then 2 else 0) := by
        unfold P2 pos; omega
      rw [hLx, hP2ux_val]
      by_cases h1 : x ≤ u <;> by_cases h2 : u + x ≤ n
      all_goals
        simp only [h1, h2, ite_true, ite_false]
        interval_cases A
        all_goals
          unfold L P2 pos; omega
  · by_cases hA : 6 ≤ n + 1 - x
    · apply hcore_suff
      set U : ℕ := (n + 1 - u).toNat with hU_def
      have hU_lo : 2 ≤ U := by omega
      have hU_hi : U ≤ 6 := by omega
      have hu_eq : u = n + 1 - (U : ℤ) := by omega
      have hLv : L n (u + 1) = 2 * ((U : ℤ) - 1) := by unfold L; omega
      have hU_sub : n + 1 - u = (U : ℤ) := by omega
      have hP2uu_val :
          P2 n u u - P2 n (u + 1) (u + 1) =
            2 + (if 2 * u ≤ n then 2 else 0) + (if 2 * u ≤ n - 1 then 2 else 0) := by
        unfold P2 pos; omega
      rw [hU_sub, hLv, hP2uu_val]
      by_cases h1 : 2 * u ≤ n <;> by_cases h2 : 2 * u ≤ n - 1
      all_goals
        simp only [h1, h2, ite_true, ite_false]
        interval_cases U
        all_goals
          unfold L P2 pos; omega
    · set U : ℕ := (n + 1 - u).toNat with hU_def
      set A : ℕ := (n + 1 - x).toNat with hA_def
      have hU_lo : 2 ≤ U := by omega
      have hU_hi : U ≤ 6 := by omega
      have hA_lo : 1 ≤ A := by omega
      have hA_hi : A ≤ 5 := by omega
      have hu_eq : u = n + 1 - (U : ℤ) := by omega
      have hx_eq : x = n + 1 - (A : ℤ) := by omega
      have hAU : A ≠ U := by omega
      have hAU1 : A ≠ U - 1 := by omega
      by_cases hn11 : 11 ≤ n
      · have hv_eq : u + 1 = n + 1 - ((U : ℤ) - 1) := by omega
        rw [hv_eq, hu_eq, hx_eq]
        rw [Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact Nnear_step_uux_dec ⟨U, by omega⟩ ⟨A, by omega⟩ hU_lo hA_lo hAU hAU1
      · set nn : ℕ := n.toNat with hnn_def
        have hnn : (nn : ℤ) = n := by omega
        have hnn_lt : nn < 11 := by omega
        have hU_nn : U ≤ nn := by omega
        have hA_nn : A ≤ nn := by omega
        rw [hu_eq, hx_eq, ← hnn]
        exact Nsym_step_uux_small_dec ⟨nn, hnn_lt⟩ ⟨U, by omega⟩ ⟨A, by omega⟩
          hU_lo hU_nn hA_lo hA_nn hAU hAU1

private lemma Nsym_step_uuu {n u : ℤ} (hu1 : 1 ≤ u) (hun : u + 1 ≤ n) :
    Nsym n (u + 1) (u + 1) (u + 1) ≤ Nsym n u u u := by
  have hdiff :
      Nsym n u u u - Nsym n (u + 1) (u + 1) (u + 1) =
      8 * (3 * (n + 1 - u) ^ 2 - 3 * (n + 1 - u) + 1)
      - 12 * P2 n u u
      - 6 * L n (u + 1) * (P2 n u u - P2 n (u + 1) (u + 1))
      + 4 * (P3 n u u u - P3 n (u + 1) (u + 1) (u + 1))
      + 6 * (Q0 n u u u - Q0 n (u + 1) (u + 1) (u + 1))
      + 12 * (2 * (n + 1 - u) - 1)
      - 12 * (P2 n u u - P2 n (u + 1) (u + 1))
      + 8 := by
    unfold Nsym L
    simp only [true_and, ite_true]
    ring
  by_cases hU : 6 ≤ n + 1 - u
  · suffices h : 0 ≤ Nsym n u u u - Nsym n (u + 1) (u + 1) (u + 1) by omega
    rw [hdiff]
    have hP2uu := P2_le_left (n := n) (a := u) (b := u) hu1 (by omega) hu1 (by omega)
    have hP2step := P2_diag_step (n := n) (u := u)
    have hP3 : P3 n (u + 1) (u + 1) (u + 1) ≤ P3 n u u u :=
      (P3_mono3 (n := n) (a := u + 1) (b := u + 1) (u := u)).trans
        ((P3_mono2 (n := n) (a := u + 1) (u := u) (c := u)).trans
          (P3_mono1 (n := n) (u := u) (b := u) (c := u)))
    have hQ : -2 ≤ Q0 n u u u - Q0 n (u + 1) (u + 1) (u + 1) := by
      have ha : Q0 n (u + 1) (u + 1) u ≤ Q0 n u u u :=
        (Q0_mono2 (n := n) (a := u + 1) (u := u) (c := u)).trans
          (Q0_mono1 (n := n) (u := u) (b := u) (c := u))
      have hb := (Q0_step3 (n := n) (a := u + 1) (b := u + 1) (u := u)).1
      omega
    have hLv : L n (u + 1) = 2 * (n - u) := by unfold L; ring
    rw [hLv]
    nlinarith
  · set U : ℕ := (n + 1 - u).toNat with hU_def
    have hU_lo : 2 ≤ U := by omega
    have hU_hi : U ≤ 5 := by omega
    have hu_eq : u = n + 1 - (U : ℤ) := by omega
    by_cases hn9 : 9 ≤ n
    · have hv_eq : u + 1 = n + 1 - ((U : ℤ) - 1) := by omega
      rw [hv_eq, hu_eq]
      rw [Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact Nnear_step_uuu_dec ⟨U, by omega⟩ hU_lo
    · set nn : ℕ := n.toNat with hnn_def
      have hnn : (nn : ℤ) = n := by omega
      have hnn_lt : nn < 9 := by omega
      have hU_nn : U ≤ nn := by omega
      rw [hu_eq, ← hnn]
      exact Nsym_step_uuu_small_dec ⟨nn, hnn_lt⟩ ⟨U, by omega⟩ hU_lo hU_nn

private lemma Nsym_step_uuv {n u : ℤ} (hu1 : 1 ≤ u) (hun : u + 1 ≤ n) :
    Nsym n (u + 1) (u + 1) u ≤ Nsym n u u (u + 1) := by
  have hdiff :
      Nsym n u u (u + 1) - Nsym n (u + 1) (u + 1) u =
      8 * (n + 1 - u) * (n - u)
      - 8 * P2 n u (u + 1)
      - 2 * L n (u + 1) * (P2 n u u - P2 n (u + 1) (u + 1))
      + 4 * P2 n (u + 1) (u + 1)
      + 4 * (P3 n u u (u + 1) - P3 n (u + 1) (u + 1) u)
      + 4 * (Q0 n u (u + 1) u - Q0 n (u + 1) u (u + 1))
      + 2 * (Q0 n u u (u + 1) - Q0 n (u + 1) (u + 1) u) := by
    unfold Nsym L
    have hne1 : ¬ u = u + 1 := by omega
    have hne2 : ¬ u + 1 = u := by omega
    simp only [hne1, hne2, ite_true, ite_false, and_false]
    rw [P2_comm n (u + 1) u]
    ring
  by_cases hU : 8 ≤ n + 1 - u
  · suffices h : 0 ≤ Nsym n u u (u + 1) - Nsym n (u + 1) (u + 1) u by omega
    rw [hdiff]
    have hP2uv := P2_le_right (n := n) (a := u) (b := u + 1) hu1 (by omega) (by omega) hun
    have hP2step := P2_diag_step (n := n) (u := u)
    have hP2vv := P2_nonneg (n := n) (a := u + 1) (b := u + 1) hun hun
    have hP3 : P3 n (u + 1) (u + 1) u ≤ P3 n u u (u + 1) := by
      rw [P3_comm23 n u u (u + 1), P3_comm12 n u (u + 1) u]
      exact P3_mono2 (n := n) (a := u + 1) (u := u) (c := u)
    have hQ1 : -2 ≤ Q0 n u (u + 1) u - Q0 n (u + 1) u (u + 1) := by
      rw [Q0_comm12 n (u + 1) u (u + 1)]
      exact (Q0_step3 (n := n) (a := u) (b := u + 1) (u := u)).1
    have hQ2 : -8 ≤ Q0 n u u (u + 1) - Q0 n (u + 1) (u + 1) u := by
      have ha : Q0 n (u + 1) (u + 1) (u + 1) ≤ Q0 n u u (u + 1) :=
        (Q0_mono2 (n := n) (a := u + 1) (u := u) (c := u + 1)).trans
          (Q0_mono1 (n := n) (u := u) (b := u) (c := u + 1))
      have hb := (Q0_step3 (n := n) (a := u + 1) (b := u + 1) (u := u)).2
      omega
    have hLv : L n (u + 1) = 2 * (n - u) := by unfold L; ring
    rw [hLv]
    nlinarith
  · set U : ℕ := (n + 1 - u).toNat with hU_def
    have hU_lo : 2 ≤ U := by omega
    have hU_hi : U ≤ 7 := by omega
    have hu_eq : u = n + 1 - (U : ℤ) := by omega
    by_cases hn13 : 13 ≤ n
    · have hv_eq : u + 1 = n + 1 - ((U : ℤ) - 1) := by omega
      rw [hv_eq, hu_eq]
      rw [Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
          Nsym_eq_Nnear (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact Nnear_step_uuv_dec ⟨U, by omega⟩ hU_lo
    · set nn : ℕ := n.toNat with hnn_def
      have hnn : (nn : ℤ) = n := by omega
      have hnn_lt : nn < 13 := by omega
      have hU_nn : U ≤ nn := by omega
      rw [hu_eq, ← hnn]
      exact Nsym_step_uuv_small_dec ⟨nn, hnn_lt⟩ ⟨U, by omega⟩ hU_lo hU_nn

/-! ### Part 2: Exact counting of non-attacking off-diagonal triples -/

private def Aset (n a : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun e => Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) = a

private def degNat (n a : ℕ) (r : Fin (n + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin (n + 1) => Int.natAbs ((r : ℤ) - (j : ℤ)) = a).card

private def Nnat (n a b c : ℕ) : ℕ :=
  (((Aset n a ×ˢ Aset n b) ×ˢ Aset n c).filter fun p =>
    p.1.1.1 ≠ p.1.2.1 ∧ p.1.1.1 ≠ p.2.1 ∧ p.1.2.1 ≠ p.2.1 ∧
    p.1.1.2 ≠ p.1.2.2 ∧ p.1.1.2 ≠ p.2.2 ∧ p.1.2.2 ≠ p.2.2).card

private lemma mem_Aset {n a : ℕ} {e : Fin (n + 1) × Fin (n + 1)} :
    e ∈ Aset n a ↔ Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) = a := by
  simp [Aset]

private lemma natAbs_sub_eq_iff {i j a : ℕ} (ha : 1 ≤ a) :
    Int.natAbs ((i : ℤ) - (j : ℤ)) = a ↔ i = j + a ∨ j = i + a := by
  omega

private lemma degNat_eq (n a : ℕ) (ha1 : 1 ≤ a) (r : Fin (n + 1)) :
    (degNat n a r : ℤ) = (if a ≤ r.val then 1 else 0) + (if r.val + a ≤ n then 1 else 0) := by
  unfold degNat
  let S1 := (Finset.univ : Finset (Fin (n + 1))).filter fun j => j.val + a = r.val
  let S2 := (Finset.univ : Finset (Fin (n + 1))).filter fun j => r.val + a = j.val
  have hunion :
      (Finset.univ.filter fun j : Fin (n + 1) => Int.natAbs ((r : ℤ) - (j : ℤ)) = a) = S1 ∪ S2 := by
    ext j
    simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [S1, S2, mem_filter, mem_univ, true_and] at hj1 hj2
    omega
  have hc1 : S1.card = if a ≤ r.val then 1 else 0 := by
    split_ifs with h
    · have hsing : S1 = {⟨r.val - a, by omega⟩} := by
        ext j; simp only [S1, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [hsing, card_singleton]
    · have hemp : S1 = ∅ := by
        ext j; simp only [S1, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hemp, card_empty]
  have hc2 : S2.card = if r.val + a ≤ n then 1 else 0 := by
    split_ifs with h
    · have hsing : S2 = {⟨r.val + a, by omega⟩} := by
        ext j; simp only [S2, mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
      rw [hsing, card_singleton]
    · have hemp : S2 = ∅ := by
        ext j; simp only [S2, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hemp, card_empty]
  rw [hunion, card_union_of_disjoint hdisj, hc1, hc2]
  split_ifs <;> norm_num

private lemma natAbs_sub_comm (x y : ℤ) : Int.natAbs (x - y) = Int.natAbs (y - x) := by
  omega

private lemma degNat_col_eq (n a : ℕ) (c : Fin (n + 1)) :
    ((Finset.univ.filter fun i : Fin (n + 1) => Int.natAbs ((i : ℤ) - (c : ℤ)) = a).card) =
      degNat n a c := by
  unfold degNat
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [natAbs_sub_comm]

private lemma card_fin_Icc_int (n : ℕ) (lo hi : ℤ) (hlo : 0 ≤ lo) (hhi : hi ≤ n) :
    ((Finset.univ.filter (fun r : Fin (n + 1) => lo ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ hi)).card : ℤ) =
      pos (hi - lo + 1) := by
  by_cases hle : lo ≤ hi
  · have hbij :
        (Finset.univ.filter (fun r : Fin (n + 1) => lo ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ hi)).card =
        (Finset.Icc lo.toNat hi.toNat).card := by
      apply Finset.card_bij (fun r _ => r.val)
      · intro r hr
        simp only [mem_filter, mem_univ, true_and] at hr
        rw [mem_Icc]
        omega
      · intro r1 _ r2 _ heq
        exact Fin.ext heq
      · intro m hm
        rw [mem_Icc] at hm
        refine ⟨⟨m, by omega⟩, ?_, rfl⟩
        simp only [mem_filter, mem_univ, true_and]
        omega
    rw [hbij, Nat.card_Icc]
    unfold pos
    omega
  · have hemp :
        (Finset.univ.filter (fun r : Fin (n + 1) => lo ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ hi)) = ∅ := by
      ext r
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      omega
    rw [hemp, card_empty]
    unfold pos
    omega

private lemma card_fin_Icc_int_any (n : ℕ) (lo hi : ℤ) :
    ((Finset.univ.filter (fun r : Fin (n + 1) => lo ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ hi)).card : ℤ) =
      pos (min (n : ℤ) hi - max 0 lo + 1) := by
  have heq :
      (Finset.univ.filter (fun r : Fin (n + 1) => lo ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ hi)) =
      (Finset.univ.filter (fun r : Fin (n + 1) =>
        max 0 lo ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min (n : ℤ) hi)) := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
    have := r.isLt
    omega
  rw [heq]
  exact card_fin_Icc_int n (max 0 lo) (min (n : ℤ) hi) (le_max_left _ _) (min_le_left _ _)

private lemma sum_degNat (n a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) :
    ∑ r : Fin (n + 1), (degNat n a r : ℤ) = L n a := by
  simp_rw [degNat_eq n a ha1, Finset.sum_add_distrib, Finset.sum_boole]
  have h1 :
      ((Finset.univ.filter fun r : Fin (n + 1) => a ≤ r.val).card : ℤ) =
      ((Finset.univ.filter fun r : Fin (n + 1) => (a : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ)).card : ℤ) := by
    congr 2; ext r; simp only [mem_filter, mem_univ, true_and]; have := r.isLt; omega
  have h2 :
      ((Finset.univ.filter fun r : Fin (n + 1) => r.val + a ≤ n).card : ℤ) =
      ((Finset.univ.filter fun r : Fin (n + 1) => (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (a : ℤ)).card : ℤ) := by
    congr 2; ext r; simp only [mem_filter, mem_univ, true_and]; omega
  rw [h1, h2, card_fin_Icc_int_any, card_fin_Icc_int_any]
  unfold L pos
  omega

private lemma card_Aset_eq (n a : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) :
    ((Aset n a).card : ℤ) = L n a := by
  have hfib : (Aset n a).card = ∑ r : Fin (n + 1), degNat n a r := by
    unfold Aset degNat
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun e _ => ⟨e.1, e.2⟩)
    · intro e he
      simp only [mem_filter, mem_univ, true_and, mem_sigma] at he ⊢
      exact he
    · intro e1 _ e2 _ h
      cases e1; cases e2; cases h; rfl
    · intro p hp
      simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
      exact ⟨(p.1, p.2), by simp [hp], rfl⟩
  rw [hfib, Nat.cast_sum]
  exact sum_degNat n a ha1 han

private lemma sum_degNat_mul (n a b : ℕ) (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n b r : ℤ) = P2 n a b := by
  have hterm : ∀ r : Fin (n + 1),
      (degNat n a r : ℤ) * (degNat n b r : ℤ) =
        (if (max (a : ℤ) (b : ℤ)) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) then 1 else 0) +
        (if (a : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (b : ℤ) then 1 else 0) +
        (if (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (a : ℤ) then 1 else 0) +
        (if (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (b : ℤ)) then 1 else 0) := by
    intro r
    rw [degNat_eq n a ha1 r, degNat_eq n b hb1 r]
    have hr := r.isLt
    have h1 : (if a ≤ r.val then (1 : ℤ) else 0) * (if b ≤ r.val then 1 else 0) =
        if max (a : ℤ) (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) then 1 else 0 := by
      by_cases hA : a ≤ r.val <;> by_cases hB : b ≤ r.val <;>
        simp only [hA, hB, ite_true, ite_false] <;> split_ifs <;> omega
    have h2 : (if a ≤ r.val then (1 : ℤ) else 0) * (if r.val + b ≤ n then 1 else 0) =
        if (a : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (b : ℤ) then 1 else 0 := by
      by_cases hA : a ≤ r.val <;> by_cases hB : r.val + b ≤ n <;>
        simp only [hA, hB, ite_true, ite_false] <;> split_ifs <;> omega
    have h3 : (if r.val + a ≤ n then (1 : ℤ) else 0) * (if b ≤ r.val then 1 else 0) =
        if (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (a : ℤ) then 1 else 0 := by
      by_cases hA : r.val + a ≤ n <;> by_cases hB : b ≤ r.val <;>
        simp only [hA, hB, ite_true, ite_false] <;> split_ifs <;> omega
    have h4 : (if r.val + a ≤ n then (1 : ℤ) else 0) * (if r.val + b ≤ n then 1 else 0) =
        if (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (b : ℤ)) then 1 else 0 := by
      by_cases hA : r.val + a ≤ n <;> by_cases hB : r.val + b ≤ n <;>
        simp only [hA, hB, ite_true, ite_false] <;> split_ifs <;> omega
    linarith
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, card_fin_Icc_int_any]
  have t1 : pos (min (n : ℤ) (n : ℤ) - max 0 (max (a : ℤ) (b : ℤ)) + 1) =
      (n : ℤ) + 1 - max (a : ℤ) (b : ℤ) := by unfold pos; omega
  have t2 : pos (min (n : ℤ) ((n : ℤ) - (b : ℤ)) - max 0 (a : ℤ) + 1) =
      pos ((n : ℤ) + 1 - (a : ℤ) - (b : ℤ)) := by unfold pos; omega
  have t3 : pos (min (n : ℤ) ((n : ℤ) - (a : ℤ)) - max 0 (b : ℤ) + 1) =
      pos ((n : ℤ) + 1 - (a : ℤ) - (b : ℤ)) := by unfold pos; omega
  have t4 : pos (min (n : ℤ) (min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (b : ℤ))) - max 0 0 + 1) =
      (n : ℤ) + 1 - max (a : ℤ) (b : ℤ) := by unfold pos; omega
  unfold P2
  linarith

private lemma sum_degNat_mul3 (n a b c : ℕ)
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    ∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n b r : ℤ) * (degNat n c r : ℤ) = P3 n a b c := by
  have hterm : ∀ r : Fin (n + 1),
      (degNat n a r : ℤ) * (degNat n b r : ℤ) * (degNat n c r : ℤ) =
        (if max (a : ℤ) (max (b : ℤ) (c : ℤ)) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) then 1 else 0) +
        (if max (a : ℤ) (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (c : ℤ) then 1 else 0) +
        (if max (a : ℤ) (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (b : ℤ) then 1 else 0) +
        (if (a : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (b : ℤ)) ((n : ℤ) - (c : ℤ)) then 1 else 0) +
        (if max (b : ℤ) (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (a : ℤ) then 1 else 0) +
        (if (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (c : ℤ)) then 1 else 0) +
        (if (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (b : ℤ)) then 1 else 0) +
        (if (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) (min ((n : ℤ) - (b : ℤ)) ((n : ℤ) - (c : ℤ))) then 1 else 0) := by
    intro r
    rw [degNat_eq n a ha1 r, degNat_eq n b hb1 r, degNat_eq n c hc1 r]
    have hr := r.isLt
    let a1 : ℤ := if a ≤ r.val then 1 else 0
    let a2 : ℤ := if r.val + a ≤ n then 1 else 0
    let b1 : ℤ := if b ≤ r.val then 1 else 0
    let b2 : ℤ := if r.val + b ≤ n then 1 else 0
    let c1 : ℤ := if c ≤ r.val then 1 else 0
    let c2 : ℤ := if r.val + c ≤ n then 1 else 0
    have hexp : (a1 + a2) * (b1 + b2) * (c1 + c2) =
        a1 * b1 * c1 + a1 * b1 * c2 + a1 * b2 * c1 + a1 * b2 * c2 +
        a2 * b1 * c1 + a2 * b1 * c2 + a2 * b2 * c1 + a2 * b2 * c2 := by ring
    have h1 : a1 * b1 * c1 =
        if max (a : ℤ) (max (b : ℤ) (c : ℤ)) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) then 1 else 0 := by
      dsimp [a1, b1, c1]
      by_cases p : a ≤ r.val <;> by_cases q : b ≤ r.val <;> by_cases s : c ≤ r.val <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h2 : a1 * b1 * c2 =
        if max (a : ℤ) (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (c : ℤ) then 1 else 0 := by
      dsimp [a1, b1, c2]
      by_cases p : a ≤ r.val <;> by_cases q : b ≤ r.val <;> by_cases s : r.val + c ≤ n <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h3 : a1 * b2 * c1 =
        if max (a : ℤ) (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (b : ℤ) then 1 else 0 := by
      dsimp [a1, b2, c1]
      by_cases p : a ≤ r.val <;> by_cases q : r.val + b ≤ n <;> by_cases s : c ≤ r.val <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h4 : a1 * b2 * c2 =
        if (a : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (b : ℤ)) ((n : ℤ) - (c : ℤ)) then 1 else 0 := by
      dsimp [a1, b2, c2]
      by_cases p : a ≤ r.val <;> by_cases q : r.val + b ≤ n <;> by_cases s : r.val + c ≤ n <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h5 : a2 * b1 * c1 =
        if max (b : ℤ) (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (a : ℤ) then 1 else 0 := by
      dsimp [a2, b1, c1]
      by_cases p : r.val + a ≤ n <;> by_cases q : b ≤ r.val <;> by_cases s : c ≤ r.val <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h6 : a2 * b1 * c2 =
        if (b : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (c : ℤ)) then 1 else 0 := by
      dsimp [a2, b1, c2]
      by_cases p : r.val + a ≤ n <;> by_cases q : b ≤ r.val <;> by_cases s : r.val + c ≤ n <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h7 : a2 * b2 * c1 =
        if (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (b : ℤ)) then 1 else 0 := by
      dsimp [a2, b2, c1]
      by_cases p : r.val + a ≤ n <;> by_cases q : r.val + b ≤ n <;> by_cases s : c ≤ r.val <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    have h8 : a2 * b2 * c2 =
        if (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (a : ℤ)) (min ((n : ℤ) - (b : ℤ)) ((n : ℤ) - (c : ℤ))) then 1 else 0 := by
      dsimp [a2, b2, c2]
      by_cases p : r.val + a ≤ n <;> by_cases q : r.val + b ≤ n <;> by_cases s : r.val + c ≤ n <;>
        simp only [p, q, s, ite_true, ite_false] <;> split_ifs <;> omega
    change (a1 + a2) * (b1 + b2) * (c1 + c2) = _
    rw [hexp, h1, h2, h3, h4, h5, h6, h7, h8]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, card_fin_Icc_int_any]
  have t1 : pos (min (n : ℤ) (n : ℤ) - max 0 (max (a : ℤ) (max (b : ℤ) (c : ℤ))) + 1) =
      (n : ℤ) + 1 - max (a : ℤ) (max (b : ℤ) (c : ℤ)) := by unfold pos; omega
  have t2 : pos (min (n : ℤ) ((n : ℤ) - (c : ℤ)) - max 0 (max (a : ℤ) (b : ℤ)) + 1) =
      pos ((n : ℤ) + 1 - max (a : ℤ) (b : ℤ) - (c : ℤ)) := by unfold pos; omega
  have t3 : pos (min (n : ℤ) ((n : ℤ) - (b : ℤ)) - max 0 (max (a : ℤ) (c : ℤ)) + 1) =
      pos ((n : ℤ) + 1 - max (a : ℤ) (c : ℤ) - (b : ℤ)) := by unfold pos; omega
  have t4 : pos (min (n : ℤ) (min ((n : ℤ) - (b : ℤ)) ((n : ℤ) - (c : ℤ))) - max 0 (a : ℤ) + 1) =
      pos ((n : ℤ) + 1 - max (b : ℤ) (c : ℤ) - (a : ℤ)) := by unfold pos; omega
  have t5 : pos (min (n : ℤ) ((n : ℤ) - (a : ℤ)) - max 0 (max (b : ℤ) (c : ℤ)) + 1) =
      pos ((n : ℤ) + 1 - max (b : ℤ) (c : ℤ) - (a : ℤ)) := by unfold pos; omega
  have t6 : pos (min (n : ℤ) (min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (c : ℤ))) - max 0 (b : ℤ) + 1) =
      pos ((n : ℤ) + 1 - max (a : ℤ) (c : ℤ) - (b : ℤ)) := by unfold pos; omega
  have t7 : pos (min (n : ℤ) (min ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (b : ℤ))) - max 0 (c : ℤ) + 1) =
      pos ((n : ℤ) + 1 - max (a : ℤ) (b : ℤ) - (c : ℤ)) := by unfold pos; omega
  have t8 : pos (min (n : ℤ) (min ((n : ℤ) - (a : ℤ)) (min ((n : ℤ) - (b : ℤ)) ((n : ℤ) - (c : ℤ)))) - max 0 0 + 1) =
      (n : ℤ) + 1 - max (a : ℤ) (max (b : ℤ) (c : ℤ)) := by unfold pos; omega
  unfold P3
  linarith

private lemma sum_Aset_deg_mul (n a b c : ℕ)
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    ∑ e ∈ Aset n c, (degNat n a e.1 : ℤ) * (degNat n b e.2 : ℤ) = Q0 n a b c := by
  let U := (Aset n c).filter fun e => e.1.val + c = e.2.val
  let D := (Aset n c).filter fun e => e.2.val + c = e.1.val
  have hsplit : Aset n c = U ∪ D := by
    ext e
    simp only [U, D, mem_union, mem_filter, mem_Aset]
    omega
  have hdisj : Disjoint U D := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [U, D, mem_filter] at he1 he2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hU :
      ∑ e ∈ U, (degNat n a e.1 : ℤ) * (degNat n b e.2 : ℤ) =
      ∑ r : Fin (n + 1),
        if h : r.val + c ≤ n then
          (degNat n a r : ℤ) * (degNat n b ⟨r.val + c, by omega⟩ : ℤ)
        else 0 := by
    have hfilt :
        (∑ r : Fin (n + 1),
          if h : r.val + c ≤ n then
            (degNat n a r : ℤ) * (degNat n b ⟨r.val + c, by omega⟩ : ℤ)
          else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val + c ≤ n),
          if h : r.val + c ≤ n then
            (degNat n a r : ℤ) * (degNat n b ⟨r.val + c, by omega⟩ : ℤ)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : r.val + c ≤ n <;> simp [h]
    rw [hfilt]
    symm
    apply Finset.sum_bij (fun r hr => (r, ⟨r.val + c, by
      simp only [mem_filter, mem_univ, true_and] at hr; omega⟩))
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      simp only [U, mem_filter, mem_Aset]
      constructor
      · dsimp; omega
      · dsimp
    · intro r1 _ r2 _ h
      exact congrArg Prod.fst h
    · intro e he
      simp only [U, mem_filter, mem_Aset] at he
      refine ⟨e.1, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]; have := e.2.isLt; omega
      · ext; · rfl
        · exact he.2
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      rw [dif_pos hr]
  have hD :
      ∑ e ∈ D, (degNat n a e.1 : ℤ) * (degNat n b e.2 : ℤ) =
      ∑ r : Fin (n + 1),
        if h : r.val + c ≤ n then
          (degNat n b r : ℤ) * (degNat n a ⟨r.val + c, by omega⟩ : ℤ)
        else 0 := by
    have hfilt :
        (∑ r : Fin (n + 1),
          if h : r.val + c ≤ n then
            (degNat n b r : ℤ) * (degNat n a ⟨r.val + c, by omega⟩ : ℤ)
          else 0) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n + 1) => r.val + c ≤ n),
          if h : r.val + c ≤ n then
            (degNat n b r : ℤ) * (degNat n a ⟨r.val + c, by omega⟩ : ℤ)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : r.val + c ≤ n <;> simp [h]
    rw [hfilt]
    symm
    apply Finset.sum_bij (fun r hr => (⟨r.val + c, by
      simp only [mem_filter, mem_univ, true_and] at hr; omega⟩, r))
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      simp only [D, mem_filter, mem_Aset]
      constructor
      · dsimp; omega
      · dsimp
    · intro r1 _ r2 _ h
      exact congrArg Prod.snd h
    · intro e he
      simp only [D, mem_filter, mem_Aset] at he
      refine ⟨e.2, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]; have := e.1.isLt; omega
      · ext; · exact he.2
        · rfl
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr
      rw [dif_pos hr]
      ring
  have heval : ∀ (x y : ℕ), 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n →
      (∑ r : Fin (n + 1),
        if h : r.val + c ≤ n then
          (degNat n x r : ℤ) * (degNat n y ⟨r.val + c, by omega⟩ : ℤ)
        else 0) =
      pos ((n : ℤ) + 1 - max ((x : ℤ) + (c : ℤ)) (y : ℤ)) +
      pos ((n : ℤ) + 1 - max (x : ℤ) ((y : ℤ) + (c : ℤ))) +
      pos ((n : ℤ) + 1 - (x : ℤ) - (y : ℤ) - (c : ℤ)) +
      pos ((n : ℤ) + 1 + (c : ℤ) - max (x : ℤ) (c : ℤ) - max (y : ℤ) (c : ℤ)) := by
    intro x y hx1 hxn hy1 hyn
    have hterm : ∀ r : Fin (n + 1),
        (if h : r.val + c ≤ n then
          (degNat n x r : ℤ) * (degNat n y ⟨r.val + c, by omega⟩ : ℤ)
        else 0) =
        (if max (x : ℤ) ((y : ℤ) - (c : ℤ)) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (c : ℤ) then 1 else 0) +
        (if (x : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (y : ℤ) - (c : ℤ) then 1 else 0) +
        (if (y : ℤ) - (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (c : ℤ)) then 1 else 0) +
        (if (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (y : ℤ) - (c : ℤ)) then 1 else 0) := by
      intro r
      by_cases hrc : r.val + c ≤ n
      · rw [dif_pos hrc, degNat_eq n x hx1 r, degNat_eq n y hy1 ⟨r.val + c, by omega⟩]
        dsimp only
        have h1 : (if x ≤ r.val then (1 : ℤ) else 0) * (if y ≤ r.val + c then 1 else 0) =
            if max (x : ℤ) ((y : ℤ) - (c : ℤ)) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (c : ℤ) then 1 else 0 := by
          by_cases p : x ≤ r.val <;> by_cases q : y ≤ r.val + c <;>
            simp only [p, q, ite_true, ite_false] <;> split_ifs <;> omega
        have h2 : (if x ≤ r.val then (1 : ℤ) else 0) * (if r.val + c + y ≤ n then 1 else 0) =
            if (x : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (y : ℤ) - (c : ℤ) then 1 else 0 := by
          by_cases p : x ≤ r.val <;> by_cases q : r.val + c + y ≤ n <;>
            simp only [p, q, ite_true, ite_false] <;> split_ifs <;> omega
        have h3 : (if r.val + x ≤ n then (1 : ℤ) else 0) * (if y ≤ r.val + c then 1 else 0) =
            if (y : ℤ) - (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (c : ℤ)) then 1 else 0 := by
          by_cases p : r.val + x ≤ n <;> by_cases q : y ≤ r.val + c <;>
            simp only [p, q, ite_true, ite_false] <;> split_ifs <;> omega
        have h4 : (if r.val + x ≤ n then (1 : ℤ) else 0) * (if r.val + c + y ≤ n then 1 else 0) =
            if (0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (y : ℤ) - (c : ℤ)) then 1 else 0 := by
          by_cases p : r.val + x ≤ n <;> by_cases q : r.val + c + y ≤ n <;>
            simp only [p, q, ite_true, ite_false] <;> split_ifs <;> omega
        linarith
      · rw [dif_neg hrc]
        have f1 : ¬ (max (x : ℤ) ((y : ℤ) - (c : ℤ)) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (c : ℤ)) := by omega
        have f2 : ¬ ((x : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ (n : ℤ) - (y : ℤ) - (c : ℤ)) := by omega
        have f3 : ¬ ((y : ℤ) - (c : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (c : ℤ))) := by omega
        have f4 : ¬ ((0 : ℤ) ≤ (r.val : ℤ) ∧ (r.val : ℤ) ≤ min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (y : ℤ) - (c : ℤ))) := by omega
        simp only [f1, f2, f3, f4, ite_false]
        norm_num
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, card_fin_Icc_int_any]
    have t1 : pos (min (n : ℤ) ((n : ℤ) - (c : ℤ)) - max 0 (max (x : ℤ) ((y : ℤ) - (c : ℤ))) + 1) =
        pos ((n : ℤ) + 1 - max ((x : ℤ) + (c : ℤ)) (y : ℤ)) := by unfold pos; omega
    have t2 : pos (min (n : ℤ) ((n : ℤ) - (y : ℤ) - (c : ℤ)) - max 0 (x : ℤ) + 1) =
        pos ((n : ℤ) + 1 - (x : ℤ) - (y : ℤ) - (c : ℤ)) := by unfold pos; omega
    have t3 : pos (min (n : ℤ) (min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (c : ℤ))) - max 0 ((y : ℤ) - (c : ℤ)) + 1) =
        pos ((n : ℤ) + 1 + (c : ℤ) - max (x : ℤ) (c : ℤ) - max (y : ℤ) (c : ℤ)) := by unfold pos; omega
    have t4 : pos (min (n : ℤ) (min ((n : ℤ) - (x : ℤ)) ((n : ℤ) - (y : ℤ) - (c : ℤ))) - max 0 0 + 1) =
        pos ((n : ℤ) + 1 - max (x : ℤ) ((y : ℤ) + (c : ℤ))) := by unfold pos; omega
    linarith
  rw [hU, hD, heval a b ha1 han hb1 hbn, heval b a hb1 hbn ha1 han]
  unfold Q0
  have h1 : max ((b : ℤ) + (c : ℤ)) (a : ℤ) = max (a : ℤ) ((b : ℤ) + (c : ℤ)) := max_comm _ _
  have h2 : max (b : ℤ) ((a : ℤ) + (c : ℤ)) = max ((a : ℤ) + (c : ℤ)) (b : ℤ) := max_comm _ _
  have h3 : (n : ℤ) + 1 - (b : ℤ) - (a : ℤ) - (c : ℤ) = (n : ℤ) + 1 - (a : ℤ) - (b : ℤ) - (c : ℤ) := by ring
  have h4 : (n : ℤ) + 1 + (c : ℤ) - max (b : ℤ) (c : ℤ) - max (a : ℤ) (c : ℤ) =
      (n : ℤ) + 1 + (c : ℤ) - max (a : ℤ) (c : ℤ) - max (b : ℤ) (c : ℤ) := by ring
  rw [h1, h2, h3, h4]
  ring

private lemma Nnat_eq_Nsym (n a b c : ℕ)
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) (hc1 : 1 ≤ c) (hcn : c ≤ n) :
    (Nnat n a b c : ℤ) = Nsym n a b c := by
  unfold Nnat
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp only [Nat.cast_one]
  rw [Finset.sum_product, Finset.sum_product]
  -- Step 1: evaluate inner sum over e3 ∈ Aset n c for each non-attacking (e1, e2)
  have hinner : ∀ e1 ∈ Aset n a, ∀ e2 ∈ Aset n b,
      (∑ e3 ∈ Aset n c,
        if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
           e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
        then (1 : ℤ) else 0) =
      if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
        L n c - (degNat n c e1.1 : ℤ) - (degNat n c e2.1 : ℤ) -
        (degNat n c e1.2 : ℤ) - (degNat n c e2.2 : ℤ) +
        (if a = c then 1 else 0) + (if b = c then 1 else 0) +
        (if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then 1 else 0) +
        (if Int.natAbs ((e2.1 : ℤ) - (e1.2 : ℤ)) = c then 1 else 0)
      else 0 := by
    intro e1 he1 e2 he2
    rw [mem_Aset] at he1 he2
    by_cases h12 : e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2
    · rw [if_pos h12]
      have hpt : ∀ e3 ∈ Aset n c,
          (if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
              e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
           then (1 : ℤ) else 0) =
          1 - (if e3.1 = e1.1 then 1 else 0) - (if e3.1 = e2.1 then 1 else 0)
            - (if e3.2 = e1.2 then 1 else 0) - (if e3.2 = e2.2 then 1 else 0)
            + (if e3.1 = e1.1 ∧ e3.2 = e1.2 then 1 else 0)
            + (if e3.1 = e2.1 ∧ e3.2 = e2.2 then 1 else 0)
            + (if e3.1 = e1.1 ∧ e3.2 = e2.2 then 1 else 0)
            + (if e3.1 = e2.1 ∧ e3.2 = e1.2 then 1 else 0) := by
        intro e3 _
        rcases h12 with ⟨hr, hc⟩
        have hiff : (e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
            e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2) ↔
            (e3.1 ≠ e1.1 ∧ e3.1 ≠ e2.1 ∧ e3.2 ≠ e1.2 ∧ e3.2 ≠ e2.2) := by
          constructor
          · rintro ⟨_, a1, a2, _, a3, a4⟩; exact ⟨a1.symm, a2.symm, a3.symm, a4.symm⟩
          · rintro ⟨a1, a2, a3, a4⟩; exact ⟨hr, a1.symm, a2.symm, hc, a3.symm, a4.symm⟩
        rw [if_congr hiff rfl rfl]
        by_cases h1 : e3.1 = e1.1 <;> by_cases h2 : e3.1 = e2.1 <;>
          by_cases h3 : e3.2 = e1.2 <;> by_cases h4 : e3.2 = e2.2 <;>
          simp_all
      rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.sum_boole]
      have hcard := card_Aset_eq n c hc1 hcn
      have hrow : ∀ r : Fin (n + 1),
          (((Aset n c).filter fun e3 => e3.1 = r).card : ℤ) = (degNat n c r : ℤ) := by
        intro r; congr 1; unfold Aset degNat
        apply Finset.card_bij (fun e _ => e.2)
        · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; rw [← he.2]; exact he.1
        · intro x hx y hy h
          simp only [mem_filter] at hx hy
          exact Prod.ext (hx.2.trans hy.2.symm) h
        · intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨(r, j), by simp [hj], rfl⟩
      have hcol : ∀ r : Fin (n + 1),
          (((Aset n c).filter fun e3 => e3.2 = r).card : ℤ) = (degNat n c r : ℤ) := by
        intro r; rw [← degNat_col_eq n c r]; congr 1; unfold Aset
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; rw [← he.2]; exact he.1
        · intro x hx y hy h
          simp only [mem_filter] at hx hy
          exact Prod.ext h (hx.2.trans hy.2.symm)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          exact ⟨(i, r), by simp [hi], rfl⟩
      have hcell : ∀ (r s : Fin (n + 1)),
          (((Aset n c).filter fun e3 => e3.1 = r ∧ e3.2 = s).card : ℤ) =
          if Int.natAbs ((r : ℤ) - (s : ℤ)) = c then 1 else 0 := by
        intro r s
        split_ifs with h
        · have hsing : (Aset n c).filter (fun e3 => e3.1 = r ∧ e3.2 = s) = {(r, s)} := by
            ext e; simp only [mem_filter, mem_Aset, mem_singleton, Prod.ext_iff]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨rfl, rfl⟩; exact ⟨h, rfl, rfl⟩
          rw [hsing, card_singleton]; norm_num
        · have hemp : (Aset n c).filter (fun e3 => e3.1 = r ∧ e3.2 = s) = ∅ := by
            ext e; simp only [mem_filter, mem_Aset, notMem_empty, iff_false]
            rintro ⟨he, rfl, rfl⟩; exact h he
          rw [hemp, card_empty]; norm_num
      rw [hcard, hrow e1.1, hrow e2.1, hcol e1.2, hcol e2.2,
        hcell e1.1 e1.2, hcell e2.1 e2.2, hcell e1.1 e2.2, hcell e2.1 e1.2, he1, he2]
    · rw [if_neg h12]
      apply Finset.sum_eq_zero
      intro e3 _
      have hnot : ¬ (e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
          e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2) := by tauto
      rw [if_neg hnot]
  calc
    ∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b, ∑ e3 ∈ Aset n c,
        (if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
            e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
         then (1 : ℤ) else 0)
      = ∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
          if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
            L n c - (degNat n c e1.1 : ℤ) - (degNat n c e2.1 : ℤ) -
            (degNat n c e1.2 : ℤ) - (degNat n c e2.2 : ℤ) +
            (if a = c then 1 else 0) + (if b = c then 1 else 0) +
            (if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then 1 else 0) +
            (if Int.natAbs ((e2.1 : ℤ) - (e1.2 : ℤ)) = c then 1 else 0)
          else 0 :=
        Finset.sum_congr rfl fun e1 he1 => Finset.sum_congr rfl fun e2 he2 => hinner e1 he1 e2 he2
    _ = Nsym n a b c := by
      -- Reusable 1-step inclusion-exclusion helper over Aset n a × Aset n b for any function f e1 e2
      have hsum_Aset_fst : ∀ (d : ℕ) (g : Fin (n + 1) → ℤ),
          ∑ e ∈ Aset n d, g e.1 = ∑ r : Fin (n + 1), (degNat n d r : ℤ) * g r := by
        intro d g
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Aset n d) (t := Finset.univ)
          (g := Prod.fst) (f := fun e => g e.1) (fun _ _ => mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hconst : ∀ e ∈ (Aset n d).filter (fun e => e.1 = r), g e.1 = g r := by
          intro e he; rw [(mem_filter.mp he).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 2; unfold Aset degNat
        apply Finset.card_bij (fun e _ => e.2)
        · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; rw [← he.2]; exact he.1
        · intro x hx y hy h; simp only [mem_filter] at hx hy; exact Prod.ext (hx.2.trans hy.2.symm) h
        · intro j hj; simp only [mem_filter, mem_univ, true_and] at hj; exact ⟨(r, j), by simp [hj], rfl⟩
      have hsum_Aset_snd : ∀ (d : ℕ) (g : Fin (n + 1) → ℤ),
          ∑ e ∈ Aset n d, g e.2 = ∑ r : Fin (n + 1), (degNat n d r : ℤ) * g r := by
        intro d g
        have hfib := Finset.sum_fiberwise_of_maps_to (s := Aset n d) (t := Finset.univ)
          (g := Prod.snd) (f := fun e => g e.2) (fun _ _ => mem_univ _)
        rw [← hfib]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hconst : ∀ e ∈ (Aset n d).filter (fun e => e.2 = r), g e.2 = g r := by
          intro e he; rw [(mem_filter.mp he).2]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        congr 2; rw [← degNat_col_eq n d r]; unfold Aset
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he; simp only [mem_filter, mem_univ, true_and] at he ⊢; rw [← he.2]; exact he.1
        · intro x hx y hy h; simp only [mem_filter] at hx hy; exact Prod.ext h (hx.2.trans hy.2.symm)
        · intro i hi; simp only [mem_filter, mem_univ, true_and] at hi; exact ⟨(i, r), by simp [hi], rfl⟩
      have hrow_deg : ∀ (d : ℕ) (r : Fin (n + 1)),
          (∑ e ∈ Aset n d, if e.1 = r then (1 : ℤ) else 0) = (degNat n d r : ℤ) := by
        intro d r
        rw [hsum_Aset_fst d (fun x => if x = r then (1 : ℤ) else 0)]
        simp [Finset.sum_ite_eq']
      have hcol_deg : ∀ (d : ℕ) (r : Fin (n + 1)),
          (∑ e ∈ Aset n d, if e.2 = r then (1 : ℤ) else 0) = (degNat n d r : ℤ) := by
        intro d r
        rw [hsum_Aset_snd d (fun x => if x = r then (1 : ℤ) else 0)]
        simp [Finset.sum_ite_eq']
      have hcell_sum : ∀ (d : ℕ) (r s : Fin (n + 1)),
          (∑ e ∈ Aset n d, if e.1 = r ∧ e.2 = s then (1 : ℤ) else 0) =
          if Int.natAbs ((r : ℤ) - (s : ℤ)) = d then 1 else 0 := by
        intro d r s
        rw [Finset.sum_boole]
        split_ifs with h
        · have hsing : (Aset n d).filter (fun e => e.1 = r ∧ e.2 = s) = {(r, s)} := by
            ext e; simp only [mem_filter, mem_Aset, mem_singleton, Prod.ext_iff]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
            · rintro ⟨rfl, rfl⟩; exact ⟨h, rfl, rfl⟩
          rw [hsing, card_singleton]; norm_num
        · have hemp : (Aset n d).filter (fun e => e.1 = r ∧ e.2 = s) = ∅ := by
            ext e; simp only [mem_filter, mem_Aset, notMem_empty, iff_false]
            rintro ⟨he, rfl, rfl⟩; exact h he
          rw [hemp, card_empty]; norm_num
      have hN2 :
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then (1 : ℤ) else 0) =
          L n a * L n b - 2 * P2 n a b + (if a = b then L n a else 0) := by
        have hpt2 : ∀ e1 ∈ Aset n a, ∀ e2 ∈ Aset n b,
            (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then (1 : ℤ) else 0) =
            1 - (if e2.1 = e1.1 then 1 else 0) - (if e2.2 = e1.2 then 1 else 0)
              + (if e2.1 = e1.1 ∧ e2.2 = e1.2 then 1 else 0) := by
          intro e1 _ e2 _
          by_cases h1 : e2.1 = e1.1 <;> by_cases h2 : e2.2 = e1.2
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
        rw [Finset.sum_congr rfl fun e1 he1 => Finset.sum_congr rfl fun e2 he2 => hpt2 e1 he1 e2 he2]
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          hrow_deg, hcol_deg, hcell_sum, card_Aset_eq n b hb1 hbn]
        have hcells : (∑ e1 ∈ Aset n a, if Int.natAbs ((e1.1 : ℤ) - (e1.2 : ℤ)) = b then (1 : ℤ) else 0) =
            if a = b then L n a else 0 := by
          have hc : ∀ e1 ∈ Aset n a,
              (if Int.natAbs ((e1.1 : ℤ) - (e1.2 : ℤ)) = b then (1 : ℤ) else 0) =
              if a = b then 1 else 0 := by
            intro e1 he1; rw [mem_Aset.mp he1]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, card_Aset_eq n a ha1 han]
          split_ifs <;> ring
        rw [hcells, card_Aset_eq n a ha1 han,
          hsum_Aset_fst a (fun r => (degNat n b r : ℤ)),
          hsum_Aset_snd a (fun r => (degNat n b r : ℤ)),
          sum_degNat_mul n a b ha1 han hb1 hbn]
        ring
      have hM_left : ∀ (g : Fin (n + 1) → ℤ),
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e1.1 else 0) =
          (L n b + (if a = b then 1 else 0)) * (∑ r : Fin (n + 1), (degNat n a r : ℤ) * g r)
          - (∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n b r : ℤ) * g r)
          - (∑ e1 ∈ Aset n a, (degNat n b e1.2 : ℤ) * g e1.1) := by
        intro g
        have hstep : ∀ e1 ∈ Aset n a,
            (∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e1.1 else 0) =
            (L n b - (degNat n b e1.1 : ℤ) - (degNat n b e1.2 : ℤ) + (if a = b then 1 else 0)) * g e1.1 := by
          intro e1 he1
          have hpt : ∀ e2 ∈ Aset n b,
              (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e1.1 else 0) =
              (1 - (if e2.1 = e1.1 then (1 : ℤ) else 0) - (if e2.2 = e1.2 then 1 else 0)
                + (if e2.1 = e1.1 ∧ e2.2 = e1.2 then 1 else 0)) * g e1.1 := by
            intro e2 _
            by_cases h1 : e2.1 = e1.1 <;> by_cases h2 : e2.2 = e1.2
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h1, Ne.symm h2]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, hrow_deg, hcol_deg, hcell_sum, card_Aset_eq n b hb1 hbn, mem_Aset.mp he1]
        rw [Finset.sum_congr rfl hstep]
        have hexp : ∀ e1 ∈ Aset n a,
            (L n b - (degNat n b e1.1 : ℤ) - (degNat n b e1.2 : ℤ) + (if a = b then 1 else 0)) * g e1.1 =
            (L n b + (if a = b then 1 else 0)) * g e1.1
            - (degNat n b e1.1 : ℤ) * g e1.1
            - (degNat n b e1.2 : ℤ) * g e1.1 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hexp]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum_Aset_fst a g, hsum_Aset_fst a (fun r => (degNat n b r : ℤ) * g r)]
        have hmul : (∑ r : Fin (n + 1), (degNat n a r : ℤ) * ((degNat n b r : ℤ) * g r)) =
            ∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n b r : ℤ) * g r :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hmul]
      have hM_left2 : ∀ (g : Fin (n + 1) → ℤ),
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e1.2 else 0) =
          (L n b + (if a = b then 1 else 0)) * (∑ r : Fin (n + 1), (degNat n a r : ℤ) * g r)
          - (∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n b r : ℤ) * g r)
          - (∑ e1 ∈ Aset n a, (degNat n b e1.1 : ℤ) * g e1.2) := by
        intro g
        have hstep : ∀ e1 ∈ Aset n a,
            (∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e1.2 else 0) =
            (L n b - (degNat n b e1.1 : ℤ) - (degNat n b e1.2 : ℤ) + (if a = b then 1 else 0)) * g e1.2 := by
          intro e1 he1
          have hpt : ∀ e2 ∈ Aset n b,
              (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e1.2 else 0) =
              (1 - (if e2.1 = e1.1 then (1 : ℤ) else 0) - (if e2.2 = e1.2 then 1 else 0)
                + (if e2.1 = e1.1 ∧ e2.2 = e1.2 then 1 else 0)) * g e1.2 := by
            intro e2 _
            by_cases h1 : e2.1 = e1.1 <;> by_cases h2 : e2.2 = e1.2
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2]
            · simp [h1, h2, Ne.symm h1, Ne.symm h2]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, hrow_deg, hcol_deg, hcell_sum, card_Aset_eq n b hb1 hbn, mem_Aset.mp he1]
        rw [Finset.sum_congr rfl hstep]
        have hexp : ∀ e1 ∈ Aset n a,
            (L n b - (degNat n b e1.1 : ℤ) - (degNat n b e1.2 : ℤ) + (if a = b then 1 else 0)) * g e1.2 =
            (L n b + (if a = b then 1 else 0)) * g e1.2
            - (degNat n b e1.2 : ℤ) * g e1.2
            - (degNat n b e1.1 : ℤ) * g e1.2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hexp]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum_Aset_snd a g, hsum_Aset_snd a (fun r => (degNat n b r : ℤ) * g r)]
        have hmul : (∑ r : Fin (n + 1), (degNat n a r : ℤ) * ((degNat n b r : ℤ) * g r)) =
            ∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n b r : ℤ) * g r :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hmul]
      have hM_right1 : ∀ (g : Fin (n + 1) → ℤ),
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e2.1 else 0) =
          (L n a + (if a = b then 1 else 0)) * (∑ r : Fin (n + 1), (degNat n b r : ℤ) * g r)
          - (∑ r : Fin (n + 1), (degNat n b r : ℤ) * (degNat n a r : ℤ) * g r)
          - (∑ e2 ∈ Aset n b, (degNat n a e2.2 : ℤ) * g e2.1) := by
        intro g
        rw [Finset.sum_comm]
        have hstep : ∀ e2 ∈ Aset n b,
            (∑ e1 ∈ Aset n a, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e2.1 else 0) =
            (L n a - (degNat n a e2.1 : ℤ) - (degNat n a e2.2 : ℤ) + (if a = b then 1 else 0)) * g e2.1 := by
          intro e2 he2
          have hpt : ∀ e1 ∈ Aset n a,
              (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e2.1 else 0) =
              (1 - (if e1.1 = e2.1 then (1 : ℤ) else 0) - (if e1.2 = e2.2 then 1 else 0)
                + (if e1.1 = e2.1 ∧ e1.2 = e2.2 then 1 else 0)) * g e2.1 := by
            intro e1 _; by_cases h1 : e1.1 = e2.1 <;> by_cases h2 : e1.2 = e2.2 <;> simp [h1, h2]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, hrow_deg, hcol_deg, hcell_sum, card_Aset_eq n a ha1 han, mem_Aset.mp he2,
            eq_comm (a := b) (b := a)]
        rw [Finset.sum_congr rfl hstep]
        have hexp : ∀ e2 ∈ Aset n b,
            (L n a - (degNat n a e2.1 : ℤ) - (degNat n a e2.2 : ℤ) + (if a = b then 1 else 0)) * g e2.1 =
            (L n a + (if a = b then 1 else 0)) * g e2.1
            - (degNat n a e2.1 : ℤ) * g e2.1
            - (degNat n a e2.2 : ℤ) * g e2.1 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hexp]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum_Aset_fst b g, hsum_Aset_fst b (fun r => (degNat n a r : ℤ) * g r)]
        have hmul : (∑ r : Fin (n + 1), (degNat n b r : ℤ) * ((degNat n a r : ℤ) * g r)) =
            ∑ r : Fin (n + 1), (degNat n b r : ℤ) * (degNat n a r : ℤ) * g r :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hmul]
      have hM_right2 : ∀ (g : Fin (n + 1) → ℤ),
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e2.2 else 0) =
          (L n a + (if a = b then 1 else 0)) * (∑ r : Fin (n + 1), (degNat n b r : ℤ) * g r)
          - (∑ r : Fin (n + 1), (degNat n b r : ℤ) * (degNat n a r : ℤ) * g r)
          - (∑ e2 ∈ Aset n b, (degNat n a e2.1 : ℤ) * g e2.2) := by
        intro g
        rw [Finset.sum_comm]
        have hstep : ∀ e2 ∈ Aset n b,
            (∑ e1 ∈ Aset n a, if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e2.2 else 0) =
            (L n a - (degNat n a e2.1 : ℤ) - (degNat n a e2.2 : ℤ) + (if a = b then 1 else 0)) * g e2.2 := by
          intro e2 he2
          have hpt : ∀ e1 ∈ Aset n a,
              (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then g e2.2 else 0) =
              (1 - (if e1.1 = e2.1 then (1 : ℤ) else 0) - (if e1.2 = e2.2 then 1 else 0)
                + (if e1.1 = e2.1 ∧ e1.2 = e2.2 then 1 else 0)) * g e2.2 := by
            intro e1 _; by_cases h1 : e1.1 = e2.1 <;> by_cases h2 : e1.2 = e2.2 <;> simp [h1, h2]
          rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, hrow_deg, hcol_deg, hcell_sum, card_Aset_eq n a ha1 han, mem_Aset.mp he2,
            eq_comm (a := b) (b := a)]
        rw [Finset.sum_congr rfl hstep]
        have hexp : ∀ e2 ∈ Aset n b,
            (L n a - (degNat n a e2.1 : ℤ) - (degNat n a e2.2 : ℤ) + (if a = b then 1 else 0)) * g e2.2 =
            (L n a + (if a = b then 1 else 0)) * g e2.2
            - (degNat n a e2.2 : ℤ) * g e2.2
            - (degNat n a e2.1 : ℤ) * g e2.2 := fun _ _ => by ring
        rw [Finset.sum_congr rfl hexp]
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hsum_Aset_snd b g, hsum_Aset_snd b (fun r => (degNat n a r : ℤ) * g r)]
        have hmul : (∑ r : Fin (n + 1), (degNat n b r : ℤ) * ((degNat n a r : ℤ) * g r)) =
            ∑ r : Fin (n + 1), (degNat n b r : ℤ) * (degNat n a r : ℤ) * g r :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [hmul]
      -- Cross Q sums: {(e1, e2) in A_a x A_b | e1.1 != e2.1, e1.2 != e2.2, |e1.1 - e2.2| = c}
      have hQ_cross :
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
            if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
              if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then (1 : ℤ) else 0
            else 0) =
          Q0 n a b c - (if a = c then P2 n b c else 0) - (if b = c then P2 n a c else 0)
            + (if a = c ∧ b = c then L n c else 0) := by
        have hre :
            (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
              if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
                if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then (1 : ℤ) else 0
              else 0) =
            ∑ p ∈ Aset n c,
              ((degNat n a p.1 : ℤ) - (if a = c then 1 else 0)) *
              ((degNat n b p.2 : ℤ) - (if b = c then 1 else 0)) := by
          have h1 :
              (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
                if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
                  if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then (1 : ℤ) else 0
                else 0) =
              (((Aset n a ×ˢ Aset n b).filter fun q =>
                q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
                Int.natAbs ((q.1.1 : ℤ) - (q.2.2 : ℤ)) = c).card : ℤ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.sum_product]
            simp only [Nat.cast_one]
            refine Finset.sum_congr rfl fun e1 _ => Finset.sum_congr rfl fun e2 _ => ?_
            by_cases h1' : e1.1 ≠ e2.1 <;> by_cases h2' : e1.2 ≠ e2.2 <;>
              by_cases h3' : Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c <;> simp [h1', h2', h3']
          rw [h1]
          have h2 :
              ∑ p ∈ Aset n c,
                ((degNat n a p.1 : ℤ) - (if a = c then 1 else 0)) *
                ((degNat n b p.2 : ℤ) - (if b = c then 1 else 0)) =
              ∑ p ∈ Aset n c,
                (((Finset.univ.filter fun j1 : Fin (n + 1) =>
                    Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a ∧ j1 ≠ p.2).card : ℤ) *
                 ((Finset.univ.filter fun i2 : Fin (n + 1) =>
                    Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b ∧ i2 ≠ p.1).card : ℤ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [mem_Aset] at hp
            have hA1 :
                ((Finset.univ.filter fun j1 : Fin (n + 1) =>
                  Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a ∧ j1 ≠ p.2).card : ℤ) =
                (degNat n a p.1 : ℤ) - (if a = c then 1 else 0) := by
              unfold degNat
              have hsub :
                  (Finset.univ.filter fun j1 : Fin (n + 1) =>
                    Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a ∧ j1 ≠ p.2) =
                  (Finset.univ.filter fun j1 : Fin (n + 1) =>
                    Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a).erase p.2 := by
                ext j1; simp only [mem_filter, mem_univ, true_and, mem_erase, and_comm]
              rw [hsub]
              split_ifs with hac
              · have hmem : p.2 ∈ Finset.univ.filter (fun j1 : Fin (n + 1) =>
                    Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a) := by
                  simp [hp, hac]
                rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨p.2, hmem⟩)]
                norm_num
              · have hnmem : p.2 ∉ Finset.univ.filter (fun j1 : Fin (n + 1) =>
                    Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a) := by
                  simp only [mem_filter, mem_univ, true_and, hp]; exact Ne.symm hac
                rw [Finset.erase_eq_of_notMem hnmem, sub_zero]
            have hB1 :
                ((Finset.univ.filter fun i2 : Fin (n + 1) =>
                  Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b ∧ i2 ≠ p.1).card : ℤ) =
                (degNat n b p.2 : ℤ) - (if b = c then 1 else 0) := by
              rw [← degNat_col_eq n b p.2]
              have hsub :
                  (Finset.univ.filter fun i2 : Fin (n + 1) =>
                    Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b ∧ i2 ≠ p.1) =
                  (Finset.univ.filter fun i2 : Fin (n + 1) =>
                    Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b).erase p.1 := by
                ext i2; simp only [mem_filter, mem_univ, true_and, mem_erase, and_comm]
              rw [hsub]
              split_ifs with hbc
              · have hmem : p.1 ∈ Finset.univ.filter (fun i2 : Fin (n + 1) =>
                    Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b) := by
                  simp [hp, hbc]
                rw [Finset.card_erase_of_mem hmem, Nat.cast_sub (Finset.card_pos.mpr ⟨p.1, hmem⟩)]
                norm_num
              · have hnmem : p.1 ∉ Finset.univ.filter (fun i2 : Fin (n + 1) =>
                    Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b) := by
                  simp only [mem_filter, mem_univ, true_and, hp]; exact Ne.symm hbc
                rw [Finset.erase_eq_of_notMem hnmem, sub_zero]
            rw [hA1, hB1]
          rw [h2]
          simp_rw [← Nat.cast_mul, ← Nat.cast_sum]
          congr 1
          have hbij :
              ((Aset n a ×ˢ Aset n b).filter fun q =>
                q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
                Int.natAbs ((q.1.1 : ℤ) - (q.2.2 : ℤ)) = c).card =
              ∑ p ∈ Aset n c,
                ((Finset.univ.filter fun j1 : Fin (n + 1) =>
                  Int.natAbs ((p.1 : ℤ) - (j1 : ℤ)) = a ∧ j1 ≠ p.2) ×ˢ
                 (Finset.univ.filter fun i2 : Fin (n + 1) =>
                  Int.natAbs ((i2 : ℤ) - (p.2 : ℤ)) = b ∧ i2 ≠ p.1)).card := by
            rw [← Finset.card_sigma]
            apply Finset.card_bij (fun q _ => ⟨(q.1.1, q.2.2), (q.1.2, q.2.1)⟩)
            · intro q hq
              simp only [mem_filter, mem_product, mem_Aset, mem_sigma, mem_univ, true_and] at hq ⊢
              exact ⟨hq.2.2.2, ⟨hq.1.1, hq.2.2.1⟩, ⟨hq.1.2, hq.2.1.symm⟩⟩
            · intro q1 _ q2 _ h
              rcases q1 with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
              rcases q2 with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
              cases h
              rfl
            · intro z hz
              simp only [mem_sigma, mem_Aset, mem_product, mem_filter, mem_univ, true_and] at hz
              refine ⟨((z.1.1, z.2.1), (z.2.2, z.1.2)), ?_, rfl⟩
              simp only [mem_filter, mem_product, mem_Aset]
              exact ⟨⟨hz.2.1.1, hz.2.2.1⟩, hz.2.2.2.symm, hz.2.1.2, hz.1⟩
          rw [hbij]
          refine Finset.sum_congr rfl fun p _ => Finset.card_product _ _
        rw [hre]
        have hexp : ∀ p ∈ Aset n c,
            ((degNat n a p.1 : ℤ) - (if a = c then 1 else 0)) *
            ((degNat n b p.2 : ℤ) - (if b = c then 1 else 0)) =
            (degNat n a p.1 : ℤ) * (degNat n b p.2 : ℤ)
            - (if a = c then (degNat n b p.2 : ℤ) else 0)
            - (if b = c then (degNat n a p.1 : ℤ) else 0)
            + (if a = c ∧ b = c then 1 else 0) := by
          intro p _; by_cases hac : a = c <;> by_cases hbc : b = c <;> simp [hac, hbc] <;> ring
        rw [Finset.sum_congr rfl hexp]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [sum_Aset_deg_mul n a b c ha1 han hb1 hbn hc1 hcn]
        have h1 : (∑ p ∈ Aset n c, if a = c then (degNat n b p.2 : ℤ) else 0) =
            if a = c then P2 n b c else 0 := by
          split_ifs
          · rw [hsum_Aset_snd c (fun r => (degNat n b r : ℤ)),
              show (∑ r : Fin (n + 1), (degNat n c r : ℤ) * (degNat n b r : ℤ)) =
                ∑ r : Fin (n + 1), (degNat n b r : ℤ) * (degNat n c r : ℤ) from
                Finset.sum_congr rfl fun r _ => mul_comm _ _,
              sum_degNat_mul n b c hb1 hbn hc1 hcn]
          · simp
        have h2 : (∑ p ∈ Aset n c, if b = c then (degNat n a p.1 : ℤ) else 0) =
            if b = c then P2 n a c else 0 := by
          split_ifs
          · rw [hsum_Aset_fst c (fun r => (degNat n a r : ℤ)),
              show (∑ r : Fin (n + 1), (degNat n c r : ℤ) * (degNat n a r : ℤ)) =
                ∑ r : Fin (n + 1), (degNat n a r : ℤ) * (degNat n c r : ℤ) from
                Finset.sum_congr rfl fun r _ => mul_comm _ _,
              sum_degNat_mul n a c ha1 han hc1 hcn]
          · simp
        have h3 : (∑ p ∈ Aset n c, if a = c ∧ b = c then (1 : ℤ) else 0) =
            if a = c ∧ b = c then L n c else 0 := by
          split_ifs
          · rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_Aset_eq n c hc1 hcn]
          · simp
        rw [h1, h2, h3]
      have hQ_cross2 :
          (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
            if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
              if Int.natAbs ((e2.1 : ℤ) - (e1.2 : ℤ)) = c then (1 : ℤ) else 0
            else 0) =
          Q0 n a b c - (if a = c then P2 n b c else 0) - (if b = c then P2 n a c else 0)
            + (if a = c ∧ b = c then L n c else 0) := by
        have hswap :
            (∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
              if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
                if Int.natAbs ((e2.1 : ℤ) - (e1.2 : ℤ)) = c then (1 : ℤ) else 0
              else 0) =
            ∑ e1 ∈ Aset n a, ∑ e2 ∈ Aset n b,
              if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
                if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then (1 : ℤ) else 0
              else 0 := by
          have hinv : ∀ (d : ℕ) (f : Fin (n + 1) × Fin (n + 1) → ℤ),
              ∑ e ∈ Aset n d, f e = ∑ e ∈ Aset n d, f (e.2, e.1) := by
            intro d f
            apply Finset.sum_bij (fun e _ => (e.2, e.1))
            · intro e he; simp only [mem_Aset] at he ⊢; rw [natAbs_sub_comm]; exact he
            · intro e1 _ e2 _ h; cases e1; cases e2; cases h; rfl
            · intro e he
              exact ⟨(e.2, e.1), by simp only [mem_Aset] at he ⊢; rw [natAbs_sub_comm]; exact he, Prod.ext rfl rfl⟩
            · intro _ _; rfl
          rw [hinv a]
          refine Finset.sum_congr rfl fun e1 _ => ?_
          rw [hinv b]
          refine Finset.sum_congr rfl fun e2 _ => ?_
          by_cases h1' : e1.1 ≠ e2.1 <;> by_cases h2' : e1.2 ≠ e2.2 <;>
            simp [h1', h2', natAbs_sub_comm]
        rw [hswap, hQ_cross]
      -- Now split the whole double sum cleanly into the 7 pieces
      have hsplit_all : ∀ e1 ∈ Aset n a, ∀ e2 ∈ Aset n b,
          (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
            L n c - (degNat n c e1.1 : ℤ) - (degNat n c e2.1 : ℤ) -
            (degNat n c e1.2 : ℤ) - (degNat n c e2.2 : ℤ) +
            (if a = c then 1 else 0) + (if b = c then 1 else 0) +
            (if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then 1 else 0) +
            (if Int.natAbs ((e2.1 : ℤ) - (e1.2 : ℤ)) = c then 1 else 0)
          else 0) =
          (L n c + (if a = c then 1 else 0) + (if b = c then 1 else 0)) *
            (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then 1 else 0)
          - (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then (degNat n c e1.1 : ℤ) else 0)
          - (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then (degNat n c e2.1 : ℤ) else 0)
          - (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then (degNat n c e1.2 : ℤ) else 0)
          - (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then (degNat n c e2.2 : ℤ) else 0)
          + (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
              if Int.natAbs ((e1.1 : ℤ) - (e2.2 : ℤ)) = c then 1 else 0 else 0)
          + (if e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 then
              if Int.natAbs ((e2.1 : ℤ) - (e1.2 : ℤ)) = c then 1 else 0 else 0) := by
        intro e1 _ e2 _
        by_cases h12 : e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2
        · simp [h12]; ring
        · simp [h12]
      rw [Finset.sum_congr rfl fun e1 he1 => Finset.sum_congr rfl fun e2 he2 => hsplit_all e1 he1 e2 he2]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hN2, hM_left (fun r => (degNat n c r : ℤ)), hM_left2 (fun r => (degNat n c r : ℤ)),
        hM_right1 (fun r => (degNat n c r : ℤ)), hM_right2 (fun r => (degNat n c r : ℤ)),
        hQ_cross, hQ_cross2]
      rw [sum_degNat_mul n a c ha1 han hc1 hcn, sum_degNat_mul n b c hb1 hbn hc1 hcn,
        sum_degNat_mul3 n a b c ha1 han hb1 hbn hc1 hcn]
      have hP3ba : (∑ r : Fin (n + 1), (degNat n b r : ℤ) * (degNat n a r : ℤ) * (degNat n c r : ℤ)) =
          P3 n a b c := by
        rw [← sum_degNat_mul3 n a b c ha1 han hb1 hbn hc1 hcn]
        exact Finset.sum_congr rfl fun r _ => by ring
      have hQa1 : (∑ e1 ∈ Aset n a, (degNat n b e1.2 : ℤ) * (degNat n c e1.1 : ℤ)) = Q0 n b c a := by
        rw [Q0_comm12 n b c a, ← sum_Aset_deg_mul n c b a hc1 hcn hb1 hbn ha1 han]
        exact Finset.sum_congr rfl fun e _ => mul_comm _ _
      have hQa2 : (∑ e1 ∈ Aset n a, (degNat n b e1.1 : ℤ) * (degNat n c e1.2 : ℤ)) = Q0 n b c a :=
        sum_Aset_deg_mul n b c a hb1 hbn hc1 hcn ha1 han
      have hQb1 : (∑ e2 ∈ Aset n b, (degNat n a e2.2 : ℤ) * (degNat n c e2.1 : ℤ)) = Q0 n a c b := by
        rw [Q0_comm12 n a c b, ← sum_Aset_deg_mul n c a b hc1 hcn ha1 han hb1 hbn]
        exact Finset.sum_congr rfl fun e _ => mul_comm _ _
      have hQb2 : (∑ e2 ∈ Aset n b, (degNat n a e2.1 : ℤ) * (degNat n c e2.2 : ℤ)) = Q0 n a c b :=
        sum_Aset_deg_mul n a c b ha1 han hc1 hcn hb1 hbn
      rw [hP3ba, hQa1, hQa2, hQb1, hQb2]
      unfold Nsym
      by_cases hab : a = b
      · subst hab
        by_cases hac : a = c
        · subst hac; simp; ring
        · simp [hac, Nat.cast_inj]; ring
      · by_cases hac : a = c
        · subst hac; simp [hab, Ne.symm hab, Nat.cast_inj]; rw [P2_comm (n : ℤ) (b : ℤ) (a : ℤ)]; ring
        · by_cases hbc : b = c
          · subst hbc; simp [hab, Nat.cast_inj]; ring
          · simp [hab, hac, hbc, Nat.cast_inj]; ring

/-! ### Part 3: Combinatorial bridge from `cubic` to `Nnat` -/

private lemma six_mul_sum_powerset3 {n : ℕ} (f : Fin (n + 1) → ℕ) :
    6 * (∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3),
      ∏ i ∈ s, f i) =
    ∑ i1 : Fin (n + 1), ∑ i2 : Fin (n + 1), ∑ i3 : Fin (n + 1),
      if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 then f i1 * f i2 * f i3 else 0 := by
  let T : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hR :
      (∑ i1 : Fin (n + 1), ∑ i2 : Fin (n + 1), ∑ i3 : Fin (n + 1),
        if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 then f i1 * f i2 * f i3 else 0) =
      ∑ t ∈ T, f t.1 * f t.2.1 * f t.2.2 := by
    unfold T
    rw [Finset.sum_filter]
    simp_rw [Fintype.sum_prod_type]
  rw [hR]
  let S3 := (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3)
  have hmaps : ∀ t ∈ T, ({t.1, t.2.1, t.2.2} : Finset (Fin (n + 1))) ∈ S3 := by
    intro t ht
    simp only [T, mem_filter, mem_univ, true_and] at ht
    simp only [S3, mem_filter, mem_powerset, subset_univ, true_and]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [ht.2.2]
    · simp [ht.1, ht.2.1]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [S3, mem_filter, mem_powerset, subset_univ, true_and] at hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  have hprod : (∏ i ∈ ({a, b, c} : Finset (Fin (n + 1))), f i) = f a * f b * f c := by
    rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
      Finset.prod_singleton]
    ring
  have hfib :
      T.filter (fun t => ({t.1, t.2.1, t.2.2} : Finset (Fin (n + 1))) = {a, b, c}) =
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} := by
    ext ⟨x, y, z⟩
    simp only [T, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hxy, hxz, hyz⟩, heq⟩
      have hx : x ∈ ({a, b, c} : Finset (Fin (n + 1))) := heq ▸ by simp
      have hy : y ∈ ({a, b, c} : Finset (Fin (n + 1))) := heq ▸ by simp
      have hz : z ∈ ({a, b, c} : Finset (Fin (n + 1))) := heq ▸ by simp
      simp only [mem_insert, mem_singleton] at hx hy hz
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
              ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      all_goals
        refine ⟨⟨by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm],
                 by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm],
                 by simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm]⟩, ?_⟩
        first
        | rfl
        | (ext w; simp only [mem_insert, mem_singleton]; tauto)
  rw [hprod, hfib]
  have h1 : (a, b, c) ∉ ({(a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
      Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1))) := by
    simp [hab, hac, hbc]
  have h2 : (a, c, b) ∉ ({(b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
      Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1))) := by
    simp [hab, hac, hbc]
  have h3 : (b, a, c) ∉ ({(b, c, a), (c, a, b), (c, b, a)} :
      Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1))) := by
    simp [hab, hac, hbc.symm]
  have h4 : (b, c, a) ∉ ({(c, a, b), (c, b, a)} :
      Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1))) := by
    simp [hbc]
  have h5 : (c, a, b) ∉ ({(c, b, a)} :
      Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1))) := by
    simp [hab]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  ring

private lemma card_perm_fixing_three {n : ℕ}
    (i1 i2 i3 j1 j2 j3 : Fin (n + 1))
    (hi12 : i1 ≠ i2) (hi13 : i1 ≠ i3) (hi23 : i2 ≠ i3)
    (hj12 : j1 ≠ j2) (hj13 : j1 ≠ j3) (hj23 : j2 ≠ j3) :
    ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
      fun ρ => ρ i1 = j1 ∧ ρ i2 = j2 ∧ ρ i3 = j3).card = (n - 2).factorial := by
  -- Construct one permutation ρ0 mapping i1 ↦ j1, i2 ↦ j2, i3 ↦ j3
  let s1 : Equiv.Perm (Fin (n + 1)) := Equiv.swap i1 j1
  have hs1_1 : s1 i1 = j1 := Equiv.swap_apply_left i1 j1
  have hs1_2 : s1 i2 ≠ j1 := by
    intro h; exact hi12 (s1.injective (hs1_1.trans h.symm))
  have hs1_3 : s1 i3 ≠ j1 := by
    intro h; exact hi13 (s1.injective (hs1_1.trans h.symm))
  let s2 : Equiv.Perm (Fin (n + 1)) := Equiv.swap (s1 i2) j2
  let ρ1 : Equiv.Perm (Fin (n + 1)) := s2 * s1
  have hρ1_1 : ρ1 i1 = j1 := by
    change s2 (s1 i1) = j1
    rw [hs1_1]
    exact Equiv.swap_apply_of_ne_of_ne hs1_2.symm hj12
  have hρ1_2 : ρ1 i2 = j2 := Equiv.swap_apply_left (s1 i2) j2
  have hρ1_31 : ρ1 i3 ≠ j1 := by
    intro h; exact hi13 (ρ1.injective (hρ1_1.trans h.symm))
  have hρ1_32 : ρ1 i3 ≠ j2 := by
    intro h; exact hi23 (ρ1.injective (hρ1_2.trans h.symm))
  let s3 : Equiv.Perm (Fin (n + 1)) := Equiv.swap (ρ1 i3) j3
  let ρ0 : Equiv.Perm (Fin (n + 1)) := s3 * ρ1
  have hρ0_1 : ρ0 i1 = j1 := by
    change s3 (ρ1 i1) = j1
    rw [hρ1_1]
    exact Equiv.swap_apply_of_ne_of_ne hρ1_31.symm hj13
  have hρ0_2 : ρ0 i2 = j2 := by
    change s3 (ρ1 i2) = j2
    rw [hρ1_2]
    exact Equiv.swap_apply_of_ne_of_ne hρ1_32.symm hj23
  have hρ0_3 : ρ0 i3 = j3 := Equiv.swap_apply_left (ρ1 i3) j3
  -- Bijection with permutations of the complement of {i1, i2, i3}
  let S : Finset (Fin (n + 1)) := {i1, i2, i3}
  have hScard : S.card = 3 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hi12, hi13]),
      Finset.card_insert_of_notMem (by simp [hi23]), Finset.card_singleton]
  let Rest := {x : Fin (n + 1) // x ∉ S}
  have hRest_card : Fintype.card Rest = n - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hScard]
    omega
  let extPerm (τ : Equiv.Perm Rest) : Equiv.Perm (Fin (n + 1)) :=
    { toFun := fun x => if hx : x ∉ S then (τ ⟨x, hx⟩).1 else x
      invFun := fun x => if hx : x ∉ S then (τ.symm ⟨x, hx⟩).1 else x
      left_inv := fun x => by
        by_cases hx : x ∉ S
        · simp [hx, (τ ⟨x, hx⟩).2]
        · simp [hx]
      right_inv := fun x => by
        by_cases hx : x ∉ S
        · simp [hx, (τ.symm ⟨x, hx⟩).2]
        · simp [hx] }
  have hbij :
      ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).filter
        fun ρ => ρ i1 = j1 ∧ ρ i2 = j2 ∧ ρ i3 = j3).card =
      (Finset.univ : Finset (Equiv.Perm Rest)).card := by
    symm
    apply Finset.card_bij (fun τ _ => ρ0 * extPerm τ)
    · intro τ _
      simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
      have hf1 : extPerm τ i1 = i1 := by simp [extPerm, S]
      have hf2 : extPerm τ i2 = i2 := by simp [extPerm, S]
      have hf3 : extPerm τ i3 = i3 := by simp [extPerm, S]
      exact ⟨by rw [hf1, hρ0_1], by rw [hf2, hρ0_2], by rw [hf3, hρ0_3]⟩
    · intro τ1 _ τ2 _ h
      have h' : extPerm τ1 = extPerm τ2 := mul_left_cancel h
      apply Equiv.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      have hx' := congrFun (congrArg DFunLike.coe h') x
      simpa [extPerm, hx] using hx'
    · intro ρ hρ
      simp only [mem_filter, mem_univ, true_and] at hρ
      let σ : Equiv.Perm (Fin (n + 1)) := ρ0⁻¹ * ρ
      have hfix : ∀ x ∈ S, σ x = x := by
        intro x hx
        simp only [S, mem_insert, mem_singleton] at hx
        rcases hx with h | h | h
        · rw [h]; change ρ0.symm (ρ i1) = i1; rw [hρ.1, ← hρ0_1, Equiv.symm_apply_apply]
        · rw [h]; change ρ0.symm (ρ i2) = i2; rw [hρ.2.1, ← hρ0_2, Equiv.symm_apply_apply]
        · rw [h]; change ρ0.symm (ρ i3) = i3; rw [hρ.2.2, ← hρ0_3, Equiv.symm_apply_apply]
      have hmem : ∀ x, x ∉ S → σ x ∉ S := by
        intro x hx hmem
        exact hx (σ.injective ((hfix (σ x) hmem).symm) ▸ hmem)
      have hmem_inv : ∀ x, x ∉ S → σ.symm x ∉ S := by
        intro x hx hmem
        have hfx := hfix (σ.symm x) hmem
        have : σ (σ.symm x) = x := σ.apply_symm_apply x
        rw [hfx] at this
        exact hx (this ▸ hmem)
      let τ : Equiv.Perm Rest :=
        { toFun := fun ⟨x, hx⟩ => ⟨σ x, hmem x hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨σ.symm x, hmem_inv x hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (σ.symm_apply_apply x)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (σ.apply_symm_apply x) }
      refine ⟨τ, mem_univ _, ?_⟩
      have hof : extPerm τ = σ := by
        ext x
        by_cases hx : x ∉ S
        · simp [extPerm, τ, hx]
        · push Not at hx
          simp [extPerm, hx, hfix x hx]
      rw [hof]
      simp [σ]
  rw [hbij, Finset.card_univ, Fintype.card_perm, hRest_card]

private lemma six_mul_cubic_eq_Nnat {n : ℕ} (hn : 2 ≤ n) (τ : Equiv.Perm (Fin n)) :
    let w : Fin n → ℕ := fun d => Nat.nth Nat.Prime (τ d) - 1
    6 * (∑ ρ : Equiv.Perm (Fin (n + 1)),
      ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3),
        ∏ i ∈ s, (toeplitz n τ i (ρ i) - 1)) =
    (n - 2).factorial *
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        Nnat n (a.val + 1) (b.val + 1) (c.val + 1) * (w a * w b * w c) := by
  intro w
  let W : Fin (n + 1) → Fin (n + 1) → ℕ := fun i j => toeplitz n τ i j - 1
  have hW_diag : ∀ i : Fin (n + 1), W i i = 0 := by
    intro i; simp [W, toeplitz]
  have hW_Aset : ∀ (a : Fin n) (e : Fin (n + 1) × Fin (n + 1)),
      e ∈ Aset n (a.val + 1) → W e.1 e.2 = w a := by
    intro a e he
    rw [mem_Aset] at he
    have hne : e.1 ≠ e.2 := by intro h; rw [h] at he; simp at he
    have hlt : Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) - 1 < n := by omega
    have hfin : (⟨Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) - 1, hlt⟩ : Fin n) = a := by ext; dsimp; omega
    dsimp [W, w, toeplitz]
    rw [if_neg hne, dif_pos hlt, hfin]
  have hstep1 :
      6 * (∑ ρ : Equiv.Perm (Fin (n + 1)),
        ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3),
          ∏ i ∈ s, (toeplitz n τ i (ρ i) - 1)) =
      (n - 2).factorial *
        ∑ e1 : Fin (n + 1) × Fin (n + 1), ∑ e2 : Fin (n + 1) × Fin (n + 1),
          ∑ e3 : Fin (n + 1) × Fin (n + 1),
            if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
               e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
            then W e1.1 e1.2 * W e2.1 e2.2 * W e3.1 e3.2 else 0 := by
    rw [Finset.mul_sum]
    simp_rw [six_mul_sum_powerset3]
    rw [Finset.sum_comm]
    have hswap1 :
        (∑ i1 : Fin (n + 1), ∑ ρ : Equiv.Perm (Fin (n + 1)),
          ∑ i2 : Fin (n + 1), ∑ i3 : Fin (n + 1),
            if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 then W i1 (ρ i1) * W i2 (ρ i2) * W i3 (ρ i3) else 0) =
        ∑ i1 : Fin (n + 1), ∑ i2 : Fin (n + 1), ∑ i3 : Fin (n + 1),
          ∑ ρ : Equiv.Perm (Fin (n + 1)),
            if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 then W i1 (ρ i1) * W i2 (ρ i2) * W i3 (ρ i3) else 0 := by
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i2 _ => Finset.sum_comm
    rw [hswap1]
    have hby_j :
        ∀ i1 i2 i3 : Fin (n + 1),
          (∑ ρ : Equiv.Perm (Fin (n + 1)),
            if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 then W i1 (ρ i1) * W i2 (ρ i2) * W i3 (ρ i3) else 0) =
          (n - 2).factorial *
            ∑ j1 : Fin (n + 1), ∑ j2 : Fin (n + 1), ∑ j3 : Fin (n + 1),
              if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 then
                W i1 j1 * W i2 j2 * W i3 j3
              else 0 := by
      intro i1 i2 i3
      by_cases hi : i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3
      · rcases hi with ⟨hi12, hi13, hi23⟩
        simp only [eq_true hi12, eq_true hi13, eq_true hi23, true_and, ite_true]
        let g : Equiv.Perm (Fin (n + 1)) → Fin (n + 1) × Fin (n + 1) × Fin (n + 1) :=
          fun ρ => (ρ i1, ρ i2, ρ i3)
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g) (fun _ _ => mem_univ _)]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j3 _ => ?_
        by_cases hj : j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3
        · rw [if_pos hj]
          have hconst : ∀ ρ ∈ Finset.univ.filter (fun ρ => g ρ = (j1, j2, j3)),
              W i1 (ρ i1) * W i2 (ρ i2) * W i3 (ρ i3) = W i1 j1 * W i2 j2 * W i3 j3 := by
            intro ρ hρ
            have h := (mem_filter.mp hρ).2
            simp only [g, Prod.mk.injEq] at h
            rw [h.1, h.2.1, h.2.2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
          have hfeq :
              Finset.univ.filter (fun ρ : Equiv.Perm (Fin (n + 1)) => g ρ = (j1, j2, j3)) =
              Finset.univ.filter (fun ρ : Equiv.Perm (Fin (n + 1)) =>
                ρ i1 = j1 ∧ ρ i2 = j2 ∧ ρ i3 = j3) := by
            ext ρ; simp [g]
          rw [hfeq, card_perm_fixing_three i1 i2 i3 j1 j2 j3 hi12 hi13 hi23 hj.1 hj.2.1 hj.2.2]
        · rw [if_neg hj]
          apply Finset.sum_eq_zero
          intro ρ hρ
          have h := (mem_filter.mp hρ).2
          simp only [g, Prod.mk.injEq] at h
          exfalso
          exact hj ⟨by rw [← h.1, ← h.2.1]; exact ρ.injective.ne hi12,
                    by rw [← h.1, ← h.2.2]; exact ρ.injective.ne hi13,
                    by rw [← h.2.1, ← h.2.2]; exact ρ.injective.ne hi23⟩
      · have hfalse : ∀ j1 j2 j3 : Fin (n + 1),
            ¬ (i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3) := by
          intro j1 j2 j3 h; exact hi ⟨h.1, h.2.1, h.2.2.1⟩
        simp [hi, hfalse]
    simp_rw [hby_j, ← Finset.mul_sum]
    congr 1
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    have hs1 :
        (∑ i2 : Fin (n + 1), ∑ i3 : Fin (n + 1), ∑ j1 : Fin (n + 1),
          ∑ j2 : Fin (n + 1), ∑ j3 : Fin (n + 1),
            if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 then
              W i1 j1 * W i2 j2 * W i3 j3 else 0) =
        ∑ i2 : Fin (n + 1), ∑ j1 : Fin (n + 1), ∑ i3 : Fin (n + 1),
          ∑ j2 : Fin (n + 1), ∑ j3 : Fin (n + 1),
            if i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 then
              W i1 j1 * W i2 j2 * W i3 j3 else 0 :=
      Finset.sum_congr rfl fun i2 _ => Finset.sum_comm
    rw [hs1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => Finset.sum_congr rfl fun i2 _ => Finset.sum_comm
  rw [hstep1]
  congr 1
  have hpart : ∀ f : Fin (n + 1) × Fin (n + 1) → ℕ,
      (∀ i : Fin (n + 1), f (i, i) = 0) →
      (∑ e : Fin (n + 1) × Fin (n + 1), f e) =
      ∑ a : Fin n, ∑ e ∈ Aset n (a.val + 1), f e := by
    intro f hf
    let Off := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun e => e.1 ≠ e.2
    have hoff : (∑ e : Fin (n + 1) × Fin (n + 1), f e) = ∑ e ∈ Off, f e := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e.1 ≠ e.2
      · rw [if_pos h]
      · rw [if_neg h]; push Not at h; rcases e with ⟨x, y⟩; dsimp at h; subst h; exact hf x
    rw [hoff]
    let g : Fin (n + 1) × Fin (n + 1) → Fin n := fun e =>
      if h : Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) - 1 < n then
        ⟨Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) - 1, h⟩
      else ⟨0, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := g) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    ext e
    simp only [Off, mem_filter, mem_univ, true_and, mem_Aset, g]
    have hlt1 := e.1.isLt
    have hlt2 := e.2.isLt
    have ha := a.isLt
    constructor
    · rintro ⟨hne, hg⟩
      have hlt : Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) - 1 < n := by omega
      rw [dif_pos hlt] at hg
      have := congrArg Fin.val hg
      dsimp at this
      omega
    · intro h
      have hne : e.1 ≠ e.2 := by intro heq; rw [heq] at h; simp at h
      have hlt : Int.natAbs ((e.1 : ℤ) - (e.2 : ℤ)) - 1 < n := by omega
      refine ⟨hne, ?_⟩
      rw [dif_pos hlt]
      ext; dsimp; omega
  calc
    ∑ e1 : Fin (n + 1) × Fin (n + 1), ∑ e2 : Fin (n + 1) × Fin (n + 1),
        ∑ e3 : Fin (n + 1) × Fin (n + 1),
          (if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
              e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
           then W e1.1 e1.2 * W e2.1 e2.2 * W e3.1 e3.2 else 0)
      = ∑ a : Fin n, ∑ e1 ∈ Aset n (a.val + 1),
          ∑ b : Fin n, ∑ e2 ∈ Aset n (b.val + 1),
            ∑ c : Fin n, ∑ e3 ∈ Aset n (c.val + 1),
              if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
                 e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
              then W e1.1 e1.2 * W e2.1 e2.2 * W e3.1 e3.2 else 0 := by
        rw [hpart _ (fun i => by simp [hW_diag i])]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e1 _ => ?_
        rw [hpart _ (fun i => by simp [hW_diag i])]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e2 _ => ?_
        exact hpart _ (fun i => by simp [hW_diag i])
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          ∑ e1 ∈ Aset n (a.val + 1), ∑ e2 ∈ Aset n (b.val + 1), ∑ e3 ∈ Aset n (c.val + 1),
            if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
               e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
            then W e1.1 e1.2 * W e2.1 e2.2 * W e3.1 e3.2 else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hswap : ∀ e1 ∈ Aset n (a.val + 1),
            (∑ e2 ∈ Aset n (b.val + 1), ∑ c : Fin n, ∑ e3 ∈ Aset n (c.val + 1),
              if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
                 e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
              then W e1.1 e1.2 * W e2.1 e2.2 * W e3.1 e3.2 else 0) =
            ∑ c : Fin n, ∑ e2 ∈ Aset n (b.val + 1), ∑ e3 ∈ Aset n (c.val + 1),
              if e1.1 ≠ e2.1 ∧ e1.1 ≠ e3.1 ∧ e2.1 ≠ e3.1 ∧
                 e1.2 ≠ e2.2 ∧ e1.2 ≠ e3.2 ∧ e2.2 ≠ e3.2
              then W e1.1 e1.2 * W e2.1 e2.2 * W e3.1 e3.2 else 0 :=
          fun _ _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          Nnat n (a.val + 1) (b.val + 1) (c.val + 1) * (w a * w b * w c) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => ?_
        unfold Nnat
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product, Finset.sum_product,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun e1 he1 => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e2 he2 => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e3 he3 => ?_
        rw [hW_Aset a e1 he1, hW_Aset b e2 he2, hW_Aset c e3 he3]
        split_ifs <;> ring

/-! ### Part 4: Adjacent-swap decrease and bubble-sort induction -/

private def Fint {n : ℕ} (w : Fin n → ℤ) : ℤ :=
  ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
    Nsym n (a.val + 1) (b.val + 1) (c.val + 1) * w a * w b * w c

private lemma Fint_swap_le {n : ℕ} (w : Fin n → ℤ) (hw0 : ∀ i, 0 ≤ w i)
    (u : Fin n) (hu : u.val + 1 < n) (hord : w ⟨u.val + 1, hu⟩ ≤ w u) :
    Fint (w ∘ Equiv.swap u ⟨u.val + 1, hu⟩) ≤ Fint w := by
  let v : Fin n := ⟨u.val + 1, hu⟩
  have hord' : w v ≤ w u := hord
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [v] at this; omega
  let R : Finset (Fin n) := (Finset.univ.erase u).erase v
  have hsplit : ∀ f : Fin n → ℤ, ∑ x : Fin n, f x = f u + f v + ∑ x ∈ R, f x := by
    intro f
    have h1 : (Finset.univ : Finset (Fin n)) = insert u (insert v R) := by
      ext x
      simp only [R, mem_univ, mem_insert, mem_erase, true_iff]
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · exact Or.inr (Or.inr ⟨hxv, hxu, trivial⟩)
    have hnu : u ∉ insert v R := by
      simp only [R, mem_insert, mem_erase, not_or, not_and]
      exact ⟨huv, fun _ h => (h rfl).elim⟩
    have hnv : v ∉ R := by simp [R]
    rw [h1, Finset.sum_insert hnu, Finset.sum_insert hnv, add_assoc]
  let N : Fin n → Fin n → Fin n → ℤ := fun a b c => Nsym n (a.val + 1) (b.val + 1) (c.val + 1)
  have hN12 : ∀ a b c, N a b c = N b a c := fun a b c => Nsym_comm12 n _ _ _
  have hN23 : ∀ a b c, N a b c = N a c b := fun a b c => Nsym_comm23 n _ _ _
  have hN13 : ∀ a b c, N a b c = N c b a := fun a b c => by
    rw [hN12, hN23, hN12]
  have expand : ∀ g : Fin n → ℤ,
      Fint g =
      (∑ x ∈ R, ∑ y ∈ R, ∑ z ∈ R, N x y z * g x * g y * g z)
      + 3 * (∑ x ∈ R, ∑ y ∈ R, (N u x y * g u + N v x y * g v) * g x * g y)
      + 3 * (∑ x ∈ R, (N u u x * g u ^ 2 + N v v x * g v ^ 2 + 2 * N u v x * g u * g v) * g x)
      + (N u u u * g u ^ 3 + N v v v * g v ^ 3
          + 3 * N u u v * g u ^ 2 * g v + 3 * N v v u * g v ^ 2 * g u) := by
    intro g
    change ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, N a b c * g a * g b * g c = _
    simp_rw [hsplit]
    -- Group all 27 blocks by exact symmetry of N
    simp only [Finset.sum_add_distrib]
    have hs1 : (∑ x ∈ R, ∑ y ∈ R, N x y u * g x * g y * g u) =
        ∑ x ∈ R, ∑ y ∈ R, N u x y * g u * g x * g y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [hN13 x y u, hN23 u y x]; ring
    have hs2 : (∑ x ∈ R, ∑ y ∈ R, N x y v * g x * g y * g v) =
        ∑ x ∈ R, ∑ y ∈ R, N v x y * g v * g x * g y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [hN13 x y v, hN23 v y x]; ring
    have hs3 : (∑ x ∈ R, ∑ y ∈ R, N x u y * g x * g u * g y) =
        ∑ x ∈ R, ∑ y ∈ R, N u x y * g u * g x * g y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [hN12 x u y]; ring
    have hs4 : (∑ x ∈ R, ∑ y ∈ R, N x v y * g x * g v * g y) =
        ∑ x ∈ R, ∑ y ∈ R, N v x y * g v * g x * g y :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        rw [hN12 x v y]; ring
    have hs6 : (∑ x ∈ R, N x u u * g x * g u * g u) =
        ∑ x ∈ R, N u u x * g u ^ 2 * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN13 x u u]; ring
    have hs7 : (∑ x ∈ R, N x v v * g x * g v * g v) =
        ∑ x ∈ R, N v v x * g v ^ 2 * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN13 x v v]; ring
    have hs8 : (∑ x ∈ R, N x u v * g x * g u * g v) =
        ∑ x ∈ R, N u v x * g u * g v * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN12 x u v, hN23 u x v]; ring
    have hs9 : (∑ x ∈ R, N x v u * g x * g v * g u) =
        ∑ x ∈ R, N u v x * g u * g v * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN13 x v u, hN23 u v x]; ring
    have hs10 : (∑ x ∈ R, N u x u * g u * g x * g u) =
        ∑ x ∈ R, N u u x * g u ^ 2 * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN23 u x u]; ring
    have hs11 : (∑ x ∈ R, N v x v * g v * g x * g v) =
        ∑ x ∈ R, N v v x * g v ^ 2 * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN23 v x v]; ring
    have hs12 : (∑ x ∈ R, N u x v * g u * g x * g v) =
        ∑ x ∈ R, N u v x * g u * g v * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN23 u x v]; ring
    have hs13 : (∑ x ∈ R, N v x u * g v * g x * g u) =
        ∑ x ∈ R, N u v x * g u * g v * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN13 v x u, hN23 u x v]; ring
    have hs14 : (∑ x ∈ R, N u u x * g u * g u * g x) =
        ∑ x ∈ R, N u u x * g u ^ 2 * g x :=
      Finset.sum_congr rfl fun x _ => by ring
    have hs15 : (∑ x ∈ R, N v v x * g v * g v * g x) =
        ∑ x ∈ R, N v v x * g v ^ 2 * g x :=
      Finset.sum_congr rfl fun x _ => by ring
    have hs16 : (∑ x ∈ R, N v u x * g v * g u * g x) =
        ∑ x ∈ R, N u v x * g u * g v * g x :=
      Finset.sum_congr rfl fun x _ => by rw [hN12 v u x]; ring
    have he1 : N u v u = N u u v := hN23 u v u
    have he2 : N v u u = N u u v := hN13 v u u
    have he3 : N v u v = N v v u := hN23 v u v
    have he4 : N u v v = N v v u := hN13 u v v
    rw [hs1, hs2, hs3, hs4, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, hs16,
      he1, he2, he3, he4]
    have hcomb2 :
        (∑ x ∈ R, ∑ y ∈ R, (N u x y * g u + N v x y * g v) * g x * g y) =
        (∑ x ∈ R, ∑ y ∈ R, N u x y * g u * g x * g y) +
        (∑ x ∈ R, ∑ y ∈ R, N v x y * g v * g x * g y) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    have hcomb1 :
        (∑ x ∈ R, (N u u x * g u ^ 2 + N v v x * g v ^ 2 + 2 * N u v x * g u * g v) * g x) =
        (∑ x ∈ R, N u u x * g u ^ 2 * g x) +
        (∑ x ∈ R, N v v x * g v ^ 2 * g x) +
        2 * (∑ x ∈ R, N u v x * g u * g v * g x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hcomb2, hcomb1]
    ring
  let w' : Fin n → ℤ := w ∘ Equiv.swap u v
  have hw'u : w' u = w v := by simp [w']
  have hw'v : w' v = w u := by simp [w']
  have hw'R : ∀ x ∈ R, w' x = w x := by
    intro x hx
    simp only [R, mem_erase] at hx
    simp [w', Equiv.swap_apply_of_ne_of_ne hx.2.1 hx.1]
  rw [expand w', expand w]
  have hR3 :
      (∑ x ∈ R, ∑ y ∈ R, ∑ z ∈ R, N x y z * w' x * w' y * w' z) =
      ∑ x ∈ R, ∑ y ∈ R, ∑ z ∈ R, N x y z * w x * w y * w z :=
    Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy =>
      Finset.sum_congr rfl fun z hz => by rw [hw'R x hx, hw'R y hy, hw'R z hz]
  have hR2 :
      (∑ x ∈ R, ∑ y ∈ R, (N u x y * w' u + N v x y * w' v) * w' x * w' y) ≤
      ∑ x ∈ R, ∑ y ∈ R, (N u x y * w u + N v x y * w v) * w x * w y := by
    refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
    rw [hw'u, hw'v, hw'R x hx, hw'R y hy]
    simp only [R, mem_erase] at hx hy
    have hNxy : N v x y ≤ N u x y := by
      dsimp [N, v]
      have hxu : (x.val : ℤ) + 1 ≠ (u.val : ℤ) + 1 := fun h => hx.2.1 (Fin.ext (by omega))
      have hxv : (x.val : ℤ) + 1 ≠ (u.val : ℤ) + 1 + 1 := fun h => hx.1 (Fin.ext (by dsimp [v]; omega))
      have hyu : (y.val : ℤ) + 1 ≠ (u.val : ℤ) + 1 := fun h => hy.2.1 (Fin.ext (by omega))
      have hyv : (y.val : ℤ) + 1 ≠ (u.val : ℤ) + 1 + 1 := fun h => hy.1 (Fin.ext (by dsimp [v]; omega))
      have hstep := Nsym_step_xy (n := n) (u := (u.val : ℤ) + 1) (x := (x.val : ℤ) + 1) (y := (y.val : ℤ) + 1)
        (by omega) (by omega) (by omega) (by have := x.isLt; omega)
        (by omega) (by have := y.isLt; omega) hxu hxv hyu hyv
      simpa [add_assoc] using hstep
    have hwx := hw0 x
    have hwy := hw0 y
    have hdiff :
        (N u x y * w u + N v x y * w v) * w x * w y -
        (N u x y * w v + N v x y * w u) * w x * w y =
        (N u x y - N v x y) * (w u - w v) * w x * w y := by ring
    have hnonneg : 0 ≤ (N u x y - N v x y) * (w u - w v) * w x * w y :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) hwx) hwy
    linarith
  have hR1 :
      (∑ x ∈ R, (N u u x * w' u ^ 2 + N v v x * w' v ^ 2 + 2 * N u v x * w' u * w' v) * w' x) ≤
      ∑ x ∈ R, (N u u x * w u ^ 2 + N v v x * w v ^ 2 + 2 * N u v x * w u * w v) * w x := by
    refine Finset.sum_le_sum fun x hx => ?_
    rw [hw'u, hw'v, hw'R x hx]
    simp only [R, mem_erase] at hx
    have hNuux : N v v x ≤ N u u x := by
      dsimp [N, v]
      have hxu : (x.val : ℤ) + 1 ≠ (u.val : ℤ) + 1 := fun h => hx.2.1 (Fin.ext (by omega))
      have hxv : (x.val : ℤ) + 1 ≠ (u.val : ℤ) + 1 + 1 := fun h => hx.1 (Fin.ext (by dsimp [v]; omega))
      have hstep := Nsym_step_uux (n := n) (u := (u.val : ℤ) + 1) (x := (x.val : ℤ) + 1)
        (by omega) (by omega) (by omega) (by have := x.isLt; omega) hxu hxv
      simpa [add_assoc] using hstep
    have hwx := hw0 x
    have hwu := hw0 u
    have hwv := hw0 v
    have hdiff :
        (N u u x * w u ^ 2 + N v v x * w v ^ 2 + 2 * N u v x * w u * w v) * w x -
        (N u u x * w v ^ 2 + N v v x * w u ^ 2 + 2 * N u v x * w v * w u) * w x =
        (N u u x - N v v x) * (w u - w v) * (w u + w v) * w x := by ring
    have hnonneg : 0 ≤ (N u u x - N v v x) * (w u - w v) * (w u + w v) * w x :=
      mul_nonneg (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)) hwx
    linarith
  have hR0 :
      (N u u u * w' u ^ 3 + N v v v * w' v ^ 3
        + 3 * N u u v * w' u ^ 2 * w' v + 3 * N v v u * w' v ^ 2 * w' u) ≤
      (N u u u * w u ^ 3 + N v v v * w v ^ 3
        + 3 * N u u v * w u ^ 2 * w v + 3 * N v v u * w v ^ 2 * w u) := by
    rw [hw'u, hw'v]
    have hNuuu : N v v v ≤ N u u u := by
      dsimp [N, v]
      have hstep := Nsym_step_uuu (n := n) (u := (u.val : ℤ) + 1) (by omega) (by omega)
      simpa [add_assoc] using hstep
    have hNuuv : N v v u ≤ N u u v := by
      dsimp [N, v]
      have hstep := Nsym_step_uuv (n := n) (u := (u.val : ℤ) + 1) (by omega) (by omega)
      simpa [add_assoc] using hstep
    have hwu := hw0 u
    have hwv := hw0 v
    have hdiff :
        (N u u u * w u ^ 3 + N v v v * w v ^ 3 + 3 * N u u v * w u ^ 2 * w v + 3 * N v v u * w v ^ 2 * w u) -
        (N u u u * w v ^ 3 + N v v v * w u ^ 3 + 3 * N u u v * w v ^ 2 * w u + 3 * N v v u * w u ^ 2 * w v) =
        (N u u u - N v v v) * (w u - w v) * (w u ^ 2 + w u * w v + w v ^ 2)
        + 3 * (N u u v - N v v u) * (w u - w v) * w u * w v := by ring
    have h1 : 0 ≤ (N u u u - N v v v) * (w u - w v) * (w u ^ 2 + w u * w v + w v ^ 2) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by nlinarith)
    have h2 : 0 ≤ 3 * (N u u v - N v v u) * (w u - w v) * w u * w v :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by omega)) (by omega)) hwu) hwv
    linarith
  linarith

private def invSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

private lemma perm_eq_refl_of_inv_zero {n : ℕ} (σ : Equiv.Perm (Fin n))
    (h0 : (invSet σ).card = 0) : σ = Equiv.refl _ := by
  have hmono : StrictMono σ := by
    intro i j hij
    have hnot : (i, j) ∉ invSet σ := by
      rw [Finset.card_eq_zero.mp h0]; exact notMem_empty _
    simp only [invSet, mem_filter, mem_univ, true_and, not_and] at hnot
    have hle : σ i ≤ σ j := not_lt.mp (hnot hij)
    exact lt_of_le_of_ne hle (σ.injective.ne (ne_of_lt hij))
  have hinv_mono : StrictMono σ.symm := by
    intro i j hij
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt.mpr this hij
  ext x
  have h1 : x ≤ σ x := by
    have := hmono.id_le x; exact this
  have h2 : σ x ≤ x := by
    have := hinv_mono.id_le (σ x)
    simpa using this
  exact le_antisymm h2 h1

private lemma exists_adj_inv {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hpos : 0 < (invSet σ).card) :
    ∃ (u : Fin n) (hu : u.val + 1 < n), σ ⟨u.val + 1, hu⟩ < σ u := by
  by_contra hno
  push Not at hno
  have hstep : ∀ (k : ℕ) (i j : Fin n), i.val + k = j.val → σ i ≤ σ j := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      have : i = j := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ k ih =>
      intro i j hij
      have hlt : i.val + 1 < n := by have := j.isLt; omega
      have h1 : σ i ≤ σ ⟨i.val + 1, hlt⟩ := hno i hlt
      have h2 : σ ⟨i.val + 1, hlt⟩ ≤ σ j := ih ⟨i.val + 1, hlt⟩ j (by dsimp; omega)
      exact h1.trans h2
  obtain ⟨⟨i, j⟩, hij⟩ := Finset.card_pos.mp hpos
  simp only [invSet, mem_filter, mem_univ, true_and] at hij
  have hle := hstep (j.val - i.val) i j (by have : i.val < j.val := hij.1; omega)
  exact not_lt.mpr hle hij.2

private lemma inv_swap_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u : Fin n) (hu : u.val + 1 < n) (hinv : σ ⟨u.val + 1, hu⟩ < σ u) :
    (invSet (σ * Equiv.swap u ⟨u.val + 1, hu⟩)).card < (invSet σ).card := by
  let v : Fin n := ⟨u.val + 1, hu⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap u v
  let σ' : Equiv.Perm (Fin n) := σ * s
  have huv_mem : (u, v) ∈ invSet σ := by
    simp only [invSet, mem_filter, mem_univ, true_and]
    exact ⟨by change u.val < u.val + 1; omega, hinv⟩
  have hcard : (invSet σ').card = ((invSet σ).erase (u, v)).card := by
    apply Finset.card_bij (fun p _ => (s p.1, s p.2))
    · intro p hp
      simp only [invSet, mem_filter, mem_univ, true_and, mem_erase] at hp ⊢
      have hne_uv : p ≠ (u, v) := by
        intro heq; subst heq
        have h1 : σ' u = σ v := by simp [σ', s]
        have h2 : σ' v = σ u := by simp [σ', s]
        rw [h1, h2] at hp
        exact lt_asymm hinv hp.2
      have hlt_s : s p.1 < s p.2 := by
        change (s p.1).val < (s p.2).val
        have hp12 : p.1.val < p.2.val := hp.1
        by_cases h1u : p.1 = u
        · have h2ne : p.2 ≠ v := fun h2v => hne_uv (Prod.ext h1u h2v)
          have h2u : p.2 ≠ u := fun h => by rw [h1u, h] at hp12; omega
          rw [h1u, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2u h2ne]
          have : p.2.val ≠ u.val + 1 := fun h => h2ne (Fin.ext h)
          dsimp [v]; omega
        · by_cases h1v : p.1 = v
          · have h2u : p.2 ≠ u := by intro h; rw [h1v, h] at hp12; dsimp [v] at hp12; omega
            have h2v : p.2 ≠ v := by intro h; rw [h1v, h] at hp12; omega
            rw [h1v, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2u h2v]
            rw [h1v] at hp12; dsimp [v] at hp12; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1u h1v]
            by_cases h2u : p.2 = u
            · rw [h2u, Equiv.swap_apply_left]; dsimp [v]; omega
            · by_cases h2v : p.2 = v
              · rw [h2v, Equiv.swap_apply_right]
                have : p.1.val ≠ u.val := fun h => h1u (Fin.ext h)
                rw [h2v] at hp12; dsimp [v] at hp12; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h2u h2v]; exact hp12
      have hne_s : (s p.1, s p.2) ≠ (u, v) := by
        intro heq
        have h1 : s p.1 = u := congrArg Prod.fst heq
        have h2 : s p.2 = v := congrArg Prod.snd heq
        have hp1 : p.1 = v := by
          have := congrArg s h1; simpa [s] using this
        have hp2 : p.2 = u := by
          have := congrArg s h2; simpa [s] using this
        have hp12 : p.1.val < p.2.val := hp.1
        rw [hp1, hp2] at hp12; dsimp [v] at hp12; omega
      refine ⟨hne_s, hlt_s, ?_⟩
      simpa [σ', s, Equiv.Perm.mul_apply] using hp.2
    · intro p1 _ p2 _ h
      have h1 : s p1.1 = s p2.1 := congrArg Prod.fst h
      have h2 : s p1.2 = s p2.2 := congrArg Prod.snd h
      exact Prod.ext (s.injective h1) (s.injective h2)
    · intro q hq
      simp only [mem_erase, invSet, mem_filter, mem_univ, true_and] at hq
      refine ⟨(s q.1, s q.2), ?_, by simp [s]⟩
      simp only [invSet, mem_filter, mem_univ, true_and]
      have hlt_s : s q.1 < s q.2 := by
        change (s q.1).val < (s q.2).val
        have hq12 : q.1.val < q.2.val := hq.2.1
        by_cases h1u : q.1 = u
        · have h2ne : q.2 ≠ v := fun h2v => hq.1 (Prod.ext h1u h2v)
          have h2u : q.2 ≠ u := fun h => by rw [h1u, h] at hq12; omega
          rw [h1u, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2u h2ne]
          have : q.2.val ≠ u.val + 1 := fun h => h2ne (Fin.ext h)
          dsimp [v]; omega
        · by_cases h1v : q.1 = v
          · have h2u : q.2 ≠ u := by intro h; rw [h1v, h] at hq12; dsimp [v] at hq12; omega
            have h2v : q.2 ≠ v := by intro h; rw [h1v, h] at hq12; omega
            rw [h1v, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2u h2v]
            rw [h1v] at hq12; dsimp [v] at hq12; omega
          · rw [Equiv.swap_apply_of_ne_of_ne h1u h1v]
            by_cases h2u : q.2 = u
            · rw [h2u, Equiv.swap_apply_left]; dsimp [v]; omega
            · by_cases h2v : q.2 = v
              · rw [h2v, Equiv.swap_apply_right]
                have : q.1.val ≠ u.val := fun h => h1u (Fin.ext h)
                rw [h2v] at hq12; dsimp [v] at hq12; omega
              · rw [Equiv.swap_apply_of_ne_of_ne h2u h2v]; exact hq12
      refine ⟨hlt_s, ?_⟩
      simpa [σ', s, Equiv.Perm.mul_apply] using hq.2.2
  rw [hcard, Finset.card_erase_of_mem huv_mem]
  exact Nat.sub_lt (Finset.card_pos.mpr ⟨(u, v), huv_mem⟩) (by norm_num)

private lemma Fint_mono_le {n : ℕ} (f : Fin n → ℤ) (hf0 : ∀ i, 0 ≤ f i) (hfmono : Monotone f)
    (σ : Equiv.Perm (Fin n)) :
    Fint f ≤ Fint (f ∘ σ) := by
  suffices ∀ k : ℕ, ∀ σ : Equiv.Perm (Fin n), (invSet σ).card = k → Fint f ≤ Fint (f ∘ σ) from
    this (invSet σ).card σ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro σ hk
    by_cases hk0 : k = 0
    · rw [perm_eq_refl_of_inv_zero σ (hk.trans hk0)]
      exact le_rfl
    · obtain ⟨u, hu, hinv⟩ := exists_adj_inv σ (by omega)
      let v : Fin n := ⟨u.val + 1, hu⟩
      let σ' : Equiv.Perm (Fin n) := σ * Equiv.swap u v
      have hlt : (invSet σ').card < k := hk ▸ inv_swap_lt σ u hu hinv
      have hih := ih (invSet σ').card hlt σ' rfl
      have hord : (f ∘ σ) v ≤ (f ∘ σ) u := hfmono hinv.le
      have hswap := Fint_swap_le (f ∘ σ) (fun i => hf0 (σ i)) u hu hord
      have hcomp : (f ∘ σ) ∘ Equiv.swap u v = f ∘ σ' := by
        funext x; simp [σ']
      rw [hcomp] at hswap
      exact hih.trans hswap

end OMA.Proof_oeis_a374067_R2_H1

theorem OMA.solution : OMA.R_oeis_a374067_R2.H1 := by
  intro n hn σ
  dsimp only
  by_cases hn2 : n < 2
  · have hn1 : n = 1 := by omega
    subst hn1
    have hemp :
        (Finset.univ : Finset (Fin 2)).powerset.filter (fun s => s.card = 3) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.notMem_empty, iff_false]
      have hle : s.card ≤ 2 := (Finset.card_le_univ s).trans (by simp)
      omega
    simp [hemp]
  · push Not at hn2
    let f : Fin n → ℤ := fun d => ((Nat.nth Nat.Prime d.val - 1 : ℕ) : ℤ)
    have hf0 : ∀ i : Fin n, 0 ≤ f i := fun i => Nat.cast_nonneg _
    have hfmono : Monotone f := by
      intro i j hij
      dsimp [f]
      exact_mod_cast Nat.sub_le_sub_right
        ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hij) 1
    have hF := OMA.Proof_oeis_a374067_R2_H1.Fint_mono_le f hf0 hfmono σ
    have hbridge : ∀ τ : Equiv.Perm (Fin n),
        ((6 * (∑ ρ : Equiv.Perm (Fin (n + 1)),
          ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3),
            ∏ i ∈ s, (OMA.S_oeis_a374067.toeplitz n τ i (ρ i) - 1)) : ℕ) : ℤ) =
        ((n - 2).factorial : ℤ) * OMA.Proof_oeis_a374067_R2_H1.Fint (f ∘ τ) := by
      intro τ
      rw [OMA.Proof_oeis_a374067_R2_H1.six_mul_cubic_eq_Nnat hn2 τ]
      push_cast
      congr 1
      unfold OMA.Proof_oeis_a374067_R2_H1.Fint
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [OMA.Proof_oeis_a374067_R2_H1.Nnat_eq_Nsym n (a.val + 1) (b.val + 1) (c.val + 1)
        (by omega) (by have := a.isLt; omega)
        (by omega) (by have := b.isLt; omega)
        (by omega) (by have := c.isLt; omega)]
      dsimp [f]
      ring
    have h1 := hbridge (Equiv.refl _)
    have h2 := hbridge σ
    have hfac_pos : (0 : ℤ) < ((n - 2).factorial : ℤ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hmul :
        ((n - 2).factorial : ℤ) * OMA.Proof_oeis_a374067_R2_H1.Fint (f ∘ Equiv.refl _) ≤
        ((n - 2).factorial : ℤ) * OMA.Proof_oeis_a374067_R2_H1.Fint (f ∘ σ) :=
      mul_le_mul_of_nonneg_left hF hfac_pos.le
    rw [← h1, ← h2] at hmul
    have hnat :
        6 * (∑ ρ : Equiv.Perm (Fin (n + 1)),
          ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3),
            ∏ i ∈ s, (OMA.S_oeis_a374067.toeplitz n (Equiv.refl _) i (ρ i) - 1)) ≤
        6 * (∑ ρ : Equiv.Perm (Fin (n + 1)),
          ∑ s ∈ (Finset.univ : Finset (Fin (n + 1))).powerset.filter (fun s => s.card = 3),
            ∏ i ∈ s, (OMA.S_oeis_a374067.toeplitz n σ i (ρ i) - 1)) := by
      exact_mod_cast hmul
    omega
