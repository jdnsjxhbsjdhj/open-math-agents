import OMAReductions.R_oeis_a274055_R1

/-!
# Two bounds on one delayed term of A274055

Credit: @IvanTrendafilov
Source: https://oeis.org/A274055 and https://oeis.org/A272611.

For i = n − f(n−1) and j = n − f(n), the recursion reads g(n) = g(j) + g(i).
Bound the increment g(i) in terms of the step length f(n) and the remaining
index j. The second bound also forces j to be positive, ruling out truncation.
The first then propagates 20 g(n) ≤ 9 n + 22. Applying the second again gives
f(n) + g(n) ≤ n + 1 from 211 onward. A finite check covers all earlier indices.
-/

namespace OMA.R_oeis_a274055_R1_H2_R1

/- Verify a bounded list of values against both recurrence equations.
The zero fallback for an out-of-range lookup is excluded by positivity. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem initial (f g : ℕ → ℕ)
    (f0 : f 0 = 1) (f1 : f 1 = 1) (g0 : g 0 = 1) (g1 : g 1 = 1)
    (hp : ∀ n, 1 ≤ f n ∧ 1 ≤ g n)
    (F : ∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1))
    (G : ∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1))) :
    ∀ n : ℕ, n < 211 → 20 * g n ≤ 9*n + 22 ∧ f n + g n ≤ n+3 := by
  let a := fun n : ℕ => ([
    1,1,2,3,3,4,5,5,7,5,8,8,7,10,8,10,12,9,11,15,
    9,14,16,11,19,13,18,13,19,19,18,19,20,20,18,19,20,20,23,27,
    20,26,28,20,35,20,31,27,26,26,37,21,33,24,35,23,37,24,35,38,
    33,34,39,39,29,39,32,38,39,37,39,40,40,40,38,41,41,42,42,42,
    47,43,52,38,54,43,40,58,40,50,48,42,71,38,60,44,58,57,48,50,
    69,43,67,48,65,45,61,64,66,42,76,48,56,58,71,66,67,68,68,47,
    74,62,62,64,70,52,75,68,65,60,77,72,64,71,78,55,85,72,66,79,
    69,80,79,65,83,83,79,76,79,78,80,80,80,80,78,85,82,82,85,80,
    92,81,87,88,85,93,85,97,79,96,80,85,123,77,100,84,127,77,79,130,
    78,89,88,92,130,59,120,89,100,106,105,84,128,80,124,91,90,124,89,134,
    80,116,89,136,91,124,108,98,145,74,146]).getD n 0
  let b := fun n : ℕ => ([
    1,1,2,2,2,3,3,4,3,4,5,4,5,5,5,7,5,6,8,5,
    7,9,6,9,8,8,8,9,11,10,9,10,10,10,10,11,11,12,15,10,
    12,16,10,16,12,13,15,12,15,18,13,14,15,17,14,17,15,17,19,17,
    15,20,20,16,19,19,19,21,19,19,20,20,20,20,21,22,22,22,22,24,
    25,25,19,23,24,20,31,22,24,28,22,34,22,23,25,25,30,22,29,32,
    23,29,28,28,25,27,33,31,22,37,29,27,34,34,31,30,31,31,26,34,
    35,29,30,37,29,37,35,32,31,38,37,31,34,39,31,42,39,34,39,35,
    40,40,36,41,44,40,37,39,39,40,40,40,40,40,43,42,41,44,42,45,
    44,44,47,44,46,45,45,39,48,42,43,65,40,43,43,56,40,36,61,41,
    41,50,48,59,36,52,51,50,56,51,44,62,41,53,51,45,60,51,58,48,
    54,49,65,52,53,56,48,69,45,61,58]).getD n 0
  have check : ∀ t : Fin 211, let n := t.val
      (2 ≤ n → a n = a (n - a (n-1)) + b (n-1) ∧
        b n = b (n - a n) + b (n - a (n-1))) ∧
      (1 ≤ a n ∧ 1 ≤ b n) ∧ 20 * b n ≤ 9*n + 22 ∧ a n + b n ≤ n+3 := by
    decide +kernel
  have agree (n : ℕ) (hn : n < 211) : f n = a n ∧ g n = b n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hs : n < 2
      · interval_cases n
        · exact ⟨f0,g0⟩
        · exact ⟨f1,g1⟩
      have hm : 2 ≤ n := by omega
      obtain ⟨Fa,Gb⟩ := (check ⟨n,hn⟩).1 hm
      obtain ⟨fp,gp⟩ := ih (n-1) (by omega) (by omega)
      have hi := Nat.sub_lt (show 0 < n by omega) (hp (n-1)).1
      have hj := Nat.sub_lt (show 0 < n by omega) (hp n).1
      obtain ⟨fi,gi⟩ := ih (n-f (n-1)) hi (by omega)
      have gj := (ih (n-f n) hj (by omega)).2
      have fn : f n = a n := by
        rw [F n hm,fi,gp,fp]
        exact Fa.symm
      refine ⟨fn,?_⟩
      rw [G n hm,gi,gj,fn,fp]
      exact Gb.symm
  intro n hn
  obtain ⟨hnf,hng⟩ := agree n hn
  rw [hnf,hng]
  exact (check ⟨n,hn⟩).2.2

/-- The delayed increment is at most 9/20 of the step length. -/
def H1 : Prop :=
  ∀ f g : ℕ → ℕ, f 0 = 1 → f 1 = 1 → g 0 = 1 → g 1 = 1 →
    (∀ n, 1 ≤ f n ∧ 1 ≤ g n) →
    (∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1)) →
    (∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1))) →
    ∀ n : ℕ, 211 ≤ n → 20 * g (n-f (n-1)) ≤ 9 * f n

/-- The same increment is at most 11/20 of the remaining index. -/
def H2 : Prop :=
  ∀ f g : ℕ → ℕ, f 0 = 1 → f 1 = 1 → g 0 = 1 → g 1 = 1 →
    (∀ n, 1 ≤ f n ∧ 1 ≤ g n) →
    (∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1)) →
    (∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1))) →
    ∀ n : ℕ, 211 ≤ n → 20 * g (n-f (n-1)) ≤ 11 * (n-f n)

/-- The two inequalities separately control the propagated bound and the tail. -/
theorem growth (low : H1) (high : H2) (f g : ℕ → ℕ)
    (f0 : f 0 = 1) (f1 : f 1 = 1) (g0 : g 0 = 1) (g1 : g 1 = 1)
    (hp : ∀ n, 1 ≤ f n ∧ 1 ≤ g n)
    (F : ∀ n, 2 ≤ n → f n = f (n-f (n-1)) + g (n-1))
    (G : ∀ n, 2 ≤ n → g n = g (n-f n) + g (n-f (n-1))) :
    ∀ n, 20 * g n ≤ 9*n + 22 ∧ f n + g n ≤ n+3 ∧
      (211 ≤ n → f n + g n ≤ n+1) := by
  have base := initial f g f0 f1 g0 g1 hp F G
  have step := low f g f0 f1 g0 g1 hp F G
  have tail := high f g f0 f1 g0 g1 hp F G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 211
    · exact ⟨(base n small).1, (base n small).2, fun hn => False.elim (small.not_ge hn)⟩
    have hn : 211 ≤ n := by omega
    have hstep := step n hn
    have htail := tail n hn
    have hpos := (hp (n-f (n-1))).2
    have hj : 0 < n - f n := by omega
    have hprev := (ih _ (Nat.sub_lt (by omega : 0 < n) (hp n).1)).1
    have he := G n (by omega)
    have hg : 20 * g n ≤ 9*n + 22 := by omega
    have hs : f n + g n ≤ n+1 := by omega
    exact ⟨hg, by omega, fun _ => hs⟩

theorem main : H1 → H2 → OMA.R_oeis_a274055_R1.H2 := by
  intro low high f g f0 f1 g0 g1 hp F G n
  exact (growth low high f g f0 f1 g0 g1 hp F G n).2.1

end OMA.R_oeis_a274055_R1_H2_R1
