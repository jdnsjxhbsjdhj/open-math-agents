import OMAReductions.R_oeis_a274055_R1_H2_R1

-- Reduction oeis-a274055.R1.H2.R1.H1.R1 of step oeis-a274055.R1.H2.R1.H1
-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371411

/-!
Let t(x) = x - f(x-1). When t(x) ≥ 6 the surplus 9 f(x) - 20 g(t(x))
changes by L(x) = 9 g(x-1) - 20 g(t(x) - f(t(x))) from t(x) to x.
For t(x) < 6 set L(x) = 0. A simultaneous bound on g handles
the transition out of that range, even when subtraction truncates.

A single change can be negative. For example L(12232) = -4670 and the next
three changes along t are 1569, 1943, 1280. We ask for two local estimates
only at losses, comparing pairs of changes with a common multiple of g.
The factor 23/5 lies between 3101/687 and 3223/687 in this example.
Neither estimate involves the surplus being propagated.
-/

namespace OMA.R_oeis_a274055_R1_H2_R1_H1_R1

/-- A negative change can cost at most 23/5 of the indicated value after two steps. -/
def H1 : Prop :=
  ∀ f g : ℕ → ℕ, f 0 = 1 → f 1 = 1 → g 0 = 1 → g 1 = 1 →
    (∀ m, 1 ≤ f m ∧ 1 ≤ g m) →
    (∀ m, 2 ≤ m → f m = f (m - f (m-1)) + g (m-1)) →
    (∀ m, 2 ≤ m → g m = g (m - f m) + g (m - f (m-1))) →
    let t := fun x : ℕ => x - f (x-1)
    let L := fun x : ℕ => if t x < 6 then (0 : ℤ) else
      9 * (g (x-1) : ℤ) - 20 * (g (t x - f (t x)) : ℤ)
    ∀ n : ℕ, 6 ≤ n → L n < 0 →
      0 ≤ 5 * (L n + L (t n)) + 23 * (g (t (t n) - 1) : ℤ)

/-- If the first two changes still leave a loss, the next pair covers the allowance. -/
def H2 : Prop :=
  ∀ f g : ℕ → ℕ, f 0 = 1 → f 1 = 1 → g 0 = 1 → g 1 = 1 →
    (∀ m, 1 ≤ f m ∧ 1 ≤ g m) →
    (∀ m, 2 ≤ m → f m = f (m - f (m-1)) + g (m-1)) →
    (∀ m, 2 ≤ m → g m = g (m - f m) + g (m - f (m-1))) →
    let t := fun x : ℕ => x - f (x-1)
    let L := fun x : ℕ => if t x < 6 then (0 : ℤ) else
      9 * (g (x-1) : ℤ) - 20 * (g (t x - f (t x)) : ℤ)
    ∀ n : ℕ, 6 ≤ n → L n < 0 → L n + L (t n) < 0 →
      23 * (g (t (t n) - 1) : ℤ) ≤ 5 * (L (t (t n)) + L (t (t (t n))))

/-- The two estimates suffice for any potential along a descending chain. -/
theorem four_steps (t : ℕ → ℕ) (L V : ℕ → ℤ) (n : ℕ) (b : ℤ)
    (ht : ∀ x, t x ≤ x) (hn : t n < n)
    (edge : ∀ x, x ≤ n → L x + V (t x) ≤ V x)
    (prev : ∀ x, x < n → 0 ≤ V x)
    (cap : L n < 0 → 0 ≤ 5 * (L n + L (t n)) + b)
    (cover : L n < 0 → L n + L (t n) < 0 →
      b ≤ 5 * (L (t (t n)) + L (t (t (t n))))) : 0 ≤ V n := by
  have e0 := edge n le_rfl
  by_cases h : 0 ≤ L n
  · exact le_trans (add_nonneg h (prev _ hn)) e0
  have hu := lt_of_not_ge h
  have hn2 := lt_of_le_of_lt (ht (t n)) hn
  have e1 := edge _ hn.le
  by_cases h2 : 0 ≤ L n + L (t n)
  · have := prev _ hn2
    omega
  have hn3 := lt_of_le_of_lt (ht (t (t n))) hn2
  have hn4 := lt_of_le_of_lt (ht (t (t (t n)))) hn3
  have e2 := edge _ hn2.le
  have e3 := edge _ hn3.le
  have res := prev _ hn4
  have a := cap hu
  have c := cover hu (lt_of_not_ge h2)
  omega

private theorem small (f g : ℕ → ℕ)
    (f0 : f 0 = 1) (f1 : f 1 = 1) (g0 : g 0 = 1) (g1 : g 1 = 1)
    (F : ∀ m, 2 ≤ m → f m = f (m - f (m-1)) + g (m-1))
    (G : ∀ m, 2 ≤ m → g m = g (m - f m) + g (m - f (m-1))) :
    ∀ m : ℕ, m < 6 → 20 * g m ≤ 9 * m + 22 ∧ 20 * g m ≤ 9 * f m + 27 := by
  have f2 : f 2 = 2 := by
    rw [F 2 (by decide)]
    norm_num [f1, g1]
  have g2 : g 2 = 2 := by
    rw [G 2 (by decide)]
    norm_num [f1, f2, g0, g1]
  have f3 : f 3 = 3 := by
    rw [F 3 (by decide)]
    norm_num [f1, f2, g2]
  have g3 : g 3 = 2 := by
    rw [G 3 (by decide)]
    norm_num [f2, f3, g0, g1]
  have f4 : f 4 = 3 := by
    rw [F 4 (by decide)]
    norm_num [f1, f3, g3]
  have g4 : g 4 = 2 := by
    rw [G 4 (by decide)]
    norm_num [f3, f4, g1]
  have f5 : f 5 = 4 := by
    rw [F 5 (by decide)]
    norm_num [f2, f4, g4]
  have g5 : g 5 = 3 := by
    rw [G 5 (by decide)]
    norm_num [f4, f5, g1, g2]
  intro m hm
  interval_cases m <;> omega

/-- If both lookups for g(n-1) were at most one, f(n-1) would be
at least n-2 but also equal to 1 + g(n-2). -/
private theorem previous (f g : ℕ → ℕ)
    (f0 : f 0 = 1) (f1 : f 1 = 1)
    (hp : ∀ m, 1 ≤ f m ∧ 1 ≤ g m)
    (F : ∀ m, 2 ≤ m → f m = f (m - f (m-1)) + g (m-1))
    (G : ∀ m, 2 ≤ m → g m = g (m - f m) + g (m - f (m-1)))
    (n : ℕ) (hn : 6 ≤ n) (hb : 20 * g (n-2) ≤ 9 * (n-2) + 22) :
    3 ≤ g (n-1) := by
  have two (k : ℕ) (hk : 2 ≤ k) : 2 ≤ g k := by
    rw [G k hk]
    exact Nat.add_le_add (hp _).2 (hp _).2
  have hg := G (n-1) (by omega)
  have hf := F (n-1) (by omega)
  rw [show n-1-1 = n-2 by omega] at hg hf
  have hj := (hp (n-1-f (n-1))).2
  have hk := (hp (n-1-f (n-2))).2
  by_cases h : 2 ≤ n-1-f (n-1)
  · have := two _ h
    omega
  by_cases k : 2 ≤ n-1-f (n-2)
  · have := two _ k
    omega
  have ht : f (n-1-f (n-2)) = 1 := by
    rcases (show n-1-f (n-2) = 0 ∨ n-1-f (n-2) = 1 by omega) with e | e
    · rw [e, f0]
    · rw [e, f1]
  omega

/-- Propagate the linear bound, treating a truncated first lookup separately. -/
private theorem propagate (f g : ℕ → ℕ) (g0 : g 0 = 1)
    (hp : ∀ m, 1 ≤ f m ∧ 1 ≤ g m)
    (F : ∀ m, 2 ≤ m → f m = f (m - f (m-1)) + g (m-1))
    (G : ∀ m, 2 ≤ m → g m = g (m - f m) + g (m - f (m-1)))
    (n : ℕ) (hn : 6 ≤ n) (ih : ∀ m, m < n → 20 * g m ≤ 9 * m + 22)
    (step : 20 * g (n - f (n-1)) ≤ 9 * f n) : 20 * g n ≤ 9 * n + 22 := by
  have eq := G n (by omega)
  by_cases h : f n ≤ n
  · have := ih _ (Nat.sub_lt (by omega : 0 < n) (hp n).1)
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : n ≤ f n), g0] at eq
  have hprev : 3 ≤ f (n-1) := by
    rw [F (n-1) (by omega), G (n-1-1) (by omega)]
    exact Nat.add_le_add (hp _).1 (Nat.add_le_add (hp _).2 (hp _).2)
  have := ih _ (Nat.sub_lt (by omega : 0 < n) (hp (n-1)).1)
  omega

/-- The estimates actually give the desired bound from six onward.
At five the inequality fails, since f(5)=4 and g(5-f(4))=2. -/
theorem strong_bound (low : H1) (high : H2) (f g : ℕ → ℕ)
    (f0 : f 0 = 1) (f1 : f 1 = 1) (g0 : g 0 = 1) (g1 : g 1 = 1)
    (hp : ∀ m, 1 ≤ f m ∧ 1 ≤ g m)
    (F : ∀ m, 2 ≤ m → f m = f (m - f (m-1)) + g (m-1))
    (G : ∀ m, 2 ≤ m → g m = g (m - f m) + g (m - f (m-1))) :
    ∀ n, 20 * g n ≤ 9 * n + 22 ∧ (6 ≤ n → 20 * g (n - f (n-1)) ≤ 9 * f n) := by
  let t := fun x : ℕ => x - f (x-1)
  let L := fun x : ℕ => if t x < 6 then (0 : ℤ) else
    9 * (g (x-1) : ℤ) - 20 * (g (t x - f (t x)) : ℤ)
  let V := fun x : ℕ => if x < 6 then (0 : ℤ) else
    9 * (f x : ℤ) - 20 * (g (t x) : ℤ)
  have ht (x : ℕ) : t x ≤ x := Nat.sub_le _ _
  have base := small f g f0 f1 g0 g1 F G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 6
    · exact ⟨(base n hs).1, fun hn => (hs.not_ge hn).elim⟩
    have hn : 6 ≤ n := by omega
    have edge (x : ℕ) (hx : x ≤ n) : L x + V (t x) ≤ V x := by
      by_cases ha : x < 6
      · have hb := lt_of_le_of_lt (ht x) ha
        simp only [L, V, if_pos ha, if_pos hb, add_zero, le_refl]
      have ff : f x = f (t x) + g (x-1) := F x (by omega)
      by_cases hb : t x < 6
      · have prev := previous f g f0 f1 hp F G x (by omega)
          (ih (x-2) (by omega)).1
        have b := (base _ hb).2
        simp only [L, V, if_pos hb, if_neg ha]
        omega
      have gg : g (t x) = g (t x - f (t x)) + g (t (t x)) := G (t x) (by omega)
      simp only [L, V, if_neg hb, if_neg ha]
      omega
    have pre (x : ℕ) (hx : x < n) : 0 ≤ V x := by
      by_cases he : x < 6
      · simp [V, he]
      have hi : 20 * g (t x) ≤ 9 * f x := (ih x hx).2 (by omega)
      simp only [V, if_neg he]
      omega
    have hv := four_steps t L V n (23 * (g (t (t n)-1) : ℤ)) ht
      (Nat.sub_lt (by omega : 0 < n) (hp (n-1)).1) edge pre
      (low f g f0 f1 g0 g1 hp F G n hn) (high f g f0 f1 g0 g1 hp F G n hn)
    simp only [V, if_neg hs] at hv
    have step : 20 * g (t n) ≤ 9 * f n := by omega
    exact ⟨propagate f g g0 hp F G n hn (fun m hm => (ih m hm).1) step, fun _ => step⟩

theorem main : H1 → H2 → OMA.R_oeis_a274055_R1_H2_R1.H1 := by
  intro low high f g f0 f1 g0 g1 hp F G n hn
  exact (strong_bound low high f g f0 f1 g0 g1 hp F G n).2 (by omega)

end OMA.R_oeis_a274055_R1_H2_R1_H1_R1
