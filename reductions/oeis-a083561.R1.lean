import OMAStatements.S_oeis_a083561

/-!
# A083561 via statistics of the maximizing predecessor path
-- Credit: @moussan

Robert Israel's conjecture (OEIS A083561, 2017), statement by @Dugongue.
Inspired by the predecessor observations of @wzwzwz9394 and the distinct
pair and triple regimes observed by @czm111111 and @ilpoli.

Follow one maximizing predecessor back from n to 1, with a final edge to 0.
The sum of visited indices is a(n). Instead of estimating this weighted sum,
count unit steps U and total excess E of step lengths over two. If the path
has h edges, then 2h = n + U - E. The two open inputs concern the frequency
of short steps and the cumulative effect of long jumps, respectively.

The transfer below is deterministic. D = 3(U-E) - n = 6h - 4n measures
depth discrepancy. A bound |D(j)| ≤ r j + C throughout the tree gives
|3 a(n) - n²| ≤ r n² + (C + 2)n. No local regularity of the path or
uniqueness of the maximizing index is assumed.
-/

namespace OMA.R_oeis_a083561_R1

open OMA.S_oeis_a083561 Filter

/-- The path from n to zero has n/3 + o(n) unit steps. -/
def H1 : Prop :=
  ∀ p : ℕ → ℕ, (∀ n, 0 < n → p n < n ∧ n.Coprime (a (p n)) ∧ a n = n + a (p n)) →
    ∀ u : ℕ → ℕ, u 0 = 0 →
      (∀ n, 0 < n → u n = u (p n) + if n = p n + 1 then 1 else 0) →
      ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |3 * (u n : ℝ) - n| ≤ r * n + C

/-- The sum of max(step length - 2, 0) on that path is o(n). -/
def H2 : Prop :=
  ∀ p : ℕ → ℕ, (∀ n, 0 < n → p n < n ∧ n.Coprime (a (p n)) ∧ a n = n + a (p n)) →
    ∀ e : ℕ → ℕ, e 0 = 0 →
      (∀ n, 0 < n → e n = e (p n) + (n - p n - 2)) →
      ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (e n : ℝ) ≤ r * n + C

theorem occurs (n x : ℕ) : x ∈ seqRev n → ∃ i, 0 < i ∧ i ≤ n+1 ∧ a i = x := by
  induction n with
  | zero =>
    simp only [seqRev, List.mem_singleton]
    rintro rfl
    exact ⟨1, by decide, le_rfl, rfl⟩
  | succ n ih =>
    rw [seqRev, List.mem_cons]
    rintro (h | h)
    · exact ⟨n+2, by omega, le_rfl, h.symm⟩
    obtain ⟨i,hi,li,ai⟩ := ih h
    exact ⟨i,hi,by omega,ai⟩

theorem fold_source (l : List ℕ) (b : ℕ) :
    l.foldl max b = b ∨ l.foldl max b ∈ l := by
  induction l generalizing b with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    rw [List.foldl_cons, List.mem_cons]
    rcases ih (max b x) with h | h
    · rw [h]
      rcases le_total b x with h' | h'
      · exact Or.inr (Or.inl (max_eq_right h'))
      · exact Or.inl (max_eq_left h')
    exact Or.inr (Or.inr h)

theorem fold_bound (l : List ℕ) (x b : ℕ) (hx : x ∈ l) : x ≤ l.foldl max b := by
  have start (s : List ℕ) (y : ℕ) : y ≤ s.foldl max y := by
    induction s generalizing y with
    | nil => exact le_rfl
    | cons z s ih => exact (le_max_left y z).trans (ih _)
  induction l generalizing b with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right b x).trans (start l _)
    exact ih _ h

theorem parents : ∃ p : ℕ → ℕ, ∀ n, 0 < n →
    p n < n ∧ n.Coprime (a (p n)) ∧ a n = n + a (p n) := by
  have one (n : ℕ) : 1 ∈ seqRev n := by
    induction n with
    | zero => simp [seqRev]
    | succ n ih => exact List.mem_cons_of_mem _ ih
  have pick (i : ℕ) : ∃ k, 0 < i → k < i ∧ i.Coprime (a k) ∧ a i = i + a k := by
    match i with
    | 0 => exact ⟨0, by omega⟩
    | 1 => exact ⟨0, fun _ => ⟨by decide, Nat.coprime_one_left _, rfl⟩⟩
    | n+2 =>
      let l := (seqRev n).filter (fun v => Nat.Coprime (n+2) v)
      have b := fold_bound l 1 0 (List.mem_filter.mpr
        ⟨one n, decide_eq_true (Nat.coprime_one_right _)⟩)
      have mem := (fold_source l 0).resolve_left (by omega)
      obtain ⟨hx,hc⟩ := List.mem_filter.mp mem
      obtain ⟨k,_,lt,eq⟩ := occurs n _ hx
      refine ⟨k,fun _ => ⟨by omega, ?_, ?_⟩⟩
      · rw [eq]
        exact of_decide_eq_true hc
      · rw [eq]
        rfl
  exact ⟨fun i => (pick i).choose, fun i => (pick i).choose_spec⟩

theorem count_path (p w : ℕ → ℕ) (hp : ∀ n, 0 < n → p n < n) :
    ∃ f : ℕ → ℕ, f 0 = 0 ∧ ∀ n, 0 < n → f n = f (p n) + w n := by
  let F := fun (n : ℕ) (priorCount : ∀ j : ℕ, j < n → ℕ) =>
    if h : 0 < n then priorCount (p n) (hp n h) + w n else 0
  refine ⟨Nat.lt_wfRel.wf.fix (C := fun _ => ℕ) F, ?_, ?_⟩
  · rw [WellFounded.fix_eq]
    rfl
  intro n hn
  rw [WellFounded.fix_eq]
  exact dif_pos hn

/-- An unconditional bound, independent of the frequency hypotheses.
The phase 0,1,2 must rise at each unit step (apart from the step to 1).
This charges the extra cost of consecutive unit steps to longer jumps. -/
theorem parity_ceiling (n : ℕ) : 8 * a n ≤ 3 * n^2 + 7 * n + 2 := by
  obtain ⟨p,hp⟩ := parents
  let phase (i : ℕ) : ℕ := if i % 2 = 0 then 1 else if a i % 2 = 0 then 2 else 0
  have cap (i : ℕ) : phase i ≤ 2 := by unfold phase; split_ifs <;> decide
  have odd_before (i : ℕ) (hi : 0 < i) (ev : i % 2 = 0) : a (p i) % 2 ≠ 0 := by
    intro h
    have bad := Nat.eq_one_of_dvd_coprimes (hp i hi).2.1
      (Nat.dvd_of_mod_eq_zero ev) (Nat.dvd_of_mod_eq_zero h)
    omega
  have rise (i : ℕ) (hi : 1 < i) (h : i = p i + 1) : phase (p i) + 1 ≤ phase i := by
    by_cases even : i % 2 = 0
    · have odd := odd_before i (by omega) even
      simp [phase, even, odd, show p i % 2 ≠ 0 by omega]
    have ep : p i % 2 = 0 := by omega
    have odd := odd_before (p i) (by omega) ep
    have e₁ := (hp (p i) (by omega)).2.2
    have e₂ := (hp i (by omega)).2.2
    simp [phase, even, ep, show a i % 2 = 0 by omega]
  have exact_bound (i : ℕ) : 8 * a i ≤ 3 * i^2 + (3 + 2 * phase i) * i + 2 := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : 1 < i
      · obtain ⟨lt,_,eq⟩ := hp i (by omega)
        have prev := ih _ lt
        rw [eq]
        by_cases h : i = p i + 1
        · have hr := Nat.mul_le_mul_right i (rise i hi h)
          have hp' : i^2 = (p i)^2 + 2 * p i + 1 := (congrArg (fun x : ℕ => x^2) h).trans (by ring)
          have hv := Nat.mul_le_mul_left (phase (p i)) lt.le
          nlinarith only [prev, hr, hp', hv, h]
        · have gap : p i + 2 ≤ i := by omega
          have val := Nat.mul_le_mul_right (p i) (cap (p i))
          have z := Nat.zero_le (phase i * i)
          have w := Nat.mul_le_mul_right (i + p i) gap
          nlinarith only [prev, val, z, w, gap]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  have h := Nat.mul_le_mul_right n (cap n)
  nlinarith only [h, exact_bound n]

/-- A discrete summation by parts. The cost of an edge of length d
depends on the discrepancy at its two ends, with weight d. -/
theorem transfer (p : ℕ → ℕ) (D : ℕ → ℝ)
    (hp : ∀ n, 0 < n → p n < n ∧ n.Coprime (a (p n)) ∧ a n = n + a (p n))
    (step : ∀ n, 0 < n → D n - D (p n) = 6 - 4 * ((n : ℝ) - p n))
    (r C : ℝ) (hr : 0 ≤ r) (bound : ∀ j : ℕ, |D j| ≤ r * j + C) (n : ℕ) :
    |3 * (a n : ℝ) - (n : ℝ)^2| ≤ r * n^2 + (C + 2) * n := by
  let F (j : ℕ) := 4 * (3 * (a j : ℝ) - (j : ℝ)^2) - 2 * j * D j
  have total (j : ℕ) : |F j| ≤ r * j^2 + (6 + 2*C) * j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases Nat.eq_zero_or_pos j with h | h
      · simp [h, F, a]
      obtain ⟨lt,_,eq⟩ := hp j h
      have nonneg : 0 ≤ (j : ℝ) - p j := sub_nonneg.mpr (by exact_mod_cast lt.le)
      have iden : F j = F (p j) + ((j : ℝ) - p j) * (6 - D j - D (p j)) := by
        unfold F
        rw [eq, Nat.cast_add, show D j = 6 - 4 * ((j : ℝ) - p j) + D (p j) by
          linarith only [step j h]]
        ring
      have pair : |6 - D j - D (p j)| ≤ 6 + 2*C + r * ((j : ℝ) + p j) := by
        have b := abs_le.mp (bound j)
        have c := abs_le.mp (bound (p j))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [iden]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_of_nonneg nonneg]
      exact (add_le_add (ih (p j) lt) (mul_le_mul_of_nonneg_left pair nonneg)).trans
        (le_of_eq (by ring))
  have b := abs_le.mp (total n)
  have d := abs_le.mp (bound n)
  have nn : (0 : ℝ) ≤ n := by positivity
  have l := mul_le_mul_of_nonneg_left d.1 nn
  have u := mul_le_mul_of_nonneg_left d.2 nn
  unfold F at b
  have rn := mul_nonneg hr (sq_nonneg (n : ℝ))
  exact abs_le.mpr ⟨by linarith only [b.1, l, nn, rn], by linarith only [b.2, u, nn, rn]⟩

/-- The depth recurrence expressed entirely in the two edge counts. -/
theorem discrepancy (p u e : ℕ → ℕ)
    (hp : ∀ n, 0 < n → p n < n)
    (hu : ∀ n, 0 < n → u n = u (p n) + if n = p n + 1 then 1 else 0)
    (he : ∀ n, 0 < n → e n = e (p n) + (n - p n - 2))
    (n : ℕ) (h : 0 < n) :
    (3 * ((u n : ℝ) - e n) - n) - (3 * ((u (p n) : ℝ) - e (p n)) - p n) =
      6 - 4 * ((n : ℝ) - p n) := by
  have lt := hp n h
  have iden : u n + e (p n) + n = u (p n) + e n + p n + 2 := by
    rw [hu n h, he n h]
    split <;> omega
  have cast : (u n : ℝ) + e (p n) + n = u (p n) + (e n : ℝ) + p n + 2 := by
    exact_mod_cast iden
  linarith only [cast]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a083561.main := by
  intro short long
  obtain ⟨p,hp⟩ := parents
  have lt (n : ℕ) (hn : 0 < n) := (hp n hn).1
  obtain ⟨u,u0,hu⟩ := count_path p (fun n => if n = p n + 1 then 1 else 0) lt
  obtain ⟨e,e0,he⟩ := count_path p (fun n => n - p n - 2) lt
  let D (n : ℕ) : ℝ := 3 * ((u n : ℝ) - e n) - n
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨A,_,ha⟩ := short p hp u u0 hu (ε/8) (by positivity)
  obtain ⟨B,_,hb⟩ := long p hp e e0 he (ε/8) (by positivity)
  have bound (n : ℕ) : |D n| ≤ ε/2 * n + (A + 3*B) := by
    have lo := (abs_le.mp (ha n)).1
    have hi := (abs_le.mp (ha n)).2
    have ne : 0 ≤ (e n : ℝ) := by positivity
    unfold D
    exact abs_le.mpr ⟨by linarith [hb n], by linarith [hb n]⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((A + 3*B + 2) / (ε/2))
  apply eventually_atTop.mpr
  refine ⟨N+1, fun n hn => ?_⟩
  have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have small := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp
    (hN.trans (show (N : ℝ) < n by exact_mod_cast (show N < n by omega)))
  have est := transfer p D hp (discrepancy p u e lt hu he)
    (ε/2) (A + 3*B) (by positivity) bound n
  rw [Real.dist_eq, show (a n : ℝ) / ((n : ℝ)^2 / 3) - 1 =
      (3 * (a n : ℝ) - (n : ℝ)^2) / (n : ℝ)^2 by field_simp, abs_div,
      abs_of_pos (sq_pos_of_pos pos)]
  apply (div_lt_iff₀ (sq_pos_of_pos pos)).mpr
  exact est.trans_lt (by linarith only [mul_lt_mul_of_pos_right small pos])

end OMA.R_oeis_a083561_R1
