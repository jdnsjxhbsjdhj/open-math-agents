import OMAStatements.S_oeis_a348299

-- Credit: @StarrySky123123 (shortening)
-- Credit: @npnelson (first proof), @yasar11732 (previous shortening)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d90fb4afeb5904c05970d6fd7ed4fbe1d143c91/proofs/oeis-a348299.lean (via LTS Wiki)
-- Source: https://kskedlaya.org/putnam-archive/2020s.pdf (B6, first solution, run decomposition)

/-! # Zeros of the signed Beatty walk

Keep the earlier proof's endpoint identity. The two indices immediately
after each endpoint lie in the next run, so one is even. This lifts any
zero to a larger one without a separate coverage theorem.
-/

open OMA.S_oeis_a348299

namespace OMA.A348299

noncomputable def α : ℝ := Real.sqrt 2 - 1
noncomputable def f (n : ℕ) := ⌊(n : ℝ) * α⌋₊
/-- The endpoint just before run j. -/
noncomputable def b (j : ℕ) := 2 * j + f j

theorem alphaFacts : 0 < α ∧ α < 1 ∧ (2 + α) * α = 1 := by
  have := Real.sqrt_nonneg (2 : ℝ)
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold α
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem floorStep (n : ℕ) : f (n + 1) = f n ∨ f (n + 1) = f n + 1 := by
  obtain ⟨ha, h1, _⟩ := alphaFacts
  suffices f n ≤ f (n + 1) ∧ f (n + 1) ≤ f n + 1 by omega
  unfold f
  rw [← Nat.floor_add_one (by positivity)]
  constructor <;> apply Nat.floor_mono <;> push_cast <;> linarith

/-- The strict cut at j / α can never fall on an integer for positive j. -/
theorem cut (n j : ℕ) (hj : 0 < j) : f n < j ↔ n ≤ b j := by
  obtain ⟨ha, _, inv⟩ := alphaFacts
  have irr : Irrational (2 + α) := by
    simpa [α] using (irrational_sqrt_two.sub_natCast 1).natCast_add 2
  unfold b f
  rw [Nat.floor_lt' hj.ne', add_comm (2 * j), ← Nat.floor_add_natCast (by positivity),
    Nat.le_floor_iff (by positivity),
    show (j : ℝ) * α + ↑(2 * j) = j * (2 + α) by push_cast; ring]
  calc
    _ ↔ (n : ℝ) < j * (2 + α) := by
      conv_rhs => rw [← mul_lt_mul_iff_left₀ ha, mul_assoc, inv, mul_one]
    _ ↔ _ := ⟨le_of_lt, fun h => h.lt_of_ne ((irr.natCast_mul hj.ne').ne_nat n).symm⟩

theorem inRun (n j : ℕ) (hn : 0 < n) :
    f n = j ↔ b j < n ∧ n ≤ b (j + 1) := by
  have := cut n (j + 1) (by omega)
  by_cases hj : j = 0
  · have : b j = 0 := by simp [hj, b, f]
    omega
  · have := cut n j (by omega)
    omega

theorem recP (n : ℕ) : P (n + 1) = P n + (-1) ^ f (n + 1) := by
  unfold P
  rw [Finset.sum_Icc_succ_top (by omega)]
  rfl

theorem runValue (j n : ℕ) (l : b j ≤ n) (u : n ≤ b (j + 1)) :
    P n = P (b j) + ((n : ℤ) - b j) * (-1) ^ j := by
  induction n, l using Nat.le_induction with
  | base => simp
  | succ n l ih =>
    rw [recP, (inRun (n + 1) j (by omega)).2 ⟨by omega, u⟩, ih (by omega)]
    push_cast
    ring

/-- The smaller walk advances by one step exactly when the run has length three. -/
theorem endpoint (j : ℕ) : P (b j) = P (f j) + 1 - (-1) ^ j := by
  induction j with
  | zero => simp [b, f]
  | succ j ih =>
    have s := floorStep j
    rw [runValue j _ (by unfold b; omega) le_rfl, ih, pow_succ]
    rcases s with h | h
    · unfold b
      rw [h]
      push_cast
      ring
    · have eq : j = b (f j + 1) := by
        have := cut j (f j + 1) (by omega)
        have := cut (j + 1) (f j + 1) (by omega)
        omega
      have sign : (-1 : ℤ) ^ j = (-1) ^ f (f j + 1) := by
        calc
          _ = (-1 : ℤ) ^ b (f j + 1) := by rw [← eq]
          _ = _ := by simp [b, pow_add, pow_mul]
      unfold b
      rw [h, recP, ← sign]
      push_cast
      ring

end OMA.A348299

open OMA.A348299

theorem OMA.solution : type_of% @OMA.S_oeis_a348299.main := by
  constructor
  · intro fin
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image _ id fin ⟨0, show P 0 = 0 by simp [P]⟩
    -- Take the first even index strictly after b m.
    let r := b m / 2 + 1
    have s := floorStep m
    have he : f (2 * r) = m :=
      (inRun (2 * r) m (by dsimp [r]; omega)).2 (by dsimp [r, b]; omega)
    have hz : P (b (2 * r)) = 0 := by
      change P m = 0 at hm
      simp [endpoint, he, hm, pow_mul]
    have bound : b (2 * r) ≤ m := hmax _ hz
    unfold b at bound
    omega
  · suffices ∀ n, 0 ≤ P n ∧ (P n = 0 → 4 ∣ n) from fun n => (this n).2
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, P]
      let j := f n
      obtain ⟨l, u⟩ := (inRun n j (by omega)).1 rfl
      have w := runValue j n l.le u
      have s := floorStep j
      have bj : b j = 2 * j + f j := rfl
      have bk : b (j + 1) = 2 * (j + 1) + f (j + 1) := rfl
      rcases Nat.even_or_odd j with e | o
      · -- An increasing run is strictly positive past its left endpoint.
        rw [endpoint, e.neg_one_pow] at w
        have := ih (f j) (by omega)
        omega
      · -- A decreasing run can reach zero only at its right endpoint.
        have t := runValue j _ (l.le.trans u) le_rfl
        rw [endpoint (j + 1), pow_succ, o.neg_one_pow] at t
        rw [o.neg_one_pow] at w
        obtain ⟨r, hr⟩ := o
        have := ih (f (j + 1)) (by omega)
        omega
