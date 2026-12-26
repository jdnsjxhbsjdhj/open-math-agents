import OMAReductions.R_Erdos218_erdos_218_variants_le_R2

/-!
Split the square of small gaps into two rectangles at each successive grid
line and a strip along the diagonal. Only the rectangles need cancellation.
The diagonal estimate concerns unsigned counts of triples of primes with
nearly equal spacings and can use upper bounds alone.
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R2_H1_R1

open Filter Finset
noncomputable section

/-- An unsigned concentration bound at some fixed positive resolution. -/
def H1 : Prop :=
  let g := fun (n : ℕ) => (primeGap n : ℝ)
  let t := fun (N : ℕ) => 1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let closePair := fun (d x y : ℝ) => if |x - y| ≤ d then (1 : ℝ) else 0

  ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧ ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ range N, if max (g n) (g (n+1)) ≤ t N then
      closePair (t N / k) (g n) (g (n+1)) else 0) < ε * N

/-- Reflection symmetry for a single pair of disjoint adjacent intervals. -/
def H2 : Prop :=
  let g := fun (n : ℕ) => (primeGap n : ℝ)
  let t := fun (N : ℕ) => 1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let box := fun (a b x y : ℝ) => if x ≤ a ∧ a < y ∧ y ≤ b then (1 : ℝ) else 0

  ∀ k i : ℕ, 0 < i → i < k → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    let d := t N / k
    let a := i * d
    |∑ n ∈ range N, (box a (a+d) (g n) (g (n+1)) -
      box a (a+d) (g (n+1)) (g n))| < ε * N

lemma step (a d x y : ℝ) (hd : 0 ≤ d) :
  let closePair := fun (d x y : ℝ) => if |x - y| ≤ d then (1 : ℝ) else 0
  let box := fun (a b x y : ℝ) => if x ≤ a ∧ a < y ∧ y ≤ b then (1 : ℝ) else 0
  let score := fun (a x y : ℝ) => if max x y ≤ a then (if x ≤ y then (1 : ℝ) else -1) else 0
  let err := fun (a d x y : ℝ) => if max x y ≤ a then closePair d x y else 0

  |score (a+d) x y - score a x y -
      (box a (a+d) x y - box a (a+d) y x)| ≤
      err (a+d) d x y - err a d x y := by
  intro closePair box score err
  unfold score err box closePair
  by_cases h : max x y ≤ a
  · have h' := h.trans (le_add_of_nonneg_right hd)
    obtain ⟨hx, hy⟩ := max_le_iff.mp h
    simp only [if_pos h, if_pos h', not_lt.mpr hx, not_lt.mpr hy, false_and,
      and_false, if_false, sub_self, abs_zero, le_refl]
  rw [if_neg h, if_neg h]
  by_cases hb : max x y ≤ a+d
  · rw [if_pos hb, if_pos hb]
    obtain ⟨hx, hy⟩ := max_le_iff.mp hb
    rw [max_le_iff] at h
    simp only [hx, hy, and_true, sub_zero]
    split_ifs <;> rw [abs_le] <;> constructor <;> grind [abs_le]
  · rw [if_neg hb, if_neg hb]
    rw [max_le_iff] at hb
    split_ifs <;> norm_num <;> grind

lemma grid (h₂ : H2) (k i : ℕ) (hi : 0 < i) (hik : i ≤ k)
    (ε : ℝ) (he : 0 < ε) :
  let g := fun (n : ℕ) => (primeGap n : ℝ)
  let t := fun (N : ℕ) => 1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let closePair := fun (d x y : ℝ) => if |x - y| ≤ d then (1 : ℝ) else 0
  let box := fun (a b x y : ℝ) => if x ≤ a ∧ a < y ∧ y ≤ b then (1 : ℝ) else 0
  let score := fun (a x y : ℝ) => if max x y ≤ a then (if x ≤ y then (1 : ℝ) else -1) else 0
  let err := fun (a d x y : ℝ) => if max x y ≤ a then closePair d x y else 0
  ∀ᶠ N : ℕ in atTop,
    let d := t N / k
    |∑ n ∈ range N, score (i*d) (g n) (g (n+1))| ≤
      (∑ n ∈ range N, err (i*d) d (g n) (g (n+1))) + ε*N := by
  intro g t closePair box score err
  induction i generalizing ε with
  | zero => omega
  | succ i ih =>
    by_cases hi' : i = 0
    · subst i
      filter_upwards with N
      simp only [Nat.zero_add, Nat.cast_one, one_mul]
      refine (abs_sum_le_sum_abs _ _).trans (le_add_of_le_of_nonneg
        (sum_le_sum fun n _ => ?_) (by positivity))
      have hx : 0 ≤ g n := Nat.cast_nonneg _
      have hy : 0 ≤ g (n+1) := Nat.cast_nonneg _
      unfold score err closePair
      split
      · next h =>
          obtain ⟨h₁,h₂'⟩ := max_le_iff.mp h
          rw [if_pos (abs_le.mpr ⟨by linarith, by linarith⟩)]
          split <;> norm_num
      · simp
    have hip : 0 < i := by omega
    filter_upwards [ih hip (by omega) (ε/2) (by positivity),
      h₂ k i hip (by omega) (ε/2) (by positivity)] with N hp hq
    let d := t N / k
    let a := i*d
    have hd : 0 ≤ d := by unfold d t g; positivity
    have hr := (abs_sum_le_sum_abs  
      (fun n => score (a+d) (g n) (g (n+1)) - score a (g n) (g (n+1)) -
        (box a (a+d) (g n) (g (n+1)) - box a (a+d) (g (n+1)) (g n)) ) (range N)).trans
        (sum_le_sum fun n _ => step a d (g n) (g (n+1)) hd)
    change |∑ n ∈ range N, score a (g n) (g (n+1))| ≤ (∑ n ∈ range N, err a d (g n) (g (n+1))) + ε/2*N at hp
    change |∑ n ∈ range N, (box a (a+d) (g n) (g (n+1)) - box a (a+d) (g (n+1)) (g n))| < ε/2*N at hq
    simp only [sum_sub_distrib] at hr hq
    simp only [Nat.cast_succ, add_mul, one_mul]
    rw [abs_le] at hp hr ⊢
    rw [abs_lt] at hq
    constructor <;> linarith only [hp, hq, hr]

theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R2.H1 := by
  intro h₁ h₂
  let g := fun (n : ℕ) => (primeGap n : ℝ)
  let t := fun (N : ℕ) => 1 + (∑ n ∈ range N, (g n + g (n + 1))) / (2 * (N : ℝ))
  let closePair := fun (d x y : ℝ) => if |x - y| ≤ d then (1 : ℝ) else 0
  let score := fun (a x y : ℝ) => if max x y ≤ a then (if x ≤ y then (1 : ℝ) else -1) else 0
  let err := fun (a d x y : ℝ) => if max x y ≤ a then closePair d x y else 0
  intro ε he
  obtain ⟨k,hk,hc⟩ := h₁ (ε/2) (by positivity)
  filter_upwards [hc, grid h₂ k k hk le_rfl (ε/2) (by positivity)] with N hc' hg
  change |∑ n ∈ range N, score (k*(t N/k)) (g n) (g (n+1))| ≤ (∑ n ∈ range N, err (k*(t N/k)) (t N/k) (g n) (g (n+1))) + ε/2*N at hg
  rw [mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)] at hg
  change |∑ n ∈ range N, score (t N) (g n) (g (n+1))| < ε*N
  apply lt_of_le_of_lt hg
  change (∑ n ∈ range N, err (t N) (t N/k) (g n) (g (n+1))) < ε/2*N at hc'
  linarith only [hc']

end
end OMA.R_Erdos218_erdos_218_variants_le_R2_H1_R1
