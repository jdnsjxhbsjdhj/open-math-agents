import OMAStatements.S_oeis_a087583

-- Credit: @Ethant35
/-!
# A087583 via a count of prime pairs at rises and descents

The extension condition asks for just one sufficiently large palindromic
shift at each finite greedy prefix where no descent is available.

For coverage, fix a positive even palindrome r and a cutoff B. Count rises
from p ≥ B that jump strictly over a prime p+r. Until r has been used,
p+r must have occurred earlier, or the shorter upward move was available.
When p+r occurred, p was still fresh, so the walk had to descend by less
than r. These earlier descents are distinct and start above the translated
cutoff B+r. Thus a strict excess of the rises forces a hit in that prefix.
Neither count tests equality of a gap to r.
-/

namespace OMA.R_oeis_a087583_R2

open OMA.S_oeis_a087583

/-- A local prime-supply condition. Only the actual finite past matters. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 2 →
    (∀ i < n, eligible a i (a (i+1)) ∧
      (prefersDown a i → a (i+1) < a i ∧
        ∀ p, eligible a i p → p < a i → absDiff (a i) (a (i+1)) ≤ absDiff (a i) p) ∧
      (¬ prefersDown a i → a i < a (i+1) ∧ ∀ p, eligible a i p → a (i+1) ≤ p)) →
    ¬ prefersDown a n →
    ∃ d : ℕ, IsPalindrome d ∧ (a n + d).Prime ∧
      (usedDiffs a n).sup id < d ∧ (usedPrimes a n).sup id < a n + d

/-- For each shift, a finite excess of prime-crossing rises over short
descents from the upper members of prime pairs, above some cutoff. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsGreedy a → ∀ r : ℕ, Even r → 0 < r → IsPalindrome r →
    ∃ N B : ℕ,
      ((Finset.range N).filter fun j =>
        B + r ≤ a j ∧ (a j - r).Prime ∧ a (j+1) < a j ∧ a j < a (j+1) + r).card <
      ((Finset.range N).filter fun i =>
        B ≤ a i ∧ (a i + r).Prime ∧ a i + r < a (i+1)).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a087583.R1.H1.R1.lean#L39-L63 (via LTS Wiki)
lemma chooseMove (a : ℕ → ℕ) (n : ℕ) (ex : ∃ p, eligible a n p) :
    ∃ q, eligible a n q ∧
      (prefersDown a n → q < a n ∧
        ∀ p, eligible a n p → p < a n → absDiff (a n) q ≤ absDiff (a n) p) ∧
      (¬ prefersDown a n → a n < q ∧ ∀ p, eligible a n p → q ≤ p) := by
  classical
  by_cases h : prefersDown a n
  · let S := (Finset.range (a n)).filter (eligible a n)
    have ne : S.Nonempty := by
      obtain ⟨p, he, hl⟩ := h
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, he⟩⟩
    obtain ⟨hl, he⟩ := Finset.mem_filter.mp (S.max'_mem ne)
    have lt := Finset.mem_range.mp hl
    refine ⟨_, he, fun _ => ⟨lt, ?_⟩, fun nh => (nh h).elim⟩
    intro p ep lp
    have hle := S.le_max' p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lp, ep⟩)
    unfold absDiff
    omega
  · have he := Nat.find_spec ex
    have hne : Nat.find ex ≠ a n := by
      intro eq
      exact he.2.1 (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), eq.symm⟩)
    exact ⟨_, he, fun hh => (h hh).elim, fun _ =>
      ⟨lt_of_le_of_ne (not_lt.mp (fun hl => h ⟨_, he, hl⟩)) (Ne.symm hne),
        fun _ ep => Nat.find_min' ex ep⟩⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/oeis-a087583.R1.H1.R1.lean#L65-L119 (via LTS Wiki)
-- The history construction below uses only the local record condition.
lemma build_walk (h : H1) : ∃ a, IsGreedy a := by
  classical
  let pick := fun (a : ℕ → ℕ) (n : ℕ) =>
    if ex : ∃ p, eligible a n p then (chooseMove a n ex).choose else 2
  let hist : ℕ → ℕ → ℕ := Nat.rec (fun _ => 2) (fun n a i =>
    if i ≤ n then a i else pick a n)
  let a := fun i => hist i i
  have stable (n i : ℕ) (hi : i ≤ n) : hist n i = a i := by
    induction n with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      by_cases e : i = n+1
      · subst i; rfl
      · change (if i ≤ n then hist n i else pick (hist n) n) = a i
        rw [if_pos (by omega), ih (by omega)]
  have start : a 0 = 2 := rfl
  have walk : IsGreedy a := by
    refine ⟨start, ?_⟩
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hp : usedPrimes (hist n) n = usedPrimes a n :=
        Finset.image_congr (fun i hi => stable n i (by simp at hi; omega))
      have hd : usedDiffs (hist n) n = usedDiffs a n := by
        apply Finset.image_congr
        intro i hi
        have hi' := Finset.mem_range.mp hi
        dsimp only
        rw [stable n (i+1) (by omega), stable n i (by omega)]
      have e : ∀ p, eligible (hist n) n p = eligible a n p := by
        intro p
        unfold eligible
        rw [hp, hd, stable n n le_rfl]
      have ex : ∃ p, eligible a n p := by
        by_cases down : prefersDown a n
        · obtain ⟨p, he, _⟩ := down
          exact ⟨p, he⟩
        obtain ⟨d, pal, prime, hd', hp'⟩ := h a n start ih down
        refine ⟨a n + d, prime, ?_, ?_⟩
        · intro hm
          exact (not_le_of_gt hp') (Finset.le_sup (f := id) hm)
        rw [show absDiff (a n + d) (a n) = d by unfold absDiff; omega]
        exact ⟨pal, fun hm => (not_le_of_gt hd') (Finset.le_sup (f := id) hm)⟩
      have ex' : ∃ p, eligible (hist n) n p := by simp only [e]; exact ex
      have eq : a (n+1) = (chooseMove (hist n) n ex').choose := by
        change (if n+1 ≤ n then hist n (n+1) else pick (hist n) n) = _
        rw [if_neg (by omega)]
        exact dif_pos ex'
      have spec := (chooseMove (hist n) n ex').choose_spec
      rw [eq]
      simpa only [prefersDown, e, stable n n le_rfl] using spec
  exact ⟨a, walk⟩

lemma future_fresh {a : ℕ → ℕ} (hg : IsGreedy a) {i j : ℕ} (h : i < j) :
    a j ∉ usedPrimes a i := by
  cases j with
  | zero => omega
  | succ j =>
    intro hm
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
    have hki := Finset.mem_range.mp hk
    exact (hg.2 j).1.2.1 (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (by omega), he⟩)

lemma walk_injective {a : ℕ → ℕ} (hg : IsGreedy a) : Function.Injective a := by
  have sep {i j : ℕ} (h : i < j) : a i ≠ a j := by
    intro e
    exact future_fresh hg h (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), e⟩)
  intro i j e
  exact le_antisymm (le_of_not_gt fun h => sep h e.symm) (le_of_not_gt fun h => sep h e)

lemma previous_descent {a : ℕ → ℕ} (hg : IsGreedy a) {r N : ℕ}
    (hr : 0 < r) (hp : IsPalindrome r)
    (miss : ∀ k < N, absDiff (a (k+1)) (a k) ≠ r)
    {i : ℕ} (hi : i < N) (hprime : (a i + r).Prime) (hrise : a i + r < a (i+1)) :
    ∃ j < i, a j = a i + r ∧ a (j+1) < a j ∧ a j < a (j+1) + r := by
  have fresh (n : ℕ) (hn : n ≤ N) : r ∉ usedDiffs a n := by
    intro hm
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hm
    exact miss k (lt_of_lt_of_le (Finset.mem_range.mp hk) hn) he
  have seen : a i + r ∈ usedPrimes a i := by
    by_contra hnew
    have up : eligible a i (a i + r) := by
      refine ⟨hprime, hnew, ?_⟩
      rw [show absDiff (a i + r) (a i) = r by unfold absDiff; omega]
      exact ⟨hp, fresh i hi.le⟩
    have nd : ¬ prefersDown a i := by
      intro hd
      have := ((hg.2 i).2.1 hd).1
      omega
    exact (not_le_of_gt hrise) (((hg.2 i).2.2 nd).2 _ up)
  obtain ⟨j, hj, hjp⟩ := Finset.mem_image.mp seen
  have hji : j < i := by
    have := Finset.mem_range.mp hj
    by_contra hn
    have : j = i := by omega
    subst j
    omega
  have prime_i : (a i).Prime := by
    cases i with
    | zero => rw [hg.1]; exact Nat.prime_two
    | succ k => exact (hg.2 k).1.1
  have down : eligible a j (a i) := by
    refine ⟨prime_i, future_fresh hg hji, ?_⟩
    rw [show absDiff (a i) (a j) = r by unfold absDiff; omega]
    exact ⟨hp, fresh j (by omega)⟩
  have lt : a i < a j := by omega
  obtain ⟨drop, minimal⟩ := (hg.2 j).2.1 ⟨a i, down, lt⟩
  have small := minimal _ down lt
  have ne := miss j (by omega)
  refine ⟨j, hji, hjp, drop, ?_⟩
  unfold absDiff at small ne
  omega

/-- The injection works before the first hit, with the same finite
horizon for both counts and with an arbitrary lower cutoff. -/
lemma count_before_hit {a : ℕ → ℕ} (hg : IsGreedy a) {r N : ℕ}
    (hr : 0 < r) (hp : IsPalindrome r)
    (miss : ∀ k < N, absDiff (a (k+1)) (a k) ≠ r) (B : ℕ) :
    ((Finset.range N).filter fun i =>
      B ≤ a i ∧ (a i + r).Prime ∧ a i + r < a (i+1)).card ≤
    ((Finset.range N).filter fun j =>
      B + r ≤ a j ∧ (a j - r).Prime ∧ a (j+1) < a j ∧ a j < a (j+1) + r).card := by
  let S := (Finset.range N).filter fun i =>
    B ≤ a i ∧ (a i + r).Prime ∧ a i + r < a (i+1)
  let D := (Finset.range N).filter fun j =>
    B + r ≤ a j ∧ (a j - r).Prime ∧ a (j+1) < a j ∧ a j < a (j+1) + r
  have inc : S.image (fun i => a i + r) ⊆ D.image a := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hiN, hB, hprime, hrise⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hiN
    obtain ⟨j, hj, he, hd, hs⟩ := previous_descent hg hr hp miss hi' hprime hrise
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega, ?_, hd, hs⟩, he⟩
    rw [he, Nat.add_sub_cancel]
    cases i with
    | zero => rw [hg.1]; exact Nat.prime_two
    | succ k => exact (hg.2 k).1.1
  have inj : Function.Injective (fun i => a i + r) :=
    fun _ _ h => walk_injective hg (Nat.add_right_cancel h)
  calc
    S.card = (S.image (fun i => a i + r)).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ (D.image a).card := Finset.card_le_card inc
    _ ≤ D.card := Finset.card_image_le

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087583.main := by
  intro h₁ h₂
  obtain ⟨a, hg⟩ := build_walk h₁
  refine ⟨a, hg, ?_⟩
  intro r he hr hp
  obtain ⟨N, B, hlt⟩ := h₂ a hg r he hr hp
  by_contra hmiss
  have miss : ∀ k < N, absDiff (a (k+1)) (a k) ≠ r :=
    fun k _ e => hmiss ⟨k, e⟩
  exact (not_le_of_gt hlt) (count_before_hit hg hr hp miss B)

end OMA.R_oeis_a087583_R2
