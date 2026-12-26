import OMAReductions.R_oeis_a399907_R3

/-!
# A moving interval for the omitted label in OEIS A399907

Credit for this reduction: OpenAI Codex, GPT-6.3 Astra.
Source: https://oeis.org/A399907 and https://arxiv.org/abs/2609.18476

The rows a r = row (r+1) below are zero-based. H1 is a finite seed.
H2 tests one actual prefix sum in each row from r = 40 on. Only the
first labels determine the selected count. At this count the excess
above the triangular minimum after the first label may be as large
as floor(r/8). The bound for every row is open.

We charge rejected parity pairs across all rows, giving enough room
for the selected interval. Both types of collision are absent in it
for the least unused trials. The resulting decrease of excess leads
to a clean prefix and a localized late-block induction.

Credits: Sudharsan Rajendiran for the original statement, @retiredrats
for the companion conventions, @HilbertsProgram42 for R3 (#329921),
the merged R3.H1 proof (#341250) for positivity, @rongou (#214797)
for the triangular and tail proofs, and @brennanmceachran (#273173)
for the earlier midpoint reduction, spacing, late collisions and blocks.
The start floor is from A399908 notes 2527215, 2527234 and 2527221
as preserved in @lania980's SourceFacts.lean. Prior sources are
adapted here under the upstream Apache 2.0 license.

See also @vika527's note 3164705 and @GTXFerrari's notes 3166308,
3166722 and PR #371835 on the companion midpoint problem. That
approach tests earlier clean cuts and short local words. This proof
uses a later interval and does not assume the midpoint identity.
-/

namespace OMA.R_oeis_a399907_R3_H2_R1
open Finset OMA.S_oeis_a399907

/-- Finite seed, with explicit late profiles only until the packing point. -/
def H1 : Prop :=
  let a := fun r => row (r+1)
  (a 0 0 = 1 ∧ a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 3 0 = 11 ∧ a 5 0 = 30 ∧ a 6 0 = 40) ∧
  (a 2 1 = 3 ∧ a 2 2 = 1) ∧ a 40 0 = 1998 ∧
  (∀ r < 40, 3 ≤ r → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0) ∧
  (∀ r < 40, 40 ≤ a r 0 → ∀ i, 1008 ≤ i → i+2 ≤ a r 0 →
    ∃ d ≤ 3, (∑ u ∈ range (i+1), a r u) = (i+1).choose 2+a r 0+d ∧
        (d = 2 → ∃ s < r, a s 0+2 = a r 0) ∧
        (d = 3 → (∃ s < r, a s 0+a r 0 = 2*i+4) ∧
                 (∃ s < r, a s 0+a r 0 = 2*i+2)))

/-- One scalar upper bound at a prescribed count per row. The least search
    is total and its room before the packing point is proved below. -/
def H2 : Prop :=
  let a := fun r => row (r+1)
  let f := fun r => a r 0
  ∀ B : ℕ → ℕ, B 39 = 20 →
    (∀ r ≥ 40, IsLeast {b : ℕ | B (r-1) + 2*(r/8) ≤ b ∧ b % 2 = f r % 2 ∧
      ∀ s < r, 11 ≤ f s → b+3-r/8 ≤ f s → f s ≤ b+2*(r/8) → False} (B r)) →
    ∀ r ≥ 40, let i := (f r + B r - 4)/2
              (∑ u ∈ range (i+1), a r u) ≤ (i+1).choose 2 + f r + r/8

-- A399908.R2 from @brennanmceachran (#273173), with @rongou's
-- triangular and one-hole proofs from #214797.
-- Source: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
theorem triangle_step (j : ℕ) : (j+2).choose 2 = (j+1).choose 2+(j+1) := by
  rw [show j+2 = (j+1)+1 by omega,Nat.choose_succ_succ' (j+1) 1,Nat.choose_one_right,Nat.add_comm]

theorem triangle_strict : StrictMono (fun j : ℕ => (j+1).choose 2) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change (j+1).choose 2 < (j+2).choose 2
  rw [triangle_step]
  omega

theorem sum_step (a : ℕ → ℕ → ℕ) (r k : ℕ) :
    (∑ t₀ ∈ range (k+1), a r t₀) = (∑ t₀ ∈ range k, a r t₀) + a r k := sum_range_succ ..

theorem sum_increasing {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r : ℕ) : StrictMono (fun k₀ => (∑ t₀ ∈ range k₀, a r t₀)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_step]
  exact Nat.lt_add_of_pos_right (g r k).1.1

theorem injective_row {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r : ℕ) : Function.Injective (a r) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((g r j).1.2.1 i h e).elim
  · exact h
  · exact ((g r i).1.2.1 j h e.symm).elim

theorem first_increasing {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) : StrictMono (fun r => a r 0) := by
  intro r s h
  have w := (g s 0).1
  have z : (0 < (a s 0) ∧ (∀ j₀ < 0, a r j₀ ≠ (a s 0)) ∧ ∀ s₀ < r, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range 0, a r t₀) + (a s 0) ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) := by
    refine ⟨w.1,by simp,?_⟩
    intro t ht j hj
    simpa using w.2.2 t (ht.trans h) j hj
  have diff := w.2.2 r h 1 (by decide)
  simp at diff
  exact lt_of_le_of_ne ((g r 0).2 z) (Ne.symm diff)

/-- A partial sum reached in a later row must either be farther away than the
actual next step, or its displacement must have already been used. -/
theorem gap_skip {a : ℕ → ℕ → ℕ} (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) {r s j : ℕ} (hrs : r < s)
    (hj : 0 < j) (k m : ℕ) (hm : 0 < m)
    (he : (∑ t₀ ∈ range k, a r t₀) + m = (∑ t₀ ∈ range j, a s t₀)) :
    a r k < m ∨ ∃ i < k, a r i = m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have step : (∑ t₀ ∈ range (j+1), a s t₀) = (∑ t₀ ∈ range j, a s t₀) + a s j :=
    Finset.sum_range_succ ..
  have ht := (G s j).1.2.2
  rw [step] at he
  by_cases h : ∃ i < k, a r i = m
  · exact Or.inr h
  left
  have hp : (0 < m ∧ (∀ j₀ < k, a r j₀ ≠ m) ∧ ∀ s₀ < r, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k, a r t₀) + m ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) := by
    refine ⟨hm, ?_, ?_⟩
    · exact fun i hi e => h ⟨i,hi,e⟩
    · intro t htr u hu e
      exact ht t (htr.trans hrs) u hu (he.symm.trans e)
  apply lt_of_le_of_ne ((G r k).2 hp)
  intro e
  apply ht r hrs (k+1) (by omega)
  rw [← he, ← e]
  exact (Finset.sum_range_succ ..).symm

/-- A later partial sum at distance ≤ 6 imposes tight conditions on the first
three moves after the start of the earlier row. -/
theorem gap_local {a : ℕ → ℕ → ℕ} (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) {r s j d : ℕ} (hrs : r < s)
    (hr : 7 ≤ a r 0) (hj : 0 < j) (hd : 0 < d) (hd' : d ≤ 6)
    (he : (∑ t₀ ∈ range j, a s t₀) = a r 0 + d) :
    a r 1 < d ∧
    (a r 1 + a r 2 < d ∨ 2 * a r 1 = d) ∧
    (a r 1 + a r 2 + a r 3 < d ∨ 2 * a r 1 + a r 2 = d ∨
     a r 1 + 2 * a r 2 = d ∨ d ≤ a r 1 + a r 2) := by
  have h := gap_skip G hrs hj
  have e1 : (∑ t₀ ∈ range 1, a r t₀) = a r 0 := by simp
  have e2 : (∑ t₀ ∈ range 2, a r t₀) = a r 0 + a r 1 := by
    rw [show 2 = 1 + 1 by rfl, show (∑ t₀ ∈ range (1+1), a r t₀) =
      (∑ t₀ ∈ range 1, a r t₀) + a r 1 from Finset.sum_range_succ .., e1]
  have e3 : (∑ t₀ ∈ range 3, a r t₀) = a r 0 + a r 1 + a r 2 := by
    rw [show 3 = 2 + 1 by rfl, show (∑ t₀ ∈ range (2+1), a r t₀) =
      (∑ t₀ ∈ range 2, a r t₀) + a r 2 from Finset.sum_range_succ .., e2]
  have h1 : a r 1 < d := by
    rcases h 1 d hd (by omega) with ha | ⟨i,hi,hai⟩
    · exact ha
    · interval_cases i; omega
  refine ⟨h1, ?_, ?_⟩
  · rcases h 2 (d - a r 1) (by omega) (by omega) with ha | ⟨i,hi,hai⟩
    · omega
    · interval_cases i <;> omega
  · by_cases hl : d ≤ a r 1 + a r 2
    · omega
    rcases h 3 (d - (a r 1 + a r 2)) (by omega) (by omega) with ha | ⟨i,hi,hai⟩
    · omega
    · interval_cases i <;> omega

theorem gap_cases {a : ℕ → ℕ → ℕ} (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) {r s j d : ℕ} (hrs : r < s)
    (hr : 7 ≤ a r 0) (hj : 0 < j) (hd : 0 < d) (hd' : d ≤ 6)
    (he : (∑ t₀ ∈ range j, a s t₀) = a r 0 + d) :
    (d = 2 ∧ a r 1 = 1) ∨
    (d = 4 ∧ (a r 1 = 2 ∨ a r 1 = 1 ∧ a r 2 = 2)) ∨
    d = 5 ∨
    (d = 6 ∧ (3 ≤ a r 1 ∨ a r 1 = 1 ∧ a r 2 = 4)) := by
  obtain ⟨h1,h2,h3⟩ := gap_local G hrs hr hj hd hd' he
  have p1 := (G r 1).1.1
  have p2 := (G r 2).1.1
  have p3 := (G r 3).1.1
  have n12 := (G r 2).1.2.1 1 (by decide)
  have n13 := (G r 3).1.2.1 1 (by decide)
  have n23 := (G r 3).1.2.1 2 (by decide)
  interval_cases d <;> omega

theorem spaced {a : ℕ → ℕ → ℕ} (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) {r s : ℕ} (hrs : r < s)
    (hr : 7 ≤ a r 0) : a s 0 ≠ a r 0 + 1 ∧ a s 0 ≠ a r 0 + 3 := by
  have h : a r 0 < a s 0 := first_increasing G hrs
  by_cases hb : a r 0 + 6 < a s 0
  · omega
  have he : (∑ t₀ ∈ range 1, a s t₀) = a s 0 := by simp
  have w := gap_cases (d := a s 0 - a r 0) G hrs hr (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  omega

theorem sparse {a : ℕ → ℕ → ℕ} (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) {r s t : ℕ} (hrs : r < s)
    (hst : s < t) (hr : 7 ≤ a r 0) : a r 0 + 6 < a t 0 := by
  by_contra! hb
  have h : a r 0 < a s 0 := first_increasing G hrs
  have i : a s 0 < a t 0 := first_increasing G hst
  have he : (∑ t₀ ∈ range 1, a s t₀) = a s 0 := by simp
  have ht : (∑ t₀ ∈ range 1, a t t₀) = a t 0 := by simp
  have w := gap_cases (d := a s 0 - a r 0) G hrs hr (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  have u := gap_cases (d := a t 0 - a r 0) G (hrs.trans hst) hr (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  have v := gap_cases (d := a t 0 - a s 0) G hst (by omega) (show 0 < 1 by decide)
    (by omega) (by omega) (by omega)
  have equal : a s 0 = a r 0 + 2 := by omega
  have small : a s 1 ≤ 2 := by omega
  have pos := (G s 1).1.1
  have h2 : (∑ t₀ ∈ range 2, a s t₀) = a s 0 + a s 1 := by
    rw [show 2 = 1 + 1 by rfl, show (∑ t₀ ∈ range (1+1), a s t₀) =
      (∑ t₀ ∈ range 1, a s t₀) + a s 1 from Finset.sum_range_succ .., he]
  have x := gap_cases (d := 2 + a s 1) G hrs hr (show 0 < 2 by decide)
    (by omega) (by omega) (by omega)
  omega

-- Source: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
theorem zero_row {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (k : ℕ) : a 0 k = k+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ha : (0 < (k+1) ∧ (∀ j₀ < k, a 0 j₀ ≠ (k+1)) ∧ ∀ s₀ < 0, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k, a 0 t₀) + (k+1) ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) :=
      ⟨by omega,fun j hj => by rw [ih j hj];omega,by simp⟩
    have min := (g 0 k).2 ha
    have good := (g 0 k).1
    by_contra ne
    have pos := good.1
    have old : a 0 k-1 < k := by omega
    have distinct := good.2.1 _ old
    rw [ih _ old] at distinct
    omega

theorem zero_sum {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (k : ℕ) :
    (∑ t₀ ∈ range k, a 0 t₀) = (k+1).choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_step,ih,zero_row g,triangle_step]

theorem sum_interval (n : ℕ) : (∑ x ∈ Icc 1 n,x) = (n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have split : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by ext x;simp;omega
    rw [split,sum_insert (by simp),ih,triangle_step,Nat.add_comm]

/-- At the cutoff the row is a permutation of an interval with one label deleted. -/
theorem one_hole {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r K m : ℕ) (mp : 0 < m) (mb : m ≤ K+1)
    (cap : ∀ i < K, a r i ≤ K+1 ∧ a r i ≠ m) :
    (∀ v, (∃ i < K, a r i = v) ↔ 0 < v ∧ v ≤ K+1 ∧ v ≠ m) ∧
      (∑ t₀ ∈ range K, a r t₀)+m = (K+2).choose 2 := by
  classical
  let used := (range K).image (a r)
  have card : used.card = K := by rw [show used = (range K).image (a r) by rfl,
    card_image_of_injective _ (injective_row g r),card_range]
  have mem (v : ℕ) : v∈used ↔ ∃ i < K, a r i = v := by simp [used]
  have omitted : m ∉ used := by
    rintro hm
    obtain ⟨i,hi,e⟩ := (mem _).mp hm
    exact (cap i hi).2 e
  have full : insert m used = Icc 1 (K+1) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with same|old
      · subst v;exact mem_Icc.mpr ⟨mp,mb⟩
      · obtain ⟨i,hi,rfl⟩ := (mem _).mp old
        exact mem_Icc.mpr ⟨(g r i).1.1,(cap i hi).1⟩
    · rw [card_insert_of_notMem omitted,card,Nat.card_Icc];omega
  constructor
  · intro v
    rw [←mem]
    constructor
    · intro h
      have both := mem_Icc.mp (full ▸ (mem_insert_of_mem h))
      exact ⟨both.1,both.2,fun e => omitted (e ▸ h)⟩
    · rintro ⟨pos,le,ne⟩
      have included : v∈insert m used := full ▸ mem_Icc.mpr ⟨pos,le⟩
      exact (mem_insert.mp included).resolve_left ne
  · have e := sum_interval (K+1)
    rw [←full,sum_insert omitted] at e
    have h : (∑ x ∈ used,x) = (∑ t₀ ∈ range K, a r t₀) := sum_image (injective_row g r).injOn
    change m + (∑ x ∈ used, x) = (K+2).choose 2 at e
    omega

/-- A blocked hole becomes permanent once the other partial sums have separated
into translated triangular sequences. -/
theorem tail_lock {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) {r K m : ℕ} (rp : 0 < r)
    (mp : 0 < m) (mb : m ≤ K+1) (cap : ∀ i < K,a r i ≤ K+1 ∧ a r i ≠ m)
    (previous : ∀ s < r,∀ j, (∑ t₀ ∈ range j, a s t₀) ≤ (K+2).choose 2 ∨
      ∃ d ≤ K+1, d ≠ m ∧ ∃ t, (∑ t₀ ∈ range j, a s t₀)+d = (t+1).choose 2) :
    (∀ k ≥ K,a r k = k+2) ∧ (∀ k ≥ K,(∑ t₀ ∈ range k, a r t₀)+m = (k+2).choose 2) ∧
      (∀ v, (0 < v ∧ v ∉ Set.range (a r)) ↔ v = m) := by
  obtain ⟨seen,base⟩ := one_hole g r K m mp mb cap
  have step (k : ℕ) (hk : K ≤ k)
      (sum : (∑ t₀ ∈ range k, a r t₀)+m = (k+2).choose 2)
      (before : ∀ i < k,K ≤ i → a r i = i+2) : a r k = k+2 := by
    have free : (0 < (k+2) ∧ (∀ j₀ < k, a r j₀ ≠ (k+2)) ∧ ∀ s₀ < r, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k, a r t₀) + (k+2) ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) := by
      refine ⟨by omega,?_,?_⟩
      · intro i hi
        by_cases old : i < K
        · have := (cap i old).1;omega
        · rw [before i hi (by omega)];omega
      · intro s hs j _ collision
        have sum' : (k+3).choose 2 = (k+2).choose 2+(k+2) := triangle_step (k+1)
        rcases previous s hs j with small|⟨d,bd,ne,t,hit⟩
        · have monot := triangle_strict.monotone (show K+1 ≤ k+1 by omega)
          change (K+2).choose 2 ≤ (k+2).choose 2 at monot
          omega
        · have lt : k+1 < t := by
            by_contra! e
            have monot := triangle_strict.monotone e
            change (t+1).choose 2 ≤ (k+2).choose 2 at monot
            omega
          have up : t ≤ k+2 := by
            by_contra! e
            have monot := triangle_strict.monotone (show k+3 ≤ t by omega)
            change (k+4).choose 2 ≤ (t+1).choose 2 at monot
            have far : (k+4).choose 2 = (k+3).choose 2+(k+3) := triangle_step (k+2)
            omega
          have et : t = k+2 := by omega
          subst t
          change (∑ t₀ ∈ range j, a s t₀)+d = (k+3).choose 2 at hit
          omega
    have best := (g r k).2 free
    have actual := (g r k).1
    have nohole : a r k ≠ m := by
      intro e
      have avoid := actual.2.2 0 rp (k+1) (by omega)
      rw [zero_sum g,e,sum] at avoid
      contradiction
    have pos := actual.1
    by_contra ne
    by_cases early : a r k ≤ K+1
    · obtain ⟨i,hi,e⟩ := (seen _).mpr ⟨pos,early,nohole⟩
      exact actual.2.1 i (by omega) e
    · have i : a r k-2 < k := by omega
      have e := before (a r k-2) i (by omega)
      exact actual.2.1 _ i (by omega)
  have all (k : ℕ) (hk : K ≤ k) :
      (∑ t₀ ∈ range k, a r t₀)+m = (k+2).choose 2 ∧ ∀ i < k,K ≤ i → a r i = i+2 := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨base,fun i hi h => by omega⟩
    | succ k hk ih =>
      have e := step k hk ih.1 ih.2
      refine ⟨?_,?_⟩
      · rw [sum_step,e]
        change (∑ t₀ ∈ range k, a r t₀)+(k+2)+m = (k+3).choose 2
        have eq : (k+3).choose 2 = (k+2).choose 2+(k+2) := triangle_step (k+1)
        have := ih.1
        omega
      · intro i hi above
        rcases lt_or_eq_of_le (show i ≤ k by omega) with less|rfl
        · exact ih.2 i less above
        · exact e
  have tail (k : ℕ) (hk : K ≤ k) : a r k = k+2 := step k hk (all k hk).1 (all k hk).2
  refine ⟨tail,fun k hk => (all k hk).1,?_⟩
  intro v
  constructor
  · rintro ⟨pos,miss⟩
    by_contra ne
    by_cases early : v ≤ K+1
    · obtain ⟨i,_,e⟩ := (seen v).mpr ⟨pos,early,ne⟩
      exact miss ⟨i,e⟩
    · exact miss ⟨v-2,by rw [tail _ (by omega)];omega⟩
  · rintro rfl
    refine ⟨mp,?_⟩
    rintro ⟨i,e⟩
    by_cases hi : i < K
    · exact (cap i hi).2 e
    · rw [tail i (by omega)] at e;omega

-- Source: @rongou, https://github.com/lefttosolve2/open-math-agents/pull/214797
/-- A certificate for row r only has to inspect the entries after the first f
up to position f-1. The earlier rows supply separated triangular progressions. -/
theorem range_from_prefix {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (R : ℕ)
    (small : a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1)
    (short : ∀ r, 3 ≤ r → r ≤ R → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0) :
    ∀ r, 0 < r → r ≤ R →
      let m := if r = 2 then 2 else a r 0-1
      (∀ k ≥ a r 0-1, a r k = k+2) ∧
      (∀ k ≥ a r 0-1, (∑ t₀ ∈ range k, a r t₀)+m = (k+2).choose 2) ∧
      (∀ v, (0 < v ∧ v ∉ Set.range (a r)) ↔ v = m) := by
  obtain ⟨f1,f2,e21,e22⟩ := small
  let m (r : ℕ) := if r = 2 then 2 else a r 0-1
  have first := first_increasing g
  have lower (r : ℕ) : r+1 ≤ a r 0 := by
    induction r with
    | zero => exact (g 0 0).1.1
    | succ r ih => have h := first (show r < r+1 by omega);change a r 0 < a (r+1) 0 at h;omega
  have value (r : ℕ) (hr : 0 < r) : 0 < m r ∧ m r ≤ a r 0 := by
    have lo := lower r
    simp only [m]
    split <;> omega
  have increasing (s r : ℕ) (hs : 0 < s) (lt : s < r) : m s < m r := by
    have h : a s 0 < a r 0 := first lt
    have l := lower r
    by_cases rr : r = 2
    · have ss : s = 1 := by omega
      rw [ss,rr];norm_num [m,f1]
    by_cases ss : s = 2
    · simp [m,ss,rr];omega
    · simp only [m,if_neg ss,if_neg rr];omega
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rp rr
    have lib := value r rp
    have size := lower r
    have block : ∀ i < a r 0-1, a r i ≤ a r 0-1+1 ∧ a r i ≠ m r := by
      intro i hi
      by_cases one : r = 1
      · subst r
        have : i = 0 := by omega
        subst i;simp [m,f1]
      by_cases two : r = 2
      · subst r
        have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases cases with rfl|rfl|rfl <;> simp [m,f2,e21,e22]
      by_cases zero : i = 0
      · subst i;simp only [m,if_neg two];omega
      · have h := short r (by omega) rr i (by omega) (by omega)
        simp only [m,if_neg two];omega
    apply tail_lock g rp lib.1 (by omega) block
    intro s hs j
    by_cases zero : s = 0
    · subst s
      exact Or.inr ⟨0,by omega,by omega,j,by simp [zero_sum g]⟩
    obtain ⟨_,total,_⟩ := ih s hs (by omega) (by omega)
    change ∀ k ≥ a s 0-1, (∑ t₀ ∈ range k, a s t₀)+m s = (k+2).choose 2 at total
    have lt := increasing s r (by omega) hs
    by_cases late : a s 0-1 ≤ j
    · exact Or.inr ⟨m s,by omega,by omega,j+1,total _ late⟩
    · left
      have h := (sum_increasing g s).monotone (show j ≤ a s 0-1 by omega)
      have t := total (a s 0-1) le_rfl
      have less : a s 0 < a r 0 := first hs
      have b := triangle_strict.monotone (show a s 0-1+1 ≤ a r 0-1+1 by omega)
      change (a s 0-1+2).choose 2 ≤ (a r 0-1+2).choose 2 at b
      omega

section
-- Adapted from the merged oeis-a399907.R3.H1 proof, blob ca7755a7.

/-!
Positivity for the greedy quasi-barrycade of Dębski et al. (arXiv:2609.18476).
OEIS A399907, formalized by Sudharsan Rajendiran, reduction R3 by
@HilbertsProgram42 (#329921). Credit to @jh005479-sudo for the stronger
row_positive_injective theorem and the gap observation in R2 (#164370).
Here we propagate just the existence of arbitrarily long free intervals.
-/

open OMA.S_oeis_a399907 Finset Filter

private lemma entry_eq (F : Set ℕ) (k : ℕ) :
    rowWith F k = sInf {m : ℕ | 0 < m ∧ m ∉ pre F k ∧ (pre F k).sum + m ∉ F} := by
  have len : (pre F k).length = k := by induction k <;> simp [pre, *]
  simp [rowWith, pre, len]

private lemma entry_ok {F : Set ℕ} (hF : (∀ b w, ∃ s ≥ b, ∀ x ∈ F, x < s ∨ s + w < x)) (k : ℕ) :
    0 < rowWith F k ∧ rowWith F k ∉ pre F k := by
  let l := pre F k
  obtain ⟨s, hs, free⟩ := hF (l.sum * 2 + 1) 0
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ l.sum + m ∉ F}.Nonempty :=
    ⟨s - l.sum, by omega, fun h => by have := List.le_sum_of_mem h; omega, fun h => by have := free _ h; omega⟩
  rw [entry_eq]
  exact (Nat.sInf_mem h).imp_right And.left

private lemma mem (F : Set ℕ) {i j : ℕ} (h : i < j) : rowWith F i ∈ pre F j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [pre, List.mem_append, ← entry_eq, List.mem_singleton]
    exact (Nat.lt_succ_iff_lt_or_eq.1 h).imp ih (congrArg _)

private lemma add_row {F : Set ℕ} (hF : (∀ b w, ∃ s ≥ b, ∀ x ∈ F, x < s ∨ s + w < x)) : (∀ b w, ∃ s ≥ b, ∀ x ∈ (F ∪ psums (rowWith F)), x < s ∨ s + w < x) := by
  intro b w
  let S k := ∑ i ∈ range (k + 1), rowWith F i
  have mono : Monotone S := fun i j h => sum_le_sum_of_subset (range_mono (by omega))
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((Function.Injective.of_lt_imp_ne (f := rowWith F) fun i j h e =>
    (entry_ok hF j).2 (e ▸ mem F h)).nat_tendsto_atTop.eventually_gt_atTop (2*w+1))
  obtain ⟨s, hs, free⟩ := hF (b + S K + 1) (2*w + 1)
  by_contra hn
  push Not at hn
  obtain ⟨x, hx | ⟨i, hi⟩, h1, h2⟩ := hn s (by omega)
  · have := free x hx; omega
  obtain ⟨y, hy | ⟨j, hj⟩, h3, h4⟩ := hn (s+w+1) (by omega)
  · have := free y hy; omega
  change x = S i at hi
  change y = S j at hj
  have := mono.reflect_lt (show S K < S i by omega)
  have := hK (i+1) (by omega)
  have : S (i+1) = S i + rowWith F (i+1) := sum_range_succ _ _
  have : S (i+1) ≤ S j := mono (mono.reflect_lt (by omega))
  omega

private lemma gaps_forb (n : ℕ) : (∀ b w, ∃ s ≥ b, ∀ x ∈ (forb n), x < s ∨ s + w < x) :=
  n.rec (fun b _ => ⟨b, le_rfl, fun _ => False.elim⟩) fun _ => add_row

theorem positive : OMA.R_oeis_a399907_R3.H1 := fun _n k =>
  (entry_ok (gaps_forb _) k).1

theorem actual : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, row (r₀+1) j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, row (r₀+1) t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, row (s₀+1) t₀))} (row (r₀+1) k₀)) :=
  OMA.R_oeis_a399907_R3.canonical positive
end

-- @brennanmceachran, start floor, A399908 desk notes 2527215,
-- 2527234 and 2527221. SourceFacts.lean from @lania980 preserves the source.
section
open scoped Classical
variable {a : ℕ → ℕ → ℕ}
lemma hits (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r Y j : ℕ) : j ≤ (fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y ↔ (∑ t₀ ∈ range j, a r t₀) ≤ Y := by
  constructor
  · intro h
    have base : (∑ t₀ ∈ range 0, a r t₀) ≤ Y := by simp
    exact ((sum_increasing G r).monotone h).trans (Nat.findGreatest_spec (P := fun j => (∑ t₀ ∈ range j, a r t₀) ≤ Y) (Nat.zero_le Y) base)
  · intro h
    exact Nat.le_findGreatest (P := fun j => (∑ t₀ ∈ range j, a r t₀) ≤ Y) ((sum_increasing G r).id_le j |>.trans h) h

lemma skipBound (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r Y : ℕ) :
    ((fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) (r+1) Y).card ≤ ((fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y+1).choose 2 := by
  let Z (j : ℕ) := (range j).image fun i => (∑ t₀ ∈ range j, a r t₀) + a r i
  have sub : (fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) (r+1) Y ⊆ (range ((fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y + 1)).biUnion Z := by
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    obtain ⟨xp,xy⟩ := mem_Icc.mp hx1
    let j := (fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) x
    have h := (hits G r x j).mp le_rfl
    have lt : (∑ t₀ ∈ range j, a r t₀) < x := by
      by_cases hj : j = 0
      · simp [hj];omega
      exact lt_of_le_of_ne h (Ne.symm (hx2 r (by omega) j (by omega)))
    have jb := (hits G r Y j).mpr (h.trans xy)
    apply mem_biUnion.mpr
    refine ⟨j,mem_range.mpr (by omega),mem_image.mpr ?_⟩
    by_contra! hn
    have al : (0 < (x-(∑ t₀ ∈ range j, a r t₀)) ∧ (∀ j₀ < j, a r j₀ ≠ (x-(∑ t₀ ∈ range j, a r t₀))) ∧ ∀ s₀ < r, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range j, a r t₀) + (x-(∑ t₀ ∈ range j, a r t₀)) ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) := by
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi eq
        exact hn i (mem_range.mpr hi) (by omega)
      · intro s hs i hi
        rw [Nat.add_sub_of_le h]
        exact hx2 s (by omega) i hi
    have m : a r j ≤ x-(∑ t₀ ∈ range j, a r t₀) := (G r j).2 al
    have bad : j+1 ≤ j := (hits G r x _).mpr (by rw [sum_step];omega)
    omega
  apply (card_le_card sub).trans
  refine (card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ j ∈ range ((fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y+1), j := sum_le_sum fun j _ => card_image_le.trans (card_range j).le
    _ = _ := by rw [sum_range_id, Nat.choose_two_right]

lemma free_step (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r Y : ℕ) :
    ((fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) (r+1) Y).card + (fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y = ((fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) r Y).card := by
  let S := (Icc 1 ((fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y)).image (fun k₀ => (∑ t₀ ∈ range k₀, a r t₀))
  have incl : S ⊆ (fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) r Y := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hj1.trans ((sum_increasing G r).id_le j),
      (hits G r Y j).mp hj2⟩,?_⟩
    cases j with
    | zero => omega
    | succ j => rw [sum_step]; exact (G r j).1.2.2
  have e : (fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) (r+1) Y = (fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) r Y \ S := by
    apply Finset.ext
    intro x
    rw [Finset.mem_sdiff]
    simp only [Finset.mem_filter,S,Finset.mem_image,Finset.mem_Icc]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx, fun s hs => h s (by omega)⟩,fun ⟨j,hj,e⟩ => h r (by omega) j hj.1 e.symm⟩
    · rintro ⟨⟨hx,h⟩,hn⟩
      refine ⟨hx,?_⟩
      intro s hs j hj eq
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | lt
      · exact hn ⟨j,⟨hj,(hits G _ Y j).mpr (eq ▸ hx.2)⟩,eq.symm⟩
      exact h s lt j hj eq
  have sc : S.card = (fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) Y := by
    unfold S
    rw [card_image_of_injective _ (sum_increasing G r).injective,Nat.card_Icc]
    omega
  rw [e,←sc]
  exact card_sdiff_add_card_eq_card incl

lemma frontier (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (N : ℕ) :
    a N 0 ∈ (fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) N (a N 0) := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(G N 0).1.1,le_rfl⟩,?_⟩
  simpa using (G N 0).1.2.2

lemma start_gap (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r t : ℕ) :
    1 + (t+1).choose 2 ≤ ((fun r₀ y₀ => (Icc 1 y₀).filter fun x₀ => ∀ s₀ < r₀, ∀ j₀ : ℕ, 0 < j₀ → x₀ ≠ (∑ t₀ ∈ range j₀, a s₀ t₀)) r (a (r+t) 0)).card := by
  induction t generalizing r with
  | zero =>
    simpa using (card_pos.mpr ⟨_,frontier G r⟩)
  | succ t ih =>
    have h := ih (r+1)
    rw [show r+1+t=r+t.succ by omega] at h
    have hs := skipBound G r (a (r+t.succ) 0)
    have hk : t < (fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) (a (r+t.succ) 0) := by
      apply triangle_strict.lt_iff_lt.mp
      change (t+1).choose 2 < ((fun y₀ => Nat.findGreatest (fun j₀ => (∑ t₀ ∈ range j₀, a r t₀) ≤ y₀) y₀) (a (r+t.succ) 0)+1).choose 2
      omega
    have step := free_step G r (a (r+t.succ) 0)
    rw [triangle_step t]
    simp only [Nat.succ_eq_add_one] at h step hk ⊢
    omega

lemma start_floor (G : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r : ℕ) : 1+(r+1).choose 2 ≤ a r 0 := by
  have h := start_gap G 0 r
  simpa [Nat.card_Icc] using h

end

-- @brennanmceachran, A399908.R2, PR #273173. The local block proofs
-- are retained. The recursion below now requires collisions only after J.
section
variable {a : ℕ → ℕ → ℕ} {r k f : ℕ} {B : ℕ → Prop}

theorem take_move (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    {k v : ℕ} (hp : 0 < v) (hu : ¬ ∃ i < k, a r i = v)
    (hfree : ¬ B ((∑ t₀ ∈ range k, a r t₀) + v))
    (hm : ∀ m, 0 < m → m < v → (∃ i < k, a r i = m) ∨ B ((∑ t₀ ∈ range k, a r t₀) + m)) :
    a r k = v := by
  have h : (0 < v ∧ (∀ j₀ < k, a r j₀ ≠ v) ∧ ∀ s₀ < r, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k, a r t₀) + v ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) :=
    ⟨hp, fun i hi he => hu ⟨i,hi,he⟩, fun s hs j hj he => hfree ((hb _).mpr ⟨s,hs,j,hj,he⟩)⟩
  refine le_antisymm ((g r k).2 h) (le_of_not_gt ?_)
  intro lt
  have w := (g r k).1
  rcases hm _ w.1 lt with ⟨i,hi,he⟩ | u
  · exact w.2.1 i hi he
  · obtain ⟨s,hs,j,hj,he⟩ := (hb _).mp u
    exact w.2.2 s hs j hj he

theorem seen_step {k v : ℕ} (h : a r k = v) {m : ℕ} :
    (∃ i < k+1, a r i = m) ↔ (∃ i < k, a r i = m) ∨ v = m := by
  constructor
  · rintro ⟨i,hi,he⟩
    by_cases e : i = k
    · exact Or.inr (h.symm.trans (e ▸ he))
    · exact Or.inl ⟨i,by omega,he⟩
  · rintro (⟨i,hi,he⟩|he)
    · exact ⟨i,by omega,he⟩
    · exact ⟨k,by omega,h.trans he⟩

theorem plain (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    (hf : k+3 ≤ f)
    (start : ((∑ t₀ ∈ range (k+1), a r t₀) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (free0 : ¬ B ((k+2).choose 2 + f + 0))
    : ((∑ t₀ ∈ range (k+2), a r t₀) = (k+2).choose 2 + f ∧
      ∀ m, (∃ i < k+2, a r i = m) ↔ (0 < m ∧ m ≤ k+1) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show (∑ t₀ ∈ range (k+1), a r t₀) + (k+1) = ((k+2).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      omega
  have s1 : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 0) := by
    have L : (∑ t₀ ∈ range (k+2), a r t₀) = (∑ t₀ ∈ range (k+1), a r t₀) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  refine ⟨by omega, ?_⟩
  intro m
  rw [h1]
  omega

theorem single (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    (hf : k+4 ≤ f)
    (start : ((∑ t₀ ∈ range (k+1), a r t₀) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (hit01 : B ((k+2).choose 2 + f + 0))
    (free0 : ¬ B ((k+2).choose 2 + f + 1))
    (free1 : ¬ B ((k+3).choose 2 + f + 0))
    : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 1) ∧
    ((∑ t₀ ∈ range (k+3), a r t₀) = (k+3).choose 2 + f ∧
      ∀ m, (∃ i < k+3, a r i = m) ↔ (0 < m ∧ m ≤ k+2) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+2 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show (∑ t₀ ∈ range (k+1), a r t₀) + (k+2) = ((k+2).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show (∑ t₀ ∈ range (k+1), a r t₀) + m = ((k+2).choose 2 + f + 0) by omega]
        exact hit01
      omega
  have s1 : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 1) := by
    have L : (∑ t₀ ∈ range (k+2), a r t₀) = (∑ t₀ ∈ range (k+1), a r t₀) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  have t2 : (k+3).choose 2 = (k+2).choose 2 + (k+2) := triangle_step (k+1)
  have m2 : a r (k+2) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h1]; omega
    · rwa [show (∑ t₀ ∈ range (k+2), a r t₀) + (k+1) = ((k+3).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h1]
      by_cases used : (((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m)
      · exact Or.inl used
      right
      omega
  have s2 : (∑ t₀ ∈ range (k+3), a r t₀) = ((k+3).choose 2 + f + 0) := by
    have L : (∑ t₀ ∈ range (k+3), a r t₀) = (∑ t₀ ∈ range (k+2), a r t₀) + a r (k+2) := sum_step a r (k+2)
    rw [m2] at L
    omega
  have h2 (m : ℕ) := (seen_step (m:=m) m2).trans (or_congr (h1 m) Iff.rfl)
  refine ⟨s1, by omega, ?_⟩
  intro m
  rw [h2]
  omega

theorem pair (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    (hf : k+6 ≤ f)
    (start : ((∑ t₀ ∈ range (k+1), a r t₀) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (hit01 : B ((k+2).choose 2 + f + 0))
    (free0 : ¬ B ((k+2).choose 2 + f + 1))
    (hit11 : B ((k+3).choose 2 + f + 0))
    (hit13 : B ((k+3).choose 2 + f + 2))
    (free1 : ¬ B ((k+3).choose 2 + f + 3))
    (free2 : ¬ B ((k+4).choose 2 + f + 1))
    (free3 : ¬ B ((k+5).choose 2 + f + 0))
    : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 1) ∧
    (∑ t₀ ∈ range (k+3), a r t₀) = ((k+3).choose 2 + f + 3) ∧
    (∑ t₀ ∈ range (k+4), a r t₀) = ((k+4).choose 2 + f + 1) ∧
    ((∑ t₀ ∈ range (k+5), a r t₀) = (k+5).choose 2 + f ∧
      ∀ m, (∃ i < k+5, a r i = m) ↔ (0 < m ∧ m ≤ k+4) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+2 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show (∑ t₀ ∈ range (k+1), a r t₀) + (k+2) = ((k+2).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show (∑ t₀ ∈ range (k+1), a r t₀) + m = ((k+2).choose 2 + f + 0) by omega]
        exact hit01
      omega
  have s1 : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 1) := by
    have L : (∑ t₀ ∈ range (k+2), a r t₀) = (∑ t₀ ∈ range (k+1), a r t₀) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  have t2 : (k+3).choose 2 = (k+2).choose 2 + (k+2) := triangle_step (k+1)
  have m2 : a r (k+2) = k+4 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h1]; omega
    · rwa [show (∑ t₀ ∈ range (k+2), a r t₀) + (k+4) = ((k+3).choose 2 + f + 3) by omega]
    · intro m hp hlt
      rw [h1]
      by_cases used : (((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show (∑ t₀ ∈ range (k+2), a r t₀) + m = ((k+3).choose 2 + f + 0) by omega]
        exact hit11
      by_cases h : m = k+3
      · rw [show (∑ t₀ ∈ range (k+2), a r t₀) + m = ((k+3).choose 2 + f + 2) by omega]
        exact hit13
      omega
  have s2 : (∑ t₀ ∈ range (k+3), a r t₀) = ((k+3).choose 2 + f + 3) := by
    have L : (∑ t₀ ∈ range (k+3), a r t₀) = (∑ t₀ ∈ range (k+2), a r t₀) + a r (k+2) := sum_step a r (k+2)
    rw [m2] at L
    omega
  have h2 (m : ℕ) := (seen_step (m:=m) m2).trans (or_congr (h1 m) Iff.rfl)
  have t3 : (k+4).choose 2 = (k+3).choose 2 + (k+3) := triangle_step (k+2)
  have m3 : a r (k+3) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h2]; omega
    · rwa [show (∑ t₀ ∈ range (k+3), a r t₀) + (k+1) = ((k+4).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h2]
      by_cases used : ((((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m) ∨ k+4 = m)
      · exact Or.inl used
      right
      omega
  have s3 : (∑ t₀ ∈ range (k+4), a r t₀) = ((k+4).choose 2 + f + 1) := by
    have L : (∑ t₀ ∈ range (k+4), a r t₀) = (∑ t₀ ∈ range (k+3), a r t₀) + a r (k+3) := sum_step a r (k+3)
    rw [m3] at L
    omega
  have h3 (m : ℕ) := (seen_step (m:=m) m3).trans (or_congr (h2 m) Iff.rfl)
  have t4 : (k+5).choose 2 = (k+4).choose 2 + (k+4) := triangle_step (k+3)
  have m4 : a r (k+4) = k+3 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h3]; omega
    · rwa [show (∑ t₀ ∈ range (k+4), a r t₀) + (k+3) = ((k+5).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h3]
      by_cases used : (((((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+2 = m) ∨ k+4 = m) ∨ k+1 = m)
      · exact Or.inl used
      right
      omega
  have s4 : (∑ t₀ ∈ range (k+5), a r t₀) = ((k+5).choose 2 + f + 0) := by
    have L : (∑ t₀ ∈ range (k+5), a r t₀) = (∑ t₀ ∈ range (k+4), a r t₀) + a r (k+4) := sum_step a r (k+4)
    rw [m4] at L
    omega
  have h4 (m : ℕ) := (seen_step (m:=m) m4).trans (or_congr (h3 m) Iff.rfl)
  refine ⟨s1, s2, s3, by omega, ?_⟩
  intro m
  rw [h4]
  omega

theorem double_hit (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    (hf : k+5 ≤ f)
    (start : ((∑ t₀ ∈ range (k+1), a r t₀) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f))
    (hit01 : B ((k+2).choose 2 + f + 0))
    (hit02 : B ((k+2).choose 2 + f + 1))
    (free0 : ¬ B ((k+2).choose 2 + f + 2))
    (free1 : ¬ B ((k+3).choose 2 + f + 1))
    (free2 : ¬ B ((k+4).choose 2 + f + 0))
    : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 2) ∧
    (∑ t₀ ∈ range (k+3), a r t₀) = ((k+3).choose 2 + f + 1) ∧
    ((∑ t₀ ∈ range (k+4), a r t₀) = (k+4).choose 2 + f ∧
      ∀ m, (∃ i < k+4, a r i = m) ↔ (0 < m ∧ m ≤ k+3) ∨ m = f) := by
  obtain ⟨s0,h0⟩ := start
  have t1 : (k+2).choose 2 = (k+1).choose 2 + (k+1) := triangle_step (k+0)
  have m1 : a r (k+1) = k+3 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h0]; omega
    · rwa [show (∑ t₀ ∈ range (k+1), a r t₀) + (k+3) = ((k+2).choose 2 + f + 2) by omega]
    · intro m hp hlt
      rw [h0]
      by_cases used : ((0 < m ∧ m ≤ k+0) ∨ m = f)
      · exact Or.inl used
      right
      by_cases h : m = k+1
      · rw [show (∑ t₀ ∈ range (k+1), a r t₀) + m = ((k+2).choose 2 + f + 0) by omega]
        exact hit01
      by_cases h : m = k+2
      · rw [show (∑ t₀ ∈ range (k+1), a r t₀) + m = ((k+2).choose 2 + f + 1) by omega]
        exact hit02
      omega
  have s1 : (∑ t₀ ∈ range (k+2), a r t₀) = ((k+2).choose 2 + f + 2) := by
    have L : (∑ t₀ ∈ range (k+2), a r t₀) = (∑ t₀ ∈ range (k+1), a r t₀) + a r (k+1) := sum_step a r (k+1)
    rw [m1] at L
    omega
  have h1 (m : ℕ) := (seen_step (m:=m) m1).trans (or_congr (h0 m) Iff.rfl)
  have t2 : (k+3).choose 2 = (k+2).choose 2 + (k+2) := triangle_step (k+1)
  have m2 : a r (k+2) = k+1 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h1]; omega
    · rwa [show (∑ t₀ ∈ range (k+2), a r t₀) + (k+1) = ((k+3).choose 2 + f + 1) by omega]
    · intro m hp hlt
      rw [h1]
      by_cases used : (((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+3 = m)
      · exact Or.inl used
      right
      omega
  have s2 : (∑ t₀ ∈ range (k+3), a r t₀) = ((k+3).choose 2 + f + 1) := by
    have L : (∑ t₀ ∈ range (k+3), a r t₀) = (∑ t₀ ∈ range (k+2), a r t₀) + a r (k+2) := sum_step a r (k+2)
    rw [m2] at L
    omega
  have h2 (m : ℕ) := (seen_step (m:=m) m2).trans (or_congr (h1 m) Iff.rfl)
  have t3 : (k+4).choose 2 = (k+3).choose 2 + (k+3) := triangle_step (k+2)
  have m3 : a r (k+3) = k+2 := by
    refine take_move g hb (by omega) ?_ ?_ ?_
    · rw [h2]; omega
    · rwa [show (∑ t₀ ∈ range (k+3), a r t₀) + (k+2) = ((k+4).choose 2 + f + 0) by omega]
    · intro m hp hlt
      rw [h2]
      by_cases used : ((((0 < m ∧ m ≤ k+0) ∨ m = f) ∨ k+3 = m) ∨ k+1 = m)
      · exact Or.inl used
      right
      omega
  have s3 : (∑ t₀ ∈ range (k+4), a r t₀) = ((k+4).choose 2 + f + 0) := by
    have L : (∑ t₀ ∈ range (k+4), a r t₀) = (∑ t₀ ∈ range (k+3), a r t₀) + a r (k+3) := sum_step a r (k+3)
    rw [m3] at L
    omega
  have h3 (m : ℕ) := (seen_step (m:=m) m3).trans (or_congr (h2 m) Iff.rfl)
  refine ⟨s1, s2, by omega, ?_⟩
  intro m
  rw [h3]
  omega
end

section
variable {a : ℕ → ℕ → ℕ} {r f : ℕ} {B F Q : ℕ → Prop}

theorem advance (J : ℕ) (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    (space : ∀ x y, 7 ≤ x → F x → F y → y ≠ x+1 ∧ y ≠ x+3)
    (tri : ∀ x y, 7 ≤ x → F x → F (x+2) → x+2 < y → (F y ∨ y = f) → x+6 < y)
    (bound : ∀ x, F x → x < f)
    (hit : ∀ i e b, J < i → i+2 ≤ f → e ≤ 3 → 22 ≤ b → b+f = 2*i+4 → F (b-e) →
       B ((i+1).choose 2+f+e))
    (src : ∀ i e b, J < i → i+2 ≤ f → e ≤ 3 → 22 ≤ b → b+f = 2*i+4 →
       B ((i+1).choose 2+f+e) → F (b-e) ∨ (e = 1 ∧ F (f-2) ∧ F b ∧ F (b+2)))
    (q0 : ∀ i, (∑ t₀ ∈ range (i+1), a r t₀) = (i+1).choose 2+f → Q i)
    (q1 : ∀ i, (∑ t₀ ∈ range (i+1), a r t₀) = (i+1).choose 2+f+1 → Q i)
    (q2 : ∀ i, (∑ t₀ ∈ range (i+1), a r t₀) = (i+1).choose 2+f+2 → F (f-2) → Q i)
    (q3 : ∀ i b, b+f = 2*i+4 → (∑ t₀ ∈ range (i+1), a r t₀) = (i+1).choose 2+f+3 →
      F b → F (b-2) → Q i)
    (k : ℕ) (j0 : J ≤ k) (hk : f+22 ≤ 2*k+4) (kf : k+2 ≤ f)
    (start : (∑ t₀ ∈ range (k+1), a r t₀) = (k+1).choose 2 + f ∧
      ∀ m, (∃ i < k+1, a r i = m) ↔ (0 < m ∧ m ≤ k+0) ∨ m = f) :
    (∀ i, k ≤ i → i+2 ≤ f → Q i) ∧
     (∀ m, (∃ i < f-1, a r i = m) ↔ (0 < m ∧ m ≤ f-2) ∨ m = f) := by
  have q := q0 k start.1
  by_cases final : k+2 = f
  · exact ⟨fun i lo hi => (show k = i by omega) ▸ q,by
      rw [show f-1 = k+1 by omega, show f-2 = k+0 by omega]; exact start.2⟩
  let b := 2*k+6-f
  have be : b+f = 2*k+6 := by unfold b; omega
  by_cases first : F b
  · have bl := bound b first
    have last : k+4 ≤ f := by omega
    have h1 := hit (k+1) 0 b (by omega) (by omega) (by omega) (by omega) (by omega) first
    by_cases second : F (b+2)
    · have far := tri b f (by omega) first second (bound _ second) (.inr rfl)
      have no (x : ℕ) (h : b+2 < x) (l : x ≤ b+6) : ¬F x :=
        fun hx => (Nat.not_lt_of_ge l) (tri b x (by omega) first second h (.inl hx))
      have valid : k+6 ≤ f := by omega
      by_cases extras : B ((k+2).choose 2+f+1)
      · have near : F (f-2) := by
          rcases src (k+1) 1 b (by omega) (by omega) (by omega) (by omega) (by omega) extras with h|h
          · have := space (b-1) b (by omega) h first; omega
          · exact h.2.1
        have fr1 : ¬B ((k+2).choose 2+f+2) := by
          intro h
          rcases src (k+1) 2 b (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · have h0 : F (b-2+2) := by rwa [show b-2+2 = b by omega]
            have := tri (b-2) (b+2) (by omega) h' h0 (by omega) (.inl second); omega
          · omega
        have fr2 : ¬B ((k+3).choose 2+f+1) := by
          intro h
          rcases src (k+2) 1 (b+2) (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · have := space b (b+2-1) (by omega) first h'; omega
          · exact no _ (by omega) (by omega) h'.2.2.2
        have fr3 : ¬B ((k+4).choose 2+f+0) := by
          intro h
          rcases src (k+3) 0 (b+4) (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · exact no _ (by omega) (by omega) h'
          · omega
        obtain ⟨u,v,z⟩ := double_hit g hb (by omega : k+5 ≤ f) start h1 extras fr1 fr2 fr3
        obtain ⟨w,last'⟩ := advance J g hb space tri bound hit src q0 q1 q2 q3 (k+3) (by omega) (by omega) (by omega) z
        refine ⟨?_,last'⟩
        intro i l h
        rcases show i = k ∨ i = k+1 ∨ i = k+2 ∨ k+3 ≤ i by omega with h'|h'|h'|h'
        · exact h' ▸ q
        · subst i; exact q2 _ u near
        · subst i; exact q1 _ v
        · exact w i h' h
      · have h2 := hit (k+2) 0 (b+2) (by omega) (by omega) (by omega) (by omega) (by omega) second
        have h3 := hit (k+2) 2 (b+2) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by rwa [Nat.add_sub_cancel])
        have fr2 : ¬B ((k+3).choose 2+f+3) := by
          intro h
          rcases src (k+2) 3 (b+2) (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · have := space (b+2-3) b (by omega) h' first; omega
          · omega
        have fr3 : ¬B ((k+4).choose 2+f+1) := by
          intro h
          rcases src (k+3) 1 (b+4) (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · exact no _ (by omega) (by omega) h'
          · exact no _ (by omega) (by omega) h'.2.2.1
        have fr4 : ¬B ((k+5).choose 2+f+0) := by
          intro h
          rcases src (k+4) 0 (b+6) (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
          · exact no _ (by omega) (by omega) h'
          · omega
        obtain ⟨u,v,w,z⟩ := pair g hb valid start h1 extras h2 h3 fr2 fr3 fr4
        obtain ⟨p,last'⟩ := advance J g hb space tri bound hit src q0 q1 q2 q3 (k+4) (by omega) (by omega) (by omega) z
        refine ⟨?_,last'⟩
        intro i l h
        rcases show i = k ∨ i = k+1 ∨ i = k+2 ∨ i = k+3 ∨ k+4 ≤ i by omega with h'|h'|h'|h'|h'
        · exact h' ▸ q
        · subst i; exact q1 _ u
        · subst i; exact q3 _ (b+2) (by omega) v second (by rwa [Nat.add_sub_cancel])
        · subst i; exact q1 _ w
        · exact p i h' h
    · have fr1 : ¬B ((k+2).choose 2+f+1) := by
        intro h
        rcases src (k+1) 1 b (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
        · have := space (b-1) b (by omega) h' first; omega
        · exact second h'.2.2.2
      have fr2 : ¬B ((k+3).choose 2+f+0) := by
        intro h
        rcases src (k+2) 0 (b+2) (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
        · exact second h'
        · omega
      obtain ⟨u,z⟩ := single g hb last start h1 fr1 fr2
      obtain ⟨p,last'⟩ := advance J g hb space tri bound hit src q0 q1 q2 q3 (k+2) (by omega) (by omega) (by omega) z
      refine ⟨?_,last'⟩
      intro i l h
      rcases show i = k ∨ i = k+1 ∨ k+2 ≤ i by omega with h'|h'|h'
      · exact h' ▸ q
      · subst i; exact q1 _ u
      · exact p i h' h
  · have free : ¬B ((k+2).choose 2+f+0) := by
      intro h
      rcases src (k+1) 0 b (by omega) (by omega) (by omega) (by omega) (by omega) h with h'|h'
      · exact first h'
      · omega
    have z := plain g hb (by omega : k+3 ≤ f) start free
    obtain ⟨p,last'⟩ := advance J g hb space tri bound hit src q0 q1 q2 q3 (k+1) (by omega) (by omega) (by omega) z
    refine ⟨?_,last'⟩
    intro i l h
    by_cases eq : i = k
    · exact eq ▸ q
    · exact p i (by omega) h
termination_by f-k
decreasing_by all_goals omega
end

-- The gate now accepts variable e and uses prior profiles only from J.

section
variable {a : ℕ → ℕ → ℕ} {r f : ℕ} {B F : ℕ → Prop}

theorem gate (J : ℕ) (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (hf : a r 0 = f) (big : 40 ≤ f)
    (lo : ∀ s j, (j+1).choose 2 ≤ (∑ t₀ ∈ range j, a s t₀))
    (base : a 0 0 = 1 ∧ a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 3 0 = 11 ∧ a 5 0 = 30 ∧ a 6 0 = 40)
    (hb : ∀ n, B n ↔ ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀))
    (ff : ∀ x, F x ↔ ∃ s < r, a s 0 = x)
    (settled : ∀ s < r, 0 < s → ∀ j, a s 0 ≤ j+1 →
      (∑ t₀ ∈ range j, a s t₀)+(if s = 2 then 2 else a s 0-1) = (j+2).choose 2)
    (early : ∀ s < r, 40 ≤ a s 0 → ∀ i, J ≤ i → a s 0+22 ≤ 2*i+4 → i+2 ≤ a s 0 →
      ∃ d ≤ 3, (∑ t₀ ∈ range (i+1), a s t₀) = (i+1).choose 2+a s 0+d ∧
        (d = 2 → ∃ u < s, a u 0+2 = a s 0) ∧
        (d = 3 → (∃ u < s, a u 0+a s 0 = 2*i+4) ∧ (∃ u < s, a u 0+a s 0 = 2*i+2))) :
    ∀ i e b, J < i → i+2 ≤ f → e+7 ≤ b → 22 ≤ b → b+f = 2*i+4 →
    (F (b-e) → B ((i+1).choose 2+f+e)) ∧
    (B ((i+1).choose 2+f+e) → F (b-e) ∨ (e = 1 ∧ F (f-2) ∧ F b ∧ F (b+2))) := by
  intro i e b low cap small b0 eq
  have tr1 := triangle_step i
  have tr2 : (i+3).choose 2 = (i+2).choose 2 + (i+2) := triangle_step (i+1)
  have fm : StrictMono (fun s => a s 0) := first_increasing g
  have size (s : ℕ) : a s 0 ≤ 30 ∨ 40 ≤ a s 0 := by
    by_cases y : s ≤ 5
    · have w : a s 0 ≤ a 5 0 := fm.monotone y;omega
    · have w : a 6 0 ≤ a s 0 := fm.monotone (by omega);omega
  constructor
  · intro occ
    obtain ⟨s,hs,he⟩ := (ff _).mp occ
    have hp : 2 < s := by
      by_contra! h
      have w : a s 0 ≤ a 2 0 := fm.monotone h
      omega
    have h := settled s hs (by omega) (i+1) (by omega)
    rw [show i+1+2 = i+3 by omega] at h
    rw [if_neg (by omega : s ≠ 2)] at h
    exact (hb _).mpr ⟨s,hs,i+1,by omega,by omega⟩
  · intro occ
    obtain ⟨s,hs,j,hj,he⟩ := (hb _).mp occ
    have lt : a s 0 < a r 0 := fm hs
    have far : a s 0+2 ≤ f ∧ a s 0+3 ≠ f := by
      by_cases h : 7 ≤ a s 0
      · have := spaced g hs h;omega
      · omega
    have above : (∑ t₀ ∈ range (i+2), a s t₀) ≥ (i+3).choose 2 := lo s (i+2)
    have below : (∑ t₀ ∈ range i, a s t₀) ≤ (i+2).choose 2 := by
      by_cases z : s = 0
      · subst s;rw [zero_sum g];omega
      by_cases c : a s 0 ≤ i+1
      · have := settled s hs (by omega) i c;omega
      have h := size s
      obtain ⟨d,hd,u,_⟩ := early s hs (by omega) (i-1) (by omega) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at u

      have tt : (i+1).choose 2 = i.choose 2 + i := by
        rw [Nat.choose_succ_succ' i 1,Nat.choose_one_right,Nat.add_comm]
      omega
    have je : j = i+1 := by
      by_cases h : j ≤ i
      · have := (sum_increasing g s).monotone h;omega
      by_cases hh : i+2 ≤ j
      · have := (sum_increasing g s).monotone hh;omega
      omega
    subst j
    by_cases z : s = 0
    · subst s
      have h : (∑ t₀ ∈ range (i+1), a 0 t₀) = (i+2).choose 2 := zero_sum g _
      omega
    by_cases c : a s 0 ≤ i+2
    · have h := settled s hs (by omega) (i+1) c
      rw [show i+1+2 = i+3 by omega] at h
      split at h
      · omega
      · have pos := (g s 0).1.1
        exact Or.inl ((ff _).mpr ⟨s,hs,by omega⟩)
    have w := size s
    obtain ⟨d,hd,h,tw,th⟩ := early s hs (by omega) i (by omega) (by omega) (by omega)
    by_cases h2 : d = 2
    · obtain ⟨u,hu,eu⟩ := tw h2
      have := sparse g hu hs (by omega)
      omega
    obtain ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := th (by omega)
    exact Or.inr ⟨by omega, (ff _).mpr ⟨s,hs,by omega⟩,
      (ff _).mpr ⟨v,hv.trans hs,by omega⟩,(ff _).mpr ⟨u,hu.trans hs,by omega⟩⟩
end

/- The sum of distinct positive labels is minimal only for an initial interval.
   The maximum induction follows the method in A399908.R2.H1. -/
theorem minimal_sum (S : Finset ℕ) (pos : ∀ x ∈ S, 0 < x) :
    (S.card+1).choose 2 ≤ ∑ x ∈ S, x ∧
    ((∑ x ∈ S, x) ≤ (S.card+1).choose 2 → S = Icc 1 S.card) := by
  revert pos
  induction S using Finset.induction_on_max
  · intro _; simp
  · rename_i a S hlt ih
    intro hp
    have ha : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have hsub : S ⊆ Ico 1 a := fun x hx =>
      mem_Ico.mpr ⟨hp x (mem_insert_of_mem hx), hlt x hx⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    have ap := hp a (mem_insert_self ..)
    obtain ⟨low,sharp⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    rw [card_insert_of_notMem ha, sum_insert ha, triangle_step]
    refine ⟨by omega, ?_⟩
    intro cap
    have top : a = S.card+1 := by omega
    apply eq_of_subset_of_card_le
    · intro x hx
      have xp := hp _ hx
      rcases mem_insert.mp hx with same | old
      · exact mem_Icc.mpr ⟨xp,by omega⟩
      · exact mem_Icc.mpr ⟨xp,by have := hlt x old; omega⟩
    · rw [card_insert_of_notMem ha,Nat.card_Icc]
      omega

theorem lower_prefix {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (s j : ℕ) :
    (j+1).choose 2 ≤ (∑ t₀ ∈ range j, a s t₀) := by
  have lo := (minimal_sum ((range j).image (a s)) (by
    intro x hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    exact (g s t).1.1)).1
  rw [card_image_of_injective _ (injective_row g s),card_range,
      sum_image (injective_row g s).injOn] at lo
  exact lo

theorem after_first {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r i : ℕ) :
    let S := (range i).image (fun t => a r (t+1))
    S.card = i ∧ (∀ x ∈ S, 0 < x) ∧
    (∑ t₀ ∈ range (i+1), a r t₀) = (∑ x ∈ S, x) + a r 0 := by
  have inj : Function.Injective (fun t => a r (t+1)) :=
    fun _ _ eq => Nat.succ.inj (injective_row g r eq)
  refine ⟨by rw [card_image_of_injective _ inj,card_range], ?_, ?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (g _ _).1.1
  · rw [sum_image inj.injOn]
    exact sum_range_succ' (a r) i

/-- One feasible improvement unless a collision occurs, valid before F.
    The decrease is at least one whenever the prefix is not already clean. -/
theorem trial {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r i h : ℕ) (hp : 0 < h)
    (small : i+1 < a r 0)
    (cap : (∑ t₀ ∈ range (i+1), a r t₀) ≤ (i+1).choose 2 + a r 0 + h) :
    ∃ x, 0 < x ∧ (∀ t < i+1, a r t ≠ x) ∧
      (i+2).choose 2 + a r 0 ≤ (∑ t₀ ∈ range (i+1), a r t₀) + x ∧
      (∑ t₀ ∈ range (i+1), a r t₀) + x + 1 ≤ (i+2).choose 2 + a r 0 + h := by
  let S := (range i).image (fun t => a r (t+1))
  obtain ⟨sc,sp,sm⟩ := after_first g r i
  change S.card = i at sc
  change ∀ x ∈ S, 0 < x at sp
  change (∑ t₀ ∈ range (i+1), a r t₀) = (∑ x ∈ S,x) + a r 0 at sm
  have tryOne (x : ℕ) (xp : 0 < x) (xl : x ≤ i+1) (fresh : x ∉ S) :
      (∀ t < i+1, a r t ≠ x) ∧
      (i+2).choose 2 + a r 0 ≤ (∑ t₀ ∈ range (i+1), a r t₀) + x := by
    constructor
    · intro t ht eq
      cases t with
      | zero => omega
      | succ t => exact fresh (mem_image.mpr ⟨t,mem_range.mpr (by omega),eq⟩)
    · have lo := (minimal_sum (insert x S) (by
        intro y hy
        rcases mem_insert.mp hy with rfl | old
        · exact xp
        · exact sp _ old)).1
      rw [card_insert_of_notMem fresh,sc,sum_insert fresh] at lo
      change (i+2).choose 2 ≤ x + ∑ y ∈ S, y at lo
      omega
  have tri := triangle_step i
  by_cases full : Icc 1 i ⊆ S
  · have eq := eq_of_subset_of_card_le full (by rw [Nat.card_Icc,sc]; omega)
    have fresh : i+1 ∉ S := by rw [← eq]; simp
    have total : (∑ x ∈ S, x) = (i+1).choose 2 := by rw [← eq,sum_interval]
    obtain ⟨u,v⟩ := tryOne (i+1) (by omega) le_rfl fresh
    exact ⟨i+1,by omega,u,v,by omega⟩
  · obtain ⟨x,xi,no⟩ := not_subset.mp full
    obtain ⟨xp,xl⟩ := mem_Icc.mp xi
    obtain ⟨u,v⟩ := tryOne x xp (by omega) no
    exact ⟨x,xp,u,v,by omega⟩

/-- The moving empty interval forces recovery in the actual greedy row. -/
theorem recover {a : ℕ → ℕ → ℕ} (g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀))) (r I h b : ℕ)
    (parity : b + a r 0 = 2*I+4) (size : h+20 ≤ b) (room : I+h+2 ≤ a r 0)
    (gap : ∀ s < r, 11 ≤ a s 0 → b+3-h ≤ a s 0 → a s 0 ≤ b+2*h → False)
    (source : ∀ j e z, I < j → j+2 ≤ a r 0 → e+7 ≤ z → 22 ≤ z →
      z + a r 0 = 2*j+4 →
      (∃ s < r, ∃ t, 0 < t ∧ (j+1).choose 2 + a r 0 + e = (∑ t₀ ∈ range t, a s t₀)) →
      (∃ s < r, a s 0 = z-e) ∨ (e = 1 ∧ ∃ s < r, a s 0 = z))
    (entry : (∑ t₀ ∈ range (I+1), a r t₀) ≤ (I+1).choose 2+a r 0+h) :
    (∑ t₀ ∈ range (I+h+1), a r t₀) = (I+h+1).choose 2 + a r 0 ∧
    ∀ x, (∃ i < I+h+1, a r i = x) ↔ (0 < x ∧ x ≤ I+h) ∨ x = a r 0 := by
  have run : ∀ k ≤ h, (∑ t₀ ∈ range (I+k+1), a r t₀)+k ≤ (I+k+1).choose 2 + a r 0 + h := by
    intro k
    induction k with
    | zero => intro _; exact entry
    | succ k ih =>
      intro kh
      have old := ih (by omega)
      obtain ⟨x,pos,fresh,lo,hi⟩ := trial g r (I+k) (h-k) (by omega) (by omega) (by omega)
      let e := (∑ t₀ ∈ range (I+k+1), a r t₀) + x - ((I+k+2).choose 2 + a r 0)
      have eq : (I+k+2).choose 2 + a r 0 + e = (∑ t₀ ∈ range (I+k+1), a r t₀) + x := by
        unfold e; omega
      have legal : (0 < x ∧ (∀ j₀ < (I+k+1), a r j₀ ≠ x) ∧ ∀ s₀ < r, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range (I+k+1), a r t₀) + x ≠ (∑ t₀ ∈ range l₀, a s₀ t₀)) := by
        refine ⟨pos,fresh,?_⟩
        intro s sr t tp hit
        have bad := source (I+k+1) e (b+2*(k+1)) (by omega) (by omega)
          (by omega) (by omega) (by omega) ⟨s,sr,t,tp,eq.trans hit⟩
        rcases bad with ⟨u,ur,hu⟩ | ⟨_,v,vr,hv⟩
        · exact gap u ur (by omega) (by omega) (by omega)
        · exact gap v vr (by omega) (by omega) (by omega)
      have best := (g r (I+k+1)).2 legal
      change (∑ t₀ ∈ range (I+k+1+1), a r t₀) + (k+1) ≤ (I+k+2).choose 2 + a r 0 + h
      rw [sum_step]
      omega
  have last := run h le_rfl
  let S := (range (I+h)).image (fun t => a r (t+1))
  obtain ⟨sc,sp,sm⟩ := after_first g r (I+h)
  change S.card = I+h at sc
  change ∀ x ∈ S, 0 < x at sp
  change (∑ t₀ ∈ range (I+h+1), a r t₀) = (∑ x ∈ S,x) + a r 0 at sm
  have minimum := minimal_sum S sp
  rw [sc] at minimum
  have full := minimum.2 (by omega)
  refine ⟨by omega,?_⟩
  intro x
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact .inr rfl
    | succ j =>
      have mem : a r (j+1) ∈ S := mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
      rw [full] at mem
      exact .inl (mem_Icc.mp mem)
  · rintro (pair | rfl)
    · have mem : x ∈ S := by rw [full]; exact mem_Icc.mpr pair
      obtain ⟨t,ht,eq⟩ := mem_image.mp mem
      exact ⟨t+1,Nat.succ_lt_succ (mem_range.mp ht),eq⟩
    · exact ⟨0,by omega,rfl⟩

/-- The first labels alone determine each next search. -/
theorem select_windows (f : ℕ → ℕ) (inc : StrictMono f) :
    ∃ B : ℕ → ℕ, B 39 = 20 ∧ ∀ r ≥ 40,
      IsLeast {b : ℕ | B (r-1) + 2*(r/8) ≤ b ∧ b % 2 = f r % 2 ∧
        ∀ s < r, 11 ≤ f s → b+3-r/8 ≤ f s → f s ≤ b+2*(r/8) → False} (B r) := by
  let candidates (r k : ℕ) := {b : ℕ | k + 2*(r/8) ≤ b ∧ b % 2 = f r % 2 ∧
    ∀ s < r, 11 ≤ f s → b+3-r/8 ≤ f s → f s ≤ b+2*(r/8) → False}
  have many (r k : ℕ) : (candidates r k).Nonempty := by
    refine ⟨2*(k+r)+f r, by omega, by omega, ?_⟩
    intro s hs _ low _
    have := inc hs
    omega
  let B : ℕ → ℕ := Nat.rec 20 (fun t prev =>
    if t+1 < 40 then 20 else sInf (candidates (t+1) prev))
  have recB (r : ℕ) :
      B (r+1) = if r+1 < 40 then 20 else sInf (candidates (r+1) (B r)) := rfl
  refine ⟨B, ?_, ?_⟩
  · exact (recB 38).trans (if_pos (by omega))
  · rintro (_ | r) hr
    · omega
    change IsLeast (candidates (r+1) (B r)) (B (r+1))
    rw [recB,if_neg (by omega)]
    exact ⟨Nat.sInf_mem (many _ _),fun _ h => Nat.sInf_le h⟩

/- Charge all rejected parity pairs to intervals around the previous starts.
    The charge is cumulative across all rows and each integer is counted once. -/
set_option maxHeartbeats 1200000 in
theorem window_budget (f B : ℕ → ℕ) (seed : B 39 = 20)
    (chosen : ∀ r ≥ 40,
      IsLeast {b : ℕ | B (r-1) + 2*(r/8) ≤ b ∧ b % 2 = f r % 2 ∧
        ∀ s < r, 11 ≤ f s → b+3-r/8 ≤ f s → f s ≤ b+2*(r/8) → False} (B r)) :
    ∀ r ≥ 40, 8*B r + 1712 ≤ 4*r*r+r := by
  let spans (r s : ℕ) := Icc (f s - 2*(r/8)) (f s + r/8 - 2)
  let used (r : ℕ) := ((range r).biUnion (spans r)) ∩ range (B r)
  have step (r : ℕ) (hr : 40 ≤ r) :
      B r + (used (r-1)).card ≤ B (r-1) + 2*(r/8) + 1 + (used r).card := by
    let low := B (r-1) + 2*(r/8) + 1
    have grow : B (r-1) + 2*(r/8) ≤ B r := (chosen r hr).1.1
    have cover : Ico low (B r) ⊆ used r := by
      intro x hx
      obtain ⟨xl,xu⟩ := mem_Ico.mp hx
      unfold low at xl
      let y := if x % 2 = f r % 2 then x else x-1
      have yh : B (r-1) + 2*(r/8) ≤ y ∧ y % 2 = f r % 2 ∧ y < B r ∧
          y ≤ x ∧ x ≤ y+1 := by
        unfold y
        split <;> omega
      have struck : ∃ s < r, 11 ≤ f s ∧ y+3-r/8 ≤ f s ∧ f s ≤ y+2*(r/8) := by
        by_contra none
        have bad : B r ≤ y := (chosen r hr).2 ⟨yh.1,yh.2.1, fun s sr big l u =>
          none ⟨s,sr,big,l,u⟩⟩
        omega
      obtain ⟨s,sr,_,lo,hi⟩ := struck
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨s,mem_range.mpr sr,
        mem_Icc.mpr ⟨by omega,by omega⟩⟩,mem_range.mpr xu⟩
    have old : used (r-1) ⊆ used r := by
      intro x hx
      obtain ⟨left,right⟩ := mem_inter.mp hx
      obtain ⟨s,mem,inSpan⟩ := mem_biUnion.mp left
      obtain ⟨l,u⟩ := mem_Icc.mp inSpan
      have sr := mem_range.mp mem
      have xr := mem_range.mp right
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨s,mem_range.mpr (by omega),
        mem_Icc.mpr ⟨by omega,by omega⟩⟩,mem_range.mpr (by omega)⟩
    have apart : Disjoint (used (r-1)) (Ico low (B r)) := by
      apply disjoint_left.mpr
      intro x h1 h2
      have prior := mem_range.mp (mem_inter.mp h1).2
      have later := (mem_Ico.mp h2).1
      unfold low at later
      omega
    have size := card_le_card (union_subset old cover)
    rw [card_union_of_disjoint apart,Nat.card_Ico] at size
    unfold low at size
    omega
  have cumul (r : ℕ) (hr : 39 ≤ r) :
      8*B r + 1712 ≤ r*(r+1)+8*r+8*(used r).card := by
    induction r,hr using Nat.le_induction with
    | base => rw [seed]; omega
    | succ r hr ih =>
      have now := step (r+1) (by omega)
      rw [Nat.add_sub_cancel] at now
      have diff : (r+1)*(r+1+1) = r*(r+1)+2*(r+1) := by ring
      rw [diff]
      omega
  intro r hr
  have capacity : (used r).card ≤ r*(3*(r/8)-1) := by
    have sub : used r ⊆ (range r).biUnion (spans r) := inter_subset_left
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _ ∈ range r, (3*(r/8)-1) := by
        apply sum_le_sum
        intro s _
        unfold spans
        rw [Nat.card_Icc]
        omega
      _ = _ := by simp
  have around : 8*(3*(r/8)-1)+8 ≤ 3*r := by omega
  have cost := Nat.mul_le_mul_left r around
  have total := cumul r (by omega)
  nlinarith

/-- The window leaves enough columns for every recovery and every late block. -/
theorem window_room (f B : ℕ → ℕ) (floor : ∀ r, 1+(r+1).choose 2 ≤ f r)
    (budget : ∀ r ≥ 40, 8*B r + 1712 ≤ 4*r*r+r) (r : ℕ) (hr : 40 ≤ r) :
    (f r + B r - 4)/2 + r/8 + 2 ≤ f r := by
  have size := budget r hr
  have lower := floor r
  have twice : 2*(r+1).choose 2 = r*(r+1) := by
    rw [Nat.choose_two_right,Nat.add_sub_cancel,Nat.mul_comm r (r+1)]
    have even : 2 ∣ (r+1)*r := by
      rcases Nat.even_or_odd r with ev | od
      · exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp ev) _
      · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp (show Even (r+1) by
          obtain ⟨n, hn⟩ := od; exact ⟨n+1,by omega⟩)) _
    exact Nat.mul_div_cancel' even
  have room : B r + 2*(r/8) ≤ f r := by
    have e := show 8*(r/8) ≤ r by omega
    nlinarith
  omega

/- Use the local form of the late block recursion of A399908.R2.
   Only profiles at and after the current entrance count are available. -/
set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a399907_R3.H2 := by
  intro initial scalar
  let a := fun r => row (r+1)
  have g : (∀ r₀ k₀, IsLeast {m₀ : ℕ | (0 < m₀ ∧ (∀ j₀ < k₀, a r₀ j₀ ≠ m₀) ∧ ∀ s₀ < r₀, ∀ l₀ : ℕ, 0 < l₀ → (∑ t₀ ∈ range k₀, a r₀ t₀) + m₀ ≠ (∑ t₀ ∈ range l₀, a s₀ t₀))} (a r₀ k₀)) := actual
  let f := fun r => a r 0
  have fm : StrictMono f := first_increasing g
  obtain ⟨base,tw,forty,packed,seedProf⟩ := initial
  have sm : a 1 0 = 2 ∧ a 2 0 = 4 ∧ a 2 1 = 3 ∧ a 2 2 = 1 :=
    ⟨base.2.1,base.2.2.1,tw⟩
  change f 40 = 1998 at forty
  obtain ⟨B,seed,chosen⟩ := select_windows f fm
  have cap := window_budget f B seed chosen
  have room := window_room f B (start_floor g) cap
  let I := fun r => (f r + B r - 4)/2
  let J := fun r => if r < 40 then 1008 else I r + r/8
  have spacing (s r : ℕ) (lo : 39 ≤ s) (lt : s < r) :
      B s + 2*(r/8) ≤ B r := by
    have mono (t : ℕ) (st : s ≤ t) : B s ≤ B t := by
      induction t,st using Nat.le_induction with
      | base => exact le_rfl
      | succ t st ih =>
        have step := (chosen (t+1) (by omega)).1.1
        rw [Nat.add_sub_cancel] at step
        omega
    have now := (chosen r (by omega)).1.1
    have := mono (r-1) (by omega)
    omega
  have separated (s r : ℕ) (hr : 40 ≤ r) (hs : s < r) : J s ≤ I r := by
    have lower := spacing 39 r le_rfl (by omega)
    have high := fm.monotone hr
    unfold J I
    split
    · omega
    · have := spacing s r (by omega) hs
      have := fm hs
      omega
  have allrows (r : ℕ) :
      (3 ≤ r → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0) ∧
      (40 ≤ a r 0 → ∀ i, J r ≤ i → i+2 ≤ a r 0 →
      ∃ d ≤ 3, (∑ t₀ ∈ range (i+1), a r t₀) = (i+1).choose 2+a r 0+d ∧
        (d = 2 → ∃ u < r, a u 0+2 = a r 0) ∧
        (d = 3 → (∃ u < r, a u 0+a r 0 = 2*i+4) ∧
                 (∃ u < r, a u 0+a r 0 = 2*i+2))) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases little : r < 40
      · have eqJ : J r = 1008 := if_pos little
        rw [eqJ]
        exact ⟨packed r little, seedProf r little⟩
      have rr : 40 ≤ r := by omega
      have b0 := spacing 39 r le_rfl (by omega)
      have high := fm.monotone rr
      have big : 40 ≤ f r := by omega
      have size : r/8+20 ≤ B r := by omega
      have parity : B r + f r = 2*I r + 4 := by
        have same := (chosen r rr).1.2.1
        unfold I
        omega
      have bnd : I r + r/8 + 2 ≤ f r := room r rr
      let A := fun x => ∃ s < r, a s 0 = x
      let occupied := fun n => ∃ s < r, ∃ j, 0 < j ∧ n = (∑ t₀ ∈ range j, a s t₀)
      let Q := fun i : ℕ => ∃ d ≤ 3, (∑ t₀ ∈ range (i+1), a r t₀) = (i+1).choose 2+f r+d ∧
        (d = 2 → ∃ u < r, a u 0+2 = f r) ∧
        (d = 3 → (∃ u < r, a u 0+f r = 2*i+4) ∧ (∃ u < r, a u 0+f r = 2*i+2))
      have bd : ∀ x, A x → x < f r := by
        rintro _ ⟨s,hs,rfl⟩
        exact fm hs
      have space : ∀ x y, 7 ≤ x → A x → A y → y ≠ x+1 ∧ y ≠ x+3 := by
        rintro _ _ low ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
        by_cases st : s < t
        · exact spaced g st low
        · have e : a t 0 ≤ a s 0 := fm.monotone (by omega)
          omega
      have tri : ∀ x y, 7 ≤ x → A x → A (x+2) → x+2 < y → (A y ∨ y = f r) → x+6 < y := by
        rintro x y low ⟨s,hs,es⟩ ⟨t,ht,et⟩ highY alt
        obtain ⟨u,eu⟩ : ∃ u, a u 0 = y := by
          rcases alt with ⟨u,_,e⟩|e
          · exact ⟨u,e⟩
          · exact ⟨r,e.symm⟩
        have st : s < t := fm.lt_iff_lt.mp (show a s 0 < a t 0 by omega)
        have tu : t < u := fm.lt_iff_lt.mp (show a t 0 < a u 0 by omega)
        have := sparse g st tu (by omega)
        omega
      have p := gate (J:=I r) (B:=occupied) (F:=A) (f:=f r) (r:=r) g rfl big
        (lower_prefix g) base (fun _ => Iff.rfl) (fun _ => Iff.rfl) (by
          intro s hs pos j late
          have prev := range_from_prefix g (r-1) sm
            (fun u hu ur => (ih u (by omega)).1 hu) s pos (by omega)
          exact prev.2.1 j (by omega)) (by
          intro s hs sx i il _ ix
          exact (ih s hs).2 sx i ((separated s r rr hs).trans il) ix)
      have enter := recover g r (I r) (r/8) (B r) parity size bnd (chosen r rr).1.2.2
        (by
          intro j e z ji jcap ze zlo zs hit
          rcases (p j e z ji jcap ze zlo zs).2 hit with real | exc
          · exact Or.inl real
          · exact Or.inr ⟨exc.1,exc.2.2.1⟩)
        (scalar B seed chosen r rr)
      obtain ⟨w,fin⟩ := advance (I r) (Q:=Q) (B:=occupied) (F:=A) (r:=r) g
        (fun _ => Iff.rfl) space tri bd
        (fun i e b l m n h eq => (p i e b l m (by omega) h eq).1)
        (fun i e b l m n h eq => (p i e b l m (by omega) h eq).2)
        (fun i h => ⟨0,by decide,h,by simp⟩)
        (fun i h => ⟨1,by decide,h,by simp⟩)
        (by
          rintro i h ⟨u,hu,eu⟩
          exact ⟨2,by decide,h,(fun _ => ⟨u,hu,by omega⟩),by simp⟩)
        (by
          rintro i b he h ⟨u,hu,eu⟩ ⟨v,hv,ev⟩
          have t := (g v 0).1.1
          exact ⟨3,by decide,h,by simp,
            fun _ => ⟨⟨u,hu,by omega⟩,⟨v,hv,by omega⟩⟩⟩)
        (I r+r/8) (by omega) (by omega) bnd enter
      constructor
      · intro _ i hi ei
        change i+1 < f r at ei
        have z := (fin (a r i)).mp ⟨i,by omega,rfl⟩
        have ne : f r ≠ a r i := (g r i).1.2.1 0 hi
        change a r i+1 < f r
        omega
      · intro _ i l h
        have eqJ : J r = I r+r/8 := if_neg little
        exact w i (by omega) h
  intro n hn i
  let r := n-1
  have hr : 3 ≤ r := by unfold r; omega
  have done := range_from_prefix g r sm (fun u hu _ => (allrows u).1 hu) r (by omega) le_rfl
  have e := done.2.2
  simp only [if_neg (show r ≠ 2 by omega)] at e
  have avoid := ((e _).mpr rfl).2
  have eqn : n = r+1 := by unfold r; omega
  rw [eqn]
  exact fun hit => avoid ⟨i,hit⟩

end OMA.R_oeis_a399907_R3_H2_R1
