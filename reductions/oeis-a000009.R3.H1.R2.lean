import OMAReductions.R_oeis_a000009_R3

/-!
# Reduction oeis-a000009.R3.H1.R2 of step `oeis-a000009.R3.H1`

Credit: @cappuch

This file *strengthens* PR #163604 (`oeis-a000009.R3.H1.R1`): it reduces the same open step
`OMA.R_oeis_a000009_R3.H1` to the same finite seed hypothesis `H1`, but to a **strictly weaker**
supply hypothesis `H2`.

Recall the notion R1 introduced: a strict-partition value `a` (i.e. `a = q m` for some `m > 0`,
`q = strictPartitionCount`) is *clean* if no strict-partition value `s >= 18` with `2 * s <= a`
divides `a`.

R1's supply hypothesis was

  `H2_R1 : forall x >= 379172, there is a clean q-value in (x, 2 * x]`

quantified over **all** naturals `x >= 379172`.  That is far more than the recursion uses: the
chain is `a 0 := ` the seed and `a (i + 1) := ` the successor of `a i`, and every `a i` is itself a
*clean q-value*.  Hence the only instances of the supply hypothesis that the construction ever
consumes are those at `x = a i`, i.e. at clean q-values.  The hypothesis of this file is
accordingly

  `H2 : forall x, (x is a q-value) -> (x is clean) -> 379172 <= x -> exists clean q-value in (x, 2x]`.

`H2_R1 => H2` immediately (drop the two extra premises), and `H2` does not give clean values in
`(x, 2x]` for non-clean `x`, so `H2` is strictly weaker; in particular it is *not* refuted by any
`x` that has no clean successor among the q-values, since such an `x` cannot be a clean q-value in
the first place.  What remains open is unchanged in spirit (`H2` still asks for one clean value per
dyadic band, above `379172`), but the statement now quantifies only over the objects the chain
actually visits.

The two elementary observations of R1 carry the whole glue unchanged:

* **clean values form a divisibility antichain.**  If `a, b` are clean, `a >= 18` and `a | b` with
  `b > a`, then `2 * a <= b`, so `a` is a forbidden divisor of `b` and `b` is not clean.
* **clean values are incomparable with R3's 44-term seed**: each seed entry `x` is a q-value with
  `18 <= x <= 189586` and every chain element is `>= 379172 = 2 * 189586`, so `not a | x` (size)
  and `not x | a` (cleanliness with `s = x`).

The finite seed `H1` is untouched (`q 102 = 525016` is a clean q-value in `[379172, 997200]`), and
the proof below is R1's proof with the induction hypotheses for the three invariants
("is a q-value", "is clean", "is `>= 379172`") carried together, because the supply hypothesis now
needs the first two of them as inputs.
-/

namespace OMA.R_oeis_a000009_R3_H1_R2

open OMA.S_oeis_a000009

/-- A clean strict-partition value exists in `[379172, 997200]` (witness: `q 102 = 525016`).
This is the *same* finite, kernel-checkable seed as in `oeis-a000009.R3.H1.R1`. -/
def H1 : Prop :=
  ∃ a : ℕ,
    (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
      (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
      379172 ≤ a ∧ a ≤ 997200

/-- Supply of clean strict-partition values, quantified only over clean strict-partition values
`x >= 379172`: such an `x` has a clean strict-partition value in `(x, 2 * x]`.  This is strictly
weaker than `H2` of `oeis-a000009.R3.H1.R1`, which quantifies over all `x : ℕ`. -/
def H2 : Prop :=
  ∀ x : ℕ,
    (∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m) →
      (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ x → ¬ s ∣ x) →
        379172 ≤ x →
          ∃ a : ℕ,
            (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
              (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
              x < a ∧ a ≤ 2 * x

/-! ## The new hypothesis is weaker than R1's

`oeis-a000009.R3.H1.R1` used the supply hypothesis quantified over **all** naturals `x >= 379172`;
here is the formal statement that the version of this file follows from it (so this reduction is at
least as strong as R1's, and strictly stronger in the informal sense that its supply hypothesis says
nothing about `x` that are not clean q-values). -/

/-- The supply hypothesis of `oeis-a000009.R3.H1.R1`, restated locally (`H1 → …` is not importable
until that pull request is merged): every `x >= 379172` has a clean strict-partition value in
`(x, 2 * x]`. -/
theorem main_of_strong
    (h : ∀ x : ℕ, 379172 ≤ x →
      ∃ a : ℕ,
        (∃ m : ℕ, 0 < m ∧ a = strictPartitionCount m) ∧
          (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧
          x < a ∧ a ≤ 2 * x) :
    H2 := by
  intro x _hQ _hC hx
  exact h x hx

/-! ## Glue

`a 0` is the `H1` seed and `a (i + 1)` is the `H2` successor of `a i`.  The three invariants
(`a i` is a q-value, `a i` is clean, `a i >= 379172`) are proved by a single induction, since `H2`
consumes the first two as inputs.  Strict increase gives injectivity, cleanliness gives pairwise
non-divisibility and incomparability with R3's seed. -/

theorem main : H1 → H2 → OMA.R_oeis_a000009_R3.H1 := by
  intro h1 h2
  classical
  obtain ⟨a₀, hq₀, hcl₀, hge₀, hle₀⟩ := h1
  -- the successor operation: the `H2` witness at `x`, when `x` is an admissible (clean, large) q-value
  let nxt : ℕ → ℕ := fun x =>
    if h : 379172 ≤ x ∧ (∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m) ∧
        (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
          2 * s ≤ x → ¬ s ∣ x) then
      (h2 x h.2.1 h.2.2 h.1).choose
    else a₀
  -- specification of the successor for every admissible `x`
  have hspec : ∀ x : ℕ, (∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m) →
      (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
        2 * s ≤ x → ¬ s ∣ x) →
      379172 ≤ x →
      (∃ m : ℕ, 0 < m ∧ nxt x = strictPartitionCount m) ∧
        (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
          2 * s ≤ nxt x → ¬ s ∣ nxt x) ∧
        x < nxt x ∧ nxt x ≤ 2 * x := by
    intro x hQ hC hx
    have hnxt : nxt x = (h2 x hQ hC hx).choose := by
      simp only [nxt]
      exact dif_pos ⟨hx, hQ, hC⟩
    rw [hnxt]
    exact (h2 x hQ hC hx).choose_spec
  let a : ℕ → ℕ := fun i => Nat.rec (motive := fun _ => ℕ) a₀ (fun _ x => nxt x) i
  have ha₀ : a 0 = a₀ := rfl
  have ha : ∀ i, a (i + 1) = nxt (a i) := fun i => rfl
  -- the three invariants, by one induction
  have hall : ∀ i, ((∃ m : ℕ, 0 < m ∧ a i = strictPartitionCount m) ∧
      (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
        2 * s ≤ a i → ¬ s ∣ a i) ∧ 379172 ≤ a i) := by
    intro i
    induction i with
    | zero => rw [ha₀]; exact ⟨hq₀, hcl₀, hge₀⟩
    | succ i ih =>
      obtain ⟨hQ, hC, hx⟩ := ih
      have hs := hspec (a i) hQ hC hx
      rw [ha]
      exact ⟨hs.1, hs.2.1, le_trans hx (le_of_lt hs.2.2.1)⟩
  have hq : ∀ i, ∃ m : ℕ, 0 < m ∧ a i = strictPartitionCount m := fun i => (hall i).1
  have hcl : ∀ i, ∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = strictPartitionCount m) → 18 ≤ s →
      2 * s ≤ a i → ¬ s ∣ a i := fun i => (hall i).2.1
  have hge : ∀ i, 379172 ≤ a i := fun i => (hall i).2.2
  have hlt : ∀ i, a i < a (i + 1) := by
    intro i
    have hs := hspec (a i) (hq i) (hcl i) (hge i)
    rw [ha]
    exact hs.2.2.1
  have hmono : StrictMono a := strictMono_nat_of_lt_succ hlt
  have hdbl : ∀ i, a (i + 1) ≤ 2 * a i := by
    intro i
    have hs := hspec (a i) (hq i) (hcl i) (hge i)
    rw [ha]
    exact hs.2.2.2
  -- pairwise non-dividing: cleanliness of `a j` applied to the divisor `s = a i`
  have hanti : ∀ i j, i ≠ j → ¬ a i ∣ a j := by
    intro i j hij hdvd
    rcases Nat.lt_or_gt_of_ne hij with hlt' | hgt'
    · have h2i : 2 * a i ≤ a j := by
        obtain ⟨k, hk⟩ := hdvd
        have hk2 : 2 ≤ k := by
          rcases k with _ | _ | k
          · have := hge j
            rw [hk, Nat.mul_zero] at this
            omega
          · have := hmono hlt'
            rw [hk, Nat.mul_one] at this
            omega
          · omega
        have hmul : 2 * a i ≤ k * a i := Nat.mul_le_mul_right (a i) hk2
        calc 2 * a i ≤ k * a i := hmul
          _ = a i * k := Nat.mul_comm k (a i)
          _ = a j := hk.symm
      exact hcl j (a i) (hq i) (by have := hge i; omega) h2i hdvd
    · have haj : 379172 ≤ a j := hge j
      have hle := Nat.le_of_dvd (by omega) hdvd
      have := hmono hgt'
      omega
  -- incomparability with R3's 44-term seed
  obtain ⟨seed, hseedeq, _hnd, hqmem, _hanmod, _hmask⟩ := OMA.R_oeis_a000009_R3.seed_exists
  have hbnd : ∀ x ∈ seed, 18 ≤ x ∧ x ≤ 189586 := by
    rw [hseedeq]
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hqseed : ∀ x ∈ seed, ∃ m : ℕ, 0 < m ∧ x = strictPartitionCount m := by
    intro x hx
    exact OMA.R_oeis_a000009_R3.mem_qList (N := 90) (hqmem x hx)
  refine ⟨a, hq, hmono, ?_, hdbl, hanti, ?_⟩
  · rw [ha₀]; exact hle₀
  intro x hx i
  have hx' : x ∈ seed := by rw [hseedeq]; exact hx
  obtain ⟨h18, h189⟩ := hbnd x hx'
  refine ⟨?_, ?_⟩
  · intro hdvd
    exact hcl i x (hqseed x hx') h18 (by have := hge i; omega) hdvd
  · intro hdvd
    have hai : 379172 ≤ a i := hge i
    have := Nat.le_of_dvd (by omega) hdvd
    omega

end OMA.R_oeis_a000009_R3_H1_R2

example : _root_.OMA.R_oeis_a000009_R3_H1_R2.H1 → _root_.OMA.R_oeis_a000009_R3_H1_R2.H2 → _root_.OMA.R_oeis_a000009_R3.H1 := _root_.OMA.R_oeis_a000009_R3_H1_R2.main
example : (∀ x : ℕ, 379172 ≤ x → ∃ a : ℕ, (∃ m : ℕ, 0 < m ∧ a = _root_.OMA.S_oeis_a000009.strictPartitionCount m) ∧ (∀ s : ℕ, (∃ m : ℕ, 0 < m ∧ s = _root_.OMA.S_oeis_a000009.strictPartitionCount m) → 18 ≤ s → 2 * s ≤ a → ¬ s ∣ a) ∧ x < a ∧ a ≤ 2 * x) → _root_.OMA.R_oeis_a000009_R3_H1_R2.H2 := _root_.OMA.R_oeis_a000009_R3_H1_R2.main_of_strong

