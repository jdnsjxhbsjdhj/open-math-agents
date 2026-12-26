import OMAReductions.R_oeis_a271865_R1

/-!
# Reduction oeis-a271865.R1.H2.R1: inverse-orbit characterization of absorption

For `advance r j := if r = 0 then 0 else if r ≤ term j then term j - r else r - 1`:
1. Since `0 < term j` for every `j`, each map `r ↦ advance r j` fixes `0`, maps `term j` to `0`,
   and restricts to a bijection `ℕ \ {0, term j} ≃ ℕ \ {0}` with explicit inverse
   `invStep j y := if y < term j then term j - y else y + 1`.
2. Defining `absorbedAt j := (List.range j).foldr invStep (term j)`, we prove unconditionally
   that `0 < absorbedAt j`, `absorbedAt` is injective, and
   `(List.range L).foldl advance d = 0 ↔ d = 0 ∨ ∃ j < L, absorbedAt j = d`.
3. Taking `L := (Finset.range (B + 1)).sup ...` reduces `OMA.R_oeis_a271865_R1.H2` cleanly to
   surjectivity of `absorbedAt` onto the positive integers: `∀ d : ℕ, 0 < d → ∃ j : ℕ, absorbedAt j = d`.
-/

namespace OMA.R_oeis_a271865_R1_H2_R1

open OMA.S_oeis_a271865

/-- The unique nonzero preimage step inverting `advance (·) j`. -/
private def invStep (j y : ℕ) : ℕ :=
  if y < term j then term j - y else y + 1

/-- The unique positive starting rank absorbed into `0` at step `j`. -/
private def absorbedAt (j : ℕ) : ℕ :=
  (List.range j).foldr invStep (term j)

private def advance (r j : ℕ) : ℕ :=
  if r = 0 then 0 else if r ≤ term j then term j - r else r - 1

private lemma state_zero (n : ℕ) : state n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state]
    rw [if_neg (by omega)]
    exact ih

private lemma state_bijective (n : ℕ) : Function.Bijective (state n) := by
  induction n with
  | zero => exact Function.bijective_id
  | succ n ih =>
    let rev (s w i : ℕ) : ℕ := if s ≤ i ∧ i < s + w then 2 * s + w - 1 - i else i
    have hrev : Function.Involutive (rev (n + 2) (state n (address (n + 1)))) := by
      intro i
      dsimp [rev]
      by_cases h : n + 2 ≤ i ∧ i < n + 2 + state n (address (n + 1))
      · have h' : n + 2 ≤ 2 * (n + 2) + state n (address (n + 1)) - 1 - i ∧
            2 * (n + 2) + state n (address (n + 1)) - 1 - i < n + 2 + state n (address (n + 1)) := by
          omega
        simp only [if_pos h, if_pos h']
        omega
      · simp only [if_neg h]
    have hcomp : state (n + 1) = state n ∘ rev (n + 2) (state n (address (n + 1))) := by
      funext i
      dsimp [state, rev]
      split_ifs <;> rfl
    rw [hcomp]
    exact ih.comp hrev.bijective

private lemma term_pos (j : ℕ) : 0 < term j := by
  by_contra h
  have hz : state j (j + 1) = 0 := by
    unfold term at h
    omega
  have h0 : state j 0 = 0 := state_zero j
  have hinj := (state_bijective j).1 (hz.trans h0.symm)
  omega

private lemma advance_zero (j : ℕ) : advance 0 j = 0 := by
  simp [advance]

private lemma advance_invStep {j y : ℕ} (hy : 0 < y) :
    advance (invStep j y) j = y := by
  unfold advance invStep
  by_cases h : y < term j
  · simp only [if_pos h]
    have hne : term j - y ≠ 0 := by omega
    have hle : term j - y ≤ term j := Nat.sub_le _ _
    simp only [if_neg hne, if_pos hle]
    omega
  · simp only [if_neg h]
    have hne : y + 1 ≠ 0 := by omega
    have hnotle : ¬ y + 1 ≤ term j := by omega
    simp only [if_neg hne, if_neg hnotle]
    omega

private lemma invStep_pos {j y : ℕ} (hy : 0 < y) : 0 < invStep j y := by
  unfold invStep
  split_ifs <;> omega

private lemma foldr_invStep_pos (l : List ℕ) {y : ℕ} (hy : 0 < y) :
    0 < l.foldr invStep y := by
  induction l with
  | nil => exact hy
  | cons a t ih => exact invStep_pos ih

private lemma foldl_advance_foldr_invStep (l : List ℕ) {y : ℕ} (hy : 0 < y) :
    l.foldl advance (l.foldr invStep y) = y := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, List.foldl_cons]
    rw [advance_invStep (foldr_invStep_pos t hy)]
    exact ih

private lemma foldl_advance_zero (l : List ℕ) : l.foldl advance 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, advance_zero]
    exact ih

private lemma foldl_advance_absorbedAt (j : ℕ) :
    (List.range (j + 1)).foldl advance (absorbedAt j) = 0 := by
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold absorbedAt
  rw [foldl_advance_foldr_invStep (List.range j) (term_pos j)]
  unfold advance
  have hne : term j ≠ 0 := (term_pos j).ne'
  simp [hne]

private lemma foldl_advance_mono {L₁ L₂ d : ℕ} (hle : L₁ ≤ L₂)
    (hz : (List.range L₁).foldl advance d = 0) :
    (List.range L₂).foldl advance d = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [← Nat.add_assoc, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (by omega), advance_zero]

/-- Surjectivity of the inverse-orbit sequence onto all positive odd integers. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d % 2 = 1 →
    ∃ j : ℕ, (List.range j).foldr (fun k y => if y < term k then term k - y else y + 1) (term j) = d

/-- Surjectivity of the inverse-orbit sequence onto all positive even integers. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → d % 2 = 0 →
    ∃ j : ℕ, (List.range j).foldr (fun k y => if y < term k then term k - y else y + 1) (term j) = d

theorem main : H1 → H2 → OMA.R_oeis_a271865_R1.H2 := by
  intro h1 h2 B
  change ∃ L : ℕ, ∀ d ≤ B, (List.range L).foldl advance d = 0
  have hreach : ∀ d : ℕ, ∃ L : ℕ, (List.range L).foldl advance d = 0 := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, rfl⟩
    · by_cases hodd : d % 2 = 1
      · obtain ⟨j, hj⟩ := h1 d hd hodd
        have hj' : absorbedAt j = d := hj
        rw [← hj']
        exact ⟨j + 1, foldl_advance_absorbedAt j⟩
      · obtain ⟨j, hj⟩ := h2 d hd (by omega)
        have hj' : absorbedAt j = d := hj
        rw [← hj']
        exact ⟨j + 1, foldl_advance_absorbedAt j⟩
  choose f hf using hreach
  refine ⟨(Finset.range (B + 1)).sup f, fun d hd => ?_⟩
  have hle : f d ≤ (Finset.range (B + 1)).sup f :=
    Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  exact foldl_advance_mono hle (hf d)

end OMA.R_oeis_a271865_R1_H2_R1
