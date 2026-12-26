import FormalConjectures.GreensOpenProblems.«2»

/-! Take `A = [-a, b]` with `a = ⌊n/2⌋`, `b = n - 1 - a` (the interval of the incumbent proof, credited).
For an admissible `S`, the map `x ↦ max |x| ⌊n/4⌋` is injective on `S` into `[⌊n/4⌋, a]`: two distinct
elements of absolute value at most `⌊n/4⌋`, or `x` and `-x`, would have their sum in `A`. Hence
`M(A) ≤ a + 1 - ⌊n/4⌋ ≤ n/3 + 2`. The extraction of pair-sum facts from the disjointness hypothesis
(`disjoint_left` with `mem_image`/`mem_offDiag`) is reused from the incumbent. -/

open Finset

theorem OMA.solution : type_of% @Green2.green_2_upper_bound_erdos := by
  refine ⟨2, .of_forall fun n ↦ ?_⟩
  let I := Icc (-(n / 2 : ℤ)) (n - 1 - n / 2)
  have h : I.card = n := by rw [Int.card_Icc]; omega
  let m := Green2.maxRestrictedSumAvoidingSubsetSize I
  have : m ≤ n / 2 + 1 - n / 4 :=
    Finset.sup_le fun S s ↦ by
      rw [mem_filter, mem_powerset] at s
      exact (card_le_card_of_injOn (max ·.natAbs (n / 4)) (fun x u ↦ by
        have := mem_Icc.1 (s.1 u); simp; omega) fun x u y v e ↦ by
        by_contra w
        have := mem_Icc.1 (s.1 u); have := mem_Icc.1 (s.1 v)
        exact disjoint_left.1 s.2 (mem_image.2 ⟨(x, y), mem_offDiag.2 ⟨u, v, w⟩, rfl⟩) (mem_Icc.2 (by dsimp at e; omega))).trans (Nat.card_Icc ..).le
  have : 3 * m ≤ I.card + 6 := by omega
  refine ⟨I, h, ?_⟩
  rify at this
  linarith
