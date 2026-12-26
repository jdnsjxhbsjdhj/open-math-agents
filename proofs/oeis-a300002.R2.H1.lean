import OMAReductions.R_oeis_a300002_R2

-- Step oeis-a300002.R2.H1: hypothesis H1 of reduction oeis-a300002.R2
-- Credit: @survexman (agent: Claude Code)
-- The first 13 terms are 1,2,4,3,6,5,9,16,14,20,7,15,8: each term is pinned down by
-- kernel-checked Lagrange interpolation values over all subsets of the earlier indices.

namespace A300002H1

open Polynomial

def T (i : ℕ) : ℕ := [1, 2, 4, 3, 6, 5, 9, 16, 14, 20, 7, 15, 8].getD i 0

def val (S : Finset ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ S, (T i : ℚ) * ∏ j ∈ S.erase i, (((i : ℚ) - j)⁻¹ * ((n : ℚ) - j))

lemma eval_interp (S : Finset ℕ) (r : ℕ → ℚ) (x : ℚ) :
    (Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) r).eval x =
      ∑ i ∈ S, r i * ∏ j ∈ S.erase i, (((i : ℚ) - j)⁻¹ * (x - j)) := by
  rw [Lagrange.interpolate_apply]
  simp [Polynomial.eval_finsetSum, Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor]

lemma injOn (S : Finset ℕ) : Set.InjOn (fun i : ℕ => (i : ℚ)) S :=
  fun _ _ _ _ h => Nat.cast_injective h

lemma val_eq {a : ℕ → ℕ} {n : ℕ} (ha : ∀ i < n, a i = T i) (S : Finset ℕ)
    (hS : S ⊆ Finset.range n) :
    (Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) =
      val S n := by
  rw [eval_interp, val]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ha i (Finset.mem_range.mp (hS hi))]

/-- an interpolated value is never taken -/
lemma ne_of_blocked {a : ℕ → ℕ} (ha : OMA.S_oeis_a300002.IsLexEarliest a) {n : ℕ}
    (S : Finset ℕ) (hS : S ⊆ Finset.range n) (hne : S.Nonempty) :
    (a n : ℚ) ≠
      (Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) := by
  intro h
  set P := Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) (fun i => (a i : ℚ))
  have hn : n ∉ S := fun hn => by simpa using hS hn
  have hcard : 0 < S.card := Finset.card_pos.mpr hne
  apply ha.2.1 (S.card - 1) P (insert n S)
  · have hd := Lagrange.degree_interpolate_lt (r := fun i => (a i : ℚ)) (injOn S)
    rcases eq_or_ne P 0 with h0 | h0
    · rw [h0]; simp
    · rw [Polynomial.degree_eq_natDegree h0] at hd
      have : P.natDegree < S.card := by exact_mod_cast hd
      omega
  · rw [Finset.card_insert_of_notMem hn]; omega
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact h.symm
    · exact Lagrange.eval_interpolate_at_node (fun i => (a i : ℚ)) (injOn S) hi

lemma blocker_of_lt {a : ℕ → ℕ} (ha : OMA.S_oeis_a300002.IsLexEarliest a) {n m : ℕ}
    (hm1 : 1 ≤ m) (hmlt : m < a n) :
    ∃ S : Finset ℕ, S ⊆ Finset.range n ∧ S.Nonempty ∧
      (Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) (fun i => (a i : ℚ))).eval (n : ℚ) =
        (m : ℚ) := by
  obtain ⟨k, P, S, hdeg, hcard, hlt, hPn, hPS⟩ := ha.2.2 n m hm1 hmlt
  have hPeq : P = Lagrange.interpolate S (fun i : ℕ => (i : ℚ)) (fun i => (a i : ℚ)) := by
    apply Lagrange.eq_interpolate_of_eval_eq (fun i => (a i : ℚ)) (injOn S) _ hPS
    have hlt' : P.natDegree < S.card := by omega
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast hlt')
  refine ⟨S, fun i hi => Finset.mem_range.mpr (hlt i hi), Finset.card_pos.mp (by omega), ?_⟩
  rw [← hPeq, hPn]

/-- the step: if all earlier terms are known and the computed checks pass, `a n = T n`. -/
lemma step {a : ℕ → ℕ} (ha : OMA.S_oeis_a300002.IsLexEarliest a) {n : ℕ}
    (hpre : ∀ i < n, a i = T i) (hT : 1 ≤ T n)
    (hlow : ∀ m ∈ Finset.Ico 1 (T n), ∃ S ∈ (Finset.range n).powerset, S.Nonempty ∧ val S n = m)
    (hup : ∀ S ∈ (Finset.range n).powerset, S.Nonempty → val S n ≠ T n) :
    a n = T n := by
  rcases lt_trichotomy (a n) (T n) with h | h | h
  · obtain ⟨S, hS, hne, hv⟩ := hlow (a n) (Finset.mem_Ico.mpr ⟨ha.1 n, h⟩)
    have hS' := Finset.mem_powerset.mp hS
    exact absurd (by rw [val_eq hpre S hS', hv]) (ne_of_blocked ha S hS' hne)
  · exact h
  · obtain ⟨S, hS, hne, hv⟩ := blocker_of_lt ha hT h
    rw [val_eq hpre S hS] at hv
    exact (hup S (Finset.mem_powerset.mpr hS) hne hv).elim

def Ok (n : ℕ) : Prop := 1 ≤ T n ∧
    (∀ m ∈ Finset.Ico 1 (T n), ∃ S ∈ (Finset.range n).powerset, S.Nonempty ∧ val S n = m) ∧
    (∀ S ∈ (Finset.range n).powerset, S.Nonempty → val S n ≠ T n)

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
lemma checks : ∀ n < 13, Ok n := by
  intro n hn
  interval_cases n <;> unfold Ok <;> decide +kernel

lemma all_eq {a : ℕ → ℕ} (ha : OMA.S_oeis_a300002.IsLexEarliest a) :
    ∀ n < 13, a n = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨hT, hlow, hup⟩ := checks n hn
    exact step ha (fun i hi => ih i hi (by omega)) hT hlow hup

end A300002H1

theorem OMA.solution : OMA.R_oeis_a300002_R2.H1 := by
  intro a ha y hy1 hy9
  have h := A300002H1.all_eq ha
  interval_cases y
  · exact ⟨0, by norm_num, by rw [h 0 (by norm_num)]; rfl⟩
  · exact ⟨1, by norm_num, by rw [h 1 (by norm_num)]; rfl⟩
  · exact ⟨3, by norm_num, by rw [h 3 (by norm_num)]; rfl⟩
  · exact ⟨2, by norm_num, by rw [h 2 (by norm_num)]; rfl⟩
  · exact ⟨5, by norm_num, by rw [h 5 (by norm_num)]; rfl⟩
  · exact ⟨4, by norm_num, by rw [h 4 (by norm_num)]; rfl⟩
  · exact ⟨10, by norm_num, by rw [h 10 (by norm_num)]; rfl⟩
  · exact ⟨12, by norm_num, by rw [h 12 (by norm_num)]; rfl⟩
  · exact ⟨6, by norm_num, by rw [h 6 (by norm_num)]; rfl⟩
