import OMAReductions.R_oeis_a065026_R1_H1_R1

-- Reduction oeis-a065026.R1.H1.R1.H2.R1 of step oeis-a065026.R1.H1.R1.H2
-- Credit: @kumagi

namespace OMA.R_oeis_a065026_R1_H1_R1_H2_R1

/-!
A representation of the even candidate D would need two nonunit factors,
since D is larger than every preceding term. Pick the two last indices i < j.
The residual product after removing a j is at most the product through i.
Pairing opposite indices in its square gives a test involving only a i and
a j, even if neither a growth rate nor a recurrence for a is known.
-/

open OMA.S_oeis_a065026 Finset

/-- A uniform comparison of two terms with a term at the sum of their
indices minus one. This involves no divisibility tests. -/
def H1 : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → a k * a l ≤ 3 * a (k+l-1)

/-- A test on pairs of divisors, without quantifying over subsets. -/
def H2 : Prop :=
  ∀ n : ℕ, 317 < n → Even n →
    let D := a (n-1) + 2 * a (n-4)
    ∀ i j : ℕ, 2 ≤ i → i < j → j < n → a i * a j ∣ D →
      (a i * a j)^2 * (3 * a i)^(i-2) < D^2

theorem append (m : ℕ) : terms (m+1) = terms m ++ [a (m+1)] := by
  cases m with
  | zero => simp [a, terms]
  | succ k => simp [a, terms]

theorem gap (m : ℕ) :
    0 < a (m+2) ∧ ¬ Reachable (terms (m+1)).toFinset (a (m+2)) := by
  let s := (terms (m+1)).toFinset
  let S := s.powerset.image (fun t => ∑ x ∈ t, x)
  let P := s.powerset.image (fun t => ∏ x ∈ t, x)
  have incl {x : ℕ} (h : Reachable s x) : x ∈ S ∪ P := by
    obtain ⟨t, sub, _, hs|hp⟩ := h
    · exact mem_union_left _ (mem_image.mpr ⟨t, mem_powerset.mpr sub, hs⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨t, mem_powerset.mpr sub, hp⟩)
  have z : 0 ∈ S ∪ P :=
    mem_union_left _ (mem_image.mpr ⟨∅, mem_powerset.mpr (empty_subset _), sum_empty⟩)
  let U := {x : ℕ | 0 < x ∧ ¬ Reachable s x}
  have ex : U.Nonempty := by
    let b := (S ∪ P).max' ⟨0, z⟩
    exact ⟨b+1, Nat.succ_pos _, fun h =>
      (Nat.not_succ_le_self b) (le_max' _ _ (incl h))⟩
  have eq : a (m+2) = sInf U := by simp [a, terms, U, s]
  rw [eq]
  exact Nat.sInf_mem ex

theorem pos (m : ℕ) (h : 0 < m) : 0 < a m := by
  match m with
  | 0 => omega
  | 1 => exact Nat.zero_lt_one
  | k+2 => exact (gap k).1

theorem mono : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  match n with
  | 0 => exact Nat.zero_le _
  | 1 => exact (gap 0).1
  | k+2 =>
    have eq : a (k+2) = sInf {x : ℕ | 0 < x ∧ ¬ Reachable (terms (k+1)).toFinset x} := by
      simp [a, terms]
    rw [eq]
    apply Nat.sInf_le
    refine ⟨(gap (k+1)).1, ?_⟩
    rintro ⟨t, sub, ne, alt⟩
    apply (gap (k+1)).2
    refine ⟨t, ?_, ne, alt⟩
    intro x hx
    rw [append]
    exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp (sub hx)))

theorem drop_last (m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms (m+1)).toFinset) :
    t.erase (a (m+1)) ⊆ (terms m).toFinset := by
  intro x hx
  obtain ⟨ne, mem⟩ := mem_erase.mp hx
  have h := ht mem
  rw [append] at h
  simpa [ne] using h

theorem all_terms (m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms m).toFinset) :
    (∏ x ∈ t, x) ≤ ∏ k ∈ range m, a (k+1) := by
  induction m generalizing t with
  | zero =>
    have h : t = ∅ := by simpa [terms] using ht
    simp [h]
  | succ m ih =>
    have prev := ih _ (drop_last m t ht)
    rw [prod_range_succ]
    by_cases last : a (m+1) ∈ t
    · rw [← prod_erase_mul t (fun x => x) last]
      exact Nat.mul_le_mul_right _ prev
    · rw [erase_eq_of_notMem last] at prev
      exact prev.trans (Nat.le_mul_of_pos_right _ (pos _ (by omega)))

/-- Pick the last selected index and shorten the list for the next pick. -/
theorem pick (m : ℕ) (t : Finset ℕ) (ht : t ⊆ (terms m).toFinset)
    (big : 1 < ∏ x ∈ t, x) :
    ∃ j, 2 ≤ j ∧ j ≤ m ∧ a j ∈ t ∧ t ⊆ (terms j).toFinset ∧
      t.erase (a j) ⊆ (terms (j-1)).toFinset := by
  induction m with
  | zero => simpa using big.trans_le (all_terms 0 t ht)
  | succ m ih =>
    have sub := drop_last m t ht
    by_cases last : a (m+1) ∈ t
    · have hm : m ≠ 0 := by
        rintro rfl
        have bad := big.trans_le (all_terms 1 t ht)
        simp [a, terms] at bad
      exact ⟨m+1, by omega, le_rfl, last, ht, sub⟩
    · rw [erase_eq_of_notMem last] at sub
      obtain ⟨j, hj, le, rem⟩ := ih sub
      exact ⟨j, hj, by omega, rem⟩

/-- Squaring and reversing one copy pairs indices 2 through i-1.
The endpoints 1 and i are handled exactly. -/
theorem mirror (h : H1) (i : ℕ) (hi : 2 ≤ i) :
    (∏ k ∈ range i, a (k+1))^2 ≤ (a i)^2 * (3 * a i)^(i-2) := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m+2 := ⟨i-2, by omega⟩
  have inner : (∏ k ∈ range m, a (k+2))^2 ≤ (3 * a (m+2))^m := by
    calc
      _ = (∏ k ∈ range m, a (k+2) * a (m-1-k+2)) := by
        rw [prod_mul_distrib, prod_range_reflect (fun k => a (k+2)) m, sq]
      _ ≤ ∏ _k ∈ range m, 3 * a (m+2) := by
        apply prod_le_prod'
        intro k hk
        have lt := mem_range.mp hk
        have pair := h (k+2) (m-1-k+2) (by omega) (by omega)
        rwa [show k+2+(m-1-k+2)-1 = m+2 by omega] at pair
      _ = _ := by rw [prod_const, card_range]
  rw [prod_range_succ, prod_range_succ' (fun k => a (k+1)) m]
  simp only [show a 1 = 1 by rfl, mul_one, Nat.add_sub_cancel]
  rw [mul_pow, mul_comm]
  exact Nat.mul_le_mul_left _ inner

theorem main : H1 → H2 → OMA.R_oeis_a065026_R1_H1_R1.H2 := by
  intro h test n hn even t ht _ eq
  let D := a (n-1) + 2 * a (n-4)
  change (∏ x ∈ t, x) = D at eq
  have lt : a (n-1) < D := by
    have hp := pos (n-4) (by omega)
    unfold D
    omega
  have big : 1 < ∏ x ∈ t, x := by
    rw [eq]
    have hp := pos (n-1) (by omega)
    omega
  obtain ⟨j, _, hj, mem, _, sub⟩ := pick _ t ht big
  let u := t.erase (a j)
  have fac : (∏ x ∈ u, x) * a j = D := (prod_erase_mul t (fun x => x) mem).trans eq
  have rem : 1 < ∏ x ∈ u, x := by
    by_contra! small
    have le := Nat.mul_le_mul_right (a j) small
    rw [fac, one_mul] at le
    exact lt.not_ge (le.trans (mono hj))
  obtain ⟨i, hi, ij, mi, su, _⟩ := pick (j-1) u sub rem
  have dvd : a i * a j ∣ D := by
    rw [← fac]
    exact mul_dvd_mul_right (dvd_prod_of_mem (fun x : ℕ => x) mi) _
  have strict := test n hn even i j hi (by omega) (by omega) dvd
  have bound := (Nat.pow_le_pow_left (all_terms i u su) 2).trans (mirror h i hi)
  apply strict.not_ge
  change D^2 ≤ _
  calc
    D^2 = (∏ x ∈ u, x)^2 * (a j)^2 := by rw [← fac, mul_pow]
    _ ≤ ((a i)^2 * (3 * a i)^(i-2)) * (a j)^2 := Nat.mul_le_mul_right _ bound
    _ = _ := by ring

end OMA.R_oeis_a065026_R1_H1_R1_H2_R1
