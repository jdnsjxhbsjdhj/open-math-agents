import OMAStatements.S_mo_107059

open scoped BigOperators

private theorem oma_alt (g : ℕ) :
    (∑ i ∈ Finset.range (g + 1), (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)) =
      if g = 0 then 1 else 0 := by
  have h := add_pow (-1 : ℤ) 1 g
  simp only [one_pow, mul_one] at h
  rw [← h]
  cases g <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_107059.main := by
  refine ⟨?_, oma_alt, ?_, ?_, ?_⟩
  · intro K V _ _ _ _
    constructor
    · exact Subspace.dual_finrank_eq
    · exact Module.bijective_dual_eval K V
  · intro g hg
    let f : ℕ → ℤ := fun i => (-1 : ℤ) ^ i * (Nat.choose g i : ℤ)
    have hs : insert 0 (Finset.Icc 1 g) = Finset.range (g + 1) := by
      ext i
      simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range]
      omega
    have hr : (∑ i ∈ Finset.range (g + 1), f i) = 0 := by
      simpa [f, show g ≠ 0 by omega] using oma_alt g
    have hi := hr
    rw [← hs, Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 g)] at hi
    have hz : f 0 = 1 := by simp [f]
    have hsum : (∑ i ∈ Finset.Icc 1 g, f i) = -1 := by omega
    change (∑ i ∈ Finset.Icc 1 g, f i) = -1 ∧
      (∑ i ∈ Finset.range (g + 1), f i) - (∑ i ∈ Finset.Icc 1 g, f i) = 1
    exact ⟨hsum, by omega⟩
  · intro g
    cases g with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      have hterm (i : ℕ) :
          (-1 : ℤ) ^ (i + 1) * (↑(i + 1) : ℤ) * ↑(Nat.choose (n + 1) (i + 1)) =
            -(↑(n + 1) : ℤ) * ((-1 : ℤ) ^ i * ↑(Nat.choose n i)) := by
        have h : (i + 1) * Nat.choose (n + 1) (i + 1) =
              (n + 1) * Nat.choose n i := by
          simpa only [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n i).symm
        have h' := congrArg (fun a : ℕ => (a : ℤ)) h
        push_cast at h'
        rw [pow_succ]
        push_cast
        calc
          _ = -((-1 : ℤ) ^ i) * ((↑i + 1) * ↑(Nat.choose (n + 1) (i + 1))) := by ring
          _ = _ := by rw [h']; ring
      simp_rw [hterm, ← Finset.mul_sum, oma_alt]
      cases n <;> simp
  · intro R _ g x
    classical
    simpa using Finset.prod_sub (fun _ : Fin g => (1 : R)) x Finset.univ
