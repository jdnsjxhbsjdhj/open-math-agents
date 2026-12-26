import OMAStatements.S_mo_198318

open OMA.S_mo_198318 LaurentPolynomial

namespace OMA.P198318

lemma count (n : ℕ) (g : ℕ → ℤ) (k : ℤ) (hinj : ∀ i < n, ∀ j < n, g i = g j → i = j) :
    (∑ i ∈ Finset.range n, (if g i = k then (1 : ℤ) else 0)) =
      if ∃ i < n, g i = k then 1 else 0 := by
  by_cases h : ∃ i < n, g i = k
  · obtain ⟨i0, hi0, hg⟩ := h
    rw [if_pos ⟨i0, hi0, hg⟩, Finset.sum_eq_single i0]
    · rw [if_pos hg]
    · intro j hjn hj
      rw [if_neg]
      intro hgj
      exact hj (hinj _ (Finset.mem_range.1 hjn) _ hi0 (hgj.trans hg.symm))
    · intro hn; exact absurd (Finset.mem_range.2 hi0) hn
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    rw [if_neg]
    intro hg
    exact h ⟨i, Finset.mem_range.1 hi, hg⟩

lemma coeff_chi (k : ℕ) (n : ℤ) :
    (chi k).coeff n = if -(k : ℤ) ≤ n ∧ n ≤ k ∧ ((k : ℤ) + n) % 2 = 0 then 1 else 0 := by
  have h1 : (chi k).coeff n =
      ∑ i ∈ Finset.range (k + 1), (if (k : ℤ) - 2 * (i : ℤ) = n then (1 : ℤ) else 0) := by
    simp only [chi, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show (Finsupp.single _ (1 : ℤ)) n = _
    rw [Finsupp.single_apply]
  rw [h1, count (k + 1) (fun i => (k : ℤ) - 2 * (i : ℤ)) n (fun i _ j _ h => by first | omega | (simp only at h; omega))]
  congr 1
  apply propext
  constructor
  · rintro ⟨i, hi, hg⟩; first | omega | (simp only at hg; omega)
  · rintro ⟨h1, h2, h3⟩
    have h := Int.toNat_of_nonneg (show 0 ≤ ((k : ℤ) - n) / 2 by omega)
    refine ⟨(((k : ℤ) - n) / 2).toNat, ?_, ?_⟩
    · omega
    · first | omega | (simp only; omega)

noncomputable def mult (k : ℕ) (f : LaurentPolynomial ℤ) : ℤ := f.coeff k - f.coeff (k + 2)

lemma mult_chi (j k : ℕ) : mult k (chi j) = if j = k then 1 else 0 := by
  unfold mult
  rw [coeff_chi, coeff_chi]
  split_ifs <;> omega

lemma mult_sum (s : Finset ℕ) (c : ℕ → ℤ) (k : ℕ) :
    mult k (∑ j ∈ s, c j • chi j) = if k ∈ s then c k else 0 := by
  have : mult k (∑ j ∈ s, c j • chi j) = ∑ j ∈ s, c j * mult k (chi j) := by
    unfold mult
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib,
      mul_sub]
  rw [this]
  simp only [mult_chi, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

lemma T_congr {m n : ℤ} (h : m = n) : (T m : LaurentPolynomial ℤ) = T n := by rw [h]

lemma D_mul_T (m : ℤ) :
    (T 1 - T (-1) : LaurentPolynomial ℤ) * T m = T (m + 1) - T (m - 1) := by
  rw [sub_mul, ← T_add, ← T_add]
  rw [show (1 : ℤ) + m = m + 1 by ring, show (-1 : ℤ) + m = m - 1 by ring]

lemma weyl (a : ℕ) :
    (T 1 - T (-1) : LaurentPolynomial ℤ) * chi a = T ((a : ℤ) + 1) - T (-((a : ℤ) + 1)) := by
  unfold chi
  rw [Finset.mul_sum]
  have key : ∀ i ∈ Finset.range (a + 1),
      (T 1 - T (-1) : LaurentPolynomial ℤ) * T ((a : ℤ) - 2 * (i : ℤ)) =
        (fun i : ℕ => (T ((a : ℤ) - 2 * (i : ℤ) + 1) : LaurentPolynomial ℤ)) i -
        (fun i : ℕ => (T ((a : ℤ) - 2 * (i : ℤ) + 1) : LaurentPolynomial ℤ)) (i + 1) := by
    intro i _
    rw [D_mul_T]
    congr 1 <;> apply T_congr <;> push_cast <;> ring
  rw [Finset.sum_congr rfl key, Finset.sum_range_sub']
  congr 1 <;> apply T_congr <;> push_cast <;> ring

lemma D_ne : (T 1 - T (-1) : LaurentPolynomial ℤ) ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentPolynomial ℤ => f.coeff 1) h
  simp only [AddMonoidAlgebra.coeff_sub] at this
  change (Finsupp.single (1 : ℤ) (1 : ℤ)) 1 - (Finsupp.single (-1 : ℤ) (1 : ℤ)) 1 =
    (0 : LaurentPolynomial ℤ).coeff 1 at this
  rw [Finsupp.single_apply, Finsupp.single_apply] at this
  simp at this

lemma cg_le (a b : ℕ) (hab : b ≤ a) :
    chi a * chi b = ∑ j ∈ Finset.range (b + 1), chi (a + b - 2 * j) := by
  apply mul_left_cancel₀ D_ne
  rw [← mul_assoc, weyl, Finset.mul_sum]
  simp only [weyl]
  rw [sub_mul]
  unfold chi
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [← T_add]
  congr 1
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    congr 1
    push_cast [show 2 * j ≤ a + b by omega]
    ring
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    congr 1
    push_cast [show 2 * j ≤ a + b by omega, show j ≤ b by omega,
      show b + 1 - 1 - j = b - j by omega]
    ring

lemma cg_thm (a b : ℕ) :
    chi a * chi b = ∑ j ∈ Finset.range (min a b + 1), chi (a + b - 2 * j) := by
  rcases le_total b a with h | h
  · rw [min_eq_right h]; exact cg_le a b h
  · rw [min_eq_left h, mul_comm, add_comm a b]; exact cg_le b a h

lemma cg_sum (a b : ℕ) :
    ∑ k ∈ Finset.range (a + b + 1), cg a b k • chi k = chi a * chi b := by
  have hc : ∀ k : ℕ, cg a b k =
      ∑ j ∈ Finset.range (min a b + 1), (if a + b - 2 * j = k then (1 : ℤ) else 0) := by
    intro k
    have := count (min a b + 1) (fun j => ((a + b - 2 * j : ℕ) : ℤ)) k
      (fun i hi j hj h => by simp only [Nat.cast_inj] at h; omega)
    simp only [Nat.cast_inj] at this
    rw [this]
    unfold cg
    congr 1
    apply propext
    constructor
    · intro h
      exact ⟨(a + b - k) / 2, by omega, by omega⟩
    · rintro ⟨i, hi, h⟩
      omega
  simp_rw [hc, Finset.sum_smul, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_comm, cg_thm]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]

end OMA.P198318

open OMA.P198318

theorem OMA.solution : type_of% @OMA.S_mo_198318.main := by
  refine ⟨coeff_chi, ?_, cg_thm, cg_sum, ?_, ?_, ?_⟩
  · intro n
    rcases Int.natAbs_eq n with h | h
    · refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_chi, if_pos (by omega)]
      · rw [coeff_chi] at hk
        split_ifs at hk with h1
        · omega
        · exact absurd rfl hk
    · refine ⟨?_, fun k hk => ?_⟩
      · rw [coeff_chi, if_pos (by omega)]
      · rw [coeff_chi] at hk
        split_ifs at hk with h1
        · omega
        · exact absurd rfl hk
  · intro a b N m hm k hk
    have h1 := congrArg (mult k) hm
    rw [← cg_sum, mult_sum, mult_sum, if_pos (Finset.mem_range.2 hk)] at h1
    rw [h1]
    split_ifs with h2
    · rfl
    · unfold cg
      rw [if_neg]
      intro h3
      exact h2 (Finset.mem_range.2 (by omega))
  · intro a b k hk
    unfold cg at hk
    split_ifs at hk with h1
    · unfold Nat.dist; omega
    · exact absurd rfl hk
  · intro a b
    unfold cg Nat.dist
    rw [if_pos]
    omega
