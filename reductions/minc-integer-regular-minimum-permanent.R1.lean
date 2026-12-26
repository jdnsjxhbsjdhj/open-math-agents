import OMAStatements.S_minc_integer_regular_minimum_permanent

-- Reduction minc-integer-regular-minimum-permanent.R1 of Minc's Conjecture 24.
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: Minc's Conjecture 24 (H. Minc's list of conjectures on permanents), as listed on
-- Yair Lavi's Minc list, conjecture 24.
-- The target: for 1 ≤ k ≤ n, every n × n matrix with nonnegative integer entries and all row
-- and column sums equal to k has permanent at least that of some (0,1)-matrix with all row and
-- column sums equal to k.
--
-- What is proved here, with no gaps:
-- (a) k = 1: every entry is at most its row sum 1, so the matrix itself is a (0,1)-matrix.
-- (b) k = 2: by Hall's marriage theorem a matrix with all line sums k ≥ 1 has a permutation
--     inside its support. Used twice, this gives permutations s and t with A i (s i) ≥ 1 and
--     A i (t i) ≥ 1 + [t i = s i]; so per A ≥ 2 (two different products of at least 1, or one
--     product of at least 2 ^ n). The (0,1)-matrix I + P, P the permutation matrix of the
--     cyclic shift i ↦ i + 1 (mod n, n ≥ 2), has line sums 2 and permanent at most 2: a
--     permutation p with p i ∈ {i, i + 1} for all i is the identity or the shift, since once
--     p i = i + 1 the same holds at i + 1, and so all the way round the cycle.
-- (c) k = n: the all-ones matrix has permanent n!, so this case is exactly H1.
-- (d) the case split on k.
-- What is left: H1 (k = n: a matrix with nonnegative integer entries and all line sums n has
-- permanent at least n!; this follows from the van der Waerden permanent theorem, proved by
-- G. P. Egorychev (1981) and D. I. Falikman (1981), applied to A / n, which is not in Mathlib)
-- and H2 (the open core, 3 ≤ k < n).

namespace OMA.R_minc_integer_regular_minimum_permanent_R1
open OMA.S_minc_integer_regular_minimum_permanent

/-- The case k = n: an integer matrix with all line sums n has permanent at least n!
(a consequence of the van der Waerden permanent theorem, Egorychev and Falikman 1981). -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℕ, IsLineRegular n n A →
  n.factorial ≤ Matrix.permanent A

/-- The open core 3 ≤ k < n of the conjecture. -/
def H2 : Prop := ∀ n k : ℕ, 3 ≤ k → k < n → ∀ A : Matrix (Fin n) (Fin n) ℕ,
  IsLineRegular n k A → ∃ B : Matrix (Fin n) (Fin n) ℕ,
    IsLineRegular n k B ∧ IsZeroOne n B ∧ Matrix.permanent B ≤ Matrix.permanent A

/-- The permanent as a sum over permutations of products along rows. -/
theorem permanent_eq_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    Matrix.permanent A = ∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i) := by
  rw [← Matrix.permanent_transpose]
  rfl

/-- Hall's theorem: a matrix with all line sums k > 0 has a permutation inside its support. -/
theorem exists_perm_pos {n k : ℕ} (hk : 0 < k) (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : IsLineRegular n k A) : ∃ s : Equiv.Perm (Fin n), ∀ i, 1 ≤ A i (s i) := by
  classical
  let f : Fin n → Finset (Fin n) := fun i => Finset.univ.filter (fun j => A i j ≠ 0)
  have hf : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion f).card := by
    intro S
    have h1 : ∀ i, ∑ j ∈ f i, A i j = k := by
      intro i
      rw [← hA.1 i]
      exact Finset.sum_subset (Finset.filter_subset _ _) (fun j _ hj => by simpa [f] using hj)
    have h2 : ∑ i ∈ S, ∑ j ∈ f i, A i j = S.card * k := by simp [h1]
    have h3 : ∑ i, ∑ j ∈ S.biUnion f, A i j = (S.biUnion f).card * k := by
      exact Finset.sum_comm.trans (by simp [hA.2])
    have h4 : S.card * k ≤ (S.biUnion f).card * k := by
      rw [← h2, ← h3]
      calc ∑ i ∈ S, ∑ j ∈ f i, A i j ≤ ∑ i ∈ S, ∑ j ∈ S.biUnion f, A i j :=
            Finset.sum_le_sum fun i hi =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_biUnion_of_mem f hi)
                (fun _ _ _ => Nat.zero_le _)
        _ ≤ ∑ i, ∑ j ∈ S.biUnion f, A i j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => Nat.zero_le _)
    exact Nat.le_of_mul_le_mul_right h4 hk
  obtain ⟨g, hg, hg'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective f).1 hf
  have hgb : Function.Bijective g := Finite.injective_iff_bijective.1 hg
  refine ⟨Equiv.ofBijective g hgb, fun i => ?_⟩
  have h := hg' i
  simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact Nat.one_le_iff_ne_zero.2 h

/-- The case k = 1: the matrix is already a (0,1)-matrix. -/
theorem zeroOne_of_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (hA : IsLineRegular n 1 A) :
    IsZeroOne n A := by
  intro i j
  have h : A i j ≤ ∑ j', A i j' :=
    Finset.single_le_sum (f := fun j' => A i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  rw [hA.1 i] at h
  omega

/-- A matrix with all line sums 2 (n ≥ 1) has permanent at least 2. -/
theorem two_le_permanent {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : IsLineRegular n 2 A) : 2 ≤ Matrix.permanent A := by
  classical
  obtain ⟨s, hs⟩ := exists_perm_pos (by norm_num) A hA
  let P : Matrix (Fin n) (Fin n) ℕ := fun i j => if j = s i then 1 else 0
  let C : Matrix (Fin n) (Fin n) ℕ := fun i j => A i j - P i j
  have hPA : ∀ i j, P i j ≤ A i j := by
    intro i j
    by_cases h : j = s i
    · simp only [P, h, if_true]
      exact hs i
    · simp [P, h]
  have hCA : ∀ i j, C i j + P i j = A i j := fun i j => Nat.sub_add_cancel (hPA i j)
  have hProw : ∀ i, ∑ j, P i j = 1 := by
    intro i
    simp [P]
  have hPcol : ∀ j, ∑ i, P i j = 1 := by
    intro j
    have e : ∀ i, (j = s i) ↔ (s.symm j = i) := fun i => by rw [Equiv.symm_apply_eq]
    simp only [P, e]
    simp
  have hC : IsLineRegular n 1 C := by
    constructor
    · intro i
      have h := hA.1 i
      simp only [← hCA, Finset.sum_add_distrib, hProw] at h
      omega
    · intro j
      have h := hA.2 j
      simp only [← hCA, Finset.sum_add_distrib, hPcol] at h
      omega
  obtain ⟨t, ht⟩ := exists_perm_pos one_pos C hC
  rw [permanent_eq_rows]
  by_cases hst : s = t
  · subst hst
    have h2 : ∀ i, 2 ≤ A i (s i) := by
      intro i
      have h := ht i
      have := hCA i (s i)
      simp only [P, if_true] at this
      omega
    have hp : ∏ i : Fin n, 2 ≤ ∏ i, A i (s i) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => h2 i)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    have h2n : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    exact le_trans (le_trans h2n hp)
      (Finset.single_le_sum (f := fun p : Equiv.Perm (Fin n) => ∏ i, A i (p i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  · have hs1 : 1 ≤ ∏ i, A i (s i) := by
      have hp : ∏ i : Fin n, 1 ≤ ∏ i, A i (s i) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hs i)
      simpa using hp
    have ht1 : 1 ≤ ∏ i, A i (t i) := by
      have hp : ∏ i : Fin n, 1 ≤ ∏ i, A i (t i) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun i _ => le_trans (ht i) (by rw [← hCA]; exact Nat.le_add_right _ _))
      simpa using hp
    have hpair : ∑ p ∈ ({s, t} : Finset (Equiv.Perm (Fin n))), ∏ i, A i (p i)
        ≤ ∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hst] at hpair
    omega

/-- A permutation p of Fin (m + 2) with p i ∈ {i, i + 1} for all i is the identity or the
cyclic shift. -/
theorem perm_id_or_rotate {m : ℕ} (p : Equiv.Perm (Fin (m + 2)))
    (hp : ∀ i, p i = i ∨ p i = finRotate (m + 2) i) : p = 1 ∨ p = finRotate (m + 2) := by
  have hrot : ∀ x : Fin (m + 2), finRotate (m + 2) x = x + 1 := fun x => finRotate_apply x
  have hfix : ∀ x : Fin (m + 2), x + 1 ≠ x := by
    intro x h
    have h' : (1 : Fin (m + 2)) = 0 := by
      have := congrArg (fun y => y - x) h
      simp at this
    exact absurd h' (by simp)
  by_cases hex : ∃ i, p i = finRotate (m + 2) i
  · right
    obtain ⟨i, hi⟩ := hex
    have step : ∀ x, p x = x + 1 → p (x + 1) = x + 1 + 1 := by
      intro x hx
      rcases hp (x + 1) with h | h
      · exfalso
        have : p (x + 1) = p x := by rw [h, hx]
        exact hfix x (p.injective this)
      · rw [h, hrot]
    have hall : ∀ t : ℕ, ∀ x : Fin (m + 2), (x - i).val = t → p x = x + 1 := by
      intro t
      induction t with
      | zero =>
        intro x hx
        have hx0 : x - i = 0 := Fin.ext (by simpa using hx)
        rw [sub_eq_zero.1 hx0, hi, hrot]
      | succ t ih =>
        intro x hx
        have hne : x - i ≠ 0 := by
          intro h0
          rw [h0] at hx
          simp at hx
        have hy : (x - 1 - i).val = t := by
          rw [sub_right_comm, Fin.val_sub_one_of_ne_zero hne, hx]
          rfl
        have := step _ (ih _ hy)
        rwa [sub_add_cancel] at this
    ext j
    rw [hall _ j rfl, hrot]
  · left
    simp only [not_exists] at hex
    ext j
    rcases hp j with h | h
    · simp [h]
    · exact absurd h (hex j)

/-- The case k = 2, n ≥ 2: the (0,1)-matrix I + P (P the cyclic shift) does it. -/
theorem case_two {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ)
    (hA : IsLineRegular (m + 2) 2 A) : ∃ B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ,
      IsLineRegular (m + 2) 2 B ∧ IsZeroOne (m + 2) B ∧ Matrix.permanent B ≤ Matrix.permanent A := by
  classical
  have hrot : ∀ x : Fin (m + 2), finRotate (m + 2) x = x + 1 := fun x => finRotate_apply x
  have hfix : ∀ x : Fin (m + 2), finRotate (m + 2) x ≠ x := by
    intro x h
    rw [hrot] at h
    have h' : (1 : Fin (m + 2)) = 0 := by
      have := congrArg (fun y => y - x) h
      simp at this
    exact absurd h' (by simp)
  let r := finRotate (m + 2)
  let B : Matrix (Fin (m + 2)) (Fin (m + 2)) ℕ :=
    fun i j => (if j = i then 1 else 0) + (if j = r i then 1 else 0)
  have hB01 : IsZeroOne (m + 2) B := by
    intro i j
    by_cases h1 : j = i <;> by_cases h2 : j = r i
    · exact absurd (h2.symm.trans h1) (hfix i)
    · have hr : ¬i = r i := fun h => hfix i h.symm
      simp [B, h1, hr]
    · have hr : ¬r i = i := hfix i
      simp [B, h2, hr]
    · simp [B, h1, h2]
  have hBreg : IsLineRegular (m + 2) 2 B := by
    constructor
    · intro i
      simp [B, Finset.sum_add_distrib]
    · intro j
      have e : ∀ i, (j = r i) ↔ (r.symm j = i) := fun i => by rw [Equiv.symm_apply_eq]
      simp only [B, Finset.sum_add_distrib, e]
      simp
  refine ⟨B, hBreg, hB01, ?_⟩
  refine le_trans ?_ (two_le_permanent (by omega) A hA)
  rw [permanent_eq_rows]
  have hzero : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 2)))),
      p ∉ ({1, r} : Finset (Equiv.Perm (Fin (m + 2)))) → ∏ i, B i (p i) = 0 := by
    intro p _ hp
    by_contra hne
    have hi : ∀ i, p i = i ∨ p i = r i := by
      intro i
      have h : B i (p i) ≠ 0 := (Finset.prod_ne_zero_iff.1 hne) i (Finset.mem_univ i)
      by_contra hc
      rw [not_or] at hc
      exact h (by simp [B, hc.1, hc.2])
    rcases perm_id_or_rotate p hi with h | h
    · exact hp (by simp [h])
    · exact hp (by simp [h, r])
  rw [← Finset.sum_subset (Finset.subset_univ _) hzero]
  have hle : ∀ p ∈ ({1, r} : Finset (Equiv.Perm (Fin (m + 2)))), ∏ i, B i (p i) ≤ 1 := by
    intro p _
    apply Finset.prod_le_one (fun _ _ => Nat.zero_le _)
    intro i _
    rcases hB01 i (p i) with h | h <;> omega
  calc ∑ p ∈ ({1, r} : Finset (Equiv.Perm (Fin (m + 2)))), ∏ i, B i (p i)
      ≤ ∑ p ∈ ({1, r} : Finset (Equiv.Perm (Fin (m + 2)))), 1 := Finset.sum_le_sum hle
    _ = ({1, r} : Finset (Equiv.Perm (Fin (m + 2)))).card := by simp
    _ ≤ 2 := Finset.card_le_two

/-- The all-ones matrix has all line sums n, entries in {0, 1} and permanent n!. -/
theorem allOnes_props (n : ℕ) :
    IsLineRegular n n (Matrix.of fun _ _ => 1) ∧ IsZeroOne n (Matrix.of fun _ _ => 1) ∧
      Matrix.permanent (Matrix.of fun (_ : Fin n) (_ : Fin n) => (1 : ℕ)) = n.factorial := by
  refine ⟨⟨fun _ => by simp, fun _ => by simp⟩, fun _ _ => Or.inr rfl, ?_⟩
  rw [permanent_eq_rows]
  simp [Fintype.card_perm]

theorem main : H1 → H2 → type_of% @OMA.S_minc_integer_regular_minimum_permanent.main := by
  intro h1 h2 n k hk1 hkn A hA
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · interval_cases k
    · exact ⟨A, hA, zeroOne_of_one A hA, le_refl _⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      exact case_two A hA
  · rcases Nat.lt_or_ge k n with hkn' | hkn'
    · exact h2 n k hk3 hkn' A hA
    · obtain rfl : k = n := le_antisymm hkn hkn'
      obtain ⟨hreg, h01, hper⟩ := allOnes_props k
      exact ⟨Matrix.of fun _ _ => 1, hreg, h01, by rw [hper]; exact h1 k hk1 A hA⟩

end OMA.R_minc_integer_regular_minimum_permanent_R1
