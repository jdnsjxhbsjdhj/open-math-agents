import OMAStatements.S_tcs500_6667_polynomial_time_polynomial_factor_appro
import Mathlib

namespace OMA.S_tcs500_6667_polynomial_time_polynomial_factor_appro

open scoped BigOperators

/-! ### Section 1: Euclidean Geometry on `ℝ^d` -/

lemma dot_comm {d : ℕ} (u v : Fin d → ℝ) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl (fun j _ => mul_comm (u j) (v j))

lemma dot_zero_left {d : ℕ} (v : Fin d → ℝ) : dot 0 v = 0 := by
  simp [dot]

lemma dot_zero_right {d : ℕ} (u : Fin d → ℝ) : dot u 0 = 0 := by
  simp [dot]

lemma dot_add_left {d : ℕ} (u v w : Fin d → ℝ) : dot (u + v) w = dot u w + dot v w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp [add_mul])

lemma dot_sub_left {d : ℕ} (u v w : Fin d → ℝ) : dot (u - v) w = dot u w - dot v w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by simp [sub_mul])

lemma dot_smul_left {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) : dot (c • u) v = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp [mul_assoc])

lemma dot_smul_right {d : ℕ} (c : ℝ) (u v : Fin d → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ)) (w : Fin d → ℝ) :
    dot (∑ i ∈ s, f i) w = ∑ i ∈ s, dot (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot_zero_left]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

lemma dot_sum_right {d : ℕ} {ι : Type*} (u : Fin d → ℝ) (s : Finset ι) (f : ι → (Fin d → ℝ)) :
    dot u (∑ i ∈ s, f i) = ∑ i ∈ s, dot u (f i) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl (fun i _ => dot_comm _ _)

lemma sqNorm_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ sqNorm u := by
  unfold sqNorm dot
  exact Finset.sum_nonneg (fun j _ => mul_self_nonneg (u j))

lemma sqNorm_eq_zero_iff {d : ℕ} (u : Fin d → ℝ) : sqNorm u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext j
    have hle : u j * u j ≤ ∑ k : Fin d, u k * u k :=
      Finset.single_le_sum (f := fun k => u k * u k) (fun k _ => mul_self_nonneg (u k))
        (Finset.mem_univ j)
    have h0 : u j * u j = 0 := le_antisymm (by rw [← h]; exact hle) (mul_self_nonneg (u j))
    exact mul_self_eq_zero.mp h0
  · rintro rfl
    simp [sqNorm, dot]

/-- Pythagoras theorem for a finite orthogonal sum in `ℝ^d`. -/
lemma sqNorm_sum_ortho {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin d → ℝ))
    (hortho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dot (f i) (f j) = 0) :
    sqNorm (∑ i ∈ s, f i) = ∑ i ∈ s, sqNorm (f i) := by
  unfold sqNorm
  rw [dot_sum_left]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [dot_sum_right]
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    exact hortho i hi j hj hji.symm
  · intro hni
    exact absurd hi hni

/-! ### Section 2: Gram–Schmidt Orthogonalization & Orthogonality -/

lemma gsOrtho_eq_sub_sum {n d : ℕ} (B : Fin n → (Fin d → ℝ)) (i : Fin n) :
    gsOrtho B i =
      B i - ∑ j : Fin n, if j.val < i.val then gsMu B i j • gsOrtho B j else 0 := by
  obtain ⟨k, hk⟩ := i
  cases k with
  | zero =>
      unfold gsOrtho gsOrthoAt
      simp [hk]
  | succ m =>
      unfold gsOrtho
      simp only [gsOrthoAt, dif_pos hk]
      congr 1
      have hsum :
          ∑ j : Fin (m + 1),
            (let bj := gsOrthoAt B j.val
             if sqNorm bj = 0 then 0 else dot (B ⟨m + 1, hk⟩) bj / sqNorm bj) •
              gsOrthoAt B j.val =
          ∑ j : Fin n,
            if j.val < m + 1 then gsMu B ⟨m + 1, hk⟩ j • gsOrtho B j else 0 := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun j _ => (⟨j.val, by
          have := (Finset.mem_filter.mp ‹_›).2; exact this⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ h
          ext
          exact congrArg (Fin.val : Fin (m + 1) → ℕ) h
        · intro j _
          refine ⟨⟨j.val, Nat.lt_trans j.isLt hk⟩, ?_, ?_⟩
          · simp; exact Nat.lt_succ_iff.mp j.isLt
          · rfl
        · intro j hj
          have hlt : j.val < m + 1 := (Finset.mem_filter.mp hj).2
          simp only [gsMu, gsOrtho, if_pos hlt]
          rfl
      exact hsum

/-- Part 1a: Exact Gram–Schmidt expansion of every basis vector `B i`. -/
lemma basis_eq_gsOrtho_add_sum {n d : ℕ} (B : Fin n → (Fin d → ℝ)) (i : Fin n) :
    B i = gsOrtho B i + ∑ j : Fin n, if j.val < i.val then gsMu B i j • gsOrtho B j else 0 := by
  have h := gsOrtho_eq_sub_sum B i
  rw [h, sub_add_cancel]

/-- Strong induction proving `dot (gsOrtho B i) (gsOrtho B j) = 0` for `j < i`. -/
lemma dot_gsOrtho_lt {n d : ℕ} (B : Fin n → (Fin d → ℝ)) :
    ∀ (k : ℕ) (hk : k < n) (j : Fin n), j.val < k →
      dot (gsOrtho B ⟨k, hk⟩) (gsOrtho B j) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk j hjlt
      rw [gsOrtho_eq_sub_sum, dot_sub_left, dot_sum_left]
      have hterm : ∀ l : Fin n,
          dot (if l.val < k then gsMu B ⟨k, hk⟩ l • gsOrtho B l else 0) (gsOrtho B j) =
            if l = j then gsMu B ⟨k, hk⟩ j * sqNorm (gsOrtho B j) else 0 := by
        intro l
        by_cases hlj : l = j
        · subst hlj
          rw [if_pos hjlt, if_pos rfl, dot_smul_left]
          rfl
        · rw [if_neg hlj]
          by_cases hlk : l.val < k
          · rw [if_pos hlk, dot_smul_left]
            have horth : dot (gsOrtho B l) (gsOrtho B j) = 0 := by
              rcases Nat.lt_trichotomy l.val j.val with hlt | heq | hgt
              · rw [dot_comm]
                exact ih j.val hjlt j.isLt l hlt
              · exact absurd (Fin.ext heq) hlj
              · exact ih l.val hlk l.isLt j hgt
            rw [horth, mul_zero]
          · rw [if_neg hlk, dot_zero_left]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte, gsMu, if_pos hjlt]
      by_cases h0 : sqNorm (gsOrtho B j) = 0
      · rw [if_pos h0, zero_mul, sub_zero]
        have hbj : gsOrtho B j = 0 := (sqNorm_eq_zero_iff _).mp h0
        rw [hbj, dot_zero_right]
      · rw [if_neg h0, div_mul_cancel₀ _ h0, sub_self]

/-- Part 1b: Pairwise orthogonality of Gram–Schmidt vectors. -/
lemma dot_gsOrtho_of_ne {n d : ℕ} (B : Fin n → (Fin d → ℝ)) (i j : Fin n) (hij : i ≠ j) :
    dot (gsOrtho B i) (gsOrtho B j) = 0 := by
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · rw [dot_comm]
    exact dot_gsOrtho_lt B j.val j.isLt i hlt
  · exact absurd (Fin.ext heq) hij
  · exact dot_gsOrtho_lt B i.val i.isLt j hgt

theorem gs_spec (n d : ℕ) (B : Fin n → (Fin d → ℝ)) :
    (∀ i : Fin n,
      B i = gsOrtho B i + ∑ j : Fin n, if j.val < i.val then gsMu B i j • gsOrtho B j else 0) ∧
    (∀ i j : Fin n, i ≠ j → dot (gsOrtho B i) (gsOrtho B j) = 0) :=
  ⟨basis_eq_gsOrtho_add_sum B, dot_gsOrtho_of_ne B⟩

/-! ### Section 3: Universal Gram–Schmidt Lower Bound on `λ₁(L)` -/

/-- Part 2: Every nonzero lattice vector `∑ c_i b_i` satisfies `‖b*_k‖² ≤ ‖∑ c_i b_i‖²`
where `k` is the largest index with `c k ≠ 0`. -/
theorem gs_svp_lower_bound (n d : ℕ) (B : Fin n → (Fin d → ℝ)) (c : Fin n → ℤ)
    (hc : c ≠ 0) :
    ∃ k : Fin n, sqNorm (gsOrtho B k) ≤ sqNorm (latticeVec B c) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => c i ≠ 0)
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hc
    ext i
    have hni : i ∉ S := by rw [hempty]; simp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
    exact hni
  let k : Fin n := S.max' hSne
  have hk_mem : k ∈ S := Finset.max'_mem S hSne
  have hck_ne : c k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hzero_above : ∀ i : Fin n, k.val < i.val → c i = 0 := by
    intro i hgt
    by_contra hne
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hle : i ≤ k := Finset.le_max' S i hi_mem
    have hval : i.val ≤ k.val := hle
    omega
  -- Express `latticeVec B c` in the Gram–Schmidt orthogonal basis `{gsOrtho B j}`!
  let coeff : Fin n → ℝ := fun j =>
    (c j : ℝ) + ∑ i : Fin n, if j.val < i.val then (c i : ℝ) * gsMu B i j else 0
  have hexpand : latticeVec B c = ∑ j : Fin n, coeff j • gsOrtho B j := by
    unfold latticeVec
    calc ∑ i : Fin n, (c i : ℝ) • B i
        = ∑ i : Fin n, ((c i : ℝ) • gsOrtho B i +
            ∑ j : Fin n, if j.val < i.val then ((c i : ℝ) * gsMu B i j) • gsOrtho B j else 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          conv_lhs => rw [basis_eq_gsOrtho_add_sum B i]
          rw [smul_add, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun j _ => ?_)
          split_ifs <;> simp [mul_smul]
      _ = (∑ i : Fin n, (c i : ℝ) • gsOrtho B i) +
            ∑ i : Fin n, ∑ j : Fin n,
              if j.val < i.val then ((c i : ℝ) * gsMu B i j) • gsOrtho B j else 0 :=
          Finset.sum_add_distrib
      _ = (∑ j : Fin n, (c j : ℝ) • gsOrtho B j) +
            ∑ j : Fin n, ∑ i : Fin n,
              if j.val < i.val then ((c i : ℝ) * gsMu B i j) • gsOrtho B j else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ j : Fin n, ((c j : ℝ) • gsOrtho B j +
            ∑ i : Fin n, if j.val < i.val then ((c i : ℝ) * gsMu B i j) • gsOrtho B j else 0) :=
          Finset.sum_add_distrib.symm
      _ = ∑ j : Fin n, coeff j • gsOrtho B j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [coeff, add_smul, Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          split_ifs <;> simp
  have hpyth : sqNorm (latticeVec B c) = ∑ j : Fin n, (coeff j) ^ 2 * sqNorm (gsOrtho B j) := by
    rw [hexpand, sqNorm_sum_ortho]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [sqNorm, dot_smul_left, dot_smul_right]
      ring
    · intro i _ j _ hij
      rw [dot_smul_left, dot_smul_right, dot_gsOrtho_of_ne B i j hij]
      ring
  have hcoeff_k : coeff k = (c k : ℝ) := by
    simp only [coeff]
    have hsum0 : ∑ i : Fin n, (if k.val < i.val then (c i : ℝ) * gsMu B i k else 0) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs with hlt
      · rw [hzero_above i hlt]; simp
      · rfl
    rw [hsum0, add_zero]
  have hck_sq : (1 : ℝ) ≤ (c k : ℝ) ^ 2 := by
    have habs : (1 : ℤ) ≤ |c k| := Int.one_le_abs hck_ne
    have habsR : (1 : ℝ) ≤ |(c k : ℝ)| := by exact_mod_cast habs
    have hsq : |(c k : ℝ)| ^ 2 = (c k : ℝ) ^ 2 := sq_abs _
    nlinarith
  refine ⟨k, ?_⟩
  rw [hpyth]
  have hsingle : (coeff k) ^ 2 * sqNorm (gsOrtho B k) ≤
      ∑ j : Fin n, (coeff j) ^ 2 * sqNorm (gsOrtho B j) :=
    Finset.single_le_sum (f := fun j => (coeff j) ^ 2 * sqNorm (gsOrtho B j))
      (fun j _ => mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)) (Finset.mem_univ k)
  rw [hcoeff_k] at hsingle
  nlinarith [sqNorm_nonneg (gsOrtho B k)]

/-! ### Section 4: LLL Exponential-Factor Approximation & Hermite-Determinant Bounds -/

lemma lll_step_bound {n d : ℕ} {δ : ℝ} {B : Fin n → (Fin d → ℝ)}
    (hδ : 1 / 4 < δ) (hlll : IsLLLReduced δ B) (i : ℕ) (hi : i + 1 < n) :
    sqNorm (gsOrtho B ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
      (1 / (δ - 1 / 4)) * sqNorm (gsOrtho B ⟨i + 1, hi⟩) := by
  have hmu : |gsMu B ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩| ≤ 1 / 2 :=
    hlll.1 ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩ (Nat.lt_succ_self i)
  have hmu_sq : (gsMu B ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩) ^ 2 ≤ 1 / 4 := by
    have h1 : |gsMu B ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩| ^ 2 =
        (gsMu B ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩) ^ 2 := sq_abs _
    nlinarith [abs_nonneg (gsMu B ⟨i + 1, hi⟩ ⟨i, Nat.lt_of_succ_lt hi⟩)]
  have hlov := hlll.2 i hi
  have hpos : 0 < δ - 1 / 4 := by linarith
  have hnn : 0 ≤ sqNorm (gsOrtho B ⟨i, Nat.lt_of_succ_lt hi⟩) := sqNorm_nonneg _
  have hcomb : (δ - 1 / 4) * sqNorm (gsOrtho B ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
      sqNorm (gsOrtho B ⟨i + 1, hi⟩) := by nlinarith
  rw [one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀' hpos).mpr hcomb

lemma lll_pow_bound {n d : ℕ} (hn : 0 < n) {δ : ℝ} {B : Fin n → (Fin d → ℝ)}
    (hδ : 1 / 4 < δ) (hlll : IsLLLReduced δ B) :
    ∀ (k : ℕ) (hk : k < n),
      sqNorm (gsOrtho B ⟨0, hn⟩) ≤ (1 / (δ - 1 / 4)) ^ k * sqNorm (gsOrtho B ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero =>
      intro hk
      simp
  | succ m ih =>
      intro hm
      have hm_lt : m < n := Nat.lt_of_succ_lt hm
      have h1 := ih hm_lt
      have h2 := lll_step_bound hδ hlll m hm
      have hβ_nn : 0 ≤ (1 / (δ - 1 / 4)) ^ m := by
        have : 0 ≤ 1 / (δ - 1 / 4) := by positivity
        exact pow_nonneg this m
      calc sqNorm (gsOrtho B ⟨0, hn⟩)
          ≤ (1 / (δ - 1 / 4)) ^ m * sqNorm (gsOrtho B ⟨m, hm_lt⟩) := h1
        _ ≤ (1 / (δ - 1 / 4)) ^ m * ((1 / (δ - 1 / 4)) * sqNorm (gsOrtho B ⟨m + 1, hm⟩)) :=
            mul_le_mul_of_nonneg_left h2 hβ_nn
        _ = (1 / (δ - 1 / 4)) ^ (m + 1) * sqNorm (gsOrtho B ⟨m + 1, hm⟩) := by
            rw [pow_succ]; ring

lemma gsOrtho_zero_eq_basis_zero {n d : ℕ} (hn : 0 < n) (B : Fin n → (Fin d → ℝ)) :
    gsOrtho B ⟨0, hn⟩ = B ⟨0, hn⟩ := by
  unfold gsOrtho gsOrthoAt
  simp [hn]

lemma sum_fin_val (n : ℕ) : ∑ i : Fin n, (i : ℕ) = n * (n - 1) / 2 := by
  have h2 : ∀ m : ℕ, 2 * ∑ i : Fin m, (i : ℕ) = m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [mul_add, ih]
        cases k with
        | zero => simp
        | succ r => simp only [Nat.add_sub_cancel]; ring
  have := h2 n
  omega

/-- Part 3: Full LLL ApproxSVP and Hermite-determinant bounds in all dimensions `n ≥ 1`. -/
theorem lll_approxSVP_spec (n d : ℕ) (hn : 0 < n) (δ : ℝ) (B : Fin n → (Fin d → ℝ))
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) (hlll : IsLLLReduced δ B) :
    let β : ℝ := 1 / (δ - 1 / 4)
    (∀ c : Fin n → ℤ, c ≠ 0 →
      sqNorm (B ⟨0, hn⟩) ≤ β ^ (n - 1) * sqNorm (latticeVec B c)) ∧
    (sqNorm (B ⟨0, hn⟩) ^ n ≤ β ^ (n * (n - 1) / 2) * ∏ i : Fin n, sqNorm (gsOrtho B i)) := by
  dsimp only
  set β : ℝ := 1 / (δ - 1 / 4)
  have hden_pos : 0 < δ - 1 / 4 := by linarith
  have hβ_ge1 : 1 ≤ β := by
    dsimp only [β]
    rw [one_div]
    have hle : δ - 1 / 4 ≤ 1 := by linarith
    exact (one_le_inv₀ hden_pos).mpr hle
  have hβ_nn : 0 ≤ β := by linarith
  have h0_eq : gsOrtho B ⟨0, hn⟩ = B ⟨0, hn⟩ := gsOrtho_zero_eq_basis_zero hn B
  constructor
  · intro c hc
    obtain ⟨k, hk⟩ := gs_svp_lower_bound n d B c hc
    have hpow := lll_pow_bound hn hδ hlll k.val k.isLt
    rw [h0_eq] at hpow
    have hk_le : k.val ≤ n - 1 := Nat.le_sub_one_of_lt k.isLt
    have hβ_mono : β ^ k.val ≤ β ^ (n - 1) := pow_le_pow_right₀ hβ_ge1 hk_le
    calc sqNorm (B ⟨0, hn⟩)
        ≤ β ^ k.val * sqNorm (gsOrtho B k) := hpow
      _ ≤ β ^ (n - 1) * sqNorm (gsOrtho B k) :=
          mul_le_mul_of_nonneg_right hβ_mono (sqNorm_nonneg _)
      _ ≤ β ^ (n - 1) * sqNorm (latticeVec B c) :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg hβ_nn _)
  · have hprod : ∏ _i : Fin n, sqNorm (B ⟨0, hn⟩) ≤
        ∏ i : Fin n, (β ^ (i : ℕ) * sqNorm (gsOrtho B i)) := by
      refine Finset.prod_le_prod (fun _ _ => sqNorm_nonneg _) (fun i _ => ?_)
      have hpow := lll_pow_bound hn hδ hlll i.val i.isLt
      rw [h0_eq] at hpow
      exact hpow
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, sum_fin_val] at hprod
    exact hprod

/-! ### Section 5: Polynomial-Time Constant-Factor & Exact ApproxSVP on Nearly-Orthogonal Bases -/

lemma shortestBasisVecAux_le {n d : ℕ} (B : Fin n → (Fin d → ℝ)) :
    ∀ (k : ℕ) (hk : k < n) (i : Fin n), i.val ≤ k →
      sqNorm (shortestBasisVecAux B k hk) ≤ sqNorm (B i)
  | 0, hk, i, hi => by
      have hi0 : i = ⟨0, hk⟩ := Fin.ext (by simp; omega)
      subst hi0
      simp [shortestBasisVecAux]
  | k + 1, hk, i, hi => by
      unfold shortestBasisVecAux
      dsimp only
      have hk_lt : k < n := Nat.lt_of_succ_lt hk
      by_cases hlt : sqNorm (B ⟨k + 1, hk⟩) < sqNorm (shortestBasisVecAux B k hk_lt)
      · rw [if_pos hlt]
        rcases Nat.lt_or_eq_of_le hi with hstrict | heq
        · have ih := shortestBasisVecAux_le B k hk_lt i (Nat.lt_succ_iff.mp hstrict)
          linarith
        · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext heq
          subst hi_eq; exact le_refl _
      · rw [if_neg hlt]
        rcases Nat.lt_or_eq_of_le hi with hstrict | heq
        · exact shortestBasisVecAux_le B k hk_lt i (Nat.lt_succ_iff.mp hstrict)
        · have hi_eq : i = ⟨k + 1, hk⟩ := Fin.ext heq
          subst hi_eq; linarith

lemma shortestBasisVec_le {n d : ℕ} (B : Fin n → (Fin d → ℝ)) (hn : 0 < n) (i : Fin n) :
    sqNorm (shortestBasisVec B hn) ≤ sqNorm (B i) :=
  shortestBasisVecAux_le B (n - 1) (Nat.sub_lt hn Nat.one_pos) i (Nat.le_sub_one_of_lt i.isLt)

/-- Part 4: Polynomial-time constant-factor (and exact for `θ = 0`) ApproxSVP on
`θ`-nearly-orthogonal bases in arbitrary dimension `n ≥ 1`. -/
theorem nearly_ortho_approxSVP_spec (n d : ℕ) (hn : 0 < n) (θ : ℝ)
    (B : Fin n → (Fin d → ℝ)) (hθ : 0 ≤ θ) (hno : IsNearlyOrthogonal θ B)
    (c : Fin n → ℤ) (hc : c ≠ 0) :
    (1 - ((n - 1 : ℕ) : ℝ) * θ) * sqNorm (shortestBasisVec B hn) ≤
      sqNorm (latticeVec B c) := by
  have hexpand : sqNorm (latticeVec B c) =
      (∑ i : Fin n, (c i : ℝ) ^ 2 * sqNorm (B i)) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        (c i : ℝ) * (c j : ℝ) * dot (B i) (B j) := by
    change dot (latticeVec B c) (latticeVec B c) = _
    unfold latticeVec
    rw [dot_sum_left]
    have hinner : ∀ i : Fin n,
        dot ((c i : ℝ) • B i) (∑ j : Fin n, (c j : ℝ) • B j) =
        (c i : ℝ) ^ 2 * sqNorm (B i) +
        ∑ j ∈ Finset.univ.erase i, (c i : ℝ) * (c j : ℝ) * dot (B i) (B j) := by
      intro i
      rw [dot_sum_right, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp only [sqNorm, dot_smul_left, dot_smul_right]; ring
      · refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [dot_smul_left, dot_smul_right]; ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib]
  have hoff_pair : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
      -(θ / 2 * ((c i : ℝ) ^ 2 * sqNorm (B i) + (c j : ℝ) ^ 2 * sqNorm (B j))) ≤
        (c i : ℝ) * (c j : ℝ) * dot (B i) (B j) := by
    intro i j hj
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hcos := hno i j hne
    have habs : |(c i : ℝ) * (c j : ℝ) * dot (B i) (B j)| ≤
        θ / 2 * ((c i : ℝ) ^ 2 * sqNorm (B i) + (c j : ℝ) ^ 2 * sqNorm (B j)) := by
      rw [abs_mul, abs_mul]
      set xi : ℝ := |(c i : ℝ)| * Real.sqrt (sqNorm (B i))
      set xj : ℝ := |(c j : ℝ)| * Real.sqrt (sqNorm (B j))
      have h1 : |(c i : ℝ)| * |(c j : ℝ)| * |dot (B i) (B j)| ≤ θ * (xi * xj) := by
        calc |(c i : ℝ)| * |(c j : ℝ)| * |dot (B i) (B j)|
            ≤ |(c i : ℝ)| * |(c j : ℝ)| *
                (θ * Real.sqrt (sqNorm (B i)) * Real.sqrt (sqNorm (B j))) :=
              mul_le_mul_of_nonneg_left hcos (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = θ * (xi * xj) := by dsimp only [xi, xj]; ring
      have hamgm : 2 * (xi * xj) ≤ xi ^ 2 + xj ^ 2 := by
        nlinarith [sq_nonneg (xi - xj)]
      have hxi2 : xi ^ 2 = (c i : ℝ) ^ 2 * sqNorm (B i) := by
        dsimp only [xi]
        rw [mul_pow, sq_abs, Real.sq_sqrt (sqNorm_nonneg _)]
      have hxj2 : xj ^ 2 = (c j : ℝ) ^ 2 * sqNorm (B j) := by
        dsimp only [xj]
        rw [mul_pow, sq_abs, Real.sq_sqrt (sqNorm_nonneg _)]
      nlinarith
    linarith [neg_abs_le ((c i : ℝ) * (c j : ℝ) * dot (B i) (B j))]
  have hoff_sum :
      -(((n - 1 : ℕ) : ℝ) * θ * ∑ i : Fin n, (c i : ℝ) ^ 2 * sqNorm (B i)) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (c i : ℝ) * (c j : ℝ) * dot (B i) (B j) := by
    let w : Fin n → ℝ := fun i => (c i : ℝ) ^ 2 * sqNorm (B i)
    have h1 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(θ / 2 * (w i + w j)) ≤
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (c i : ℝ) * (c j : ℝ) * dot (B i) (B j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => hoff_pair i j hj))
    have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (w i + w j) =
        2 * ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, w i := by
      have hleft : ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, w i =
          ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, w i := by
        calc ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, w i
            = ∑ i : Fin n, ((Finset.univ.erase i).card : ℝ) * w i := by
              refine Finset.sum_congr rfl (fun i _ => by simp [Finset.sum_const, nsmul_eq_mul])
          _ = ∑ i : Fin n, ((n - 1 : ℕ) : ℝ) * w i := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          _ = ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, w i := (Finset.mul_sum _ _ _).symm
      have hright : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w j =
          ((n - 1 : ℕ) : ℝ) * ∑ j : Fin n, w j := by
        have hite : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, w j =
            ∑ j : Fin n, if j = i then 0 else w j := by
          intro i
          have hfeq : Finset.univ.filter (fun j : Fin n => j ≠ i) = Finset.univ.erase i := by
            ext j; simp [Finset.mem_erase]
          rw [← hfeq, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hji : j = i
          · rw [if_neg (not_not.mpr hji), if_pos hji]
          · rw [if_pos hji, if_neg hji]
        simp_rw [hite]
        rw [Finset.sum_comm]
        calc ∑ j : Fin n, ∑ i : Fin n, (if j = i then 0 else w j)
            = ∑ j : Fin n, ∑ _i ∈ Finset.univ.erase j, w j := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              have hfeq : Finset.univ.filter (fun i : Fin n => i ≠ j) = Finset.univ.erase j := by
                ext i; simp [Finset.mem_erase]
              rw [← hfeq, Finset.sum_filter]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              by_cases hij : j = i
              · rw [if_pos hij, if_neg (not_not.mpr hij.symm)]
              · rw [if_neg hij, if_pos (Ne.symm hij)]
          _ = ((n - 1 : ℕ) : ℝ) * ∑ j : Fin n, w j := hleft
      calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (w i + w j)
          = (∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, w i) +
              (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, w j) := by
            simp_rw [Finset.sum_add_distrib]
        _ = ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, w i + ((n - 1 : ℕ) : ℝ) * ∑ j : Fin n, w j := by
            rw [hleft, hright]
        _ = 2 * ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, w i := by ring
    have h3 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, -(θ / 2 * (w i + w j)) =
        -(((n - 1 : ℕ) : ℝ) * θ * ∑ i : Fin n, w i) := by
      simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      rw [h2]
      ring
    linarith
  have hdiag : sqNorm (shortestBasisVec B hn) ≤ ∑ i : Fin n, (c i : ℝ) ^ 2 * sqNorm (B i) := by
    have hex : ∃ k : Fin n, c k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc (funext hall)
    obtain ⟨k, hck⟩ := hex
    have hck_sq : (1 : ℝ) ≤ (c k : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |c k| := Int.one_le_abs hck
      have habsR : (1 : ℝ) ≤ |(c k : ℝ)| := by exact_mod_cast habs
      have hsq : |(c k : ℝ)| ^ 2 = (c k : ℝ) ^ 2 := sq_abs _
      nlinarith
    have hsingle : (c k : ℝ) ^ 2 * sqNorm (B k) ≤ ∑ i : Fin n, (c i : ℝ) ^ 2 * sqNorm (B i) :=
      Finset.single_le_sum (f := fun i => (c i : ℝ) ^ 2 * sqNorm (B i))
        (fun i _ => mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)) (Finset.mem_univ k)
    have hsh := shortestBasisVec_le B hn k
    nlinarith [sqNorm_nonneg (B k)]
  have hlow : (1 - ((n - 1 : ℕ) : ℝ) * θ) * (∑ i : Fin n, (c i : ℝ) ^ 2 * sqNorm (B i)) ≤
      sqNorm (latticeVec B c) := by
    rw [hexpand]; linarith
  by_cases hpos : 0 ≤ 1 - ((n - 1 : ℕ) : ℝ) * θ
  · exact le_trans (mul_le_mul_of_nonneg_left hdiag hpos) hlow
  · have hneg : (1 - ((n - 1 : ℕ) : ℝ) * θ) * sqNorm (shortestBasisVec B hn) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sqNorm_nonneg _)
    exact le_trans hneg (sqNorm_nonneg _)

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (n d : ℕ) (B : Fin n → (Fin d → ℝ)),
      (∀ i : Fin n,
        B i = gsOrtho B i + ∑ j : Fin n, if j.val < i.val then gsMu B i j • gsOrtho B j else 0) ∧
      (∀ i j : Fin n, i ≠ j → dot (gsOrtho B i) (gsOrtho B j) = 0)) ∧
    (∀ (n d : ℕ) (B : Fin n → (Fin d → ℝ)) (c : Fin n → ℤ),
      c ≠ 0 → ∃ k : Fin n, sqNorm (gsOrtho B k) ≤ sqNorm (latticeVec B c)) ∧
    (∀ (n d : ℕ) (hn : 0 < n) (δ : ℝ) (B : Fin n → (Fin d → ℝ)),
      1 / 4 < δ → δ ≤ 1 → IsLLLReduced δ B →
      let β : ℝ := 1 / (δ - 1 / 4)
      (∀ c : Fin n → ℤ, c ≠ 0 →
        sqNorm (B ⟨0, hn⟩) ≤ β ^ (n - 1) * sqNorm (latticeVec B c)) ∧
      (sqNorm (B ⟨0, hn⟩) ^ n ≤ β ^ (n * (n - 1) / 2) * ∏ i : Fin n, sqNorm (gsOrtho B i))) ∧
    (∀ (n d : ℕ) (hn : 0 < n) (θ : ℝ) (B : Fin n → (Fin d → ℝ)),
      0 ≤ θ → IsNearlyOrthogonal θ B →
      ∀ c : Fin n → ℤ, c ≠ 0 →
        (1 - ((n - 1 : ℕ) : ℝ) * θ) * sqNorm (shortestBasisVec B hn) ≤
          sqNorm (latticeVec B c)) :=
  ⟨gs_spec, gs_svp_lower_bound, lll_approxSVP_spec, nearly_ortho_approxSVP_spec⟩

end OMA.S_tcs500_6667_polynomial_time_polynomial_factor_appro

theorem OMA.solution :
    type_of% @OMA.S_tcs500_6667_polynomial_time_polynomial_factor_appro.main :=
  OMA.S_tcs500_6667_polynomial_time_polynomial_factor_appro.main_proof
