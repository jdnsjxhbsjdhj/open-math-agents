import OMAReductions.R_g_ip_proximity_delta_minus_1_R1

-- Credit: @justinehler
-- Eliminates sign asymmetries (WLOG v ≥ 0), proves the low-row cases m = 0 and m = 1
-- (via Pigeonhole on partial sums modulo the active column coefficient), and pivots
-- any kernel-isolated vector to an extreme point v of {u ∈ ker A : 0 ≤ u ≤ ⌈y⌉}
-- maximizing a target coordinate. At that vertex, free coordinates are linearly
-- independent and extend to a nonsingular m × m basis e with minor A e ≠ 0; every
-- nonbasic coordinate is a nonnegative integer and every basic coordinate has
-- denominator dividing |minor A e| ≤ Δ. Unimodular bases (|minor A e| = 1) force v = 0,
-- leaving 2 ≤ |minor A e| and splitting along the exact structural boundaries:
--   H1: two-row case (m = 2, n ≥ 5, Δ ≥ 2)
--   H2: bimodular case (m ≥ 3, n - m ≥ 3, Δ = 2, half-integral v)
--   H3: general open core (m ≥ 3, n - m ≥ 3, Δ ≥ 3)

namespace OMA.R_g_ip_proximity_delta_minus_1_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin 2) (Fin n) ℤ) (Δ : ℕ) (e : Fin 2 → Fin n),
    5 ≤ n → 2 ≤ Δ →
    (A.map (Int.cast : ℤ → ℚ)).rank = 2 →
    Finset.univ.gcd (OMA.S_g_ip_proximity_delta_minus_1.minor A) = 1 →
    (∀ f, |OMA.S_g_ip_proximity_delta_minus_1.minor A f| ≤ Δ) →
    2 ≤ |OMA.S_g_ip_proximity_delta_minus_1.minor A e| →
    ∀ v : Fin n → ℝ, (∀ j, 0 ≤ v j) →
      (∀ i, ∑ j, (A i j : ℝ) * v j = 0) →
      (∀ j, (∀ i, e i ≠ j) → ∃ k : ℕ, v j = (k : ℝ)) →
      (∀ j, ∃ k : ℕ, (|OMA.S_g_ip_proximity_delta_minus_1.minor A e| : ℝ) * v j = (k : ℝ)) →
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉) → w = 0) →
      ∀ j, v j ≤ (Δ : ℝ) - 1

def H2 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (e : Fin m → Fin n),
    3 ≤ m → 3 ≤ n - m →
    (A.map (Int.cast : ℤ → ℚ)).rank = m →
    Finset.univ.gcd (OMA.S_g_ip_proximity_delta_minus_1.minor A) = 1 →
    (∀ f, |OMA.S_g_ip_proximity_delta_minus_1.minor A f| ≤ 2) →
    |OMA.S_g_ip_proximity_delta_minus_1.minor A e| = 2 →
    ∀ v : Fin n → ℝ, (∀ j, 0 ≤ v j) →
      (∀ i, ∑ j, (A i j : ℝ) * v j = 0) →
      (∀ j, (∀ i, e i ≠ j) → ∃ k : ℕ, v j = (k : ℝ)) →
      (∀ j, ∃ k : ℕ, (2 : ℝ) * v j = (k : ℝ)) →
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉) → w = 0) →
      ∀ j, v j ≤ 1

def H3 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ) (e : Fin m → Fin n),
    3 ≤ m → 3 ≤ n - m → 3 ≤ Δ →
    (A.map (Int.cast : ℤ → ℚ)).rank = m →
    Finset.univ.gcd (OMA.S_g_ip_proximity_delta_minus_1.minor A) = 1 →
    (∀ f, |OMA.S_g_ip_proximity_delta_minus_1.minor A f| ≤ Δ) →
    2 ≤ |OMA.S_g_ip_proximity_delta_minus_1.minor A e| →
    ∀ v : Fin n → ℝ, (∀ j, 0 ≤ v j) →
      (∀ i, ∑ j, (A i j : ℝ) * v j = 0) →
      (∀ j, (∀ i, e i ≠ j) → ∃ k : ℕ, v j = (k : ℝ)) →
      (∀ j, ∃ k : ℕ, (|OMA.S_g_ip_proximity_delta_minus_1.minor A e| : ℝ) * v j = (k : ℝ)) →
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉) → w = 0) →
      ∀ j, v j ≤ (Δ : ℝ) - 1

open OMA.S_g_ip_proximity_delta_minus_1

/-! ### Part 1: Sign normalization (WLOG `∀ j, 0 ≤ y j`) -/

private lemma sign_mul_self {n : ℕ} (s : Fin n → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) (j : Fin n) :
    s j * s j = 1 := by
  rcases hs j with h | h <;> simp [h]

private lemma abs_sign {n : ℕ} (s : Fin n → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) (j : Fin n) :
    |s j| = 1 := by
  rcases hs j with h | h <;> simp [h]

private lemma rank_col_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (s : Fin n → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    ((Matrix.of fun i j => A i j * s j).map (Int.cast : ℤ → ℚ)).rank =
      (A.map (Int.cast : ℤ → ℚ)).rank := by
  let A' : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => A i j * s j
  let AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let AQ' : Matrix (Fin m) (Fin n) ℚ := A'.map (Int.cast : ℤ → ℚ)
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal fun j => (s j : ℚ)
  have hmul : AQ' = AQ * D := by
    ext i j
    simp [AQ', AQ, A', D, Matrix.mul_diagonal]
  have hD2 : D * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; exact_mod_cast sign_mul_self s hs i
    · rfl
  have hrange : LinearMap.range AQ'.mulVecLin = LinearMap.range AQ.mulVecLin := by
    ext y
    simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.mulVec x, by rw [hmul, Matrix.mulVec_mulVec]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨D.mulVec x, by rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_assoc, hD2, Matrix.mul_one]⟩
  change Module.finrank ℚ (LinearMap.range AQ'.mulVecLin) =
    Module.finrank ℚ (LinearMap.range AQ.mulVecLin)
  rw [hrange]

private lemma minor_col_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (s : Fin n → ℤ) (e : Fin m → Fin n) :
    minor (Matrix.of fun i j => A i j * s j) e = minor A e * ∏ k : Fin m, s (e k) := by
  unfold minor
  have hsub : (Matrix.of fun i j => A i j * s j).submatrix id e =
      (A.submatrix id e) * Matrix.diagonal (fun k => s (e k)) := by
    ext i k
    simp [Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal]

private lemma abs_minor_col_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (s : Fin n → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) (e : Fin m → Fin n) :
    |minor (Matrix.of fun i j => A i j * s j) e| = |minor A e| := by
  rw [minor_col_scale, abs_mul, Finset.abs_prod]
  have hprod : ∏ k : Fin m, |s (e k)| = 1 := by
    apply Finset.prod_eq_one
    intro k _
    exact abs_sign s hs (e k)
  rw [hprod, mul_one]

private lemma gcd_col_scale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (s : Fin n → ℤ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    Finset.univ.gcd (minor (Matrix.of fun i j => A i j * s j)) = Finset.univ.gcd (minor A) := by
  let A' : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => A i j * s j
  have hprod_sq : ∀ e : Fin m → Fin n, (∏ k : Fin m, s (e k)) * (∏ k : Fin m, s (e k)) = 1 := by
    intro e
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro k _
    exact sign_mul_self s hs (e k)
  have hdvd1 : Finset.univ.gcd (minor A) ∣ Finset.univ.gcd (minor A') := by
    rw [Finset.dvd_gcd_iff]
    intro e _
    rw [minor_col_scale]
    exact dvd_mul_of_dvd_left (Finset.gcd_dvd (Finset.mem_univ e)) _
  have hdvd2 : Finset.univ.gcd (minor A') ∣ Finset.univ.gcd (minor A) := by
    rw [Finset.dvd_gcd_iff]
    intro e _
    have hback : minor A e = minor A' e * ∏ k : Fin m, s (e k) := by
      rw [minor_col_scale, mul_assoc, hprod_sq e, mul_one]
    rw [hback]
    exact dvd_mul_of_dvd_left (Finset.gcd_dvd (Finset.mem_univ e)) _
  exact Associated.eq_of_normalized (associated_of_dvd_dvd hdvd2 hdvd1)
    (Finset.normalize_gcd) (Finset.normalize_gcd)

private lemma normalize_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hr : (A.map (Int.cast : ℤ → ℚ)).rank = m)
    (hg : Finset.univ.gcd (minor A) = 1)
    (hb : ∀ e, |minor A e| ≤ Δ)
    (y : Fin n → ℝ)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hiso : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0) :
    ∃ (A' : Matrix (Fin m) (Fin n) ℤ) (y' : Fin n → ℝ),
      (A'.map (Int.cast : ℤ → ℚ)).rank = m ∧
      Finset.univ.gcd (minor A') = 1 ∧
      (∀ e, |minor A' e| ≤ Δ) ∧
      (∀ j, 0 ≤ y' j) ∧
      (∀ j, y' j = |y j|) ∧
      (∀ i, ∑ j, (A' i j : ℝ) * y' j = 0) ∧
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, (A' i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y' j⌉) → w = 0) := by
  let s : Fin n → ℤ := fun j => if y j < 0 then -1 else 1
  have hs : ∀ j, s j = 1 ∨ s j = -1 := by
    intro j; dsimp [s]; split_ifs <;> simp
  let A' : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => A i j * s j
  let y' : Fin n → ℝ := fun j => (s j : ℝ) * y j
  refine ⟨A', y', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rank_col_scale A s hs]; exact hr
  · rw [gcd_col_scale A s hs]; exact hg
  · intro e; rw [abs_minor_col_scale A s hs]; exact hb e
  · intro j
    dsimp [y', s]
    split_ifs with h
    · push_cast; linarith
    · push_cast; linarith [not_lt.mp h]
  · intro j
    dsimp [y', s]
    split_ifs with h
    · rw [abs_of_neg h]; push_cast; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; push_cast; ring
  · intro i
    have hsum : (∑ j, (A' i j : ℝ) * y' j) = ∑ j, (A i j : ℝ) * y j := by
      apply Finset.sum_congr rfl
      intro j _
      have hs2 : (s j : ℝ) * (s j : ℝ) = 1 := by exact_mod_cast sign_mul_self s hs j
      simp only [A', Matrix.of_apply, Int.cast_mul, y']
      calc ((A i j : ℝ) * (s j : ℝ)) * ((s j : ℝ) * y j)
          = (A i j : ℝ) * (((s j : ℝ) * (s j : ℝ)) * y j) := by ring
        _ = (A i j : ℝ) * y j := by rw [hs2, one_mul]
    rw [hsum, hy i]
  · intro w' hw' hbox'
    let w : Fin n → ℤ := fun j => s j * w' j
    have hw : ∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0 := by
      intro i
      have hsum : (∑ j, (A i j : ℝ) * (w j : ℝ)) = ∑ j, (A' i j : ℝ) * (w' j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [w, A', Matrix.of_apply, Int.cast_mul]
        ring
      rw [hsum, hw' i]
    have hbox : ∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉ := by
      intro j
      obtain ⟨hlo, hhi⟩ := hbox' j
      dsimp [w, y', s] at hlo hhi ⊢
      split_ifs at hhi ⊢ with h
      · have hmin : min (0 : ℝ) (y j) = y j := min_eq_right h.le
        have hmax : max (0 : ℝ) (y j) = 0 := max_eq_left h.le
        rw [hmin, hmax, Int.ceil_zero]
        have hceil : ⌈((-1 : ℤ) : ℝ) * y j⌉ = -⌊y j⌋ := by
          rw [show ((-1 : ℤ) : ℝ) * y j = -y j by push_cast; ring, Int.ceil_neg]
        rw [hceil] at hhi
        constructor <;> omega
      · have hge : 0 ≤ y j := not_lt.mp h
        have hmin : min (0 : ℝ) (y j) = 0 := min_eq_left hge
        have hmax : max (0 : ℝ) (y j) = y j := max_eq_right hge
        rw [hmin, hmax, Int.floor_zero]
        have hceil : ⌈((1 : ℤ) : ℝ) * y j⌉ = ⌈y j⌉ := by simp
        rw [hceil] at hhi
        constructor <;> omega
    have hw0 := hiso w hw hbox
    funext j
    have h0 : s j * w' j = 0 := congrFun hw0 j
    have hmul : s j * (s j * w' j) = w' j := by
      rw [← mul_assoc, sign_mul_self s hs j, one_mul]
    rw [← hmul, h0, mul_zero]
    rfl

/-! ### Part 2: Complete proofs for `m = 0` and `m = 1` -/

private lemma bound_m0 {n : ℕ} (A : Matrix (Fin 0) (Fin n) ℤ) (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (y : Fin n → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hiso : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0)
    (j₀ : Fin n) : y j₀ ≤ (Δ : ℝ) - 1 := by
  by_contra hlt
  push Not at hlt
  have h1lt : (1 : ℝ) < y j₀ := by
    have hΔr : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    linarith
  have h1le : (1 : ℤ) ≤ ⌈y j₀⌉ := by
    have : (1 : ℤ) < ⌈y j₀⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1lt)
    omega
  let w : Fin n → ℤ := Pi.single j₀ 1
  have hw0 : w = 0 := by
    apply hiso w (fun i => Fin.elim0 i)
    intro j
    by_cases h : j = j₀
    · subst h; simp [w, h1le]
    · simp only [w, Pi.single_eq_of_ne h, le_refl, true_and]
      exact Int.ceil_nonneg (hy0 j)
  have h1 : w j₀ = 1 := by simp [w]
  rw [hw0] at h1
  simp at h1

private lemma count_take_le {α : Type*} [DecidableEq α] (L : List α) (k : ℕ) (x : α) :
    (L.take k).count x ≤ L.count x := by
  have h := List.take_append_drop k L
  conv_rhs => rw [← h, List.count_append]
  omega

private lemma count_drop_le {α : Type*} [DecidableEq α] (L : List α) (k : ℕ) (x : α) :
    (L.drop k).count x ≤ L.count x := by
  have h := List.take_append_drop k L
  conv_rhs => rw [← h, List.count_append]
  omega

private lemma list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α]
    (N : Finset α) (L : List α) (b : α → ℕ) (hmem : ∀ x ∈ L, x ∈ N) :
    (L.map b).sum = ∑ j ∈ N, b j * L.count j := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a ∈ N := hmem a (by simp)
    have ht : ∀ x ∈ t, x ∈ N := fun x hx => hmem x (by simp [hx])
    rw [List.map_cons, List.sum_cons, ih ht]
    have hcount : ∀ j ∈ N, b j * (a :: t).count j =
        b j * t.count j + if j = a then b j else 0 := by
      intro j _
      by_cases h : j = a
      · subst h; simp [List.count_cons_self, mul_add]
      · simp [List.count_cons_of_ne (Ne.symm h), h]
    rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib, Finset.sum_ite_eq' N a b]
    simp [ha, add_comm]

private lemma list_length_eq_finset_sum_count {α : Type*} [DecidableEq α]
    (N : Finset α) (L : List α) (hmem : ∀ x ∈ L, x ∈ N) :
    L.length = ∑ j ∈ N, L.count j := by
  have h := list_sum_map_eq_finset_sum N L (fun _ => 1) hmem
  simpa using h

private lemma count_replicate_eq {α : Type*} [DecidableEq α] (n : ℕ) (a j : α) :
    (List.replicate n a).count j = if j = a then n else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    by_cases h : j = a
    · subst h; simp [List.count_cons_self, ih]
    · simp [List.count_cons_of_ne (Ne.symm h), ih, h]

private lemma exists_list_of_cap {α : Type*} [DecidableEq α]
    (N : Finset α) (cap : α → ℕ) :
    ∃ L : List α, L.length = ∑ j ∈ N, cap j ∧
      (∀ x ∈ L, x ∈ N) ∧
      (∀ j, L.count j = if j ∈ N then cap j else 0) := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert a s has ih =>
    obtain ⟨L, hlen, hmem, hcnt⟩ := ih
    refine ⟨List.replicate (cap a) a ++ L, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_replicate, hlen, Finset.sum_insert has]
    · intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.eq_of_mem_replicate hx]; exact Finset.mem_insert_self a s
      · exact Finset.mem_insert_of_mem (hmem x hx)
    · intro j
      rw [List.count_append, count_replicate_eq, hcnt j]
      by_cases hj : j = a
      · subst hj; simp [has]
      · simp [hj]

private lemma exists_submultiset_dvd {α : Type*} [DecidableEq α]
    (a : ℕ) (ha : 0 < a) (N : Finset α) (cap b : α → ℕ)
    (hsum : a ≤ ∑ j ∈ N, cap j) :
    ∃ c : α → ℕ,
      (∀ j, c j ≤ cap j) ∧
      (∀ j, j ∉ N → c j = 0) ∧
      0 < ∑ j ∈ N, c j ∧
      ∑ j ∈ N, c j ≤ a ∧
      a ∣ ∑ j ∈ N, b j * c j := by
  obtain ⟨L, hlen, hmem, hcnt⟩ := exists_list_of_cap N cap
  let L' : List α := L.take a
  have hL'_len : L'.length = a := by
    rw [List.length_take, hlen, Nat.min_eq_left hsum]
  let pref : Fin (a + 1) → Fin a := fun k =>
    ⟨((L'.take k.val).map b).sum % a, Nat.mod_lt _ ha⟩
  have hcard : Fintype.card (Fin a) < Fintype.card (Fin (a + 1)) := by simp
  obtain ⟨p, q, hpq, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  have hlt_or : p.val < q.val ∨ q.val < p.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hpq)
  obtain ⟨r, s, hrs, hsa, hmod⟩ : ∃ r s : ℕ, r < s ∧ s ≤ a ∧
      ((L'.take r).map b).sum % a = ((L'.take s).map b).sum % a := by
    rcases hlt_or with h | h
    · exact ⟨p.val, q.val, h, Nat.lt_succ_iff.mp q.isLt, congrArg Fin.val heq⟩
    · exact ⟨q.val, p.val, h, Nat.lt_succ_iff.mp p.isLt, (congrArg Fin.val heq).symm⟩
  let S : List α := (L'.take s).drop r
  have hS_mem : ∀ x ∈ S, x ∈ N := by
    intro x hx
    have h1 : x ∈ L'.take s := by
      rw [← List.take_append_drop r (L'.take s), List.mem_append]
      exact Or.inr hx
    have h2 : x ∈ L' := by
      rw [← List.take_append_drop s L', List.mem_append]
      exact Or.inl h1
    have h3 : x ∈ L := by
      rw [← List.take_append_drop a L, List.mem_append]
      exact Or.inl h2
    exact hmem x h3
  have hS_len : S.length = s - r := by
    rw [List.length_drop, List.length_take, hL'_len, Nat.min_eq_left hsa]
  have hsplit : L'.take r ++ S = L'.take s := by
    have h1 : (L'.take s).take r = L'.take r := by
      rw [List.take_take, Nat.min_eq_left hrs.le]
    conv_lhs => rw [← h1]
    exact List.take_append_drop r (L'.take s)
  have hsum_add : ((L'.take r).map b).sum + (S.map b).sum = ((L'.take s).map b).sum := by
    rw [← List.sum_append, ← List.map_append, hsplit]
  have hdvd : a ∣ (S.map b).sum := by
    have hsub : ((L'.take s).map b).sum - ((L'.take r).map b).sum = (S.map b).sum := by omega
    rw [← hsub]
    have hle : ((L'.take r).map b).sum ≤ ((L'.take s).map b).sum := by omega
    exact (Nat.modEq_iff_dvd' hle).mp hmod
  refine ⟨fun j => S.count j, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only
    have h1 : S.count j ≤ L.count j :=
      (count_drop_le _ r j).trans ((count_take_le _ s j).trans (count_take_le _ a j))
    rw [hcnt j] at h1
    split_ifs at h1 <;> omega
  · intro j hj
    exact List.count_eq_zero.mpr (fun h => hj (hS_mem j h))
  · rw [← list_length_eq_finset_sum_count N S hS_mem, hS_len]
    omega
  · rw [← list_length_eq_finset_sum_count N S hS_mem, hS_len]
    omega
  · rw [← list_sum_map_eq_finset_sum N S b hS_mem]
    exact hdvd

private lemma bound_m1_pos {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℤ) (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (hb : ∀ j, |A 0 j| ≤ Δ)
    (y : Fin n → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hy : ∑ j, (A 0 j : ℝ) * y j = 0)
    (hiso : ∀ w : Fin n → ℤ, (∑ j, (A 0 j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0)
    (j₀ : Fin n) (hpos : 0 < A 0 j₀) : y j₀ ≤ (Δ : ℝ) - 1 := by
  classical
  by_contra hlt
  push Not at hlt
  let a : ℕ := (A 0 j₀).toNat
  have ha_eq : (a : ℤ) = A 0 j₀ := Int.toNat_of_nonneg hpos.le
  have ha_pos : 0 < a := by omega
  have ha_le : a ≤ Δ := by
    have := hb j₀
    rw [abs_of_pos hpos] at this
    omega
  have hceil_j0 : (Δ : ℤ) ≤ ⌈y j₀⌉ := by
    have h1 : (((Δ : ℤ) - 1 : ℤ) : ℝ) < y j₀ := by push_cast; exact hlt
    have h2 : (Δ : ℤ) - 1 < ⌈y j₀⌉ := Int.lt_ceil.mpr h1
    omega
  let N : Finset (Fin n) := Finset.univ.filter (fun j => A 0 j < 0)
  let P : Finset (Fin n) := Finset.univ.filter (fun j => 0 ≤ A 0 j)
  let b : Fin n → ℕ := fun j => (-A 0 j).toNat
  have hb_eq : ∀ j ∈ N, (A 0 j : ℝ) = -(b j : ℝ) := by
    intro j hj
    have hneg : A 0 j < 0 := (Finset.mem_filter.mp hj).2
    have hto : (b j : ℤ) = -A 0 j := Int.toNat_of_nonneg (by omega)
    have htoR : (b j : ℝ) = -(A 0 j : ℝ) := by exact_mod_cast hto
    linarith
  have hb_pos : ∀ j ∈ N, 0 < b j := by
    intro j hj
    have hneg : A 0 j < 0 := (Finset.mem_filter.mp hj).2
    dsimp [b]; omega
  have hb_le : ∀ j ∈ N, b j ≤ Δ := by
    intro j hj
    have hneg : A 0 j < 0 := (Finset.mem_filter.mp hj).2
    have hbj := hb j
    rw [abs_of_neg hneg] at hbj
    dsimp [b]; omega
  have hsplit_sum : (∑ j ∈ P, (A 0 j : ℝ) * y j) + (∑ j ∈ N, (A 0 j : ℝ) * y j) = 0 := by
    have hpart : P ∪ N = Finset.univ := by
      ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (le_or_gt 0 (A 0 j))
    have hdisj : Disjoint P N := by
      rw [Finset.disjoint_filter]
      intro j _ h1 h2; omega
    rw [← Finset.sum_union hdisj, hpart]
    exact hy
  have hP_ge : (a : ℝ) * y j₀ ≤ ∑ j ∈ P, (A 0 j : ℝ) * y j := by
    have hj0P : j₀ ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hpos.le⟩
    have hsingle : (A 0 j₀ : ℝ) * y j₀ ≤ ∑ j ∈ P, (A 0 j : ℝ) * y j := by
      apply Finset.single_le_sum (f := fun j => (A 0 j : ℝ) * y j) _ hj0P
      intro j hj
      have hge : 0 ≤ (A 0 j : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hj).2
      exact mul_nonneg hge (hy0 j)
    have haR : (a : ℝ) = (A 0 j₀ : ℝ) := by exact_mod_cast ha_eq
    rw [haR]
    exact hsingle
  have hN_eq : -(∑ j ∈ N, (A 0 j : ℝ) * y j) = ∑ j ∈ N, (b j : ℝ) * y j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hb_eq j hj]; ring
  have hcap_bound : (a : ℝ) * y j₀ ≤ (Δ : ℝ) * ∑ j ∈ N, ((⌈y j⌉.toNat : ℕ) : ℝ) := by
    have h1 : (a : ℝ) * y j₀ ≤ ∑ j ∈ N, (b j : ℝ) * y j := by linarith
    have h2 : (∑ j ∈ N, (b j : ℝ) * y j) ≤ ∑ j ∈ N, (Δ : ℝ) * ((⌈y j⌉.toNat : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hceil_eq : ((⌈y j⌉.toNat : ℕ) : ℝ) = (⌈y j⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.ceil_nonneg (hy0 j))
      rw [hceil_eq]
      have hbjR : (b j : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hb_le j hj
      calc (b j : ℝ) * y j ≤ (b j : ℝ) * (⌈y j⌉ : ℝ) :=
            mul_le_mul_of_nonneg_left (Int.le_ceil (y j)) (Nat.cast_nonneg _)
        _ ≤ (Δ : ℝ) * (⌈y j⌉ : ℝ) :=
            mul_le_mul_of_nonneg_right hbjR (by exact_mod_cast Int.ceil_nonneg (hy0 j))
    rw [← Finset.mul_sum] at h2
    exact h1.trans h2
  have hsum_ge : a ≤ ∑ j ∈ N, ⌈y j⌉.toNat := by
    have haR_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have haR_le : (a : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast ha_le
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
    have hstrict : (Δ : ℝ) * ((a : ℝ) - 1) < (Δ : ℝ) * ((∑ j ∈ N, ⌈y j⌉.toNat : ℕ) : ℝ) := by
      have hmid : (Δ : ℝ) * ((a : ℝ) - 1) ≤ (a : ℝ) * ((Δ : ℝ) - 1) := by nlinarith
      have hmul : (a : ℝ) * ((Δ : ℝ) - 1) < (a : ℝ) * y j₀ :=
        mul_lt_mul_of_pos_left hlt haR_pos
      have hcast : ((∑ j ∈ N, ⌈y j⌉.toNat : ℕ) : ℝ) = ∑ j ∈ N, ((⌈y j⌉.toNat : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast]
      linarith
    have hlt_r : (a : ℝ) - 1 < ((∑ j ∈ N, ⌈y j⌉.toNat : ℕ) : ℝ) := by nlinarith
    have hlt_z : (a : ℤ) - 1 < ((∑ j ∈ N, ⌈y j⌉.toNat : ℕ) : ℤ) := by
      have : (((a : ℤ) - 1 : ℤ) : ℝ) < (((∑ j ∈ N, ⌈y j⌉.toNat : ℕ) : ℤ) : ℝ) := by
        simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one] using hlt_r
      exact Int.cast_lt.mp this
    omega
  obtain ⟨c, hcle, hc0, hc_pos, hc_le_a, hdvd⟩ :=
    exists_submultiset_dvd a ha_pos N (fun j => ⌈y j⌉.toNat) b hsum_ge
  let M : ℕ := (∑ j ∈ N, b j * c j) / a
  have hM_mul : a * M = ∑ j ∈ N, b j * c j := Nat.mul_div_cancel' hdvd
  have hM_pos : 0 < M := by
    have hsum_pos : 0 < ∑ j ∈ N, b j * c j := by
      have hle : ∑ j ∈ N, c j ≤ ∑ j ∈ N, b j * c j := by
        apply Finset.sum_le_sum
        intro j hj
        exact Nat.le_mul_of_pos_left (c j) (hb_pos j hj)
      omega
    rcases Nat.eq_zero_or_pos M with hM0 | hposM
    · rw [hM0, mul_zero] at hM_mul
      omega
    · exact hposM
  have hM_le_Δ : M ≤ Δ := by
    have hbound : ∑ j ∈ N, b j * c j ≤ Δ * ∑ j ∈ N, c j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      exact Nat.mul_le_mul_right (c j) (hb_le j hj)
    have h1 : a * M ≤ a * Δ := by
      calc a * M = ∑ j ∈ N, b j * c j := hM_mul
        _ ≤ Δ * ∑ j ∈ N, c j := hbound
        _ ≤ Δ * a := Nat.mul_le_mul_left Δ hc_le_a
        _ = a * Δ := Nat.mul_comm Δ a
    exact Nat.le_of_mul_le_mul_left h1 ha_pos
  have hj0_not_N : j₀ ∉ N := by
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  let w : Fin n → ℤ := fun j => if j = j₀ then (M : ℤ) else (c j : ℤ)
  have hw_ker : ∑ j, (A 0 j : ℝ) * (w j : ℝ) = 0 := by
    have hsum1 : (∑ j, (A 0 j : ℝ) * (w j : ℝ)) =
        (A 0 j₀ : ℝ) * (M : ℝ) + ∑ j ∈ N, (A 0 j : ℝ) * (c j : ℝ) := by
      have hsupp : ∀ j : Fin n, j ∉ insert j₀ N → (A 0 j : ℝ) * (w j : ℝ) = 0 := by
        intro j hj
        rw [Finset.mem_insert, not_or] at hj
        simp [w, hj.1, hc0 j hj.2]
      rw [← Finset.sum_subset (Finset.subset_univ (insert j₀ N)) (fun j _ hj => hsupp j hj)]
      rw [Finset.sum_insert hj0_not_N]
      congr 1
      · simp [w]
      · apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ j₀ := fun h => hj0_not_N (h ▸ hj)
        simp [w, hne]
    rw [hsum1]
    have hN_sum : (∑ j ∈ N, (A 0 j : ℝ) * (c j : ℝ)) = -(∑ j ∈ N, (b j : ℝ) * (c j : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hb_eq j hj]; ring
    rw [hN_sum]
    have haR : (A 0 j₀ : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq.symm
    have hM_mulR : (a : ℝ) * (M : ℝ) = ∑ j ∈ N, (b j : ℝ) * (c j : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_sum] using congrArg (Nat.cast : ℕ → ℝ) hM_mul
    rw [haR, hM_mulR, add_neg_cancel]
  have hw_box : ∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉ := by
    intro j
    dsimp [w]
    split_ifs with h
    · subst h
      constructor
      · exact Int.natCast_nonneg M
      · exact (Int.ofNat_le.mpr hM_le_Δ).trans hceil_j0
    · constructor
      · exact Int.natCast_nonneg (c j)
      · have hto : (⌈y j⌉.toNat : ℤ) = ⌈y j⌉ := Int.toNat_of_nonneg (Int.ceil_nonneg (hy0 j))
        rw [← hto]
        exact Int.ofNat_le.mpr (hcle j)
  have hw0 := hiso w hw_ker hw_box
  have hMj0 : w j₀ = (M : ℤ) := by simp [w]
  rw [hw0] at hMj0
  simp at hMj0
  omega

private lemma bound_m1 {n : ℕ} (A : Matrix (Fin 1) (Fin n) ℤ) (Δ : ℕ) (hΔ : 2 ≤ Δ)
    (hb : ∀ e, |minor A e| ≤ Δ)
    (y : Fin n → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (hiso : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0)
    (j₀ : Fin n) : y j₀ ≤ (Δ : ℝ) - 1 := by
  have hb_entry : ∀ j : Fin n, |A 0 j| ≤ Δ := by
    intro j
    have h := hb (fun _ => j)
    simpa [minor, Matrix.det_fin_one] using h
  rcases lt_trichotomy (A 0 j₀) 0 with hneg | hzero | hpos
  · let A' : Matrix (Fin 1) (Fin n) ℤ := -A
    have hb' : ∀ j, |A' 0 j| ≤ Δ := by
      intro j; simp only [A', Matrix.neg_apply, abs_neg]; exact hb_entry j
    have hy' : ∑ j, (A' 0 j : ℝ) * y j = 0 := by
      have h : (∑ j, (A' 0 j : ℝ) * y j) = -(∑ j, (A 0 j : ℝ) * y j) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _; simp [A']
      rw [h, hy 0, neg_zero]
    have hiso' : ∀ w : Fin n → ℤ, (∑ j, (A' 0 j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈y j⌉) → w = 0 := by
      intro w hw hbox
      apply hiso w
      · intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have h : (∑ j, (A' 0 j : ℝ) * (w j : ℝ)) = -(∑ j, (A 0 j : ℝ) * (w j : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro j _; simp [A']
        linarith
      · exact hbox
    exact bound_m1_pos A' Δ hΔ hb' y hy0 hy' hiso' j₀ (by simp [A']; omega)
  · by_contra hlt
    push Not at hlt
    have h1lt : (1 : ℝ) < y j₀ := by
      have hΔr : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      linarith
    have h1le : (1 : ℤ) ≤ ⌈y j₀⌉ := by
      have : (1 : ℤ) < ⌈y j₀⌉ := Int.lt_ceil.mpr (by exact_mod_cast h1lt)
      omega
    let w : Fin n → ℤ := Pi.single j₀ 1
    have hw0 : w = 0 := by
      apply hiso w
      · intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hsum : (∑ j, (A 0 j : ℝ) * (w j : ℝ)) = (A 0 j₀ : ℝ) * 1 := by
          rw [Finset.sum_eq_single j₀]
          · simp [w]
          · intro j _ hne; simp [w, Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ j₀)).elim
        rw [hsum, hzero]; simp
      · intro j
        by_cases h : j = j₀
        · subst h; simp [w, h1le]
        · simp only [w, Pi.single_eq_of_ne h, le_refl, true_and]
          exact Int.ceil_nonneg (hy0 j)
    have h1 : w j₀ = 1 := by simp [w]
    rw [hw0] at h1
    simp at h1
  · exact bound_m1_pos A Δ hΔ hb_entry y hy0 (hy 0)
      (fun w hw => hiso w (fun i => by rw [Subsingleton.elim i 0]; exact hw)) j₀ hpos

/-! ### Part 3: Polytope vertex, nonbasic integrality, and Cramer denominator reduction -/

private lemma exists_min_nat {α : Type*} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have ex : ∃ k : ℕ, ∃ x, P x ∧ f x = k := by
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨y, hy, rfl⟩

private lemma exists_vertex_maximizer {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (y : Fin n → ℝ) (hy0 : ∀ j, 0 ≤ y j)
    (hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0)
    (j₀ : Fin n) :
    ∃ v : Fin n → ℝ,
      y j₀ ≤ v j₀ ∧
      (∀ j, 0 ≤ v j ∧ v j ≤ (⌈y j⌉ : ℝ)) ∧
      (∀ i, ∑ j, (A i j : ℝ) * v j = 0) ∧
      (∀ d : Fin n → ℝ,
        (∀ i, ∑ j, (A i j : ℝ) * d j = 0) →
        (∀ j, ¬ (0 < v j ∧ v j < (⌈y j⌉ : ℝ)) → d j = 0) →
        d = 0) := by
  classical
  let a : Fin n → ℤ := fun j => ⌈y j⌉
  let Q : Set (Fin n → ℝ) :=
    { u | (∀ i, ∑ j, (A i j : ℝ) * u j = 0) ∧ ∀ j, 0 ≤ u j ∧ u j ≤ (a j : ℝ) }
  have hyQ : y ∈ Q := ⟨hy, fun j => ⟨hy0 j, Int.le_ceil (y j)⟩⟩
  have hQ_compact : IsCompact Q := by
    let B : Set (Fin n → ℝ) := Set.univ.pi (fun j => Set.Icc (0 : ℝ) (a j : ℝ))
    let K : Set (Fin n → ℝ) := ⋂ i : Fin m, { u : Fin n → ℝ | ∑ j, (A i j : ℝ) * u j = 0 }
    have hB : IsCompact B := isCompact_univ_pi (fun j => isCompact_Icc)
    have hK : IsClosed K := by
      apply isClosed_iInter
      intro i
      exact isClosed_eq
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
        continuous_const
    have hQeq : Q = K ∩ B := by
      ext u
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Set.mem_iInter.mpr h1, fun j _ => h2 j⟩
      · rintro ⟨h1, h2⟩
        dsimp [K] at h1
        exact ⟨fun i => Set.mem_iInter.mp h1 i, fun j => h2 j (Set.mem_univ j)⟩
    rw [hQeq]
    exact hB.inter_left hK
  obtain ⟨v₀, hv₀Q, hv₀max⟩ :=
    hQ_compact.exists_isMaxOn ⟨y, hyQ⟩ (continuous_apply j₀).continuousOn
  let M : ℝ := v₀ j₀
  let freeSet : (Fin n → ℝ) → Finset (Fin n) :=
    fun u => Finset.univ.filter (fun j => 0 < u j ∧ u j < (a j : ℝ))
  obtain ⟨v, ⟨hvQ, hvM⟩, hvmin⟩ :=
    exists_min_nat (fun u => u ∈ Q ∧ u j₀ = M) (fun u => (freeSet u).card) ⟨v₀, hv₀Q, rfl⟩
  have hyv : y j₀ ≤ v j₀ := by
    rw [hvM]
    exact hv₀max hyQ
  refine ⟨v, hyv, hvQ.2, hvQ.1, ?_⟩
  intro d hd_ker hd_supp
  by_contra hd_ne
  -- Step 1: d j₀ must be 0, else moving slightly along ±d increases u j₀ on Q.
  have hdj0 : d j₀ = 0 := by
    by_contra hne0
    let d' : Fin n → ℝ := if d j₀ < 0 then -d else d
    have hd'_pos : 0 < d' j₀ := by
      dsimp [d']; split_ifs with h
      · simp; linarith
      · exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne0)
    have hd'_ker : ∀ i, ∑ j, (A i j : ℝ) * d' j = 0 := by
      intro i; dsimp [d']; split_ifs
      · simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hd_ker i, neg_zero]
      · exact hd_ker i
    have hd'_supp : ∀ j, j ∉ freeSet v → d' j = 0 := by
      intro j hj
      have hnot : ¬ (0 < v j ∧ v j < (a j : ℝ)) := by
        simpa [freeSet] using hj
      dsimp [d']; split_ifs
      · simp [hd_supp j hnot]
      · exact hd_supp j hnot
    have hS_ne : (freeSet v).Nonempty := by
      refine ⟨j₀, ?_⟩
      by_contra hnot
      exact hd'_pos.ne' (hd'_supp j₀ hnot)
    let r : Fin n → ℝ := fun j => min (v j) ((a j : ℝ) - v j) / (|d' j| + 1)
    have hr_pos : ∀ j ∈ freeSet v, 0 < r j := by
      intro j hj
      have hfree : 0 < v j ∧ v j < (a j : ℝ) := (Finset.mem_filter.mp hj).2
      exact div_pos (lt_min hfree.1 (sub_pos.mpr hfree.2)) (by positivity)
    obtain ⟨k, hkS, hkmin⟩ := Finset.exists_min_image (freeSet v) r hS_ne
    let t : ℝ := r k
    have ht_pos : 0 < t := hr_pos k hkS
    let u : Fin n → ℝ := fun j => v j + t * d' j
    have huQ : u ∈ Q := by
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hsum : (∑ j, (A i j : ℝ) * u j) =
            (∑ j, (A i j : ℝ) * v j) + t * (∑ j, (A i j : ℝ) * d' j) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro j _; dsimp [u]; ring
        rw [hsum, hvQ.1 i, hd'_ker i, mul_zero, add_zero]
      · by_cases hj : j ∈ freeSet v
        · have hle : t ≤ r j := hkmin j hj
          have h1 : t * (|d' j| + 1) ≤ min (v j) ((a j : ℝ) - v j) :=
            (le_div_iff₀ (by positivity : 0 < |d' j| + 1)).mp hle
          have h2 : t * |d' j| ≤ min (v j) ((a j : ℝ) - v j) := by nlinarith
          have h3 : -|d' j| ≤ d' j := by linarith [neg_le_abs (d' j)]
          have h4 : d' j ≤ |d' j| := le_abs_self (d' j)
          have h5 : min (v j) ((a j : ℝ) - v j) ≤ v j := min_le_left _ _
          have h6 : min (v j) ((a j : ℝ) - v j) ≤ (a j : ℝ) - v j := min_le_right _ _
          dsimp [u]
          constructor <;> nlinarith
        · simp [u, hd'_supp j hj, hvQ.2 j]
    have hmax : u j₀ ≤ M := hv₀max huQ
    have hgt : M < u j₀ := by
      dsimp [u]; rw [← hvM]; linarith [mul_pos ht_pos hd'_pos]
    linarith
  -- Step 2: Pivot along d (preserving u j₀ = M) until a free coordinate hits 0 or a j.
  let T : Finset (Fin n) := Finset.univ.filter (fun j => d j ≠ 0)
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hd_ne
    funext j
    have hj : j ∉ T := by rw [h]; exact Finset.notMem_empty j
    simpa [T] using hj
  have hT_sub : T ⊆ freeSet v := by
    intro j hj
    have hdne : d j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ j, ?_⟩
    by_contra hnot
    exact hdne (hd_supp j hnot)
  let step : Fin n → ℝ := fun j => if 0 < d j then ((a j : ℝ) - v j) / d j else v j / (-d j)
  have hstep_pos : ∀ j ∈ T, 0 < step j := by
    intro j hj
    have hfree : 0 < v j ∧ v j < (a j : ℝ) := (Finset.mem_filter.mp (hT_sub hj)).2
    have hdne : d j ≠ 0 := (Finset.mem_filter.mp hj).2
    dsimp [step]
    split_ifs with h
    · exact div_pos (sub_pos.mpr hfree.2) h
    · have hneg : d j < 0 := lt_of_le_of_ne (not_lt.mp h) hdne
      exact div_pos hfree.1 (by linarith)
  obtain ⟨jstar, hjstarT, hjstar_min⟩ := Finset.exists_min_image T step hT_ne
  let t : ℝ := step jstar
  have ht_pos : 0 < t := hstep_pos jstar hjstarT
  let v' : Fin n → ℝ := fun j => v j + t * d j
  have hv'Q : v' ∈ Q := by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hsum : (∑ j, (A i j : ℝ) * v' j) =
          (∑ j, (A i j : ℝ) * v j) + t * (∑ j, (A i j : ℝ) * d j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _; dsimp [v']; ring
      rw [hsum, hvQ.1 i, hd_ker i, mul_zero, add_zero]
    · by_cases hj : j ∈ T
      · have hfree : 0 < v j ∧ v j < (a j : ℝ) := (Finset.mem_filter.mp (hT_sub hj)).2
        have hdne : d j ≠ 0 := (Finset.mem_filter.mp hj).2
        have htle : t ≤ step j := hjstar_min j hj
        dsimp [step] at htle
        dsimp [v']
        split_ifs at htle with hpos
        · have h1 : t * d j ≤ (a j : ℝ) - v j := (le_div_iff₀ hpos).mp htle
          constructor <;> nlinarith
        · have hneg : d j < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdne
          have h1 : t * (-d j) ≤ v j := (le_div_iff₀ (by linarith : 0 < -d j)).mp htle
          constructor <;> nlinarith
      · have hd0 : d j = 0 := by simpa [T] using hj
        simp [v', hd0, hvQ.2 j]
  have hv'M : v' j₀ = M := by
    simp [v', hdj0, hvM]
  have hssub : freeSet v' ⊂ freeSet v := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨jstar, hT_sub hjstarT, ?_⟩
      simp only [freeSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt]
      have hdne : d jstar ≠ 0 := (Finset.mem_filter.mp hjstarT).2
      dsimp [v', t, step]
      split_ifs with hpos
      · right
        rw [div_mul_cancel₀ _ hpos.ne']
        linarith
      · left
        have hneg : d jstar < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdne
        have hcalc : v jstar / (-d jstar) * d jstar = -v jstar := by
          have hne : -d jstar ≠ 0 := by linarith
          calc v jstar / (-d jstar) * d jstar
              = -(v jstar / (-d jstar) * (-d jstar)) := by ring
            _ = -v jstar := by rw [div_mul_cancel₀ _ hne]
        rw [hcalc]
        linarith
    · intro j hj
      by_contra hnot
      have hjT : j ∉ T := fun h => hnot (hT_sub h)
      have hd0 : d j = 0 := by simpa [T] using hjT
      have hv'eq : v' j = v j := by simp [v', hd0]
      have hfree' : 0 < v' j ∧ v' j < (a j : ℝ) := (Finset.mem_filter.mp hj).2
      rw [hv'eq] at hfree'
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfree'⟩)
  have hlt_card : (freeSet v').card < (freeSet v).card := Finset.card_lt_card hssub
  have hge_card : (freeSet v).card ≤ (freeSet v').card := hvmin v' ⟨hv'Q, hv'M⟩
  omega

private lemma exists_basis_extension {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (hr : (A.map (Int.cast : ℤ → ℚ)).rank = m)
    (S : Finset (Fin n))
    (hS : ∀ d : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * d j = 0) →
      (∀ j, j ∉ S → d j = 0) → d = 0) :
    ∃ e : Fin m → Fin n,
      minor A e ≠ 0 ∧ ∀ j, (∀ i, e i ≠ j) → j ∉ S := by
  classical
  let col : Fin n → (Fin m → ℝ) := fun j i => (A i j : ℝ)
  -- 1. Columns of A span (Fin m → ℝ) because rank_ℚ(A) = m.
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range col) := by
    let AQ : Matrix (Fin m) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
    have hrangeQ : LinearMap.range AQ.mulVecLin = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [Module.finrank_fin_fun]
      exact hr
    intro u _
    have hbasis : ∀ i : Fin m, (Pi.single i (1 : ℝ) : Fin m → ℝ) ∈ Submodule.span ℝ (Set.range col) := by
      intro i
      have hmem : (Pi.single i (1 : ℚ) : Fin m → ℚ) ∈ LinearMap.range AQ.mulVecLin := by
        rw [hrangeQ]; trivial
      obtain ⟨x, hx⟩ := hmem
      have hcomb : (Pi.single i (1 : ℝ) : Fin m → ℝ) = ∑ j : Fin n, (x j : ℝ) • col j := by
        funext r
        have hxr := congrFun hx r
        simp only [AQ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hxr
        have hxrR : (∑ j : Fin n, (A r j : ℝ) * (x j : ℝ)) =
            (((Pi.single i (1 : ℚ) : Fin m → ℚ) r : ℚ) : ℝ) := by
          have h := congrArg (Rat.cast : ℚ → ℝ) hxr
          simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using h
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
        rw [show (∑ j : Fin n, (x j : ℝ) * (A r j : ℝ)) =
              ∑ j : Fin n, (A r j : ℝ) * (x j : ℝ) by
            apply Finset.sum_congr rfl; intro j _; ring]
        rw [hxrR]
        by_cases hri : r = i
        · subst hri; simp
        · simp [Pi.single_eq_of_ne hri]
      rw [hcomb]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hu : u = ∑ i : Fin m, u i • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
      funext r
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hu]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis i)
  -- 2. The columns indexed by S are linearly independent on S.
  have hliS : LinearIndepOn ℝ col (S : Set (Fin n)) := by
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro g hg
    let d : Fin n → ℝ := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
    have hd_ker : ∀ i, ∑ j, (A i j : ℝ) * d j = 0 := by
      intro i
      have hgi := congrFun hg i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, Pi.zero_apply] at hgi
      have hsum : (∑ j : Fin n, (A i j : ℝ) * d j) = ∑ j : (S : Set (Fin n)), g j * (A i j.1 : ℝ) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · rw [← Finset.sum_attach S (fun j => (A i j : ℝ) * d j)]
          apply Finset.sum_congr
          · ext x; simp
          · intro j _
            have hjS : j.1 ∈ S := j.2
            simp only [d, hjS, ↓reduceDIte]
            exact mul_comm _ _
        · intro j _ hj; simp [d, hj]
      rw [hsum, hgi]
    have hd_supp : ∀ j, j ∉ S → d j = 0 := by intro j hj; simp [d, hj]
    have hd0 := hS d hd_ker hd_supp
    intro j
    have hjS : j.1 ∈ S := j.2
    have h0 := congrFun hd0 j.1
    simpa [d, hjS] using h0
  -- 3. Extend S to a basis index set Bset ⊆ Set.univ using exists_linearIndepOn_extension.
  obtain ⟨Bset, _, hSsub, hBspan_img, hBli⟩ :=
    exists_linearIndepOn_extension hliS (Set.subset_univ (S : Set (Fin n)))
  have hBspan_top : ⊤ ≤ Submodule.span ℝ (Set.range (fun j : Bset => col j.1)) := by
    have hrange_eq : Set.range (fun j : Bset => col j.1) = col '' Bset := by
      ext x; simp
    rw [hrange_eq]
    have h1 : Submodule.span ℝ (Set.range col) ≤ Submodule.span ℝ (col '' Bset) := by
      rw [← Set.image_univ]
      exact Submodule.span_le.mpr hBspan_img
    exact hspan.trans h1
  let b : Module.Basis Bset ℝ (Fin m → ℝ) := Module.Basis.mk hBli.linearIndependent hBspan_top
  have hBcard : Fintype.card Bset = m := by
    have hfinrank := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at hfinrank
    exact hfinrank.symm
  let eB : Fin m ≃ Bset := (Fintype.equivFinOfCardEq hBcard).symm
  let e : Fin m → Fin n := fun i => (eB i).1
  refine ⟨e, ?_, ?_⟩
  · -- Columns of (A.submatrix id e) over ℝ are the basis b ∘ eB, so it is a unit and det ≠ 0.
    let M : Matrix (Fin m) (Fin m) ℝ := (A.submatrix id e).map (Int.cast : ℤ → ℝ)
    have hli_cols : LinearIndependent ℝ M.col := by
      have hEq : M.col = fun k => b (eB k) := by
        funext k i
        have hb_app : b (eB k) = col (eB k).1 :=
          Module.Basis.mk_apply hBli.linearIndependent hBspan_top (eB k)
        rw [hb_app]
        rfl
      rw [hEq]
      exact b.linearIndependent.comp eB eB.injective
    have hMunit : IsUnit M := Matrix.linearIndependent_cols_iff_isUnit.mp hli_cols
    have hdetR : M.det ≠ 0 := (M.isUnit_iff_isUnit_det.mp hMunit).ne_zero
    intro hdetZ
    apply hdetR
    have hmap : ((minor A e : ℤ) : ℝ) = M.det := by
      unfold minor
      simpa [M] using RingHom.map_det (Int.castRingHom ℝ) (A.submatrix id e)
    rw [← hmap, hdetZ, Int.cast_zero]
  · intro j hnot_range hjS
    have hjB : j ∈ Bset := hSsub hjS
    let i : Fin m := eB.symm ⟨j, hjB⟩
    have hei : e i = j := by
      dsimp [e, i]
      rw [eB.apply_symm_apply]
    exact hnot_range i hei

private lemma cramer_denominator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (e : Fin m → Fin n) (hdet : minor A e ≠ 0)
    (v : Fin n → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (hnonbasic : ∀ j, (∀ i, e i ≠ j) → ∃ k : ℕ, v j = (k : ℝ)) :
    ∀ j, ∃ k : ℕ, (|minor A e| : ℝ) * v j = (k : ℝ) := by
  classical
  have hinj : Function.Injective e := by
    intro i₁ i₂ heq
    by_contra hne
    apply hdet
    unfold minor
    exact Matrix.det_zero_of_column_eq hne (fun r => by simp [heq])
  intro j
  by_cases hj : ∃ r : Fin m, e r = j
  · obtain ⟨r, rfl⟩ := hj
    let E : Finset (Fin n) := Finset.univ.image e
    let B : Matrix (Fin m) (Fin m) ℤ := A.submatrix id e
    have hBdet : B.det = minor A e := rfl
    let c : Fin n → ℕ := fun l =>
      if hl : ∀ i, e i ≠ l then Classical.choose (hnonbasic l hl) else 0
    have hc_eq : ∀ l ∈ Eᶜ, v l = (c l : ℝ) := by
      intro l hl
      have hnot : ∀ i, e i ≠ l := by
        intro i hi
        exact (Finset.mem_compl.mp hl) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      simp only [c, dif_pos hnot]
      exact Classical.choose_spec (hnonbasic l hnot)
    let rhs : Fin m → ℤ := fun i => -(∑ l ∈ Eᶜ, A i l * (c l : ℤ))
    have hmul : (B.map (Int.cast : ℤ → ℝ)).mulVec (fun s => v (e s)) =
        fun i => (rhs i : ℝ) := by
      funext i
      have hsplit := hv i
      rw [← Finset.sum_add_sum_compl E] at hsplit
      have hE : (∑ l ∈ E, (A i l : ℝ) * v l) = ∑ s : Fin m, (B i s : ℝ) * v (e s) := by
        rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
        rfl
      have hEc : (∑ l ∈ Eᶜ, (A i l : ℝ) * v l) = ∑ l ∈ Eᶜ, (A i l : ℝ) * (c l : ℝ) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [hc_eq l hl]
      rw [hE, hEc] at hsplit
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, rhs, Int.cast_neg, Int.cast_sum,
        Int.cast_mul, Int.cast_natCast]
      linarith
    have hadj : (B.adjugate * B).map (Int.cast : ℤ → ℝ) =
        ((B.det : ℤ) : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rw [Matrix.adjugate_mul]
      ext i k
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases hik : i = k <;> simp [hik]
    have hmap_mul : (B.adjugate * B).map (Int.cast : ℤ → ℝ) =
        B.adjugate.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
      ext i k
      simp [Matrix.mul_apply]
    have hvec : ((B.det : ℤ) : ℝ) • (fun s => v (e s)) =
        fun s => ((B.adjugate.mulVec rhs) s : ℝ) := by
      have h1 : (B.adjugate.map (Int.cast : ℤ → ℝ)).mulVec
          ((B.map (Int.cast : ℤ → ℝ)).mulVec (fun s => v (e s))) =
          (B.adjugate.map (Int.cast : ℤ → ℝ)).mulVec (fun i => (rhs i : ℝ)) := by
        rw [hmul]
      rw [Matrix.mulVec_mulVec, ← hmap_mul, hadj, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
      rw [h1]
      funext s
      simp [Matrix.mulVec, dotProduct]
    have hr := congrFun hvec r
    simp only [Pi.smul_apply, smul_eq_mul] at hr
    refine ⟨((B.adjugate.mulVec rhs) r).natAbs, ?_⟩
    have hmul_abs : (|minor A e| : ℝ) * v (e r) = |((B.det : ℤ) : ℝ) * v (e r)| := by
      rw [abs_mul, abs_of_nonneg (hv0 (e r)), hBdet]
    rw [hmul_abs, hr, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  · push Not at hj
    obtain ⟨k, hk⟩ := hnonbasic j hj
    refine ⟨(|minor A e|).toNat * k, ?_⟩
    have hto : ((|minor A e|).toNat : ℤ) = |minor A e| := Int.toNat_of_nonneg (abs_nonneg _)
    have htoR : ((|minor A e|).toNat : ℝ) = (|minor A e| : ℝ) := by exact_mod_cast hto
    rw [hk, Nat.cast_mul, htoR]

theorem main : H1 → H2 → H3 → OMA.R_g_ip_proximity_delta_minus_1_R1.H2 := by
  intro h1 h2 h3 m n A Δ hnm hΔ hr hg hb y hy hiso j₀
  obtain ⟨A', y', hr', hg', hb', hy'0, hy'abs, hy'ker, hy'iso⟩ :=
    normalize_nonneg A Δ hr hg hb y hy hiso
  rw [← hy'abs j₀]
  rcases m with _ | _ | m
  · exact bound_m0 A' Δ hΔ y' hy'0 hy'iso j₀
  · exact bound_m1 A' Δ hΔ hb' y' hy'0 hy'ker hy'iso j₀
  · obtain ⟨v, hyv, hvbox, hvker, hvfree⟩ := exists_vertex_maximizer A' y' hy'0 hy'ker j₀
    let S : Finset (Fin n) := Finset.univ.filter (fun j => 0 < v j ∧ v j < (⌈y' j⌉ : ℝ))
    have hS : ∀ d : Fin n → ℝ, (∀ i, ∑ j, (A' i j : ℝ) * d j = 0) →
        (∀ j, j ∉ S → d j = 0) → d = 0 := by
      intro d hd hdsupp
      apply hvfree d hd
      intro j hj
      exact hdsupp j (by simpa [S] using hj)
    obtain ⟨e, hdet, heS⟩ := exists_basis_extension A' hr' S hS
    have hv0 : ∀ j, 0 ≤ v j := fun j => (hvbox j).1
    have hnonbasic : ∀ j, (∀ i, e i ≠ j) → ∃ k : ℕ, v j = (k : ℝ) := by
      intro j hnot
      have hjnotS : j ∉ S := heS j hnot
      have hnot_free : ¬ (0 < v j ∧ v j < (⌈y' j⌉ : ℝ)) := by simpa [S] using hjnotS
      have hlo := (hvbox j).1
      have hhi := (hvbox j).2
      by_cases h0 : v j = 0
      · exact ⟨0, by simp [h0]⟩
      · have hpos : 0 < v j := lt_of_le_of_ne hlo (Ne.symm h0)
        have heq : v j = (⌈y' j⌉ : ℝ) := by
          have : ¬ (v j < (⌈y' j⌉ : ℝ)) := fun hlt => hnot_free ⟨hpos, hlt⟩
          linarith
        refine ⟨⌈y' j⌉.toNat, ?_⟩
        rw [heq]
        exact_mod_cast (Int.toNat_of_nonneg (Int.ceil_nonneg (hy'0 j))).symm
    have hdenom := cramer_denominator A' e hdet v hv0 hvker hnonbasic
    have hviso : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A' i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, 0 ≤ w j ∧ w j ≤ ⌈v j⌉) → w = 0 := by
      intro w hw hbox
      apply hy'iso w hw
      intro j
      exact ⟨(hbox j).1, (hbox j).2.trans (Int.ceil_le.mpr (hvbox j).2)⟩
    have hvle : v j₀ ≤ (Δ : ℝ) - 1 := by
      by_cases hdet1 : |minor A' e| < 2
      · have hdet_eq1 : |minor A' e| = 1 := by
          have hpos : 0 < |minor A' e| := abs_pos.mpr hdet
          omega
        have hint : ∀ j, ∃ k : ℕ, v j = (k : ℝ) := by
          intro j
          obtain ⟨k, hk⟩ := hdenom j
          rw [← Int.cast_abs, hdet_eq1] at hk
          exact ⟨k, by simpa using hk⟩
        let w : Fin n → ℤ := fun j => ((Classical.choose (hint j) : ℕ) : ℤ)
        have hw_eq : ∀ j, (w j : ℝ) = v j := by
          intro j
          simpa [w] using (Classical.choose_spec (hint j)).symm
        have hw0 : w = 0 := by
          apply hviso w
          · intro i
            simpa [hw_eq] using hvker i
          · intro j
            refine ⟨Int.natCast_nonneg _, ?_⟩
            simp [← hw_eq j]
        have hvj0 : v j₀ = 0 := by
          rw [← hw_eq j₀, hw0]; simp
        rw [hvj0]
        have hΔr : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
        linarith
      · have hdet2 : 2 ≤ |minor A' e| := not_lt.mp hdet1
        rcases m with _ | m'
        · exact h1 n A' Δ e (by omega) hΔ hr' hg' hb' hdet2 v hv0 hvker hnonbasic hdenom hviso j₀
        · by_cases hΔ2 : Δ = 2
          · subst hΔ2
            have hdet_eq2 : |minor A' e| = 2 := by
              have hle2 : |minor A' e| ≤ 2 := by simpa using hb' e
              omega
            have hdenom2 : ∀ j, ∃ k : ℕ, (2 : ℝ) * v j = (k : ℝ) := by
              intro j
              obtain ⟨k, hk⟩ := hdenom j
              rw [← Int.cast_abs, hdet_eq2] at hk
              exact ⟨k, by simpa using hk⟩
            have hle1 := h2 (m' + 3) n A' e (by omega) (by omega) hr' hg'
              (fun f => by simpa using hb' f) hdet_eq2 v hv0 hvker hnonbasic hdenom2 hviso j₀
            push_cast
            linarith
          · exact h3 (m' + 3) n A' Δ e (by omega) (by omega) (by omega)
              hr' hg' hb' hdet2 v hv0 hvker hnonbasic hdenom hviso j₀
    exact hyv.trans hvle

end OMA.R_g_ip_proximity_delta_minus_1_R1_H2_R1
