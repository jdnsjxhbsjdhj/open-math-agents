import OMAStatements.S_g_ip_proximity_delta_minus_1

-- Credit: @Qwert-ly
-- Kuhlmann–Xu motivate the minimality argument. See also @brownjasonlee on covering rows.
-- Work in the kernel lattice directly. Its dimension is n - m by full row rank.
-- Reflecting negative coordinates gives the box from zero to the rounded heights.

namespace OMA.R_g_ip_proximity_delta_minus_1_R1

def H1 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ),
    n - m ≤ 2 → 2 ≤ Δ →
    (A.map (Int.cast : ℤ → ℚ)).rank = m →
    Finset.univ.gcd (OMA.S_g_ip_proximity_delta_minus_1.minor A) = 1 →
    (∀ e, |OMA.S_g_ip_proximity_delta_minus_1.minor A e| ≤ Δ) →
    ∀ y : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * y j = 0) →
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0) →
      ∀ j, |y j| ≤ (Δ : ℝ) - 1

def H2 : Prop :=
  ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ),
    3 ≤ n - m → 2 ≤ Δ →
    (A.map (Int.cast : ℤ → ℚ)).rank = m →
    Finset.univ.gcd (OMA.S_g_ip_proximity_delta_minus_1.minor A) = 1 →
    (∀ e, |OMA.S_g_ip_proximity_delta_minus_1.minor A e| ≤ Δ) →
    ∀ y : Fin n → ℝ, (∀ i, ∑ j, (A i j : ℝ) * y j = 0) →
      (∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
        (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0) →
      ∀ j, |y j| ≤ (Δ : ℝ) - 1

open OMA.S_g_ip_proximity_delta_minus_1

lemma least_weight {α : Type} (P : α → Prop) (f : α → ℕ) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  classical
  have ex : ∃ k : ℕ, ∃ x, P x ∧ f x = k := by
    obtain ⟨x, hx⟩ := h
    exact ⟨f x, x, hx, rfl⟩
  obtain ⟨x, hx, he⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [he]
  exact Nat.find_min' ex ⟨y, hy, rfl⟩

lemma shift_sum {n : ℕ} (a x v : Fin n → ℝ) (t : ℝ) :
    (∑ j, a j * (x j + t * v j)) =
      (∑ j, a j * x j) + t * ∑ j, a j * v j := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

-- A single radius works for both signs on every positive coordinate.
lemma small_radius {n : ℕ} (x v : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ t : ℝ, 0 < t ∧ ∀ j, x j ≠ 0 → t * |v j| ≤ x j := by
  let r : Fin n → ℝ := fun j => if x j = 0 then 1 else x j / (|v j| + 1)
  have hr : ∀ j, 0 < r j := by
    intro j
    dsimp [r]
    split
    · exact zero_lt_one
    · rename_i h
      exact div_pos (lt_of_le_of_ne (hx j) (Ne.symm h)) (by positivity)
  by_cases hs : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r hs
    refine ⟨r i, hr i, fun j hj => ?_⟩
    have h := hi j (Finset.mem_univ j)
    rw [show r j = x j / (|v j| + 1) from if_neg hj] at h
    have hu := (le_div_iff₀ (by positivity : 0 < |v j| + 1)).mp h
    rw [mul_add, mul_one] at hu
    exact (le_add_of_nonneg_right (hr i).le).trans hu
  · exact ⟨1, zero_lt_one, fun j _ => (hs ⟨j, Finset.mem_univ j⟩).elim⟩

lemma feasible_shift {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x v : Fin n → ℝ} (hx : x ∈ feasible A b)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (t : ℝ) (hn : ∀ j, 0 ≤ x j + t * v j) :
    (fun j => x j + t * v j) ∈ feasible A b := by
  refine ⟨fun i => ?_, hn⟩
  rw [shift_sum (fun j => (A i j : ℝ)) x v t, hv i, hx.1 i, mul_zero, add_zero]

-- A kernel direction pointing inward at every zero has nonpositive gain.
-- If it vanishes at all zeros, both signs are feasible and extremality kills it.
lemma vertex_direction {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {x c v : Fin n → ℝ} (hx : x ∈ Set.extremePoints ℝ (feasible A b))
    (ho : ∀ y ∈ feasible A b, obj c y ≤ obj c x)
    (hv : ∀ i, ∑ j, (A i j : ℝ) * v j = 0)
    (hz : ∀ j, x j = 0 → 0 ≤ v j) :
    obj c v ≤ 0 ∧ ((∀ j, x j = 0 → v j = 0) → v = 0) := by
  have xf : x ∈ feasible A b := hx.1
  obtain ⟨t, ht, small⟩ := small_radius x v xf.2
  have plus : (fun j => x j + t * v j) ∈ feasible A b := by
    apply feasible_shift xf hv t
    intro j
    by_cases h : x j = 0
    · rw [h, zero_add]
      exact mul_nonneg ht.le (hz j h)
    · have hneg := mul_le_mul_of_nonneg_left (neg_le_abs (v j)) ht.le
      rw [mul_neg] at hneg
      linarith only [small j h, hneg]
  constructor
  · have hp := ho _ plus
    unfold obj at hp ⊢
    rw [shift_sum c x v t] at hp
    by_contra! h
    exact (not_lt_of_ge hp) (lt_add_of_pos_right _ (mul_pos ht h))
  · intro vanish
    have minus : (fun j => x j + (-t) * v j) ∈ feasible A b := by
      apply feasible_shift xf hv (-t)
      intro j
      by_cases h : x j = 0
      · simp [h, vanish j h]
      · have hpos := mul_le_mul_of_nonneg_left (le_abs_self (v j)) ht.le
        rw [neg_mul]
        linarith only [small j h, hpos]
    have he : (fun j => x j + t * v j) = x := by
      apply hx.2 plus minus
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    funext j
    have h : x j + t * v j = x j := congrFun he j
    exact (mul_eq_zero.mp (show t * v j = 0 by linarith only [h])).resolve_left ht.ne'

-- The upper rounded endpoint is bounded by the integer coordinate itself.
lemma box_bounds {x : ℝ} {z w : ℤ} (hx : 0 ≤ x) (hz : 0 ≤ (z : ℝ))
    (hw : ⌊min 0 ((z : ℝ) - x)⌋ ≤ w ∧ w ≤ ⌈max 0 ((z : ℝ) - x)⌉) :
    w ≤ z ∧ (x = 0 → 0 ≤ w) := by
  constructor
  · exact hw.2.trans (Int.ceil_le.mpr (max_le hz (sub_le_self _ hx)))
  · intro h
    refine le_trans ?_ hw.1
    apply Int.le_floor.mpr
    rw [h, sub_zero, Int.cast_zero]
    exact le_min le_rfl hz

lemma delete_optimal {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    {c : Fin n → ℝ} {z w : Fin n → ℤ}
    (hz : (fun j => (z j : ℝ)) ∈ feasible A b)
    (ho : ∀ u : Fin n → ℤ, (fun j => (u j : ℝ)) ∈ feasible A b →
      obj c (fun j => (u j : ℝ)) ≤ obj c (fun j => (z j : ℝ)))
    (hw : ∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0)
    (hle : ∀ j, w j ≤ z j) (hc : obj c (fun j => (w j : ℝ)) ≤ 0) :
    (fun j => ((z j - w j : ℤ) : ℝ)) ∈ feasible A b ∧
      ∀ u : Fin n → ℤ, (fun j => (u j : ℝ)) ∈ feasible A b →
        obj c (fun j => (u j : ℝ)) ≤ obj c (fun j => ((z j - w j : ℤ) : ℝ)) := by
  constructor
  · constructor
    · intro i
      simp only [Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [hw i, sub_zero]
      exact hz.1 i
    · intro j
      have hn : 0 ≤ z j - w j := sub_nonneg.mpr (hle j)
      show (0 : ℝ) ≤ ((z j - w j : ℤ) : ℝ)
      exact_mod_cast hn
  · intro u hu
    refine (ho u hu).trans ?_
    simp only [obj, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]
    exact (le_sub_self_iff _).mpr hc

-- Measure mass only on a designated set of coordinates.
lemma mass_rigid {n : ℕ} (S : Finset (Fin n)) (z w : Fin n → ℤ)
    (hle : ∀ j, w j ≤ z j) (hn : ∀ j ∈ S, 0 ≤ w j)
    (hmin : (∑ j ∈ S, (z j).toNat) ≤ ∑ j ∈ S, (z j - w j).toNat) :
    ∀ j ∈ S, w j = 0 := by
  intro j hj
  by_contra hne
  apply (not_lt_of_ge hmin)
  apply Finset.sum_lt_sum
  · intro i hi
    have := hn i hi
    omega
  · refine ⟨j, hj, ?_⟩
    have h₁ := hn j hj
    have h₂ := hle j
    omega

theorem main : H1 → H2 → type_of% @OMA.S_g_ip_proximity_delta_minus_1.main := by
  classical
  intro low high m n A Δ _hm hΔ hr hg hb _attain b c xs hx ho hex
  let S : Finset (Fin n) := Finset.univ.filter (fun j => xs j = 0)
  let mass : (Fin n → ℤ) → ℕ := fun z => ∑ j ∈ S, (z j).toNat
  obtain ⟨z, hz, hmin⟩ := least_weight _ mass hex
  refine ⟨z, hz.1, hz.2, ?_⟩
  let y : Fin n → ℝ := fun j => (z j : ℝ) - xs j
  have xf : xs ∈ feasible A b := hx.1
  have hy : ∀ i, ∑ j, (A i j : ℝ) * y j = 0 := by
    intro i
    simp only [y, mul_sub, Finset.sum_sub_distrib]
    rw [hz.1.1 i, xf.1 i, sub_self]
  have isolated : ∀ w : Fin n → ℤ, (∀ i, ∑ j, (A i j : ℝ) * (w j : ℝ) = 0) →
      (∀ j, ⌊min 0 (y j)⌋ ≤ w j ∧ w j ≤ ⌈max 0 (y j)⌉) → w = 0 := by
    intro w hw hbox
    have bounds : ∀ j, w j ≤ z j ∧ (xs j = 0 → 0 ≤ w j) :=
      fun j => box_bounds (xf.2 j) (hz.1.2 j) (hbox j)
    have hle : ∀ j, w j ≤ z j := fun j => (bounds j).1
    have hn : ∀ j, xs j = 0 → 0 ≤ (w j : ℝ) := by
      intro j hj
      exact_mod_cast (bounds j).2 hj
    obtain ⟨hc, rigid⟩ := vertex_direction (v := fun j => (w j : ℝ)) hx ho hw hn
    have hd := delete_optimal (z := z) (w := w) hz.1 hz.2 hw hle hc
    have hmass := hmin (fun j => z j - w j) hd
    have vanish := mass_rigid S z w hle
      (fun j hj => (bounds j).2 (Finset.mem_filter.mp hj).2) hmass
    have hv : (fun j => (w j : ℝ)) = 0 := by
      apply rigid
      intro j hj
      rw [vanish j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), Int.cast_zero]
    funext j
    have hj : (w j : ℝ) = 0 := congrFun hv j
    exact_mod_cast hj
  have near : ∀ j, |y j| ≤ (Δ : ℝ) - 1 := by
    by_cases h : n - m ≤ 2
    · exact low m n A Δ h hΔ hr hg hb y hy isolated
    · exact high m n A Δ (by omega) hΔ hr hg hb y hy isolated
  intro j
  rw [abs_sub_comm]
  exact near j

end OMA.R_g_ip_proximity_delta_minus_1_R1
