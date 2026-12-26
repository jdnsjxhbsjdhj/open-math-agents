import OMAStatements.S_mo_115289

open OMA.S_mo_115289

namespace OMA.P115289

open Real

theorem sin_step (A B t : ℝ) : sin (A + t) * sin (B + t) - sin A * sin B = sin (A + B + t) * sin t := by
  rw [sin_add A t, sin_add B t, sin_add (A + B) t, sin_add A B, cos_add A B]
  linear_combination (sin A * sin B) * (sin_sq_add_cos_sq t)

theorem tele (x t : ℝ) (n : ℕ) :
    ∑ s ∈ Finset.range n, sin ((x + 2 * s + 1) * t) * sin t = sin (n * t) * sin ((x + n) * t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := sin_step (n * t) ((x + n) * t) t
    have e1 : ((n + 1 : ℕ) : ℝ) * t = n * t + t := by push_cast; ring
    have e2 : (x + ((n + 1 : ℕ) : ℝ)) * t = (x + n) * t + t := by push_cast; ring
    have e3 : (x + 2 * n + 1) * t = n * t + (x + n) * t + t := by ring
    rw [e1, e2, e3]
    linear_combination -h

theorem reflect (k m x : ℕ) (t : ℝ) (ht : ((k : ℝ) + 2) * t = m * π) (hx : x ≤ k + 2) :
    sin (((k + 2 - x : ℕ) : ℝ) * t) = -((-1) ^ m * sin (x * t)) := by
  have : ((k + 2 - x : ℕ) : ℝ) * t = m * π - x * t := by
    rw [Nat.cast_sub hx]; push_cast; linear_combination ht
  rw [this, sin_sub, sin_nat_mul_pi, cos_nat_mul_pi]; ring

theorem fusion_le (k i b m : ℕ) (t : ℝ) (ht : ((k : ℝ) + 2) * t = m * π) (hb : b ≤ k) (hib : i ≤ b) :
    ∑ c ∈ Finset.range (k + 1), (if Adm k i b c then sin (((c : ℝ) + 1) * t) else 0) * sin t =
      sin (((i : ℝ) + 1) * t) * sin (((b : ℝ) + 1) * t) := by
  obtain ⟨n, hn⟩ : ∃ n, (i + b ≤ k ∧ n = i + 1) ∨ (k < i + b ∧ n = k + 1 - b) := by
    by_cases h : i + b ≤ k
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨not_le.1 h, rfl⟩⟩
  have h1 : ∑ c ∈ Finset.range (k + 1), (if Adm k i b c then sin (((c : ℝ) + 1) * t) else 0) * sin t =
      ∑ s ∈ Finset.range n, sin ((((b - i : ℕ) : ℝ) + 2 * s + 1) * t) * sin t := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun s => b - i + 2 * s) (fun c => (c - (b - i)) / 2) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      rw [Finset.mem_filter, Finset.mem_range]
      unfold Adm
      omega
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      unfold Adm at hc
      rw [Finset.mem_range]
      omega
    · intro s _
      show (b - i + 2 * s - (b - i)) / 2 = s
      omega
    · intro c hc
      rw [Finset.mem_filter, Finset.mem_range] at hc
      unfold Adm at hc
      show b - i + 2 * ((c - (b - i)) / 2) = c
      omega
    · intro s _
      push_cast
      rfl
  rw [h1, tele]
  rcases hn with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have e : ((b - i : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = b + 1 := by
      rw [Nat.cast_sub hib]; push_cast; ring
    rw [e]; push_cast; ring
  · have e1 : k + 1 - b = k + 2 - (b + 1) := by omega
    have e2 : ((b - i : ℕ) : ℝ) + ((k + 1 - b : ℕ) : ℝ) = ((k + 2 - (i + 1) : ℕ) : ℝ) := by
      rw [← Nat.cast_add]; congr 1; omega
    rw [e2, e1, reflect k m (b + 1) t ht (by omega), reflect k m (i + 1) t ht (by omega)]
    have hs : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
    push_cast
    linear_combination (sin (((i : ℝ) + 1) * t) * sin (((b : ℝ) + 1) * t)) * hs

theorem adm_swap (k a b c : ℕ) : Adm k a b c ↔ Adm k b a c := by unfold Adm; omega

theorem adm_rot (k a b c : ℕ) : Adm k a b c ↔ Adm k c a b := by unfold Adm; omega

theorem fusion (k i b m : ℕ) (t : ℝ) (ht : ((k : ℝ) + 2) * t = m * π) (hi : i ≤ k) (hb : b ≤ k) :
    ∑ c ∈ Finset.range (k + 1), (if Adm k i b c then sin (((c : ℝ) + 1) * t) else 0) * sin t =
      sin (((i : ℝ) + 1) * t) * sin (((b : ℝ) + 1) * t) := by
  rcases le_total i b with h | h
  · exact fusion_le k i b m t ht hb h
  · rw [mul_comm, ← fusion_le k b i m t ht hi h]
    simp_rw [adm_swap k i b]

/-! ### Orthogonality -/

theorem cos_tele (x : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, cos (2 * j * x) * (2 * sin x) = sin (2 * n * x - x) + sin x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have e : 2 * ((n + 1 : ℕ) : ℝ) * x - x = 2 * n * x + x := by push_cast; ring
    rw [e, sin_add, sin_sub]; ring

theorem cos_sum (x : ℝ) (n : ℕ) (h1 : sin (2 * n * x) = 0) (h2 : sin x ≠ 0) :
    ∑ j ∈ Finset.range n, cos (2 * j * x) = (1 - cos (2 * n * x)) / 2 := by
  have h := cos_tele x n
  rw [← Finset.sum_mul, sin_sub, h1] at h
  have h3 : (∑ j ∈ Finset.range n, cos (2 * j * x) - (1 - cos (2 * n * x)) / 2) * (2 * sin x) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · linarith
  · exact absurd h4 (mul_ne_zero two_ne_zero h2)

theorem orth (k : ℕ) (i i' : Fin (k + 1)) :
    ∑ j : Fin (k + 1), sin (π * ((i : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2)) *
      sin (π * ((i' : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2)) = if i = i' then ((k : ℝ) + 2) / 2 else 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hk' : (k : ℝ) + 2 ≠ 0 := hk.ne'
  set x : ℝ := π * (((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ)) / (2 * (k + 2)) with hx
  set y : ℝ := π * (((i : ℕ) : ℝ) + ((i' : ℕ) : ℝ) + 2) / (2 * (k + 2)) with hy
  have hsum : ∑ j : Fin (k + 1), sin (π * ((i : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2)) *
      sin (π * ((i' : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2)) =
      (∑ j ∈ Finset.range (k + 2), cos (2 * j * x) - ∑ j ∈ Finset.range (k + 2), cos (2 * j * y)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_range_succ',
      Fin.sum_univ_eq_sum_range (fun j : ℕ => sin (π * ((i : ℕ) + 1) * ((j : ℝ) + 1) / (k + 2)) *
      sin (π * ((i' : ℕ) + 1) * ((j : ℝ) + 1) / (k + 2))) (k + 1)]
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_self, zero_div, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : 2 * ((j + 1 : ℕ) : ℝ) * x = π * ((i : ℕ) + 1) * ((j : ℝ) + 1) / (k + 2) -
        π * ((i' : ℕ) + 1) * ((j : ℝ) + 1) / (k + 2) := by
      rw [hx]; push_cast; field_simp; ring
    have e2 : 2 * ((j + 1 : ℕ) : ℝ) * y = π * ((i : ℕ) + 1) * ((j : ℝ) + 1) / (k + 2) +
        π * ((i' : ℕ) + 1) * ((j : ℝ) + 1) / (k + 2) := by
      rw [hy]; push_cast; field_simp; ring
    rw [e1, e2, cos_sub, cos_add]; ring
  have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
  have nx : 2 * ((k + 2 : ℕ) : ℝ) * x = ((i : ℕ) : ℝ) * π - ((i' : ℕ) : ℝ) * π := by
    rw [hx, hcast]; field_simp
  have ny : 2 * ((k + 2 : ℕ) : ℝ) * y = (((i : ℕ) + (i' : ℕ) + 2 : ℕ) : ℝ) * π := by
    rw [hy, hcast]; push_cast; field_simp
  have ny' : 2 * ((k + 2 : ℕ) : ℝ) * y = 2 * ((k + 2 : ℕ) : ℝ) * x + (((i' : ℕ) + 1 : ℕ) : ℝ) * (2 * π) := by
    rw [ny, nx]; push_cast; ring
  have hi : ((i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have hi' : ((i' : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 i'.2
  have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hi0' : (0 : ℝ) ≤ ((i' : ℕ) : ℝ) := Nat.cast_nonneg _
  have hπ := pi_pos
  have sy : sin y ≠ 0 := by
    refine (sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
    · rw [hy]; positivity
    · rw [hy, div_lt_iff₀ (by positivity)]
      nlinarith
  have cy := cos_sum y (k + 2) (by rw [ny, sin_nat_mul_pi]) sy
  have ccos : cos (2 * ((k + 2 : ℕ) : ℝ) * y) = cos (2 * ((k + 2 : ℕ) : ℝ) * x) := by
    rw [ny', cos_add_nat_mul_two_pi]
  rw [hsum, cy, ccos]
  by_cases h : i = i'
  · have x0 : x = 0 := by rw [hx, h, sub_self, mul_zero, zero_div]
    rw [if_pos h, x0]
    simp
  · have sx : sin x ≠ 0 := by
      have hne : ((i : ℕ) : ℝ) - ((i' : ℕ) : ℝ) ≠ 0 := by
        intro h0
        exact h (Fin.ext (by exact_mod_cast sub_eq_zero.1 h0))
      have hx0 : x ≠ 0 := by
        rw [hx]; exact div_ne_zero (mul_ne_zero hπ.ne' hne) (by positivity)
      intro h0
      refine hx0 ((sin_eq_zero_iff_of_lt_of_lt ?_ ?_).1 h0)
      · rw [hx, lt_div_iff₀ (by positivity)]; nlinarith
      · rw [hx, div_lt_iff₀ (by positivity)]; nlinarith
    rw [if_neg h, cos_sum x (k + 2) (by rw [nx, sin_sub, sin_nat_mul_pi, sin_nat_mul_pi]; ring) sx]
    ring

/-! ### The diagonalization -/

variable {k : ℕ}

theorem S_symm (i j : Fin (k + 1)) : S k i j = S k j i := by
  unfold S
  congr 2
  ring

theorem S_orth (i i' : Fin (k + 1)) : ∑ j, S k i j * S k i' j = if i = i' then 1 else 0 := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h : ∀ j, S k i j * S k i' j = (2 / ((k : ℝ) + 2)) * (sin (π * ((i : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2)) *
      sin (π * ((i' : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2))) := by
    intro j
    have hs : √(2 / ((k : ℝ) + 2)) * √(2 / ((k : ℝ) + 2)) = 2 / ((k : ℝ) + 2) :=
      mul_self_sqrt (by positivity)
    unfold S
    linear_combination (sin (π * ((i : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2)) *
      sin (π * ((i' : ℕ) + 1) * ((j : ℕ) + 1) / (k + 2))) * hs
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.mul_sum, orth]
  split_ifs
  · field_simp
  · rw [mul_zero]

theorem S_zero_pos (j : Fin (k + 1)) : 0 < S k 0 j := by
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hj : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
  have hj0 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hπ := pi_pos
  unfold S
  refine mul_pos (sqrt_pos.2 (by positivity)) (sin_pos_of_pos_of_lt_pi ?_ ?_)
  · positivity
  · rw [div_lt_iff₀ hk]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
    nlinarith

theorem eigen (i b j : Fin (k + 1)) :
    ∑ c, (N k i b c : ℝ) * S k c j = S k b j * (S k i j / S k 0 j) := by
  have hk : (k : ℝ) + 2 ≠ 0 := by positivity
  have h0 := (S_zero_pos j).ne'
  set t : ℝ := π * ((j : ℕ) + 1) / (k + 2) with ht
  have hS : ∀ c : Fin (k + 1), S k c j = √(2 / ((k : ℝ) + 2)) * sin (((c : ℕ) + 1) * t) := by
    intro c
    unfold S
    congr 2
    rw [ht]; ring
  have hf := fusion k i b ((j : ℕ) + 1) t (by rw [ht]; push_cast; field_simp) (Nat.lt_succ_iff.1 i.2)
    (Nat.lt_succ_iff.1 b.2)
  rw [← Fin.sum_univ_eq_sum_range (fun c : ℕ => (if Adm k i b c then sin (((c : ℝ) + 1) * t) else 0) * sin t)
    (k + 1)] at hf
  rw [mul_div_assoc', eq_div_iff h0, Finset.sum_mul]
  have h00 : S k 0 j = √(2 / ((k : ℝ) + 2)) * sin t := by
    rw [hS]; congr 2; simp
  have : ∀ c : Fin (k + 1), (N k i b c : ℝ) * S k c j * S k 0 j =
      (√(2 / ((k : ℝ) + 2)) * √(2 / ((k : ℝ) + 2))) *
        ((if Adm k i b c then sin (((c : ℕ) + 1) * t) else 0) * sin t) := by
    intro c
    rw [hS c, h00]
    unfold N
    rw [Matrix.of_apply]
    split_ifs
    · push_cast; ring
    · push_cast; ring
  rw [Finset.sum_congr rfl fun c _ => this c, ← Finset.mul_sum, hf, hS b, hS i]
  ring

/-- The matrix with eigenvalues `D` on the columns of the S-matrix. -/
noncomputable def conj (D : Fin (k + 1) → ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun a b => ∑ j, S k a j * D j * S k b j

theorem conj_mul (D E : Fin (k + 1) → ℝ) : conj D * conj E = conj fun j => D j * E j := by
  ext a b
  rw [Matrix.mul_apply]
  unfold conj
  simp only [Matrix.of_apply]
  calc ∑ c, (∑ j, S k a j * D j * S k c j) * ∑ j', S k c j' * E j' * S k b j'
      = ∑ c, ∑ j, ∑ j', (S k a j * D j * (E j' * S k b j')) * (S k j c * S k j' c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [S_symm c j, S_symm c j']; ring
    _ = ∑ j, ∑ j', (S k a j * D j * (E j' * S k b j')) * ∑ c, S k j c * S k j' c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j' _ => by rw [Finset.mul_sum]
    _ = ∑ j, S k a j * (D j * E j) * S k b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · rw [S_orth, if_pos rfl]; ring
        · intro j' _ hj'
          rw [S_orth, if_neg hj'.symm, mul_zero]
        · exact fun h => absurd (Finset.mem_univ j) h

theorem conj_one : conj (fun _ => 1 : Fin (k + 1) → ℝ) = 1 := by
  ext a b
  unfold conj
  rw [Matrix.of_apply, Matrix.one_apply, ← S_orth]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_one]

/-- Matrices of natural numbers as real matrices. -/
noncomputable def re : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ →+* Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  (Nat.castRingHom ℝ).mapMatrix

theorem re_apply (A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℕ) (a b : Fin (k + 1)) : re A a b = (A a b : ℝ) := rfl

theorem re_N (i : Fin (k + 1)) : re (N k i) = conj fun j => S k i j / S k 0 j := by
  ext a b
  rw [re_apply]
  unfold conj
  rw [Matrix.of_apply]
  calc (N k i a b : ℝ) = ∑ c, (N k i a c : ℝ) * ∑ j, S k c j * S k b j := by
        rw [Finset.sum_eq_single b]
        · rw [S_orth, if_pos rfl, mul_one]
        · intro c _ hc
          rw [S_orth, if_neg hc, mul_zero]
        · exact fun h => absurd (Finset.mem_univ b) h
    _ = ∑ j, (∑ c, (N k i a c : ℝ) * S k c j) * S k b j := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [eigen]

theorem re_prod (L : List (Fin (k + 1))) :
    re (L.map (N k)).prod = conj fun j => (L.map fun i => S k i j / S k 0 j).prod := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [map_one, conj_one]
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [map_mul, ih, re_N, conj_mul]

theorem re_handle : re (handle k) = conj fun j => (S k 0 j ^ 2)⁻¹ := by
  unfold handle
  rw [map_sum]
  have : ∀ i : Fin (k + 1), re (N k i * N k i) = conj fun j => S k i j / S k 0 j * (S k i j / S k 0 j) := by
    intro i; rw [map_mul, re_N, conj_mul]
  rw [Finset.sum_congr rfl fun i _ => this i]
  ext a b
  rw [Matrix.sum_apply]
  unfold conj
  simp only [Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  congr 2
  have h1 : ∑ i, S k i j * S k i j = 1 := by
    have := S_orth j j
    rw [if_pos rfl] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => by rw [S_symm i j]
  have h2 : ∀ i, S k i j / S k 0 j * (S k i j / S k 0 j) = (S k i j * S k i j) * (S k 0 j ^ 2)⁻¹ := by
    intro i; rw [div_mul_div_comm, ← sq (S k 0 j), div_eq_mul_inv]
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.sum_mul, h1, one_mul]

theorem re_pow (g : ℕ) : re (handle k ^ g) = conj fun j => ((S k 0 j ^ 2)⁻¹) ^ g := by
  induction g with
  | zero =>
    simp only [pow_zero]
    rw [map_one, conj_one]
  | succ g ih =>
    rw [pow_succ, map_mul, ih, re_handle, conj_mul]
    simp only [pow_succ]

theorem prod_div (s : ℝ) (f : Fin (k + 1) → ℝ) (L : List (Fin (k + 1))) :
    (L.map fun i => f i / s).prod = (L.map f).prod / s ^ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih, div_mul_div_comm, pow_succ' s]

theorem verlinde (g : ℕ) (L : List (Fin (k + 1))) :
    (rank k g L : ℝ) = ∑ j, S k 0 j ^ (2 - 2 * (g : ℤ) - (L.length : ℤ)) * (L.map fun i => S k i j).prod := by
  unfold rank
  rw [← re_apply, map_mul, re_prod, re_pow, conj_mul]
  unfold conj
  rw [Matrix.of_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 := (S_zero_pos j).ne'
  beta_reduce
  rw [prod_div (S k 0 j) (fun i => S k i j) L, zpow_sub₀ h0, zpow_sub₀ h0, zpow_natCast, zpow_mul, zpow_natCast]
  have h2 : S k 0 j ^ (2 : ℤ) = S k 0 j ^ 2 := by norm_cast
  rw [h2, inv_pow]
  field_simp

/-! ### Consequences -/

theorem rank_perm (g : ℕ) (L L' : List (Fin (k + 1))) (h : L.Perm L') : rank k g L = rank k g L' := by
  have : (rank k g L : ℝ) = rank k g L' := by
    rw [verlinde, verlinde, h.length_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [(h.map fun i => S k i j).prod_eq]
  exact_mod_cast this

theorem rank_zero (g : ℕ) (L : List (Fin (k + 1))) : rank k g (0 :: L) = rank k g L := by
  have : (rank k g (0 :: L) : ℝ) = rank k g L := by
    rw [verlinde, verlinde]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 := (S_zero_pos j).ne'
    rw [List.map_cons, List.prod_cons, ← mul_assoc, ← zpow_add_one₀ h0, List.length_cons]
    congr 2
    push_cast; ring
  exact_mod_cast this

theorem S_sq (j : Fin (k + 1)) : ∑ a, S k a j * S k a j = 1 := by
  have := S_orth j j
  rw [if_pos rfl] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => by rw [S_symm i j]

theorem rank_loop (g : ℕ) (L : List (Fin (k + 1))) : rank k (g + 1) L = ∑ a, rank k g (a :: a :: L) := by
  have : (rank k (g + 1) L : ℝ) = ((∑ a, rank k g (a :: a :: L) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    simp_rw [verlinde]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have e : (2 - 2 * ((g + 1 : ℕ) : ℤ) - (L.length : ℤ)) = 2 - 2 * (g : ℤ) - ((L.length + 1 + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, ← Finset.mul_sum]
    congr 1
    have : ∀ a : Fin (k + 1), S k a j * (S k a j * (L.map fun i => S k i j).prod) =
        (S k a j * S k a j) * (L.map fun i => S k i j).prod := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => this a, ← Finset.sum_mul, S_sq, one_mul]
  exact_mod_cast this

theorem rank_split (g h : ℕ) (L M : List (Fin (k + 1))) :
    rank k (g + h) (L ++ M) = ∑ a, rank k g (a :: L) * rank k h (a :: M) := by
  have : (rank k (g + h) (L ++ M) : ℝ) = ((∑ a, rank k g (a :: L) * rank k h (a :: M) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    simp_rw [Nat.cast_mul, verlinde]
    set A : Fin (k + 1) → ℝ := fun j => S k 0 j ^ (2 - 2 * (g : ℤ) - ((L.length + 1 : ℕ) : ℤ)) *
      (L.map fun i => S k i j).prod with hA
    set B : Fin (k + 1) → ℝ := fun j => S k 0 j ^ (2 - 2 * (h : ℤ) - ((M.length + 1 : ℕ) : ℤ)) *
      (M.map fun i => S k i j).prod with hB
    have h1 : ∀ a : Fin (k + 1), (∑ j, S k 0 j ^ (2 - 2 * (g : ℤ) - (((a :: L).length : ℕ) : ℤ)) *
        ((a :: L).map fun i => S k i j).prod) * (∑ j, S k 0 j ^ (2 - 2 * (h : ℤ) - (((a :: M).length : ℕ) : ℤ)) *
        ((a :: M).map fun i => S k i j).prod) = ∑ j, ∑ j', (A j * B j') * (S k j a * S k j' a) := by
      intro a
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      simp only [List.map_cons, List.prod_cons, List.length_cons, hA, hB]
      rw [S_symm a j, S_symm a j']; ring
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single j]
    · rw [← Finset.mul_sum, S_orth, if_pos rfl, mul_one, hA, hB]
      have h0 := (S_zero_pos j).ne'
      simp only [List.map_append, List.prod_append, List.length_append]
      have e : (2 - 2 * ((g + h : ℕ) : ℤ) - ((L.length + M.length : ℕ) : ℤ)) =
          (2 - 2 * (g : ℤ) - ((L.length + 1 : ℕ) : ℤ)) + (2 - 2 * (h : ℤ) - ((M.length + 1 : ℕ) : ℤ)) := by
        push_cast; ring
      rw [e, zpow_add₀ h0]; ring
    · intro j' _ hj'
      rw [← Finset.mul_sum, S_orth, if_neg hj'.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  exact_mod_cast this

theorem three (i j l : Fin (k + 1)) : rank k 0 [i, j, l] = if Adm k i j l then 1 else 0 := by
  have h1 : ∀ b, N k i 0 b = if b = i then 1 else 0 := by
    intro b
    unfold N
    rw [Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    have := i.2; have := b.2
    unfold Adm
    rw [Fin.val_zero]
    omega
  have h2 : ∀ c, N k l c 0 = if c = l then 1 else 0 := by
    intro c
    unfold N
    rw [Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [Fin.ext_iff]
    have := l.2; have := c.2
    unfold Adm
    rw [Fin.val_zero]
    omega
  unfold rank
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, pow_zero, mul_one]
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [h1, if_pos rfl, one_mul, Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [h2, if_pos rfl, mul_one]
      unfold N
      rw [Matrix.of_apply]
      exact if_congr (adm_swap k j i l) rfl rfl
    · intro c _ hc
      rw [h2, if_neg hc, mul_zero]
    · exact fun h => absurd (Finset.mem_univ l) h
  · intro b _ hb
    rw [h1, if_neg hb, zero_mul]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem genus_one : rank k 1 [] = k + 1 := by
  have : (rank k 1 [] : ℝ) = ((k + 1 : ℕ) : ℝ) := by
    rw [verlinde]
    simp
  exact_mod_cast this

theorem torus_point (c : Fin (k + 1)) : rank k 1 [c] = if 2 ∣ (c : ℕ) then k + 1 - c else 0 := by
  rw [show rank k 1 [c] = rank k (0 + 1) [c] from rfl, rank_loop]
  simp_rw [three]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => if Adm k a a c then 1 else 0) (k + 1), ← Finset.card_filter]
  have hc := c.2
  split_ifs with h
  · have : (Finset.range (k + 1)).filter (fun a => Adm k a a c) = Finset.Icc ((c : ℕ) / 2) (k - (c : ℕ) / 2) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
      unfold Adm
      omega
    rw [this, Nat.card_Icc]
    omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _
    unfold Adm
    omega

theorem squares : ∀ n : ℕ, 6 * ∑ c ∈ Finset.range (n + 1), (if 2 ∣ c then n + 1 - c else 0) * (if 2 ∣ c then n + 1 - c else 0) =
    (n + 1) * (n + 2) * (n + 3)
  | 0 => by simp
  | 1 => by simp [Finset.sum_range_succ]
  | n + 2 => by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h : ∀ c ∈ Finset.range (n + 1), (if 2 ∣ c + 1 + 1 then n + 2 + 1 - (c + 1 + 1) else 0) *
        (if 2 ∣ c + 1 + 1 then n + 2 + 1 - (c + 1 + 1) else 0) =
        (if 2 ∣ c then n + 1 - c else 0) * (if 2 ∣ c then n + 1 - c else 0) := by
      intro c _
      have e1 : (2 ∣ c + 1 + 1) ↔ 2 ∣ c := by omega
      have e2 : n + 2 + 1 - (c + 1 + 1) = n + 1 - c := by omega
      simp only [e1, e2]
    rw [Finset.sum_congr rfl h, mul_add, mul_add, squares n]
    simp
    ring

theorem choose_six (n : ℕ) : 6 * (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
  have h2 : (n + 3).descFactorial 3 = (n + 1) * (n + 2) * (n + 3) := by
    simp [Nat.descFactorial]
    ring
  rw [h2] at h
  exact h.symm

theorem genus_two : rank k 2 [] = (k + 3).choose 3 := by
  have h : rank k 2 [] = ∑ a, rank k 1 [a] * rank k 1 [a] := rank_split 1 1 [] []
  simp_rw [torus_point] at h
  rw [Fin.sum_univ_eq_sum_range (fun c : ℕ => (if 2 ∣ c then k + 1 - c else 0) * (if 2 ∣ c then k + 1 - c else 0))
    (k + 1)] at h
  have h1 := squares k
  have h2 := choose_six k
  rw [← h] at h1
  omega

theorem theta : Fintype.card {t : Fin (k + 1) × Fin (k + 1) × Fin (k + 1) // Adm k t.1 t.2.1 t.2.2} =
    (k + 3).choose 3 := by
  rw [← genus_two, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [show rank k 2 [] = rank k (1 + 1) [] from rfl, rank_loop]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show rank k 1 [a, a] = rank k (0 + 1) [a, a] from rfl, rank_loop]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hp : [b, b, a, a].Perm ([a, b] ++ [a, b]) := by
    rw [List.perm_iff_count]
    intro x
    simp only [List.cons_append, List.nil_append, List.count_cons, List.count_nil]
    omega
  rw [rank_perm 0 _ _ hp, show rank k 0 ([a, b] ++ [a, b]) = ∑ c, rank k 0 [c, a, b] * rank k 0 [c, a, b] from
    rank_split 0 0 [a, b] [a, b]]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [three]
  have : Adm k a b c ↔ Adm k c a b := adm_rot k a b c
  by_cases hc : Adm k c a b
  · rw [if_pos hc, if_pos (this.2 hc)]
  · rw [if_neg hc, if_neg fun h => hc (this.1 h)]

end OMA.P115289

open OMA.P115289 in
theorem OMA.solution : type_of% @OMA.S_mo_115289.main :=
  fun _ => ⟨three, rank_perm, rank_zero, rank_loop, rank_split, verlinde, genus_one, genus_two, theta⟩
