import OMAStatements.S_mo_431253

open MeasureTheory Filter Topology

namespace OMA.P_mo_431253

open OMA.S_mo_431253

/-! ### Section 1: Coordinates, norms, and algebraic constants -/

@[simp] lemma mkP_zero_coord (x y : ℝ) : (mkP x y) 0 = x := rfl
@[simp] lemma mkP_one_coord (x y : ℝ) : (mkP x y) 1 = y := rfl

lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma plane_eq_mkP (p : Plane) : p = mkP (p 0) (p 1) :=
  plane_ext rfl rfl

lemma fin2_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

lemma mkP_add (x₁ y₁ x₂ y₂ : ℝ) : mkP x₁ y₁ + mkP x₂ y₂ = mkP (x₁ + x₂) (y₁ + y₂) :=
  plane_ext rfl rfl

lemma mkP_sub (x₁ y₁ x₂ y₂ : ℝ) : mkP x₁ y₁ - mkP x₂ y₂ = mkP (x₁ - x₂) (y₁ - y₂) :=
  plane_ext rfl rfl

lemma mkP_smul (c x y : ℝ) : c • mkP x y = mkP (c * x) (c * y) :=
  plane_ext rfl rfl

lemma mkP_zero_eq : mkP 0 0 = (0 : Plane) :=
  plane_ext rfl rfl

lemma norm_sq_plane (p : Plane) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma dist_sq_plane (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane]
  rfl

lemma abs_zero_le_norm (p : Plane) : |p 0| ≤ ‖p‖ := by
  have h : (p 0) ^ 2 ≤ ‖p‖ ^ 2 := by rw [norm_sq_plane]; nlinarith
  have h1 : √((p 0) ^ 2) ≤ √(‖p‖ ^ 2) := Real.sqrt_le_sqrt h
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg p)] using h1

lemma abs_one_le_norm (p : Plane) : |p 1| ≤ ‖p‖ := by
  have h : (p 1) ^ 2 ≤ ‖p‖ ^ 2 := by rw [norm_sq_plane]; nlinarith
  have h1 : √((p 1) ^ 2) ≤ √(‖p‖ ^ 2) := Real.sqrt_le_sqrt h
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg p)] using h1

lemma norm_le_abs_add (p : Plane) : ‖p‖ ≤ |p 0| + |p 1| := by
  have h : ‖p‖ ^ 2 ≤ (|p 0| + |p 1|) ^ 2 := by
    rw [norm_sq_plane]
    have ha : 0 ≤ |p 0| := abs_nonneg _
    have hb : 0 ≤ |p 1| := abs_nonneg _
    nlinarith [sq_abs (p 0), sq_abs (p 1)]
  have h1 : √(‖p‖ ^ 2) ≤ √((|p 0| + |p 1|) ^ 2) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg p), Real.sqrt_sq (by positivity)] at h1
  exact h1

lemma sqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_bounds : (17 : ℝ) / 10 < Real.sqrt 3 ∧ Real.sqrt 3 < 9 / 5 := by
  constructor <;> nlinarith [sqrt3_pos, sqrt3_sq]

lemma irrational_sqrt3 : Irrational (Real.sqrt 3) := by
  simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)

lemma sqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma sqrt5_bounds : (11 : ℝ) / 5 < Real.sqrt 5 ∧ Real.sqrt 5 < 9 / 4 := by
  constructor <;> nlinarith [sqrt5_pos, sqrt5_sq]

lemma irrational_sqrt5 : Irrational (Real.sqrt 5) := by
  simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)

/-! ### Section 2: Edge vectors, 4 prototiles, and explicit Euclidean isometries -/

noncomputable def u0 : Plane := mkP 1 0
noncomputable def u1 : Plane := mkP (Real.sqrt 3 / 2) (1 / 2)
noncomputable def u3 : Plane := mkP 0 1
noncomputable def u4 : Plane := mkP (-1 / 2) (Real.sqrt 3 / 2)

noncomputable def edgeH : Fin 2 → Plane
  | 0 => u0
  | 1 => u1

noncomputable def edgeV : Fin 2 → Plane
  | 0 => u3
  | 1 => u4

def pairIdx (a b : Fin 2) : Fin 4 :=
  match a, b with
  | 0, 0 => 0
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 3

noncomputable def proto4 : Fin 4 → Set Plane
  | 0 => parallelogram 0 u0 u3
  | 1 => parallelogram 0 u0 u4
  | 2 => parallelogram 0 u1 u3
  | 3 => parallelogram 0 u1 u4

lemma proto4_pairIdx (a b : Fin 2) :
    proto4 (pairIdx a b) = parallelogram 0 (edgeH a) (edgeV b) := by
  fin_cases a <;> fin_cases b <;> rfl

lemma translateTile_parallelogram (v p u w : Plane) :
    translateTile v (parallelogram p u w) = parallelogram (p + v) u w := by
  ext x
  simp only [translateTile, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    exact ⟨s, t, hs, ht, by abel⟩
  · rintro ⟨s, t, hs, ht, rfl⟩
    exact ⟨p + s • u + t • w, ⟨s, t, hs, ht, rfl⟩, by abel⟩

noncomputable def rot30Fun (p : Plane) : Plane :=
  mkP (Real.sqrt 3 / 2 * p 0 - 1 / 2 * p 1) (1 / 2 * p 0 + Real.sqrt 3 / 2 * p 1)

noncomputable def rot30Inv (p : Plane) : Plane :=
  mkP (Real.sqrt 3 / 2 * p 0 + 1 / 2 * p 1) (-1 / 2 * p 0 + Real.sqrt 3 / 2 * p 1)

noncomputable def rot30 : Plane ≃ᵢ Plane where
  toFun := rot30Fun
  invFun := rot30Inv
  left_inv p := by
    apply plane_ext
    · simp only [rot30Fun, rot30Inv, mkP_zero_coord, mkP_one_coord]
      ring_nf; rw [sqrt3_sq]; ring
    · simp only [rot30Fun, rot30Inv, mkP_zero_coord, mkP_one_coord]
      ring_nf; rw [sqrt3_sq]; ring
  right_inv p := by
    apply plane_ext
    · simp only [rot30Fun, rot30Inv, mkP_zero_coord, mkP_one_coord]
      ring_nf; rw [sqrt3_sq]; ring
    · simp only [rot30Fun, rot30Inv, mkP_zero_coord, mkP_one_coord]
      ring_nf; rw [sqrt3_sq]; ring
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    have hsq : dist (rot30Fun p) (rot30Fun q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane]
      simp only [rot30Fun, mkP_zero_coord, mkP_one_coord]
      ring_nf; rw [sqrt3_sq]; ring
    have h1 := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq dist_nonneg] using h1

noncomputable def reflX1Fun (p : Plane) : Plane :=
  mkP (1 - p 0) (p 1)

noncomputable def reflX1 : Plane ≃ᵢ Plane where
  toFun := reflX1Fun
  invFun := reflX1Fun
  left_inv p := by apply plane_ext <;> simp [reflX1Fun]
  right_inv p := by apply plane_ext <;> simp [reflX1Fun]
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    have hsq : dist (reflX1Fun p) (reflX1Fun q) ^ 2 = dist p q ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane]
      simp only [reflX1Fun, mkP_zero_coord, mkP_one_coord]
      ring
    have h1 := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq dist_nonneg] using h1

lemma rot30_eq_linear (s t : ℝ) (u v : Plane) :
    rot30 (0 + s • u + t • v) = 0 + s • rot30 u + t • rot30 v := by
  apply plane_ext <;> simp [rot30, rot30Fun] <;> ring

lemma isUnitSquare_proto4_0 : IsUnitSquare (proto4 0) :=
  ⟨IsometryEquiv.refl Plane, by
    change parallelogram 0 u0 u3 = (fun x : Plane => x) '' parallelogram 0 (mkP 1 0) (mkP 0 1)
    simp [u0, u3]⟩

lemma isUnitSquare_proto4_3 : IsUnitSquare (proto4 3) := by
  refine ⟨rot30, ?_⟩
  ext x
  simp only [proto4, unitSquare, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
  have h1 : rot30 (mkP 1 0) = u1 := by apply plane_ext <;> simp [rot30, rot30Fun, u1]
  have h2 : rot30 (mkP 0 1) = u4 := by
    apply plane_ext
    · simp [rot30, rot30Fun, u4]; ring
    · simp [rot30, rot30Fun, u4]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨0 + s • mkP 1 0 + t • mkP 0 1, ⟨s, t, hs, ht, rfl⟩, ?_⟩
    rw [rot30_eq_linear, h1, h2]
  · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    exact ⟨s, t, hs, ht, by rw [rot30_eq_linear, h1, h2]⟩

lemma isUnitRhombus_proto4_2 : IsUnitRhombus (proto4 2) := by
  refine ⟨rot30, ?_⟩
  ext x
  simp only [proto4, unitRhombus, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
  have h1 : rot30 (mkP 1 0) = u1 := by apply plane_ext <;> simp [rot30, rot30Fun, u1]
  have h2 : rot30 (mkP (1 / 2) (Real.sqrt 3 / 2)) = u3 := by
    apply plane_ext
    · simp [rot30, rot30Fun, u3]; ring
    · simp [rot30, rot30Fun, u3]; ring_nf; rw [sqrt3_sq]; ring
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨0 + s • mkP 1 0 + t • mkP (1 / 2) (Real.sqrt 3 / 2), ⟨s, t, hs, ht, rfl⟩, ?_⟩
    rw [rot30_eq_linear, h1, h2]
  · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    exact ⟨s, t, hs, ht, by rw [rot30_eq_linear, h1, h2]⟩

lemma isUnitRhombus_proto4_1 : IsUnitRhombus (proto4 1) := by
  refine ⟨reflX1, ?_⟩
  ext x
  simp only [proto4, unitRhombus, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨0 + (1 - s) • mkP 1 0 + t • mkP (1 / 2) (Real.sqrt 3 / 2),
      ⟨1 - s, t, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ht, rfl⟩, ?_⟩
    apply plane_ext <;> (simp [reflX1, reflX1Fun, u0, u4]; try ring)
  · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    refine ⟨1 - s, t, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ht, ?_⟩
    apply plane_ext <;> (simp [reflX1, reflX1Fun, u0, u4]; try ring)

lemma isUnitSquare_translate (v : Plane) {K : Set Plane} (h : IsUnitSquare K) :
    IsUnitSquare (translateTile v K) := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e.trans (IsometryEquiv.addRight v), ?_⟩
  ext x
  simp [translateTile, Set.image_image]

lemma isUnitRhombus_translate (v : Plane) {K : Set Plane} (h : IsUnitRhombus K) :
    IsUnitRhombus (translateTile v K) := by
  rcases h with ⟨e, rfl⟩
  refine ⟨e.trans (IsometryEquiv.addRight v), ?_⟩
  ext x
  simp [translateTile, Set.image_image]

lemma isAllowedTile_proto4 (c : Fin 4) : IsAllowedTile (proto4 c) := by
  fin_cases c
  · exact Or.inl isUnitSquare_proto4_0
  · exact Or.inr isUnitRhombus_proto4_1
  · exact Or.inr isUnitRhombus_proto4_2
  · exact Or.inl isUnitSquare_proto4_3

lemma isAllowedTile_translate (v : Plane) {K : Set Plane} (h : IsAllowedTile K) :
    IsAllowedTile (translateTile v K) :=
  h.elim (fun hs => Or.inl (isUnitSquare_translate v hs))
    (fun hr => Or.inr (isUnitRhombus_translate v hr))

/-! ### Section 3: Bi-infinite Fibonacci Sturmian word and exact substitution -/

noncomputable def alpha : ℝ := (Real.sqrt 5 - 1) / 2
noncomputable def phiSq : ℝ := (3 + Real.sqrt 5) / 2

lemma alpha_sq : alpha ^ 2 = 1 - alpha := by
  unfold alpha; nlinarith [sqrt5_sq]

lemma alpha_bounds : (3 : ℝ) / 5 < alpha ∧ alpha < 2 / 3 := by
  unfold alpha; constructor <;> nlinarith [sqrt5_bounds.1, sqrt5_bounds.2]

lemma alpha_pos : 0 < alpha := by linarith [alpha_bounds.1]
lemma alpha_lt_one : alpha < 1 := by linarith [alpha_bounds.2]

lemma phiSq_eq : phiSq = 2 + alpha := by
  unfold phiSq alpha; ring

lemma phiSq_gt_one : 1 < phiSq := by rw [phiSq_eq]; linarith [alpha_pos]

lemma phiSq_mul_alpha : phiSq * alpha = 1 + alpha := by
  rw [phiSq_eq]; nlinarith [alpha_sq]

lemma phiSq_mul_one_sub_alpha : phiSq * (1 - alpha) = 1 := by
  rw [phiSq_eq]; nlinarith [alpha_sq]

lemma irrational_alpha : Irrational alpha := by
  have h1 : Irrational (Real.sqrt 5 - (1 : ℚ)) := irrational_sqrt5.sub_ratCast 1
  have h2 : Irrational ((Real.sqrt 5 - (1 : ℚ)) / (2 : ℚ)) :=
    h1.div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
  simpa [alpha] using h2

lemma irrational_phiSq : Irrational phiSq := by
  rw [phiSq_eq]
  simpa using irrational_alpha.ratCast_add 2

noncomputable def cFib (n : ℤ) : ℤ := ⌊((n : ℝ) + 1) * alpha⌋

noncomputable def wsInt (n : ℤ) : ℤ := cFib (n + 1) - cFib n

noncomputable def ws (n : ℤ) : Fin 2 := if wsInt n = 0 then 0 else 1

lemma wsInt_zero_or_one (n : ℤ) : wsInt n = 0 ∨ wsInt n = 1 := by
  unfold wsInt cFib
  have hle : ((n : ℝ) + 1) * alpha ≤ ((n + 1 : ℤ) : ℝ) * alpha + alpha := by
    push_cast; linarith [alpha_pos]
  have h1 : ⌊((n : ℝ) + 1) * alpha⌋ ≤ ⌊(((n + 1 : ℤ) : ℝ) + 1) * alpha⌋ := by
    apply Int.floor_mono
    push_cast; linarith [alpha_pos]
  have h2 : ⌊(((n + 1 : ℤ) : ℝ) + 1) * alpha⌋ ≤ ⌊((n : ℝ) + 1) * alpha⌋ + 1 := by
    rw [← Int.floor_add_one]
    apply Int.floor_mono
    push_cast; linarith [alpha_lt_one]
  omega

lemma ws_eq_zero_iff (n : ℤ) : ws n = 0 ↔ wsInt n = 0 := by
  unfold ws
  split_ifs with h
  · simp [h]
  · simp [h]

lemma ws_eq_one_iff (n : ℤ) : ws n = 1 ↔ wsInt n = 1 := by
  unfold ws
  rcases wsInt_zero_or_one n with h | h <;> simp [h]

lemma wsInt_eq_cast (n : ℤ) : wsInt n = if ws n = 0 then 0 else 1 := by
  rcases wsInt_zero_or_one n with h | h
  · simp [ws, h]
  · simp [ws, h]

lemma cFib_mono_diff {n₁ n₂ : ℤ} (h : n₁ ≤ n₂) :
    0 ≤ cFib n₂ - cFib n₁ ∧ cFib n₂ - cFib n₁ ≤ n₂ - n₁ := by
  unfold cFib
  have hd : (0 : ℝ) ≤ (n₂ : ℝ) - (n₁ : ℝ) := by exact_mod_cast (sub_nonneg.mpr h)
  constructor
  · have h1 : ⌊((n₁ : ℝ) + 1) * alpha⌋ ≤ ⌊((n₂ : ℝ) + 1) * alpha⌋ :=
      Int.floor_mono (by nlinarith [alpha_pos, hd])
    omega
  · have h2 : ⌊((n₂ : ℝ) + 1) * alpha⌋ ≤ ⌊((n₁ : ℝ) + 1) * alpha⌋ + (n₂ - n₁) := by
      rw [← Int.floor_add_intCast]
      apply Int.floor_mono
      push_cast
      nlinarith [alpha_lt_one, hd]
    omega

lemma cFib_zero : cFib 0 = 0 := by
  unfold cFib
  rw [Int.floor_eq_iff]
  norm_num
  exact ⟨le_of_lt alpha_pos, alpha_lt_one⟩

lemma cFib_neg_one : cFib (-1) = 0 := by
  unfold cFib; norm_num

lemma cFib_one : cFib 1 = 1 := by
  unfold cFib
  rw [Int.floor_eq_iff]
  norm_num
  constructor <;> linarith [alpha_bounds.1, alpha_bounds.2]

lemma ws_neg_one : ws (-1) = 0 := by
  rw [ws_eq_zero_iff]; unfold wsInt; simp [cFib_zero, cFib_neg_one]

lemma ws_zero : ws 0 = 1 := by
  rw [ws_eq_one_iff]; unfold wsInt; simp [cFib_one, cFib_zero]

lemma ws_eq_one_iff_fract (n : ℤ) :
    ws n = 1 ↔ 1 - alpha ≤ Int.fract (((n : ℝ) + 1) * alpha) := by
  rw [ws_eq_one_iff]
  unfold wsInt cFib
  have hnext : (((n + 1 : ℤ) : ℝ) + 1) * alpha = ((n : ℝ) + 1) * alpha + alpha := by
    push_cast; ring
  rw [hnext]
  set x := ((n : ℝ) + 1) * alpha
  have hfx : x = (⌊x⌋ : ℝ) + Int.fract x := (Int.floor_add_fract x).symm
  have h1 : ⌊x + alpha⌋ = ⌊x⌋ + ⌊Int.fract x + alpha⌋ := by
    conv_lhs => rw [hfx, add_assoc, add_comm (⌊x⌋ : ℝ), Int.floor_add_intCast, add_comm]
  rw [h1]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfl : ⌊Int.fract x + alpha⌋ = 1 ↔ 1 - alpha ≤ Int.fract x := by
    rw [Int.floor_eq_iff]
    constructor
    · intro h; push_cast at h; linarith
    · intro h; push_cast; exact ⟨by linarith, by linarith [alpha_lt_one]⟩
  simp only [add_sub_cancel_left]
  exact hfl

noncomputable def psi (n : ℤ) : ℤ := 2 * n + cFib n

lemma psi_step (n : ℤ) : psi (n + 1) - psi n = 2 + wsInt n := by
  unfold psi wsInt; ring

lemma psi_strictMono : StrictMono psi := by
  intro a b hab
  have hstep : ∀ n : ℤ, psi n < psi (n + 1) := by
    intro n
    have h := psi_step n
    rcases wsInt_zero_or_one n with h0 | h1 <;> omega
  have : ∀ k : ℕ, 0 < k → psi a < psi (a + (k : ℤ)) := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simpa using hstep a
      · have hlt := ih (by omega)
        have h2 := hstep (a + (m : ℤ))
        have heq : a + ((m + 1 : ℕ) : ℤ) = a + (m : ℤ) + 1 := by push_cast; ring
        rw [heq]; omega
  have hk : 0 < (b - a).toNat := by omega
  have hba : a + ((b - a).toNat : ℤ) = b := by omega
  rw [← hba]
  exact this _ hk

lemma cFib_psi_eq (n : ℤ) : cFib (psi n) = n + cFib n := by
  set c := cFib n
  set r := Int.fract (((n : ℝ) + 1) * alpha)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hfl : (c : ℝ) = ((n : ℝ) + 1) * alpha - r := by
    have : (c : ℝ) = (⌊((n : ℝ) + 1) * alpha⌋ : ℝ) := rfl
    linarith [Int.floor_add_fract (((n : ℝ) + 1) * alpha)]
  have hval : (((2 * n + c : ℤ) : ℝ) + 1) * alpha =
      ((n + c : ℤ) : ℝ) + (1 - alpha + r * (1 - alpha)) := by
    push_cast; rw [hfl]; ring_nf; rw [alpha_sq]; ring
  change ⌊(((2 * n + c : ℤ) : ℝ) + 1) * alpha⌋ = n + c
  rw [Int.floor_eq_iff, hval]
  push_cast
  constructor <;> nlinarith [alpha_bounds.1, alpha_bounds.2, hr0, hr1]

lemma cFib_psi_add_one (n : ℤ) : cFib (psi n + 1) = n + cFib n + 1 := by
  set c := cFib n
  set r := Int.fract (((n : ℝ) + 1) * alpha)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hfl : (c : ℝ) = ((n : ℝ) + 1) * alpha - r := by
    have : (c : ℝ) = (⌊((n : ℝ) + 1) * alpha⌋ : ℝ) := rfl
    linarith [Int.floor_add_fract (((n : ℝ) + 1) * alpha)]
  have hval : (((2 * n + c + 1 : ℤ) : ℝ) + 1) * alpha =
      ((n + c + 1 : ℤ) : ℝ) + r * (1 - alpha) := by
    push_cast; rw [hfl]; ring_nf; rw [alpha_sq]; ring
  change ⌊(((2 * n + c + 1 : ℤ) : ℝ) + 1) * alpha⌋ = n + c + 1
  rw [Int.floor_eq_iff, hval]
  push_cast
  constructor <;> nlinarith [alpha_bounds.1, alpha_bounds.2, hr0, hr1]

lemma cFib_psi_add_two (n : ℤ) : cFib (psi n + 2) = n + cFib n + 1 := by
  set c := cFib n
  set r := Int.fract (((n : ℝ) + 1) * alpha)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hfl : (c : ℝ) = ((n : ℝ) + 1) * alpha - r := by
    have : (c : ℝ) = (⌊((n : ℝ) + 1) * alpha⌋ : ℝ) := rfl
    linarith [Int.floor_add_fract (((n : ℝ) + 1) * alpha)]
  have hval : (((2 * n + c + 2 : ℤ) : ℝ) + 1) * alpha =
      ((n + c + 1 : ℤ) : ℝ) + (alpha + r * (1 - alpha)) := by
    push_cast; rw [hfl]; ring_nf; rw [alpha_sq]; ring
  change ⌊(((2 * n + c + 2 : ℤ) : ℝ) + 1) * alpha⌋ = n + c + 1
  rw [Int.floor_eq_iff, hval]
  push_cast
  constructor <;> nlinarith [alpha_bounds.1, alpha_bounds.2, hr0, hr1]

lemma ws_psi_0 (n : ℤ) : ws (psi n) = 1 := by
  rw [ws_eq_one_iff]; unfold wsInt; rw [cFib_psi_add_one, cFib_psi_eq]; ring

lemma ws_psi_1 (n : ℤ) : ws (psi n + 1) = 0 := by
  rw [ws_eq_zero_iff]; unfold wsInt
  have h1 : psi n + 1 + 1 = psi n + 2 := by ring
  rw [h1, cFib_psi_add_two, cFib_psi_add_one]; ring

lemma ws_psi_2 (n : ℤ) (hn : ws n = 1) : ws (psi n + 2) = 1 := by
  have hr_ge : 1 - alpha ≤ Int.fract (((n : ℝ) + 1) * alpha) :=
    (ws_eq_one_iff_fract n).mp hn
  rw [ws_eq_one_iff]; unfold wsInt
  have hf3 : cFib (psi n + 2 + 1) = n + cFib n + 2 := by
    set c := cFib n
    set r := Int.fract (((n : ℝ) + 1) * alpha)
    have hr1 : r < 1 := Int.fract_lt_one _
    have hfl : (c : ℝ) = ((n : ℝ) + 1) * alpha - r := by
      have : (c : ℝ) = (⌊((n : ℝ) + 1) * alpha⌋ : ℝ) := rfl
      linarith [Int.floor_add_fract (((n : ℝ) + 1) * alpha)]
    have hval : (((2 * n + c + 2 + 1 : ℤ) : ℝ) + 1) * alpha =
        ((n + c + 2 : ℤ) : ℝ) + (2 * alpha - 1 + r * (1 - alpha)) := by
      push_cast; rw [hfl]; ring_nf; rw [alpha_sq]; ring
    change ⌊(((2 * n + c + 2 + 1 : ℤ) : ℝ) + 1) * alpha⌋ = n + c + 2
    rw [Int.floor_eq_iff, hval]
    push_cast
    constructor
    · nlinarith [alpha_sq, alpha_bounds.1, alpha_bounds.2, hr_ge]
    · nlinarith [alpha_bounds.1, alpha_bounds.2, hr1]
  rw [hf3, cFib_psi_add_two]; ring

lemma ws_nonperiodic (d : ℤ) (hd : ∀ n : ℤ, ws (n + d) = ws n) : d = 0 := by
  by_contra hne
  have hpos_period : ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, wsInt (n + (p : ℤ)) = wsInt n := by
    by_cases hgt : 0 < d
    · refine ⟨d.toNat, by omega, fun n => ?_⟩
      have h1 : (d.toNat : ℤ) = d := by omega
      rw [h1, wsInt_eq_cast, wsInt_eq_cast, hd n]
    · refine ⟨(-d).toNat, by omega, fun n => ?_⟩
      have h1 : ((-d).toNat : ℤ) = -d := by omega
      rw [h1, wsInt_eq_cast, wsInt_eq_cast]
      have h2 : n + -d + d = n := by ring
      have h3 := hd (n + -d)
      rw [h2] at h3
      rw [h3]
  rcases hpos_period with ⟨p, hp, hper⟩
  have hsum : ∀ k : ℕ, cFib ((k * p : ℕ) : ℤ) = (k : ℤ) * cFib (p : ℤ) := by
    intro k
    induction k with
    | zero => simp [cFib_zero]
    | succ m ih =>
      have hstep : ∀ j : ℕ, cFib ((m * p + j : ℕ) : ℤ) - cFib ((m * p : ℕ) : ℤ) =
          cFib (j : ℤ) := by
        intro j
        induction j with
        | zero => simp [cFib_zero]
        | succ r ihr =>
          have h1 : wsInt ((m * p + r : ℕ) : ℤ) = wsInt (r : ℤ) := by
            have hshift : ∀ t : ℕ, wsInt ((t * p + r : ℕ) : ℤ) = wsInt (r : ℤ) := by
              intro t
              induction t with
              | zero => simp
              | succ s ihs =>
                have heq : ((s + 1) * p + r : ℕ) = (s * p + r : ℕ) + p := by ring
                rw [heq]; push_cast; rw [hper]; exact ihs
            exact hshift m
          unfold wsInt at h1
          have ha : ((m * p + (r + 1) : ℕ) : ℤ) = ((m * p + r : ℕ) : ℤ) + 1 := by
            push_cast; ring
          have hb : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
          rw [ha, hb]; omega
      have hmp := hstep p
      have heq : ((m + 1) * p : ℕ) = m * p + p := by ring
      rw [heq]
      have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [hcast]; linarith [hmp, ih]
  -- Compare cFib (k * p) = k * cFib p with ((k * p + 1) * alpha) as k → ∞
  set q : ℚ := (cFib (p : ℤ) : ℚ) / (p : ℚ)
  have halpha_eq : alpha = (q : ℝ) := by
    by_contra hdiff
    have hpos : 0 < |alpha - (q : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr hdiff)
    obtain ⟨k, hk⟩ := exists_nat_gt (2 / (|alpha - (q : ℝ)| * (p : ℝ)))
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_trans (by positivity) hk
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    have hfl := Int.floor_le ((((k * p : ℕ) : ℤ) : ℝ) * alpha + alpha)
    have hlt := Int.lt_floor_add_one ((((k * p : ℕ) : ℤ) : ℝ) * alpha + alpha)
    have hcf : (cFib ((k * p : ℕ) : ℤ) : ℝ) = (k : ℝ) * (cFib (p : ℤ) : ℝ) := by
      exact_mod_cast hsum k
    have hcf_def : (cFib ((k * p : ℕ) : ℤ) : ℝ) =
        (⌊((((k * p : ℕ) : ℤ) : ℝ) + 1) * alpha⌋ : ℝ) := rfl
    have hmul_eq : ((((k * p : ℕ) : ℤ) : ℝ) + 1) * alpha =
        ((((k * p : ℕ) : ℤ) : ℝ) * alpha + alpha) := by ring
    rw [← hmul_eq, ← hcf_def, hcf] at hfl hlt
    have hq_real : (q : ℝ) = (cFib (p : ℤ) : ℝ) / (p : ℝ) := by
      simp [q]
    have hkp : ((((k * p : ℕ) : ℤ) : ℝ)) = (k : ℝ) * (p : ℝ) := by push_cast; ring
    rw [hkp] at hfl hlt
    have hbound : |(k : ℝ) * (p : ℝ) * (alpha - (q : ℝ))| ≤ 2 := by
      have heq : (k : ℝ) * (p : ℝ) * (alpha - (q : ℝ)) =
          (k : ℝ) * (p : ℝ) * alpha - (k : ℝ) * (cFib (p : ℤ) : ℝ) := by
        rw [hq_real]; field_simp
      rw [heq, abs_le]
      constructor <;> linarith [alpha_pos, alpha_lt_one]
    have habs : |(k : ℝ) * (p : ℝ) * (alpha - (q : ℝ))| =
        (k : ℝ) * (|alpha - (q : ℝ)| * (p : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos hk_pos, abs_of_pos hp_pos]; ring
    rw [habs] at hbound
    have hcontra : 2 < (k : ℝ) * (|alpha - (q : ℝ)| * (p : ℝ)) := by
      have := (div_lt_iff₀ (by positivity : 0 < |alpha - (q : ℝ)| * (p : ℝ))).mp hk
      linarith
    linarith
  exact irrational_alpha ⟨q, halpha_eq.symm⟩

/-! ### Section 4: Piecewise-affine bi-Lipschitz homeomorphism and tiling -/

noncomputable def xVert (n : ℤ) : Plane :=
  ((n - cFib n : ℤ) : ℝ) • u0 + (cFib n : ℝ) • u1

noncomputable def yVert (m : ℤ) : Plane :=
  ((m - cFib m : ℤ) : ℝ) • u3 + (cFib m : ℝ) • u4

noncomputable def vertGrid (p : ℤ × ℤ) : Plane :=
  xVert p.1 + yVert p.2

noncomputable def kindGrid (p : ℤ × ℤ) : Fin 4 :=
  pairIdx (ws p.1) (ws p.2)

noncomputable def tileGrid (p : ℤ × ℤ) : Set Plane :=
  translateTile (vertGrid p) (proto4 (kindGrid p))

noncomputable def fibTiling : Set (Set Plane) :=
  Set.range tileGrid

lemma xVert_step (n : ℤ) : xVert (n + 1) = xVert n + edgeH (ws n) := by
  unfold xVert
  have hstep : cFib (n + 1) = cFib n + wsInt n := by unfold wsInt; ring
  rw [hstep]
  rcases wsInt_zero_or_one n with h0 | h1
  · have hws : ws n = 0 := (ws_eq_zero_iff n).mpr h0
    rw [h0, hws]; apply plane_ext <;> (simp [edgeH, u0, u1]; try ring)
  · have hws : ws n = 1 := (ws_eq_one_iff n).mpr h1
    rw [h1, hws]; apply plane_ext <;> (simp [edgeH, u0, u1]; try ring)

lemma yVert_step (m : ℤ) : yVert (m + 1) = yVert m + edgeV (ws m) := by
  unfold yVert
  have hstep : cFib (m + 1) = cFib m + wsInt m := by unfold wsInt; ring
  rw [hstep]
  rcases wsInt_zero_or_one m with h0 | h1
  · have hws : ws m = 0 := (ws_eq_zero_iff m).mpr h0
    rw [h0, hws]; apply plane_ext <;> (simp [edgeV, u3, u4]; try ring)
  · have hws : ws m = 1 := (ws_eq_one_iff m).mpr h1
    rw [h1, hws]; apply plane_ext <;> (simp [edgeV, u3, u4]; try ring)

noncomputable def xCurve (x : ℝ) : Plane :=
  xVert ⌊x⌋ + (x - (⌊x⌋ : ℝ)) • edgeH (ws ⌊x⌋)

noncomputable def yCurve (y : ℝ) : Plane :=
  yVert ⌊y⌋ + (y - (⌊y⌋ : ℝ)) • edgeV (ws ⌊y⌋)

noncomputable def phiMap (z : ℝ × ℝ) : Plane :=
  xCurve z.1 + yCurve z.2

lemma xCurve_int (n : ℤ) : xCurve (n : ℝ) = xVert n := by
  simp [xCurve]

lemma yCurve_int (m : ℤ) : yCurve (m : ℝ) = yVert m := by
  simp [yCurve]

lemma xCurve_Icc (n : ℤ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    xCurve ((n : ℝ) + s) = xVert n + s • edgeH (ws n) := by
  by_cases h : s = 1
  · subst h
    have heq : (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [heq, xCurve_int, xVert_step, one_smul]
  · have hlt : s < 1 := lt_of_le_of_ne hs1 h
    have hfl : ⌊(n : ℝ) + s⌋ = n := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    simp [xCurve, hfl]

lemma yCurve_Icc (m : ℤ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    yCurve ((m : ℝ) + t) = yVert m + t • edgeV (ws m) := by
  by_cases h : t = 1
  · subst h
    have heq : (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [heq, yCurve_int, yVert_step, one_smul]
  · have hlt : t < 1 := lt_of_le_of_ne ht1 h
    have hfl : ⌊(m : ℝ) + t⌋ = m := by
      rw [Int.floor_eq_iff]; constructor <;> linarith
    simp [yCurve, hfl]

lemma xCurve_diff_repr {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = x₂ - x₁ ∧
      xCurve x₂ - xCurve x₁ = a • u0 + b • u1 := by
  set n₁ := ⌊x₁⌋
  set n₂ := ⌊x₂⌋
  have hn : n₁ ≤ n₂ := Int.floor_mono h
  by_cases heq : n₁ = n₂
  · have hdiff : xCurve x₂ - xCurve x₁ = (x₂ - x₁) • edgeH (ws n₁) := by
      change (xVert n₂ + (x₂ - (n₂ : ℝ)) • edgeH (ws n₂)) -
        (xVert n₁ + (x₁ - (n₁ : ℝ)) • edgeH (ws n₁)) = _
      rw [← heq]; module
    rcases fin2_eq_zero_or_one (ws n₁) with hw | hw
    · refine ⟨x₂ - x₁, 0, sub_nonneg.mpr h, le_rfl, by ring, ?_⟩
      rw [hdiff, hw]; simp [edgeH]
    · refine ⟨0, x₂ - x₁, le_rfl, sub_nonneg.mpr h, by ring, ?_⟩
      rw [hdiff, hw]; simp [edgeH]
  · have hlt : n₁ + 1 ≤ n₂ := by omega
    have hmid := cFib_mono_diff hlt
    set d₁ : ℝ := ((cFib n₂ - cFib (n₁ + 1) : ℤ) : ℝ)
    set d₀ : ℝ := (((n₂ - (n₁ + 1)) - (cFib n₂ - cFib (n₁ + 1)) : ℤ) : ℝ)
    have hd₁ : 0 ≤ d₁ := by dsimp only [d₁]; exact_mod_cast hmid.1
    have hd₀ : 0 ≤ d₀ := by dsimp only [d₀]; exact_mod_cast (sub_nonneg.mpr hmid.2)
    have hv : xVert n₂ - xVert (n₁ + 1) = d₀ • u0 + d₁ • u1 := by
      unfold xVert d₀ d₁
      apply plane_ext <;> simp [u0, u1] <;> ring
    have hs₁0 : 0 ≤ ((n₁ : ℝ) + 1) - x₁ := by
      have := Int.lt_floor_add_one x₁; linarith
    have hs₂0 : 0 ≤ x₂ - (n₂ : ℝ) := sub_nonneg.mpr (Int.floor_le x₂)
    have hsplit : xCurve x₂ - xCurve x₁ =
        (((n₁ : ℝ) + 1) - x₁) • edgeH (ws n₁) + (xVert n₂ - xVert (n₁ + 1)) +
        (x₂ - (n₂ : ℝ)) • edgeH (ws n₂) := by
      change (xVert n₂ + (x₂ - (n₂ : ℝ)) • edgeH (ws n₂)) -
        (xVert n₁ + (x₁ - (n₁ : ℝ)) • edgeH (ws n₁)) = _
      rw [xVert_step n₁]
      module
    rw [hsplit, hv]
    rcases fin2_eq_zero_or_one (ws n₁) with hw1 | hw1 <;>
      rcases fin2_eq_zero_or_one (ws n₂) with hw2 | hw2
    · refine ⟨(((n₁ : ℝ) + 1) - x₁) + d₀ + (x₂ - (n₂ : ℝ)), d₁, by linarith, hd₁, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeH]; module
    · refine ⟨(((n₁ : ℝ) + 1) - x₁) + d₀, d₁ + (x₂ - (n₂ : ℝ)), by linarith, by linarith, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeH]; module
    · refine ⟨d₀ + (x₂ - (n₂ : ℝ)), (((n₁ : ℝ) + 1) - x₁) + d₁, by linarith, by linarith, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeH]; module
    · refine ⟨d₀, (((n₁ : ℝ) + 1) - x₁) + d₁ + (x₂ - (n₂ : ℝ)), hd₀, by linarith, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeH]; module

lemma yCurve_diff_repr {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = y₂ - y₁ ∧
      yCurve y₂ - yCurve y₁ = a • u3 + b • u4 := by
  set m₁ := ⌊y₁⌋
  set m₂ := ⌊y₂⌋
  have hm : m₁ ≤ m₂ := Int.floor_mono h
  by_cases heq : m₁ = m₂
  · have hdiff : yCurve y₂ - yCurve y₁ = (y₂ - y₁) • edgeV (ws m₁) := by
      change (yVert m₂ + (y₂ - (m₂ : ℝ)) • edgeV (ws m₂)) -
        (yVert m₁ + (y₁ - (m₁ : ℝ)) • edgeV (ws m₁)) = _
      rw [← heq]; module
    rcases fin2_eq_zero_or_one (ws m₁) with hw | hw
    · refine ⟨y₂ - y₁, 0, sub_nonneg.mpr h, le_rfl, by ring, ?_⟩
      rw [hdiff, hw]; simp [edgeV]
    · refine ⟨0, y₂ - y₁, le_rfl, sub_nonneg.mpr h, by ring, ?_⟩
      rw [hdiff, hw]; simp [edgeV]
  · have hlt : m₁ + 1 ≤ m₂ := by omega
    have hmid := cFib_mono_diff hlt
    set d₁ : ℝ := ((cFib m₂ - cFib (m₁ + 1) : ℤ) : ℝ)
    set d₀ : ℝ := (((m₂ - (m₁ + 1)) - (cFib m₂ - cFib (m₁ + 1)) : ℤ) : ℝ)
    have hd₁ : 0 ≤ d₁ := by dsimp only [d₁]; exact_mod_cast hmid.1
    have hd₀ : 0 ≤ d₀ := by dsimp only [d₀]; exact_mod_cast (sub_nonneg.mpr hmid.2)
    have hv : yVert m₂ - yVert (m₁ + 1) = d₀ • u3 + d₁ • u4 := by
      unfold yVert d₀ d₁
      apply plane_ext <;> simp [u3, u4] <;> ring
    have hs₁0 : 0 ≤ ((m₁ : ℝ) + 1) - y₁ := by
      have := Int.lt_floor_add_one y₁; linarith
    have hs₂0 : 0 ≤ y₂ - (m₂ : ℝ) := sub_nonneg.mpr (Int.floor_le y₂)
    have hsplit : yCurve y₂ - yCurve y₁ =
        (((m₁ : ℝ) + 1) - y₁) • edgeV (ws m₁) + (yVert m₂ - yVert (m₁ + 1)) +
        (y₂ - (m₂ : ℝ)) • edgeV (ws m₂) := by
      change (yVert m₂ + (y₂ - (m₂ : ℝ)) • edgeV (ws m₂)) -
        (yVert m₁ + (y₁ - (m₁ : ℝ)) • edgeV (ws m₁)) = _
      rw [yVert_step m₁]
      module
    rw [hsplit, hv]
    rcases fin2_eq_zero_or_one (ws m₁) with hw1 | hw1 <;>
      rcases fin2_eq_zero_or_one (ws m₂) with hw2 | hw2
    · refine ⟨(((m₁ : ℝ) + 1) - y₁) + d₀ + (y₂ - (m₂ : ℝ)), d₁, by linarith, hd₁, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeV]; module
    · refine ⟨(((m₁ : ℝ) + 1) - y₁) + d₀, d₁ + (y₂ - (m₂ : ℝ)), by linarith, by linarith, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeV]; module
    · refine ⟨d₀ + (y₂ - (m₂ : ℝ)), (((m₁ : ℝ) + 1) - y₁) + d₁, by linarith, by linarith, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeV]; module
    · refine ⟨d₀, (((m₁ : ℝ) + 1) - y₁) + d₁ + (y₂ - (m₂ : ℝ)), hd₀, by linarith, ?_, ?_⟩
      · unfold d₀ d₁; push_cast; ring
      · rw [hw1, hw2]; simp only [edgeV]; module

lemma xCurve_bounds {x₁ x₂ : ℝ} (h : x₁ ≤ x₂) :
    Real.sqrt 3 / 2 * (x₂ - x₁) ≤ (xCurve x₂) 0 - (xCurve x₁) 0 ∧
    (xCurve x₂) 0 - (xCurve x₁) 0 ≤ x₂ - x₁ ∧
    0 ≤ (xCurve x₂) 1 - (xCurve x₁) 1 ∧
    (xCurve x₂) 1 - (xCurve x₁) 1 ≤ (1 / 2) * (x₂ - x₁) := by
  rcases xCurve_diff_repr h with ⟨a, b, ha, hb, hab, hdiff⟩
  have h0 : (xCurve x₂) 0 - (xCurve x₁) 0 = a + b * (Real.sqrt 3 / 2) := by
    have := congrArg (fun p : Plane => p 0) hdiff
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u0, u1,
      mkP_zero_coord] at this
    linarith
  have h1 : (xCurve x₂) 1 - (xCurve x₁) 1 = b * (1 / 2) := by
    have := congrArg (fun p : Plane => p 1) hdiff
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u0, u1,
      mkP_one_coord] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sqrt3_bounds.1, sqrt3_bounds.2]

lemma yCurve_bounds {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    Real.sqrt 3 / 2 * (y₂ - y₁) ≤ (yCurve y₂) 1 - (yCurve y₁) 1 ∧
    (yCurve y₂) 1 - (yCurve y₁) 1 ≤ y₂ - y₁ ∧
    -(1 / 2) * (y₂ - y₁) ≤ (yCurve y₂) 0 - (yCurve y₁) 0 ∧
    (yCurve y₂) 0 - (yCurve y₁) 0 ≤ 0 := by
  rcases yCurve_diff_repr h with ⟨a, b, ha, hb, hab, hdiff⟩
  have h0 : (yCurve y₂) 0 - (yCurve y₁) 0 = b * (-1 / 2) := by
    have := congrArg (fun p : Plane => p 0) hdiff
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u3, u4,
      mkP_zero_coord] at this
    linarith
  have h1 : (yCurve y₂) 1 - (yCurve y₁) 1 = a + b * (Real.sqrt 3 / 2) := by
    have := congrArg (fun p : Plane => p 1) hdiff
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u3, u4,
      mkP_one_coord] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sqrt3_bounds.1, sqrt3_bounds.2]

lemma xCurve_abs_bounds (x₁ x₂ : ℝ) :
    Real.sqrt 3 / 2 * |x₂ - x₁| ≤ |(xCurve x₂) 0 - (xCurve x₁) 0| ∧
    |(xCurve x₂) 0 - (xCurve x₁) 0| ≤ |x₂ - x₁| ∧
    |(xCurve x₂) 1 - (xCurve x₁) 1| ≤ (1 / 2) * |x₂ - x₁| := by
  rcases le_total x₁ x₂ with h | h
  · have hb := xCurve_bounds h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith [sqrt3_pos]),
      abs_of_nonneg hb.2.2.1]
    exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
  · have hb := xCurve_bounds h
    rw [abs_sub_comm x₂ x₁, abs_sub_comm ((xCurve x₂) 0), abs_sub_comm ((xCurve x₂) 1),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith [sqrt3_pos]),
      abs_of_nonneg hb.2.2.1]
    exact ⟨hb.1, hb.2.1, hb.2.2.2⟩

lemma yCurve_abs_bounds (y₁ y₂ : ℝ) :
    Real.sqrt 3 / 2 * |y₂ - y₁| ≤ |(yCurve y₂) 1 - (yCurve y₁) 1| ∧
    |(yCurve y₂) 1 - (yCurve y₁) 1| ≤ |y₂ - y₁| ∧
    |(yCurve y₂) 0 - (yCurve y₁) 0| ≤ (1 / 2) * |y₂ - y₁| := by
  rcases le_total y₁ y₂ with h | h
  · have hb := yCurve_bounds h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith [sqrt3_pos]),
      abs_of_nonpos hb.2.2.2]
    exact ⟨hb.1, hb.2.1, by linarith [hb.2.2.1]⟩
  · have hb := yCurve_bounds h
    rw [abs_sub_comm y₂ y₁, abs_sub_comm ((yCurve y₂) 1), abs_sub_comm ((yCurve y₂) 0),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith [sqrt3_pos]),
      abs_of_nonpos hb.2.2.2]
    exact ⟨hb.1, hb.2.1, by linarith [hb.2.2.1]⟩

lemma phiMap_lower_bound (z₁ z₂ : ℝ × ℝ) :
    ((Real.sqrt 3 - 1) / 2) * (|z₂.1 - z₁.1| + |z₂.2 - z₁.2|) ≤
      |(phiMap z₂ - phiMap z₁) 0| + |(phiMap z₂ - phiMap z₁) 1| := by
  have hx := xCurve_abs_bounds z₁.1 z₂.1
  have hy := yCurve_abs_bounds z₁.2 z₂.2
  have h0 : (phiMap z₂ - phiMap z₁) 0 =
      ((xCurve z₂.1) 0 - (xCurve z₁.1) 0) + ((yCurve z₂.2) 0 - (yCurve z₁.2) 0) := by
    simp [phiMap]; ring
  have h1 : (phiMap z₂ - phiMap z₁) 1 =
      ((xCurve z₂.1) 1 - (xCurve z₁.1) 1) + ((yCurve z₂.2) 1 - (yCurve z₁.2) 1) := by
    simp [phiMap]; ring
  have ht0 : |(xCurve z₂.1) 0 - (xCurve z₁.1) 0| - |(yCurve z₂.2) 0 - (yCurve z₁.2) 0| ≤
      |(phiMap z₂ - phiMap z₁) 0| := by
    rw [h0]; linarith [abs_sub_abs_le_abs_add ((xCurve z₂.1) 0 - (xCurve z₁.1) 0)
      ((yCurve z₂.2) 0 - (yCurve z₁.2) 0)]
  have ht1 : |(yCurve z₂.2) 1 - (yCurve z₁.2) 1| - |(xCurve z₂.1) 1 - (xCurve z₁.1) 1| ≤
      |(phiMap z₂ - phiMap z₁) 1| := by
    rw [h1, add_comm]
    linarith [abs_sub_abs_le_abs_add ((yCurve z₂.2) 1 - (yCurve z₁.2) 1)
      ((xCurve z₂.1) 1 - (xCurve z₁.1) 1)]
  linarith [hx.1, hx.2.2, hy.1, hy.2.2]

lemma phiMap_upper_bound (z₁ z₂ : ℝ × ℝ) :
    ‖phiMap z₂ - phiMap z₁‖ ≤ (3 / 2 : ℝ) * (|z₂.1 - z₁.1| + |z₂.2 - z₁.2|) := by
  have hx := xCurve_abs_bounds z₁.1 z₂.1
  have hy := yCurve_abs_bounds z₁.2 z₂.2
  have hn := norm_le_abs_add (phiMap z₂ - phiMap z₁)
  have h0 : |(phiMap z₂ - phiMap z₁) 0| ≤
      |(xCurve z₂.1) 0 - (xCurve z₁.1) 0| + |(yCurve z₂.2) 0 - (yCurve z₁.2) 0| := by
    have heq : (phiMap z₂ - phiMap z₁) 0 =
        ((xCurve z₂.1) 0 - (xCurve z₁.1) 0) + ((yCurve z₂.2) 0 - (yCurve z₁.2) 0) := by
      simp [phiMap]; ring
    rw [heq]; exact abs_add_le _ _
  have h1 : |(phiMap z₂ - phiMap z₁) 1| ≤
      |(xCurve z₂.1) 1 - (xCurve z₁.1) 1| + |(yCurve z₂.2) 1 - (yCurve z₁.2) 1| := by
    have heq : (phiMap z₂ - phiMap z₁) 1 =
        ((xCurve z₂.1) 1 - (xCurve z₁.1) 1) + ((yCurve z₂.2) 1 - (yCurve z₁.2) 1) := by
      simp [phiMap]; ring
    rw [heq]; exact abs_add_le _ _
  linarith

lemma phiMap_injective : Function.Injective phiMap := by
  intro z₁ z₂ h
  have hlb := phiMap_lower_bound z₁ z₂
  rw [h, sub_self] at hlb
  simp only [PiLp.zero_apply, abs_zero, add_zero] at hlb
  have hc : 0 < (Real.sqrt 3 - 1) / 2 := by linarith [sqrt3_bounds.1]
  have hsum : |z₂.1 - z₁.1| + |z₂.2 - z₁.2| ≤ 0 := by nlinarith
  have h1 : |z₂.1 - z₁.1| = 0 := by linarith [abs_nonneg (z₂.1 - z₁.1), abs_nonneg (z₂.2 - z₁.2)]
  have h2 : |z₂.2 - z₁.2| = 0 := by linarith [abs_nonneg (z₂.1 - z₁.1), abs_nonneg (z₂.2 - z₁.2)]
  exact Prod.ext (by linarith [abs_eq_zero.mp h1]) (by linarith [abs_eq_zero.mp h2])

lemma continuous_x1 : Continuous (fun x : ℝ => (xCurve x) 0) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (xCurve_abs_bounds x y).2.1 hy

lemma continuous_y2 : Continuous (fun y : ℝ => (yCurve y) 1) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (yCurve_abs_bounds x y).2.1 hy

lemma x1_bijective : Function.Bijective (fun x : ℝ => (xCurve x) 0) := by
  constructor
  · intro x₁ x₂ h
    dsimp only at h
    have hlb := (xCurve_abs_bounds x₁ x₂).1
    rw [h, sub_self, abs_zero] at hlb
    have : |x₂ - x₁| ≤ 0 := by nlinarith [sqrt3_pos]
    linarith [abs_eq_zero.mp (le_antisymm this (abs_nonneg _))]
  · intro t
    set c0 := (xCurve 0) 0
    have hM : ∃ a b : ℝ, a ≤ b ∧ (xCurve a) 0 ≤ t ∧ t ≤ (xCurve b) 0 := by
      set M : ℝ := (|t - c0| + 1) * 2
      have hMpos : 0 ≤ M := by positivity
      refine ⟨-M, M, by linarith, ?_, ?_⟩
      · have hb := (xCurve_bounds (by linarith : -M ≤ 0)).1
        have hlt : |t - c0| < Real.sqrt 3 / 2 * M := by
          have : 0 ≤ |t - c0| := abs_nonneg _
          nlinarith [sqrt3_bounds.1]
        have := neg_abs_le (t - c0)
        linarith
      · have hb := (xCurve_bounds hMpos).1
        have hlt : |t - c0| < Real.sqrt 3 / 2 * M := by
          have : 0 ≤ |t - c0| := abs_nonneg _
          nlinarith [sqrt3_bounds.1]
        have := le_abs_self (t - c0)
        linarith
    rcases hM with ⟨a, b, hab, ha, hb⟩
    rcases intermediate_value_Icc hab continuous_x1.continuousOn ⟨ha, hb⟩ with ⟨x, _, hx⟩
    exact ⟨x, hx⟩

lemma y2_bijective : Function.Bijective (fun y : ℝ => (yCurve y) 1) := by
  constructor
  · intro y₁ y₂ h
    dsimp only at h
    have hlb := (yCurve_abs_bounds y₁ y₂).1
    rw [h, sub_self, abs_zero] at hlb
    have : |y₂ - y₁| ≤ 0 := by nlinarith [sqrt3_pos]
    linarith [abs_eq_zero.mp (le_antisymm this (abs_nonneg _))]
  · intro t
    set c0 := (yCurve 0) 1
    have hM : ∃ a b : ℝ, a ≤ b ∧ (yCurve a) 1 ≤ t ∧ t ≤ (yCurve b) 1 := by
      set M : ℝ := (|t - c0| + 1) * 2
      have hMpos : 0 ≤ M := by positivity
      refine ⟨-M, M, by linarith, ?_, ?_⟩
      · have hb := (yCurve_bounds (by linarith : -M ≤ 0)).1
        have hlt : |t - c0| < Real.sqrt 3 / 2 * M := by
          have : 0 ≤ |t - c0| := abs_nonneg _
          nlinarith [sqrt3_bounds.1]
        have := neg_abs_le (t - c0)
        linarith
      · have hb := (yCurve_bounds hMpos).1
        have hlt : |t - c0| < Real.sqrt 3 / 2 * M := by
          have : 0 ≤ |t - c0| := abs_nonneg _
          nlinarith [sqrt3_bounds.1]
        have := le_abs_self (t - c0)
        linarith
    rcases hM with ⟨a, b, hab, ha, hb⟩
    rcases intermediate_value_Icc hab continuous_y2.continuousOn ⟨ha, hb⟩ with ⟨y, _, hy⟩
    exact ⟨y, hy⟩

noncomputable def x1Equiv : ℝ ≃ ℝ := Equiv.ofBijective _ x1_bijective
noncomputable def y2Equiv : ℝ ≃ ℝ := Equiv.ofBijective _ y2_bijective

lemma x1Inv_lip (t₁ t₂ : ℝ) :
    |x1Equiv.symm t₂ - x1Equiv.symm t₁| ≤ (2 / Real.sqrt 3) * |t₂ - t₁| := by
  have hb := (xCurve_abs_bounds (x1Equiv.symm t₁) (x1Equiv.symm t₂)).1
  have h1 : (xCurve (x1Equiv.symm t₁)) 0 = t₁ := x1Equiv.apply_symm_apply t₁
  have h2 : (xCurve (x1Equiv.symm t₂)) 0 = t₂ := x1Equiv.apply_symm_apply t₂
  rw [h1, h2] at hb
  have hs := sqrt3_pos
  have : Real.sqrt 3 * |x1Equiv.symm t₂ - x1Equiv.symm t₁| ≤ 2 * |t₂ - t₁| := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith

lemma y2Inv_lip (t₁ t₂ : ℝ) :
    |y2Equiv.symm t₂ - y2Equiv.symm t₁| ≤ (2 / Real.sqrt 3) * |t₂ - t₁| := by
  have hb := (yCurve_abs_bounds (y2Equiv.symm t₁) (y2Equiv.symm t₂)).1
  have h1 : (yCurve (y2Equiv.symm t₁)) 1 = t₁ := y2Equiv.apply_symm_apply t₁
  have h2 : (yCurve (y2Equiv.symm t₂)) 1 = t₂ := y2Equiv.apply_symm_apply t₂
  rw [h1, h2] at hb
  have hs := sqrt3_pos
  have : Real.sqrt 3 * |y2Equiv.symm t₂ - y2Equiv.symm t₁| ≤ 2 * |t₂ - t₁| := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  linarith

lemma phiMap_surjective : Function.Surjective phiMap := by
  intro p
  let g : ℝ → ℝ := fun y =>
    y2Equiv.symm (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y) 0))) 1)
  have hg : ContractingWith (1 / 3 : NNReal) g := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, Real.dist_eq, g]
    have h1 := y2Inv_lip
      (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y₂) 0))) 1)
      (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y₁) 0))) 1)
    have hsub1 : (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y₁) 0))) 1) -
        (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y₂) 0))) 1) =
        (xCurve (x1Equiv.symm (p 0 - (yCurve y₂) 0))) 1 -
        (xCurve (x1Equiv.symm (p 0 - (yCurve y₁) 0))) 1 := by ring
    rw [hsub1] at h1
    have h2 := (xCurve_abs_bounds
      (x1Equiv.symm (p 0 - (yCurve y₁) 0))
      (x1Equiv.symm (p 0 - (yCurve y₂) 0))).2.2
    have h3 := x1Inv_lip (p 0 - (yCurve y₁) 0) (p 0 - (yCurve y₂) 0)
    have hsub2 : |(p 0 - (yCurve y₂) 0) - (p 0 - (yCurve y₁) 0)| =
        |(yCurve y₂) 0 - (yCurve y₁) 0| := by
      rw [show (p 0 - (yCurve y₂) 0) - (p 0 - (yCurve y₁) 0) =
        -((yCurve y₂) 0 - (yCurve y₁) 0) by ring, abs_neg]
    rw [hsub2] at h3
    have h4 := (yCurve_abs_bounds y₁ y₂).2.2
    have hcomb : (2 / Real.sqrt 3) * ((1 / 2) * ((2 / Real.sqrt 3) * (1 / 2))) = 1 / 3 := by
      have hs : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos
      field_simp
      nlinarith [sqrt3_sq]
    have h5 : (2 / Real.sqrt 3) *
        ((1 / 2) * ((2 / Real.sqrt 3) * ((1 / 2) * |y₂ - y₁|))) = (1 / 3) * |y₁ - y₂| := by
      rw [abs_sub_comm y₂ y₁]
      calc (2 / Real.sqrt 3) * ((1 / 2) * ((2 / Real.sqrt 3) * ((1 / 2) * |y₁ - y₂|)))
          = ((2 / Real.sqrt 3) * ((1 / 2) * ((2 / Real.sqrt 3) * (1 / 2)))) * |y₁ - y₂| := by ring
        _ = (1 / 3) * |y₁ - y₂| := by rw [hcomb]
    have hpos1 : 0 ≤ 2 / Real.sqrt 3 := by positivity
    calc |y2Equiv.symm (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y₁) 0))) 1) -
            y2Equiv.symm (p 1 - (xCurve (x1Equiv.symm (p 0 - (yCurve y₂) 0))) 1)|
        ≤ (2 / Real.sqrt 3) * |(xCurve (x1Equiv.symm (p 0 - (yCurve y₂) 0))) 1 -
            (xCurve (x1Equiv.symm (p 0 - (yCurve y₁) 0))) 1| := h1
      _ ≤ (2 / Real.sqrt 3) * ((1 / 2) * |x1Equiv.symm (p 0 - (yCurve y₂) 0) -
            x1Equiv.symm (p 0 - (yCurve y₁) 0)|) :=
          mul_le_mul_of_nonneg_left h2 hpos1
      _ ≤ (2 / Real.sqrt 3) * ((1 / 2) * ((2 / Real.sqrt 3) * |(yCurve y₂) 0 - (yCurve y₁) 0|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by norm_num)) hpos1
      _ ≤ (2 / Real.sqrt 3) * ((1 / 2) * ((2 / Real.sqrt 3) * ((1 / 2) * |y₂ - y₁|))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hpos1) (by norm_num)) hpos1
      _ = (1 / 3) * |y₁ - y₂| := h5
  set yStar := hg.fixedPoint g
  have hyStar : g yStar = yStar := hg.fixedPoint_isFixedPt
  set xStar := x1Equiv.symm (p 0 - (yCurve yStar) 0)
  refine ⟨(xStar, yStar), ?_⟩
  apply plane_ext
  · simp only [phiMap, PiLp.add_apply]
    have hx : (xCurve xStar) 0 = p 0 - (yCurve yStar) 0 := x1Equiv.apply_symm_apply _
    linarith
  · simp only [phiMap, PiLp.add_apply]
    have hy : (yCurve yStar) 1 = p 1 - (xCurve xStar) 1 := by
      have h1 : y2Equiv (g yStar) = y2Equiv yStar := congrArg y2Equiv hyStar
      have h2 : y2Equiv (g yStar) = p 1 - (xCurve xStar) 1 := y2Equiv.apply_symm_apply _
      have h3 : y2Equiv yStar = (yCurve yStar) 1 := rfl
      linarith
    linarith

lemma phiMap_bijective : Function.Bijective phiMap :=
  ⟨phiMap_injective, phiMap_surjective⟩

noncomputable def phiEquiv : (ℝ × ℝ) ≃ Plane :=
  Equiv.ofBijective phiMap phiMap_bijective

lemma continuous_phiMap : Continuous phiMap := by
  rw [Metric.continuous_iff]
  intro z ε hε
  refine ⟨ε / 3, by linarith, fun w hw => ?_⟩
  rw [dist_eq_norm]
  have h1 : |w.1 - z.1| < ε / 3 := by
    have := lt_of_le_of_lt (le_max_left (dist w.1 z.1) (dist w.2 z.2)) hw
    rwa [Real.dist_eq] at this
  have h2 : |w.2 - z.2| < ε / 3 := by
    have := lt_of_le_of_lt (le_max_right (dist w.1 z.1) (dist w.2 z.2)) hw
    rwa [Real.dist_eq] at this
  have hub := phiMap_upper_bound z w
  linarith

lemma phiEquiv_symm_lip (p q : Plane) :
    |(phiEquiv.symm q).1 - (phiEquiv.symm p).1| +
      |(phiEquiv.symm q).2 - (phiEquiv.symm p).2| ≤
      (4 / (Real.sqrt 3 - 1)) * dist p q := by
  have hlb := phiMap_lower_bound (phiEquiv.symm p) (phiEquiv.symm q)
  have hp : phiMap (phiEquiv.symm p) = p := phiEquiv.apply_symm_apply p
  have hq : phiMap (phiEquiv.symm q) = q := phiEquiv.apply_symm_apply q
  rw [hp, hq] at hlb
  have hnorm : |(q - p) 0| + |(q - p) 1| ≤ 2 * dist p q := by
    rw [dist_comm, dist_eq_norm]
    linarith [abs_zero_le_norm (q - p), abs_one_le_norm (q - p)]
  have hc : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_bounds.1]
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

lemma continuous_phiEquiv_symm : Continuous phiEquiv.symm := by
  rw [Metric.continuous_iff]
  intro p ε hε
  have hc : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_bounds.1]
  refine ⟨ε * (Real.sqrt 3 - 1) / 4, by positivity, fun q hq => ?_⟩
  rw [Prod.dist_eq]
  have hlip := phiEquiv_symm_lip p q
  have hlt : (4 / (Real.sqrt 3 - 1)) * dist p q < ε := by
    rw [dist_comm] at hq
    have := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp hq
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
    linarith
  have h1 : dist (phiEquiv.symm q).1 (phiEquiv.symm p).1 < ε := by
    rw [Real.dist_eq]
    linarith [abs_nonneg ((phiEquiv.symm q).2 - (phiEquiv.symm p).2)]
  have h2 : dist (phiEquiv.symm q).2 (phiEquiv.symm p).2 < ε := by
    rw [Real.dist_eq]
    linarith [abs_nonneg ((phiEquiv.symm q).1 - (phiEquiv.symm p).1)]
  exact max_lt h1 h2

noncomputable def phiHomeo : (ℝ × ℝ) ≃ₜ Plane where
  toEquiv := phiEquiv
  continuous_toFun := continuous_phiMap
  continuous_invFun := continuous_phiEquiv_symm

lemma tileGrid_eq_image (p : ℤ × ℤ) :
    tileGrid p = phiHomeo '' (Set.Icc (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Icc (p.2 : ℝ) (p.2 + 1)) := by
  unfold tileGrid kindGrid vertGrid
  rw [proto4_pairIdx, translateTile_parallelogram, zero_add]
  ext x
  simp only [parallelogram, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_Icc]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨((p.1 : ℝ) + s, (p.2 : ℝ) + t),
      ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, ?_⟩
    change phiMap ((p.1 : ℝ) + s, (p.2 : ℝ) + t) = _
    unfold phiMap
    rw [xCurve_Icc p.1 hs.1 hs.2, yCurve_Icc p.2 ht.1 ht.2]
    abel
  · rintro ⟨⟨rx, ry⟩, ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, rfl⟩
    refine ⟨rx - p.1, ry - p.2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
    change phiMap (rx, ry) = _
    have hrx : rx = (p.1 : ℝ) + (rx - p.1) := by ring
    have hry : ry = (p.2 : ℝ) + (ry - p.2) := by ring
    unfold phiMap
    conv_lhs => rw [hrx, hry]
    rw [xCurve_Icc p.1 (by linarith) (by linarith), yCurve_Icc p.2 (by linarith) (by linarith)]
    abel

lemma interior_tileGrid (p : ℤ × ℤ) :
    interior (tileGrid p) =
      phiHomeo '' (Set.Ioo (p.1 : ℝ) (p.1 + 1) ×ˢ Set.Ioo (p.2 : ℝ) (p.2 + 1)) := by
  rw [tileGrid_eq_image, ← phiHomeo.image_interior, interior_prod_eq, interior_Icc, interior_Icc]

lemma tileGrid_injective : Function.Injective tileGrid := by
  intro p₁ p₂ h
  have hint : interior (tileGrid p₁) = interior (tileGrid p₂) := congrArg interior h
  rw [interior_tileGrid, interior_tileGrid] at hint
  have hmid : ((p₁.1 : ℝ) + 1 / 2, (p₁.2 : ℝ) + 1 / 2) ∈
      Set.Ioo (p₁.1 : ℝ) (p₁.1 + 1) ×ˢ Set.Ioo (p₁.2 : ℝ) (p₁.2 + 1) := by
    simp only [Set.mem_prod, Set.mem_Ioo]; constructor <;> constructor <;> linarith
  have hmem : phiHomeo ((p₁.1 : ℝ) + 1 / 2, (p₁.2 : ℝ) + 1 / 2) ∈
      phiHomeo '' (Set.Ioo (p₂.1 : ℝ) (p₂.1 + 1) ×ˢ Set.Ioo (p₂.2 : ℝ) (p₂.2 + 1)) := by
    rw [← hint]; exact Set.mem_image_of_mem _ hmid
  rcases hmem with ⟨z, hz, hzeq⟩
  have heq := phiHomeo.injective hzeq
  rw [heq] at hz
  simp only [Set.mem_prod, Set.mem_Ioo] at hz
  have h1 : p₁.1 = p₂.1 := by
    have ha : (p₂.1 : ℝ) < (p₁.1 : ℝ) + 1 := by linarith [hz.1.1]
    have hb : (p₁.1 : ℝ) < (p₂.1 : ℝ) + 1 := by linarith [hz.1.2]
    have ha' : p₂.1 < p₁.1 + 1 := by exact_mod_cast ha
    have hb' : p₁.1 < p₂.1 + 1 := by exact_mod_cast hb
    omega
  have h2 : p₁.2 = p₂.2 := by
    have ha : (p₂.2 : ℝ) < (p₁.2 : ℝ) + 1 := by linarith [hz.2.1]
    have hb : (p₁.2 : ℝ) < (p₂.2 : ℝ) + 1 := by linarith [hz.2.2]
    have ha' : p₂.2 < p₁.2 + 1 := by exact_mod_cast ha
    have hb' : p₁.2 < p₂.2 + 1 := by exact_mod_cast hb
    omega
  exact Prod.ext h1 h2

lemma isPlaneTiling_fibTiling : IsPlaneTiling fibTiling := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro K ⟨p, rfl⟩
    exact isAllowedTile_translate _ (isAllowedTile_proto4 _)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    set z := phiHomeo.symm x
    refine ⟨tileGrid (⌊z.1⌋, ⌊z.2⌋), ⟨(⌊z.1⌋, ⌊z.2⌋), rfl⟩, ?_⟩
    rw [tileGrid_eq_image]
    refine ⟨z, ?_, phiHomeo.apply_symm_apply x⟩
    simp only [Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨Int.floor_le z.1, le_of_lt (Int.lt_floor_add_one z.1)⟩,
      ⟨Int.floor_le z.2, le_of_lt (Int.lt_floor_add_one z.2)⟩⟩
  · rintro K₁ ⟨p₁, rfl⟩ K₂ ⟨p₂, rfl⟩ hne
    have hp : p₁ ≠ p₂ := fun h => hne (congrArg tileGrid h)
    rw [interior_tileGrid, interior_tileGrid, Set.disjoint_left]
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
    have hz : z₂ = z₁ := phiHomeo.injective hzeq
    subst hz
    simp only [Set.mem_prod, Set.mem_Ioo] at hz₁ hz₂
    have h1 : p₁.1 = p₂.1 := by
      have ha : (p₂.1 : ℝ) < (p₁.1 : ℝ) + 1 := lt_trans hz₂.1.1 hz₁.1.2
      have hb : (p₁.1 : ℝ) < (p₂.1 : ℝ) + 1 := lt_trans hz₁.1.1 hz₂.1.2
      have ha' : p₂.1 < p₁.1 + 1 := by exact_mod_cast ha
      have hb' : p₁.1 < p₂.1 + 1 := by exact_mod_cast hb
      omega
    have h2 : p₁.2 = p₂.2 := by
      have ha : (p₂.2 : ℝ) < (p₁.2 : ℝ) + 1 := lt_trans hz₂.2.1 hz₁.2.2
      have hb : (p₁.2 : ℝ) < (p₂.2 : ℝ) + 1 := lt_trans hz₁.2.1 hz₂.2.2
      have ha' : p₂.2 < p₁.2 + 1 := by exact_mod_cast ha
      have hb' : p₁.2 < p₂.2 + 1 := by exact_mod_cast hb
      omega
    exact hp (Prod.ext h1 h2)
  · refine ⟨tileGrid (-1, -1), ⟨(-1, -1), rfl⟩, ?_⟩
    unfold tileGrid kindGrid
    rw [ws_neg_one]
    exact isUnitSquare_translate _ isUnitSquare_proto4_0
  · refine ⟨tileGrid (-1, 0), ⟨(-1, 0), rfl⟩, ?_⟩
    unfold tileGrid kindGrid
    rw [ws_neg_one, ws_zero]
    exact isUnitRhombus_translate _ isUnitRhombus_proto4_1

/-! ### Section 5: Non-periodicity, quasiperiodicity, and primitive substitution -/

lemma edgeH_sum_pos (a : Fin 2) : 0 < (edgeH a) 0 + (edgeH a) 1 := by
  fin_cases a <;> (simp [edgeH, u0, u1]; try linarith [sqrt3_pos])

lemma edgeV_sum_pos (b : Fin 2) : 0 < (edgeV b) 0 + (edgeV b) 1 := by
  fin_cases b <;> (simp [edgeV, u3, u4]; try linarith [sqrt3_bounds.1])

lemma tileGrid_min_sum (p : ℤ × ℤ) {x : Plane} (hx : x ∈ tileGrid p) :
    (vertGrid p) 0 + (vertGrid p) 1 ≤ x 0 + x 1 ∧
    (x 0 + x 1 = (vertGrid p) 0 + (vertGrid p) 1 → x = vertGrid p) := by
  unfold tileGrid kindGrid at hx
  rw [proto4_pairIdx, translateTile_parallelogram, zero_add] at hx
  rcases hx with ⟨s, t, hs, ht, rfl⟩
  have hH := edgeH_sum_pos (ws p.1)
  have hV := edgeV_sum_pos (ws p.2)
  have hsum : (vertGrid p + s • edgeH (ws p.1) + t • edgeV (ws p.2)) 0 +
      (vertGrid p + s • edgeH (ws p.1) + t • edgeV (ws p.2)) 1 =
      ((vertGrid p) 0 + (vertGrid p) 1) +
        s * ((edgeH (ws p.1)) 0 + (edgeH (ws p.1)) 1) +
        t * ((edgeV (ws p.2)) 0 + (edgeV (ws p.2)) 1) := by
    simp; ring
  rw [hsum]
  constructor
  · nlinarith [hs.1, ht.1]
  · intro heq
    have hs0 : s = 0 := by nlinarith [hs.1, ht.1]
    have ht0 : t = 0 := by nlinarith [hs.1, ht.1]
    simp [hs0, ht0]

lemma tileGrid_max_sum (p : ℤ × ℤ) {x : Plane} (hx : x ∈ tileGrid p) :
    x 0 + x 1 ≤ (vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) 0 +
      (vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) 1 ∧
    (x 0 + x 1 = (vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) 0 +
      (vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) 1 →
      x = vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) := by
  unfold tileGrid kindGrid at hx
  rw [proto4_pairIdx, translateTile_parallelogram, zero_add] at hx
  rcases hx with ⟨s, t, hs, ht, rfl⟩
  have hH := edgeH_sum_pos (ws p.1)
  have hV := edgeV_sum_pos (ws p.2)
  have hdiff : (vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) 0 +
      (vertGrid p + edgeH (ws p.1) + edgeV (ws p.2)) 1 -
      ((vertGrid p + s • edgeH (ws p.1) + t • edgeV (ws p.2)) 0 +
        (vertGrid p + s • edgeH (ws p.1) + t • edgeV (ws p.2)) 1) =
      (1 - s) * ((edgeH (ws p.1)) 0 + (edgeH (ws p.1)) 1) +
      (1 - t) * ((edgeV (ws p.2)) 0 + (edgeV (ws p.2)) 1) := by
    simp; ring
  constructor
  · nlinarith [hs.2, ht.2]
  · intro heq
    have hs1 : s = 1 := by nlinarith [hs.2, ht.2]
    have ht1 : t = 1 := by nlinarith [hs.2, ht.2]
    simp [hs1, ht1]

lemma vert_mem_tileGrid (p : ℤ × ℤ) : vertGrid p ∈ tileGrid p := by
  unfold tileGrid kindGrid
  rw [proto4_pairIdx, translateTile_parallelogram, zero_add]
  exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by simp⟩

lemma oppVert_mem_tileGrid (p : ℤ × ℤ) :
    vertGrid p + edgeH (ws p.1) + edgeV (ws p.2) ∈ tileGrid p := by
  unfold tileGrid kindGrid
  rw [proto4_pairIdx, translateTile_parallelogram, zero_add]
  exact ⟨1, 1, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, by simp⟩

lemma edge_sum_inj {a₁ b₁ a₂ b₂ : Fin 2}
    (h : edgeH a₁ + edgeV b₁ = edgeH a₂ + edgeV b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp only [edgeH, edgeV, u0, u1, u3, u4, PiLp.add_apply, mkP_zero_coord, mkP_one_coord]
      at h0 h1 <;>
    first | exact ⟨rfl, rfl⟩ | exfalso; nlinarith [sqrt3_bounds.1, sqrt3_bounds.2]

lemma translate_tileGrid_eq {v : Plane} {p q : ℤ × ℤ}
    (h : translateTile v (tileGrid p) = tileGrid q) :
    vertGrid p + v = vertGrid q ∧ ws p.1 = ws q.1 ∧ ws p.2 = ws q.2 := by
  have hmin1 : vertGrid p + v ∈ tileGrid q := by
    rw [← h]; exact Set.mem_image_of_mem _ (vert_mem_tileGrid p)
  have hmin2 : vertGrid q - v ∈ tileGrid p := by
    have hq : vertGrid q ∈ translateTile v (tileGrid p) := by rw [h]; exact vert_mem_tileGrid q
    rcases hq with ⟨y, hy, hyq⟩
    dsimp only at hyq
    have : y = vertGrid q - v := by rw [← hyq]; abel
    rwa [← this]
  have hle1 := (tileGrid_min_sum q hmin1).1
  have hle2 := (tileGrid_min_sum p hmin2).1
  have hv_eq : vertGrid p + v = vertGrid q := by
    apply (tileGrid_min_sum q hmin1).2
    simp only [PiLp.add_apply, PiLp.sub_apply] at hle1 hle2 ⊢
    linarith
  have hmax1 : vertGrid p + edgeH (ws p.1) + edgeV (ws p.2) + v ∈ tileGrid q := by
    rw [← h]; exact Set.mem_image_of_mem _ (oppVert_mem_tileGrid p)
  have hmax2 : vertGrid q + edgeH (ws q.1) + edgeV (ws q.2) - v ∈ tileGrid p := by
    have hq : vertGrid q + edgeH (ws q.1) + edgeV (ws q.2) ∈ translateTile v (tileGrid p) := by
      rw [h]; exact oppVert_mem_tileGrid q
    rcases hq with ⟨y, hy, hyq⟩
    dsimp only at hyq
    have : y = vertGrid q + edgeH (ws q.1) + edgeV (ws q.2) - v := by rw [← hyq]; abel
    rwa [← this]
  have hm1 := (tileGrid_max_sum q hmax1).1
  have hm2 := (tileGrid_max_sum p hmax2).1
  have hopp : vertGrid p + edgeH (ws p.1) + edgeV (ws p.2) + v =
      vertGrid q + edgeH (ws q.1) + edgeV (ws q.2) := by
    apply (tileGrid_max_sum q hmax1).2
    simp only [PiLp.add_apply, PiLp.sub_apply] at hm1 hm2 ⊢
    linarith
  have hsum_eq : edgeH (ws p.1) + edgeV (ws p.2) = edgeH (ws q.1) + edgeV (ws q.2) := by
    have : vertGrid q + (edgeH (ws p.1) + edgeV (ws p.2)) =
        vertGrid q + (edgeH (ws q.1) + edgeV (ws q.2)) := by
      calc vertGrid q + (edgeH (ws p.1) + edgeV (ws p.2))
          = vertGrid p + edgeH (ws p.1) + edgeV (ws p.2) + v := by rw [← hv_eq]; abel
        _ = vertGrid q + edgeH (ws q.1) + edgeV (ws q.2) := hopp
        _ = vertGrid q + (edgeH (ws q.1) + edgeV (ws q.2)) := by abel
    exact add_left_cancel this
  exact ⟨hv_eq, edge_sum_inj hsum_eq⟩

lemma vertGrid_injective : Function.Injective vertGrid := by
  intro p₁ p₂ h
  have h1 : phiMap ((p₁.1 : ℝ), (p₁.2 : ℝ)) = phiMap ((p₂.1 : ℝ), (p₂.2 : ℝ)) := by
    simpa [phiMap, vertGrid, xCurve_int, yCurve_int] using h
  have h2 := phiMap_injective h1
  have hx : p₁.1 = p₂.1 := by have h := congrArg Prod.fst h2; dsimp at h; exact_mod_cast h
  have hy : p₁.2 = p₂.2 := by have h := congrArg Prod.snd h2; dsimp at h; exact_mod_cast h
  exact Prod.ext hx hy

lemma isNonPeriodic_fibTiling : IsNonPeriodic fibTiling := by
  intro v hv
  have hmem : ∀ p : ℤ × ℤ, ∃ q : ℤ × ℤ, translateTile v (tileGrid p) = tileGrid q := by
    intro p
    have : translateTile v (tileGrid p) ∈ fibTiling := by
      rw [← hv]; exact Set.mem_image_of_mem _ ⟨p, rfl⟩
    rcases this with ⟨q, hq⟩
    exact ⟨q, hq.symm⟩
  obtain ⟨⟨n₀, m₀⟩, h00⟩ := hmem (0, 0)
  have h00_v := (translate_tileGrid_eq h00).1
  have hshift : ∀ p : ℤ × ℤ,
      vertGrid p + v = vertGrid (p.1 + n₀, p.2 + m₀) ∧
      ws p.1 = ws (p.1 + n₀) ∧ ws p.2 = ws (p.2 + m₀) := by
    -- First show by ℤ-induction along x-axis then y-axis
    have hx_step : ∀ n m : ℤ,
        vertGrid (n, m) + v = vertGrid (n + n₀, m + m₀) →
        ws n = ws (n + n₀) ∧ ws m = ws (m + m₀) ∧
          vertGrid (n + 1, m) + v = vertGrid (n + 1 + n₀, m + m₀) ∧
          vertGrid (n, m + 1) + v = vertGrid (n + n₀, m + 1 + m₀) := by
      intro n m hnm
      obtain ⟨q, hq⟩ := hmem (n, m)
      have hqt := translate_tileGrid_eq hq
      have hq_eq : q = (n + n₀, m + m₀) := vertGrid_injective (by rw [← hqt.1, hnm])
      subst hq_eq
      refine ⟨hqt.2.1, hqt.2.2, ?_, ?_⟩
      · change xVert (n + 1) + yVert m + v = xVert (n + 1 + n₀) + yVert (m + m₀)
        have ha : n + 1 + n₀ = (n + n₀) + 1 := by ring
        rw [ha, xVert_step, xVert_step, ← hqt.2.1]
        change xVert n + edgeH (ws n) + yVert m + v = xVert (n + n₀) + edgeH (ws n) + yVert (m + m₀)
        have hnm' : xVert n + yVert m + v = xVert (n + n₀) + yVert (m + m₀) := hnm
        calc xVert n + edgeH (ws n) + yVert m + v
            = (xVert n + yVert m + v) + edgeH (ws n) := by abel
          _ = (xVert (n + n₀) + yVert (m + m₀)) + edgeH (ws n) := by rw [hnm']
          _ = xVert (n + n₀) + edgeH (ws n) + yVert (m + m₀) := by abel
      · change xVert n + yVert (m + 1) + v = xVert (n + n₀) + yVert (m + 1 + m₀)
        have hb : m + 1 + m₀ = (m + m₀) + 1 := by ring
        rw [hb, yVert_step, yVert_step, ← hqt.2.2]
        have hnm' : xVert n + yVert m + v = xVert (n + n₀) + yVert (m + m₀) := hnm
        calc xVert n + (yVert m + edgeV (ws m)) + v
            = (xVert n + yVert m + v) + edgeV (ws m) := by abel
          _ = (xVert (n + n₀) + yVert (m + m₀)) + edgeV (ws m) := by rw [hnm']
          _ = xVert (n + n₀) + (yVert (m + m₀) + edgeV (ws m)) := by abel
    have hback_x : ∀ n m : ℤ,
        vertGrid (n + 1, m) + v = vertGrid (n + 1 + n₀, m + m₀) →
        vertGrid (n, m) + v = vertGrid (n + n₀, m + m₀) := by
      intro n m hnm1
      obtain ⟨⟨a, b⟩, hq⟩ := hmem (n, m)
      have hqt := translate_tileGrid_eq hq
      have h1 : vertGrid (n + 1, m) + v = vertGrid (a + 1, b) := by
        change xVert (n + 1) + yVert m + v = xVert (a + 1) + yVert b
        rw [xVert_step, xVert_step, ← hqt.2.1]
        have h' : xVert n + yVert m + v = xVert a + yVert b := hqt.1
        calc xVert n + edgeH (ws n) + yVert m + v
            = (xVert n + yVert m + v) + edgeH (ws n) := by abel
          _ = (xVert a + yVert b) + edgeH (ws n) := by rw [h']
          _ = xVert a + edgeH (ws n) + yVert b := by abel
      have heq : (a + 1, b) = (n + 1 + n₀, m + m₀) := vertGrid_injective (h1.symm.trans hnm1)
      have ha : a = n + n₀ := by have h := congrArg Prod.fst heq; dsimp only at h; omega
      have hb : b = m + m₀ := by have h := congrArg Prod.snd heq; dsimp only at h; omega
      rw [hqt.1, ha, hb]
    have hback_y : ∀ n m : ℤ,
        vertGrid (n, m + 1) + v = vertGrid (n + n₀, m + 1 + m₀) →
        vertGrid (n, m) + v = vertGrid (n + n₀, m + m₀) := by
      intro n m hnm1
      obtain ⟨⟨a, b⟩, hq⟩ := hmem (n, m)
      have hqt := translate_tileGrid_eq hq
      have h1 : vertGrid (n, m + 1) + v = vertGrid (a, b + 1) := by
        change xVert n + yVert (m + 1) + v = xVert a + yVert (b + 1)
        rw [yVert_step, yVert_step, ← hqt.2.2]
        have h' : xVert n + yVert m + v = xVert a + yVert b := hqt.1
        calc xVert n + (yVert m + edgeV (ws m)) + v
            = (xVert n + yVert m + v) + edgeV (ws m) := by abel
          _ = (xVert a + yVert b) + edgeV (ws m) := by rw [h']
          _ = xVert a + (yVert b + edgeV (ws m)) := by abel
      have heq : (a, b + 1) = (n + n₀, m + 1 + m₀) := vertGrid_injective (h1.symm.trans hnm1)
      have ha : a = n + n₀ := by have h := congrArg Prod.fst heq; dsimp only at h; omega
      have hb : b = m + m₀ := by have h := congrArg Prod.snd heq; dsimp only at h; omega
      rw [hqt.1, ha, hb]
    have int_ind : ∀ (P : ℤ → Prop), P 0 →
        (∀ k : ℤ, P k → P (k + 1)) → (∀ k : ℤ, P (k + 1) → P k) → ∀ n : ℤ, P n := by
      intro P h0 hup hdn n
      cases n with
      | ofNat k =>
        induction k with
        | zero => exact h0
        | succ s ih => exact hup (s : ℤ) ih
      | negSucc k =>
        induction k with
        | zero => exact hdn (-1) (by simpa using h0)
        | succ s ih =>
          have hstep : Int.negSucc (s + 1) + 1 = Int.negSucc s := by omega
          exact hdn _ (by rw [hstep]; exact ih)
    have hall_v : ∀ n m : ℤ, vertGrid (n, m) + v = vertGrid (n + n₀, m + m₀) := by
      have hx0 : ∀ n : ℤ, vertGrid (n, 0) + v = vertGrid (n + n₀, 0 + m₀) :=
        int_ind _ (by simpa using h00_v)
          (fun k ih => (hx_step k 0 ih).2.2.1)
          (fun k ih => hback_x k 0 ih)
      intro n
      exact int_ind _ (hx0 n)
        (fun k ih => (hx_step n k ih).2.2.2)
        (fun k ih => hback_y n k ih)
    intro ⟨n, m⟩
    have hvnm := hall_v n m
    have hs := hx_step n m hvnm
    exact ⟨hvnm, hs.1, hs.2.1⟩
  have hn0 : n₀ = 0 := ws_nonperiodic n₀ (fun n => (hshift (n, 0)).2.1.symm)
  have hm0 : m₀ = 0 := ws_nonperiodic m₀ (fun m => (hshift (0, m)).2.2.symm)
  rw [hn0, hm0] at h00_v
  simpa using h00_v

lemma hasFinitePrototiles_fibTiling : HasFinitePrototiles fibTiling := by
  classical
  refine ⟨Finset.univ.image proto4, ?_⟩
  rintro K ⟨p, rfl⟩
  exact ⟨proto4 (kindGrid p), Finset.mem_image_of_mem _ (Finset.mem_univ _), vertGrid p, rfl⟩

/-! ### 1D Uniform Recurrence of `ws` and 2D Repetitivity of `fibTiling` -/

-- Direct clean proof of 1D uniform recurrence of `ws`:
-- Define the finite critical set in [0, 1): for each j in 0..M, r_n + (j+1)*alpha crosses ℤ
-- iff r_n = Int.fract (-(j+1)*alpha) = 1 - Int.fract ((j+1)*alpha)!
lemma exists_min_gap_alpha (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ M + 1 →
        δ ≤ Int.fract ((k : ℝ) * alpha) ∧ Int.fract ((k : ℝ) * alpha) ≤ 1 - δ) ∧
      (∀ j k : ℕ, 1 ≤ j → j ≤ M + 1 → 1 ≤ k → k ≤ M + 1 → j ≠ k →
        δ ≤ |Int.fract ((j : ℝ) * alpha) - Int.fract ((k : ℝ) * alpha)|) := by
  have h1 : ∀ k : ℕ, 1 ≤ k → 0 < Int.fract ((k : ℝ) * alpha) ∧
      Int.fract ((k : ℝ) * alpha) < 1 := by
    intro k hk
    refine ⟨?_, Int.fract_lt_one _⟩
    have hne : Int.fract ((k : ℝ) * alpha) ≠ 0 := by
      intro hz
      rw [Int.fract_eq_zero_iff] at hz
      rcases hz with ⟨m, hm⟩
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have ha : (((m : ℚ) / (k : ℚ) : ℚ) : ℝ) = alpha := by
        push_cast; rw [div_eq_iff hk0]; linarith
      exact irrational_alpha ⟨(m : ℚ) / (k : ℚ), ha⟩
    exact lt_of_le_of_ne (Int.fract_nonneg _) hne.symm
  have h2 : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → j ≠ k →
      0 < |Int.fract ((j : ℝ) * alpha) - Int.fract ((k : ℝ) * alpha)| := by
    intro j k hj hk hjk
    apply abs_pos.mpr
    intro heq
    have hsub := sub_eq_zero.mpr heq
    have hint : ∃ m : ℤ, ((j : ℝ) - (k : ℝ)) * alpha = (m : ℝ) := by
      refine ⟨⌊(j : ℝ) * alpha⌋ - ⌊(k : ℝ) * alpha⌋, ?_⟩
      unfold Int.fract at hsub
      push_cast; linarith
    rcases hint with ⟨m, hm⟩
    have hne : (j : ℝ) - (k : ℝ) ≠ 0 := by
      exact_mod_cast (show (j : ℤ) - (k : ℤ) ≠ 0 by omega)
    have ha : (((m : ℚ) / ((j : ℤ) - (k : ℤ) : ℚ) : ℚ) : ℝ) = alpha := by
      push_cast; rw [div_eq_iff hne]; linarith
    exact irrational_alpha ⟨(m : ℚ) / ((j : ℤ) - (k : ℤ) : ℚ), ha⟩
  -- Build finite set of positive reals and take its minimum
  classical
  let S : Finset ℕ := Finset.Icc 1 (M + 1)
  let G1 : Finset ℝ := S.image (fun k : ℕ => min (Int.fract ((k : ℝ) * alpha))
    (1 - Int.fract ((k : ℝ) * alpha)))
  let G2 : Finset ℝ := ((S ×ˢ S).filter (fun p : ℕ × ℕ => p.1 ≠ p.2)).image
    (fun p : ℕ × ℕ => |Int.fract ((p.1 : ℝ) * alpha) - Int.fract ((p.2 : ℝ) * alpha)|)
  let G : Finset ℝ := insert (1 / 2 : ℝ) (G1 ∪ G2)
  have hGne : G.Nonempty := ⟨1 / 2, Finset.mem_insert_self _ _⟩
  refine ⟨G.min' hGne, ?_, ?_, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    simp only [G, Finset.mem_insert, Finset.mem_union, G1, G2, Finset.mem_image,
      Finset.mem_filter, Finset.mem_product, S, Finset.mem_Icc] at hx
    rcases hx with rfl | ⟨k, ⟨hk1, _⟩, rfl⟩ | ⟨⟨j, k⟩, ⟨⟨⟨hj1, _⟩, ⟨hk1, _⟩⟩, hjk⟩, rfl⟩
    · norm_num
    · exact lt_min (h1 k hk1).1 (sub_pos.mpr (h1 k hk1).2)
    · exact h2 j k hj1 hk1 hjk
  · exact Finset.min'_le G (1 / 2) (Finset.mem_insert_self _ _)
  · intro k hk1 hk2
    have hm : min (Int.fract ((k : ℝ) * alpha)) (1 - Int.fract ((k : ℝ) * alpha)) ∈ G := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    have hle := Finset.min'_le G _ hm
    exact ⟨le_trans hle (min_le_left _ _), by linarith [le_trans hle (min_le_right _ _)]⟩
  · intro j k hj1 hj2 hk1 hk2 hjk
    have hm : |Int.fract ((j : ℝ) * alpha) - Int.fract ((k : ℝ) * alpha)| ∈ G := by
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨(j, k), ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, Finset.mem_Icc.mpr ⟨hk1, hk2⟩⟩, hjk⟩
    exact Finset.min'_le G _ hm

lemma ws_match_of_fract_interval {M : ℕ} {δ : ℝ} (_hδ0 : 0 < δ)
    (h1 : ∀ k : ℕ, 1 ≤ k → k ≤ M + 1 →
      δ ≤ Int.fract ((k : ℝ) * alpha) ∧ Int.fract ((k : ℝ) * alpha) ≤ 1 - δ)
    (h2 : ∀ j k : ℕ, 1 ≤ j → j ≤ M + 1 → 1 ≤ k → k ≤ M + 1 → j ≠ k →
      δ ≤ |Int.fract ((j : ℝ) * alpha) - Int.fract ((k : ℝ) * alpha)|)
    (n₁ : ℤ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ δ ≤ b - a ∧
      ∀ n₂ : ℤ, a ≤ Int.fract (((n₂ : ℝ) + 1) * alpha) →
        Int.fract (((n₂ : ℝ) + 1) * alpha) < b →
        ∀ j : ℕ, j < M → ws (n₂ + (j : ℤ)) = ws (n₁ + (j : ℤ)) := by
  -- Every critical point 1 - fract (k * alpha) for 1 ≤ k ≤ M+1 partitions [0, 1) into
  -- half-open intervals of length ≥ δ; pick the unique interval containing r₁!
  set r₁ := Int.fract (((n₁ : ℝ) + 1) * alpha)
  have hr₁0 : 0 ≤ r₁ := Int.fract_nonneg _
  have hr₁1 : r₁ < 1 := Int.fract_lt_one _
  classical
  let crit : Finset ℝ :=
    (Finset.Icc 1 (M + 1)).image (fun k : ℕ => 1 - Int.fract ((k : ℝ) * alpha))
  let Lset : Finset ℝ := insert 0 (crit.filter (· ≤ r₁))
  let Rset : Finset ℝ := insert 1 (crit.filter (r₁ < ·))
  have hLne : Lset.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hRne : Rset.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set a := Lset.max' hLne
  set b := Rset.min' hRne
  have ha0 : 0 ≤ a := Finset.le_max' Lset 0 (Finset.mem_insert_self _ _)
  have har : a ≤ r₁ := by
    rw [Finset.max'_le_iff]
    intro x hx
    simp only [Lset, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, hxr⟩
    · exact hr₁0
    · exact hxr
  have hrb : r₁ < b := by
    rw [Finset.lt_min'_iff]
    intro x hx
    simp only [Rset, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨_, hrx⟩
    · exact hr₁1
    · exact hrx
  have hb1 : b ≤ 1 := Finset.min'_le Rset 1 (Finset.mem_insert_self _ _)
  have hgap : δ ≤ b - a := by
    have ha_mem : a ∈ Lset := Finset.max'_mem Lset hLne
    have hb_mem : b ∈ Rset := Finset.min'_mem Rset hRne
    simp only [Lset, Rset, Finset.mem_insert, Finset.mem_filter, crit, Finset.mem_image,
      Finset.mem_Icc] at ha_mem hb_mem
    rcases ha_mem with ha0' | ⟨⟨j, ⟨hj1, hj2⟩, hja⟩, _⟩ <;>
      rcases hb_mem with hb1' | ⟨⟨k, ⟨hk1, hk2⟩, hkb⟩, _⟩
    · have : δ ≤ 1 := by
        have := (h1 1 le_rfl (by omega)).1
        linarith [(h1 1 le_rfl (by omega)).2]
      linarith
    · rw [ha0', ← hkb]; linarith [(h1 k hk1 hk2).2]
    · rw [hb1', ← hja]; linarith [(h1 j hj1 hj2).1]
    · have hlt : 1 - Int.fract ((j : ℝ) * alpha) < 1 - Int.fract ((k : ℝ) * alpha) := by
        rw [hja, hkb]; exact lt_of_le_of_lt har hrb
      have hjk : j ≠ k := by intro h; subst h; linarith
      have hd := h2 j k hj1 hj2 hk1 hk2 hjk
      have hpos : 0 < Int.fract ((j : ℝ) * alpha) - Int.fract ((k : ℝ) * alpha) := by linarith
      rw [abs_of_pos hpos] at hd
      rw [← hja, ← hkb]; linarith
  refine ⟨a, b, ha0, lt_of_le_of_lt har hrb, hb1, hgap, ?_⟩
  intro n₂ hn₂a hn₂b j hj
  -- Show ⌊r₂ + k*alpha⌋ = ⌊r₁ + k*alpha⌋ for all k ∈ {j, j+1}
  have hfl_eq : ∀ k : ℕ, k ≤ M + 1 →
      ⌊Int.fract (((n₂ : ℝ) + 1) * alpha) + (k : ℝ) * alpha⌋ =
      ⌊r₁ + (k : ℝ) * alpha⌋ := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Int.floor_eq_zero_iff.mpr ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          Int.floor_eq_zero_iff.mpr ⟨hr₁0, hr₁1⟩]
    · have hk1 : 1 ≤ k := by omega
      have hck : 1 - Int.fract ((k : ℝ) * alpha) ∈ crit := by
        simp only [crit, Finset.mem_image, Finset.mem_Icc]
        exact ⟨k, ⟨hk1, hk⟩, rfl⟩
      have hdecomp : ∀ r : ℝ, 0 ≤ r → r < 1 →
          ⌊r + (k : ℝ) * alpha⌋ = ⌊(k : ℝ) * alpha⌋ +
            if r < 1 - Int.fract ((k : ℝ) * alpha) then 0 else 1 := by
        intro r hr0 hr1
        have heq : r + (k : ℝ) * alpha =
            (r + Int.fract ((k : ℝ) * alpha)) + (⌊(k : ℝ) * alpha⌋ : ℝ) := by
          linarith [Int.floor_add_fract ((k : ℝ) * alpha)]
        rw [heq, Int.floor_add_intCast, add_comm]
        congr 1
        split_ifs with hlt
        · rw [Int.floor_eq_zero_iff]
          exact ⟨by linarith [Int.fract_nonneg ((k : ℝ) * alpha)], by linarith⟩
        · rw [Int.floor_eq_iff]; norm_num
          exact ⟨by linarith, by linarith [Int.fract_lt_one ((k : ℝ) * alpha)]⟩
      rw [hdecomp _ (Int.fract_nonneg _) (Int.fract_lt_one _), hdecomp r₁ hr₁0 hr₁1]
      congr 1
      by_cases hcase : r₁ < 1 - Int.fract ((k : ℝ) * alpha)
      · have hble : b ≤ 1 - Int.fract ((k : ℝ) * alpha) :=
          Finset.min'_le Rset _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hck, hcase⟩))
        have hr2lt : Int.fract (((n₂ : ℝ) + 1) * alpha) < 1 - Int.fract ((k : ℝ) * alpha) :=
          lt_of_lt_of_le hn₂b hble
        simp [hcase, hr2lt]
      · have hle : 1 - Int.fract ((k : ℝ) * alpha) ≤ r₁ := not_lt.mp hcase
        have hale : 1 - Int.fract ((k : ℝ) * alpha) ≤ a :=
          Finset.le_max' Lset _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hck, hle⟩))
        have hr2ge : ¬ Int.fract (((n₂ : ℝ) + 1) * alpha) < 1 - Int.fract ((k : ℝ) * alpha) :=
          not_lt.mpr (le_trans hale hn₂a)
        simp [hcase, hr2ge]
  -- Deduce ws (n₂ + j) = ws (n₁ + j)
  have hwsInt_eq : wsInt (n₂ + (j : ℤ)) = wsInt (n₁ + (j : ℤ)) := by
    unfold wsInt cFib
    have hsplit : ∀ (n : ℤ) (k : ℕ),
        ⌊(((n + (k : ℤ) : ℤ) : ℝ) + 1) * alpha⌋ =
        ⌊((n : ℝ) + 1) * alpha⌋ + ⌊Int.fract (((n : ℝ) + 1) * alpha) + (k : ℝ) * alpha⌋ := by
      intro n k
      have heq : (((n + (k : ℤ) : ℤ) : ℝ) + 1) * alpha =
          (Int.fract (((n : ℝ) + 1) * alpha) + (k : ℝ) * alpha) +
            (⌊((n : ℝ) + 1) * alpha⌋ : ℝ) := by
        push_cast; linarith [Int.floor_add_fract (((n : ℝ) + 1) * alpha)]
      rw [heq, Int.floor_add_intCast, add_comm]
    have ha1 : (n₂ + (j : ℤ)) + 1 = n₂ + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    have ha2 : (n₁ + (j : ℤ)) + 1 = n₁ + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [ha1, ha2, hsplit n₂ (j + 1), hsplit n₂ j, hsplit n₁ (j + 1), hsplit n₁ j]
    have hA := hfl_eq (j + 1) (by omega)
    have hB := hfl_eq j (by omega)
    change ⌊((n₂ : ℝ) + 1) * alpha⌋ +
        ⌊Int.fract (((n₂ : ℝ) + 1) * alpha) + ((j + 1 : ℕ) : ℝ) * alpha⌋ -
        (⌊((n₂ : ℝ) + 1) * alpha⌋ +
          ⌊Int.fract (((n₂ : ℝ) + 1) * alpha) + (j : ℝ) * alpha⌋) =
      ⌊((n₁ : ℝ) + 1) * alpha⌋ + ⌊r₁ + ((j + 1 : ℕ) : ℝ) * alpha⌋ -
        (⌊((n₁ : ℝ) + 1) * alpha⌋ + ⌊r₁ + (j : ℝ) * alpha⌋)
    omega
  unfold ws; rw [hwsInt_eq]

lemma dirichlet_small_step {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 1 ≤ d ∧ (Int.fract ((d : ℝ) * alpha) < ε ∨
      1 - Int.fract ((d : ℝ) * alpha) < ε) := by
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / ε)
  have hQ_pos : 0 < Q := by
    have : (0 : ℝ) < (Q : ℝ) := lt_trans (by positivity) hQ
    exact_mod_cast this
  let bucket : Fin (Q + 1) → Fin Q := fun i =>
    ⟨min (Q - 1) ⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * alpha)⌋.toNat, by
      have := min_le_left (Q - 1) ⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * alpha)⌋.toNat
      omega⟩
  have hlt : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hbij⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hlt
  have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  -- WLOG i.val < j.val
  have hex : ∃ p q : ℕ, p < q ∧
      |Int.fract ((q : ℝ) * alpha) - Int.fract ((p : ℝ) * alpha)| < ε := by
    have hdiff_lt : ∀ (a b : Fin (Q + 1)), bucket a = bucket b →
        |Int.fract ((b.val : ℝ) * alpha) - Int.fract ((a.val : ℝ) * alpha)| < ε := by
      intro a b hab
      have hba : ⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * alpha)⌋.toNat < Q := by
        have hltQ : (Q : ℝ) * Int.fract ((a.val : ℝ) * alpha) < (Q : ℝ) := by
          have h1 := Int.fract_lt_one ((a.val : ℝ) * alpha)
          have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
          nlinarith
        have hfl : ⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * alpha)⌋ < (Q : ℤ) :=
          Int.floor_lt.mpr hltQ
        omega
      have hbb : ⌊(Q : ℝ) * Int.fract ((b.val : ℝ) * alpha)⌋.toNat < Q := by
        have hltQ : (Q : ℝ) * Int.fract ((b.val : ℝ) * alpha) < (Q : ℝ) := by
          have h1 := Int.fract_lt_one ((b.val : ℝ) * alpha)
          have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
          nlinarith
        have hfl : ⌊(Q : ℝ) * Int.fract ((b.val : ℝ) * alpha)⌋ < (Q : ℤ) :=
          Int.floor_lt.mpr hltQ
        omega
      have hveq : (bucket a).val = (bucket b).val := congrArg Fin.val hab
      simp only [bucket] at hveq
      rw [min_eq_right (by omega), min_eq_right (by omega)] at hveq
      have hnn_a : 0 ≤ ⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * alpha)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))
      have hnn_b : 0 ≤ ⌊(Q : ℝ) * Int.fract ((b.val : ℝ) * alpha)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg _))
      have hfl_eq : ⌊(Q : ℝ) * Int.fract ((a.val : ℝ) * alpha)⌋ =
          ⌊(Q : ℝ) * Int.fract ((b.val : ℝ) * alpha)⌋ := by omega
      have ha1 := Int.floor_le ((Q : ℝ) * Int.fract ((a.val : ℝ) * alpha))
      have ha2 := Int.lt_floor_add_one ((Q : ℝ) * Int.fract ((a.val : ℝ) * alpha))
      have hb1 := Int.floor_le ((Q : ℝ) * Int.fract ((b.val : ℝ) * alpha))
      have hb2 := Int.lt_floor_add_one ((Q : ℝ) * Int.fract ((b.val : ℝ) * alpha))
      rw [hfl_eq] at ha1 ha2
      have hQ' : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
      have hmul : (Q : ℝ) * |Int.fract ((b.val : ℝ) * alpha) -
          Int.fract ((a.val : ℝ) * alpha)| < 1 := by
        rw [← abs_of_pos hQ', ← abs_mul, abs_lt]
        have : (Q : ℝ) * (Int.fract ((b.val : ℝ) * alpha) - Int.fract ((a.val : ℝ) * alpha)) =
            (Q : ℝ) * Int.fract ((b.val : ℝ) * alpha) -
            (Q : ℝ) * Int.fract ((a.val : ℝ) * alpha) := by ring
        rw [this]
        constructor <;> linarith
      have h1Q : 1 / (Q : ℝ) < ε := by
        rw [div_lt_iff₀ hQ']
        have := (div_lt_iff₀ hε).mp hQ
        linarith
      have hdiv : |Int.fract ((b.val : ℝ) * alpha) - Int.fract ((a.val : ℝ) * alpha)| <
          1 / (Q : ℝ) := by
        rw [lt_div_iff₀ hQ']; linarith
      exact lt_trans hdiv h1Q
    rcases lt_or_gt_of_ne hval_ne with hlt' | hgt'
    · exact ⟨i.val, j.val, hlt', hdiff_lt i j hbij⟩
    · exact ⟨j.val, i.val, hgt', hdiff_lt j i hbij.symm⟩
  rcases hex with ⟨p, q, hpq, hdiff⟩
  refine ⟨q - p, by omega, ?_⟩
  have hqp : ((q - p : ℕ) : ℝ) * alpha = (q : ℝ) * alpha - (p : ℝ) * alpha := by
    have : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub (le_of_lt hpq)
    rw [this]; ring
  set fq := Int.fract ((q : ℝ) * alpha)
  set fp := Int.fract ((p : ℝ) * alpha)
  have hsub : ((q - p : ℕ) : ℝ) * alpha =
      (fq - fp) + ((⌊(q : ℝ) * alpha⌋ - ⌊(p : ℝ) * alpha⌋ : ℤ) : ℝ) := by
    rw [hqp]; push_cast
    linarith [Int.floor_add_fract ((q : ℝ) * alpha), Int.floor_add_fract ((p : ℝ) * alpha)]
  have hfr : Int.fract (((q - p : ℕ) : ℝ) * alpha) = Int.fract (fq - fp) := by
    rw [hsub, Int.fract_add_intCast]
  rw [hfr]
  have hfq0 : 0 ≤ fq := Int.fract_nonneg _
  have hfq1 : fq < 1 := Int.fract_lt_one _
  have hfp0 : 0 ≤ fp := Int.fract_nonneg _
  have hfp1 : fp < 1 := Int.fract_lt_one _
  by_cases hle : fp ≤ fq
  · left
    have hfl0 : ⌊fq - fp⌋ = 0 := by
      rw [Int.floor_eq_zero_iff]
      exact ⟨sub_nonneg.mpr hle, by linarith⟩
    have hfr0 : Int.fract (fq - fp) = fq - fp := by
      unfold Int.fract; rw [hfl0]; push_cast; ring
    rw [hfr0]
    rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdiff
  · right
    have hlt' : fq < fp := not_le.mp hle
    have hfl1 : ⌊fq - fp⌋ = -1 := by
      rw [Int.floor_eq_iff]; push_cast
      exact ⟨by linarith, by linarith⟩
    have hfr1 : Int.fract (fq - fp) = fq - fp + 1 := by
      unfold Int.fract; rw [hfl1]; push_cast; ring
    rw [hfr1]
    rw [abs_of_neg (sub_neg.mpr hlt')] at hdiff
    linarith

lemma fract_step_hits_interval {δ : ℝ} (_hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d)
    (hstep : Int.fract ((d : ℝ) * alpha) < δ / 2 ∨ 1 - Int.fract ((d : ℝ) * alpha) < δ / 2) :
    ∃ N : ℕ, ∀ (a b : ℝ), 0 ≤ a → b ≤ 1 → δ ≤ b - a →
      ∀ n₂ : ℤ, ∃ k : ℕ, k ≤ N ∧
        a ≤ Int.fract ((((n₂ + (k * d : ℕ) : ℤ) : ℝ) + 1) * alpha) ∧
        Int.fract ((((n₂ + (k * d : ℕ) : ℤ) : ℝ) + 1) * alpha) < b := by
  have hd_pos : 0 < Int.fract ((d : ℝ) * alpha) ∧ Int.fract ((d : ℝ) * alpha) < 1 := by
    refine ⟨?_, Int.fract_lt_one _⟩
    have hne : Int.fract ((d : ℝ) * alpha) ≠ 0 := by
      intro hz
      rw [Int.fract_eq_zero_iff] at hz
      rcases hz with ⟨m, hm⟩
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have ha : (((m : ℚ) / (d : ℚ) : ℚ) : ℝ) = alpha := by
        push_cast; rw [div_eq_iff hd0]; linarith
      exact irrational_alpha ⟨(m : ℚ) / (d : ℚ), ha⟩
    exact lt_of_le_of_ne (Int.fract_nonneg _) hne.symm
  rcases hstep with hs_pos | hs_neg
  · set s := Int.fract ((d : ℝ) * alpha)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
    refine ⟨N, fun a b ha0 hb1 hba n₂ => ?_⟩
    set r0 := Int.fract (((n₂ : ℝ) + 1) * alpha)
    have hr0 : 0 ≤ r0 := Int.fract_nonneg _
    have hr1 : r0 < 1 := Int.fract_lt_one _
    -- Target t ∈ [a, b) with r0 ≤ t < r0 + 1: choose t = a if r0 ≤ a else a + 1!
    set t : ℝ := if r0 ≤ a then a else a + 1
    have ht_ge : r0 ≤ t := by
      dsimp [t]; split_ifs with h; exact h; linarith
    have ht_lt : t < r0 + 1 := by
      dsimp [t]; split_ifs with h <;> linarith
    set k : ℕ := ⌈(t - r0) / s⌉₊
    have hk_le : k ≤ N := by
      have h1 : (t - r0) / s < 1 / s := by
        rw [div_lt_div_iff_of_pos_right hd_pos.1]; linarith
      have h2 : (k : ℝ) < 1 / s + 1 := by
        have hlt := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ht_ge) (le_of_lt hd_pos.1))
        linarith
      have h3 : 1 / s + 1 ≤ 2 / s := by
        have hinv : 1 ≤ 1 / s := (one_le_div hd_pos.1).mpr (le_of_lt hd_pos.2)
        have h2s : 2 / s = 1 / s + 1 / s := by ring
        linarith
      have h4 : (k : ℝ) < (N : ℝ) := lt_of_lt_of_le h2 (le_trans h3 (le_of_lt hN))
      exact_mod_cast (le_of_lt h4)
    have hks_ge : t ≤ r0 + (k : ℝ) * s := by
      have h1 := Nat.le_ceil ((t - r0) / s)
      have h2 := (div_le_iff₀ hd_pos.1).mp h1
      linarith
    have hks_lt : r0 + (k : ℝ) * s < t + s := by
      by_cases hk0 : k = 0
      · have htr : t - r0 ≤ 0 := by
          have := Nat.ceil_eq_zero.mp hk0
          rcases div_nonpos_iff.mp this with ⟨_, h2⟩ | ⟨h1, _⟩
          · linarith [hd_pos.1]
          · exact h1
        rw [hk0]; simp; linarith [hd_pos.1]
      · have h3 : ((k : ℝ) - 1) * s < t - r0 := by
          have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          have hsub : (k - 1 : ℕ) < ⌈(t - r0) / s⌉₊ := by omega
          have h4 := Nat.lt_ceil.mp hsub
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h4
          exact (lt_div_iff₀ hd_pos.1).mp h4
        linarith
    have hfract_eq : Int.fract ((((n₂ + (k * d : ℕ) : ℤ) : ℝ) + 1) * alpha) =
        Int.fract (r0 + (k : ℝ) * s) := by
      have heq : ((((n₂ + (k * d : ℕ) : ℤ) : ℝ) + 1) * alpha) =
          (r0 + (k : ℝ) * s) +
          ((⌊((n₂ : ℝ) + 1) * alpha⌋ + (k : ℤ) * ⌊(d : ℝ) * alpha⌋ : ℤ) : ℝ) := by
        push_cast
        have hA := Int.floor_add_fract (((n₂ : ℝ) + 1) * alpha)
        have hB := Int.floor_add_fract ((d : ℝ) * alpha)
        nlinarith
      rw [heq, Int.fract_add_intCast]
    refine ⟨k, hk_le, ?_⟩
    rw [hfract_eq]
    by_cases hcase : r0 ≤ a
    · have ht_eq : t = a := if_pos hcase
      rw [ht_eq] at hks_ge hks_lt
      have hfl0 : ⌊r0 + (k : ℝ) * s⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]; exact ⟨by linarith, by linarith⟩
      have hfr0 : Int.fract (r0 + (k : ℝ) * s) = r0 + (k : ℝ) * s := by
        unfold Int.fract; rw [hfl0]; push_cast; ring
      rw [hfr0]
      exact ⟨hks_ge, by linarith⟩
    · have ht_eq : t = a + 1 := if_neg hcase
      rw [ht_eq] at hks_ge hks_lt
      have hfl1 : ⌊r0 + (k : ℝ) * s⌋ = 1 := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hfr1 : Int.fract (r0 + (k : ℝ) * s) = r0 + (k : ℝ) * s - 1 := by
        unfold Int.fract; rw [hfl1]; push_cast; ring
      rw [hfr1]
      exact ⟨by linarith, by linarith⟩
  · -- Symmetric downward step of size s = 1 - fract (d * alpha) ∈ (0, δ/2)
    set s := 1 - Int.fract ((d : ℝ) * alpha)
    have hs_pos : 0 < s := sub_pos.mpr hd_pos.2
    have hs_lt1 : s < 1 := by linarith [hd_pos.1]
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
    refine ⟨N, fun a b ha0 hb1 hba n₂ => ?_⟩
    set r0 := Int.fract (((n₂ : ℝ) + 1) * alpha)
    have hr0 : 0 ≤ r0 := Int.fract_nonneg _
    have hr1 : r0 < 1 := Int.fract_lt_one _
    -- Step downwards by s: target t = b - s/2 (if b - s/2 ≤ r0) else b - s/2 - 1
    -- Even cleaner: hit [a, b) from ABOVE! Pick target u = b - δ/2 (so u - s ≥ a and u < b)!
    -- Actually target t_hi = b if r0 ≥ b else b - 1, wait: we want r0 - k*s ∈ [a, b) (mod 1)!
    -- Let m_target = if a < r0 then r0 - a else r0 + 1 - a ∈ (0, 1]!
    -- Wait: take k = ⌊(r0 - a) / s⌋ if a ≤ r0? Careful: if r0 ∈ [a, b), k = 0 works immediately!
    by_cases h0 : a ≤ r0 ∧ r0 < b
    · refine ⟨0, Nat.zero_le N, ?_, ?_⟩
      · simpa [r0] using h0.1
      · simpa [r0] using h0.2
    · -- Choose target ceiling u ∈ (r0 - 1, r0]: if r0 ≥ b then u = b else u = b - 1!
      -- Wait: since ¬(a ≤ r0 ∧ r0 < b), either r0 < a or b ≤ r0!
      -- In both cases, target interval in (r0 - 1, r0) is:
      --   if b ≤ r0: [a, b) ⊆ [0, r0]
      --   if r0 < a: [a - 1, b - 1) ⊆ [r0 - 1, r0)!
      set u : ℝ := if b ≤ r0 then b else b - 1
      have hu_lt : u ≤ r0 := by
        dsimp [u]; split_ifs with h
        · exact h
        · linarith
      have hu_gt : r0 - 1 < u := by
        dsimp [u]; split_ifs with h
        · linarith
        · have hrlt : r0 < a := by
            by_contra hge; exact h0 ⟨not_lt.mp hge, not_le.mp h⟩
          linarith
      -- Choose k = ⌊(r0 - u) / s⌋₊ + 1 so r0 - k * s < u and r0 - k * s ≥ u - s > a (mod 1).
      set k : ℕ := ⌊(r0 - u) / s⌋₊ + 1
      have hk_le : k ≤ N := by
        have h1 : (r0 - u) / s < 1 / s := by
          rw [div_lt_div_iff_of_pos_right hs_pos]; linarith
        have h2 : (k : ℝ) ≤ (r0 - u) / s + 1 := by
          simp only [k, Nat.cast_add, Nat.cast_one]
          linarith [Nat.floor_le (div_nonneg (sub_nonneg.mpr hu_lt) (le_of_lt hs_pos))]
        have h3 : 1 / s + 1 ≤ 2 / s := by
          have hinv : 1 ≤ 1 / s := (one_le_div hs_pos).mpr (le_of_lt hs_lt1)
          have h2s : 2 / s = 1 / s + 1 / s := by ring
          linarith
        have h4 : (k : ℝ) < (N : ℝ) := lt_of_lt_of_le (by linarith) (le_trans h3 (le_of_lt hN))
        exact_mod_cast (le_of_lt h4)
      have hks_lt : r0 - (k : ℝ) * s < u := by
        have h1 := Nat.lt_floor_add_one ((r0 - u) / s)
        have h2 : (r0 - u) < (k : ℝ) * s := by
          have := (div_lt_iff₀ hs_pos).mp h1
          simpa [k] using this
        linarith
      have hks_ge : u - s ≤ r0 - (k : ℝ) * s := by
        have h1 := Nat.floor_le (div_nonneg (sub_nonneg.mpr hu_lt) (le_of_lt hs_pos))
        have h2 : ((k : ℝ) - 1) * s ≤ r0 - u := by
          have := (le_div_iff₀ hs_pos).mp h1
          simp only [k, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          linarith
        linarith
      have hfract_eq : Int.fract ((((n₂ + (k * d : ℕ) : ℤ) : ℝ) + 1) * alpha) =
          Int.fract (r0 - (k : ℝ) * s) := by
        have heq : ((((n₂ + (k * d : ℕ) : ℤ) : ℝ) + 1) * alpha) =
            (r0 - (k : ℝ) * s) +
            ((⌊((n₂ : ℝ) + 1) * alpha⌋ + (k : ℤ) * (⌊(d : ℝ) * alpha⌋ + 1) : ℤ) : ℝ) := by
          push_cast
          have hA := Int.floor_add_fract (((n₂ : ℝ) + 1) * alpha)
          have hB := Int.floor_add_fract ((d : ℝ) * alpha)
          nlinarith
        rw [heq, Int.fract_add_intCast]
      refine ⟨k, hk_le, ?_⟩
      rw [hfract_eq]
      by_cases hcase : b ≤ r0
      · have hu_eq : u = b := if_pos hcase
        rw [hu_eq] at hks_lt hks_ge
        have hfl0 : ⌊r0 - (k : ℝ) * s⌋ = 0 := by
          rw [Int.floor_eq_zero_iff]; exact ⟨by linarith, by linarith⟩
        have hfr0 : Int.fract (r0 - (k : ℝ) * s) = r0 - (k : ℝ) * s := by
          unfold Int.fract; rw [hfl0]; push_cast; ring
        rw [hfr0]
        exact ⟨by linarith, hks_lt⟩
      · have hu_eq : u = b - 1 := if_neg hcase
        rw [hu_eq] at hks_lt hks_ge
        have hfl1 : ⌊r0 - (k : ℝ) * s⌋ = -1 := by
          rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
        have hfr1 : Int.fract (r0 - (k : ℝ) * s) = r0 - (k : ℝ) * s + 1 := by
          unfold Int.fract; rw [hfl1]; push_cast; ring
        rw [hfr1]
        exact ⟨by linarith, by linarith⟩

lemma ws_uniform_recurrent (M : ℕ) :
    ∃ K : ℕ, ∀ n₁ n₂ : ℤ, ∃ n' : ℤ, n₂ ≤ n' ∧ n' ≤ n₂ + (K : ℤ) ∧
      ∀ j : ℕ, j < M → ws (n' + (j : ℤ)) = ws (n₁ + (j : ℤ)) := by
  obtain ⟨δ, hδ0, _, h1, h2⟩ := exists_min_gap_alpha M
  obtain ⟨d, hd, hstep⟩ := dirichlet_small_step (half_pos hδ0)
  obtain ⟨N, hN⟩ := fract_step_hits_interval hδ0 hd hstep
  refine ⟨N * d, fun n₁ n₂ => ?_⟩
  obtain ⟨a, b, ha0, _, hb1, hba, hmatch⟩ := ws_match_of_fract_interval hδ0 h1 h2 n₁
  obtain ⟨k, hkN, hka, hkb⟩ := hN a b ha0 hb1 hba n₂
  refine ⟨n₂ + ((k * d : ℕ) : ℤ), by omega, ?_, hmatch _ hka hkb⟩
  have : k * d ≤ N * d := Nat.mul_le_mul_right d hkN
  omega

lemma isRepetitive_fibTiling : IsRepetitive fibTiling := by
  intro r hr
  -- Choose grid half-width L so that any tile intersecting ball x r lies in [nx - L, nx + L]^2
  obtain ⟨L, hL⟩ := exists_nat_gt ((4 / (Real.sqrt 3 - 1)) * (r + 2) + 2)
  obtain ⟨K, hK⟩ := ws_uniform_recurrent (2 * L + 1)
  have hc : 0 < Real.sqrt 3 - 1 := by linarith [sqrt3_bounds.1]
  refine ⟨3 * ((K : ℝ) + 4), by positivity, fun x y => ?_⟩
  set zx := phiHomeo.symm x
  set zy := phiHomeo.symm y
  set nx : ℤ := ⌊zx.1⌋
  set mx : ℤ := ⌊zx.2⌋
  set ny : ℤ := ⌊zy.1⌋
  set my : ℤ := ⌊zy.2⌋
  obtain ⟨n', hn'1, hn'2, hwn⟩ := hK (nx - (L : ℤ)) (ny - (L : ℤ))
  obtain ⟨m', hm'1, hm'2, hwm⟩ := hK (mx - (L : ℤ)) (my - (L : ℤ))
  set nx' : ℤ := n' + (L : ℤ)
  set mx' : ℤ := m' + (L : ℤ)
  set t : Plane := vertGrid (nx', mx') - vertGrid (nx, mx)
  -- Key block translation lemma: for |n - nx| ≤ L and |m - mx| ≤ L,
  -- translateTile t (tileGrid (n, m)) = tileGrid (n - nx + nx', m - mx + mx')!
  have hshift_x : ∀ j : ℕ, j ≤ 2 * L + 1 →
      xVert (n' + (j : ℤ)) - xVert (nx - (L : ℤ) + (j : ℤ)) = xVert nx' - xVert nx := by
    -- First show constant difference across j ∈ [0, 2L+1]
    have hconst : ∀ j : ℕ, j ≤ 2 * L + 1 →
        xVert (n' + (j : ℤ)) - xVert (nx - (L : ℤ) + (j : ℤ)) =
        xVert n' - xVert (nx - (L : ℤ)) := by
      intro j hj
      induction j with
      | zero => simp
      | succ s ih =>
        have hws := hwn s (by omega)
        have ha : n' + ((s + 1 : ℕ) : ℤ) = (n' + (s : ℤ)) + 1 := by push_cast; ring
        have hb : nx - (L : ℤ) + ((s + 1 : ℕ) : ℤ) = (nx - (L : ℤ) + (s : ℤ)) + 1 := by
          push_cast; ring
        rw [ha, hb, xVert_step, xVert_step, hws]
        have := ih (by omega)
        calc xVert (n' + (s : ℤ)) + edgeH (ws (nx - (L : ℤ) + (s : ℤ))) -
              (xVert (nx - (L : ℤ) + (s : ℤ)) + edgeH (ws (nx - (L : ℤ) + (s : ℤ))))
            = xVert (n' + (s : ℤ)) - xVert (nx - (L : ℤ) + (s : ℤ)) := by abel
          _ = xVert n' - xVert (nx - (L : ℤ)) := this
    intro j hj
    have hL_eq := hconst L (by omega)
    have hnx_eq : nx - (L : ℤ) + (L : ℤ) = nx := by ring
    rw [hnx_eq] at hL_eq
    rw [hconst j hj, ← hL_eq]
  have hshift_y : ∀ j : ℕ, j ≤ 2 * L + 1 →
      yVert (m' + (j : ℤ)) - yVert (mx - (L : ℤ) + (j : ℤ)) = yVert mx' - yVert mx := by
    have hconst : ∀ j : ℕ, j ≤ 2 * L + 1 →
        yVert (m' + (j : ℤ)) - yVert (mx - (L : ℤ) + (j : ℤ)) =
        yVert m' - yVert (mx - (L : ℤ)) := by
      intro j hj
      induction j with
      | zero => simp
      | succ s ih =>
        have hws := hwm s (by omega)
        have ha : m' + ((s + 1 : ℕ) : ℤ) = (m' + (s : ℤ)) + 1 := by push_cast; ring
        have hb : mx - (L : ℤ) + ((s + 1 : ℕ) : ℤ) = (mx - (L : ℤ) + (s : ℤ)) + 1 := by
          push_cast; ring
        rw [ha, hb, yVert_step, yVert_step, hws]
        have := ih (by omega)
        calc yVert (m' + (s : ℤ)) + edgeV (ws (mx - (L : ℤ) + (s : ℤ))) -
              (yVert (mx - (L : ℤ) + (s : ℤ)) + edgeV (ws (mx - (L : ℤ) + (s : ℤ))))
            = yVert (m' + (s : ℤ)) - yVert (mx - (L : ℤ) + (s : ℤ)) := by abel
          _ = yVert m' - yVert (mx - (L : ℤ)) := this
    intro j hj
    have hL_eq := hconst L (by omega)
    have hmx_eq : mx - (L : ℤ) + (L : ℤ) = mx := by ring
    rw [hmx_eq] at hL_eq
    rw [hconst j hj, ← hL_eq]
  have htile_trans : ∀ n m : ℤ,
      nx - (L : ℤ) ≤ n → n ≤ nx + (L : ℤ) →
      mx - (L : ℤ) ≤ m → m ≤ mx + (L : ℤ) →
      translateTile t (tileGrid (n, m)) = tileGrid (n - nx + nx', m - mx + mx') := by
    intro n m hn1 hn2 hm1 hm2
    set jn : ℕ := (n - (nx - (L : ℤ))).toNat
    set jm : ℕ := (m - (mx - (L : ℤ))).toNat
    have hjn_lt : jn < 2 * L + 1 := by omega
    have hjm_lt : jm < 2 * L + 1 := by omega
    have hn_eq : n = nx - (L : ℤ) + (jn : ℤ) := by omega
    have hm_eq : m = mx - (L : ℤ) + (jm : ℤ) := by omega
    have hn'_eq : n - nx + nx' = n' + (jn : ℤ) := by omega
    have hm'_eq : m - mx + mx' = m' + (jm : ℤ) := by omega
    have hv_eq : vertGrid (n, m) + t = vertGrid (n - nx + nx', m - mx + mx') := by
      have hx_e := hshift_x jn (by omega)
      have hy_e := hshift_y jm (by omega)
      rw [← hn_eq, ← hn'_eq] at hx_e
      rw [← hm_eq, ← hm'_eq] at hy_e
      unfold t vertGrid
      calc xVert n + yVert m + (xVert nx' + yVert mx' - (xVert nx + yVert mx))
          = xVert n + (xVert nx' - xVert nx) + (yVert m + (yVert mx' - yVert mx)) := by abel
        _ = xVert n + (xVert (n - nx + nx') - xVert n) +
            (yVert m + (yVert (m - mx + mx') - yVert m)) := by rw [← hx_e, ← hy_e]
        _ = xVert (n - nx + nx') + yVert (m - mx + mx') := by abel
    have hkind : kindGrid (n - nx + nx', m - mx + mx') = kindGrid (n, m) := by
      unfold kindGrid
      rw [hn'_eq, hm'_eq, hn_eq, hm_eq, hwn jn hjn_lt, hwm jm hjm_lt]
    unfold tileGrid
    rw [hkind]
    unfold kindGrid
    rw [proto4_pairIdx, translateTile_parallelogram, translateTile_parallelogram,
      translateTile_parallelogram, zero_add, zero_add, hv_eq]
  -- Helper: any tile intersecting ball x r lies inside the (2L+1)x(2L+1) block around (nx, mx)
  have hball_in_block : ∀ (n m : ℤ),
      (tileGrid (n, m) ∩ Metric.ball x r).Nonempty →
      nx - (L : ℤ) ≤ n ∧ n ≤ nx + (L : ℤ) ∧
      mx - (L : ℤ) ≤ m ∧ m ≤ mx + (L : ℤ) := by
    rintro n m ⟨q, hq_tile, hq_ball⟩
    rw [tileGrid_eq_image] at hq_tile
    rcases hq_tile with ⟨z, hz, rfl⟩
    have hlip := phiEquiv_symm_lip x (phiHomeo z)
    have hz_symm : phiEquiv.symm (phiHomeo z) = z := phiEquiv.symm_apply_apply z
    rw [hz_symm] at hlip
    have hdist : dist x (phiHomeo z) < r := by
      rw [dist_comm]; exact Metric.mem_ball.mp hq_ball
    have hzx : |z.1 - zx.1| + |z.2 - zx.2| < (L : ℝ) - 2 := by
      have h1 : (4 / (Real.sqrt 3 - 1)) * dist x (phiHomeo z) < (L : ℝ) - 2 := by
        have hpos : 0 < 4 / (Real.sqrt 3 - 1) := by positivity
        nlinarith
      exact lt_of_le_of_lt hlip h1
    simp only [Set.mem_prod, Set.mem_Icc] at hz
    have hnx1 := Int.floor_le zx.1
    have hnx2 := Int.lt_floor_add_one zx.1
    have hmx1 := Int.floor_le zx.2
    have hmx2 := Int.lt_floor_add_one zx.2
    have ha1 : |(n : ℝ) - (nx : ℝ)| < (L : ℝ) := by
      have h1 : |z.1 - zx.1| < (L : ℝ) - 2 := by linarith [abs_nonneg (z.2 - zx.2)]
      rw [abs_lt] at h1 ⊢
      constructor <;> linarith [hz.1.1, hz.1.2]
    have ha2 : |(m : ℝ) - (mx : ℝ)| < (L : ℝ) := by
      have h2 : |z.2 - zx.2| < (L : ℝ) - 2 := by linarith [abs_nonneg (z.1 - zx.1)]
      rw [abs_lt] at h2 ⊢
      constructor <;> linarith [hz.2.1, hz.2.2]
    rw [abs_lt] at ha1 ha2
    have ha1' : (nx : ℤ) - (L : ℤ) < n ∧ n < (nx : ℤ) + (L : ℤ) := by
      exact ⟨by exact_mod_cast (show ((nx - (L : ℤ) : ℤ) : ℝ) < (n : ℝ) by push_cast; linarith),
             by exact_mod_cast (show (n : ℝ) < ((nx + (L : ℤ) : ℤ) : ℝ) by push_cast; linarith)⟩
    have ha2' : (mx : ℤ) - (L : ℤ) < m ∧ m < (mx : ℤ) + (L : ℤ) := by
      exact ⟨by exact_mod_cast (show ((mx - (L : ℤ) : ℤ) : ℝ) < (m : ℝ) by push_cast; linarith),
             by exact_mod_cast (show (m : ℝ) < ((mx + (L : ℤ) : ℤ) : ℝ) by push_cast; linarith)⟩
    omega
  -- Symmetric bound for ball (x + t) r around (nx', mx'):
  -- First note phiHomeo.symm (x + t) = (zx.1 - nx + nx', zx.2 - mx + mx')!
  have hxt_eq : phiHomeo (zx.1 - (nx : ℝ) + (nx' : ℝ), zx.2 - (mx : ℝ) + (mx' : ℝ)) = x + t := by
    have hzx0 : 0 ≤ zx.1 - (nx : ℝ) := sub_nonneg.mpr (Int.floor_le zx.1)
    have hzx1 : zx.1 - (nx : ℝ) ≤ 1 := le_of_lt (by linarith [Int.lt_floor_add_one zx.1])
    have hzy0 : 0 ≤ zx.2 - (mx : ℝ) := sub_nonneg.mpr (Int.floor_le zx.2)
    have hzy1 : zx.2 - (mx : ℝ) ≤ 1 := le_of_lt (by linarith [Int.lt_floor_add_one zx.2])
    have hx_orig : x = phiHomeo zx := (phiHomeo.apply_symm_apply x).symm
    have hws_x : ws nx' = ws nx := by
      have := hwn L (by omega)
      have heq : nx - (L : ℤ) + (L : ℤ) = nx := by ring
      simpa [nx', heq] using this
    have hws_y : ws mx' = ws mx := by
      have := hwm L (by omega)
      have heq : mx - (L : ℤ) + (L : ℤ) = mx := by ring
      simpa [mx', heq] using this
    have heq1 : zx.1 - (nx : ℝ) + (nx' : ℝ) = (nx' : ℝ) + (zx.1 - (nx : ℝ)) := by ring
    have heq2 : zx.2 - (mx : ℝ) + (mx' : ℝ) = (mx' : ℝ) + (zx.2 - (mx : ℝ)) := by ring
    rw [heq1, heq2]
    change phiMap ((nx' : ℝ) + (zx.1 - (nx : ℝ)), (mx' : ℝ) + (zx.2 - (mx : ℝ))) = x + t
    rw [hx_orig]
    change phiMap ((nx' : ℝ) + (zx.1 - (nx : ℝ)), (mx' : ℝ) + (zx.2 - (mx : ℝ))) =
      phiMap zx + t
    have hzx_rw : zx.1 = (nx : ℝ) + (zx.1 - (nx : ℝ)) := by ring
    have hzy_rw : zx.2 = (mx : ℝ) + (zx.2 - (mx : ℝ)) := by ring
    unfold phiMap
    conv_rhs => rw [hzx_rw, hzy_rw]
    rw [xCurve_Icc nx' hzx0 hzx1, yCurve_Icc mx' hzy0 hzy1,
      xCurve_Icc nx hzx0 hzx1, yCurve_Icc mx hzy0 hzy1, hws_x, hws_y]
    unfold t vertGrid; abel
  have hball_in_block' : ∀ (n m : ℤ),
      (tileGrid (n, m) ∩ Metric.ball (x + t) r).Nonempty →
      nx' - (L : ℤ) ≤ n ∧ n ≤ nx' + (L : ℤ) ∧
      mx' - (L : ℤ) ≤ m ∧ m ≤ mx' + (L : ℤ) := by
    rintro n m ⟨q, hq_tile, hq_ball⟩
    rw [tileGrid_eq_image] at hq_tile
    rcases hq_tile with ⟨z, hz, rfl⟩
    have hlip := phiEquiv_symm_lip (x + t) (phiHomeo z)
    have hz_symm : phiEquiv.symm (phiHomeo z) = z := phiEquiv.symm_apply_apply z
    have hxt_symm : phiEquiv.symm (x + t) =
        (zx.1 - (nx : ℝ) + (nx' : ℝ), zx.2 - (mx : ℝ) + (mx' : ℝ)) := by
      rw [← hxt_eq]; exact phiEquiv.symm_apply_apply _
    rw [hz_symm, hxt_symm] at hlip
    have hdist : dist (x + t) (phiHomeo z) < r := by
      rw [dist_comm]; exact Metric.mem_ball.mp hq_ball
    have hzx : |z.1 - (zx.1 - (nx : ℝ) + (nx' : ℝ))| +
        |z.2 - (zx.2 - (mx : ℝ) + (mx' : ℝ))| < (L : ℝ) - 2 := by
      have hpos : 0 < 4 / (Real.sqrt 3 - 1) := by positivity
      exact lt_of_le_of_lt hlip (by nlinarith)
    simp only [Set.mem_prod, Set.mem_Icc] at hz
    have hnx1 := Int.floor_le zx.1; have hnx2 := Int.lt_floor_add_one zx.1
    have hmx1 := Int.floor_le zx.2; have hmx2 := Int.lt_floor_add_one zx.2
    have ha1 : |(n : ℝ) - (nx' : ℝ)| < (L : ℝ) := by
      have h1 : |z.1 - (zx.1 - (nx : ℝ) + (nx' : ℝ))| < (L : ℝ) - 2 := by
        linarith [abs_nonneg (z.2 - (zx.2 - (mx : ℝ) + (mx' : ℝ)))]
      rw [abs_lt] at h1 ⊢; constructor <;> linarith [hz.1.1, hz.1.2]
    have ha2 : |(m : ℝ) - (mx' : ℝ)| < (L : ℝ) := by
      have h2 : |z.2 - (zx.2 - (mx : ℝ) + (mx' : ℝ))| < (L : ℝ) - 2 := by
        linarith [abs_nonneg (z.1 - (zx.1 - (nx : ℝ) + (nx' : ℝ)))]
      rw [abs_lt] at h2 ⊢; constructor <;> linarith [hz.2.1, hz.2.2]
    rw [abs_lt] at ha1 ha2
    have ha1' : (nx' : ℤ) - (L : ℤ) < n ∧ n < (nx' : ℤ) + (L : ℤ) :=
      ⟨by exact_mod_cast (show ((nx' - (L : ℤ) : ℤ) : ℝ) < (n : ℝ) by push_cast; linarith),
       by exact_mod_cast (show (n : ℝ) < ((nx' + (L : ℤ) : ℤ) : ℝ) by push_cast; linarith)⟩
    have ha2' : (mx' : ℤ) - (L : ℤ) < m ∧ m < (mx' : ℤ) + (L : ℤ) :=
      ⟨by exact_mod_cast (show ((mx' - (L : ℤ) : ℤ) : ℝ) < (m : ℝ) by push_cast; linarith),
       by exact_mod_cast (show (m : ℝ) < ((mx' + (L : ℤ) : ℤ) : ℝ) by push_cast; linarith)⟩
    omega
  refine ⟨t, ?_, ?_⟩
  · -- Bound dist (x + t) y ≤ 3 * (K + 4)
    have hy_orig : y = phiHomeo zy := (phiHomeo.apply_symm_apply y).symm
    rw [← hxt_eq, hy_orig, dist_eq_norm]
    have hub := phiMap_upper_bound zy (zx.1 - (nx : ℝ) + (nx' : ℝ), zx.2 - (mx : ℝ) + (mx' : ℝ))
    have h1 : |zx.1 - (nx : ℝ) + (nx' : ℝ) - zy.1| ≤ (K : ℝ) + 2 := by
      have hnx1 := Int.floor_le zx.1; have hnx2 := Int.lt_floor_add_one zx.1
      have hny1 := Int.floor_le zy.1; have hny2 := Int.lt_floor_add_one zy.1
      have hd1 : (ny : ℝ) ≤ (nx' : ℝ) := by exact_mod_cast (show ny ≤ nx' by omega)
      have hd2 : (nx' : ℝ) ≤ (ny : ℝ) + (K : ℝ) := by
        exact_mod_cast (show nx' ≤ ny + (K : ℤ) by omega)
      rw [abs_le]; constructor <;> linarith
    have h2 : |zx.2 - (mx : ℝ) + (mx' : ℝ) - zy.2| ≤ (K : ℝ) + 2 := by
      have hmx1 := Int.floor_le zx.2; have hmx2 := Int.lt_floor_add_one zx.2
      have hmy1 := Int.floor_le zy.2; have hmy2 := Int.lt_floor_add_one zy.2
      have hd1 : (my : ℝ) ≤ (mx' : ℝ) := by exact_mod_cast (show my ≤ mx' by omega)
      have hd2 : (mx' : ℝ) ≤ (my : ℝ) + (K : ℝ) := by
        exact_mod_cast (show mx' ≤ my + (K : ℤ) by omega)
      rw [abs_le]; constructor <;> linarith
    change ‖phiMap (zx.1 - (nx : ℝ) + (nx' : ℝ), zx.2 - (mx : ℝ) + (mx' : ℝ)) - phiMap zy‖ ≤ _
    dsimp only at hub
    linarith
  · -- Exact patch equality
    ext K
    simp only [patch, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨⟨n, m⟩, rfl⟩, hne⟩
      have hb := hball_in_block' n m hne
      set n₀ : ℤ := n - nx' + nx
      set m₀ : ℤ := m - mx' + mx
      have htr : translateTile t (tileGrid (n₀, m₀)) = tileGrid (n, m) := by
        have h := htile_trans n₀ m₀ (by omega) (by omega) (by omega) (by omega)
        have h1 : n₀ - nx + nx' = n := by omega
        have h2 : m₀ - mx + mx' = m := by omega
        rw [h1, h2] at h; exact h
      refine ⟨tileGrid (n₀, m₀), ⟨⟨(n₀, m₀), rfl⟩, ?_⟩, htr⟩
      rcases hne with ⟨q, hq1, hq2⟩
      rw [← htr] at hq1
      rcases hq1 with ⟨p, hp, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [Metric.mem_ball] at hq2 ⊢
      simpa [dist_eq_norm, add_sub_add_right_eq_sub] using hq2
    · rintro ⟨K₀, ⟨⟨⟨n, m⟩, rfl⟩, hne⟩, rfl⟩
      have hb := hball_in_block n m hne
      have htr := htile_trans n m hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      rw [htr]
      refine ⟨⟨(n - nx + nx', m - mx + mx'), rfl⟩, ?_⟩
      rcases hne with ⟨p, hp1, hp2⟩
      refine ⟨p + t, ?_, ?_⟩
      · rw [← htr]; exact Set.mem_image_of_mem _ hp1
      · rw [Metric.mem_ball] at hp2 ⊢
        simpa [dist_eq_norm, add_sub_add_right_eq_sub] using hp2

/-! ### Primitive 4-tile substitution and isotropic φ²-inflation -/

def w4 : Fin 4 → ℕ
  | 0 => 2
  | 1 => 2
  | 2 => 3
  | 3 => 3

def h4 : Fin 4 → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 2
  | 3 => 3

def fibSub1 : ℕ → Fin 2
  | 0 => 1
  | 1 => 0
  | _ => 1

def sub4 (_c : Fin 4) (i j : ℕ) : Fin 4 :=
  pairIdx (fibSub1 i) (fibSub1 j)

lemma xVert_inflation (n : ℤ) : ‖xVert (psi n) - phiSq • xVert n‖ ≤ 5 := by
  unfold xVert
  rw [cFib_psi_eq]
  have h1 : psi n - (n + cFib n) = n := by unfold psi; ring
  rw [h1]
  set r := Int.fract (((n : ℝ) + 1) * alpha)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hcf : (cFib n : ℝ) = ((n : ℝ) + 1) * alpha - r := by
    unfold cFib; linarith [Int.floor_add_fract (((n : ℝ) + 1) * alpha)]
  have hc0 : |(n : ℝ) - phiSq * ((n : ℝ) - (cFib n : ℝ))| ≤ 2 := by
    have heq : (n : ℝ) - phiSq * ((n : ℝ) - (cFib n : ℝ)) = phiSq * (alpha - r) := by
      rw [hcf]
      calc (n : ℝ) - phiSq * ((n : ℝ) - (((n : ℝ) + 1) * alpha - r))
          = (n : ℝ) * (1 - phiSq * (1 - alpha)) + phiSq * (alpha - r) := by ring
        _ = phiSq * (alpha - r) := by rw [phiSq_mul_one_sub_alpha]; ring
    rw [heq, abs_mul, abs_of_pos (by linarith [phiSq_gt_one])]
    have hphi : phiSq < 3 := by rw [phiSq_eq]; linarith [alpha_bounds.2]
    have h1' : |alpha - r| ≤ 2 / 3 := by
      rw [abs_le]; constructor <;> linarith [alpha_bounds.1, alpha_bounds.2]
    nlinarith [phiSq_gt_one]
  have hc1 : |((n + cFib n : ℤ) : ℝ) - phiSq * (cFib n : ℝ)| ≤ 2 := by
    have heq : ((n + cFib n : ℤ) : ℝ) - phiSq * (cFib n : ℝ) =
        (1 + alpha) * (r - alpha) := by
      push_cast; rw [hcf]
      calc (n : ℝ) + (((n : ℝ) + 1) * alpha - r) - phiSq * (((n : ℝ) + 1) * alpha - r)
          = (n : ℝ) * (1 + alpha - phiSq * alpha) + (alpha - phiSq * alpha) +
            (phiSq - 1) * r := by ring
        _ = (1 + alpha) * (r - alpha) := by
            rw [phiSq_mul_alpha, phiSq_eq]; ring_nf; rw [alpha_sq]; ring
    rw [heq, abs_mul, abs_of_pos (by linarith [alpha_pos])]
    have hra : |r - alpha| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [alpha_pos, alpha_lt_one]
    nlinarith [alpha_bounds.2, abs_nonneg (r - alpha)]
  have hdiff : ((n : ℝ) • u0 + ((n + cFib n : ℤ) : ℝ) • u1) -
      phiSq • (((n - cFib n : ℤ) : ℝ) • u0 + (cFib n : ℝ) • u1) =
      ((n : ℝ) - phiSq * ((n : ℝ) - (cFib n : ℝ))) • u0 +
      (((n + cFib n : ℤ) : ℝ) - phiSq * (cFib n : ℝ)) • u1 := by
    push_cast; module
  rw [hdiff]
  have hu0 : ‖u0‖ = 1 := by
    have : ‖u0‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [u0]
    nlinarith [norm_nonneg u0]
  have hu1 : ‖u1‖ = 1 := by
    have : ‖u1‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [u1]; nlinarith [sqrt3_sq]
    nlinarith [norm_nonneg u1]
  calc ‖((n : ℝ) - phiSq * ((n : ℝ) - (cFib n : ℝ))) • u0 +
          (((n + cFib n : ℤ) : ℝ) - phiSq * (cFib n : ℝ)) • u1‖
      ≤ ‖((n : ℝ) - phiSq * ((n : ℝ) - (cFib n : ℝ))) • u0‖ +
          ‖(((n + cFib n : ℤ) : ℝ) - phiSq * (cFib n : ℝ)) • u1‖ := norm_add_le _ _
    _ = |(n : ℝ) - phiSq * ((n : ℝ) - (cFib n : ℝ))| * 1 +
          |((n + cFib n : ℤ) : ℝ) - phiSq * (cFib n : ℝ)| * 1 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu0, hu1]
    _ ≤ 5 := by linarith

lemma yVert_inflation (m : ℤ) : ‖yVert (psi m) - phiSq • yVert m‖ ≤ 5 := by
  unfold yVert
  rw [cFib_psi_eq]
  have h1 : psi m - (m + cFib m) = m := by unfold psi; ring
  rw [h1]
  set r := Int.fract (((m : ℝ) + 1) * alpha)
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hcf : (cFib m : ℝ) = ((m : ℝ) + 1) * alpha - r := by
    unfold cFib; linarith [Int.floor_add_fract (((m : ℝ) + 1) * alpha)]
  have hc0 : |(m : ℝ) - phiSq * ((m : ℝ) - (cFib m : ℝ))| ≤ 2 := by
    have heq : (m : ℝ) - phiSq * ((m : ℝ) - (cFib m : ℝ)) = phiSq * (alpha - r) := by
      rw [hcf]
      calc (m : ℝ) - phiSq * ((m : ℝ) - (((m : ℝ) + 1) * alpha - r))
          = (m : ℝ) * (1 - phiSq * (1 - alpha)) + phiSq * (alpha - r) := by ring
        _ = phiSq * (alpha - r) := by rw [phiSq_mul_one_sub_alpha]; ring
    rw [heq, abs_mul, abs_of_pos (by linarith [phiSq_gt_one])]
    have hphi : phiSq < 3 := by rw [phiSq_eq]; linarith [alpha_bounds.2]
    have h1' : |alpha - r| ≤ 2 / 3 := by
      rw [abs_le]; constructor <;> linarith [alpha_bounds.1, alpha_bounds.2]
    nlinarith [phiSq_gt_one]
  have hc1 : |((m + cFib m : ℤ) : ℝ) - phiSq * (cFib m : ℝ)| ≤ 2 := by
    have heq : ((m + cFib m : ℤ) : ℝ) - phiSq * (cFib m : ℝ) =
        (1 + alpha) * (r - alpha) := by
      push_cast; rw [hcf]
      calc (m : ℝ) + (((m : ℝ) + 1) * alpha - r) - phiSq * (((m : ℝ) + 1) * alpha - r)
          = (m : ℝ) * (1 + alpha - phiSq * alpha) + (alpha - phiSq * alpha) +
            (phiSq - 1) * r := by ring
        _ = (1 + alpha) * (r - alpha) := by
            rw [phiSq_mul_alpha, phiSq_eq]; ring_nf; rw [alpha_sq]; ring
    rw [heq, abs_mul, abs_of_pos (by linarith [alpha_pos])]
    have hra : |r - alpha| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [alpha_pos, alpha_lt_one]
    nlinarith [alpha_bounds.2, abs_nonneg (r - alpha)]
  have hdiff : ((m : ℝ) • u3 + ((m + cFib m : ℤ) : ℝ) • u4) -
      phiSq • (((m - cFib m : ℤ) : ℝ) • u3 + (cFib m : ℝ) • u4) =
      ((m : ℝ) - phiSq * ((m : ℝ) - (cFib m : ℝ))) • u3 +
      (((m + cFib m : ℤ) : ℝ) - phiSq * (cFib m : ℝ)) • u4 := by
    push_cast; module
  rw [hdiff]
  have hu3 : ‖u3‖ = 1 := by
    have : ‖u3‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [u3]
    nlinarith [norm_nonneg u3]
  have hu4 : ‖u4‖ = 1 := by
    have : ‖u4‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp [u4]; nlinarith [sqrt3_sq]
    nlinarith [norm_nonneg u4]
  calc ‖((m : ℝ) - phiSq * ((m : ℝ) - (cFib m : ℝ))) • u3 +
          (((m + cFib m : ℤ) : ℝ) - phiSq * (cFib m : ℝ)) • u4‖
      ≤ ‖((m : ℝ) - phiSq * ((m : ℝ) - (cFib m : ℝ))) • u3‖ +
          ‖(((m + cFib m : ℤ) : ℝ) - phiSq * (cFib m : ℝ)) • u4‖ := norm_add_le _ _
    _ = |(m : ℝ) - phiSq * ((m : ℝ) - (cFib m : ℝ))| * 1 +
          |((m + cFib m : ℤ) : ℝ) - phiSq * (cFib m : ℝ)| * 1 := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu3, hu4]
    _ ≤ 5 := by linarith

lemma isPrimitiveSubstitutionTiling_fibTiling : IsPrimitiveSubstitutionTiling fibTiling := by
  refine ⟨4, proto4, vertGrid, kindGrid, psi, psi, w4, h4, sub4, phiSq, 10,
    by norm_num, isAllowedTile_proto4, tileGrid_injective, rfl,
    psi_strictMono, psi_strictMono, ?_, ?_, ?_, phiSq_gt_one, irrational_phiSq, ?_⟩
  · intro c; fin_cases c <;> simp [w4, h4]
  · intro n m
    have hwn : (w4 (kindGrid (n, m)) : ℤ) = 2 + wsInt n := by
      unfold kindGrid
      rcases fin2_eq_zero_or_one (ws n) with hn | hn <;>
        rcases fin2_eq_zero_or_one (ws m) with hm | hm <;>
        simp [hn, hm, pairIdx, w4, wsInt_eq_cast]
    have hhm : (h4 (kindGrid (n, m)) : ℤ) = 2 + wsInt m := by
      unfold kindGrid
      rcases fin2_eq_zero_or_one (ws n) with hn | hn <;>
        rcases fin2_eq_zero_or_one (ws m) with hm | hm <;>
        simp [hn, hm, pairIdx, h4, wsInt_eq_cast]
    refine ⟨by rw [psi_step, hwn], by rw [psi_step, hhm], fun i j hi hj => ?_⟩
    have hwi : ws (psi n + (i : ℤ)) = fibSub1 i := by
      have hi' : (i : ℤ) < 2 + wsInt n := by rw [← hwn]; exact_mod_cast hi
      rcases wsInt_zero_or_one n with h0 | h1
      · have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa [fibSub1] using ws_psi_0 n
        · simpa [fibSub1] using ws_psi_1 n
      · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa [fibSub1] using ws_psi_0 n
        · simpa [fibSub1] using ws_psi_1 n
        · simpa [fibSub1] using ws_psi_2 n ((ws_eq_one_iff n).mpr h1)
    have hwj : ws (psi m + (j : ℤ)) = fibSub1 j := by
      have hj' : (j : ℤ) < 2 + wsInt m := by rw [← hhm]; exact_mod_cast hj
      rcases wsInt_zero_or_one m with h0 | h1
      · have : j = 0 ∨ j = 1 := by omega
        rcases this with rfl | rfl
        · simpa [fibSub1] using ws_psi_0 m
        · simpa [fibSub1] using ws_psi_1 m
      · have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases this with rfl | rfl | rfl
        · simpa [fibSub1] using ws_psi_0 m
        · simpa [fibSub1] using ws_psi_1 m
        · simpa [fibSub1] using ws_psi_2 m ((ws_eq_one_iff m).mpr h1)
    simp [kindGrid, sub4, hwi, hwj]
  · intro c c'
    fin_cases c'
    · refine ⟨1, 1, ?_, ?_, rfl⟩ <;> (fin_cases c <;> simp [w4, h4])
    · refine ⟨1, 0, ?_, ?_, rfl⟩ <;> (fin_cases c <;> simp [w4, h4])
    · refine ⟨0, 1, ?_, ?_, rfl⟩ <;> (fin_cases c <;> simp [w4, h4])
    · refine ⟨0, 0, ?_, ?_, rfl⟩ <;> (fin_cases c <;> simp [w4, h4])
  · intro n m
    unfold vertGrid
    have hsplit : xVert (psi n) + yVert (psi m) - phiSq • (xVert n + yVert m) =
        (xVert (psi n) - phiSq • xVert n) + (yVert (psi m) - phiSq • yVert m) := by
      rw [smul_add]; abel
    rw [hsplit]
    calc ‖(xVert (psi n) - phiSq • xVert n) + (yVert (psi m) - phiSq • yVert m)‖
        ≤ ‖xVert (psi n) - phiSq • xVert n‖ + ‖yVert (psi m) - phiSq • yVert m‖ := norm_add_le _ _
      _ ≤ 5 + 5 := add_le_add (xVert_inflation n) (yVert_inflation m)
      _ = 10 := by norm_num


/-! ### Section 6: No-overhang dissection impossibility -/

/-! ### Affine and interior structure of allowed tiles -/

lemma isom_apply_eq (e : Plane ≃ᵢ Plane) (x : Plane) :
    e x = e 0 + e.toRealLinearIsometryEquiv x := by
  have h : e.toRealLinearIsometryEquiv x = e x - e 0 := by
    simp [IsometryEquiv.toRealLinearIsometryEquiv, sub_eq_add_neg]
  rw [h]; abel

lemma unitSquare_eq_set :
    unitSquare = { x : Plane | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 } := by
  ext x
  simp only [unitSquare, parallelogram, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    simp [hs.1, hs.2, ht.1, ht.2]
  · rintro ⟨h0, h1⟩
    refine ⟨x 0, x 1, h0, h1, ?_⟩
    apply plane_ext <;> simp

lemma interior_unitSquare_eq :
    interior unitSquare = { x : Plane | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 } := by
  let hHomeo : (ℝ × ℝ) ≃ₜ Plane :=
    { toFun := fun z => mkP z.1 z.2
      invFun := fun p => (p 0, p 1)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => plane_ext rfl rfl
      continuous_toFun := by
        rw [Metric.continuous_iff]
        intro z ε hε
        refine ⟨ε / 2, by linarith, fun w hw => ?_⟩
        rw [dist_eq_norm]
        have h1 : |w.1 - z.1| < ε / 2 := by
          have := lt_of_le_of_lt (le_max_left (dist w.1 z.1) (dist w.2 z.2)) hw
          rwa [Real.dist_eq] at this
        have h2 : |w.2 - z.2| < ε / 2 := by
          have := lt_of_le_of_lt (le_max_right (dist w.1 z.1) (dist w.2 z.2)) hw
          rwa [Real.dist_eq] at this
        have hsq : ‖mkP w.1 w.2 - mkP z.1 z.2‖ ^ 2 < ε ^ 2 := by
          rw [norm_sq_plane]; simp
          have ha : (w.1 - z.1) ^ 2 < (ε / 2) ^ 2 := by
            nlinarith [sq_abs (w.1 - z.1), abs_nonneg (w.1 - z.1)]
          have hb : (w.2 - z.2) ^ 2 < (ε / 2) ^ 2 := by
            nlinarith [sq_abs (w.2 - z.2), abs_nonneg (w.2 - z.2)]
          nlinarith
        nlinarith [norm_nonneg (mkP w.1 w.2 - mkP z.1 z.2)]
      continuous_invFun := by
        rw [Metric.continuous_iff]
        intro p ε hε
        refine ⟨ε, hε, fun q hq => ?_⟩
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        rw [dist_eq_norm] at hq
        have hsq := norm_sq_plane (q - p)
        constructor
        · have : (q 0 - p 0) ^ 2 ≤ ‖q - p‖ ^ 2 := by rw [hsq]; simp; nlinarith
          nlinarith [sq_abs (q 0 - p 0), abs_nonneg (q 0 - p 0), norm_nonneg (q - p)]
        · have : (q 1 - p 1) ^ 2 ≤ ‖q - p‖ ^ 2 := by rw [hsq]; simp; nlinarith
          nlinarith [sq_abs (q 1 - p 1), abs_nonneg (q 1 - p 1), norm_nonneg (q - p)] }
  have hsq_img : unitSquare = hHomeo '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [unitSquare_eq_set]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, hHomeo]
    constructor
    · intro h; exact ⟨(x 0, x 1), h, plane_ext rfl rfl⟩
    · rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa using hab
  rw [hsq_img, ← hHomeo.image_interior, interior_prod_eq, interior_Icc]
  ext x
  simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq, hHomeo]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩; simpa using hab
  · intro h; exact ⟨(x 0, x 1), h, plane_ext rfl rfl⟩

noncomputable def rhLinMap : Plane →ₗ[ℝ] Plane where
  toFun p := mkP (p 0 + (1 / 2) * p 1) ((Real.sqrt 3 / 2) * p 1)
  map_add' p q := by apply plane_ext <;> simp <;> ring
  map_smul' c p := by apply plane_ext <;> simp <;> ring

noncomputable def rhLinInv : Plane →ₗ[ℝ] Plane where
  toFun p := mkP (p 0 - (1 / Real.sqrt 3) * p 1) ((2 / Real.sqrt 3) * p 1)
  map_add' p q := by apply plane_ext <;> simp <;> ring
  map_smul' c p := by apply plane_ext <;> simp <;> ring

noncomputable def rhLinEquiv : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinearMap rhLinMap rhLinInv
    (by
      ext p i
      have hs : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos
      fin_cases i <;> (simp [rhLinMap, rhLinInv]; field_simp; try ring))
    (by
      ext p i
      have hs : Real.sqrt 3 ≠ 0 := ne_of_gt sqrt3_pos
      fin_cases i <;> (simp [rhLinMap, rhLinInv]; field_simp; try ring))

lemma unitRhombus_eq_image : unitRhombus = rhLinMap '' unitSquare := by
  ext x
  simp only [unitRhombus, unitSquare, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨0 + s • mkP 1 0 + t • mkP 0 1, ⟨s, t, hs, ht, rfl⟩, ?_⟩
    apply plane_ext <;> simp [rhLinMap] <;> ring
  · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    refine ⟨s, t, hs, ht, ?_⟩
    apply plane_ext <;> simp [rhLinMap] <;> ring

lemma interior_unitRhombus_eq :
    interior unitRhombus =
      { x | ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
        x = s • mkP 1 0 + t • mkP (1 / 2) (Real.sqrt 3 / 2) } := by
  let hHomeo : Plane ≃ₜ Plane := rhLinEquiv.toContinuousLinearEquiv.toHomeomorph
  have hcoe : ∀ y : Plane, hHomeo y = rhLinMap y := fun _ => rfl
  have hrh : unitRhombus = hHomeo '' unitSquare := unitRhombus_eq_image
  rw [hrh, ← hHomeo.image_interior, interior_unitSquare_eq]
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, hcoe]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
    refine ⟨y 0, y 1, hy0, hy1, ?_⟩
    apply plane_ext <;> simp [rhLinMap] <;> ring
  · rintro ⟨s, t, hs, ht, rfl⟩
    refine ⟨mkP s t, ⟨by simpa using hs, by simpa using ht⟩, ?_⟩
    apply plane_ext <;> simp [rhLinMap] <;> ring

lemma allowedTile_repr {K : Set Plane} (hK : IsAllowedTile K) :
    ∃ (b w₁ w₂ : Plane),
      ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧ |w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1| ≤ 1 / 2 ∧
      K = parallelogram b w₁ w₂ ∧
      interior K = { x | ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
        x = b + s • w₁ + t • w₂ } := by
  have inner_eq : ∀ (p q : Plane), inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  rcases hK with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · let L := e.toRealLinearIsometryEquiv
    have heL : ∀ y : Plane, e y = e 0 + L y := isom_apply_eq e
    refine ⟨e 0, L (mkP 1 0), L (mkP 0 1), ?_, ?_, ?_, ?_, ?_⟩
    · rw [L.norm_map]; have : ‖mkP 1 0‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp
      nlinarith [norm_nonneg (mkP 1 0)]
    · rw [L.norm_map]; have : ‖mkP 0 1‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp
      nlinarith [norm_nonneg (mkP 0 1)]
    · rw [← inner_eq, L.inner_map_map, inner_eq]; norm_num
    · ext x
      simp only [unitSquare, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
        refine ⟨s, t, hs, ht, ?_⟩
        rw [heL, zero_add, map_add, map_smul, map_smul, add_assoc]
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨0 + s • mkP 1 0 + t • mkP 0 1, ⟨s, t, hs, ht, rfl⟩, ?_⟩
        rw [heL, zero_add, map_add, map_smul, map_smul, add_assoc]
    · have himg : interior (e '' unitSquare) = e '' interior unitSquare :=
        (e.toHomeomorph.image_interior unitSquare).symm
      rw [himg, interior_unitSquare_eq]
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        refine ⟨y 0, y 1, hy0, hy1, ?_⟩
        have hy : y = y 0 • mkP 1 0 + y 1 • mkP 0 1 := by apply plane_ext <;> simp
        conv_lhs => rw [heL, hy]
        rw [map_add, map_smul, map_smul, add_assoc]
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨mkP s t, ⟨by simpa using hs, by simpa using ht⟩, ?_⟩
        have hy : mkP s t = s • mkP 1 0 + t • mkP 0 1 := by apply plane_ext <;> simp
        rw [heL, hy, map_add, map_smul, map_smul, add_assoc]
  · let L := e.toRealLinearIsometryEquiv
    have heL : ∀ y : Plane, e y = e 0 + L y := isom_apply_eq e
    refine ⟨e 0, L (mkP 1 0), L (mkP (1 / 2) (Real.sqrt 3 / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [L.norm_map]; have : ‖mkP 1 0‖ ^ 2 = 1 := by rw [norm_sq_plane]; simp
      nlinarith [norm_nonneg (mkP 1 0)]
    · rw [L.norm_map]
      have : ‖mkP (1 / 2) (Real.sqrt 3 / 2)‖ ^ 2 = 1 := by
        rw [norm_sq_plane]; simp; nlinarith [sqrt3_sq]
      nlinarith [norm_nonneg (mkP (1 / 2) (Real.sqrt 3 / 2))]
    · rw [← inner_eq, L.inner_map_map, inner_eq]; norm_num
    · ext x
      simp only [unitRhombus, parallelogram, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
        refine ⟨s, t, hs, ht, ?_⟩
        rw [heL, zero_add, map_add, map_smul, map_smul, add_assoc]
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨0 + s • mkP 1 0 + t • mkP (1 / 2) (Real.sqrt 3 / 2), ⟨s, t, hs, ht, rfl⟩, ?_⟩
        rw [heL, zero_add, map_add, map_smul, map_smul, add_assoc]
    · have himg : interior (e '' unitRhombus) = e '' interior unitRhombus :=
        (e.toHomeomorph.image_interior unitRhombus).symm
      rw [himg, interior_unitRhombus_eq]
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
        refine ⟨s, t, hs, ht, ?_⟩
        rw [heL, map_add, map_smul, map_smul, add_assoc]
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨s • mkP 1 0 + t • mkP (1 / 2) (Real.sqrt 3 / 2), ⟨s, t, hs, ht, rfl⟩, ?_⟩
        rw [heL, map_add, map_smul, map_smul, add_assoc]

/-! ### Step 6A: Bottom-edge classification and integrality of `λ` -/

def bottomSlice (K : Set Plane) : Set ℝ :=
  { x : ℝ | mkP x 0 ∈ K }

lemma bottomSlice_case_w1_zero {b w₁ w₂ : Plane} {K : Set Plane}
    (hw1 : ‖w₁‖ = 1) (hw2 : ‖w₂‖ = 1) (hdot : |w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1| ≤ 1 / 2)
    (hK : K = parallelogram b w₁ w₂)
    (hint : interior K = { x | ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      x = b + s • w₁ + t • w₂ })
    (hsub : ∀ p ∈ K, 0 ≤ p 1)
    (hw1y : w₁ 1 = 0) :
    bottomSlice K = ∅ ∨
    ∃ a : ℝ, bottomSlice K = Set.Icc a (a + 1) ∧
      ∀ x₀ ∈ Set.Ioo a (a + 1), ∃ δ > 0, ∀ y ∈ Set.Ioo 0 δ, mkP x₀ y ∈ interior K := by
  have hw1x_sq : (w₁ 0) ^ 2 = 1 := by
    have := norm_sq_plane w₁; rw [hw1, hw1y] at this; nlinarith
  have hw1x_abs : |w₁ 0| = 1 := by
    have h1 : √((w₁ 0) ^ 2) = 1 := by rw [hw1x_sq, Real.sqrt_one]
    rwa [Real.sqrt_sq_eq_abs] at h1
  have hw2x_le : |w₂ 0| ≤ 1 / 2 := by
    rw [hw1y, zero_mul, add_zero, abs_mul, hw1x_abs, one_mul] at hdot
    exact hdot
  have hw2y_ne : w₂ 1 ≠ 0 := by
    intro hz
    have := norm_sq_plane w₂
    rw [hw2, hz] at this
    nlinarith [sq_abs (w₂ 0), abs_nonneg (w₂ 0)]
  have hpos_case : ∀ (b' w₂' : Plane),
      K = parallelogram b' w₁ w₂' →
      interior K = { x | ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
        x = b' + s • w₁ + t • w₂' } →
      0 < w₂' 1 → |w₂' 0| ≤ 1 / 2 →
      bottomSlice K = ∅ ∨
      ∃ a : ℝ, bottomSlice K = Set.Icc a (a + 1) ∧
        ∀ x₀ ∈ Set.Ioo a (a + 1), ∃ δ > 0, ∀ y ∈ Set.Ioo 0 δ, mkP x₀ y ∈ interior K := by
    intro b' w₂' hK' hint' hw2p hw2'x
    have hb'_mem : b' ∈ K := by
      rw [hK']; exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hb'y : 0 ≤ b' 1 := hsub b' hb'_mem
    by_cases hb0 : 0 < b' 1
    · left
      ext x
      simp only [bottomSlice, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      rw [hK'] at hx
      rcases hx with ⟨s, t, hs, ht, hxeq⟩
      have hy := congrArg (fun p : Plane => p 1) hxeq
      simp only [mkP_one_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw1y,
        mul_zero, add_zero] at hy
      nlinarith [ht.1]
    · have hb'0 : b' 1 = 0 := le_antisymm (not_lt.mp hb0) hb'y
      right
      have hw1x_cases : w₁ 0 = 1 ∨ w₁ 0 = -1 := by
        have : (w₁ 0 - 1) * (w₁ 0 + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
      set a : ℝ := if w₁ 0 = 1 then b' 0 else b' 0 - 1
      refine ⟨a, ?_, ?_⟩
      · ext x
        simp only [bottomSlice, Set.mem_ofPred_eq, Set.mem_Icc]
        rw [hK']
        simp only [parallelogram, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨s, t, hs, ht, hxeq⟩
          have hy := congrArg (fun p : Plane => p 1) hxeq
          have hx := congrArg (fun p : Plane => p 0) hxeq
          simp only [mkP_one_coord, mkP_zero_coord, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, hw1y, hb'0, mul_zero, add_zero, zero_add] at hy hx
          have ht0 : t = 0 := by nlinarith
          rw [ht0, zero_mul, add_zero] at hx
          rcases hw1x_cases with h1 | h1
          · simp only [a, h1, ite_true]; rw [h1] at hx; constructor <;> linarith [hs.1, hs.2]
          · have hne : w₁ 0 ≠ 1 := by linarith
            simp only [a, hne, ite_false]; rw [h1] at hx; constructor <;> linarith [hs.1, hs.2]
        · rintro ⟨hx1, hx2⟩
          rcases hw1x_cases with h1 | h1
          · simp only [a, h1, ite_true] at hx1 hx2
            refine ⟨x - b' 0, 0, ⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
            apply plane_ext <;> simp [h1, hw1y, hb'0]
          · have hne : w₁ 0 ≠ 1 := by linarith
            simp only [a, hne, ite_false] at hx1 hx2
            refine ⟨b' 0 - x, 0, ⟨by linarith, by linarith⟩, ⟨le_rfl, zero_le_one⟩, ?_⟩
            apply plane_ext <;> simp [h1, hw1y, hb'0]
      · intro x₀ hx₀
        simp only [Set.mem_Ioo] at hx₀
        set s₀ : ℝ := if w₁ 0 = 1 then x₀ - b' 0 else b' 0 - x₀
        have hs0_mem : 0 < s₀ ∧ s₀ < 1 := by
          rcases hw1x_cases with h1 | h1
          · simp only [a, s₀, h1, ite_true] at hx₀ ⊢; constructor <;> linarith
          · have hne : w₁ 0 ≠ 1 := by linarith
            simp only [a, s₀, hne, ite_false] at hx₀ ⊢; constructor <;> linarith
        have hs0_eq : b' 0 + s₀ * w₁ 0 = x₀ := by
          rcases hw1x_cases with h1 | h1
          · simp only [s₀, h1, ite_true]; ring
          · have hne : w₁ 0 ≠ 1 := by linarith
            simp only [s₀, hne, ite_false]; rw [h1]; ring
        set δ : ℝ := min (w₂' 1 / 2) (w₂' 1 * min s₀ (1 - s₀))
        have hδ : 0 < δ := lt_min (by linarith) (mul_pos hw2p (lt_min hs0_mem.1 (by linarith)))
        refine ⟨δ, hδ, fun y hy => ?_⟩
        rw [hint']
        set t : ℝ := y / w₂' 1
        set s : ℝ := s₀ - t * w₂' 0 * w₁ 0
        have ht0 : 0 < t := div_pos hy.1 hw2p
        have ht1 : t < 1 := by
          have hy1 : y < w₂' 1 / 2 := lt_of_lt_of_le hy.2 (min_le_left _ _)
          rw [div_lt_iff₀ hw2p]; linarith
        have ht_le : t < min s₀ (1 - s₀) := by
          have hy2 : y < w₂' 1 * min s₀ (1 - s₀) := lt_of_lt_of_le hy.2 (min_le_right _ _)
          rw [div_lt_iff₀ hw2p]; linarith
        have hshift_abs : |t * w₂' 0 * w₁ 0| ≤ t / 2 := by
          rw [abs_mul, abs_mul, abs_of_pos ht0, hw1x_abs, mul_one]
          nlinarith
        have hs_lo : 0 < s := by
          have h1 := le_abs_self (t * w₂' 0 * w₁ 0)
          have h2 : t < s₀ := lt_of_lt_of_le ht_le (min_le_left _ _)
          linarith
        have hs_hi : s < 1 := by
          have h1 := neg_abs_le (t * w₂' 0 * w₁ 0)
          have h2 : t < 1 - s₀ := lt_of_lt_of_le ht_le (min_le_right _ _)
          linarith
        refine ⟨s, t, ⟨hs_lo, hs_hi⟩, ⟨ht0, ht1⟩, ?_⟩
        apply plane_ext
        · simp only [mkP_zero_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s]
          have : b' 0 + (s₀ - t * w₂' 0 * w₁ 0) * w₁ 0 + t * w₂' 0 =
              (b' 0 + s₀ * w₁ 0) + t * w₂' 0 * (1 - (w₁ 0) ^ 2) := by ring
          rw [this, hs0_eq, hw1x_sq]; ring
        · simp only [mkP_one_coord, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw1y, hb'0,
            mul_zero, add_zero, zero_add, t]
          field_simp [ne_of_gt hw2p]
  rcases lt_or_gt_of_ne hw2y_ne with hneg | hpos
  · apply hpos_case (b + w₂) (-w₂)
    · rw [hK]; ext x
      simp only [parallelogram, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨s, 1 - t, hs, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩; module
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨s, 1 - t, hs, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩; module
    · rw [hint]; ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨s, 1 - t, hs, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩; module
      · rintro ⟨s, t, hs, ht, rfl⟩
        refine ⟨s, 1 - t, hs, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩; module
    · simp; linarith
    · simpa using hw2x_le
  · exact hpos_case b w₂ hK hint hpos hw2x_le

lemma bottomSlice_classify {K : Set Plane} (hK : IsAllowedTile K) (hsub : ∀ p ∈ K, 0 ≤ p 1) :
    bottomSlice K = ∅ ∨
    (∃ a : ℝ, bottomSlice K = {a}) ∨
    (∃ a : ℝ, bottomSlice K = Set.Icc a (a + 1) ∧
      ∀ x₀ ∈ Set.Ioo a (a + 1), ∃ δ > 0, ∀ y ∈ Set.Ioo 0 δ, mkP x₀ y ∈ interior K) := by
  rcases allowedTile_repr hK with ⟨b, w₁, w₂, hw1, hw2, hdot, hKeq, hint⟩
  by_cases h1 : w₁ 1 = 0
  · rcases bottomSlice_case_w1_zero hw1 hw2 hdot hKeq hint hsub h1 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · by_cases h2 : w₂ 1 = 0
    · have hKswap : K = parallelogram b w₂ w₁ := by
        rw [hKeq]; ext x; simp only [parallelogram, Set.mem_ofPred_eq]
        exact ⟨fun ⟨s, t, hs, ht, hx⟩ => ⟨t, s, ht, hs, by rw [hx]; abel⟩,
               fun ⟨s, t, hs, ht, hx⟩ => ⟨t, s, ht, hs, by rw [hx]; abel⟩⟩
      have hintswap : interior K =
          { x | ∃ s t : ℝ, s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
            x = b + s • w₂ + t • w₁ } := by
        rw [hint]; ext x; simp only [Set.mem_ofPred_eq]
        exact ⟨fun ⟨s, t, hs, ht, hx⟩ => ⟨t, s, ht, hs, by rw [hx]; abel⟩,
               fun ⟨s, t, hs, ht, hx⟩ => ⟨t, s, ht, hs, by rw [hx]; abel⟩⟩
      have hdotswap : |w₂ 0 * w₁ 0 + w₂ 1 * w₁ 1| ≤ 1 / 2 := by
        simpa [mul_comm] using hdot
      rcases bottomSlice_case_w1_zero hw2 hw1 hdotswap hKswap hintswap hsub h2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · by_cases hne : (bottomSlice K).Nonempty
      · right; left
        rcases hne with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        ext x
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hx
          have huniq : ∀ p ∈ K, p 1 = 0 → ∀ q ∈ K, q 1 = 0 → p = q := by
            intro p hp hp0 q hq hq0
            rw [hKeq] at hp hq
            rcases hp with ⟨s₁, t₁, hs₁, ht₁, rfl⟩
            rcases hq with ⟨s₂, t₂, hs₂, ht₂, rfl⟩
            have hmem : ∀ s t : ℝ, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
                0 ≤ b 1 + s * w₁ 1 + t * w₂ 1 := by
              intro s t hs ht
              have hm : b + s • w₁ + t • w₂ ∈ K := by rw [hKeq]; exact ⟨s, t, hs, ht, rfl⟩
              simpa using hsub _ hm
            have hp0' : b 1 + s₁ * w₁ 1 + t₁ * w₂ 1 = 0 := by simpa using hp0
            have hq0' : b 1 + s₂ * w₁ 1 + t₂ * w₂ 1 = 0 := by simpa using hq0
            have hs_eq : s₁ = s₂ := by
              rcases lt_or_gt_of_ne h1 with hlt | hgt
              · have h1p := hmem 1 t₁ ⟨zero_le_one, le_rfl⟩ ht₁
                have h1q := hmem 1 t₂ ⟨zero_le_one, le_rfl⟩ ht₂
                have : s₁ = 1 := by nlinarith [hs₁.2]
                have : s₂ = 1 := by nlinarith [hs₂.2]
                linarith
              · have h0p := hmem 0 t₁ ⟨le_rfl, zero_le_one⟩ ht₁
                have h0q := hmem 0 t₂ ⟨le_rfl, zero_le_one⟩ ht₂
                have : s₁ = 0 := by nlinarith [hs₁.1]
                have : s₂ = 0 := by nlinarith [hs₂.1]
                linarith
            have ht_eq : t₁ = t₂ := by
              rcases lt_or_gt_of_ne h2 with hlt | hgt
              · have h1p := hmem s₁ 1 hs₁ ⟨zero_le_one, le_rfl⟩
                have h1q := hmem s₂ 1 hs₂ ⟨zero_le_one, le_rfl⟩
                have : t₁ = 1 := by nlinarith [ht₁.2]
                have : t₂ = 1 := by nlinarith [ht₂.2]
                linarith
              · have h0p := hmem s₁ 0 hs₁ ⟨le_rfl, zero_le_one⟩
                have h0q := hmem s₂ 0 hs₂ ⟨le_rfl, zero_le_one⟩
                have : t₁ = 0 := by nlinarith [ht₁.1]
                have : t₂ = 0 := by nlinarith [ht₂.1]
                linarith
            rw [hs_eq, ht_eq]
          have := huniq (mkP x 0) hx rfl (mkP a 0) ha rfl
          exact congrArg (fun p : Plane => p 0) this
        · rintro rfl; exact ha
      · left; exact Set.not_nonempty_iff_eq_empty.mp hne

lemma measure_union_null_r {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : Set α} (hB : μ B = 0) : μ (A ∪ B) = μ A :=
  le_antisymm (le_trans (measure_union_le A B) (by rw [hB, add_zero]))
    (measure_mono Set.subset_union_left)

lemma lam_nat_of_dissection {lam : ℝ} (hlam : 0 < lam) {F : Finset (Set Plane)}
    (hF : ∀ K ∈ F, IsAllowedTile K)
    (hsub : ∀ K ∈ F, ∀ p ∈ K, 0 ≤ p 1)
    (hbot : (⋃ K ∈ F, bottomSlice K) = Set.Icc (0 : ℝ) lam)
    (hdisj : ∀ K₁ ∈ F, ∀ K₂ ∈ F, K₁ ≠ K₂ → Disjoint (interior K₁) (interior K₂)) :
    ∃ n : ℕ, lam = (n : ℝ) := by
  classical
  let isEdge : Set Plane → Prop := fun K =>
    ∃ a : ℝ, bottomSlice K = Set.Icc a (a + 1) ∧
      ∀ x₀ ∈ Set.Ioo a (a + 1), ∃ δ > 0, ∀ y ∈ Set.Ioo 0 δ, mkP x₀ y ∈ interior K
  let Fe : Finset (Set Plane) := F.filter isEdge
  have hvol_nonedge : ∀ K ∈ F, ¬ isEdge K → volume (bottomSlice K) = 0 := by
    intro K hKF hne
    rcases bottomSlice_classify (hF K hKF) (hsub K hKF) with h0 | ⟨a, ha⟩ | h
    · rw [h0, measure_empty]
    · rw [ha, measure_singleton]
    · exact absurd h hne
  have hvol_edge : ∀ K ∈ Fe, volume (bottomSlice K) = 1 := by
    intro K hK
    rcases (Finset.mem_filter.mp hK).2 with ⟨a, ha, _⟩
    rw [ha, Real.volume_Icc]
    norm_num
  have hvol_inter : ∀ K₁ ∈ Fe, ∀ K₂ ∈ Fe, K₁ ≠ K₂ →
      volume (bottomSlice K₁ ∩ bottomSlice K₂) = 0 := by
    intro K₁ hK1 K₂ hK2 hne
    rcases (Finset.mem_filter.mp hK1).2 with ⟨a₁, ha₁, hi₁⟩
    rcases (Finset.mem_filter.mp hK2).2 with ⟨a₂, ha₂, hi₂⟩
    have hdisj_Ioo : Disjoint (Set.Ioo a₁ (a₁ + 1)) (Set.Ioo a₂ (a₂ + 1)) := by
      rw [Set.disjoint_left]
      intro x₀ hx₁ hx₂
      obtain ⟨δ₁, hδ₁, hy₁⟩ := hi₁ x₀ hx₁
      obtain ⟨δ₂, hδ₂, hy₂⟩ := hi₂ x₀ hx₂
      have hm_pos : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
      have hy0 : 0 < min δ₁ δ₂ / 2 := half_pos hm_pos
      have hy1 : min δ₁ δ₂ / 2 < δ₁ := by linarith [min_le_left δ₁ δ₂]
      have hy2 : min δ₁ δ₂ / 2 < δ₂ := by linarith [min_le_right δ₁ δ₂]
      exact Set.disjoint_left.mp
        (hdisj K₁ (Finset.mem_filter.mp hK1).1 K₂ (Finset.mem_filter.mp hK2).1 hne)
        (hy₁ _ ⟨hy0, hy1⟩) (hy₂ _ ⟨hy0, hy2⟩)
    have hsub_end : bottomSlice K₁ ∩ bottomSlice K₂ ⊆ ({a₁, a₁ + 1, a₂, a₂ + 1} : Set ℝ) := by
      rw [ha₁, ha₂]
      rintro x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_contra hnot
      push Not at hnot
      have h1 : x ∈ Set.Ioo a₁ (a₁ + 1) :=
        ⟨lt_of_le_of_ne hx1 (Ne.symm hnot.1), lt_of_le_of_ne hx2 hnot.2.1⟩
      have h2 : x ∈ Set.Ioo a₂ (a₂ + 1) :=
        ⟨lt_of_le_of_ne hx3 (Ne.symm hnot.2.2.1), lt_of_le_of_ne hx4 hnot.2.2.2⟩
      exact Set.disjoint_left.mp hdisj_Ioo h1 h2
    have hfin : Set.Finite ({a₁, a₁ + 1, a₂, a₂ + 1} : Set ℝ) := by simp
    exact measure_mono_null hsub_end (hfin.measure_zero volume)
  have hmeas_edge : ∀ K ∈ Fe, MeasurableSet (bottomSlice K) := by
    intro K hK
    rcases (Finset.mem_filter.mp hK).2 with ⟨a, ha, _⟩
    rw [ha]; exact measurableSet_Icc
  have hvol_union_Fe : ∀ S : Finset (Set Plane), S ⊆ Fe →
      volume (⋃ K ∈ S, bottomSlice K) = ∑ K ∈ S, volume (bottomSlice K) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert K S hKS ih =>
      intro hsubS
      have hK_Fe : K ∈ Fe := hsubS (Finset.mem_insert_self _ _)
      have hS_Fe : S ⊆ Fe := fun x hx => hsubS (Finset.mem_insert_of_mem hx)
      rw [Finset.set_biUnion_insert, Finset.sum_insert hKS]
      have hnull : volume (bottomSlice K ∩ ⋃ L ∈ S, bottomSlice L) = 0 := by
        rw [Set.inter_iUnion₂]
        refine (measure_biUnion_null_iff S.countable_toSet).mpr ?_
        intro L hLS
        exact hvol_inter K hK_Fe L (hS_Fe hLS) (fun heq => hKS (heq ▸ hLS))
      have hmeasS : MeasurableSet (⋃ L ∈ S, bottomSlice L) :=
        S.measurableSet_biUnion (fun L hL => hmeas_edge L (hS_Fe hL))
      have hadd := measure_union_add_inter (μ := volume) (bottomSlice K) hmeasS
      rw [hnull, add_zero] at hadd
      rw [hadd, ih hS_Fe]
  have hvol_eq : volume (⋃ K ∈ F, bottomSlice K) = volume (⋃ K ∈ Fe, bottomSlice K) := by
    have hsplit : (⋃ K ∈ F, bottomSlice K) =
        (⋃ K ∈ Fe, bottomSlice K) ∪ (⋃ K ∈ F \ Fe, bottomSlice K) := by
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_sdiff, Fe, Finset.mem_filter]
      constructor
      · rintro ⟨K, hKF, hx⟩
        by_cases he : isEdge K
        · exact Or.inl ⟨K, ⟨hKF, he⟩, hx⟩
        · exact Or.inr ⟨K, ⟨hKF, fun h => he h.2⟩, hx⟩
      · rintro (⟨K, ⟨hKF, _⟩, hx⟩ | ⟨K, ⟨hKF, _⟩, hx⟩) <;> exact ⟨K, hKF, hx⟩
    rw [hsplit]
    have hnull_rem : volume (⋃ K ∈ F \ Fe, bottomSlice K) = 0 := by
      refine (measure_biUnion_null_iff (F \ Fe).countable_toSet).mpr ?_
      intro K hK
      have hKm : K ∈ F \ Fe := hK
      rw [Finset.mem_sdiff] at hKm
      exact hvol_nonedge K hKm.1 (fun he => hKm.2 (Finset.mem_filter.mpr ⟨hKm.1, he⟩))
    exact measure_union_null_r hnull_rem
  have hmain : volume (Set.Icc (0 : ℝ) lam) = (Fe.card : ENNReal) := by
    rw [← hbot, hvol_eq, hvol_union_Fe Fe (Finset.Subset.refl _)]
    calc ∑ K ∈ Fe, volume (bottomSlice K)
        = ∑ _K ∈ Fe, (1 : ENNReal) := Finset.sum_congr rfl (fun K hK => hvol_edge K hK)
      _ = (Fe.card : ENNReal) := by simp
  rw [Real.volume_Icc, sub_zero] at hmain
  refine ⟨Fe.card, ?_⟩
  have hcast : ENNReal.ofReal lam = ENNReal.ofReal (Fe.card : ℝ) := by
    simpa [ENNReal.ofReal_natCast] using hmain
  exact (ENNReal.ofReal_eq_ofReal_iff (le_of_lt hlam) (Nat.cast_nonneg _)).mp hcast

/-! ### Step 6B: 2D Haar measure and irrationality of √3 -/

lemma volume_add_right (v : Plane) (S : Set Plane) :
    volume ((fun p : Plane => p + v) '' S) = volume S := by
  have himg : (fun p : Plane => p + v) '' S = (fun p : Plane => p + (-v)) ⁻¹' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨x + (-v), hx, by abel⟩
  rw [himg, measure_preimage_add_right]

lemma volume_isom (e : Plane ≃ᵢ Plane) (S : Set Plane) : volume (e '' S) = volume S := by
  let L := e.toRealLinearIsometryEquiv
  have heL : ∀ y : Plane, e y = e 0 + L y := isom_apply_eq e
  have himg : e '' S = (fun p : Plane => p + e 0) '' (L.toLinearMap '' S) := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨L y, ⟨y, hy, rfl⟩, ?_⟩
      rw [heL y, add_comm]
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [heL y, add_comm]; rfl
  rw [himg, volume_add_right, Measure.addHaar_image_linearMap]
  have inner_eq : ∀ (p q : Plane), inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
    intro p q
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  set u := L (mkP 1 0)
  set v := L (mkP 0 1)
  have hu : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
    rw [← norm_sq_plane, show ‖u‖ = ‖mkP 1 0‖ from L.norm_map _, norm_sq_plane]; simp
  have hv : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
    rw [← norm_sq_plane, show ‖v‖ = ‖mkP 0 1‖ from L.norm_map _, norm_sq_plane]; simp
  have huv : u 0 * v 0 + u 1 * v 1 = 0 := by
    rw [← inner_eq, show inner ℝ u v = inner ℝ (mkP 1 0) (mkP 0 1) from L.inner_map_map _ _,
      inner_eq]
    simp
  have hdet : LinearMap.det L.toLinearMap = u 0 * v 1 - v 0 * u 1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hb0 : b 0 = mkP 1 0 := by apply plane_ext <;> simp [b]
    have hb1 : b 1 = mkP 0 1 := by apply plane_ext <;> simp [b]
    simp only [LinearMap.toMatrix_apply, b]
    change (L (b 0)) 0 * (L (b 1)) 1 - (L (b 1)) 0 * (L (b 0)) 1 = u 0 * v 1 - v 0 * u 1
    rw [hb0, hb1]
  have hdet_sq : (LinearMap.det L.toLinearMap) ^ 2 = 1 := by
    rw [hdet]
    nlinarith [hu, hv, huv]
  have hdet_abs : |LinearMap.det L.toLinearMap| = 1 := by
    have : |LinearMap.det L.toLinearMap| ^ 2 = 1 := by rw [sq_abs, hdet_sq]
    nlinarith [abs_nonneg (LinearMap.det L.toLinearMap)]
  rw [hdet_abs, ENNReal.ofReal_one, one_mul]

lemma det_rhLinMap : LinearMap.det rhLinMap = Real.sqrt 3 / 2 := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, b, rhLinMap]

lemma volume_unitRhombus :
    volume unitRhombus = ENNReal.ofReal (Real.sqrt 3 / 2) * volume unitSquare := by
  rw [unitRhombus_eq_image, Measure.addHaar_image_linearMap volume rhLinMap unitSquare,
    det_rhLinMap, abs_of_pos (by positivity)]

lemma volume_smul_plane (lam : ℝ) (S : Set Plane) :
    volume ((fun x : Plane => lam • x) '' S) = ENNReal.ofReal (lam ^ 2) * volume S := by
  have himg : (fun x : Plane => lam • x) '' S =
      ((lam • (LinearMap.id : Plane →ₗ[ℝ] Plane)) '' S) := rfl
  rw [himg, Measure.addHaar_image_linearMap]
  have hdet : LinearMap.det (lam • (LinearMap.id : Plane →ₗ[ℝ] Plane)) = lam ^ 2 := by
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
  rw [hdet, abs_of_nonneg (sq_nonneg lam)]

lemma volume_unitSquare_pos : 0 < volume unitSquare := by
  have hopen : IsOpen (interior unitSquare) := isOpen_interior
  have hne : (interior unitSquare).Nonempty := by
    rw [interior_unitSquare_eq]
    refine ⟨mkP (1 / 2) (1 / 2), ?_, ?_⟩
    · simp only [mkP_zero_coord, Set.mem_Ioo]; norm_num
    · simp only [mkP_one_coord, Set.mem_Ioo]; norm_num
  exact lt_of_lt_of_le (hopen.measure_pos volume hne) (measure_mono interior_subset)

lemma volume_unitSquare_ne_top : volume unitSquare ≠ ⊤ := by
  have hsub : unitSquare ⊆ Metric.closedBall (0 : Plane) 2 := by
    intro x hx
    rw [unitSquare_eq_set] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 4 := by
      rw [norm_sq_plane]
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    nlinarith [norm_nonneg x]
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top)

lemma volume_unitSquare_boundary : volume (unitSquare \ interior unitSquare) = 0 := by
  let Lx : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => mkP (p 0) 0
      map_add' := fun p q => by apply plane_ext <;> simp
      map_smul' := fun c p => by apply plane_ext <;> simp }
  let Ly : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => mkP 0 (p 1)
      map_add' := fun p q => by apply plane_ext <;> simp
      map_smul' := fun c p => by apply plane_ext <;> simp }
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdetx : LinearMap.det Lx = 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b, Lx]
  have hdety : LinearMap.det Ly = 0 := by
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, b, Ly]
  have hvx : volume (Lx '' unitSquare) = 0 := by
    rw [Measure.addHaar_image_linearMap, hdetx]; simp
  have hvy : volume (Ly '' unitSquare) = 0 := by
    rw [Measure.addHaar_image_linearMap, hdety]; simp
  have hvx1 : volume ((fun p => p + mkP 0 1) '' (Lx '' unitSquare)) = 0 := by
    rw [volume_add_right, hvx]
  have hvy1 : volume ((fun p => p + mkP 1 0) '' (Ly '' unitSquare)) = 0 := by
    rw [volume_add_right, hvy]
  have hcov : unitSquare \ interior unitSquare ⊆
      (Lx '' unitSquare) ∪ ((fun p => p + mkP 0 1) '' (Lx '' unitSquare)) ∪
      (Ly '' unitSquare) ∪ ((fun p => p + mkP 1 0) '' (Ly '' unitSquare)) := by
    intro x ⟨hx, hni⟩
    rw [unitSquare_eq_set] at hx
    rw [interior_unitSquare_eq] at hni
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_Icc] at hx hni
    have hcases : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 1 = 1 := by
      by_contra h
      push Not at h
      exact hni ⟨⟨lt_of_le_of_ne hx.1.1 (Ne.symm h.1), lt_of_le_of_ne hx.1.2 h.2.1⟩,
                 ⟨lt_of_le_of_ne hx.2.1 (Ne.symm h.2.2.1), lt_of_le_of_ne hx.2.2 h.2.2.2⟩⟩
    rcases hcases with h0 | h1 | h2 | h3
    · left; right
      exact ⟨x, by rw [unitSquare_eq_set]; exact hx, by apply plane_ext <;> simp [Ly, h0]⟩
    · right
      exact ⟨mkP 0 (x 1),
        ⟨x, by rw [unitSquare_eq_set]; exact hx, by apply plane_ext <;> simp [Ly]⟩,
        by apply plane_ext <;> simp [h1]⟩
    · left; left; left
      exact ⟨x, by rw [unitSquare_eq_set]; exact hx, by apply plane_ext <;> simp [Lx, h2]⟩
    · left; left; right; refine ⟨mkP (x 0) 0, ⟨x, by rw [unitSquare_eq_set]; exact hx,
        by apply plane_ext <;> simp [Lx]⟩, by apply plane_ext <;> simp [h3]⟩
  exact measure_mono_null hcov
    (measure_union_null (measure_union_null (measure_union_null hvx hvx1) hvy) hvy1)

lemma volume_unitRhombus_boundary : volume (unitRhombus \ interior unitRhombus) = 0 := by
  let hHomeo : Plane ≃ₜ Plane := rhLinEquiv.toContinuousLinearEquiv.toHomeomorph
  have hrh : unitRhombus = hHomeo '' unitSquare := unitRhombus_eq_image
  have hdiff : unitRhombus \ interior unitRhombus =
      rhLinMap '' (unitSquare \ interior unitSquare) := by
    rw [hrh, ← hHomeo.image_interior, ← Set.image_sdiff hHomeo.injective]
    rfl
  rw [hdiff, Measure.addHaar_image_linearMap, volume_unitSquare_boundary, mul_zero]

lemma volume_allowedTile_boundary {K : Set Plane} (hK : IsAllowedTile K) :
    volume (K \ interior K) = 0 := by
  rcases hK with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · have hdiff : e '' unitSquare \ interior (e '' unitSquare) =
        e '' (unitSquare \ interior unitSquare) := by
      have himg : interior (e '' unitSquare) = e '' interior unitSquare :=
        (e.toHomeomorph.image_interior unitSquare).symm
      rw [himg, ← Set.image_sdiff e.injective]
    rw [hdiff, volume_isom, volume_unitSquare_boundary]
  · have hdiff : e '' unitRhombus \ interior (e '' unitRhombus) =
        e '' (unitRhombus \ interior unitRhombus) := by
      have himg : interior (e '' unitRhombus) = e '' interior unitRhombus :=
        (e.toHomeomorph.image_interior unitRhombus).symm
      rw [himg, ← Set.image_sdiff e.injective]
    rw [hdiff, volume_isom, volume_unitRhombus_boundary]

lemma measurableSet_allowedTile {K : Set Plane} (hK : IsAllowedTile K) : MeasurableSet K := by
  have hclosed_sq : IsClosed unitSquare := by
    rw [unitSquare_eq_set]
    have h0 : Continuous (fun p : Plane => p 0) :=
      (continuous_apply (0 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    have h1 : Continuous (fun p : Plane => p 1) :=
      (continuous_apply (1 : Fin 2)).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
    exact (isClosed_Icc.preimage h0).inter (isClosed_Icc.preimage h1)
  have hclosed_rh : IsClosed unitRhombus := by
    let hHomeo : Plane ≃ₜ Plane := rhLinEquiv.toContinuousLinearEquiv.toHomeomorph
    have hrh : unitRhombus = hHomeo '' unitSquare := unitRhombus_eq_image
    rw [hrh]
    exact hHomeo.isClosed_image.mpr hclosed_sq
  rcases hK with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact (e.toHomeomorph.isClosed_image.mpr hclosed_sq).measurableSet
  · exact (e.toHomeomorph.isClosed_image.mpr hclosed_rh).measurableSet

lemma volume_biUnion_disjoint_tiles (F : Finset (Set Plane))
    (hF : ∀ K ∈ F, IsAllowedTile K)
    (hdisj : ∀ K₁ ∈ F, ∀ K₂ ∈ F, K₁ ≠ K₂ → Disjoint (interior K₁) (interior K₂)) :
    volume (⋃ K ∈ F, K) = ∑ K ∈ F, volume K := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert K S hKS ih =>
    have hK : IsAllowedTile K := hF K (Finset.mem_insert_self _ _)
    have hS : ∀ L ∈ S, IsAllowedTile L := fun L hL => hF L (Finset.mem_insert_of_mem hL)
    have hdisjS : ∀ K₁ ∈ S, ∀ K₂ ∈ S, K₁ ≠ K₂ → Disjoint (interior K₁) (interior K₂) :=
      fun K₁ h1 K₂ h2 => hdisj K₁ (Finset.mem_insert_of_mem h1) K₂ (Finset.mem_insert_of_mem h2)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hKS]
    have hnull : volume (K ∩ ⋃ L ∈ S, L) = 0 := by
      rw [Set.inter_iUnion₂]
      refine (measure_biUnion_null_iff S.countable_toSet).mpr ?_
      intro L hLS
      have hKL : K ≠ L := fun h => hKS (h ▸ hLS)
      have hsub_bd : K ∩ L ⊆ (K \ interior K) ∪ (L \ interior L) := by
        intro x ⟨hxK, hxL⟩
        by_cases hiK : x ∈ interior K
        · right; refine ⟨hxL, fun hiL => ?_⟩
          exact Set.disjoint_left.mp
            (hdisj K (Finset.mem_insert_self _ _) L (Finset.mem_insert_of_mem hLS) hKL) hiK hiL
        · left; exact ⟨hxK, hiK⟩
      exact measure_mono_null hsub_bd
        (measure_union_null (volume_allowedTile_boundary hK)
          (volume_allowedTile_boundary (hS L hLS)))
    have hmeasS : MeasurableSet (⋃ L ∈ S, L) :=
      S.measurableSet_biUnion (fun L hL => measurableSet_allowedTile (hS L hL))
    have hadd := measure_union_add_inter (μ := volume) K hmeasS
    rw [hnull, add_zero] at hadd
    rw [hadd, ih hS hdisjS]

lemma not_both_square_and_rhombus (K : Set Plane) : ¬ (IsUnitSquare K ∧ IsUnitRhombus K) := by
  rintro ⟨⟨e₁, h1⟩, ⟨e₂, h2⟩⟩
  have hv1 : volume K = volume unitSquare := by rw [h1, volume_isom]
  have hv2 : volume K = ENNReal.ofReal (Real.sqrt 3 / 2) * volume unitSquare := by
    rw [h2, volume_isom, volume_unitRhombus]
  have heq : (1 : ENNReal) * volume unitSquare =
      ENNReal.ofReal (Real.sqrt 3 / 2) * volume unitSquare := by
    conv_lhs => rw [one_mul, ← hv1, hv2]
  have hcoef : (1 : ENNReal) = ENNReal.ofReal (Real.sqrt 3 / 2) :=
    (ENNReal.mul_left_inj (ne_of_gt volume_unitSquare_pos) volume_unitSquare_ne_top).mp heq
  have h1' : ENNReal.ofReal (1 : ℝ) = ENNReal.ofReal (Real.sqrt 3 / 2) := by
    simpa using hcoef
  have hreal : (1 : ℝ) = Real.sqrt 3 / 2 :=
    (ENNReal.ofReal_eq_ofReal_iff zero_le_one (by positivity)).mp h1'
  nlinarith [sqrt3_sq]

lemma volume_sum_squares_rhombi (F : Finset (Set Plane)) (hF : ∀ K ∈ F, IsAllowedTile K) :
    ∃ a b : ℕ,
      (∀ K ∈ F, IsUnitSquare K → 0 < a) ∧
      (∀ K ∈ F, IsUnitRhombus K → 0 < b) ∧
      ∑ K ∈ F, volume K =
        ENNReal.ofReal ((a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2)) * volume unitSquare := by
  classical
  let Fs := F.filter IsUnitSquare
  let Fr := F.filter IsUnitRhombus
  refine ⟨Fs.card, Fr.card, ?_, ?_, ?_⟩
  · intro K hKF hKs
    exact Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨hKF, hKs⟩⟩
  · intro K hKF hKr
    exact Finset.card_pos.mpr ⟨K, Finset.mem_filter.mpr ⟨hKF, hKr⟩⟩
  · have hdisj : Disjoint Fs Fr := by
      rw [Finset.disjoint_left]
      intro K h1 h2
      exact not_both_square_and_rhombus K
        ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    have hunion : Fs ∪ Fr = F := by
      ext K
      simp only [Fs, Fr, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases hF K h with hs | hr
        · exact Or.inl ⟨h, hs⟩
        · exact Or.inr ⟨h, hr⟩
    rw [← hunion, Finset.sum_union hdisj]
    have hs_sum : ∑ K ∈ Fs, volume K = (Fs.card : ENNReal) * volume unitSquare := by
      calc ∑ K ∈ Fs, volume K
          = ∑ _K ∈ Fs, volume unitSquare := Finset.sum_congr rfl fun K hK => by
            rcases (Finset.mem_filter.mp hK).2 with ⟨e, rfl⟩; exact volume_isom e unitSquare
        _ = (Fs.card : ENNReal) * volume unitSquare := by simp
    have hr_sum : ∑ K ∈ Fr, volume K =
        (Fr.card : ENNReal) * (ENNReal.ofReal (Real.sqrt 3 / 2) * volume unitSquare) := by
      calc ∑ K ∈ Fr, volume K
          = ∑ _K ∈ Fr, (ENNReal.ofReal (Real.sqrt 3 / 2) * volume unitSquare) :=
            Finset.sum_congr rfl fun K hK => by
              rcases (Finset.mem_filter.mp hK).2 with ⟨e, rfl⟩
              rw [volume_isom, volume_unitRhombus]
        _ = (Fr.card : ENNReal) * (ENNReal.ofReal (Real.sqrt 3 / 2) * volume unitSquare) := by simp
    rw [hs_sum, hr_sum, ← mul_assoc, ← add_mul]
    congr 1
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

lemma noExactSquareDissection_proof : NoExactSquareDissection := by
  intro lam hlam F hF hcov hdisj K hKF hKrh
  have hsub : ∀ L ∈ F, ∀ p ∈ L, 0 ≤ p 1 := by
    intro L hLF p hpL
    have hp : p ∈ (fun x : Plane => lam • x) '' unitSquare := by
      rw [← hcov]; exact Set.mem_biUnion hLF hpL
    rcases hp with ⟨y, hy, rfl⟩
    rw [unitSquare_eq_set] at hy
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (le_of_lt hlam) hy.2.1
  have hbot : (⋃ L ∈ F, bottomSlice L) = Set.Icc (0 : ℝ) lam := by
    ext x
    simp only [Set.mem_iUnion, bottomSlice, Set.mem_ofPred_eq, Set.mem_Icc]
    have hmem : (∃ L, ∃ (_ : L ∈ F), mkP x 0 ∈ L) ↔
        mkP x 0 ∈ (fun p : Plane => lam • p) '' unitSquare := by
      rw [← hcov]; simp
    rw [hmem]
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hy, hyeq⟩
      rw [unitSquare_eq_set] at hy
      have hx := congrArg (fun p : Plane => p 0) hyeq
      simp only [PiLp.smul_apply, smul_eq_mul, mkP_zero_coord] at hx
      rw [← hx]
      exact ⟨mul_nonneg (le_of_lt hlam) hy.1.1, by nlinarith [hy.1.2]⟩
    · rintro ⟨hx0, hxl⟩
      refine ⟨mkP (x / lam) 0, ?_, ?_⟩
      · rw [unitSquare_eq_set]
        simp only [Set.mem_ofPred_eq, mkP_zero_coord, mkP_one_coord, Set.mem_Icc]
        exact ⟨⟨div_nonneg hx0 (le_of_lt hlam), (div_le_one hlam).mpr hxl⟩,
          ⟨le_rfl, zero_le_one⟩⟩
      · apply plane_ext
        · simp [mul_div_cancel₀ x (ne_of_gt hlam)]
        · simp
  obtain ⟨n, rfl⟩ := lam_nat_of_dissection hlam hF hsub hbot hdisj
  have hvol_lhs : volume (⋃ L ∈ F, L) = ENNReal.ofReal ((n : ℝ) ^ 2) * volume unitSquare := by
    rw [hcov, volume_smul_plane]
  obtain ⟨a, b, _, hb_pos_of, hsum⟩ := volume_sum_squares_rhombi F hF
  have hvol_rhs : volume (⋃ L ∈ F, L) =
      ENNReal.ofReal ((a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2)) * volume unitSquare := by
    rw [volume_biUnion_disjoint_tiles F hF hdisj, hsum]
  have heq : ENNReal.ofReal ((n : ℝ) ^ 2) * volume unitSquare =
      ENNReal.ofReal ((a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2)) * volume unitSquare := by
    rw [← hvol_lhs, hvol_rhs]
  have hcoef := (ENNReal.mul_left_inj (ne_of_gt volume_unitSquare_pos)
    volume_unitSquare_ne_top).mp heq
  have hreal : (n : ℝ) ^ 2 = (a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2) :=
    (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (by positivity)).mp hcoef
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hb_pos_of K hKF hKrh))
  set q : ℚ := (2 * ((n : ℚ) ^ 2 - (a : ℚ))) / (b : ℚ)
  have hsq3 : (q : ℝ) = Real.sqrt 3 := by
    simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast]
    rw [div_eq_iff hb0]
    linarith
  exact irrational_sqrt3 ⟨q, hsq3⟩

lemma noExactRhombusDissection_proof : NoExactRhombusDissection := by
  intro lam hlam F hF hcov hdisj K hKF hKsq
  have hsub : ∀ L ∈ F, ∀ p ∈ L, 0 ≤ p 1 := by
    intro L hLF p hpL
    have hp : p ∈ (fun x : Plane => lam • x) '' unitRhombus := by
      rw [← hcov]; exact Set.mem_biUnion hLF hpL
    rcases hp with ⟨y, ⟨s, t, hs, ht, rfl⟩, rfl⟩
    simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, mkP_one_coord, smul_eq_mul]
    have ht3 : 0 ≤ t * (Real.sqrt 3 / 2) := mul_nonneg ht.1 (by positivity)
    nlinarith [hlam]
  have hbot : (⋃ L ∈ F, bottomSlice L) = Set.Icc (0 : ℝ) lam := by
    ext x
    simp only [Set.mem_iUnion, bottomSlice, Set.mem_ofPred_eq, Set.mem_Icc]
    have hmem : (∃ L, ∃ (_ : L ∈ F), mkP x 0 ∈ L) ↔
        mkP x 0 ∈ (fun p : Plane => lam • p) '' unitRhombus := by
      rw [← hcov]; simp
    rw [hmem]
    simp only [Set.mem_image, unitRhombus, parallelogram, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, t, hs, ht, rfl⟩, hyeq⟩
      have hy := congrArg (fun p : Plane => p 1) hyeq
      have hx := congrArg (fun p : Plane => p 0) hyeq
      simp only [PiLp.smul_apply, PiLp.add_apply, mkP_one_coord,
        mkP_zero_coord, smul_eq_mul, mul_zero, mul_one, zero_add] at hy hx
      have ht0 : t = 0 := by
        have hpos : 0 < lam * (Real.sqrt 3 / 2) := by positivity
        have hmul : lam * (Real.sqrt 3 / 2) * t = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hpos)
      rw [ht0, zero_mul, add_zero] at hx
      rw [← hx]
      exact ⟨mul_nonneg (le_of_lt hlam) hs.1, by nlinarith [hs.2]⟩
    · rintro ⟨hx0, hxl⟩
      refine ⟨mkP (x / lam) 0, ⟨x / lam, 0,
        ⟨div_nonneg hx0 (le_of_lt hlam), (div_le_one hlam).mpr hxl⟩,
        ⟨le_rfl, zero_le_one⟩, by apply plane_ext <;> simp⟩, ?_⟩
      apply plane_ext
      · simp [mul_div_cancel₀ x (ne_of_gt hlam)]
      · simp
  obtain ⟨n, rfl⟩ := lam_nat_of_dissection hlam hF hsub hbot hdisj
  have hvol_lhs : volume (⋃ L ∈ F, L) =
      ENNReal.ofReal ((n : ℝ) ^ 2 * (Real.sqrt 3 / 2)) * volume unitSquare := by
    rw [hcov, volume_smul_plane, volume_unitRhombus, ← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
  obtain ⟨a, b, ha_pos_of, _, hsum⟩ := volume_sum_squares_rhombi F hF
  have hvol_rhs : volume (⋃ L ∈ F, L) =
      ENNReal.ofReal ((a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2)) * volume unitSquare := by
    rw [volume_biUnion_disjoint_tiles F hF hdisj, hsum]
  have heq : ENNReal.ofReal ((n : ℝ) ^ 2 * (Real.sqrt 3 / 2)) * volume unitSquare =
      ENNReal.ofReal ((a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2)) * volume unitSquare := by
    rw [← hvol_lhs, hvol_rhs]
  have hcoef := (ENNReal.mul_left_inj (ne_of_gt volume_unitSquare_pos)
    volume_unitSquare_ne_top).mp heq
  have hreal : (n : ℝ) ^ 2 * (Real.sqrt 3 / 2) = (a : ℝ) + (b : ℝ) * (Real.sqrt 3 / 2) :=
    (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hcoef
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (ha_pos_of K hKF hKsq)
  have hnb_ne : ((n : ℝ) ^ 2 - (b : ℝ)) ≠ 0 := by
    intro hz
    have : ((n : ℝ) ^ 2 - (b : ℝ)) * (Real.sqrt 3 / 2) = (a : ℝ) := by linarith
    rw [hz, zero_mul] at this
    linarith
  set q : ℚ := (2 * (a : ℚ)) / ((n : ℚ) ^ 2 - (b : ℚ))
  have hsq3 : (q : ℝ) = Real.sqrt 3 := by
    simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_pow,
      Rat.cast_natCast]
    rw [div_eq_iff hnb_ne]
    linarith
  exact irrational_sqrt3 ⟨q, hsq3⟩

end OMA.P_mo_431253

theorem OMA.solution : type_of% @OMA.S_mo_431253.main :=
  ⟨⟨OMA.P_mo_431253.fibTiling,
    OMA.P_mo_431253.isPlaneTiling_fibTiling,
    OMA.P_mo_431253.isNonPeriodic_fibTiling,
    ⟨OMA.P_mo_431253.isNonPeriodic_fibTiling,
     OMA.P_mo_431253.hasFinitePrototiles_fibTiling,
     OMA.P_mo_431253.isRepetitive_fibTiling⟩,
    OMA.P_mo_431253.isPrimitiveSubstitutionTiling_fibTiling⟩,
   OMA.P_mo_431253.noExactSquareDissection_proof,
   OMA.P_mo_431253.noExactRhombusDissection_proof⟩
