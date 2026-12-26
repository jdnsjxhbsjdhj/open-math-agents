import OMAReductions.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1

/-!
# 3-Manifold Structure of the Ideal 4×5 Chessboard Complex

Proves `OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1.H1`:
every point `x ∈ IdealChessboard` admits an open neighborhood homeomorphic to an open subset of
`EuclideanSpace ℝ (Fin 3)`.

Every point `x ∈ IdealChessboard` has nonattacking rook support `S ⊆ Fin 4 × Fin 5` of size
`k ∈ {2, 3, 4}`. By row/column permutation symmetry (`Equiv.Perm (Fin 4) × Equiv.Perm (Fin 5)`),
it suffices to give an explicit piecewise-linear chart in `ℝ³` around points whose support
contains `{(0, 0), (1, 1)}` (in fact the single `k = 2` chart already covers EVERY point whose
support contains `{(0, 0), (1, 1)}`, including `k = 3` and `k = 4`!).

WAIT: Indeed! Every point of `IdealChessboard` has at least two active cells `c₀ ≠ c₁` with
`c₀.1 ≠ c₁.1` and `c₀.2 ≠ c₁.2`! Permuting `c₀ ↦ (0, 0)` and `c₁ ↦ (1, 1)` puts `x` directly into
the single open neighborhood `U = {y ∈ IdealChessboard | 0 < y (0, 0) ∧ 0 < y (1, 1)}` — no
`k = 2, 3, 4` case split is even needed! The single open star of the edge `{(0, 0), (1, 1)}` is
homeomorphic via the piecewise-linear 6-sector hexagonal cone to the open subset
`V = {(t, p, q) ∈ ℝ³ | 0 < t ∧ t + max |p| (max |q| |p - q|) < 1}` of `ℝ³`.
-/

namespace ChessboardManifold

open OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link
open Set Topology
open scoped BigOperators

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Row/column permutation symmetry -/

private lemma exists_perm_of_ne {m : ℕ} (hm : 2 ≤ m) {a b : Fin m} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin m), σ ⟨0, by omega⟩ = a ∧ σ ⟨1, by omega⟩ = b := by
  let f0 : Fin m := ⟨0, by omega⟩
  let f1 : Fin m := ⟨1, by omega⟩
  let σ₀ : Equiv.Perm (Fin m) := Equiv.swap f0 a
  let c : Fin m := σ₀.symm b
  have hc0 : c ≠ f0 := by
    intro h
    have h1 : b = a := by
      calc b = σ₀ c := (σ₀.apply_symm_apply b).symm
        _ = σ₀ f0 := by rw [h]
        _ = a := Equiv.swap_apply_left f0 a
    exact hab h1.symm
  refine ⟨(Equiv.swap f1 c).trans σ₀, ?_, ?_⟩
  · change σ₀ (Equiv.swap f1 c f0) = a
    have h01 : f0 ≠ f1 := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    rw [Equiv.swap_apply_of_ne_of_ne h01 hc0.symm]
    exact Equiv.swap_apply_left f0 a
  · change σ₀ (Equiv.swap f1 c f1) = b
    rw [Equiv.swap_apply_left]
    exact σ₀.apply_symm_apply b

private def cellPerm (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) : Equiv.Perm Cell :=
  Equiv.prodCongr σ τ

private noncomputable def coordPerm (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) :
    ChessCoordinates → ChessCoordinates :=
  fun x => WithLp.toLp 2 (fun c : Cell => x (cellPerm σ τ c))

private lemma coordPerm_apply (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5))
    (x : ChessCoordinates) (c : Cell) :
    coordPerm σ τ x c = x (cellPerm σ τ c) := rfl

private lemma continuous_coordPerm (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) :
    Continuous (coordPerm σ τ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Cell => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro c
  exact PiLp.continuous_apply 2 (fun _ : Cell => ℝ) (cellPerm σ τ c)

private lemma coordPerm_mem (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5))
    {x : ChessCoordinates} (hx : x ∈ IdealChessboard) :
    coordPerm σ τ x ∈ IdealChessboard := by
  rcases hx with ⟨hnn, hsum, hrook, c₀, d₀, hne₀, hc₀, hd₀⟩
  refine ⟨fun c => hnn _, ?_, ?_, ?_⟩
  · change ∑ c : Cell, x (cellPerm σ τ c) = 1
    rw [Equiv.sum_comp (cellPerm σ τ) (fun c : Cell => x c)]
    exact hsum
  · intro c d hcd hc hd
    have hcd' : cellPerm σ τ c ≠ cellPerm σ τ d := fun h => hcd ((cellPerm σ τ).injective h)
    have h := hrook _ _ hcd' hc hd
    exact ⟨fun hr => h.1 (congrArg σ hr), fun hcol => h.2 (congrArg τ hcol)⟩
  · refine ⟨(cellPerm σ τ).symm c₀, (cellPerm σ τ).symm d₀,
      fun h => hne₀ ((cellPerm σ τ).symm.injective h), ?_, ?_⟩
    · simpa [coordPerm_apply] using hc₀
    · simpa [coordPerm_apply] using hd₀

private noncomputable def idealPermHomeo (σ : Equiv.Perm (Fin 4)) (τ : Equiv.Perm (Fin 5)) :
    ↥IdealChessboard ≃ₜ ↥IdealChessboard where
  toFun x := ⟨coordPerm σ τ x.1, coordPerm_mem σ τ x.2⟩
  invFun x := ⟨coordPerm σ.symm τ.symm x.1, coordPerm_mem σ.symm τ.symm x.2⟩
  left_inv x := by
    ext ⟨r, col⟩
    simp [coordPerm_apply, cellPerm]
  right_inv x := by
    ext ⟨r, col⟩
    simp [coordPerm_apply, cellPerm]
  continuous_toFun := ((continuous_coordPerm σ τ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_coordPerm σ.symm τ.symm).comp continuous_subtype_val).subtype_mk _

/-! ### The 6-cycle link of the edge `{(0, 0), (1, 1)}` -/

private abbrev cA : Cell := (0, 0)
private abbrev cB : Cell := (1, 1)
private abbrev c0 : Cell := (2, 2)
private abbrev c1 : Cell := (3, 3)
private abbrev c2 : Cell := (2, 4)
private abbrev c3 : Cell := (3, 2)
private abbrev c4 : Cell := (2, 3)
private abbrev c5 : Cell := (3, 4)

/-- Open star of the edge `{(0, 0), (1, 1)}` in `IdealChessboard`. -/
private def starSet : Set ↥IdealChessboard :=
  {y | 0 < y.1 cA ∧ 0 < y.1 cB}

private lemma isOpen_starSet : IsOpen starSet := by
  have hA : Continuous (fun y : ↥IdealChessboard => y.1 cA) :=
    (PiLp.continuous_apply 2 (fun _ : Cell => ℝ) cA).comp continuous_subtype_val
  have hB : Continuous (fun y : ↥IdealChessboard => y.1 cB) :=
    (PiLp.continuous_apply 2 (fun _ : Cell => ℝ) cB).comp continuous_subtype_val
  exact (isOpen_lt continuous_const hA).inter (isOpen_lt continuous_const hB)

/-- Hexagonal norm `‖(p, q)‖_hex = max (|p|, max (|q|, |p - q|))` on `ℝ²`. -/
private def hexNorm (p q : ℝ) : ℝ :=
  max |p| (max |q| |p - q|)

/-- The 6 piecewise-linear barycentric coordinates on the 6-sector hexagonal fan in `ℝ²`. -/
private def w0 (p q : ℝ) : ℝ := max (p - max q 0) 0
private def w1 (p q : ℝ) : ℝ := max (min p q) 0
private def w2 (p q : ℝ) : ℝ := max (q - max p 0) 0
private def w3 (p q : ℝ) : ℝ := max (min q 0 - p) 0
private def w4 (p q : ℝ) : ℝ := max (-max p q) 0
private def w5 (p q : ℝ) : ℝ := max (min p 0 - q) 0

private lemma w_nonneg (p q : ℝ) :
    0 ≤ w0 p q ∧ 0 ≤ w1 p q ∧ 0 ≤ w2 p q ∧ 0 ≤ w3 p q ∧ 0 ≤ w4 p q ∧ 0 ≤ w5 p q :=
  ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _,
   le_max_right _ _, le_max_right _ _, le_max_right _ _⟩

private lemma hexNorm_nonneg (p q : ℝ) : 0 ≤ hexNorm p q :=
  le_trans (abs_nonneg p) (le_max_left _ _)

/-- Exact sum, linear reconstruction, and non-adjacent vanishing for the 6-sector fan. -/
private lemma hex_props (p q : ℝ) :
    (w0 p q + w1 p q + w2 p q + w3 p q + w4 p q + w5 p q = hexNorm p q) ∧
    (w0 p q + w1 p q - w3 p q - w4 p q = p) ∧
    (w1 p q + w2 p q - w4 p q - w5 p q = q) ∧
    (w0 p q = 0 ∨ w2 p q = 0) ∧ (w0 p q = 0 ∨ w3 p q = 0) ∧ (w0 p q = 0 ∨ w4 p q = 0) ∧
    (w1 p q = 0 ∨ w3 p q = 0) ∧ (w1 p q = 0 ∨ w4 p q = 0) ∧ (w1 p q = 0 ∨ w5 p q = 0) ∧
    (w2 p q = 0 ∨ w4 p q = 0) ∧ (w2 p q = 0 ∨ w5 p q = 0) ∧
    (w3 p q = 0 ∨ w5 p q = 0) := by
  unfold w0 w1 w2 w3 w4 w5 hexNorm
  rcases le_total 0 p with hp | hp <;> rcases le_total 0 q with hq | hq <;>
    rcases le_total p q with hpq | hqp
  · -- 0 ≤ p ≤ q (sector 1: w1 = p, w2 = q - p)
    have h1 : |p| = p := abs_of_nonneg hp
    have h2 : |q| = q := abs_of_nonneg hq
    have h3 : |p - q| = q - p := by rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, h3, max_eq_left hq, max_eq_left hp, min_eq_left hpq, min_eq_right hq,
      min_eq_right hp, max_eq_right hpq]
    have hm1 : max (p - q) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max p 0 = p := max_eq_left hp
    have hm3 : max (q - p) 0 = q - p := max_eq_left (by linarith)
    have hm4 : max (0 - p) 0 = 0 := max_eq_right (by linarith)
    have hm5 : max (-q) 0 = 0 := max_eq_right (by linarith)
    have hm6 : max (0 - q) 0 = 0 := max_eq_right (by linarith)
    have hm7 : max q (q - p) = q := max_eq_left (by linarith)
    have hm8 : max p q = q := max_eq_right hpq
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8]
    refine ⟨by ring, by ring, by ring, ?_⟩
    tauto
  · -- 0 ≤ q ≤ p (sector 0: w0 = p - q, w1 = q)
    have h1 : |p| = p := abs_of_nonneg hp
    have h2 : |q| = q := abs_of_nonneg hq
    have h3 : |p - q| = p - q := abs_of_nonneg (by linarith)
    rw [h1, h2, h3, max_eq_left hq, max_eq_left hp, min_eq_right hqp, min_eq_right hq,
      min_eq_right hp, max_eq_left hqp]
    have hm1 : max (p - q) 0 = p - q := max_eq_left (by linarith)
    have hm2 : max q 0 = q := max_eq_left hq
    have hm3 : max (q - p) 0 = 0 := max_eq_right (by linarith)
    have hm4 : max (0 - p) 0 = 0 := max_eq_right (by linarith)
    have hm5 : max (-p) 0 = 0 := max_eq_right (by linarith)
    have hm6 : max (0 - q) 0 = 0 := max_eq_right (by linarith)
    have hm7 : max p (max q (p - q)) = p := max_eq_left (max_le hqp (by linarith))
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    refine ⟨by ring, by ring, by ring, ?_⟩
    tauto
  · -- 0 ≤ p, q ≤ 0, p ≤ q → p = 0 ∧ q = 0
    have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0; subst hq0; norm_num
  · -- q ≤ 0 ≤ p (sector 5: w0 = p, w5 = -q)
    have h1 : |p| = p := abs_of_nonneg hp
    have h2 : |q| = -q := abs_of_nonpos hq
    have h3 : |p - q| = p - q := abs_of_nonneg (by linarith)
    rw [h1, h2, h3, max_eq_right hq, max_eq_left hp, min_eq_right hqp, min_eq_left hq,
      min_eq_right hp, max_eq_left hqp]
    have hm1 : max (p - 0) 0 = p := by rw [sub_zero]; exact max_eq_left hp
    have hm2 : max q 0 = 0 := max_eq_right hq
    have hm3 : max (q - p) 0 = 0 := max_eq_right (by linarith)
    have hm4 : max (-p) 0 = 0 := max_eq_right (by linarith)
    have hm5 : max (0 - q) 0 = -q := by rw [zero_sub]; exact max_eq_left (by linarith)
    have hm6 : max (-q) (p - q) = p - q := max_eq_right (by linarith)
    have hm7 : max p (p - q) = p - q := max_eq_right (by linarith)
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    refine ⟨by ring, by ring, by ring, ?_⟩
    tauto
  · -- p ≤ 0 ≤ q (sector 2: w2 = q, w3 = -p)
    have h1 : |p| = -p := abs_of_nonpos hp
    have h2 : |q| = q := abs_of_nonneg hq
    have h3 : |p - q| = q - p := by rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, h3, max_eq_left hq, max_eq_right hp, min_eq_left hpq, min_eq_right hq,
      min_eq_left hp, max_eq_right hpq]
    have hm1 : max (p - q) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max p 0 = 0 := max_eq_right hp
    have hm3 : max (q - 0) 0 = q := by rw [sub_zero]; exact max_eq_left hq
    have hm4 : max (0 - p) 0 = -p := by rw [zero_sub]; exact max_eq_left (by linarith)
    have hm5 : max (-q) 0 = 0 := max_eq_right (by linarith)
    have hm6 : max q (q - p) = q - p := max_eq_right (by linarith)
    have hm7 : max (-p) (q - p) = q - p := max_eq_right (by linarith)
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    refine ⟨by ring, by ring, by ring, ?_⟩
    tauto
  · -- p ≤ 0, 0 ≤ q, q ≤ p → p = 0 ∧ q = 0
    have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0; subst hq0; norm_num
  · -- p ≤ q ≤ 0 (sector 3: w3 = q - p, w4 = -q)
    have h1 : |p| = -p := abs_of_nonpos hp
    have h2 : |q| = -q := abs_of_nonpos hq
    have h3 : |p - q| = q - p := by rw [abs_of_nonpos (by linarith)]; ring
    rw [h1, h2, h3, max_eq_right hq, max_eq_right hp, min_eq_left hpq, min_eq_left hq,
      min_eq_left hp, max_eq_right hpq]
    have hm1 : max (p - 0) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max p 0 = 0 := max_eq_right hp
    have hm3 : max (q - 0) 0 = 0 := max_eq_right (by linarith)
    have hm4 : max (q - p) 0 = q - p := max_eq_left (by linarith)
    have hm5 : max (-q) 0 = -q := max_eq_left (by linarith)
    have hm6 : max (p - q) 0 = 0 := max_eq_right (by linarith)
    have hm7 : max (-p) (max (-q) (q - p)) = -p := max_eq_left (max_le (by linarith) (by linarith))
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7]
    refine ⟨by ring, by ring, by ring, ?_⟩
    tauto
  · -- q ≤ p ≤ 0 (sector 4: w4 = -p, w5 = p - q)
    have h1 : |p| = -p := abs_of_nonpos hp
    have h2 : |q| = -q := abs_of_nonpos hq
    have h3 : |p - q| = p - q := abs_of_nonneg (by linarith)
    rw [h1, h2, h3, max_eq_right hq, max_eq_right hp, min_eq_right hqp, min_eq_left hq,
      min_eq_left hp, max_eq_left hqp]
    have hm1 : max (p - 0) 0 = 0 := max_eq_right (by linarith)
    have hm2 : max q 0 = 0 := max_eq_right hq
    have hm3 : max (q - 0) 0 = 0 := max_eq_right (by linarith)
    have hm4 : max (q - p) 0 = 0 := max_eq_right (by linarith)
    have hm5 : max (-p) 0 = -p := max_eq_left (by linarith)
    have hm6 : max (p - q) 0 = p - q := max_eq_left (by linarith)
    have hm7 : max (-q) (p - q) = -q := max_eq_left (by linarith)
    have hm8 : max (-p) (-q) = -q := max_eq_right (by linarith)
    rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8]
    refine ⟨by ring, by ring, by ring, ?_⟩
    tauto

/-- Inverse uniqueness on the 6-cycle: any nonnegative tuple `(a0..a5)` with no non-adjacent
positive entries is recovered by `(w0..w5)` from `(a0 + a1 - a3 - a4, a1 + a2 - a4 - a5)`. -/
private lemma hex_recover {a0 a1 a2 a3 a4 a5 : ℝ}
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) (h5 : 0 ≤ a5)
    (h02 : a0 = 0 ∨ a2 = 0) (h03 : a0 = 0 ∨ a3 = 0) (h04 : a0 = 0 ∨ a4 = 0)
    (h13 : a1 = 0 ∨ a3 = 0) (h14 : a1 = 0 ∨ a4 = 0) (h15 : a1 = 0 ∨ a5 = 0)
    (h24 : a2 = 0 ∨ a4 = 0) (h25 : a2 = 0 ∨ a5 = 0) (h35 : a3 = 0 ∨ a5 = 0) :
    let p := a0 + a1 - a3 - a4
    let q := a1 + a2 - a4 - a5
    w0 p q = a0 ∧ w1 p q = a1 ∧ w2 p q = a2 ∧ w3 p q = a3 ∧ w4 p q = a4 ∧ w5 p q = a5 ∧
      hexNorm p q = a0 + a1 + a2 + a3 + a4 + a5 := by
  intro p q
  have hsum : hexNorm p q = w0 p q + w1 p q + w2 p q + w3 p q + w4 p q + w5 p q :=
    (hex_props p q).1.symm
  -- At most one of the 6 adjacent pairs can be nonzero
  have hcases :
      (a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0) ∨
      (a0 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0) ∨
      (a0 = 0 ∧ a1 = 0 ∧ a4 = 0 ∧ a5 = 0) ∨
      (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a5 = 0) ∨
      (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ∨
      (a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0) := by
    by_cases ha0 : a0 = 0
    · by_cases ha1 : a1 = 0
      · by_cases ha2 : a2 = 0
        · by_cases ha3 : a3 = 0
          · right; right; right; right; left; exact ⟨ha0, ha1, ha2, ha3⟩
          · right; right; right; left; exact ⟨ha0, ha1, ha2, h35.resolve_left ha3⟩
        · right; right; left; exact ⟨ha0, ha1, h24.resolve_left ha2, h25.resolve_left ha2⟩
      · right; left
        exact ⟨ha0, h13.resolve_left ha1, h14.resolve_left ha1, h15.resolve_left ha1⟩
    · have ha2 : a2 = 0 := h02.resolve_left ha0
      have ha3 : a3 = 0 := h03.resolve_left ha0
      have ha4 : a4 = 0 := h04.resolve_left ha0
      by_cases ha1 : a1 = 0
      · right; right; right; right; right; exact ⟨ha1, ha2, ha3, ha4⟩
      · left; exact ⟨ha2, ha3, ha4, h15.resolve_left ha1⟩
  have hrec : w0 p q = a0 ∧ w1 p q = a1 ∧ w2 p q = a2 ∧ w3 p q = a3 ∧ w4 p q = a4 ∧ w5 p q = a5 := by
    rcases hcases with ⟨z2, z3, z4, z5⟩ | ⟨z0, z3, z4, z5⟩ | ⟨z0, z1, z4, z5⟩ |
      ⟨z0, z1, z2, z5⟩ | ⟨z0, z1, z2, z3⟩ | ⟨z1, z2, z3, z4⟩
    · simp only [p, q, z2, z3, z4, z5, add_zero, sub_zero, w0, w1, w2, w3, w4, w5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [max_eq_left h1]; simp [max_eq_left h0]
      · rw [min_eq_right (by linarith)]; exact max_eq_left h1
      · rw [max_eq_left (by linarith : 0 ≤ a0 + a1)]; exact max_eq_right (by linarith)
      · rw [min_eq_right h1]; exact max_eq_right (by linarith)
      · rw [max_eq_left (by linarith : a1 ≤ a0 + a1)]; exact max_eq_right (by linarith)
      · rw [min_eq_right (by linarith : 0 ≤ a0 + a1)]; exact max_eq_right (by linarith)
    · simp only [p, q, z0, z3, z4, z5, zero_add, sub_zero, w0, w1, w2, w3, w4, w5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [max_eq_left (by linarith : 0 ≤ a1 + a2)]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : a1 ≤ a1 + a2)]; exact max_eq_left h1
      · rw [max_eq_left h1]; simp [max_eq_left h2]
      · rw [min_eq_right (by linarith : 0 ≤ a1 + a2)]; exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith : a1 ≤ a1 + a2)]; exact max_eq_right (by linarith)
      · rw [min_eq_right h1]; exact max_eq_right (by linarith)
    · simp only [p, q, z0, z1, z4, z5, zero_add, add_zero, zero_sub, sub_zero, w0, w1, w2, w3, w4, w5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [max_eq_left h2]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : -a3 ≤ a2)]; exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith : -a3 ≤ 0)]; simp [max_eq_left h2]
      · rw [min_eq_right h2]; simp [max_eq_left h3]
      · rw [max_eq_right (by linarith : -a3 ≤ a2)]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : -a3 ≤ 0)]; exact max_eq_right (by linarith)
    · simp only [p, q, z0, z1, z2, z5, add_zero, zero_sub, sub_zero, w0, w1, w2, w3, w4, w5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [max_eq_right (by linarith : -a4 ≤ 0)]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : -a3 - a4 ≤ -a4)]; exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith : -a3 - a4 ≤ 0)]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : -a4 ≤ 0), show -a4 - (-a3 - a4) = a3 by ring]
        exact max_eq_left h3
      · rw [max_eq_right (by linarith : -a3 - a4 ≤ -a4)]; simp [max_eq_left h4]
      · rw [min_eq_left (by linarith : -a3 - a4 ≤ 0)]; exact max_eq_right (by linarith)
    · simp only [p, q, z0, z1, z2, z3, add_zero, zero_sub, sub_zero, w0, w1, w2, w3, w4, w5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [max_eq_right (by linarith : -a4 - a5 ≤ 0)]; exact max_eq_right (by linarith)
      · rw [min_eq_right (by linarith : -a4 - a5 ≤ -a4)]; exact max_eq_right (by linarith)
      · rw [max_eq_right (by linarith : -a4 ≤ 0)]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : -a4 - a5 ≤ 0)]; exact max_eq_right (by linarith)
      · rw [max_eq_left (by linarith : -a4 - a5 ≤ -a4)]; simp [max_eq_left h4]
      · rw [min_eq_left (by linarith : -a4 ≤ 0), show -a4 - (-a4 - a5) = a5 by ring]
        exact max_eq_left h5
    · simp only [p, q, z1, z2, z3, z4, add_zero, zero_sub, sub_zero, w0, w1, w2, w3, w4, w5]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [max_eq_right (by linarith : -a5 ≤ 0)]; simp [max_eq_left h0]
      · rw [min_eq_right (by linarith : -a5 ≤ a0)]; exact max_eq_right (by linarith)
      · rw [max_eq_left h0]; exact max_eq_right (by linarith)
      · rw [min_eq_left (by linarith : -a5 ≤ 0)]; exact max_eq_right (by linarith)
      · rw [max_eq_left (by linarith : -a5 ≤ a0)]; exact max_eq_right (by linarith)
      · rw [min_eq_right h0]; simp [max_eq_left h5]
  refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2, ?_⟩
  rw [hsum, hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2]

/-! ### Open chart `starSet ≃ₜ chartTarget` in `ℝ³` -/

private def chartTarget : Set E3 :=
  {v | 0 < v 0 ∧ v 0 + hexNorm (v 1) (v 2) < 1}

private lemma isOpen_chartTarget : IsOpen chartTarget := by
  have h0 : Continuous (fun v : E3 => v 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have h1 : Continuous (fun v : E3 => v 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have h2 : Continuous (fun v : E3 => v 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hhex : Continuous (fun v : E3 => hexNorm (v 1) (v 2)) := by
    unfold hexNorm
    exact h1.abs.max (h2.abs.max (h1.sub h2).abs)
  exact (isOpen_lt continuous_const h0).inter (isOpen_lt (h0.add hhex) continuous_const)

private lemma starSet_vanish {y : ↥IdealChessboard} (hy : y ∈ starSet) (c : Cell)
    (hc : c ≠ cA ∧ c ≠ cB ∧ c ≠ c0 ∧ c ≠ c1 ∧ c ≠ c2 ∧ c ≠ c3 ∧ c ≠ c4 ∧ c ≠ c5) :
    y.1 c = 0 := by
  rcases y.2 with ⟨hnn, _, hrook, _⟩
  by_contra hne
  have hpos : 0 < y.1 c := lt_of_le_of_ne (hnn c) (Ne.symm hne)
  have hA := hrook c cA hc.1 hpos hy.1
  have hB := hrook c cB hc.2.1 hpos hy.2
  have hr0 : c.1 ≠ 0 := hA.1
  have hc0 : c.2 ≠ 0 := hA.2
  have hr1 : c.1 ≠ 1 := hB.1
  have hc1 : c.2 ≠ 1 := hB.2
  rcases hc with ⟨_, _, h0, h1, h2, h3, h4, h5⟩
  rcases c with ⟨r, col⟩
  fin_cases r <;> fin_cases col <;>
    first
    | exact hr0 rfl
    | exact hr1 rfl
    | exact hc0 rfl
    | exact hc1 rfl
    | exact h0 rfl
    | exact h1 rfl
    | exact h2 rfl
    | exact h3 rfl
    | exact h4 rfl
    | exact h5 rfl

private lemma starSet_sum_eq_one {y : ↥IdealChessboard} (hy : y ∈ starSet) :
    y.1 cA + y.1 cB + y.1 c0 + y.1 c1 + y.1 c2 + y.1 c3 + y.1 c4 + y.1 c5 = 1 := by
  have hsum : ∑ c : Cell, y.1 c = 1 := y.2.2.1
  have hzero : ∀ c : Cell, c ∉ ({cA, cB, c0, c1, c2, c3, c4, c5} : Finset Cell) → y.1 c = 0 := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    exact starSet_vanish hy c hc
  rw [← Finset.sum_subset (Finset.subset_univ ({cA, cB, c0, c1, c2, c3, c4, c5} : Finset Cell))
    (fun c _ hc => hzero c hc)] at hsum
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  linarith

private lemma starSet_nonadj {y : ↥IdealChessboard} {a b : Cell}
    (hab : a ≠ b) (hatt : a.1 = b.1 ∨ a.2 = b.2) :
    y.1 a = 0 ∨ y.1 b = 0 := by
  by_contra h
  push Not at h
  have ha : 0 < y.1 a := lt_of_le_of_ne (y.2.1 a) (Ne.symm h.1)
  have hb : 0 < y.1 b := lt_of_le_of_ne (y.2.1 b) (Ne.symm h.2)
  have hrook := y.2.2.2.1 a b hab ha hb
  rcases hatt with hr | hc
  · exact hrook.1 hr
  · exact hrook.2 hc

private noncomputable def toChart (y : ↥starSet) : E3 :=
  WithLp.toLp 2 ![
    y.1.1 cA,
    y.1.1 c0 + y.1.1 c1 - y.1.1 c3 - y.1.1 c4,
    y.1.1 c1 + y.1.1 c2 - y.1.1 c4 - y.1.1 c5]

private lemma toChart_mem (y : ↥starSet) : toChart y ∈ chartTarget := by
  have hrec := hex_recover
    (y.1.2.1 c0) (y.1.2.1 c1) (y.1.2.1 c2) (y.1.2.1 c3) (y.1.2.1 c4) (y.1.2.1 c5)
    (starSet_nonadj (by decide) (Or.inl rfl))
    (starSet_nonadj (by decide) (Or.inr rfl))
    (starSet_nonadj (by decide) (Or.inl rfl))
    (starSet_nonadj (by decide) (Or.inl rfl))
    (starSet_nonadj (by decide) (Or.inr rfl))
    (starSet_nonadj (by decide) (Or.inl rfl))
    (starSet_nonadj (by decide) (Or.inl rfl))
    (starSet_nonadj (by decide) (Or.inr rfl))
    (starSet_nonadj (by decide) (Or.inl rfl))
  have hsum := starSet_sum_eq_one y.2
  have hB : 0 < y.1.1 cB := y.2.2
  refine ⟨y.2.1, ?_⟩
  change y.1.1 cA + hexNorm (y.1.1 c0 + y.1.1 c1 - y.1.1 c3 - y.1.1 c4)
    (y.1.1 c1 + y.1.1 c2 - y.1.1 c4 - y.1.1 c5) < 1
  rw [hrec.2.2.2.2.2.2]
  linarith

private noncomputable def fromChartRaw (v : E3) : ChessCoordinates :=
  WithLp.toLp 2 fun c : Cell =>
    if c = cA then v 0
    else if c = cB then 1 - v 0 - hexNorm (v 1) (v 2)
    else if c = c0 then w0 (v 1) (v 2)
    else if c = c1 then w1 (v 1) (v 2)
    else if c = c2 then w2 (v 1) (v 2)
    else if c = c3 then w3 (v 1) (v 2)
    else if c = c4 then w4 (v 1) (v 2)
    else if c = c5 then w5 (v 1) (v 2)
    else 0

private lemma fromChartRaw_mem_ideal {v : E3} (hv : v ∈ chartTarget) :
    fromChartRaw v ∈ IdealChessboard := by
  have hp := hex_props (v 1) (v 2)
  have hwn := w_nonneg (v 1) (v 2)
  have hv0 : 0 < v 0 := hv.1
  have hvB : 0 < 1 - v 0 - hexNorm (v 1) (v 2) := by linarith [hv.2]
  refine ⟨?_, ?_, ?_, cA, cB, by decide, ?_, ?_⟩
  · intro c
    change (if c = cA then _ else _) ≥ 0
    split_ifs <;> linarith [hwn.1, hwn.2.1, hwn.2.2.1, hwn.2.2.2.1, hwn.2.2.2.2.1, hwn.2.2.2.2.2]
  · have hzero : ∀ c : Cell, c ∉ ({cA, cB, c0, c1, c2, c3, c4, c5} : Finset Cell) →
        fromChartRaw v c = 0 := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      change (if c = cA then _ else _) = 0
      simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
        hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({cA, cB, c0, c1, c2, c3, c4, c5} : Finset Cell))
      (fun c _ hc => hzero c hc)]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hA : fromChartRaw v cA = v 0 := by simp [fromChartRaw]
    have hB : fromChartRaw v cB = 1 - v 0 - hexNorm (v 1) (v 2) := by
      simp [fromChartRaw, cA, cB]
    have h0 : fromChartRaw v c0 = w0 (v 1) (v 2) := by simp [fromChartRaw, cA, cB, c0]
    have h1 : fromChartRaw v c1 = w1 (v 1) (v 2) := by simp [fromChartRaw, cA, cB, c0, c1]
    have h2 : fromChartRaw v c2 = w2 (v 1) (v 2) := by simp [fromChartRaw, cA, cB, c0, c1, c2]
    have h3 : fromChartRaw v c3 = w3 (v 1) (v 2) := by simp [fromChartRaw, cA, cB, c0, c1, c2, c3]
    have h4 : fromChartRaw v c4 = w4 (v 1) (v 2) := by
      simp [fromChartRaw, cA, cB, c0, c1, c2, c3, c4]
    have h5 : fromChartRaw v c5 = w5 (v 1) (v 2) := by
      simp [fromChartRaw, cA, cB, c0, c1, c2, c3, c4, c5]
    rw [hA, hB, h0, h1, h2, h3, h4, h5]
    linarith [hp.1]
  · intro a b hab ha hb
    have ha_mem : a ∈ ({cA, cB, c0, c1, c2, c3, c4, c5} : Finset Cell) := by
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : fromChartRaw v a = 0 := by
        change (if a = cA then _ else _) = 0
        simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1,
          hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2]
      linarith
    have hb_mem : b ∈ ({cA, cB, c0, c1, c2, c3, c4, c5} : Finset Cell) := by
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : fromChartRaw v b = 0 := by
        change (if b = cA then _ else _) = 0
        simp [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1,
          hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2.1, hnot.2.2.2.2.2.2.2]
      linarith
    rcases hp with ⟨_, _, _, h02, h03, h04, h13, h14, h15, h24, h25, h35⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      try exact absurd rfl hab
      try decide
      all_goals
        exfalso
        simp only [fromChartRaw, PiLp.toLp_apply, cA, cB, c0, c1, c2, c3, c4, c5,
          Prod.mk.injEq, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte] at ha hb
        first
        | (rcases h02 with h | h <;> linarith)
        | (rcases h03 with h | h <;> linarith)
        | (rcases h04 with h | h <;> linarith)
        | (rcases h13 with h | h <;> linarith)
        | (rcases h14 with h | h <;> linarith)
        | (rcases h15 with h | h <;> linarith)
        | (rcases h24 with h | h <;> linarith)
        | (rcases h25 with h | h <;> linarith)
        | (rcases h35 with h | h <;> linarith)
  · simpa [fromChartRaw] using hv0
  · simpa [fromChartRaw, cA, cB] using hvB

private lemma fromChartRaw_mem_star {v : E3} (hv : v ∈ chartTarget) :
    (⟨fromChartRaw v, fromChartRaw_mem_ideal hv⟩ : ↥IdealChessboard) ∈ starSet := by
  refine ⟨?_, ?_⟩
  · simpa [fromChartRaw] using hv.1
  · simp only [fromChartRaw, PiLp.toLp_apply, cA, cB, Prod.mk.injEq, Fin.reduceEq,
      and_self, ↓reduceIte]
    linarith [hv.2]

private lemma continuous_fromChartRaw : Continuous fromChartRaw := by
  have h0 : Continuous (fun v : E3 => v 0) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
  have h1 : Continuous (fun v : E3 => v 1) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
  have h2 : Continuous (fun v : E3 => v 2) := PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
  have hhex : Continuous (fun v : E3 => hexNorm (v 1) (v 2)) :=
    h1.abs.max (h2.abs.max (h1.sub h2).abs)
  have hw0 : Continuous (fun v : E3 => w0 (v 1) (v 2)) :=
    (h1.sub (h2.max continuous_const)).max continuous_const
  have hw1 : Continuous (fun v : E3 => w1 (v 1) (v 2)) :=
    (h1.min h2).max continuous_const
  have hw2 : Continuous (fun v : E3 => w2 (v 1) (v 2)) :=
    (h2.sub (h1.max continuous_const)).max continuous_const
  have hw3 : Continuous (fun v : E3 => w3 (v 1) (v 2)) :=
    ((h2.min continuous_const).sub h1).max continuous_const
  have hw4 : Continuous (fun v : E3 => w4 (v 1) (v 2)) :=
    (h1.max h2).neg.max continuous_const
  have hw5 : Continuous (fun v : E3 => w5 (v 1) (v 2)) :=
    ((h1.min continuous_const).sub h2).max continuous_const
  refine (PiLp.continuous_toLp 2 (fun _ : Cell => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro c
  dsimp only
  split_ifs
  · exact h0
  · exact (continuous_const.sub h0).sub hhex
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3
  · exact hw4
  · exact hw5
  · exact continuous_const

private noncomputable def starChartHomeo : ↥starSet ≃ₜ ↥chartTarget where
  toFun y := ⟨toChart y, toChart_mem y⟩
  invFun v := ⟨⟨fromChartRaw v.1, fromChartRaw_mem_ideal v.2⟩, fromChartRaw_mem_star v.2⟩
  left_inv y := by
    apply Subtype.ext
    apply Subtype.ext
    ext c
    have hrec := hex_recover
      (y.1.2.1 c0) (y.1.2.1 c1) (y.1.2.1 c2) (y.1.2.1 c3) (y.1.2.1 c4) (y.1.2.1 c5)
      (starSet_nonadj (by decide) (Or.inl rfl))
      (starSet_nonadj (by decide) (Or.inr rfl))
      (starSet_nonadj (by decide) (Or.inl rfl))
      (starSet_nonadj (by decide) (Or.inl rfl))
      (starSet_nonadj (by decide) (Or.inr rfl))
      (starSet_nonadj (by decide) (Or.inl rfl))
      (starSet_nonadj (by decide) (Or.inl rfl))
      (starSet_nonadj (by decide) (Or.inr rfl))
      (starSet_nonadj (by decide) (Or.inl rfl))
    have hsum := starSet_sum_eq_one y.2
    change fromChartRaw (toChart y) c = y.1.1 c
    unfold fromChartRaw toChart
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    by_cases hA : c = cA
    · subst hA; simp
    by_cases hB : c = cB
    · subst hB; simp only [cA, cB, Prod.mk.injEq, Fin.reduceEq, and_self, ↓reduceIte]
      rw [hrec.2.2.2.2.2.2]; linarith
    by_cases h0 : c = c0
    · subst h0; simp [cA, cB, c0, hrec.1]
    by_cases h1 : c = c1
    · subst h1; simp [cA, cB, c0, c1, hrec.2.1]
    by_cases h2 : c = c2
    · subst h2; simp [cA, cB, c0, c1, c2, hrec.2.2.1]
    by_cases h3 : c = c3
    · subst h3; simp [cA, cB, c0, c1, c2, c3, hrec.2.2.2.1]
    by_cases h4 : c = c4
    · subst h4; simp [cA, cB, c0, c1, c2, c3, c4, hrec.2.2.2.2.1]
    by_cases h5 : c = c5
    · subst h5; simp [cA, cB, c0, c1, c2, c3, c4, c5, hrec.2.2.2.2.2.1]
    simp only [hA, hB, h0, h1, h2, h3, h4, h5, ↓reduceIte]
    exact (starSet_vanish y.2 c ⟨hA, hB, h0, h1, h2, h3, h4, h5⟩).symm
  right_inv v := by
    apply Subtype.ext
    ext i
    have hp := hex_props (v.1 1) (v.1 2)
    have hA : fromChartRaw v.1 cA = v.1 0 := by simp [fromChartRaw]
    have h0 : fromChartRaw v.1 c0 = w0 (v.1 1) (v.1 2) := by simp [fromChartRaw, cA, cB, c0]
    have h1 : fromChartRaw v.1 c1 = w1 (v.1 1) (v.1 2) := by simp [fromChartRaw, cA, cB, c0, c1]
    have h2 : fromChartRaw v.1 c2 = w2 (v.1 1) (v.1 2) := by
      simp [fromChartRaw, cA, cB, c0, c1, c2]
    have h3 : fromChartRaw v.1 c3 = w3 (v.1 1) (v.1 2) := by
      simp [fromChartRaw, cA, cB, c0, c1, c2, c3]
    have h4 : fromChartRaw v.1 c4 = w4 (v.1 1) (v.1 2) := by
      simp [fromChartRaw, cA, cB, c0, c1, c2, c3, c4]
    have h5 : fromChartRaw v.1 c5 = w5 (v.1 1) (v.1 2) := by
      simp [fromChartRaw, cA, cB, c0, c1, c2, c3, c4, c5]
    fin_cases i
    · change fromChartRaw v.1 cA = v.1 0
      exact hA
    · change fromChartRaw v.1 c0 + fromChartRaw v.1 c1 - fromChartRaw v.1 c3 -
        fromChartRaw v.1 c4 = v.1 1
      rw [h0, h1, h3, h4]; exact hp.2.1
    · change fromChartRaw v.1 c1 + fromChartRaw v.1 c2 - fromChartRaw v.1 c4 -
        fromChartRaw v.1 c5 = v.1 2
      rw [h1, h2, h4, h5]; exact hp.2.2.1
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
    rw [continuous_pi_iff]
    intro i
    have hcell : ∀ c : Cell, Continuous (fun y : ↥starSet => y.1.1 c) := fun c =>
      ((PiLp.continuous_apply 2 (fun _ : Cell => ℝ) c).comp continuous_subtype_val).comp
        continuous_subtype_val
    fin_cases i
    · exact hcell cA
    · exact (((hcell c0).add (hcell c1)).sub (hcell c3)).sub (hcell c4)
    · exact (((hcell c1).add (hcell c2)).sub (hcell c4)).sub (hcell c5)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fromChartRaw.comp continuous_subtype_val).subtype_mk _

end ChessboardManifold

theorem OMA.solution :
    OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R1.H1 := by
  open ChessboardManifold OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link in
  intro x
  obtain ⟨c, d, hcd, hc, hd⟩ := x.2.2.2.2
  have hrc := x.2.2.2.1 c d hcd hc hd
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_of_ne (m := 4) (by omega) hrc.1
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm_of_ne (m := 5) (by omega) hrc.2
  let Φ := idealPermHomeo σ τ
  let U : Set ↥IdealChessboard := Φ ⁻¹' starSet
  have hU_open : IsOpen U := isOpen_starSet.preimage Φ.continuous
  have hxU : x ∈ U := by
    refine ⟨?_, ?_⟩
    · change x.1 (σ 0, τ 0) > 0
      rw [show (0 : Fin 4) = ⟨0, by omega⟩ from rfl, show (0 : Fin 5) = ⟨0, by omega⟩ from rfl,
        hσ0, hτ0]
      exact hc
    · change x.1 (σ 1, τ 1) > 0
      rw [show (1 : Fin 4) = ⟨1, by omega⟩ from rfl, show (1 : Fin 5) = ⟨1, by omega⟩ from rfl,
        hσ1, hτ1]
      exact hd
  let ePre : ↥U ≃ₜ ↥starSet :=
    { toFun := fun y => ⟨Φ y.1, y.2⟩
      invFun := fun y => ⟨Φ.symm y.1, by change Φ (Φ.symm y.1) ∈ starSet; simp [y.2]⟩
      left_inv := fun y => Subtype.ext (Φ.symm_apply_apply y.1)
      right_inv := fun y => Subtype.ext (Φ.apply_symm_apply y.1)
      continuous_toFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk (fun y => y.2)
      continuous_invFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk
        (fun y => by change Φ (Φ.symm y.1) ∈ starSet; simp [y.2]) }
  exact ⟨U, hU_open, hxU, chartTarget, isOpen_chartTarget, ⟨ePre.trans starChartHomeo⟩⟩
