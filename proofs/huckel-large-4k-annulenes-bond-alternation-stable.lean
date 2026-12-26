import OMAStatements.S_huckel_large_4k_annulenes_bond_alternation_stable

-- Problem: Do large annulenes with 4k atoms only show alternating bonds?
-- Upstream: statements/huckel-large-4k-annulenes-bond-alternation-stable.lean (declaration OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.main)
-- Credit: @SpicyTrading

/-!
The conjecture is true.

Notation: `L = 4 k`, the bonds are `σ 0, σ 1, ...` with period `L`, `P` is their product, and `Q w` is the product of the
transfer matrices `G w a b = !![w, a; b, 0]` over all pairs `(a, b) = (σ i, σ (i + 1))` of neighbouring bonds.

Proof outline.
1. `∏ i, (w² + λ_i²) = (tr (Q w) - 2 P)²` when `4 ∣ L` (`prod_eigenvalues`). With `π |a| = ∫_0^∞ log (1 + a² / w²) dw`
   (`log_int`) this writes `∑ i, |λ_i|` as an integral over `w` (`Fr_int`).
2. Let `l1 w x y` be the larger root of `a² - (w² + x² + y²) a + x² y²`. The energy of the infinite chain is the integral
   of `log (l1 / w²)` (`chain_int`: Fubini and the circle average of `log ‖z - a‖`).
3. `|G w x y v|² ≤ l1 w x y |v|²`. A real 2 x 2 matrix `M` with `|M v|² ≤ S |v|²`, determinant `P²` and trace at least `2 P`
   satisfies `(tr M - 2 P)² ≤ S (1 - P / √S)⁴` (`trace_bound`). So for every ring the energy is at least the sum of
   the chain energies `e_f (σ i) (σ (i + 1))` (`sum_chain_le`).
4. For an alternating ring the integrand is known exactly (`Fr_alt`), and its energy is `L e_f(x, y)` plus a correction which
   is `0` for `y = 0` and tends to `0` for `0 < y < x`. If `y₀ = 0`, there is equality in 3, so every pair of neighbouring bonds is
   `(x₀, 0)` or `(0, x₀)`. If `0 < y₀`, every pair is close to `(x₀, y₀)` or `(y₀, x₀)` once `L` is large (`chain_close`, `excess`).
5. In that case compare the minimiser with the `L` alternating rings made of its pairs of neighbouring bonds. The elastic
   energies agree on average. Let `K` be the largest `|log σ (m + 2) - log σ m|`. Two neighbouring transfer matrices with bonds
   `x, y, z` have a smaller norm than the product of their norms, by a factor `1 - c (log z - log x)²` (`Bd_GG`, `gain`).
   The correction terms lose at most a constant times `k⁴ (β / α)^(2 k) K²`, where `β < α` (`loss`, `pointwise`). For large `k` the
   gain wins unless `K = 0` (`strict`), and then the ring has period two.
-/

namespace Ann

section
open Matrix

/-- The matrix `A(t)` of the ring: the entry `t j` stands at the places `(j, j + 1)` and `(j + 1, j)`, and all other
entries are `0`. Indices are taken modulo `L`. For `L ≥ 3` the two conditions below never hold together. -/
def ringMatrix {L : ℕ} (t : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  Matrix.of fun i j => (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0)

/-- The energy `E_{L,f}(t)`: minus the sum of the absolute values of the eigenvalues of the symmetric matrix `A(t)`
(with multiplicity), plus the elastic energy. -/
noncomputable def ringEnergy {L : ℕ} [NeZero L] (f : ℝ → ℝ) (t : ZMod L → ℝ) : ℝ :=
  -∑ i, |Matrix.IsHermitian.eigenvalues (A := ringMatrix t) (Matrix.IsHermitian.ext fun _ _ => add_comm _ _) i| +
    ∑ j, f (t j)

/-- `f` is admissible: continuous on `[0, ∞)`, and `f(t) ≥ C t` for all large `t`, for some `C > 4`. -/
def Admissible (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Set.Ici 0) ∧ ∃ C : ℝ, 4 < C ∧ ∀ᶠ x in Filter.atTop, C * x ≤ f x

/-- The energy per site `e_f(x, y)` of the infinite chain with alternating bonds `x, y`. -/
noncomputable def chainEnergy (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) +
    (f x + f y) / 2

/-- `(x, y)` is a minimiser of `e_f` on `{x ≥ y ≥ 0}`. -/
def IsChainMinimiser (f : ℝ → ℝ) (x y : ℝ) : Prop :=
  0 ≤ y ∧ y ≤ x ∧ ∀ x' y' : ℝ, 0 ≤ y' → y' ≤ x' → chainEnergy f x y ≤ chainEnergy f x' y'

/-- `t` is a minimiser of `E_{L,f}` over `[0, ∞)^L`. -/
def IsRingMinimiser {L : ℕ} [NeZero L] (f : ℝ → ℝ) (t : ZMod L → ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ ∀ t' : ZMod L → ℝ, (∀ j, 0 ≤ t' j) → ringEnergy f t ≤ ringEnergy f t'

end

section
open MeasureTheory Set Filter Topology Real

/-! ### `∫ log (1 + c / w²) dw = π √c` -/

theorem logf_nonneg {c w : ℝ} (hc : 0 ≤ c) : 0 ≤ Real.log (1 + c / w ^ 2) :=
  Real.log_nonneg (by have : 0 ≤ c / w ^ 2 := by positivity
                      linarith)

theorem hasDeriv_prim {a w : ℝ} (ha : 0 < a) (hw : 0 < w) :
    HasDerivAt (fun w => w * Real.log (1 + a ^ 2 / w ^ 2) + 2 * a * Real.arctan (w / a))
      (Real.log (1 + a ^ 2 / w ^ 2)) w := by
  have h1 : HasDerivAt (fun w : ℝ => 1 + a ^ 2 / w ^ 2) (-(2 * a ^ 2) / w ^ 3) w := by
    have := ((hasDerivAt_const w (a ^ 2)).fun_div (hasDerivAt_pow 2 w) (by positivity)).const_add 1
    refine this.congr_deriv ?_
    field_simp
    push_cast; ring
  have hpos : 0 < 1 + a ^ 2 / w ^ 2 := by positivity
  have h2 := (hasDerivAt_id' w).fun_mul (h1.log hpos.ne')
  have h3 := ((hasDerivAt_id' w).div_const a).arctan.const_mul (2 * a)
  refine (h2.fun_add h3).congr_deriv ?_
  field_simp
  ring

theorem tendsto_zero_prim {a : ℝ} (ha : 0 < a) :
    Tendsto (fun w => w * Real.log (1 + a ^ 2 / w ^ 2) + 2 * a * Real.arctan (w / a)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun w : ℝ => w * Real.log (w ^ 2 + a ^ 2) - 2 * (Real.log w * w) + 2 * a * Real.arctan (w / a))
      (𝓝[>] 0) (𝓝 (0 * Real.log (0 ^ 2 + a ^ 2) - 2 * 0 + 2 * a * Real.arctan (0 / a))) := by
    refine Tendsto.add (Tendsto.sub ?_ (Tendsto.const_mul _ ?_)) ?_
    · refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      refine continuousAt_id.mul (ContinuousAt.log (by fun_prop) (by positivity))
    · simpa using tendsto_log_mul_rpow_nhdsGT_zero one_pos
    · refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
      exact ((Real.continuous_arctan.comp (continuous_id.div_const a)).const_mul (2 * a)).continuousAt
  have h2 : (0 * Real.log (0 ^ 2 + a ^ 2) - 2 * 0 + 2 * a * Real.arctan (0 / a)) = 0 := by simp
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
  have : 1 + a ^ 2 / w ^ 2 = (w ^ 2 + a ^ 2) / w ^ 2 := by field_simp
  rw [this, Real.log_div (by positivity) (by positivity), Real.log_pow]
  push_cast; ring

theorem tendsto_top_prim {a : ℝ} (ha : 0 < a) :
    Tendsto (fun w => w * Real.log (1 + a ^ 2 / w ^ 2) + 2 * a * Real.arctan (w / a)) atTop (𝓝 (Real.pi * a)) := by
  have h1 : Tendsto (fun w : ℝ => w * Real.log (1 + a ^ 2 / w ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun w => a ^ 2 / w) ?_ ?_ (tendsto_const_nhds.div_atTop tendsto_id)
    · filter_upwards [eventually_gt_atTop 0] with w hw
      exact mul_nonneg hw.le (logf_nonneg (by positivity))
    · filter_upwards [eventually_gt_atTop 0] with w hw
      have : Real.log (1 + a ^ 2 / w ^ 2) ≤ a ^ 2 / w ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / w ^ 2 by positivity)
        linarith
      calc w * Real.log (1 + a ^ 2 / w ^ 2) ≤ w * (a ^ 2 / w ^ 2) := by gcongr
        _ = a ^ 2 / w := by field_simp
  have h2 : Tendsto (fun w : ℝ => 2 * a * Real.arctan (w / a)) atTop (𝓝 (2 * a * (Real.pi / 2))) := by
    refine Tendsto.const_mul _ ?_
    exact (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (tendsto_id.atTop_div_const ha)
  have := h1.add h2
  convert this using 2
  ring

theorem log_int_pos {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun w => Real.log (1 + a ^ 2 / w ^ 2)) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), Real.log (1 + a ^ 2 / w ^ 2) = Real.pi * a := by
  set g : ℝ → ℝ := fun w => if w ≤ 0 then 0 else w * Real.log (1 + a ^ 2 / w ^ 2) + 2 * a * Real.arctan (w / a) with hg
  have hg0 : g 0 = 0 := by simp [hg]
  have hc : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hg0]
    refine (tendsto_zero_prim ha).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : 0 < w)
    simp [hg, not_le.2 hw]
  have hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (Real.log (1 + a ^ 2 / x ^ 2)) x := by
    intro x (hx : 0 < x)
    refine (hasDeriv_prim ha hx).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with w (hw : 0 < w)
    simp [hg, not_le.2 hw]
  have ht : Tendsto g atTop (𝓝 (Real.pi * a)) := by
    refine (tendsto_top_prim ha).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    simp [hg, not_le.2 hw]
  have hp : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.log (1 + a ^ 2 / x ^ 2) := fun x _ => logf_nonneg (by positivity)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp ht, hg0, sub_zero]

theorem log_int (a : ℝ) :
    IntegrableOn (fun w => Real.log (1 + a ^ 2 / w ^ 2)) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), Real.log (1 + a ^ 2 / w ^ 2) = Real.pi * |a| := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · simpa using log_int_pos (abs_pos.2 h)

theorem log_int_sqrt {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun w => Real.log (1 + c / w ^ 2)) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), Real.log (1 + c / w ^ 2) = Real.pi * √c := by
  have := log_int √c
  rwa [Real.sq_sqrt hc, abs_of_nonneg (Real.sqrt_nonneg c)] at this

end

section
open Matrix Finset

/-! ### Transfer matrices -/

/-- The transfer matrix with the bonds `a` (before) and `b` (after). -/
def G (w a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![w, a; b, 0]

/-- Product of transfer matrices: `Q w σ n = G w (σ (n-1)) (σ n) * … * G w (σ 0) (σ 1)`. -/
def Q (w : ℝ) (σ : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | n + 1 => G w (σ n) (σ (n + 1)) * Q w σ n

theorem det_G (w a b : ℝ) : (G w a b).det = -(a * b) := by simp [G, det_fin_two]

theorem det_Q (w : ℝ) (σ : ℕ → ℝ) (n : ℕ) :
    (Q w σ n).det = (-1) ^ n * ((∏ i ∈ range n, σ i) * ∏ i ∈ range n, σ (i + 1)) := by
  induction n with
  | zero => simp [Q]
  | succ n ih => rw [Q, det_mul, ih, det_G, prod_range_succ, prod_range_succ, pow_succ]; ring

theorem Q_succ_zero (w : ℝ) (σ : ℕ → ℝ) (n : ℕ) (a : Fin 2) :
    Q w σ (n + 1) 0 a = w * Q w σ n 0 a + σ n * Q w σ n 1 a := by
  simp [Q, G, mul_apply, Fin.sum_univ_two]

theorem Q_succ_one (w : ℝ) (σ : ℕ → ℝ) (n : ℕ) (a : Fin 2) :
    Q w σ (n + 1) 1 a = σ (n + 1) * Q w σ n 0 a := by
  simp [Q, G, mul_apply, Fin.sum_univ_two]

/-- Lower triangular part. -/
def T0 (w : ℝ) (σ : ℕ → ℝ) (L : ℕ) : Matrix (Fin L) (Fin L) ℝ :=
  Matrix.of fun j k => (if (k : ℕ) = j then -σ (j + 1) else 0) + (if (k : ℕ) + 1 = j then w else 0)
    + (if (k : ℕ) + 2 = j then σ j else 0)

/-- The corner. -/
def Cor (w : ℝ) (σ : ℕ → ℝ) (L : ℕ) : Matrix (Fin L) (Fin 2) ℝ :=
  Matrix.of fun j a => if (j : ℕ) = 0 then (if a = 0 then w else σ 0) else if (j : ℕ) = 1 then (if a = 0 then σ 1 else 0) else 0

def Et (L : ℕ) : Matrix (Fin 2) (Fin L) ℝ :=
  Matrix.of fun a k => if (k : ℕ) + 1 + a = L then 1 else 0

/-- The solutions of the recurrence. -/
noncomputable def Y (w : ℝ) (σ : ℕ → ℝ) (L : ℕ) : Matrix (Fin L) (Fin 2) ℝ :=
  Matrix.of fun k a => Q w σ (k + 1) 0 a / ∏ i ∈ range (k + 1), σ (i + 1)

theorem T0_mul_Y (w : ℝ) (σ : ℕ → ℝ) (L : ℕ) (hσ : ∀ i, 0 < σ i) : T0 w σ L * Y w σ L = -Cor w σ L := by
  have hp : ∀ n, (∏ i ∈ range n, σ (i + 1)) ≠ 0 := fun n => (prod_pos fun i _ => hσ _).ne'
  ext ⟨j, hj⟩ a
  rw [mul_apply]
  simp only [T0, Y, of_apply, neg_apply, Cor]
  rw [Fin.sum_univ_eq_sum_range (fun k => ((if k = j then -σ (j + 1) else 0) + (if k + 1 = j then w else 0)
    + (if k + 2 = j then σ j else 0)) * (Q w σ (k + 1) 0 a / ∏ i ∈ range (k + 1), σ (i + 1))) L]
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
  have h1 := (hσ 1).ne'
  match j, hj with
  | 0, hj =>
    have h0 : (0 : ℕ) < L := hj
    fin_cases a <;> simp [Q, G, h0, mul_apply] <;> field_simp
  | 1, hj =>
    have h2 := (hσ 2).ne'
    have h0 : (0 : ℕ) < L := by omega
    fin_cases a <;> simp [Q, G, h0, hj, mul_apply, prod_range_succ] <;> field_simp <;> ring
  | j + 2, hj =>
    have h0 : j < L := by omega
    have h1 : j + 1 < L := by omega
    have h2 := (hσ (j + 3)).ne'
    have h3 := (hσ (j + 2)).ne'
    have h4 := hp (j + 1)
    simp only [Nat.add_right_cancel_iff, show ∀ k, (k + 1 = j + 2) = (k = j + 1) from fun k => by simp,
      sum_ite_eq', mem_range, h0, h1, hj, if_true]
    rw [Q_succ_zero w σ (j + 2), Q_succ_one, prod_range_succ _ (j + 2), prod_range_succ _ (j + 1)]
    simp
    field_simp
    ring

theorem Et_mul_Y (w : ℝ) (σ : ℕ → ℝ) (L : ℕ) (hL : 2 ≤ L) (hσ : ∀ i, 0 < σ i) :
    Et L * Y w σ L = (∏ i ∈ range L, σ (i + 1))⁻¹ • Q w σ L := by
  have hp : ∀ n, (∏ i ∈ range n, σ (i + 1)) ≠ 0 := fun n => (prod_pos fun i _ => hσ _).ne'
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  ext a b
  rw [mul_apply]
  simp only [Et, Y, of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => (if k + 1 + (a : ℕ) = m + 2 then (1 : ℝ) else 0) *
    (Q w σ (k + 1) 0 b / ∏ i ∈ range (k + 1), σ (i + 1))) (m + 2)]
  simp only [ite_mul, zero_mul, one_mul]
  fin_cases a
  · simp only [Fin.zero_eta, Fin.val_zero, add_zero, show ∀ k, (k + 1 = m + 2) = (k = m + 1) from fun k => by simp]
    simp
    field_simp
  · simp only [Fin.mk_one, Fin.val_one, show ∀ k, (k + 1 + 1 = m + 2) = (k = m) from fun k => by simp]
    simp
    rw [Q_succ_one w σ (m + 1), prod_range_succ _ (m + 1)]
    have := (hσ (m + 2)).ne'
    have := hp (m + 1)
    field_simp

theorem det_shifted (w : ℝ) (σ : ℕ → ℝ) (L : ℕ) (hL : 2 ≤ L) (he : Even L) (hσ : ∀ i, 0 < σ i) (hper : σ L = σ 0) :
    (T0 w σ L + Cor w σ L * Et L).det = 2 * ∏ i ∈ range L, σ (i + 1) - (Q w σ L).trace := by
  set p := ∏ i ∈ range L, σ (i + 1) with hp
  have hp0 : p ≠ 0 := (prod_pos fun i _ => hσ _).ne'
  have h1 : T0 w σ L + Cor w σ L * Et L = T0 w σ L * (1 - Y w σ L * Et L) := by
    rw [mul_sub, mul_one, ← Matrix.mul_assoc, T0_mul_Y w σ L hσ]; simp
  have h2 : (T0 w σ L).det = p := by
    rw [det_of_isLowerTriangular]
    · have : ∀ j : Fin L, T0 w σ L j j = -σ (j + 1) := fun j => by simp [T0]
      rw [prod_congr rfl fun j _ => this j, Fin.prod_univ_eq_prod_range (fun j => -σ (j + 1)) L, prod_neg,
        card_range, he.neg_one_pow, one_mul]
    · intro i j hij
      have : (i : ℕ) < j := hij
      simp only [T0, of_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have h3 : ∏ i ∈ range L, σ i = p := by
    have := prod_range_succ σ L
    rw [prod_range_succ', hper] at this
    exact (mul_right_cancel₀ (hσ 0).ne' this).symm
  rw [h1, det_mul, h2, det_one_sub_mul_comm, Et_mul_Y w σ L hL hσ, ← hp]
  have h4 := det_Q w σ L
  rw [h3, he.neg_one_pow, ← hp, det_fin_two] at h4
  rw [det_fin_two, trace_fin_two]
  simp
  field_simp
  linear_combination h4

/-- The bonds of the ring as a sequence, shifted by one: `seq t 0` is the bond between the last and the first atom. -/
def seq {L : ℕ} (t : ZMod L → ℝ) (n : ℕ) : ℝ := t ((n : ZMod L) - 1)

theorem seq_succ {L : ℕ} (t : ZMod L → ℝ) (n : ℕ) : seq t (n + 1) = t n := by simp [seq]

theorem seq_add {L : ℕ} (t : ZMod L → ℝ) (n : ℕ) : seq t (n + L) = seq t n := by simp [seq]

theorem prod_seq {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ∏ i ∈ range L, seq t (i + 1) = ∏ j, t j := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [← Fin.prod_univ_eq_prod_range (fun i => seq t (i + 1))]
  refine prod_congr rfl fun j _ => ?_
  rw [seq_succ]
  exact congrArg t (Fin.cast_val_eq_self j)

theorem fin_e2 {n : ℕ} (j k : Fin (n + 1)) : j = k + 1 ↔ ((k : ℕ) + 1 = j ∨ ((k : ℕ) = n ∧ (j : ℕ) = 0)) := by
  have hj := j.isLt; have hk := k.isLt
  rw [Fin.ext_iff, Fin.val_add_one]
  simp only [Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

theorem fin_e3 {n : ℕ} (hn : 3 ≤ n) (j k : Fin (n + 1)) :
    j = k + 1 + 1 ↔ ((k : ℕ) + 2 = j ∨ ((k : ℕ) + 1 = n ∧ (j : ℕ) = 0) ∨ ((k : ℕ) = n ∧ (j : ℕ) = 1)) := by
  have hj := j.isLt; have hk := k.isLt
  rw [Fin.ext_iff, Fin.val_add_one]
  simp only [Fin.ext_iff, Fin.val_last]
  rw [Fin.val_add_one]
  simp only [Fin.ext_iff, Fin.val_last]
  split_ifs <;> omega

/-- The matrix of the ring over `Fin`. -/
def RF {n : ℕ} (t : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0)

/-- `i w - A(t)`, over `Fin`. -/
noncomputable def NM {n : ℕ} (t : Fin (n + 1) → ℝ) (w : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.scalar (Fin (n + 1)) (Complex.I * w) - (RF t).map Complex.ofReal

open Complex in
theorem shifted_entry {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n + 1) (t : Fin (n + 1) → ℝ) (σ : ℕ → ℝ)
    (h0 : σ 0 = t (Fin.last n)) (h1 : ∀ j : Fin (n + 1), σ (j + 1) = t j) (w : ℝ) (j k : Fin (n + 1)) :
    NM t w j (k + 1) = I * I ^ (j : ℕ) *
      (((T0 w σ (n + 1) + Cor w σ (n + 1) * Et (n + 1)) j k : ℝ) : ℂ) * (I ^ ((k : ℕ) + 1))⁻¹ := by
  have hj := j.isLt; have hk := k.isLt
  have hIL : I ^ (n + 1) = 1 := by obtain ⟨m, hm⟩ := h4; rw [hm, pow_mul, I_pow_four, one_pow]
  have hI0 : ∀ m : ℕ, I ^ m ≠ 0 := fun m => pow_ne_zero _ I_ne_zero
  have e1 : (k + 1 = j + 1) ↔ (k : ℕ) = j := by rw [add_left_inj, Fin.ext_iff]
  have hA : RF t j (k + 1) = if (k : ℕ) = j then t j else if j = k + 1 + 1 then t (k + 1) else 0 := by
    have e : RF t j (k + 1) = (if k + 1 = j + 1 then t j else 0) + (if j = k + 1 + 1 then t (k + 1) else 0) := rfl
    have e3 := fin_e3 hn j k
    rw [e]
    simp only [e1]
    by_cases h : (k : ℕ) = j
    · rw [if_pos h, if_pos h, if_neg (by rw [e3]; omega), add_zero]
    · rw [if_neg h, if_neg h, zero_add]
  have hN : NM t w j (k + 1) = (if j = k + 1 then I * w else 0) - ((RF t j (k + 1) : ℝ) : ℂ) := by
    simp [NM, Matrix.diagonal_apply]
  have hkv : ((k + 1 : Fin (n + 1)) : ℕ) = if (k : ℕ) = n then 0 else (k : ℕ) + 1 := by
    rw [Fin.val_add_one]; simp only [Fin.ext_iff, Fin.val_last]
  have e2 := fin_e2 j k
  have e3 := fin_e3 hn j k
  rw [hN, hA]
  simp only [T0, Cor, Et, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    if_true, Fin.isValue, one_ne_zero, if_false, ite_self]
  simp only [e2, e3]
  have hcase : ((k : ℕ) = j) ∨ ((k : ℕ) + 1 = j) ∨ ((k : ℕ) + 2 = j) ∨ ((j : ℕ) = 0 ∧ (k : ℕ) = n) ∨
    ((j : ℕ) = 0 ∧ (k : ℕ) + 1 = n) ∨ ((j : ℕ) = 1 ∧ (k : ℕ) = n) ∨
    (¬ ((k : ℕ) = j) ∧ ¬ ((k : ℕ) + 1 = j) ∧ ¬ ((k : ℕ) + 2 = j) ∧ ¬ ((k : ℕ) = n ∧ (j : ℕ) = 0) ∧
    ¬ ((k : ℕ) + 1 = n ∧ (j : ℕ) = 0) ∧ ¬ ((k : ℕ) = n ∧ (j : ℕ) = 1)) := by omega
  rcases hcase with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨a1, a2, a3, a4, a5, a6⟩
  · have b1 : ¬ (((k : ℕ) + 1 + 0 = n + 1) ∧ (j : ℕ) = 0) := by omega
    have b2 : ¬ (((k : ℕ) + 1 = j) ∨ (k : ℕ) = n ∧ (j : ℕ) = 0) := by omega
    have b3 : ¬ ((k : ℕ) + 1 = j) := by omega
    have b4 : ¬ ((k : ℕ) + 2 = j) := by omega
    have v : (if (j : ℕ) = 0 then w else if (j : ℕ) = 1 then σ 1 else 0) *
        (if (k : ℕ) + 1 + 0 = n + 1 then (1 : ℝ) else 0) = 0 := by
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.1 hk) with c | c
      · rw [if_neg (by omega), if_neg (by omega), zero_mul]
      · rw [if_neg (show ¬ (k : ℕ) + 1 + 0 = n + 1 by omega), mul_zero]
    have v' : (if (j : ℕ) = 0 then σ 0 else 0) *
        (if (k : ℕ) + 1 + 1 = n + 1 then (1 : ℝ) else 0) = 0 := by
      by_cases c : (k : ℕ) + 1 + 1 = n + 1
      · rw [if_neg (by omega), zero_mul]
      · rw [if_neg c, mul_zero]
    rw [v, v', if_neg b2, if_pos h, if_pos h, if_neg b3, if_neg b4, h1 j, h]
    have := hI0 (j + 1)
    field_simp
    push_cast; ring
  · have b1 : ¬ ((k : ℕ) = j) := by omega
    have b3 : ¬ ((k : ℕ) + 2 = j) := by omega
    have b4 : ¬ ((k : ℕ) + 1 + 0 = n + 1) := by omega
    have b5 : ¬ (j : ℕ) = 0 := by omega
    have b6 : ¬ ((k : ℕ) + 2 = j ∨ ((k : ℕ) + 1 = n ∧ (j : ℕ) = 0) ∨ ((k : ℕ) = n ∧ (j : ℕ) = 1)) := by omega
    rw [if_pos (Or.inl h), if_neg b1, if_neg b6, if_neg b1, if_pos h, if_neg b3, if_neg b4, if_neg b5, if_neg b5, h]
    have := hI0 j
    simp
    field_simp
  · have b1 : ¬ ((k : ℕ) = j) := by omega
    have b2 : ¬ ((k : ℕ) + 1 = j) := by omega
    have b4 : ¬ (j : ℕ) = 0 := by omega
    have b5 : ¬ (((k : ℕ) + 1 = j) ∨ (k : ℕ) = n ∧ (j : ℕ) = 0) := by omega
    have b6 : ¬ ((k : ℕ) + 1 + 0 = n + 1) := by omega
    have hσ : σ j = t (k + 1) := by
      have := h1 (k + 1)
      rwa [hkv, if_neg (by omega), show (k : ℕ) + 1 + 1 = j by omega] at this
    rw [if_neg b5, if_neg b1, if_pos (Or.inl h), if_neg b1, if_neg b2, if_pos h, if_neg b4, if_neg b4, if_neg b6, hσ, ← h]
    have := hI0 (k + 1)
    simp only [Fin.isValue, one_ne_zero, if_false, ite_self, zero_mul, mul_zero, add_zero, zero_add]
    rw [show (k : ℕ) + 2 = (k + 1) + 1 from rfl, pow_succ I ((k : ℕ) + 1)]
    field_simp
    push_cast
    linear_combination (-(t (k + 1) : ℂ)) * I_sq
  · have b1 : ¬ ((k : ℕ) = j) := by omega
    have b2 : ¬ ((k : ℕ) + 1 = j) := by omega
    have b3 : ¬ ((k : ℕ) + 2 = j) := by omega
    have b4 : ¬ ((k : ℕ) + 1 + 1 = n + 1) := by omega
    have b6 : ¬ ((k : ℕ) + 2 = j ∨ ((k : ℕ) + 1 = n ∧ (j : ℕ) = 0) ∨ ((k : ℕ) = n ∧ (j : ℕ) = 1)) := by omega
    rw [if_pos (Or.inr ⟨h', h⟩), if_neg b1, if_neg b6, if_neg b1, if_neg b2, if_neg b3, if_neg b4, if_pos h, h, h', hIL]
    simp
  · have b1 : ¬ ((k : ℕ) = j) := by omega
    have b2 : ¬ ((k : ℕ) + 1 = j) := by omega
    have b3 : ¬ ((k : ℕ) + 2 = j) := by omega
    have b4 : ¬ ((k : ℕ) + 1 + 0 = n + 1) := by omega
    have b5 : ¬ (((k : ℕ) + 1 = j) ∨ (k : ℕ) = n ∧ (j : ℕ) = 0) := by omega
    have hk1 : k + 1 = Fin.last n := by rw [Fin.ext_iff, hkv, if_neg (by omega), Fin.val_last]; exact h'
    have hIn : (I ^ n)⁻¹ = I := by
      have := hI0 n
      rw [pow_succ] at hIL
      field_simp
      linear_combination hIL.symm
    rw [if_neg b5, if_neg b1, if_pos (Or.inr (Or.inl ⟨h', h⟩)), if_neg b1, if_neg b2, if_neg b3, if_neg b4, if_pos h, if_pos h,
      h, h', hIn, h0, hk1]
    simp
    linear_combination (-(t (Fin.last n) : ℂ)) * I_sq
  · have b1 : ¬ ((k : ℕ) = j) := by omega
    have b2 : ¬ ((k : ℕ) + 1 = j) := by omega
    have b3 : ¬ ((k : ℕ) + 2 = j) := by omega
    have b4 : ¬ ((k : ℕ) + 1 + 1 = n + 1) := by omega
    have b5 : ¬ (((k : ℕ) + 1 = j) ∨ (k : ℕ) = n ∧ (j : ℕ) = 0) := by omega
    have b6 : ¬ (j : ℕ) = 0 := by omega
    have hk1 : t (k + 1) = σ 1 := by
      have := h1 (k + 1); rw [hkv, if_pos h', zero_add] at this; exact this.symm
    rw [if_neg b5, if_neg b1, if_pos (Or.inr (Or.inr ⟨h', h⟩)), if_neg b1, if_neg b2, if_neg b3, if_neg b4, if_neg b6, if_pos h, if_neg b6,
      h, h', hIL, hk1]
    simp
  · have b5 : ¬ (((k : ℕ) + 1 = j) ∨ (k : ℕ) = n ∧ (j : ℕ) = 0) := by omega
    have b6 : ¬ ((k : ℕ) + 2 = j ∨ ((k : ℕ) + 1 = n ∧ (j : ℕ) = 0) ∨ ((k : ℕ) = n ∧ (j : ℕ) = 1)) := by omega
    have v : (if (j : ℕ) = 0 then w else if (j : ℕ) = 1 then σ 1 else 0) *
        (if (k : ℕ) + 1 + 0 = n + 1 then (1 : ℝ) else 0) = 0 := by
      by_cases c : (k : ℕ) + 1 + 0 = n + 1
      · rw [if_neg (by omega), if_neg (by omega), zero_mul]
      · rw [if_neg c, mul_zero]
    have v' : (if (j : ℕ) = 0 then σ 0 else 0) *
        (if (k : ℕ) + 1 + 1 = n + 1 then (1 : ℝ) else 0) = 0 := by
      by_cases c : (k : ℕ) + 1 + 1 = n + 1
      · rw [if_neg (by omega), zero_mul]
      · rw [if_neg c, mul_zero]
    rw [v, v', if_neg b5, if_neg b6, if_neg a1, if_neg a1, if_neg a2, if_neg a3]
    simp

theorem norm_det_NM_of_pos {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n + 1) (t : Fin (n + 1) → ℝ) (σ : ℕ → ℝ)
    (h0 : σ 0 = t (Fin.last n)) (h1 : ∀ j : Fin (n + 1), σ (j + 1) = t j) (hσ : ∀ i, 0 < σ i) (w : ℝ) :
    ‖(NM t w).det‖ = |2 * ∏ j, t j - (Q w σ (n + 1)).trace| := by
  have e : (NM t w).submatrix id (Equiv.addRight (1 : Fin (n + 1))) =
      Matrix.diagonal (fun j : Fin (n + 1) => Complex.I * Complex.I ^ (j : ℕ)) *
        (T0 w σ (n + 1) + Cor w σ (n + 1) * Et (n + 1)).map Complex.ofReal *
          Matrix.diagonal (fun k : Fin (n + 1) => (Complex.I ^ ((k : ℕ) + 1))⁻¹) := by
    ext j k
    rw [mul_diagonal, diagonal_mul, submatrix_apply]
    exact shifted_entry hn h4 t σ h0 h1 w j k
  have hper : σ (n + 1) = σ 0 := by rw [h0]; exact h1 (Fin.last n)
  have h2 : ‖((NM t w).submatrix id (Equiv.addRight (1 : Fin (n + 1)))).det‖ = ‖(NM t w).det‖ := by
    rw [det_permute', norm_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.addRight (1 : Fin (n + 1)))) with h | h <;> rw [h] <;> simp
  have hprod : ∏ i ∈ range (n + 1), σ (i + 1) = ∏ j, t j := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => σ (i + 1))]
    exact prod_congr rfl fun j _ => h1 j
  have hmap : ((T0 w σ (n + 1) + Cor w σ (n + 1) * Et (n + 1)).map Complex.ofReal).det =
      (((T0 w σ (n + 1) + Cor w σ (n + 1) * Et (n + 1)).det : ℝ) : ℂ) := (RingHom.map_det Complex.ofRealHom _).symm
  rw [← h2, e, det_mul, det_mul, det_diagonal, det_diagonal, hmap, det_shifted w σ (n + 1) (by omega) ((even_iff_two_dvd.2 (dvd_trans (by norm_num) h4))) hσ hper, hprod]
  rw [norm_mul, norm_mul, norm_prod, norm_prod, Complex.norm_real, Real.norm_eq_abs]
  simp

theorem continuous_Q {X : Type*} [TopologicalSpace X] (w : ℝ) (σ : X → ℕ → ℝ) (h : ∀ i, Continuous fun x => σ x i) (n : ℕ) :
    Continuous fun x => Q w (σ x) n := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    refine Continuous.matrix_mul ?_ ih
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [G] <;> first | exact h _ | exact continuous_const

theorem norm_det_NM {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n + 1) (t : Fin (n + 1) → ℝ) (σ : ℕ → ℝ)
    (h0 : σ 0 = t (Fin.last n)) (h1 : ∀ j : Fin (n + 1), σ (j + 1) = t j) (hσ : ∀ i, 0 ≤ σ i) (w : ℝ) :
    ‖(NM t w).det‖ = |2 * ∏ j, t j - (Q w σ (n + 1)).trace| := by
  have c1 : Continuous fun ε : ℝ => ‖(NM (fun j => t j + ε) w).det‖ := by
    refine (Continuous.matrix_det ?_).norm
    refine continuous_matrix fun i j => ?_
    simp only [NM, RF, Matrix.sub_apply, map_apply, of_apply]
    refine continuous_const.sub (Complex.continuous_ofReal.comp ?_)
    split_ifs <;> fun_prop
  have c2 : Continuous fun ε : ℝ => |2 * ∏ j, (t j + ε) - (Q w (fun i => σ i + ε) (n + 1)).trace| := by
    refine Continuous.abs (Continuous.sub (by fun_prop) ?_)
    exact (continuous_Q w (fun (ε : ℝ) i => σ i + ε) (fun i => by fun_prop) (n + 1)).matrix_trace
  have := tendsto_nhds_unique_of_eventuallyEq (l := nhdsWithin (0 : ℝ) (Set.Ioi 0)) ((c1.tendsto 0).mono_left nhdsWithin_le_nhds)
    ((c2.tendsto 0).mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact norm_det_NM_of_pos hn h4 _ (fun i => σ i + ε) (by simp [h0]) (fun j => by simp [h1 j])
        (fun i => add_pos_of_nonneg_of_pos (hσ i) hε) w)
  simpa using this

theorem ringMatrix_isHermitian {L : ℕ} (_ : 4 ≤ L) (t : ZMod L → ℝ) : (ringMatrix t).IsHermitian :=
  Matrix.IsHermitian.ext fun _ _ => add_comm _ _

/-- The product formula for the eigenvalues of the ring. -/
theorem prod_eigenvalues {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h4 : 4 ∣ L) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) (w : ℝ) :
    ∏ i, (w ^ 2 + (ringMatrix_isHermitian hL t).eigenvalues i ^ 2) = ((Q w (seq t) L).trace - 2 * ∏ j, t j) ^ 2 := by
  have h1 : ‖(Matrix.scalar (ZMod L) (Complex.I * w) - (ringMatrix t).map Complex.ofReal).det‖ =
      |2 * ∏ j, t j - (Q w (seq t) L).trace| := by
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    refine norm_det_NM (n := n) (by omega) h4 t (seq t) ?_ ?_ (fun i => ht _) w
    · refine congrArg t ?_
      have : (Fin.last n : Fin (n + 1)) = 0 - 1 := eq_sub_of_add_eq (Fin.last_add_one n)
      rw [Nat.cast_zero]
      exact this.symm
    · intro j
      rw [seq_succ]; exact congrArg t (Fin.cast_val_eq_self j)
  have h2 : (Matrix.scalar (ZMod L) (Complex.I * w) - (ringMatrix t).map Complex.ofReal).det =
      ∏ i, (Complex.I * w - ((ringMatrix_isHermitian hL t).eigenvalues i : ℂ)) := by
    rw [← eval_charpoly, show (ringMatrix t).map Complex.ofReal = (ringMatrix t).map Complex.ofRealHom from rfl,
      charpoly_map, (ringMatrix_isHermitian hL t).charpoly_eq]
    simp [Polynomial.map_prod, Polynomial.eval_prod]
  rw [← sq_abs ((Q w (seq t) L).trace - _), abs_sub_comm, ← h1, h2, norm_prod, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

end

section
open Matrix Finset

/-! ### The larger root `l1` -/

/-- `l1 x y w` is the larger root of `a² - (w² + x² + y²) a + x² y²`. -/
noncomputable def l1 (w x y : ℝ) : ℝ := ((w ^ 2 + x ^ 2 + y ^ 2) + √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2)) / 2

theorem disc_nonneg (w x y : ℝ) : 0 ≤ (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2 := by
  have : (w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2 = (w ^ 2) ^ 2 + 2 * w ^ 2 * (x ^ 2 + y ^ 2) + (x ^ 2 - y ^ 2) ^ 2 := by ring
  rw [this]; positivity

theorem l1_root (w x y : ℝ) : l1 w x y ^ 2 - (w ^ 2 + x ^ 2 + y ^ 2) * l1 w x y + x ^ 2 * y ^ 2 = 0 := by
  have := Real.sq_sqrt (disc_nonneg w x y)
  unfold l1
  linear_combination this / 4

theorem l1_symm (w x y : ℝ) : l1 w x y = l1 w y x := by unfold l1; ring_nf

theorem l1_ge_left (w x y : ℝ) : w ^ 2 + x ^ 2 ≤ l1 w x y := by
  have : w ^ 2 + x ^ 2 - y ^ 2 ≤ √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [mul_nonneg (sq_nonneg w) (sq_nonneg y)]
  unfold l1; linarith

theorem l1_ge_right (w x y : ℝ) : w ^ 2 + y ^ 2 ≤ l1 w x y := by rw [l1_symm]; exact l1_ge_left w y x

theorem l1_le (w x y : ℝ) : l1 w x y ≤ w ^ 2 + x ^ 2 + y ^ 2 := by
  have : √((w ^ 2 + x ^ 2 + y ^ 2) ^ 2 - 4 * x ^ 2 * y ^ 2) ≤ w ^ 2 + x ^ 2 + y ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  unfold l1; linarith

theorem l1_pos {w : ℝ} (hw : 0 < w) (x y : ℝ) : 0 < l1 w x y := lt_of_lt_of_le (by positivity) (l1_ge_left w x y)

/-- monotone and homogeneous: the logarithmic Lipschitz bound. -/
theorem l1_scale {w x y x' y' c : ℝ} (hw : 0 < w) (hc : 1 ≤ c) (hx' : 0 ≤ x') (hy' : 0 ≤ y')
    (h1 : x' ≤ c * x) (h2 : y' ≤ c * y) : l1 w x' y' ≤ c ^ 2 * l1 w x y := by
  -- `z = c² l1` satisfies `(z - x'²)(z - y'²) ≥ w² z`
  set a := l1 w x y with ha
  set b := l1 w x' y' with hb
  have ra := l1_root w x y
  have rb := l1_root w x' y'
  rw [← ha] at ra; rw [← hb] at rb
  by_contra hlt
  push Not at hlt
  have a1 := l1_ge_left w x y
  have a2 := l1_ge_right w x y
  rw [← ha] at a1 a2
  have hw2 : 0 < w ^ 2 := by positivity
  have hx2 : x' ^ 2 ≤ c ^ 2 * x ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hx' h1 2
  have hy2 : y' ^ 2 ≤ c ^ 2 * y ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hy' h2 2
  have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc
  have apos : 0 < a := by nlinarith [sq_nonneg x]
  have e1 : (a - x ^ 2) * (a - y ^ 2) = w ^ 2 * a := by linear_combination ra
  have e2 : (b - x' ^ 2) * (b - y' ^ 2) = w ^ 2 * b := by linear_combination rb
  -- compare the ratios
  have p1 : 0 < a - x ^ 2 := by linarith
  have p2 : 0 < a - y ^ 2 := by linarith
  have k1 : c ^ 2 * (a - x ^ 2) ≤ b - x' ^ 2 := by nlinarith
  have k2 : c ^ 2 * (a - y ^ 2) < b - y' ^ 2 := by nlinarith
  have k1' : (a - x ^ 2) * b ≤ (b - x' ^ 2) * a := by
    have : x' ^ 2 * a ≤ x ^ 2 * b := by
      calc x' ^ 2 * a ≤ c ^ 2 * x ^ 2 * a := by gcongr
        _ = x ^ 2 * (c ^ 2 * a) := by ring
        _ ≤ x ^ 2 * b := by gcongr
    linarith
  have bpos : 0 < b := lt_trans (by positivity) hlt
  have : (a - x ^ 2) * b * (c ^ 2 * (a - y ^ 2)) < (b - x' ^ 2) * a * (b - y' ^ 2) :=
    mul_lt_mul' k1' k2 (by positivity) (lt_of_lt_of_le (by positivity) k1')
  have l : (a - x ^ 2) * b * (c ^ 2 * (a - y ^ 2)) = c ^ 2 * (w ^ 2 * a * b) := by linear_combination c ^ 2 * b * e1
  have r : (b - x' ^ 2) * a * (b - y' ^ 2) = w ^ 2 * a * b := by linear_combination a * e2
  rw [l, r] at this
  nlinarith [mul_pos (mul_pos hw2 apos) bpos]

/-! ### Norm bounds -/

/-- `|M v|² ≤ s |v|²` for all `v`. -/
def Bd (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) : Prop :=
  ∀ a b : ℝ, (M 0 0 * a + M 0 1 * b) ^ 2 + (M 1 0 * a + M 1 1 * b) ^ 2 ≤ s * (a ^ 2 + b ^ 2)

theorem Bd.mul {M N : Matrix (Fin 2) (Fin 2) ℝ} {s r : ℝ} (hM : Bd M s) (hN : Bd N r) (hs : 0 ≤ s) : Bd (M * N) (s * r) := by
  intro a b
  have h1 := hM (N 0 0 * a + N 0 1 * b) (N 1 0 * a + N 1 1 * b)
  have h2 := mul_le_mul_of_nonneg_left (hN a b) hs
  simp only [mul_apply, Fin.sum_univ_two]
  calc _ = (M 0 0 * (N 0 0 * a + N 0 1 * b) + M 0 1 * (N 1 0 * a + N 1 1 * b)) ^ 2 +
        (M 1 0 * (N 0 0 * a + N 0 1 * b) + M 1 1 * (N 1 0 * a + N 1 1 * b)) ^ 2 := by ring
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ = _ := by ring

theorem Bd_one : Bd 1 1 := by intro a b; simp

/-- Positive semidefinite 2x2 forms. -/
theorem psd {A B C : ℝ} (hA : 0 ≤ A + C) (hd : B ^ 2 ≤ A * C) (a b : ℝ) : 0 ≤ A * a ^ 2 + 2 * B * a * b + C * b ^ 2 := by
  have hAC : 0 ≤ A * C := (sq_nonneg B).trans hd
  have hA0 : 0 ≤ A := by nlinarith
  have hC0 : 0 ≤ C := by nlinarith
  rcases hA0.eq_or_lt with h | h
  · have : B = 0 := by rw [← h] at hd; nlinarith [sq_nonneg B]
    rw [← h, this]; nlinarith [mul_nonneg hC0 (sq_nonneg b)]
  · have : 0 ≤ A * (A * a ^ 2 + 2 * B * a * b + C * b ^ 2) := by
      nlinarith [sq_nonneg (A * a + B * b), mul_nonneg (sub_nonneg.2 hd) (sq_nonneg b)]
    exact nonneg_of_mul_nonneg_right this h

/-- criterion for `Bd` in terms of the Frobenius norm and the determinant. -/
theorem Bd_of {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ}
    (h1 : M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 ≤ 2 * s)
    (h2 : (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * s ≤ s ^ 2 + M.det ^ 2) : Bd M s := by
  intro a b
  rw [det_fin_two] at h2
  have := psd (A := s - M 0 0 ^ 2 - M 1 0 ^ 2) (B := -(M 0 0 * M 0 1 + M 1 0 * M 1 1)) (C := s - M 0 1 ^ 2 - M 1 1 ^ 2)
    (by linarith) (by nlinarith) a b
  nlinarith

/-- conversely. -/
theorem frob_of_Bd {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (h : Bd M s) :
    (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * s ≤ s ^ 2 + M.det ^ 2 := by
  have h10 := h 1 0
  have h01 := h 0 1
  simp at h10 h01
  set A := s - M 0 0 ^ 2 - M 1 0 ^ 2 with hA
  set C := s - M 0 1 ^ 2 - M 1 1 ^ 2 with hC
  set B := -(M 0 0 * M 0 1 + M 1 0 * M 1 1) with hB
  have hA0 : 0 ≤ A := by linarith
  have hC0 : 0 ≤ C := by linarith
  have key : ∀ a b : ℝ, 0 ≤ A * a ^ 2 + 2 * B * a * b + C * b ^ 2 := by
    intro a b; have := h a b; rw [hA, hB, hC]; nlinarith
  have hd : B ^ 2 ≤ A * C := by
    have := discrim_le_zero (a := A) (b := 2 * B) (c := C) (fun x => by have := key x 1; nlinarith)
    unfold discrim at this; nlinarith
  rw [det_fin_two]
  have : s ^ 2 + (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 - (M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2) * s = A * C - B ^ 2 := by
    rw [hA, hB, hC]; ring
  linarith

/-- One transfer matrix. -/
theorem Bd_G {w : ℝ} (hw : 0 < w) (a b : ℝ) : Bd (G w a b) (l1 w a b) := by
  have r := l1_root w a b
  have p := l1_pos hw a b
  refine Bd_of ?_ ?_
  · have h1 := l1_ge_left w a b
    have h2 := l1_ge_right w a b
    simp [G]; nlinarith [sq_nonneg w]
  · rw [det_G]; simp [G]; nlinarith

theorem frob_ge (M : Matrix (Fin 2) (Fin 2) ℝ) : 2 * M.det ≤ M 0 0 ^ 2 + M 0 1 ^ 2 + M 1 0 ^ 2 + M 1 1 ^ 2 := by
  rw [det_fin_two]
  linarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 0 1 + M 1 0)]

/-- `F` for two neighbouring transfer matrices: the exact loss. -/
theorem Bd_GG {w x y z : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    Bd (G w y z * G w x y) (l1 w x y * l1 w y z -
      y ^ 2 * w ^ 2 * (l1 w x y - l1 w y z) ^ 2 / ((l1 w x y - y ^ 2) * (l1 w y z - y ^ 2))) := by
  have ra := l1_root w x y
  have rb := l1_root w y z
  have a1 := l1_ge_left w x y
  have a2 := l1_ge_right w x y
  have b1 := l1_ge_left w y z
  have b2 := l1_ge_right w y z
  set a := l1 w x y
  set b := l1 w y z
  have hw2 : 0 < w ^ 2 := by positivity
  have pa : 0 < a - y ^ 2 := by linarith
  have pb : 0 < b - y ^ 2 := by linarith
  have a0 : 0 < a := by nlinarith [sq_nonneg y]
  have b0 : 0 < b := by nlinarith [sq_nonneg y]
  set e := y ^ 2 * w ^ 2 * (a - b) ^ 2 / ((a - y ^ 2) * (b - y ^ 2)) with he
  have e0 : 0 ≤ e := by positivity
  have hdet : (G w y z * G w x y).det = x * z * y ^ 2 := by rw [det_mul, det_G, det_G]; ring
  set F := (G w y z * G w x y) 0 0 ^ 2 + (G w y z * G w x y) 0 1 ^ 2 + (G w y z * G w x y) 1 0 ^ 2 +
    (G w y z * G w x y) 1 1 ^ 2 with hF
  have hF' : F = (w ^ 2 + y ^ 2) ^ 2 + w ^ 2 * x ^ 2 + w ^ 2 * z ^ 2 + x ^ 2 * z ^ 2 := by
    rw [hF]; simp [G, mul_apply, Fin.sum_univ_two]; ring
  have hx2 : x ^ 2 = a * (a - w ^ 2 - y ^ 2) / (a - y ^ 2) := by
    rw [eq_div_iff pa.ne']; linear_combination -ra
  have hz2 : z ^ 2 = b * (b - w ^ 2 - y ^ 2) / (b - y ^ 2) := by
    rw [eq_div_iff pb.ne']; linear_combination -rb
  have key : F * (a * b) = (a * b) ^ 2 + (x * z * y ^ 2) ^ 2 - e * (a * b) := by
    rw [hF', he, show (x * z * y ^ 2) ^ 2 = x ^ 2 * z ^ 2 * y ^ 4 by ring, hx2, hz2]
    field_simp
    ring
  set d := x * z * y ^ 2 with hd
  set p := a * b with hp
  have p0 : 0 < p := mul_pos a0 b0
  have d0 : 0 ≤ d := by positivity
  have dp : d ≤ p := by
    have k1 : x * y ≤ a := by linarith [sq_nonneg (x - y)]
    have k2 : y * z ≤ b := by linarith [sq_nonneg (y - z)]
    have k1' : -(x * y) ≤ a := by linarith [sq_nonneg (x + y)]
    have k2' : -(y * z) ≤ b := by linarith [sq_nonneg (y + z)]
    have : d = (x * y) * (y * z) := by rw [hd]; ring
    rw [this, hp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, k1⟩) (abs_le.2 ⟨by linarith, k2⟩) (abs_nonneg _) a0.le
  have F2 : 2 * d ≤ F := by rw [← hdet]; exact frob_ge _
  have k3 := mul_le_mul_of_nonneg_right F2 p0.le
  have k4 := mul_le_mul_of_nonneg_left dp d0
  have hσ : d ≤ p - e := by
    refine le_of_mul_le_mul_right ?_ p0
    linarith
  have hFσ : (F - (p - e)) * p = d ^ 2 := by linear_combination key
  have hFσ0 : F - (p - e) ≤ d := by
    refine le_of_mul_le_mul_right ?_ p0
    rw [hFσ]; linarith
  refine Bd_of ?_ ?_
  · rw [← hF]; linarith
  · rw [← hF, hdet]
    have : (F - (p - e)) * (p - e) ≤ d ^ 2 := by
      rw [← hFσ]
      refine mul_le_mul_of_nonneg_left (by linarith) ?_
      refine nonneg_of_mul_nonneg_left (b := p) ?_ p0
      rw [hFσ]; positivity
    linarith

theorem Bd.mono {M : Matrix (Fin 2) (Fin 2) ℝ} {s r : ℝ} (h : Bd M s) (hr : s ≤ r) : Bd M r := fun a b =>
  (h a b).trans (mul_le_mul_of_nonneg_right hr (by positivity))

/-- The trace bound. -/
theorem trace_bound {M : Matrix (Fin 2) (Fin 2) ℝ} {S P : ℝ} (h : Bd M S) (hS : 0 < S) (hdet : M.det = P ^ 2)
    (htr : 2 * P ≤ M.trace) : (M.trace - 2 * P) ^ 2 ≤ S * (1 - P / √S) ^ 4 := by
  have h1 := frob_of_Bd h
  have hs : 0 < √S := Real.sqrt_pos.2 hS
  have hs2 : √S ^ 2 = S := Real.sq_sqrt hS.le
  rw [hdet] at h1
  rw [det_fin_two] at hdet
  rw [trace_fin_two] at htr ⊢
  have h2 : ((M 0 0 + M 1 1) * √S) ^ 2 ≤ (S + P ^ 2) ^ 2 := by
    rw [mul_pow, hs2]
    nlinarith [mul_nonneg (sq_nonneg (M 0 1 - M 1 0)) hS.le]
  have h3 : (M 0 0 + M 1 1) * √S ≤ S + P ^ 2 := abs_le_of_sq_le_sq' h2 (by positivity) |>.2
  have h4 : (M 0 0 + M 1 1 - 2 * P) * √S ≤ (√S - P) ^ 2 := by nlinarith
  have h5 : S * (1 - P / √S) ^ 4 = ((√S - P) ^ 2) ^ 2 / S := by
    nth_rewrite 1 [← hs2]; nth_rewrite 4 [← hs2]
    field_simp
  rw [h5, le_div_iff₀ hS]
  calc _ = ((M 0 0 + M 1 1 - 2 * P) * √S) ^ 2 := by rw [mul_pow, hs2]
    _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by linarith) hs.le) h4 2

theorem Q_nonneg {w : ℝ} (hw : 0 ≤ w) {σ : ℕ → ℝ} (hσ : ∀ i, 0 ≤ σ i) (n : ℕ) (i j : Fin 2) : 0 ≤ Q w σ n i j := by
  induction n generalizing i j with
  | zero => simp only [Q, one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    fin_cases i
    · show 0 ≤ Q w σ (n + 1) 0 j
      rw [Q_succ_zero]; exact add_nonneg (mul_nonneg hw (ih _ _)) (mul_nonneg (hσ _) (ih _ _))
    · show 0 ≤ Q w σ (n + 1) 1 j
      rw [Q_succ_one]; exact mul_nonneg (hσ _) (ih _ _)

theorem two_mul_le_trace {M : Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ i j, 0 ≤ M i j) {P : ℝ} (hdet : M.det = P ^ 2) :
    2 * P ≤ M.trace := by
  rw [det_fin_two] at hdet
  rw [trace_fin_two]
  refine abs_le_of_sq_le_sq' ?_ (add_nonneg (h 0 0) (h 1 1)) |>.2
  nlinarith [sq_nonneg (M 0 0 - M 1 1), mul_nonneg (h 0 1) (h 1 0)]

theorem Bd_Q {w : ℝ} (hw : 0 < w) (σ : ℕ → ℝ) (n : ℕ) : Bd (Q w σ n) (∏ i ∈ range n, l1 w (σ i) (σ (i + 1))) := by
  induction n with
  | zero => simpa [Q] using Bd_one
  | succ n ih =>
    rw [prod_range_succ, mul_comm]
    exact (Bd_G hw _ _).mul ih (l1_pos hw _ _).le

end

section
open MeasureTheory Set Filter Topology Real

/-! ### The infinite chain -/

theorem cth_nonneg (x y θ : ℝ) : 0 ≤ x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ := by
  have h := Real.sin_sq_add_cos_sq θ
  have : x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ = (x + y * Real.cos θ) ^ 2 + (y * Real.sin θ) ^ 2 := by
    linear_combination (-(y ^ 2)) * h
  rw [this]; positivity

theorem mean_log {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (1 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) / w ^ 2) =
      2 * Real.pi * Real.log (l1 w x y / w ^ 2) := by
  have r := l1_root w x y
  have p := l1_pos hw x y
  have g1 := l1_ge_left w x y
  have g2 := l1_ge_right w x y
  set a := l1 w x y
  have hR : 0 < √a := Real.sqrt_pos.2 p
  have hR2 : √a ^ 2 = a := Real.sq_sqrt p.le
  have hxy : x * y ≤ a := by nlinarith [sq_nonneg (x - y), sq_nonneg w]
  have hcirc := circleAverage_log_norm_sub_const_of_mem_closedBall (c := (0 : ℂ)) (R := √a) (a := ((-(x * y / √a) : ℝ) : ℂ)) (by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity),
      abs_of_pos hR, div_le_iff₀ hR, ← sq, hR2]
    exact hxy)
  rw [Real.circleAverage_def] at hcirc
  have hn : ∀ θ : ℝ, Real.log (1 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) / w ^ 2) =
      2 * Real.log ‖circleMap 0 √a θ - ((-(x * y / √a) : ℝ) : ℂ)‖ - Real.log (w ^ 2) := by
    intro θ
    have e : ‖circleMap 0 √a θ - ((-(x * y / √a) : ℝ) : ℂ)‖ ^ 2 = w ^ 2 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im]
      have h := Real.sin_sq_add_cos_sq θ
      have : (x * y / √a) ^ 2 * a = x ^ 2 * y ^ 2 := by rw [div_pow, hR2]; field_simp
      have h3 : √a * (x * y / √a) = x * y := by field_simp
      have h4 : (x * y / √a) ^ 2 = w ^ 2 + x ^ 2 + y ^ 2 - a := by
        refine mul_right_cancel₀ p.ne' ?_
        rw [this]; linear_combination r
      linear_combination √a ^ 2 * h + hR2 + 2 * Real.cos θ * h3 + h4
    have pos : 0 < w ^ 2 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) := by
      have := cth_nonneg x y θ; positivity
    have : 1 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) / w ^ 2 = (w ^ 2 + (x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) / w ^ 2 := by
      field_simp
    rw [this, Real.log_div pos.ne' (by positivity), ← e, Real.log_pow]
    push_cast; ring
  have hint : IntervalIntegrable (fun θ => Real.log ‖circleMap 0 √a θ - ((-(x * y / √a) : ℝ) : ℂ)‖) volume 0 (2 * Real.pi) :=
    MeromorphicOn.circleIntegrable_log_norm (f := fun z : ℂ => z - ((-(x * y / √a) : ℝ) : ℂ)) (c := 0) (R := √a)
      (fun _ _ => by fun_prop)
  simp_rw [hn]
  rw [intervalIntegral.integral_sub (hint.const_mul 2) intervalIntegrable_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have h5 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 √a θ - ((-(x * y / √a) : ℝ) : ℂ)‖ = 2 * Real.pi * Real.log √a := by
    rw [← hcirc, smul_eq_mul]
    field_simp
  rw [h5, Real.log_div p.ne' (by positivity), Real.log_sqrt p.le]
  simp; ring

/-- The integrand of the infinite chain. -/
noncomputable def Ch (x y w : ℝ) : ℝ := Real.log (l1 w x y / w ^ 2)

theorem chain_int {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (Ch x y) (Ioi 0) ∧
      ∫ w in Ioi (0 : ℝ), Ch x y w = 1 / 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) := by
  set c : ℝ → ℝ := fun θ => x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ with hc
  have hc0 : ∀ θ, 0 ≤ c θ := cth_nonneg x y
  have hcc : Continuous c := by fun_prop
  have hle : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hprod : Integrable (Function.uncurry fun θ w => Real.log (1 + c θ / w ^ 2))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hm : Measurable (Function.uncurry fun θ w => Real.log (1 + c θ / w ^ 2)) := by
      have := hcc.measurable
      unfold Function.uncurry
      fun_prop
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun θ => (log_int_sqrt (hc0 θ)).1, ?_⟩
    have : (fun θ => ∫ w in Ioi (0 : ℝ), ‖Function.uncurry (fun θ w => Real.log (1 + c θ / w ^ 2)) (θ, w)‖) =
        fun θ => Real.pi * √(c θ) := by
      funext θ
      rw [← (log_int_sqrt (hc0 θ)).2]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      exact Real.norm_of_nonneg (logf_nonneg (hc0 θ))
    rw [this]
    exact ((continuous_const.mul hcc.sqrt).integrableOn_Ioc)
  have hsw := integral_integral_swap hprod
  have hinner : ∀ w ∈ Ioi (0 : ℝ), ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), Real.log (1 + c θ / w ^ 2) = 2 * Real.pi * Ch x y w := by
    intro w hw
    rw [← intervalIntegral.integral_of_le hle]
    exact mean_log hw hx hy
  have hCi : IntegrableOn (fun w => 2 * Real.pi * Ch x y w) (Ioi 0) := by
    have := hprod.integral_prod_right
    refine IntegrableOn.congr_fun this (fun w hw => ?_) measurableSet_Ioi
    exact hinner w hw
  constructor
  · have := hCi.const_mul (2 * Real.pi)⁻¹
    refine this.congr (Eventually.of_forall fun w => ?_)
    show (2 * Real.pi)⁻¹ * (2 * Real.pi * Ch x y w) = Ch x y w
    field_simp
  · rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul] at hsw
    have h1 : ∀ θ, ∫ w in Ioi (0 : ℝ), Real.log (1 + c θ / w ^ 2) = Real.pi * √(c θ) := fun θ => (log_int_sqrt (hc0 θ)).2
    simp_rw [h1] at hsw
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hle] at hsw
    have := Real.pi_pos
    have h2 : ∫ w in Ioi (0 : ℝ), Ch x y w = (Real.pi * ∫ θ in (0 : ℝ)..(2 * Real.pi), √(c θ)) / (2 * Real.pi) := by
      rw [hsw]; field_simp
    rw [h2, show (∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), √(c θ) from rfl]
    field_simp

end

section
open Matrix Finset MeasureTheory

/-! ### The ratio `q = x y / l1` -/

noncomputable def q (w x y : ℝ) : ℝ := x * y / l1 w x y

theorem q_nonneg {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ q w x y :=
  div_nonneg (mul_nonneg hx hy) (l1_pos hw x y).le

theorem q_lt_one {w x y : ℝ} (hw : 0 < w) : q w x y < 1 := by
  rw [q, div_lt_one (l1_pos hw x y)]
  have h1 := l1_ge_left w x y
  have h2 := l1_ge_right w x y
  have : 0 < w ^ 2 := by positivity
  linarith [sq_nonneg (x - y)]

theorem q_symm (w x y : ℝ) : q w x y = q w y x := by rw [q, q, l1_symm, mul_comm]

/-! ### Alternating rings -/

/-- The alternating ring. -/
def alt (L : ℕ) (x y : ℝ) (j : ZMod L) : ℝ := if Even j.val then x else y

theorem alt_natCast {L : ℕ} [NeZero L] (h2 : 2 ∣ L) (x y : ℝ) (n : ℕ) : alt L x y (n : ZMod L) = if Even n then x else y := by
  unfold alt
  have : Even ((n : ZMod L).val) ↔ Even n := by
    rw [ZMod.val_natCast, Nat.even_iff, Nat.even_iff, Nat.mod_mod_of_dvd _ h2]
  simp only [this]

theorem seq_alt {L : ℕ} [NeZero L] (h2 : 2 ∣ L) (x y : ℝ) (n : ℕ) : seq (alt L x y) n = if Even n then y else x := by
  cases n with
  | zero =>
    have hL := NeZero.pos L
    have : ((0 : ℕ) : ZMod L) - 1 = ((L - 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [seq, this, alt_natCast h2, if_neg, if_pos (by simp)]
    obtain ⟨m, rfl⟩ := h2
    rw [Nat.not_even_iff]; omega
  | succ n =>
    rw [seq_succ, alt_natCast h2]
    by_cases h : Even n
    · rw [if_pos h, if_neg (by rw [Nat.not_even_iff]; rw [Nat.even_iff] at h; omega)]
    · rw [if_neg h, if_pos (by rw [Nat.not_even_iff] at h; rw [Nat.even_iff]; omega)]

theorem prod_alt {L k : ℕ} [NeZero L] (hk : L = 4 * k) (x y : ℝ) : ∏ j, alt L x y j = (x * y) ^ (2 * k) := by
  rw [← prod_seq]
  have h2 : 2 ∣ L := ⟨2 * k, by omega⟩
  simp_rw [seq_alt h2]
  rw [hk, show 4 * k = 2 * (2 * k) by ring]
  generalize 2 * k = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih, if_neg (by simp),
      if_pos (by rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; simp), pow_succ]
    ring

/-- the trace of a power. -/
theorem trace_pow {H : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} (h1 : H.trace = a + b) (h2 : H.det = a * b) (n : ℕ) :
    (H ^ n).trace = a ^ n + b ^ n ∧ (H ^ (n + 1)).trace = a ^ (n + 1) + b ^ (n + 1) := by
  induction n with
  | zero => simp [h1]; norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have hc : H ^ 2 = (a + b) • H - (a * b) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← h1, ← h2, trace_fin_two, det_fin_two]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_two, mul_apply, Fin.sum_univ_two] <;> ring
    have : H ^ (n + 1 + 1) = (a + b) • H ^ (n + 1) - (a * b) • H ^ n := by
      rw [show n + 1 + 1 = n + 2 from rfl, pow_add, hc, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
    rw [this, trace_sub, trace_smul, trace_smul, ih.1, ih.2, smul_eq_mul, smul_eq_mul]
    ring

theorem Q_alt {L : ℕ} [NeZero L] (h2 : 2 ∣ L) (w x y : ℝ) (m : ℕ) :
    Q w (seq (alt L x y)) (2 * m) = (G w x y * G w y x) ^ m := by
  induction m with
  | zero => simp [Q]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Q, Q, ih, pow_succ', Matrix.mul_assoc]
    have e0 : seq (alt L x y) (2 * m) = y := by rw [seq_alt h2, if_pos (by simp)]
    have e1 : seq (alt L x y) (2 * m + 1) = x := by rw [seq_alt h2, if_neg (by simp)]
    have e2 : seq (alt L x y) (2 * m + 1 + 1) = y := by
      rw [seq_alt h2, if_pos (by rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; simp)]
    rw [e0, e1, e2]

theorem trace_alt {L k : ℕ} [NeZero L] (hk : L = 4 * k) {w x y : ℝ} (hw : 0 < w) :
    (Q w (seq (alt L x y)) L).trace - 2 * ∏ j, alt L x y j = l1 w x y ^ (2 * k) * (1 - q w x y ^ (2 * k)) ^ 2 := by
  have p := l1_pos hw x y
  have r := l1_root w x y
  have hQ := Q_alt (L := L) ⟨2 * k, by omega⟩ w x y (2 * k)
  rw [show 2 * (2 * k) = L by omega] at hQ
  rw [hQ, prod_alt hk, (trace_pow (a := l1 w x y) (b := (x * y) ^ 2 / l1 w x y) ?_ ?_ (2 * k)).1, q, div_pow, div_pow, ← pow_mul,
    mul_comm 2 (2 * k), pow_mul (x * y)]
  · have := pow_ne_zero (2 * k) p.ne'
    field_simp
    ring
  · rw [trace_fin_two]; simp [G, mul_apply, Fin.sum_univ_two]
    field_simp
    linear_combination (-1 : ℝ) * r
  · rw [det_mul, det_G, det_G]; field_simp

/-! ### The energy as an integral -/

/-- The integrand for the ring. -/
noncomputable def Fr {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (w : ℝ) : ℝ :=
  Real.log (((Q w (seq t) L).trace - 2 * ∏ j, t j) ^ 2) - 2 * L * Real.log w

theorem Fr_int {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h4 : 4 ∣ L) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) :
    IntegrableOn (Fr t) (Set.Ioi 0) ∧
      ∫ w in Set.Ioi (0 : ℝ), Fr t w = Real.pi * ∑ i, |(ringMatrix_isHermitian hL t).eigenvalues i| := by
  set lam := (ringMatrix_isHermitian hL t).eigenvalues with hlam
  have e : ∀ w ∈ Set.Ioi (0 : ℝ), ∑ i, Real.log (1 + lam i ^ 2 / w ^ 2) = Fr t w := by
    intro w (hw : 0 < w)
    rw [Fr, ← prod_eigenvalues hL h4 t ht w, ← hlam, Real.log_prod (fun i _ => by positivity)]
    have : ∀ i, Real.log (1 + lam i ^ 2 / w ^ 2) = Real.log (w ^ 2 + lam i ^ 2) - 2 * Real.log w := by
      intro i
      have : 1 + lam i ^ 2 / w ^ 2 = (w ^ 2 + lam i ^ 2) / w ^ 2 := by field_simp
      rw [this, Real.log_div (by positivity) (by positivity), Real.log_pow]; norm_num
    simp_rw [this]
    rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hi : IntegrableOn (fun w => ∑ i, Real.log (1 + lam i ^ 2 / w ^ 2)) (Set.Ioi 0) :=
    integrable_finsetSum _ fun i _ => (log_int (lam i)).1
  refine ⟨hi.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_finsetSum _ fun i _ => (log_int (lam i)).1, mul_sum]
  exact sum_congr rfl fun i _ => (log_int (lam i)).2

theorem Fr_alt {L k : ℕ} [NeZero L] (hk : L = 4 * k) {w x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Fr (alt L x y) w = L * Ch x y w + 4 * Real.log (1 - q w x y ^ (2 * k)) := by
  have p := l1_pos hw x y
  have hk0 : 2 * k ≠ 0 := by have := NeZero.ne L; omega
  have hq : 0 < 1 - q w x y ^ (2 * k) := sub_pos.2 (pow_lt_one₀ (q_nonneg hw hx hy) (q_lt_one hw) hk0)
  rw [Fr, trace_alt hk hw, Ch, Real.log_div p.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, hk]
  push_cast
  ring

theorem prod_seq' {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ∏ i ∈ range L, seq t i = ∏ j, t j := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have h : seq t (n + 1) = seq t 0 := by simpa using seq_add t 0
  rw [prod_range_succ', ← h, ← prod_range_succ (fun i => seq t (i + 1)), prod_seq]

theorem det_le_of_Bd {M : Matrix (Fin 2) (Fin 2) ℝ} {s : ℝ} (h : Bd M s) (hs : 0 ≤ s) : M.det ≤ s := by
  have h1 := h 1 0
  have h2 := h 0 1
  simp at h1 h2
  rw [det_fin_two]
  refine abs_le_of_sq_le_sq' ?_ hs |>.2
  calc (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 ≤ (M 0 0 ^ 2 + M 1 0 ^ 2) * (M 0 1 ^ 2 + M 1 1 ^ 2) := by
        nlinarith [sq_nonneg (M 0 0 * M 0 1 + M 1 0 * M 1 1)]
    _ ≤ s * s := mul_le_mul h1 h2 (by positivity) hs
    _ = s ^ 2 := by ring

/-- The upper bound for a general ring, with a gain factor `g`. -/
theorem Fr_le {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h4 : 4 ∣ L) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) {w : ℝ} (hw : 0 < w)
    {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hg : Bd (Q w (seq t) L) ((∏ i ∈ range L, l1 w (seq t i) (seq t (i + 1))) * g)) :
    Fr t w ≤ ∑ i ∈ range L, Ch (seq t i) (seq t (i + 1)) w + Real.log g +
      4 * Real.log (1 - √(∏ i ∈ range L, q w (seq t i) (seq t (i + 1)))) := by
  set σ := seq t with hσ
  set P := ∏ j, t j with hP
  set Λ := ∏ i ∈ range L, l1 w (σ i) (σ (i + 1)) with hΛ
  have hσ0 : ∀ i, 0 ≤ σ i := fun i => ht _
  have P0 : 0 ≤ P := prod_nonneg fun j _ => ht j
  have Λ0 : 0 < Λ := prod_pos fun i _ => l1_pos hw _ _
  have S0 : 0 < Λ * g := mul_pos Λ0 hg0
  have h1 : ∏ i ∈ range L, σ (i + 1) = P := prod_seq t
  have h1' : ∏ i ∈ range L, σ i = P := prod_seq' t
  have hdet : (Q w σ L).det = P ^ 2 := by
    rw [det_Q, h1, h1', (even_iff_two_dvd.2 (dvd_trans (by norm_num) h4) : Even L).neg_one_pow]; ring
  have htr := two_mul_le_trace (Q_nonneg hw.le hσ0 L) hdet
  have hb := trace_bound hg S0 hdet htr
  have hpos : 0 < ((Q w σ L).trace - 2 * P) ^ 2 := by
    rw [← prod_eigenvalues hL h4 t ht w]
    exact prod_pos fun i _ => by positivity
  have hq : ∏ i ∈ range L, q w (σ i) (σ (i + 1)) = P ^ 2 / Λ := by
    simp only [q]
    rw [prod_div_distrib, prod_mul_distrib, h1, h1', sq]
  have hsq : √(∏ i ∈ range L, q w (σ i) (σ (i + 1))) = P / √Λ := by
    rw [hq, Real.sqrt_div (by positivity), Real.sqrt_sq P0]
  have hPS : P ≤ √(Λ * g) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hdet]; exact det_le_of_Bd hg S0.le
  have h2 : P / √Λ ≤ P / √(Λ * g) :=
    div_le_div_of_nonneg_left P0 (Real.sqrt_pos.2 S0) (Real.sqrt_le_sqrt (mul_le_of_le_one_right Λ0.le hg1))
  have h3 : 0 ≤ 1 - P / √(Λ * g) := sub_nonneg.2 ((div_le_one (Real.sqrt_pos.2 S0)).2 hPS)
  have h4' : 0 < 1 - P / √(Λ * g) := by
    refine lt_of_le_of_ne h3 fun h => ?_
    rw [← h, zero_pow (by norm_num), mul_zero] at hb
    exact absurd hb (not_le.2 hpos)
  have h5 : 0 < 1 - P / √Λ := by linarith
  have h6 : ((Q w σ L).trace - 2 * P) ^ 2 ≤ Λ * g * (1 - P / √Λ) ^ 4 :=
    hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h3 (by linarith) 4) S0.le)
  have h7 := Real.log_le_log hpos h6
  rw [Real.log_mul S0.ne' (by positivity), Real.log_mul Λ0.ne' hg0.ne', Real.log_pow _ 4] at h7
  have h8 : ∑ i ∈ range L, Ch (σ i) (σ (i + 1)) w = Real.log Λ - 2 * L * Real.log w := by
    rw [hΛ, Real.log_prod (fun i _ => (l1_pos hw _ _).ne')]
    have : ∀ i, Ch (σ i) (σ (i + 1)) w = Real.log (l1 w (σ i) (σ (i + 1))) - 2 * Real.log w := by
      intro i
      rw [Ch, Real.log_div (l1_pos hw _ _).ne' (by positivity), Real.log_pow]; norm_num
    simp_rw [this]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  rw [h8, hsq, Fr]
  push_cast at h7
  linarith

/-! ### Energies -/

theorem sum_seq {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (f : ℝ → ℝ) : ∑ i ∈ range L, f (seq t (i + 1)) = ∑ j, f (t j) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (seq t (i + 1)))]
  refine sum_congr rfl fun j _ => ?_
  rw [seq_succ]
  exact congrArg (fun z => f (t z)) (Fin.cast_val_eq_self j)

theorem sum_seq' {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (f : ℝ → ℝ) : ∑ i ∈ range L, f (seq t i) = ∑ j, f (t j) := by
  have := sum_range_succ (fun i => f (seq t i)) L
  rw [sum_range_succ', sum_seq, show seq t L = seq t 0 by simpa using seq_add t 0] at this
  linarith

theorem sum_alt {L k : ℕ} [NeZero L] (hk : L = 4 * k) (x y : ℝ) (f : ℝ → ℝ) : ∑ j, f (alt L x y j) = 2 * k * (f x + f y) := by
  rw [← sum_seq']
  have h2 : 2 ∣ L := ⟨2 * k, by omega⟩
  simp_rw [seq_alt h2]
  rw [hk, show 4 * k = 2 * (2 * k) by ring, show (2 * k * (f x + f y) : ℝ) = ((2 * k : ℕ) : ℝ) * (f x + f y) by push_cast; ring]
  generalize 2 * k = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, if_pos (by simp),
      if_neg (by simp)]
    push_cast; ring

theorem alt_nonneg {L : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ZMod L) : 0 ≤ alt L x y j := by
  unfold alt; split_ifs <;> assumption

theorem chainEnergy_eq (f : ℝ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    chainEnergy f x y = -(1 / Real.pi) * (∫ w in Set.Ioi (0 : ℝ), Ch x y w) + (f x + f y) / 2 := by
  rw [chainEnergy, (chain_int hx hy).2]
  have := Real.pi_pos
  field_simp

theorem ringEnergy_eq {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h4 : 4 ∣ L) (f : ℝ → ℝ) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ringEnergy f t = -(1 / Real.pi) * (∫ w in Set.Ioi (0 : ℝ), Fr t w) + ∑ j, f (t j) := by
  have e : ringEnergy f t = -∑ i, |(ringMatrix_isHermitian hL t).eigenvalues i| + ∑ j, f (t j) := rfl
  rw [e, (Fr_int hL h4 t ht).2]
  have := Real.pi_pos
  field_simp

/-- For every ring the energy is at least the sum of the chain energies. -/
theorem sum_chain_le {L : ℕ} [NeZero L] (hL : 4 ≤ L) (h4 : 4 ∣ L) (f : ℝ → ℝ) (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ∑ i ∈ range L, chainEnergy f (seq t i) (seq t (i + 1)) ≤ ringEnergy f t := by
  have hi : ∀ i ∈ range L, IntegrableOn (Ch (seq t i) (seq t (i + 1))) (Set.Ioi 0) := fun i _ => (chain_int (ht _) (ht _)).1
  have h : ∫ w in Set.Ioi (0 : ℝ), Fr t w ≤ ∫ w in Set.Ioi (0 : ℝ), ∑ i ∈ range L, Ch (seq t i) (seq t (i + 1)) w := by
    refine setIntegral_mono_on (Fr_int hL h4 t ht).1 (integrable_finsetSum _ hi) measurableSet_Ioi fun w hw => ?_
    have hw : 0 < w := hw
    have := Fr_le hL h4 t ht hw one_pos le_rfl (by simpa using Bd_Q hw (seq t) L)
    have h5 : Real.log (1 - √(∏ i ∈ range L, q w (seq t i) (seq t (i + 1)))) ≤ 0 := by
      refine Real.log_nonpos ?_ (by linarith [Real.sqrt_nonneg (∏ i ∈ range L, q w (seq t i) (seq t (i + 1)))])
      rw [sub_nonneg]
      refine Real.sqrt_le_one.2 ?_
      exact prod_le_one (fun i _ => q_nonneg hw (ht _) (ht _)) (fun i _ => (q_lt_one hw).le)
    rw [Real.log_one] at this
    linarith
  rw [integral_finsetSum _ hi] at h
  rw [ringEnergy_eq hL h4 f t ht]
  rw [sum_congr rfl fun i _ => chainEnergy_eq f (x := seq t i) (y := seq t (i + 1)) (ht _) (ht _), sum_add_distrib, ← mul_sum, ← sum_div, sum_add_distrib, sum_seq, sum_seq']
  have hp : 0 < 1 / Real.pi := by have := Real.pi_pos; positivity
  have := mul_le_mul_of_nonneg_left h hp.le
  linarith

theorem alt_int {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk : L = 4 * k) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun w => Real.log (1 - q w x y ^ (2 * k))) (Set.Ioi 0) := by
  have h1 := (Fr_int hL ⟨k, hk⟩ (alt L x y) (alt_nonneg hx hy)).1
  have h2 := (chain_int hx hy).1
  have := (h1.sub (h2.const_mul (L : ℝ))).const_mul (1 / 4 : ℝ)
  refine IntegrableOn.congr_fun this (fun w hw => ?_) measurableSet_Ioi
  have := Fr_alt (L := L) hk (show 0 < w from hw) hx hy
  simp only [Pi.sub_apply]
  rw [this]; ring

theorem ringEnergy_alt {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk : L = 4 * k) (f : ℝ → ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ringEnergy f (alt L x y) = L * chainEnergy f x y -
      4 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), Real.log (1 - q w x y ^ (2 * k)) := by
  rw [ringEnergy_eq hL ⟨k, hk⟩ f _ (alt_nonneg hx hy), chainEnergy_eq f hx hy, sum_alt hk,
    setIntegral_congr_fun measurableSet_Ioi fun w hw => Fr_alt (L := L) hk (show 0 < w from hw) hx hy,
    integral_add ((chain_int hx hy).1.const_mul _) ((alt_int hL hk hx hy).const_mul _), integral_const_mul, integral_const_mul, hk]
  push_cast
  ring

end

section
open Matrix Finset MeasureTheory

/-! ### The loss: concavity of `log (1 - exp u)` with a small second derivative -/

theorem exp_diff_le (u m : ℝ) : Real.exp u - Real.exp m ≤ Real.exp u * (u - m) := by
  have h := Real.add_one_le_exp (m - u)
  have : Real.exp m = Real.exp u * Real.exp (m - u) := by rw [← Real.exp_add]; congr 1; ring
  rw [this]
  nlinarith [Real.exp_pos u]

theorem exp_abs_diff_le {u m B : ℝ} (hu : Real.exp u ≤ B) (hm : Real.exp m ≤ B) : |Real.exp u - Real.exp m| ≤ B * |u - m| := by
  rcases le_total m u with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact (exp_diff_le u m).trans (mul_le_mul_of_nonneg_right hu (sub_nonneg.2 h))
  · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact (exp_diff_le m u).trans (mul_le_mul_of_nonneg_right hm (sub_nonneg.2 h))

theorem loss_one {u m B : ℝ} (hu : Real.exp u ≤ B) (hm : Real.exp m ≤ B) (hB : B ≤ 1 / 2) :
    Real.log (1 - Real.exp m) - Real.log (1 - Real.exp u) ≤ Real.exp m / (1 - Real.exp m) * (u - m) + 4 * B * (u - m) ^ 2 := by
  set r := Real.exp u with hr
  set p := Real.exp m with hp
  have r0 : 0 < r := Real.exp_pos u
  have p0 : 0 < p := Real.exp_pos m
  have r1 : 1 / 2 ≤ 1 - r := by linarith
  have p1 : 1 / 2 ≤ 1 - p := by linarith
  have B0 : 0 < B := r0.trans_le hu
  have h1 : Real.log (1 - p) - Real.log (1 - r) ≤ (r - p) / (1 - r) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)).trans (le_of_eq ?_)
    have : 1 - r ≠ 0 := by linarith
    field_simp; ring
  have h2 : (r - p) ^ 2 ≤ B * (u - m) ^ 2 / 2 := by
    have := exp_abs_diff_le hu hm
    have h3 : (r - p) ^ 2 ≤ (B * |u - m|) ^ 2 := by
      rw [← sq_abs (r - p)]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    rw [mul_pow, sq_abs] at h3
    refine h3.trans ?_
    have : B ^ 2 ≤ B / 2 := by nlinarith
    calc B ^ 2 * (u - m) ^ 2 ≤ B / 2 * (u - m) ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = _ := by ring
  have h4 : r - p ≤ p * (u - m) + B * (u - m) ^ 2 := by
    have e1 := exp_diff_le u m
    have e2 : (r - p) * (u - m) ≤ B * (u - m) ^ 2 := by
      calc (r - p) * (u - m) ≤ |(r - p) * (u - m)| := le_abs_self _
        _ = |r - p| * |u - m| := abs_mul _ _
        _ ≤ B * |u - m| * |u - m| := mul_le_mul_of_nonneg_right (exp_abs_diff_le hu hm) (abs_nonneg _)
        _ = B * (u - m) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    nlinarith
  have h5 : (r - p) / (1 - r) = (r - p) / (1 - p) + (r - p) ^ 2 / ((1 - r) * (1 - p)) := by
    have : 1 - r ≠ 0 := by linarith
    have : 1 - p ≠ 0 := by linarith
    field_simp; ring
  have h6 : (r - p) ^ 2 / ((1 - r) * (1 - p)) ≤ 2 * B * (u - m) ^ 2 := by
    rw [div_le_iff₀ (by nlinarith)]
    have : 1 / 4 ≤ (1 - r) * (1 - p) := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * B * (u - m) ^ 2 by positivity)
    linarith
  have h7 : (r - p) / (1 - p) ≤ p / (1 - p) * (u - m) + 2 * B * (u - m) ^ 2 := by
    have h8 : (r - p) / (1 - p) ≤ (p * (u - m) + B * (u - m) ^ 2) / (1 - p) := div_le_div_of_nonneg_right h4 (by linarith)
    have h9 : B * (u - m) ^ 2 / (1 - p) ≤ 2 * B * (u - m) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left p1 (show 0 ≤ 2 * B * (u - m) ^ 2 by positivity)
      linarith
    rw [add_div] at h8
    have : p * (u - m) / (1 - p) = p / (1 - p) * (u - m) := by ring
    linarith
  linarith

theorem loss {n : ℕ} (u : ℕ → ℝ) {m B D : ℝ} (hsum : ∑ i ∈ range n, u i = n * m) (hu : ∀ i ∈ range n, Real.exp (u i) ≤ B)
    (hm : Real.exp m ≤ B) (hB : B ≤ 1 / 2) (hD : ∀ i ∈ range n, |u i - m| ≤ D) :
    n * Real.log (1 - Real.exp m) - ∑ i ∈ range n, Real.log (1 - Real.exp (u i)) ≤ n * (4 * B * D ^ 2) := by
  have B0 : 0 < B := (Real.exp_pos m).trans_le hm
  have h : ∑ i ∈ range n, (Real.log (1 - Real.exp m) - Real.log (1 - Real.exp (u i))) ≤
      ∑ i ∈ range n, (Real.exp m / (1 - Real.exp m) * (u i - m) + 4 * B * D ^ 2) := by
    refine sum_le_sum fun i hi => (loss_one (hu i hi) hm hB).trans ?_
    have : (u i - m) ^ 2 ≤ D ^ 2 := by rw [← sq_abs (u i - m)]; exact pow_le_pow_left₀ (abs_nonneg _) (hD i hi) 2
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * B by positivity)
    linarith
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_sub_distrib, hsum, sum_const,
    card_range, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul] at h
  linarith

/-! ### The gain -/

theorem log_diff_sq_le {lo x z : ℝ} (hlo : 0 < lo) (hx : lo ≤ x) (hz : lo ≤ z) :
    lo ^ 2 * (Real.log z - Real.log x) ^ 2 ≤ (z - x) ^ 2 := by
  have key : ∀ {a b : ℝ}, lo ≤ a → a ≤ b → lo * (Real.log b - Real.log a) ≤ b - a := by
    intro a b ha hab
    have a0 : 0 < a := by linarith
    have b0 : 0 < b := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos b0 a0)
    rw [Real.log_div b0.ne' a0.ne'] at h1
    have h2 : 0 ≤ Real.log b - Real.log a := sub_nonneg.2 (Real.log_le_log a0 hab)
    calc lo * (Real.log b - Real.log a) ≤ a * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_right ha h2
      _ ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h1 a0.le
      _ = b - a := by field_simp
  have : ∀ {a b : ℝ}, lo ≤ a → a ≤ b → lo ^ 2 * (Real.log b - Real.log a) ^ 2 ≤ (b - a) ^ 2 := by
    intro a b ha hab
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hlo.le (sub_nonneg.2 (Real.log_le_log (by linarith) hab))) (key ha hab) 2
  rcases le_total x z with h | h
  · exact this hx h
  · have := this hz h
    calc _ = lo ^ 2 * (Real.log x - Real.log z) ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by ring

/-- the constant of the gain -/
noncomputable def cg (lo hi : ℝ) : ℝ := 4 * lo ^ 6 / ((1 + hi ^ 2) ^ 2 * (4 + 2 * hi ^ 2) ^ 4)

theorem gain {lo hi x y z w : ℝ} (hlo : 0 < lo) (hx : lo ≤ x) (hx' : x ≤ hi) (hy : lo ≤ y) (hy' : y ≤ hi) (hz : lo ≤ z) (hz' : z ≤ hi)
    (hw1 : 1 ≤ w) (hw2 : w ≤ 2) :
    Bd (G w y z * G w x y) (l1 w x y * l1 w y z * (1 - cg lo hi * (Real.log z - Real.log x) ^ 2)) := by
  have hw : 0 < w := by linarith
  refine (Bd_GG hw (by linarith) (by linarith)).mono ?_
  have ra := l1_root w x y
  have rb := l1_root w y z
  have a1 := l1_ge_left w x y
  have a2 := l1_ge_right w x y
  have b1 := l1_ge_left w y z
  have b2 := l1_ge_right w y z
  have a3 := l1_le w x y
  have b3 := l1_le w y z
  set a := l1 w x y
  set b := l1 w y z
  have hw2' : 1 ≤ w ^ 2 := one_le_pow₀ hw1
  have hw4 : w ^ 2 ≤ 4 := by nlinarith
  have x2 : x ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (by linarith) hx' 2
  have y2 : y ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (by linarith) hy' 2
  have z2 : z ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ (by linarith) hz' 2
  have y2' : lo ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hlo.le hy 2
  have pa : 1 ≤ a - y ^ 2 := by linarith
  have pb : 1 ≤ b - y ^ 2 := by linarith
  have a0 : 0 < a := by linarith [sq_nonneg y]
  have b0 : 0 < b := by linarith [sq_nonneg y]
  set A := 4 + 2 * hi ^ 2 with hA
  have aA : a ≤ A := by linarith
  have bA : b ≤ A := by linarith
  have A0 : 0 < A := by positivity
  -- the difference of the roots
  have hdiff : x ^ 2 - z ^ 2 = (a - b) * (1 + w ^ 2 * y ^ 2 / ((a - y ^ 2) * (b - y ^ 2))) := by
    have hx2 : x ^ 2 = a * (a - w ^ 2 - y ^ 2) / (a - y ^ 2) := by
      rw [eq_div_iff (by linarith)]; linear_combination -ra
    have hz2 : z ^ 2 = b * (b - w ^ 2 - y ^ 2) / (b - y ^ 2) := by
      rw [eq_div_iff (by linarith)]; linear_combination -rb
    rw [hx2, hz2]
    have : a - y ^ 2 ≠ 0 := by linarith
    have : b - y ^ 2 ≠ 0 := by linarith
    field_simp; ring
  have hfac : w ^ 2 * y ^ 2 / ((a - y ^ 2) * (b - y ^ 2)) ≤ hi ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : w ^ 2 * 1 ≤ (a - y ^ 2) * (b - y ^ 2) :=
      mul_le_mul (by linarith) pb (by norm_num) (by linarith)
    calc w ^ 2 * y ^ 2 ≤ w ^ 2 * hi ^ 2 := by gcongr
      _ = hi ^ 2 * (w ^ 2 * 1) := by ring
      _ ≤ _ := by gcongr
  have h1 : (x ^ 2 - z ^ 2) ^ 2 ≤ (a - b) ^ 2 * (1 + hi ^ 2) ^ 2 := by
    rw [hdiff, mul_pow]
    have : 0 ≤ w ^ 2 * y ^ 2 / ((a - y ^ 2) * (b - y ^ 2)) := by
      apply div_nonneg (by positivity); nlinarith
    gcongr
  have h2 : 4 * lo ^ 4 * (Real.log z - Real.log x) ^ 2 ≤ (x ^ 2 - z ^ 2) ^ 2 := by
    have e1 := log_diff_sq_le hlo hx hz
    have e2 : (2 * lo) ^ 2 ≤ (x + z) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc _ = (2 * lo) ^ 2 * (lo ^ 2 * (Real.log z - Real.log x) ^ 2) := by ring
      _ ≤ (x + z) ^ 2 * (z - x) ^ 2 := by gcongr
      _ = _ := by ring
  have h3 : cg lo hi * (Real.log z - Real.log x) ^ 2 * A ^ 4 ≤ lo ^ 2 * (a - b) ^ 2 := by
    rw [cg, ← hA]
    have : 0 < (1 + hi ^ 2) ^ 2 := by positivity
    rw [show 4 * lo ^ 6 / ((1 + hi ^ 2) ^ 2 * A ^ 4) * (Real.log z - Real.log x) ^ 2 * A ^ 4 =
      lo ^ 2 * (4 * lo ^ 4 * (Real.log z - Real.log x) ^ 2) / (1 + hi ^ 2) ^ 2 by field_simp]
    rw [div_le_iff₀ this]
    calc _ ≤ lo ^ 2 * ((a - b) ^ 2 * (1 + hi ^ 2) ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h1) (sq_nonneg _)
      _ = _ := by ring
  have h4 : a * b * (cg lo hi * (Real.log z - Real.log x) ^ 2) ≤
      y ^ 2 * w ^ 2 * (a - b) ^ 2 / ((a - y ^ 2) * (b - y ^ 2)) := by
    have cg0 : 0 ≤ cg lo hi := by unfold cg; positivity
    rw [le_div_iff₀ (by positivity)]
    calc a * b * (cg lo hi * (Real.log z - Real.log x) ^ 2) * ((a - y ^ 2) * (b - y ^ 2))
        ≤ A * A * (cg lo hi * (Real.log z - Real.log x) ^ 2) * (A * A) := by
          have u1 : a - y ^ 2 ≤ A := by linarith [sq_nonneg y]
          have u2 : b - y ^ 2 ≤ A := by linarith [sq_nonneg y]
          gcongr
      _ = cg lo hi * (Real.log z - Real.log x) ^ 2 * A ^ 4 := by ring
      _ ≤ lo ^ 2 * (a - b) ^ 2 := h3
      _ ≤ y ^ 2 * w ^ 2 * (a - b) ^ 2 := by
          have : lo ^ 2 ≤ y ^ 2 * w ^ 2 := y2'.trans (le_mul_of_one_le_right (sq_nonneg y) hw2')
          gcongr
  linarith

/-! ### Bounds for `q` -/

theorem q_le {w x y α β hi : ℝ} (hw : 0 < w) (hα : 0 < α) (hx : α ≤ x) (hx' : x ≤ hi) (hy0 : 0 ≤ y) (hy : y ≤ β) :
    q w x y ≤ β / α ∧ q w x y ≤ hi * β * (1 + 1 / α ^ 2) * (1 + w ^ 2)⁻¹ := by
  have p := l1_pos hw x y
  have a1 := l1_ge_left w x y
  have x0 : 0 < x := by linarith
  have β0 : 0 ≤ β := by linarith
  have hx2 : α ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hα.le hx 2
  constructor
  · rw [q, div_le_div_iff₀ p hα]
    calc x * y * α ≤ x * β * x := by gcongr
      _ = β * x ^ 2 := by ring
      _ ≤ β * l1 w x y := by gcongr; linarith [sq_nonneg w]
  · rw [q, div_le_iff₀ p]
    have h1 : 1 ≤ (1 + 1 / α ^ 2) * (1 + w ^ 2)⁻¹ * l1 w x y := by
      have h2 : (1 + 1 / α ^ 2) * (1 + w ^ 2)⁻¹ * (w ^ 2 + α ^ 2) ≤ (1 + 1 / α ^ 2) * (1 + w ^ 2)⁻¹ * l1 w x y := by
        gcongr; linarith
      refine le_trans ?_ h2
      rw [show (1 + 1 / α ^ 2) * (1 + w ^ 2)⁻¹ * (w ^ 2 + α ^ 2) = ((1 + 1 / α ^ 2) * (w ^ 2 + α ^ 2)) / (1 + w ^ 2) by
        field_simp, le_div_iff₀ (by positivity)]
      have : (1 + 1 / α ^ 2) * (w ^ 2 + α ^ 2) = 1 + w ^ 2 + (α ^ 2 + w ^ 2 / α ^ 2) := by field_simp; ring
      rw [this]
      have : 0 ≤ α ^ 2 + w ^ 2 / α ^ 2 := by positivity
      linarith
    calc x * y ≤ hi * β * 1 := by rw [mul_one]; exact mul_le_mul hx' hy hy0 (by linarith)
      _ ≤ hi * β * ((1 + 1 / α ^ 2) * (1 + w ^ 2)⁻¹ * l1 w x y) := by
          have : 0 ≤ hi * β := mul_nonneg (by linarith) β0
          gcongr
      _ = _ := by ring

/-- The logarithm of `q` is Lipschitz in the logarithms. -/
theorem log_q_lip {w x y x' y' δ : ℝ} (hw : 0 < w) (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (h1 : |Real.log x' - Real.log x| ≤ δ) (h2 : |Real.log y' - Real.log y| ≤ δ) :
    |Real.log (q w x' y') - Real.log (q w x y)| ≤ 4 * δ := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  have one : ∀ {x y x' y' : ℝ}, 0 < x → 0 < y → 0 < x' → 0 < y' → Real.log x' - Real.log x ≤ δ → Real.log y' - Real.log y ≤ δ →
      Real.log (l1 w x' y') - Real.log (l1 w x y) ≤ 2 * δ := by
    intro x y x' y' hx hy hx' hy' h1 h2
    have e : ∀ {a b : ℝ}, 0 < a → 0 < b → Real.log b - Real.log a ≤ δ → b ≤ Real.exp δ * a := by
      intro a b ha hb h
      rw [← Real.log_le_log_iff hb (by positivity), Real.log_mul (Real.exp_pos _).ne' ha.ne', Real.log_exp]
      linarith
    have := l1_scale hw (Real.one_le_exp δ0) hx'.le hy'.le (e hx hx' h1) (e hy hy' h2)
    have h3 := Real.log_le_log (l1_pos hw x' y') this
    rw [Real.log_mul (by positivity) (l1_pos hw x y).ne', Real.log_pow, Real.log_exp] at h3
    push_cast at h3
    linarith
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have k1 := one hx hy hx' hy' h1'.2 h2'.2
  have k2 := one hx' hy' hx hy (by linarith) (by linarith)
  have lq : ∀ {x y : ℝ}, 0 < x → 0 < y → Real.log (q w x y) = Real.log x + Real.log y - Real.log (l1 w x y) := by
    intro x y hx hy
    rw [q, Real.log_div (by positivity) (l1_pos hw x y).ne', Real.log_mul hx.ne' hy.ne']
  rw [lq hx hy, lq hx' hy', abs_le]
  constructor <;> linarith

end

section
open Matrix Finset MeasureTheory Filter Topology

theorem Bd_Q2' {w : ℝ} (hw : 0 < w) (σ : ℕ → ℝ) {g : ℝ} (m n : ℕ)
    (hg : Bd (G w (σ (m + 1)) (σ (m + 2)) * G w (σ m) (σ (m + 1))) (l1 w (σ m) (σ (m + 1)) * l1 w (σ (m + 1)) (σ (m + 2)) * g))
    (hg0 : 0 ≤ g) :
    Bd (Q w σ (m + 2 + n)) ((∏ i ∈ range (m + 2 + n), l1 w (σ i) (σ (i + 1))) * g) := by
  induction n with
  | zero =>
    have : Q w σ (m + 2 + 0) = G w (σ (m + 1)) (σ (m + 2)) * G w (σ m) (σ (m + 1)) * Q w σ m := by
      rw [Matrix.mul_assoc]; rfl
    rw [this, add_zero, prod_range_succ, prod_range_succ]
    refine (hg.mul (Bd_Q hw σ m) ?_).mono (le_of_eq ?_)
    · exact mul_nonneg (mul_nonneg (l1_pos hw _ _).le (l1_pos hw _ _).le) hg0
    · ring
  | succ n ih =>
    rw [show m + 2 + (n + 1) = (m + 2 + n) + 1 from rfl, prod_range_succ, mul_comm _ (l1 _ _ _), mul_assoc]
    exact (Bd_G hw _ _).mul ih (l1_pos hw _ _).le

theorem step_bound {L : ℕ} {l : ℕ → ℝ} {K : ℝ} (hK : ∀ m, m + 2 ≤ L → |l (m + 2) - l m| ≤ K) (n i : ℕ) (h : i + 2 * n ≤ L) :
    |l (i + 2 * n) - l i| ≤ n * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := hK (i + 2 * n) (by omega)
    rw [show i + 2 * (n + 1) = i + 2 * n + 2 by ring]
    calc |l (i + 2 * n + 2) - l i| = |(l (i + 2 * n + 2) - l (i + 2 * n)) + (l (i + 2 * n) - l i)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by push_cast; linarith

/-- The logarithms of the `q` along the ring differ by little. -/
theorem q_var {L : ℕ} {σ : ℕ → ℝ} (hσ : ∀ i, 0 < σ i) {K w : ℝ} (hw : 0 < w)
    (hK : ∀ m, m + 2 ≤ L → |Real.log (σ (m + 2)) - Real.log (σ m)| ≤ K) (hK0 : 0 ≤ K) {i j : ℕ} (hij : i ≤ j) (hj : j < L) :
    |Real.log (q w (σ j) (σ (j + 1))) - Real.log (q w (σ i) (σ (i + 1)))| ≤ 4 * (L * K) := by
  have st := step_bound (l := fun i => Real.log (σ i)) hK
  have le : ∀ n : ℕ, n ≤ L → (n : ℝ) * K ≤ L * K := fun n hn => mul_le_mul_of_nonneg_right (Nat.cast_le.2 hn) hK0
  rcases Nat.even_or_odd' (j - i) with ⟨n, hn | hn⟩
  · have e : j = i + 2 * n := by omega
    subst e
    refine log_q_lip hw (hσ _) (hσ _) (hσ _) (hσ _) ((st n i (by omega)).trans (le n (by omega))) ?_
    have := (st n (i + 1) (by omega)).trans (le n (by omega))
    rwa [show i + 1 + 2 * n = i + 2 * n + 1 by ring] at this
  · have e : j = i + 1 + 2 * n := by omega
    subst e
    rw [q_symm w (σ (i + 1 + 2 * n))]
    refine log_q_lip hw (hσ _) (hσ _) (hσ _) (hσ _) ?_ ((st n (i + 1) (by omega)).trans (le n (by omega)))
    have := (st (n + 1) i (by omega)).trans (le (n + 1) (by omega))
    rwa [show i + 2 * (n + 1) = i + 1 + 2 * n + 1 by ring] at this

/-- Consecutive bonds are of different type. -/
def Near (lo β α hi : ℝ) (σ : ℕ → ℝ) : Prop :=
  ∀ i, (lo ≤ σ i ∧ σ i ≤ β ∧ α ≤ σ (i + 1) ∧ σ (i + 1) ≤ hi) ∨ (α ≤ σ i ∧ σ i ≤ hi ∧ lo ≤ σ (i + 1) ∧ σ (i + 1) ≤ β)

/-- the bound for `q ^ (2 k)` -/
noncomputable def Bk (β α hi : ℝ) (k : ℕ) : ℝ := (β / α) ^ (2 * k - 1) * (hi * β * (1 + 1 / α ^ 2))

theorem q_pow_le {lo β α hi : ℝ} (hlo : 0 < lo) (hα : 0 < α) {σ : ℕ → ℝ} (h : Near lo β α hi σ) {w : ℝ} (hw : 0 < w) {k : ℕ}
    (hk : 1 ≤ k) (i : ℕ) : 0 < q w (σ i) (σ (i + 1)) ∧ q w (σ i) (σ (i + 1)) ^ (2 * k) ≤ Bk β α hi k * (1 + w ^ 2)⁻¹ := by
  have key : ∀ x y : ℝ, α ≤ x → x ≤ hi → lo ≤ y → y ≤ β → 0 < q w x y ∧ q w x y ^ (2 * k) ≤ Bk β α hi k * (1 + w ^ 2)⁻¹ := by
    intro x y h1 h2 h3 h4
    have q0 : 0 < q w x y := div_pos (mul_pos (by linarith) (by linarith)) (l1_pos hw _ _)
    refine ⟨q0, ?_⟩
    obtain ⟨b1, b2⟩ := q_le hw hα h1 h2 (by linarith) h4
    rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, Bk, mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ q0.le b1 _) b2 q0.le (pow_nonneg (div_nonneg (by linarith) hα.le) _)
  rcases h i with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [q_symm]; exact key _ _ h3 h4 h1 h2
  · exact key _ _ h1 h2 h3 h4

theorem pointwise {lo β α hi : ℝ} (hlo : 0 < lo) (hα : 0 < α) (hhi : 0 < hi) (hβ : 0 < β) {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk : L = 4 * k)
    (t : ZMod L → ℝ) (ht : ∀ j, 0 ≤ t j) (hN : Near lo β α hi (seq t)) (hσ : ∀ i, 0 < seq t i)
    (hB : Bk β α hi k ≤ 1 / 2) {K w : ℝ} (hw : 0 < w) (hK0 : 0 ≤ K)
    (hK : ∀ m, m + 2 ≤ L → |Real.log (seq t (m + 2)) - Real.log (seq t m)| ≤ K)
    {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1)
    (hg : Bd (Q w (seq t) L) ((∏ i ∈ range L, l1 w (seq t i) (seq t (i + 1))) * g)) :
    L * Fr t w - ∑ i ∈ range L, Fr (alt L (seq t i) (seq t (i + 1))) w ≤
      L * Real.log g + 16 * L * (Bk β α hi k * (32 * k ^ 2 * K) ^ 2) * (1 + w ^ 2)⁻¹ := by
  set σ := seq t with hσdef
  have k1 : 1 ≤ k := by omega
  have hqp := fun i => q_pow_le hlo hα hN hw k1 i
  set B := Bk β α hi k * (1 + w ^ 2)⁻¹ with hBdef
  have Bk0 : 0 < Bk β α hi k := by unfold Bk; positivity
  have B0 : 0 < B := by positivity
  have hB2 : B ≤ 1 / 2 := by
    have : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
    calc B ≤ Bk β α hi k * 1 := mul_le_mul_of_nonneg_left this Bk0.le
      _ ≤ 1 / 2 := by rw [mul_one]; exact hB
  have hLr : (L : ℝ) = 4 * k := by rw [hk]; push_cast; ring
  have L0 : 0 < (L : ℝ) := by rw [hLr]; have : (1 : ℝ) ≤ k := by exact_mod_cast k1
                              linarith
  set lq : ℕ → ℝ := fun i => Real.log (q w (σ i) (σ (i + 1))) with hlq
  set u : ℕ → ℝ := fun i => 2 * k * lq i with hu
  set m : ℝ := (∑ i ∈ range L, lq i) / 2 with hm
  have hexp : ∀ i, Real.exp (u i) = q w (σ i) (σ (i + 1)) ^ (2 * k) := by
    intro i
    rw [hu]
    simp only
    rw [show (2 * k * lq i : ℝ) = ((2 * k : ℕ) : ℝ) * lq i by push_cast; ring, Real.exp_nat_mul, hlq]
    simp only
    rw [Real.exp_log (hqp i).1]
  have hsum : ∑ i ∈ range L, u i = L * m := by rw [hu, ← mul_sum, hm, hLr]; ring
  have hexpm : √(∏ i ∈ range L, q w (σ i) (σ (i + 1))) = Real.exp m := by
    have : ∏ i ∈ range L, q w (σ i) (σ (i + 1)) = Real.exp m ^ 2 := by
      rw [← Real.exp_nat_mul, hm, show ((2 : ℕ) : ℝ) * ((∑ i ∈ range L, lq i) / 2) = ∑ i ∈ range L, lq i by push_cast; ring,
        Real.exp_sum]
      exact prod_congr rfl fun i _ => (Real.exp_log (hqp i).1).symm
    rw [this, Real.sqrt_sq (Real.exp_pos m).le]
  have huB : ∀ i ∈ range L, Real.exp (u i) ≤ B := fun i _ => by rw [hexp]; exact (hqp i).2
  have hmB : Real.exp m ≤ B := by
    rw [← Real.le_log_iff_exp_le B0]
    have h1 : ∑ i ∈ range L, u i ≤ ∑ i ∈ range L, Real.log B := sum_le_sum fun i hi => (Real.le_log_iff_exp_le B0).2 (huB i hi)
    rw [hsum, sum_const, card_range, nsmul_eq_mul] at h1
    exact le_of_mul_le_mul_left h1 L0
  have hD : ∀ i ∈ range L, |u i - m| ≤ 32 * k ^ 2 * K := by
    intro i hi
    have hij : ∀ j ∈ range L, |u i - u j| ≤ 32 * k ^ 2 * K := by
      intro j hj
      have h1 : |lq i - lq j| ≤ 4 * (L * K) := by
        rcases le_total i j with h | h
        · rw [abs_sub_comm]; exact q_var hσ hw hK hK0 h (mem_range.1 hj)
        · exact q_var hσ hw hK hK0 h (mem_range.1 hi)
      calc |u i - u j| = 2 * k * |lq i - lq j| := by
            rw [hu]; simp only; rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * k)]
        _ ≤ 2 * k * (4 * (L * K)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by rw [hLr]; ring
    have h2 : (L : ℝ) * (u i - m) = ∑ j ∈ range L, (u i - u j) := by
      rw [sum_sub_distrib, hsum, sum_const, card_range, nsmul_eq_mul]; ring
    have h3 : (L : ℝ) * |u i - m| ≤ L * (32 * k ^ 2 * K) := by
      calc (L : ℝ) * |u i - m| = |L * (u i - m)| := by rw [abs_mul, abs_of_pos L0]
        _ = |∑ j ∈ range L, (u i - u j)| := by rw [h2]
        _ ≤ ∑ j ∈ range L, |u i - u j| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ range L, 32 * k ^ 2 * K := sum_le_sum hij
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    exact le_of_mul_le_mul_left h3 L0
  have hloss := loss u hsum huB hmB hB2 hD
  have h1 := Fr_le hL ⟨k, hk⟩ t ht hw hg0 hg1 hg
  rw [← hσdef, hexpm] at h1
  have h2 : ∑ i ∈ range L, Fr (alt L (σ i) (σ (i + 1))) w =
      L * ∑ i ∈ range L, Ch (σ i) (σ (i + 1)) w + 4 * ∑ i ∈ range L, Real.log (1 - Real.exp (u i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hexp, Fr_alt hk hw (hσ _).le (hσ _).le]
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_left h1 L0.le
  have h4 : 16 * L * (Bk β α hi k * (32 * k ^ 2 * K) ^ 2) * (1 + w ^ 2)⁻¹ = 4 * (L * (4 * B * (32 * k ^ 2 * K) ^ 2)) := by
    rw [hBdef]; ring
  rw [h4]
  linarith

/-- Minimality against the alternating rings. -/
theorem min_int {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk : L = 4 * k) (f : ℝ → ℝ) (t : ZMod L → ℝ) (ht : IsRingMinimiser f t) :
    ∑ i ∈ range L, ∫ w in Set.Ioi (0 : ℝ), Fr (alt L (seq t i) (seq t (i + 1))) w ≤ L * ∫ w in Set.Ioi (0 : ℝ), Fr t w := by
  have h4 : 4 ∣ L := ⟨k, hk⟩
  have sn : ∀ i, 0 ≤ seq t i := fun i => ht.1 _
  have h1 : ∑ i ∈ range L, ringEnergy f t ≤ ∑ i ∈ range L, ringEnergy f (alt L (seq t i) (seq t (i + 1))) :=
    sum_le_sum fun i _ => ht.2 _ (alt_nonneg (sn _) (sn _))
  have h2 : ∀ i, ringEnergy f (alt L (seq t i) (seq t (i + 1))) =
      -(1 / Real.pi) * (∫ w in Set.Ioi (0 : ℝ), Fr (alt L (seq t i) (seq t (i + 1))) w) + 2 * k * (f (seq t i) + f (seq t (i + 1))) := by
    intro i
    rw [ringEnergy_eq hL h4 f _ (alt_nonneg (sn i) (sn (i + 1))), sum_alt hk]
  simp_rw [h2] at h1
  rw [sum_const, card_range, nsmul_eq_mul, ringEnergy_eq hL h4 f t ht.1, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
    sum_seq, sum_seq'] at h1
  have hLr : (L : ℝ) = 4 * k := by rw [hk]; push_cast; ring
  have hp : 0 < 1 / Real.pi := by have := Real.pi_pos; positivity
  refine le_of_mul_le_mul_left (a := 1 / Real.pi) ?_ hp
  set I := ∫ w in Set.Ioi (0 : ℝ), Fr t w
  set J := ∑ i ∈ range L, ∫ w in Set.Ioi (0 : ℝ), Fr (alt L (seq t i) (seq t (i + 1))) w
  have h5 : (L : ℝ) * ∑ j, f (t j) = 2 * k * (∑ j, f (t j) + ∑ j, f (t j)) := by rw [hLr]; ring
  linarith

end

section
open Matrix Finset MeasureTheory Filter Topology

theorem Bk_tendsto {α β hi : ℝ} (hβ : 0 < β) (hαβ : β < α) (p : ℕ) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ p * Bk β α hi k) atTop (𝓝 0) := by
  have hα : 0 < α := hβ.trans hαβ
  set ρ := β / α with hρ
  have ρ0 : 0 < ρ := div_pos hβ hα
  have ρ1 : ρ < 1 := (div_lt_one hα).2 hαβ
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one p (r := ρ ^ 2) (by
    rw [abs_of_pos (by positivity)]; exact pow_lt_one₀ ρ0.le ρ1 (by norm_num))
  have h2 := h.mul_const (hi * β * (1 + 1 / α ^ 2) / ρ)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have : ρ ^ (2 * k - 1) = (ρ ^ 2) ^ k / ρ := by
    rw [eq_div_iff ρ0.ne', ← pow_succ, ← pow_mul]; congr 1; omega
  rw [Bk, ← hρ, this]; ring

/-- Main step: a minimiser of a large ring that is close to the alternating state has period two. -/
theorem strict {lo β α hi : ℝ} (hlo : 0 < lo) (hlβ : lo ≤ β) (hαβ : β < α) (hαh : α ≤ hi) :
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k → ∀ (L : ℕ) [NeZero L], 4 ≤ L → L = 4 * k → ∀ (f : ℝ → ℝ) (t : ZMod L → ℝ),
      IsRingMinimiser f t → Near lo β α hi (seq t) → ∀ m, m + 2 ≤ L → seq t (m + 2) = seq t m := by
  have hβ : 0 < β := hlo.trans_le hlβ
  have hα : 0 < α := hβ.trans hαβ
  have hhi : 0 < hi := hα.trans_le hαh
  have cg0 : 0 < cg lo hi := by unfold cg; positivity
  have e1 := (Bk_tendsto (hi := hi) hβ hαβ 0).eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
  have e2 := ((Bk_tendsto (hi := hi) hβ hαβ 4).const_mul (16 * 1024 * (Real.pi / 2))).eventually
    (gt_mem_nhds (show 16 * 1024 * (Real.pi / 2) * 0 < cg lo hi by simpa using cg0))
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨k0, fun k hkk L _ hL hk f t ht hN => ?_⟩
  obtain ⟨hB, hC⟩ := hk0 k hkk
  rw [pow_zero, one_mul] at hB
  have ht0 := ht.1
  have h4 : 4 ∣ L := ⟨k, hk⟩
  set σ := seq t with hσdef
  have hσlo : ∀ i, lo ≤ σ i := fun i => by rcases hN i with h | h <;> linarith [h.1]
  have hσhi : ∀ i, σ i ≤ hi := fun i => by rcases hN i with h | h <;> linarith [h.2.1]
  have hσ : ∀ i, 0 < σ i := fun i => hlo.trans_le (hσlo i)
  -- the largest difference
  obtain ⟨m0, hm0, hmax⟩ := Finset.exists_max_image (range (L - 1)) (fun m => |Real.log (σ (m + 2)) - Real.log (σ m)|)
    ⟨0, mem_range.2 (by omega)⟩
  set K := |Real.log (σ (m0 + 2)) - Real.log (σ m0)| with hKdef
  have hm0' : m0 + 2 ≤ L := by have := mem_range.1 hm0; omega
  have hK : ∀ m, m + 2 ≤ L → |Real.log (σ (m + 2)) - Real.log (σ m)| ≤ K := fun m hm => hmax m (mem_range.2 (by omega))
  have hK0 : 0 ≤ K := abs_nonneg _
  rcases hK0.eq_or_lt with h0 | hKpos
  · intro m hm
    have h1 := hK m hm
    rw [← h0] at h1
    have h2 := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))
    exact Real.log_injOn_pos (hσ _) (hσ _) h2
  exfalso
  have k1 : 1 ≤ k := by omega
  have L0 : 0 < (L : ℝ) := by have := NeZero.pos L; exact_mod_cast this
  -- the integrals
  have hFi : ∀ i ∈ range L, IntegrableOn (Fr (alt L (σ i) (σ (i + 1)))) (Set.Ioi 0) := fun i _ =>
    (Fr_int hL h4 _ (alt_nonneg (hσ _).le (hσ _).le)).1
  have hFt := (Fr_int hL h4 t ht0).1
  have hmin := min_int hL hk f t ht
  set X := Bk β α hi k * (32 * k ^ 2 * K) ^ 2 with hX
  set H : ℝ → ℝ := fun w => (Set.Icc (1 : ℝ) 2).indicator (fun _ => -(L * (cg lo hi * K ^ 2))) w + 16 * L * X * (1 + w ^ 2)⁻¹ with hH
  have hind : IntegrableOn ((Set.Icc (1 : ℝ) 2).indicator (fun _ => -(L * (cg lo hi * K ^ 2)))) (Set.Ioi 0) := by
    refine Integrable.integrableOn ?_
    rw [integrable_indicator_iff measurableSet_Icc]
    exact (continuous_const.continuousOn).integrableOn_compact isCompact_Icc
  have hinv : IntegrableOn (fun w : ℝ => 16 * L * X * (1 + w ^ 2)⁻¹) (Set.Ioi 0) :=
    (integrable_inv_one_add_sq.integrableOn).const_mul _
  have hle : ∫ w in Set.Ioi (0 : ℝ), (L * Fr t w - ∑ i ∈ range L, Fr (alt L (σ i) (σ (i + 1))) w) ≤ ∫ w in Set.Ioi (0 : ℝ), H w := by
    refine setIntegral_mono_on ((hFt.const_mul _).sub (integrable_finsetSum _ hFi)) (hind.add hinv) measurableSet_Ioi fun w hw => ?_
    have hw : 0 < w := hw
    by_cases hI : w ∈ Set.Icc (1 : ℝ) 2
    · have hG := gain hlo (hσlo m0) (hσhi m0) (hσlo (m0 + 1)) (hσhi (m0 + 1)) (hσlo (m0 + 2)) (hσhi (m0 + 2)) hI.1 hI.2
      set g := 1 - cg lo hi * (Real.log (σ (m0 + 2)) - Real.log (σ m0)) ^ 2 with hg
      have hgK : g = 1 - cg lo hi * K ^ 2 := by rw [hg, hKdef, sq_abs]
      have hg1 : g ≤ 1 := by rw [hgK]; have : 0 ≤ cg lo hi * K ^ 2 := by positivity
                             linarith
      have hg0 : 0 < g := by
        have d1 : 0 < (G w (σ (m0 + 1)) (σ (m0 + 2)) * G w (σ m0) (σ (m0 + 1))).det := by
          rw [det_mul, det_G, det_G, neg_mul_neg]
          exact mul_pos (mul_pos (hσ _) (hσ _)) (mul_pos (hσ _) (hσ _))
        have s0 : 0 ≤ l1 w (σ m0) (σ (m0 + 1)) * l1 w (σ (m0 + 1)) (σ (m0 + 2)) * g := by
          have := hG 1 0
          simp only [mul_one, mul_zero, add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
          exact le_trans (by positivity) this
        have d2 := d1.trans_le (det_le_of_Bd hG s0)
        exact (pos_iff_pos_of_mul_pos d2).1 (mul_pos (l1_pos hw _ _) (l1_pos hw _ _))
      have hBd := Bd_Q2' hw σ m0 (L - (m0 + 2)) hG hg0.le
      rw [show m0 + 2 + (L - (m0 + 2)) = L by omega] at hBd
      have hp := pointwise hlo hα hhi hβ hL hk t ht0 hN hσ hB.le hw hK0 hK hg0 hg1 hBd
      have hlog : Real.log g ≤ -(cg lo hi * K ^ 2) := by
        have := Real.log_le_sub_one_of_pos hg0
        rw [hgK] at this ⊢; linarith
      have := mul_le_mul_of_nonneg_left hlog L0.le
      simp only [hH, Set.indicator_of_mem hI]
      rw [← hσdef, ← hX] at hp
      linarith
    · have hp := pointwise hlo hα hhi hβ hL hk t ht0 hN hσ hB.le hw hK0 hK one_pos le_rfl (by simpa using Bd_Q hw (seq t) L)
      simp only [hH, Set.indicator_of_notMem hI]
      rw [← hσdef, ← hX, Real.log_one, mul_zero] at hp
      exact hp
  have hHint : ∫ w in Set.Ioi (0 : ℝ), H w = -(L * (cg lo hi * K ^ 2)) + 16 * L * X * (Real.pi / 2) := by
    rw [hH, integral_add hind hinv, integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    congr 1
    have hsub : Set.Ioi (0 : ℝ) ∩ Set.Icc 1 2 = Set.Icc 1 2 :=
      Set.inter_eq_right.2 fun w hw => Set.mem_Ioi.2 (lt_of_lt_of_le one_pos hw.1)
    rw [setIntegral_indicator measurableSet_Icc, hsub, setIntegral_const]
    simp
    norm_num
  rw [hHint, integral_sub (hFt.const_mul _) (integrable_finsetSum _ hFi), integral_const_mul, integral_finsetSum _ hFi] at hle
  have h5 : 0 ≤ -(L * (cg lo hi * K ^ 2)) + 16 * L * X * (Real.pi / 2) := by
    rw [← hσdef] at hmin
    linarith
  have h6 : -(L * (cg lo hi * K ^ 2)) + 16 * L * X * (Real.pi / 2) =
      L * K ^ 2 * (16 * 1024 * (Real.pi / 2) * ((k : ℝ) ^ 4 * Bk β α hi k) - cg lo hi) := by rw [hX]; ring
  rw [h6] at h5
  have h7 : 0 < L * K ^ 2 := by positivity
  have := nonneg_of_mul_nonneg_right h5 h7
  linarith

end

section
open Matrix Finset MeasureTheory Filter Topology

theorem chain_symm (f : ℝ → ℝ) (x y : ℝ) : chainEnergy f x y = chainEnergy f y x := by
  unfold chainEnergy
  rw [add_comm (f x), show (fun θ : ℝ => √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) = fun θ => √(y ^ 2 + x ^ 2 + 2 * y * x * Real.cos θ) from
    funext fun θ => by congr 1; ring]

theorem chain_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (fun p : ℝ × ℝ => chainEnergy f p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  unfold chainEnergy
  refine ContinuousOn.add (Continuous.continuousOn ?_) (ContinuousOn.div_const (ContinuousOn.add ?_ ?_) _)
  · refine continuous_const.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by unfold Function.uncurry; fun_prop) _ _
  · exact hf.comp continuous_fst.continuousOn fun p hp => hp.1
  · exact hf.comp continuous_snd.continuousOn fun p hp => hp.2

/-- Coercivity. -/
theorem chain_coercive {f : ℝ → ℝ} (hf : Admissible f) : ∃ B : ℝ, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y - B ≤ chainEnergy f x y := by
  obtain ⟨hc, C, hC, hev⟩ := hf
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨m, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max T 0)).bddBelow_image (hc.mono Set.Icc_subset_Ici_self)
  have hf4 : ∀ x, 0 ≤ x → 4 * x - (4 * max T 0 + |m|) ≤ f x := by
    intro x hx
    rcases le_total x (max T 0) with h | h
    · have := hm (Set.mem_image_of_mem f (show x ∈ Set.Icc 0 (max T 0) from ⟨hx, h⟩))
      linarith [neg_abs_le m]
    · have h1 := hT x ((le_max_left _ _).trans h)
      have h2 : 4 * x ≤ C * x := mul_le_mul_of_nonneg_right hC.le hx
      have : 0 ≤ max T 0 := le_max_right _ _
      linarith [abs_nonneg m]
  refine ⟨4 * max T 0 + |m|, fun x y hx hy => ?_⟩
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (x + y) := by
    refine intervalIntegral.integral_mono_on (by positivity) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const fun θ _ => ?_
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hx hy) (sub_nonneg.2 (Real.cos_le_one θ))]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have h2 := hf4 x hx
  have h3 := hf4 y hy
  have hp := Real.pi_pos
  have h4 : 1 / (2 * Real.pi) * (∫ θ in (0 : ℝ)..(2 * Real.pi), √(x ^ 2 + y ^ 2 + 2 * x * y * Real.cos θ)) ≤ x + y := by
    calc _ ≤ 1 / (2 * Real.pi) * (2 * Real.pi * (x + y)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = x + y := by field_simp
  unfold chainEnergy
  linarith

section
variable {f : ℝ → ℝ} {x₀ y₀ : ℝ}

theorem chain_ge (hm : IsChainMinimiser f x₀ y₀) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : chainEnergy f x₀ y₀ ≤ chainEnergy f x y := by
  rcases le_total y x with h | h
  · exact hm.2.2 x y hy h
  · rw [chain_symm f x y]; exact hm.2.2 y x hx h

theorem chain_eq (hm : IsChainMinimiser f x₀ y₀) (hu : ∀ x y : ℝ, IsChainMinimiser f x y → x = x₀ ∧ y = y₀)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : chainEnergy f x y ≤ chainEnergy f x₀ y₀) :
    (x = x₀ ∧ y = y₀) ∨ (y = x₀ ∧ x = y₀) := by
  rcases le_total y x with h' | h'
  · exact Or.inl (hu x y ⟨hy, h', fun a b hb hab => h.trans (hm.2.2 a b hb hab)⟩)
  · rw [chain_symm f x y] at h
    exact Or.inr (hu y x ⟨hx, h', fun a b hb hab => h.trans (hm.2.2 a b hb hab)⟩)

/-- Almost minimal pairs are close to the minimiser. -/
theorem chain_close (hf : Admissible f) (hm : IsChainMinimiser f x₀ y₀)
    (hu : ∀ x y : ℝ, IsChainMinimiser f x y → x = x₀ ∧ y = y₀) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → chainEnergy f x y < chainEnergy f x₀ y₀ + δ →
      (|x - x₀| < η ∧ |y - y₀| < η) ∨ (|y - x₀| < η ∧ |x - y₀| < η) := by
  obtain ⟨B, hB⟩ := chain_coercive hf
  set e₀ := chainEnergy f x₀ y₀ with he
  set R := e₀ + 1 + B with hR
  set T : Set (ℝ × ℝ) := (Set.Icc 0 R ×ˢ Set.Icc 0 R) ∩
    ({p | η ≤ |p.1 - x₀| ∨ η ≤ |p.2 - y₀|} ∩ {p | η ≤ |p.2 - x₀| ∨ η ≤ |p.1 - y₀|}) with hT
  have hTc : IsCompact T := by
    have c1 : ∀ c : ℝ, IsClosed {p : ℝ × ℝ | η ≤ |p.1 - c|} := fun c => isClosed_le continuous_const (by fun_prop)
    have c2 : ∀ c : ℝ, IsClosed {p : ℝ × ℝ | η ≤ |p.2 - c|} := fun c => isClosed_le continuous_const (by fun_prop)
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (((c1 x₀).union (c2 y₀)).inter ((c2 x₀).union (c1 y₀)))
  have hmem : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → chainEnergy f x y < e₀ + 1 →
      ¬ ((|x - x₀| < η ∧ |y - y₀| < η) ∨ (|y - x₀| < η ∧ |x - y₀| < η)) → (x, y) ∈ T := by
    intro x y hx hy h hn
    have := hB x y hx hy
    push Not at hn
    refine ⟨⟨⟨hx, by simp only; linarith⟩, ⟨hy, by simp only; linarith⟩⟩, ?_, ?_⟩
    · by_cases h1 : |x - x₀| < η
      · exact Or.inr (hn.1 h1)
      · exact Or.inl (not_lt.1 h1)
    · by_cases h1 : |y - x₀| < η
      · exact Or.inr (hn.2 h1)
      · exact Or.inl (not_lt.1 h1)
  rcases T.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun x y hx hy h => ?_⟩
    by_contra hn
    have := hmem x y hx hy h hn
    rw [h0] at this; exact this
  · obtain ⟨p, hp, hmin⟩ := hTc.exists_isMinOn hne ((chain_cont hf.1).mono fun p hp => ⟨hp.1.1.1, hp.1.2.1⟩)
    have hlt : e₀ < chainEnergy f p.1 p.2 := by
      by_contra hn
      rcases chain_eq hm hu hp.1.1.1 hp.1.2.1 (not_lt.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hp.2.1 with h | h
        · rw [h1, sub_self, abs_zero] at h; linarith
        · rw [h2, sub_self, abs_zero] at h; linarith
      · rcases hp.2.2 with h | h
        · rw [h1, sub_self, abs_zero] at h; linarith
        · rw [h2, sub_self, abs_zero] at h; linarith
    refine ⟨min 1 (chainEnergy f p.1 p.2 - e₀), lt_min one_pos (sub_pos.2 hlt), fun x y hx hy h => ?_⟩
    by_contra hn
    have h1 := hmem x y hx hy (h.trans_le (by linarith [min_le_left 1 (chainEnergy f p.1 p.2 - e₀)])) hn
    have h2 : chainEnergy f p.1 p.2 ≤ chainEnergy f x y := hmin h1
    linarith [min_le_right 1 (chainEnergy f p.1 p.2 - e₀)]

/-- The excess of every pair is at most the finite size correction of the alternating ring. -/
theorem excess {L k : ℕ} [NeZero L] (hL : 4 ≤ L) (hk : L = 4 * k) (hm : IsChainMinimiser f x₀ y₀) {t : ZMod L → ℝ}
    (ht : IsRingMinimiser f t) {i : ℕ} (hi : i < L) :
    chainEnergy f (seq t i) (seq t (i + 1)) ≤ chainEnergy f x₀ y₀ -
      4 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), Real.log (1 - q w x₀ y₀ ^ (2 * k)) := by
  have hy0 := hm.1
  have hx0 : 0 ≤ x₀ := hy0.trans hm.2.1
  have sn : ∀ i, 0 ≤ seq t i := fun i => ht.1 _
  have h1 := sum_chain_le hL ⟨k, hk⟩ f t ht.1
  have h2 := ht.2 _ (alt_nonneg (L := L) hx0 hy0)
  rw [ringEnergy_alt hL hk f hx0 hy0] at h2
  have h3 : chainEnergy f (seq t i) (seq t (i + 1)) - chainEnergy f x₀ y₀ ≤
      ∑ i ∈ range L, (chainEnergy f (seq t i) (seq t (i + 1)) - chainEnergy f x₀ y₀) :=
    single_le_sum (f := fun i => chainEnergy f (seq t i) (seq t (i + 1)) - chainEnergy f x₀ y₀)
      (fun j _ => sub_nonneg.2 (chain_ge hm (sn _) (sn _))) (mem_range.2 hi)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at h3
  linarith

theorem correction_tendsto (hy : 0 < y₀) (hxy : y₀ < x₀) :
    Tendsto (fun k : ℕ => -(4 / Real.pi * ∫ w in Set.Ioi (0 : ℝ), Real.log (1 - q w x₀ y₀ ^ (2 * k)))) atTop (𝓝 0) := by
  have hx : 0 < x₀ := hy.trans hxy
  have hB := Bk_tendsto (hi := x₀) hy hxy 0
  simp only [pow_zero, one_mul] at hB
  have hu : Tendsto (fun k : ℕ => 4 / Real.pi * (2 * Bk y₀ x₀ x₀ k * (Real.pi / 2))) atTop (𝓝 0) := by
    have := ((hB.const_mul 2).mul_const (Real.pi / 2)).const_mul (4 / Real.pi)
    simpa using this
  have hN : Near y₀ y₀ x₀ x₀ (fun n => if Even n then x₀ else y₀) := by
    intro i
    by_cases h : Even i
    · right; simp [h, Nat.even_add_one]
    · left; simp [h, Nat.even_add_one]
  refine squeeze_zero' (Eventually.of_forall fun k => ?_) ?_ hu
  · rw [neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (by have := Real.pi_pos; positivity) (setIntegral_nonpos measurableSet_Ioi fun w hw => ?_)
    have q0 := q_nonneg (show 0 < w from hw) hx.le hy.le
    refine Real.log_nonpos (sub_nonneg.2 (pow_le_one₀ q0 (q_lt_one (show 0 < w from hw)).le)) (by linarith [pow_nonneg q0 (2 * k)])
  · filter_upwards [hB.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)), eventually_ge_atTop 1] with k hk h1
    rw [← mul_neg, ← integral_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by have := Real.pi_pos; positivity)
    have hint : ∫ w in Set.Ioi (0 : ℝ), 2 * Bk y₀ x₀ x₀ k * (1 + w ^ 2)⁻¹ = 2 * Bk y₀ x₀ x₀ k * (Real.pi / 2) := by
      rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    rw [← hint]
    have : NeZero (4 * k) := ⟨by omega⟩
    refine setIntegral_mono_on (alt_int (L := 4 * k) (by omega) rfl hx.le hy.le).neg
      ((integrable_inv_one_add_sq.integrableOn).const_mul _) measurableSet_Ioi fun w hw => ?_
    have hw : 0 < w := hw
    have h2 := (q_pow_le hy hx hN hw h1 0).2
    simp only [Even.zero, if_true, zero_add, Nat.not_even_one, if_false] at h2
    set r := q w x₀ y₀ ^ (2 * k) with hr
    have r0 : 0 ≤ r := pow_nonneg (q_nonneg hw hx.le hy.le) _
    have Bk0 : 0 < Bk y₀ x₀ x₀ k := by unfold Bk; positivity
    have r1 : r ≤ 1 / 2 := by
      have : (1 + w ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg w])
      have := mul_le_mul_of_nonneg_left this Bk0.le
      linarith
    have h3 : -Real.log (1 - r) ≤ 2 * r := by
      rw [← Real.log_inv]
      refine (Real.log_le_sub_one_of_pos (by apply inv_pos.2; linarith)).trans ?_
      have : (1 - r)⁻¹ - 1 = r / (1 - r) := by have : 1 - r ≠ 0 := by linarith
                                               field_simp; ring
      rw [this, div_le_iff₀ (by linarith)]
      nlinarith
    calc -Real.log (1 - r) ≤ 2 * r := h3
      _ ≤ 2 * (Bk y₀ x₀ x₀ k * (1 + w ^ 2)⁻¹) := by linarith
      _ = _ := by ring
end

/-- Period two along the sequence is period two. -/
theorem period_of_seq {L : ℕ} [NeZero L] (h2 : 2 ∣ L) {t : ZMod L → ℝ} (h : ∀ m, m + 2 ≤ L → seq t (m + 2) = seq t m) (j : ZMod L) :
    t (j + 2) = t j := by
  have hs : ∀ n, 2 * n ≤ L → seq t (2 * n) = seq t 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro hn; rw [show 2 * (n + 1) = 2 * n + 2 by ring, h _ (by omega), ih (by omega)]
  have hs1 : ∀ n, 2 * n + 1 ≤ L → seq t (2 * n + 1) = seq t 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro hn; rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, h _ (by omega), ih (by omega)]
  have e : t = alt L (seq t 1) (seq t 0) := by
    funext i
    have h1 : t i = seq t (i.val + 1) := by rw [seq_succ, ZMod.natCast_zmod_val]
    have hlt := ZMod.val_lt i
    rw [h1, alt]
    by_cases hi : Even i.val
    · obtain ⟨n, hn⟩ := even_iff_two_dvd.1 hi
      rw [if_pos hi, hn]; exact hs1 n (by omega)
    · rw [if_neg hi]
      rw [Nat.not_even_iff] at hi
      rw [show i.val + 1 = 2 * ((i.val + 1) / 2) by omega]; exact hs _ (by omega)
  have hj : ((j.val : ℕ) : ZMod L) = j := ZMod.natCast_zmod_val j
  have hj2 : ((j.val + 2 : ℕ) : ZMod L) = j + 2 := by push_cast; rw [hj]
  rw [e, ← hj2, alt_natCast h2]
  conv_rhs => rw [← hj, alt_natCast h2]
  simp [Nat.even_add]

theorem main_proof :
    ∀ f : ℝ → ℝ, Admissible f →
      ∀ x₀ y₀ : ℝ, IsChainMinimiser f x₀ y₀ → (∀ x y : ℝ, IsChainMinimiser f x y → x = x₀ ∧ y = y₀) → y₀ < x₀ →
        ∃ Lc : ℕ, ∀ (L : ℕ) [NeZero L], 4 ≤ L → Lc ≤ L → 4 ∣ L →
          ∀ t : ZMod L → ℝ, IsRingMinimiser f t → ∀ j, t (j + 2) = t j := by
  intro f hf x₀ y₀ hm hu hxy
  have hy0 := hm.1
  have hx0 : 0 < x₀ := lt_of_le_of_lt hy0 hxy
  rcases hy0.eq_or_lt with h0 | hy
  · -- the case `y₀ = 0`
    subst h0
    refine ⟨4, fun L _ hL _ h4 t ht => ?_⟩
    obtain ⟨k, hk⟩ := h4
    have k0 : 2 * k ≠ 0 := by omega
    have sn : ∀ i, 0 ≤ seq t i := fun i => ht.1 _
    have hp : ∀ i, i < L → (seq t i = x₀ ∧ seq t (i + 1) = 0) ∨ (seq t (i + 1) = x₀ ∧ seq t i = 0) := by
      intro i hi
      have := excess hL hk hm ht hi
      simp only [q, mul_zero, zero_div, zero_pow k0, sub_zero, Real.log_one, integral_zero] at this
      exact chain_eq hm hu (sn _) (sn _) this
    refine period_of_seq ⟨2 * k, by omega⟩ fun m hmL => ?_
    rcases hp m (by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hp (m + 1) (by omega) with ⟨c, d⟩ | ⟨c, d⟩
    · rw [c] at b; exact absurd b hx0.ne'
    · rw [a]; exact c
    · rw [b]; exact d
    · rw [a] at d; exact absurd d hx0.ne'
  · -- the case `0 < y₀`
    set η := min (y₀ / 2) ((x₀ - y₀) / 4) with hη
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hη1 : η ≤ y₀ / 2 := min_le_left _ _
    have hη2 : η ≤ (x₀ - y₀) / 4 := min_le_right _ _
    obtain ⟨δ, hδ, hclose⟩ := chain_close hf hm hu hη0
    obtain ⟨k0, hk0⟩ := strict (lo := y₀ - η) (β := y₀ + η) (α := x₀ - η) (hi := x₀ + η) (by linarith) (by linarith) (by linarith)
      (by linarith)
    obtain ⟨k1, hk1⟩ := eventually_atTop.1 ((correction_tendsto hy hxy).eventually (gt_mem_nhds hδ))
    refine ⟨4 * max k0 k1, fun L _ hL hLc h4 t ht => ?_⟩
    obtain ⟨k, hk⟩ := h4
    have hkk : max k0 k1 ≤ k := by omega
    have sn : ∀ i, 0 ≤ seq t i := fun i => ht.1 _
    have hN0 : ∀ i, i < L → (y₀ - η ≤ seq t i ∧ seq t i ≤ y₀ + η ∧ x₀ - η ≤ seq t (i + 1) ∧ seq t (i + 1) ≤ x₀ + η) ∨
        (x₀ - η ≤ seq t i ∧ seq t i ≤ x₀ + η ∧ y₀ - η ≤ seq t (i + 1) ∧ seq t (i + 1) ≤ y₀ + η) := by
      intro i hi
      have h1 := excess hL hk hm ht hi
      have h2 := hk1 k ((le_max_right _ _).trans hkk)
      rcases hclose _ _ (sn i) (sn (i + 1)) (by linarith) with ⟨a, b⟩ | ⟨a, b⟩
      · right; have := abs_lt.1 a; have := abs_lt.1 b
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · left; have := abs_lt.1 a; have := abs_lt.1 b
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    have hN : Near (y₀ - η) (y₀ + η) (x₀ - η) (x₀ + η) (seq t) := by
      intro i
      have hper : ∀ n, seq t (n + L * (i / L)) = seq t n := by
        intro n; simp [seq]
      have h1 := hN0 (i % L) (Nat.mod_lt _ (NeZero.pos L))
      rw [← hper (i % L), ← hper (i % L + 1), Nat.mod_add_div, show i % L + 1 + L * (i / L) = i % L + L * (i / L) + 1 by ring,
        Nat.mod_add_div] at h1
      exact h1
    exact period_of_seq ⟨2 * k, by omega⟩ (hk0 k ((le_max_left _ _).trans hkk) L hL hk f t ht hN)

end

/-! ### The merged statement: sites in `Fin L`, eigenvalues as roots of the characteristic polynomial -/

theorem next_eq {n : ℕ} (hn : 3 ≤ n) (j : Fin (n + 1)) : OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.next j = j + 1 := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n + 1 by omega)]
  rfl

theorem huckel_eq {n : ℕ} (hn : 3 ≤ n) (t : Fin (n + 1) → ℝ) : OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.huckel t = RF t := by
  ext i k
  have e2 := fin_e3 hn i i
  show (if k = OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.next i then t i else if i = OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.next k then t k else 0) =
    (if k = i + 1 then t i else 0) + (if i = k + 1 then t k else 0)
  rw [next_eq hn, next_eq hn]
  by_cases h : k = i + 1
  · subst h
    rw [if_pos rfl, if_pos rfl, if_neg (by rw [e2]; omega), add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem energy_eq {n : ℕ} (hn : 3 ≤ n) (f : ℝ → ℝ) (t : Fin (n + 1) → ℝ) :
    OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.energy f t = ringEnergy (L := n + 1) f t := by
  have h : ((RF t).charpoly.roots.map fun x => |x|).sum =
      ∑ i, |(ringMatrix_isHermitian (L := n + 1) (by omega) t).eigenvalues i| := by
    have := (ringMatrix_isHermitian (L := n + 1) (by omega) t).roots_charpoly_eq_eigenvalues
    refine (congrArg (fun s : Multiset ℝ => (s.map fun x => |x|).sum) this).trans ?_
    rw [Multiset.map_map]; rfl
  unfold OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.energy
  rw [huckel_eq hn, h]; rfl

end Ann

theorem OMA.solution : type_of% @OMA.S_huckel_large_4k_annulenes_bond_alternation_stable.main := by
  rintro f ⟨hc, C, T, hC, hT⟩ ⟨x₀, y₀, h0, hlt, hmin, hu⟩
  obtain ⟨Lc, h⟩ := Ann.main_proof f ⟨hc, C, hC, Filter.eventually_atTop.2 ⟨T, hT⟩⟩ x₀ y₀ ⟨h0, hlt.le, hmin⟩
    (fun x y h => hu x y h.1 h.2.1 (h.2.2 x₀ y₀ h0 hlt.le)) hlt
  refine ⟨Lc, fun L hL h4 hd t ht hm j => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  have hn : 3 ≤ n := by omega
  have key := h (n + 1) h4 hL (Nat.dvd_of_mod_eq_zero hd) t ⟨ht, fun s hs =>
    (Ann.energy_eq hn f t).symm.le.trans ((hm s hs).trans (Ann.energy_eq hn f s).le)⟩ j
  rw [Ann.next_eq hn, Ann.next_eq hn, add_assoc]
  exact (congrArg (fun z : ZMod (n + 1) => t ((show ZMod (n + 1) from j) + z)) one_add_one_eq_two).trans key
