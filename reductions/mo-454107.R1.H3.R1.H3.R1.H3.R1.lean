import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Dual Atomic Separation and Discretization Reduction of mo-454107.R1.H3.R1.H3.R1.H3

We reduce the existence of uniformly (k+1)^4-bounded finite-degree approximate 2D Cohn-Elkies
Laguerre polynomials (OMA.R_mo_454107_R1_H3_R1_H3_R1.H3) to three decoupled components:
- H1: Uniform decay u * |L_k(u) exp(-u/2)| <= C (k+1)^2 and Lipschitz continuity
      |L_k(u) exp(-u/2) - L_k(v) exp(-v/2)| <= C (k+1)^2 |u - v| on [0, infinity).
- H2: Finite-dimensional Hahn-Banach separation for weighted l1-bounded approximate
      feasibility of linear inequalities.
- H3: The dual quantitative spectral-gap inequality on finite atomic measures against
      Laguerre-Gaussian modes (free of epsilon and truncation degree N).
-/

namespace OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1

open Real

private noncomputable def laguerre (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private noncomputable def phi (k : ℕ) (u : ℝ) : ℝ :=
  laguerre k u * Real.exp (-(u / 2))

private lemma sq_le_pow_four (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ 4 := by
  have hx : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hsq : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

private lemma grid_approx {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 0 < K)
    {u : ℝ} (hu1 : a ≤ u) (hu2 : u ≤ b) :
    ∃ i : Fin (K + 1), |u - (a + ((i : ℕ) : ℝ) * ((b - a) / (K : ℝ)))| ≤ (b - a) / (K : ℝ) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  let t : ℝ := (u - a) * (K : ℝ) / (b - a)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hu1) hKpos.le) hba.le
  have htK : t ≤ (K : ℝ) := by
    dsimp [t]
    rw [div_le_iff₀ hba]
    have hle : u - a ≤ b - a := sub_le_sub_right hu2 a
    nlinarith
  let n : ℕ := ⌊t⌋₊
  have hn_le_K : n ≤ K := Nat.floor_le_of_le htK
  have hn_lt : n < K + 1 := Nat.lt_succ_of_le hn_le_K
  refine ⟨⟨n, hn_lt⟩, ?_⟩
  have hn_le_t : (n : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt_n1 : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hdiff : u - (a + (n : ℝ) * ((b - a) / (K : ℝ))) = (t - (n : ℝ)) * ((b - a) / (K : ℝ)) := by
    dsimp [t]
    field_simp [hba.ne', hKpos.ne']
    ring
  rw [hdiff, abs_mul]
  have hstep_pos : 0 < (b - a) / (K : ℝ) := div_pos hba hKpos
  rw [abs_of_nonneg (sub_nonneg.mpr hn_le_t), abs_of_pos hstep_pos]
  have htn1 : t - (n : ℝ) ≤ 1 := by linarith
  calc
    (t - (n : ℝ)) * ((b - a) / (K : ℝ)) ≤ 1 * ((b - a) / (K : ℝ)) := by gcongr
    _ = (b - a) / (K : ℝ) := one_mul _

/-- H1: Uniform decay and Lipschitz bounds for Laguerre-Gaussian functions on [0, infinity). -/
def H1 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ),
    (∀ u : ℝ, 0 ≤ u → u * |L k u * Real.exp (-(u / 2))| ≤ C * ((k : ℝ) + 1) ^ 2) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      |L k u * Real.exp (-(u / 2)) - L k v * Real.exp (-(v / 2))| ≤
        C * ((k : ℝ) + 1) ^ 2 * |u - v|)

/-- H2: Finite-dimensional Hahn-Banach separation for weighted l1-bounded feasibility. -/
def H2 : Prop :=
  ∀ (m n : ℕ) (a : ℕ → Fin m → ℝ) (b : ℕ → Fin n → ℝ) (w : ℕ → ℝ) (B δ : ℝ),
    (∀ k : ℕ, 0 < w k) →
    0 < B →
    0 < δ →
    (∀ (α : Fin m → ℝ) (β : Fin n → ℝ) (lam0 lam1 M : ℝ),
      (∀ i : Fin m, 0 ≤ α i) →
      (∀ j : Fin n, 0 ≤ β j) →
      (∀ k : ℕ,
        |lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin m, α i * a k i) -
          (∑ j : Fin n, β j * b k j)| ≤ M * w k) →
      lam0 + lam1 ≤ B * M) →
    ∃ (N : ℕ) (c : ℕ → ℝ),
      (∀ k : ℕ, N < k → c k = 0) ∧
      (∑ k ∈ Finset.range (N + 1), w k * |c k|) ≤ B ∧
      |(∑ k ∈ Finset.range (N + 1), c k) - 1| ≤ δ ∧
      |(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k) - 1| ≤ δ ∧
      (∀ i : Fin m, (∑ k ∈ Finset.range (N + 1), c k * a k i) ≤ δ) ∧
      (∀ j : Fin n, (∑ k ∈ Finset.range (N + 1), c k * b k j) ≤ δ)

/-- H3: Dual quantitative spectral-gap inequality for finite atomic measures against Laguerre modes. -/
def H3 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ B : ℝ, 0 < B ∧
    ∀ (m n : ℕ) (x : Fin m → ℝ) (α : Fin m → ℝ)
      (y : Fin n → ℝ) (β : Fin n → ℝ) (lam0 lam1 M : ℝ),
      (∀ i : Fin m, 4 * Real.pi / Real.sqrt 3 ≤ x i) →
      (∀ i : Fin m, 0 ≤ α i) →
      (∀ j : Fin n, 0 ≤ y j) →
      (∀ j : Fin n, 0 ≤ β j) →
      (∀ k : ℕ,
        |lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin m, α i * (L k (x i) * Real.exp (-(x i / 2)))) +
          (-1 : ℝ) ^ k * (∑ j : Fin n, β j * (L k (y j) * Real.exp (-(y j / 2))))| ≤
        M * ((k : ℝ) + 1) ^ 4) →
      lam0 + lam1 ≤ B * M

theorem main : H1 → H2 → H3 → OMA.R_mo_454107_R1_H3_R1_H3_R1.H3 := by
  intro hH1 hH2 hH3
  obtain ⟨C, hC_pos, hC⟩ := hH1
  obtain ⟨B, hB_pos, hB⟩ := hH3
  have hdecay : ∀ (k : ℕ) (u : ℝ), 0 ≤ u → u * |phi k u| ≤ C * ((k : ℝ) + 1) ^ 2 := by
    intro k u hu
    simpa [phi, laguerre] using (hC k).1 u hu
  have hlip : ∀ (k : ℕ) (u v : ℝ), 0 ≤ u → 0 ≤ v →
      |phi k u - phi k v| ≤ C * ((k : ℝ) + 1) ^ 2 * |u - v| := by
    intro k u v hu hv
    simpa [phi, laguerre] using (hC k).2 u v hu hv
  refine ⟨2 * B, by positivity, fun ε hε => ?_⟩
  let u1 : ℝ := 4 * Real.pi / Real.sqrt 3
  have hu1_pos : 0 < u1 := by
    dsimp [u1]
    positivity
  let R : ℝ := max (u1 + 1) (2 * C * B / ε + 1)
  have hu1_lt_R : u1 < R := by
    have h1 : u1 + 1 ≤ R := le_max_left _ _
    linarith
  have hR_pos : 0 < R := lt_trans hu1_pos hu1_lt_R
  have htail_R : 2 * C * B / R ≤ ε := by
    have h2 : 2 * C * B / ε + 1 ≤ R := le_max_right _ _
    have hR_ge : 2 * C * B / ε ≤ R := by linarith
    rw [div_le_iff₀ hR_pos]
    have hmul := (div_le_iff₀ hε).mp hR_ge
    linarith
  let h : ℝ := ε / (4 * C * B + 1)
  have hh_pos : 0 < h := by
    dsimp [h]
    positivity
  have hlip_h : 2 * C * B * h ≤ ε / 2 := by
    dsimp [h]
    have hden : 0 < 4 * C * B + 1 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]
    nlinarith
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (max 1 (R / h))
  have hK_pos : 0 < K := by
    have h1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK_gt
    exact_mod_cast (lt_trans zero_lt_one h1)
  have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have hRK_le : R / (K : ℝ) ≤ h := by
    have h2 : R / h < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_gt
    rw [div_le_iff₀ hK_real_pos]
    have hmul := (div_lt_iff₀ hh_pos).mp h2
    linarith
  have hRu1K_le : (R - u1) / (K : ℝ) ≤ h := by
    have hle : R - u1 ≤ R := by linarith
    calc
      (R - u1) / (K : ℝ) ≤ R / (K : ℝ) := by gcongr
      _ ≤ h := hRK_le
  let x : Fin (K + 1) → ℝ := fun i => u1 + ((i : ℕ) : ℝ) * ((R - u1) / (K : ℝ))
  let y : Fin (K + 1) → ℝ := fun j => ((j : ℕ) : ℝ) * (R / (K : ℝ))
  have hx_ge : ∀ i : Fin (K + 1), u1 ≤ x i := by
    intro i
    dsimp [x]
    have h1 : 0 ≤ ((i : ℕ) : ℝ) * ((R - u1) / (K : ℝ)) := by
      have : 0 ≤ R - u1 := by linarith
      positivity
    linarith
  have hy_ge : ∀ j : Fin (K + 1), 0 ≤ y j := by
    intro j
    dsimp [y]
    positivity
  let a : ℕ → Fin (K + 1) → ℝ := fun k i => phi k (x i)
  let b : ℕ → Fin (K + 1) → ℝ := fun k j => -((-1 : ℝ) ^ k * phi k (y j))
  let w : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ 4
  let δ : ℝ := min (ε / 4) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  have hdual_H2 : ∀ (α : Fin (K + 1) → ℝ) (β : Fin (K + 1) → ℝ) (lam0 lam1 M : ℝ),
      (∀ i : Fin (K + 1), 0 ≤ α i) →
      (∀ j : Fin (K + 1), 0 ≤ β j) →
      (∀ k : ℕ,
        |lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin (K + 1), α i * a k i) -
          (∑ j : Fin (K + 1), β j * b k j)| ≤ M * w k) →
      lam0 + lam1 ≤ B * M := by
    intro α β lam0 lam1 M hα hβ hbound
    refine hB (K + 1) (K + 1) x α y β lam0 lam1 M hx_ge hα hy_ge hβ ?_
    intro k
    have hk := hbound k
    have hrew :
        lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin (K + 1), α i * phi k (x i)) +
          (-1 : ℝ) ^ k * (∑ j : Fin (K + 1), β j * phi k (y j)) =
        lam0 + (-1 : ℝ) ^ k * lam1 -
          (∑ i : Fin (K + 1), α i * a k i) -
          (∑ j : Fin (K + 1), β j * b k j) := by
      dsimp [a, b]
      rw [Finset.mul_sum]
      have hneg : -(∑ j : Fin (K + 1), β j * -((-1 : ℝ) ^ k * phi k (y j))) =
          ∑ j : Fin (K + 1), (-1 : ℝ) ^ k * (β j * phi k (y j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      linarith
    dsimp [phi, laguerre, w] at hrew hk ⊢
    rw [hrew]
    exact hk
  obtain ⟨N, c, hc_zero, hc_norm, hc_sum0, hc_sum1, hc_primal, hc_dual⟩ :=
    hH2 (K + 1) (K + 1) a b w B δ (fun k => by dsimp [w]; positivity) hB_pos hδ_pos hdual_H2
  let s : ℝ := ∑ k ∈ Finset.range (N + 1), c k
  let t : ℝ := ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c k
  have hs_ge : (1 / 2 : ℝ) ≤ s := by
    have h1 := (abs_le.mp hc_sum0).1
    dsimp [s]
    linarith
  have hs_pos : 0 < s := by linarith
  let c' : ℕ → ℝ := fun k => c k / s
  have hc'_norm : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c' k|) ≤ 2 * B := by
    have hrew : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c' k|) =
        (∑ k ∈ Finset.range (N + 1), w k * |c k|) / s := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [c', w]
      rw [abs_div, abs_of_pos hs_pos]
      ring
    rw [hrew, div_le_iff₀ hs_pos]
    nlinarith
  have hc'_norm2 : (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * |c' k|) ≤ 2 * B := by
    calc
      (∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * |c' k|)
          ≤ ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 4 * |c' k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsq := sq_le_pow_four k
            gcongr
      _ ≤ 2 * B := hc'_norm
  have htail_eval : ∀ (sgn : ℕ → ℝ) (u : ℝ), (∀ k, |sgn k| = 1) → R ≤ u →
      |∑ k ∈ Finset.range (N + 1), sgn k * c' k * phi k u| ≤ ε := by
    intro sgn u hsgn huR
    have hu_pos : 0 < u := lt_of_lt_of_le hR_pos huR
    have hsum_le : |∑ k ∈ Finset.range (N + 1), sgn k * c' k * phi k u| ≤
        ∑ k ∈ Finset.range (N + 1), |sgn k * c' k * phi k u| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        |sgn k * c' k * phi k u| ≤ (C / R) * (((k : ℝ) + 1) ^ 2 * |c' k|) := by
      intro k _
      rw [abs_mul, abs_mul, hsgn k, one_mul]
      have hd := hdecay k u hu_pos.le
      have hphi_le : |phi k u| ≤ C * ((k : ℝ) + 1) ^ 2 / u := (le_div_iff₀' hu_pos).mpr hd
      have hdiv_le : C * ((k : ℝ) + 1) ^ 2 / u ≤ C * ((k : ℝ) + 1) ^ 2 / R := by
        gcongr
      calc
        |c' k| * |phi k u| ≤ |c' k| * (C * ((k : ℝ) + 1) ^ 2 / R) := by
          gcongr
          exact hphi_le.trans hdiv_le
        _ = (C / R) * (((k : ℝ) + 1) ^ 2 * |c' k|) := by ring
    calc
      |∑ k ∈ Finset.range (N + 1), sgn k * c' k * phi k u|
          ≤ ∑ k ∈ Finset.range (N + 1), |sgn k * c' k * phi k u| := hsum_le
      _ ≤ ∑ k ∈ Finset.range (N + 1), (C / R) * (((k : ℝ) + 1) ^ 2 * |c' k|) :=
            Finset.sum_le_sum hterm_le
      _ = (C / R) * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * |c' k| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (C / R) * (2 * B) := by gcongr
      _ = 2 * C * B / R := by ring
      _ ≤ ε := htail_R
  have hlip_eval : ∀ (sgn : ℕ → ℝ) (u v : ℝ), (∀ k, |sgn k| = 1) →
      0 ≤ u → 0 ≤ v → |u - v| ≤ h →
      |(∑ k ∈ Finset.range (N + 1), sgn k * c' k * phi k u) -
        (∑ k ∈ Finset.range (N + 1), sgn k * c' k * phi k v)| ≤ ε / 2 := by
    intro sgn u v hsgn hu hv huv
    rw [← Finset.sum_sub_distrib]
    have hsum_le : |∑ k ∈ Finset.range (N + 1), (sgn k * c' k * phi k u - sgn k * c' k * phi k v)| ≤
        ∑ k ∈ Finset.range (N + 1), |sgn k * c' k * phi k u - sgn k * c' k * phi k v| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        |sgn k * c' k * phi k u - sgn k * c' k * phi k v| ≤
          (C * h) * (((k : ℝ) + 1) ^ 2 * |c' k|) := by
      intro k _
      have hfac : sgn k * c' k * phi k u - sgn k * c' k * phi k v =
          sgn k * c' k * (phi k u - phi k v) := by ring
      rw [hfac, abs_mul, abs_mul, hsgn k, one_mul]
      have hl := hlip k u v hu hv
      calc
        |c' k| * |phi k u - phi k v|
            ≤ |c' k| * (C * ((k : ℝ) + 1) ^ 2 * |u - v|) := by gcongr
        _ ≤ |c' k| * (C * ((k : ℝ) + 1) ^ 2 * h) := by gcongr
        _ = (C * h) * (((k : ℝ) + 1) ^ 2 * |c' k|) := by ring
    calc
      |∑ k ∈ Finset.range (N + 1), (sgn k * c' k * phi k u - sgn k * c' k * phi k v)|
          ≤ ∑ k ∈ Finset.range (N + 1), |sgn k * c' k * phi k u - sgn k * c' k * phi k v| := hsum_le
      _ ≤ ∑ k ∈ Finset.range (N + 1), (C * h) * (((k : ℝ) + 1) ^ 2 * |c' k|) :=
            Finset.sum_le_sum hterm_le
      _ = (C * h) * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) ^ 2 * |c' k| :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (C * h) * (2 * B) := by gcongr
      _ = 2 * C * B * h := by ring
      _ ≤ ε / 2 := hlip_h
  refine ⟨N, c', ?_, hc'_norm, ?_, ?_, ?_, ?_⟩
  · intro k hk
    dsimp [c']
    rw [hc_zero k hk, zero_div]
  · have hsum_c' : (∑ k ∈ Finset.range (N + 1), c' k) = s / s := by
      dsimp [c', s]
      rw [← Finset.sum_div]
    rw [hsum_c', div_self hs_pos.ne']
  · have hsum_dual : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k) = t / s := by
      dsimp [c', t]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsum_dual]
    have hsub : t / s - 1 = (t - s) / s := by
      field_simp [hs_pos.ne']
    rw [hsub, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
    have htri : |t - s| ≤ |t - 1| + |s - 1| := by
      have h1 : t - s = (t - 1) - (s - 1) := by ring
      rw [h1]
      exact abs_sub _ _
    have hts : |t - s| ≤ 2 * δ := by
      dsimp [s, t] at hc_sum0 hc_sum1 ⊢
      linarith
    nlinarith
  · intro u hu
    by_cases huR : R ≤ u
    · have ht := htail_eval (fun _ => 1) u (fun _ => by norm_num) huR
      have hrew : (∑ k ∈ Finset.range (N + 1), c' k * laguerre k u * Real.exp (-(u / 2))) =
          ∑ k ∈ Finset.range (N + 1), (1 : ℝ) * c' k * phi k u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [phi]
        ring
      dsimp [laguerre] at hrew ⊢
      rw [hrew]
      exact (abs_le.mp ht).2
    · push Not at huR
      obtain ⟨i, hi⟩ := grid_approx hu1_lt_R hK_pos hu huR.le
      have hux : |u - x i| ≤ h := hi.trans hRu1K_le
      have hdiff := hlip_eval (fun _ => 1) u (x i) (fun _ => by norm_num)
        (le_trans hu1_pos.le hu) (le_trans hu1_pos.le (hx_ge i)) hux
      have hgrid : (∑ k ∈ Finset.range (N + 1), (1 : ℝ) * c' k * phi k (x i)) ≤ ε / 2 := by
        have hrew : (∑ k ∈ Finset.range (N + 1), (1 : ℝ) * c' k * phi k (x i)) =
            (∑ k ∈ Finset.range (N + 1), c k * a k i) / s := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [c', a]
          ring
        rw [hrew, div_le_iff₀ hs_pos]
        have hpi := hc_primal i
        nlinarith
      have hrew : (∑ k ∈ Finset.range (N + 1), c' k * laguerre k u * Real.exp (-(u / 2))) =
          ∑ k ∈ Finset.range (N + 1), (1 : ℝ) * c' k * phi k u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [phi]
        ring
      dsimp [laguerre] at hrew ⊢
      rw [hrew]
      have hle := (abs_le.mp hdiff).2
      linarith
  · intro u hu
    have hsgn : ∀ k : ℕ, |(-1 : ℝ) ^ k| = 1 := fun k => by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    by_cases huR : R ≤ u
    · have ht := htail_eval (fun k => (-1 : ℝ) ^ k) u hsgn huR
      have hrew : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * laguerre k u * Real.exp (-(u / 2))) =
          ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * phi k u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [phi]
        ring
      dsimp [laguerre] at hrew ⊢
      rw [hrew]
      exact (abs_le.mp ht).1
    · push Not at huR
      obtain ⟨j, hj⟩ := grid_approx hR_pos hK_pos hu huR.le
      have hsub0 : R - 0 = R := sub_zero R
      have huy : |u - y j| ≤ h := by
        dsimp [y]
        simpa [zero_add, hsub0] using hj.trans (by simpa [hsub0] using hRK_le)
      have hdiff := hlip_eval (fun k => (-1 : ℝ) ^ k) u (y j) hsgn hu (hy_ge j) huy
      have hgrid : -(ε / 2) ≤ (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * phi k (y j)) := by
        have hrew : -(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * phi k (y j)) =
            (∑ k ∈ Finset.range (N + 1), c k * b k j) / s := by
          rw [← Finset.sum_neg_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp [c', b]
          ring
        have hneg_le : -(∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * phi k (y j)) ≤ ε / 2 := by
          rw [hrew, div_le_iff₀ hs_pos]
          have hdj := hc_dual j
          nlinarith
        linarith
      have hrew : (∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * laguerre k u * Real.exp (-(u / 2))) =
          ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * c' k * phi k u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [phi]
        ring
      dsimp [laguerre] at hrew ⊢
      rw [hrew]
      have hge := (abs_le.mp hdiff).1
      linarith

end OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1
