import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

private def tube (d : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
  {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}

private lemma measurableSet_myTube (d : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet (tube d p) := measurableSet_tube d p

private def prism (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ) : Set (Space 3) :=
  (fun z : Space 3 => U z + x₀) ''
    {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}

private def cwa (d K : ℝ) (T : Finset (Direction 3 × Space 3)) : Prop :=
  ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
    ∀ T' ⊆ T, (∀ p ∈ T', tube d p ⊆ prism U x₀ a₀ a₁ a₂) →
      (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)

private noncomputable def sPerp (ω₁ ω₂ : Direction 3) : ℝ :=
  ‖(ω₂ : Space 3) - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫ • (ω₁ : Space 3)‖

private lemma dir_norm (ω : Direction 3) : ‖(ω : Space 3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp ω.2

private lemma sPerp_sq (ω₁ ω₂ : Direction 3) :
    sPerp ω₁ ω₂ ^ 2 = 1 - ⟪(ω₁ : Space 3), (ω₂ : Space 3)⟫ ^ 2 := by
  dsimp [sPerp]
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, dir_norm ω₁, dir_norm ω₂,
    real_inner_smul_right, real_inner_comm (ω₁ : Space 3) (ω₂ : Space 3)]
  ring_nf
  rw [sq_abs]
  ring

private lemma sPerp_nonneg (ω₁ ω₂ : Direction 3) : 0 ≤ sPerp ω₁ ω₂ := norm_nonneg _

private lemma sPerp_symm (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ = sPerp ω₂ ω₁ := by
  have hsq : sPerp ω₁ ω₂ ^ 2 = sPerp ω₂ ω₁ ^ 2 := by
    rw [sPerp_sq, sPerp_sq, real_inner_comm]
  nlinarith [sPerp_nonneg ω₁ ω₂, sPerp_nonneg ω₂ ω₁]

private lemma sPerp_le_norm_sub_smul (ω₁ ω₂ : Direction 3) (t : ℝ) :
    sPerp ω₁ ω₂ ≤ ‖(ω₂ : Space 3) - t • (ω₁ : Space 3)‖ := by
  have h1 : 0 ≤ ‖(ω₂ : Space 3) - t • (ω₁ : Space 3)‖ := norm_nonneg _
  have h2 : sPerp ω₁ ω₂ ^ 2 ≤ ‖(ω₂ : Space 3) - t • (ω₁ : Space 3)‖ ^ 2 := by
    rw [sPerp_sq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, dir_norm ω₁, dir_norm ω₂,
      mul_one, sq_abs, real_inner_smul_right, real_inner_comm (ω₂ : Space 3) (ω₁ : Space 3)]
    nlinarith [sq_nonneg (t - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫)]
  nlinarith [sPerp_nonneg ω₁ ω₂]

private lemma sPerp_le_one (ω₁ ω₂ : Direction 3) : sPerp ω₁ ω₂ ≤ 1 := by
  have h := sPerp_le_norm_sub_smul ω₁ ω₂ 0
  simpa [dir_norm] using h

private lemma sPerp_triangle (a b c : Direction 3) : sPerp a c ≤ sPerp a b + sPerp b c := by
  have haux : ∀ (x y z : Direction 3),
      |⟪(x : Space 3), (y : Space 3)⟫| ≤ |⟪(y : Space 3), (z : Space 3)⟫| →
      sPerp x z ≤ sPerp x y + sPerp y z := by
    intro x y z hle
    by_cases hβ : |⟪(y : Space 3), (z : Space 3)⟫| = 0
    · have hα : |⟪(x : Space 3), (y : Space 3)⟫| = 0 :=
        le_antisymm (hle.trans hβ.le) (abs_nonneg _)
      have hα0 : ⟪(x : Space 3), (y : Space 3)⟫ = 0 := abs_eq_zero.mp hα
      have hβ0 : ⟪(y : Space 3), (z : Space 3)⟫ = 0 := abs_eq_zero.mp hβ
      have h1 : sPerp x y = 1 := by
        have hsq := sPerp_sq x y
        rw [hα0] at hsq
        nlinarith [sPerp_nonneg x y]
      have h2 : sPerp y z = 1 := by
        have hsq := sPerp_sq y z
        rw [hβ0] at hsq
        nlinarith [sPerp_nonneg y z]
      linarith [sPerp_le_one x z]
    · have hβpos : 0 < |⟪(y : Space 3), (z : Space 3)⟫| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hβ)
      let t : ℝ := ⟪(x : Space 3), (y : Space 3)⟫ / ⟪(y : Space 3), (z : Space 3)⟫
      have ht_le : |t| ≤ 1 := by
        dsimp [t]
        rw [abs_div, div_le_one hβpos]
        exact hle
      have hβne : ⟪(y : Space 3), (z : Space 3)⟫ ≠ 0 := abs_ne_zero.mp hβ
      have hid : (x : Space 3) - t • (z : Space 3) =
          ((x : Space 3) - ⟪(x : Space 3), (y : Space 3)⟫ • (y : Space 3)) -
          t • ((z : Space 3) - ⟪(z : Space 3), (y : Space 3)⟫ • (y : Space 3)) := by
        have hcomm : ⟪(z : Space 3), (y : Space 3)⟫ = ⟪(y : Space 3), (z : Space 3)⟫ :=
          real_inner_comm _ _
        rw [smul_sub, smul_smul, hcomm]
        have hmul : t * ⟪(y : Space 3), (z : Space 3)⟫ = ⟪(x : Space 3), (y : Space 3)⟫ := by
          dsimp [t]; exact div_mul_cancel₀ _ hβne
        rw [hmul]
        abel
      calc sPerp x z = sPerp z x := sPerp_symm x z
        _ ≤ ‖(x : Space 3) - t • (z : Space 3)‖ := sPerp_le_norm_sub_smul z x t
        _ = ‖((x : Space 3) - ⟪(x : Space 3), (y : Space 3)⟫ • (y : Space 3)) -
              t • ((z : Space 3) - ⟪(z : Space 3), (y : Space 3)⟫ • (y : Space 3))‖ := by rw [hid]
        _ ≤ ‖(x : Space 3) - ⟪(x : Space 3), (y : Space 3)⟫ • (y : Space 3)‖ +
              ‖t • ((z : Space 3) - ⟪(z : Space 3), (y : Space 3)⟫ • (y : Space 3))‖ := norm_sub_le _ _
        _ = sPerp y x + |t| * sPerp y z := by
              rw [norm_smul, Real.norm_eq_abs]; rfl
        _ ≤ sPerp x y + 1 * sPerp y z := by
              rw [sPerp_symm y x]
              linarith [mul_le_mul_of_nonneg_right ht_le (sPerp_nonneg y z)]
        _ = sPerp x y + sPerp y z := by ring
  rcases le_total |⟪(a : Space 3), (b : Space 3)⟫| |⟪(b : Space 3), (c : Space 3)⟫| with h | h
  · exact haux a b c h
  · rw [sPerp_symm a c, add_comm, sPerp_symm a b, sPerp_symm b c]
    exact haux c b a (by simpa [real_inner_comm] using h)

private noncomputable def cubePt (N : ℕ) (f : Fin 3) (a b : Fin (N + 1)) : Space 3 :=
  WithLp.toLp 2 fun j : Fin 3 =>
    if j = f then (1 : ℝ)
    else if (j.val + 3 - f.val) % 3 = 1 then -1 + (a.val : ℝ) * (2 / (N : ℝ))
    else -1 + (b.val : ℝ) * (2 / (N : ℝ))

private lemma cubePt_face (N : ℕ) (f : Fin 3) (a b : Fin (N + 1)) :
    cubePt N f a b f = 1 := by
  simp [cubePt]

private lemma cubePt_norm_ge_one (N : ℕ) (f : Fin 3) (a b : Fin (N + 1)) :
    1 ≤ ‖cubePt N f a b‖ := by
  have h := PiLp.norm_apply_le (cubePt N f a b) f
  rw [cubePt_face] at h
  simpa using h

private lemma cubePt_norm_le_sqrt3 (N : ℕ) (hN : 0 < N) (f : Fin 3) (a b : Fin (N + 1)) :
    ‖cubePt N f a b‖ ≤ Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hcoord : ∀ j : Fin 3, ‖cubePt N f a b j‖ ^ 2 ≤ 1 := by
    intro j
    rw [Real.norm_eq_abs, sq_abs]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have ha : (a.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    have hb : (b.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp b.2
    have ha0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
    have ha_mul : (a.val : ℝ) * (2 / (N : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith
    have hb_mul : (b.val : ℝ) * (2 / (N : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hNpos]; linarith
    dsimp [cubePt]
    split_ifs
    · norm_num
    · nlinarith [mul_nonneg ha0 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le)]
    · nlinarith [mul_nonneg hb0 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le)]
  calc ∑ j : Fin 3, ‖cubePt N f a b j‖ ^ 2
      ≤ ∑ _j : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun j _ => hcoord j
    _ = 3 := by norm_num

private noncomputable def cubeDir (N : ℕ) (k : Fin 3 × Fin (N + 1) × Fin (N + 1)) : Direction 3 :=
  let q := cubePt N k.1 k.2.1 k.2.2
  ⟨‖q‖⁻¹ • q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    have hpos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N k.1 k.2.1 k.2.2)
    exact inv_mul_cancel₀ hpos.ne'⟩

private lemma exists_direction_net (θ : ℝ) (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 50) :
    ∃ (M : ℕ) (u : Fin M → Direction 3),
      (∀ ω : Direction 3, ∃ k : Fin M, sPerp ω (u k) ≤ θ) ∧
      (∀ ω : Direction 3, (Finset.univ.filter fun k : Fin M => sPerp ω (u k) ≤ 2 * θ).card ≤ 31000) := by
  classical
  let N : ℕ := Nat.ceil (4 / θ)
  have hN_ge : 4 / θ ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    exact_mod_cast this
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_lt : (N : ℝ) < 4 / θ + 1 := Nat.ceil_lt_add_one (by positivity)
  let h : ℝ := 2 / (N : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ θ / 2 := by
    dsimp [h]
    rw [div_le_iff₀ hN_posR]
    have : 4 ≤ (N : ℝ) * θ := (div_le_iff₀ hθ).mp hN_ge
    linarith
  have hh_ge : 2 * θ / 5 ≤ h := by
    dsimp [h]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hN_posR]
    have : θ * (N : ℝ) < 5 := by
      have h1 : θ * (N : ℝ) < θ * (4 / θ + 1) := mul_lt_mul_of_pos_left hN_lt hθ
      have h2 : θ * (4 / θ + 1) = 4 + θ := by field_simp [hθ.ne']
      linarith
    linarith
  let ι := Fin 3 × Fin (N + 1) × Fin (N + 1)
  have hcov_ι : ∀ ω : Direction 3, ∃ k : ι, sPerp ω (cubeDir N k) ≤ θ := by
    intro ω
    have hnorm : ‖(ω : Space 3)‖ = 1 := dir_norm ω
    have hsum1 : ((ω : Space 3) 0) ^ 2 + ((ω : Space 3) 1) ^ 2 + ((ω : Space 3) 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hnorm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    obtain ⟨f, hf_max⟩ : ∃ f : Fin 3, ∀ j : Fin 3, |(ω : Space 3) j| ≤ |(ω : Space 3) f| := by
      obtain ⟨f, _, hf⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |(ω : Space 3) j|)
        Finset.univ_nonempty
      exact ⟨f, fun j => hf j (Finset.mem_univ j)⟩
    have hf_ne : (ω : Space 3) f ≠ 0 := by
      intro h0
      have h00 : (ω : Space 3) 0 = 0 := abs_eq_zero.mp (le_antisymm ((hf_max 0).trans (by simp [h0])) (abs_nonneg _))
      have h01 : (ω : Space 3) 1 = 0 := abs_eq_zero.mp (le_antisymm ((hf_max 1).trans (by simp [h0])) (abs_nonneg _))
      have h02 : (ω : Space 3) 2 = 0 := abs_eq_zero.mp (le_antisymm ((hf_max 2).trans (by simp [h0])) (abs_nonneg _))
      rw [h00, h01, h02] at hsum1
      norm_num at hsum1
    let v : Space 3 := ((ω : Space 3) f)⁻¹ • (ω : Space 3)
    have hv_le1 : ∀ j : Fin 3, |v j| ≤ 1 := by
      intro j
      change |((ω : Space 3) f)⁻¹ * (ω : Space 3) j| ≤ 1
      rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hf_ne), mul_one]
      exact hf_max j
    have hgrid : ∀ y : ℝ, -1 ≤ y → y ≤ 1 → ∃ idx : Fin (N + 1), |y - (-1 + (idx.val : ℝ) * h)| ≤ h := by
      intro y hy1 hy2
      let m : ℕ := Nat.floor ((y + 1) / h)
      have hm_le : m ≤ N := by
        apply Nat.floor_le_of_le
        dsimp [h]
        rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      refine ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, ?_⟩
      have h1 : (m : ℝ) ≤ (y + 1) / h := Nat.floor_le (div_nonneg (by linarith) hh_pos.le)
      have h2 : (y + 1) / h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [le_div_iff₀ hh_pos] at h1
      rw [div_lt_iff₀ hh_pos] at h2
      rw [abs_le]
      constructor <;> linarith
    let j1 : Fin 3 := ⟨(f.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
    let j2 : Fin 3 := ⟨(f.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
    obtain ⟨a, ha⟩ := hgrid (v j1) (neg_le_of_abs_le (hv_le1 j1)) (le_of_abs_le (hv_le1 j1))
    obtain ⟨b, hb⟩ := hgrid (v j2) (neg_le_of_abs_le (hv_le1 j2)) (le_of_abs_le (hv_le1 j2))
    refine ⟨(f, a, b), ?_⟩
    let q := cubePt N f a b
    have hdiff_coord : ∀ j : Fin 3, |v j - q j| ≤ if j = f then 0 else h := by
      intro j
      by_cases h1 : j = f
      · subst h1
        have hvf : v j = 1 := by
          change ((ω : Space 3) j)⁻¹ * (ω : Space 3) j = 1
          exact inv_mul_cancel₀ hf_ne
        rw [hvf, cubePt_face, sub_self, abs_zero, if_pos rfl]
      · rw [if_neg h1]
        by_cases h2 : j = j1
        · subst h2
          have hq1 : q j1 = -1 + (a.val : ℝ) * h := by
            have hne : j1 ≠ f := h1
            have hmod : (j1.val + 3 - f.val) % 3 = 1 := by dsimp [j1]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_pos hmod]
          rw [hq1]; exact ha
        · have h3 : j = j2 := by
            ext; dsimp [j2]
            have h1' : j.val ≠ f.val := fun e => h1 (Fin.ext e)
            have h2' : j.val ≠ (f.val + 1) % 3 := fun e => h2 (Fin.ext e)
            omega
          subst h3
          have hq2 : q j2 = -1 + (b.val : ℝ) * h := by
            have hne : j2 ≠ f := h1
            have hmod : (j2.val + 3 - f.val) % 3 ≠ 1 := by dsimp [j2]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_neg hmod]
          rw [hq2]; exact hb
    have hvq_norm : ‖v - q‖ ≤ Real.sqrt 2 * h := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ j : Fin 3, ‖(v - q) j‖ ^ 2 ≤ 2 * h ^ 2 := by
        have h1 : ∀ j : Fin 3, ‖(v - q) j‖ ^ 2 ≤ if j = f then 0 else h ^ 2 := by
          intro j
          have hd := hdiff_coord j
          change |v j - q j| ^ 2 ≤ _
          split_ifs at hd ⊢
          · nlinarith [abs_nonneg (v j - q j)]
          · nlinarith [abs_nonneg (v j - q j)]
        calc ∑ j : Fin 3, ‖(v - q) j‖ ^ 2
            ≤ ∑ j : Fin 3, (if j = f then (0 : ℝ) else h ^ 2) := Finset.sum_le_sum fun j _ => h1 j
          _ = 2 * h ^ 2 := by fin_cases f <;> simp [Fin.sum_univ_three] <;> ring
      calc Real.sqrt (∑ j : Fin 3, ‖(v - q) j‖ ^ 2)
          ≤ Real.sqrt (2 * h ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * h := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hh_pos.le]
    have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N f a b)
    have hid : (ω : Space 3) - (((ω : Space 3) f) * ‖q‖) • (cubeDir N (f, a, b) : Space 3) =
        ((ω : Space 3) f) • (v - q) := by
      dsimp [cubeDir, v, q]
      rw [smul_smul, smul_sub, smul_smul, mul_inv_cancel₀ hf_ne, one_smul]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one]
    have hwf_le : |(ω : Space 3) f| ≤ 1 := by
      have := PiLp.norm_apply_le (ω : Space 3) f
      simpa [hnorm] using this
    calc sPerp ω (cubeDir N (f, a, b))
        = sPerp (cubeDir N (f, a, b)) ω := sPerp_symm _ _
      _ ≤ ‖(ω : Space 3) - (((ω : Space 3) f) * ‖q‖) • (cubeDir N (f, a, b) : Space 3)‖ :=
            sPerp_le_norm_sub_smul _ _ _
      _ = ‖((ω : Space 3) f) • (v - q)‖ := by rw [hid]
      _ = |(ω : Space 3) f| * ‖v - q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * (Real.sqrt 2 * h) := mul_le_mul hwf_le hvq_norm (norm_nonneg _) zero_le_one
      _ ≤ 2 * (θ / 2) := by
            have hrt2 : Real.sqrt 2 ≤ 2 := by
              rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith
      _ = θ := by ring
  have hov_ι : ∀ ω : Direction 3, (Finset.univ.filter fun k : ι => sPerp ω (cubeDir N k) ≤ 2 * θ).card ≤ 31000 := by
    intro ω
    have hface : ∀ f : Fin 3,
        ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
          fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).card ≤ 10201 := by
      intro f
      by_cases hwf : |(ω : Space 3) f| < 1 / 4
      · have hempty : ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ab _
          push Not
          let u : Direction 3 := cubeDir N (f, ab.1, ab.2)
          let q := cubePt N f ab.1 ab.2
          have hq_le : ‖q‖ ≤ Real.sqrt 3 := cubePt_norm_le_sqrt3 N hN_pos f ab.1 ab.2
          have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N f ab.1 ab.2)
          have hu_f : (u : Space 3) f = ‖q‖⁻¹ := by
            change ‖q‖⁻¹ * q f = ‖q‖⁻¹
            rw [cubePt_face, mul_one]
          have hrt3 : Real.sqrt 3 ≤ 2 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          have huf_ge : 1 / 2 ≤ (u : Space 3) f := by
            rw [hu_f, one_div, inv_le_inv₀ (by norm_num) hq_pos]
            exact hq_le.trans hrt3
          have hinner_le : |⟪(u : Space 3), (ω : Space 3)⟫| ≤ 1 := by
            have := abs_real_inner_le_norm (u : Space 3) (ω : Space 3)
            simpa [dir_norm] using this
          have hcoord_le : |(u : Space 3) f - ⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f| ≤ sPerp ω u := by
            have := PiLp.norm_apply_le ((u : Space 3) - ⟪(u : Space 3), (ω : Space 3)⟫ • (ω : Space 3)) f
            simpa [sPerp, Real.norm_eq_abs] using this
          have hprod_lt : |⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f| < 1 / 4 := by
            rw [abs_mul]
            nlinarith [abs_nonneg ((ω : Space 3) f)]
          have hdiff_gt : 1 / 4 < |(u : Space 3) f - ⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f| := by
            have h1 := le_abs_self ((u : Space 3) f - ⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f)
            have h2 := le_abs_self (⟪(u : Space 3), (ω : Space 3)⟫ * (ω : Space 3) f)
            linarith
          linarith
        rw [hempty, Finset.card_empty]
        omega
      · push Not at hwf
        have hwf_ne : (ω : Space 3) f ≠ 0 := by
          intro h0; rw [h0, abs_zero] at hwf; linarith
        let v : Space 3 := ((ω : Space 3) f)⁻¹ • (ω : Space 3)
        have hv_norm : ‖v‖ ≤ 4 := by
          dsimp [v]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, dir_norm, mul_one,
            inv_le_comm₀ (abs_pos.mpr hwf_ne) (by norm_num : (0 : ℝ) < 4)]
          linarith
        have hv_f : v f = 1 := by
          change ((ω : Space 3) f)⁻¹ * (ω : Space 3) f = 1
          exact inv_mul_cancel₀ hwf_ne
        let j1 : Fin 3 := ⟨(f.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
        let j2 : Fin 3 := ⟨(f.val + 2) % 3, Nat.mod_lt _ (by omega)⟩
        have hbound_ab : ∀ ab : Fin (N + 1) × Fin (N + 1),
            sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ →
            |(-1 + (ab.1.val : ℝ) * h) - v j1| ≤ 20 * θ ∧
            |(-1 + (ab.2.val : ℝ) * h) - v j2| ≤ 20 * θ := by
          intro ab hsp
          let u : Direction 3 := cubeDir N (f, ab.1, ab.2)
          let q := cubePt N f ab.1 ab.2
          have hq_le : ‖q‖ ≤ 2 := (cubePt_norm_le_sqrt3 N hN_pos f ab.1 ab.2).trans (by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num)
          have hq_pos : 0 < ‖q‖ := lt_of_lt_of_le one_pos (cubePt_norm_ge_one N f ab.1 ab.2)
          let lam : ℝ := ⟪(u : Space 3), (ω : Space 3)⟫
          have hdiff : ‖(u : Space 3) - lam • (ω : Space 3)‖ ≤ 2 * θ := hsp
          have hqu : ‖q‖ • (u : Space 3) = q := by
            dsimp [u, cubeDir]
            rw [smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]
          have hqv : q - v = ‖q‖ • ((u : Space 3) - lam • (ω : Space 3)) +
              (‖q‖ * lam * (ω : Space 3) f - 1) • v := by
            dsimp [v]
            rw [smul_sub, hqu, smul_smul, sub_smul, one_smul, smul_smul]
            have h1 : (‖q‖ * lam * (ω : Space 3) f) * ((ω : Space 3) f)⁻¹ = ‖q‖ * lam := by
              rw [mul_assoc, mul_inv_cancel₀ hwf_ne, mul_one]
            rw [h1]
            abel
          have hcoef : |‖q‖ * lam * (ω : Space 3) f - 1| ≤ ‖q‖ * (2 * θ) := by
            have hf0 : (q - v) f = 0 := by
              change q f - v f = 0
              rw [cubePt_face, hv_f, sub_self]
            have hfeq := congrArg (fun z : Space 3 => z f) hqv
            rw [hf0] at hfeq
            change 0 = ‖q‖ * ((u : Space 3) - lam • (ω : Space 3)) f +
                (‖q‖ * lam * (ω : Space 3) f - 1) * v f at hfeq
            rw [hv_f, mul_one] at hfeq
            have hneg : ‖q‖ * lam * (ω : Space 3) f - 1 = -(‖q‖ * ((u : Space 3) - lam • (ω : Space 3)) f) := by
              linarith
            rw [hneg, abs_neg, abs_mul, abs_of_pos hq_pos]
            have hcf := PiLp.norm_apply_le ((u : Space 3) - lam • (ω : Space 3)) f
            rw [Real.norm_eq_abs] at hcf
            exact mul_le_mul_of_nonneg_left (hcf.trans hdiff) hq_pos.le
          have hqv_norm : ‖q - v‖ ≤ 20 * θ := by
            calc ‖q - v‖
                ≤ ‖‖q‖ • ((u : Space 3) - lam • (ω : Space 3))‖ +
                  ‖(‖q‖ * lam * (ω : Space 3) f - 1) • v‖ := by rw [hqv]; exact norm_add_le _ _
              _ = ‖q‖ * ‖(u : Space 3) - lam • (ω : Space 3)‖ +
                  |‖q‖ * lam * (ω : Space 3) f - 1| * ‖v‖ := by
                    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq_pos]
              _ ≤ ‖q‖ * (2 * θ) + (‖q‖ * (2 * θ)) * 4 := by
                    gcongr
              _ = 10 * ‖q‖ * θ := by ring
              _ ≤ 10 * 2 * θ := by nlinarith
              _ = 20 * θ := by ring
          have hq1 : q j1 = -1 + (ab.1.val : ℝ) * h := by
            have hne : j1 ≠ f := fun e => by have := congrArg Fin.val e; dsimp [j1] at this; omega
            have hmod : (j1.val + 3 - f.val) % 3 = 1 := by dsimp [j1]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_pos hmod]
          have hq2 : q j2 = -1 + (ab.2.val : ℝ) * h := by
            have hne : j2 ≠ f := fun e => by have := congrArg Fin.val e; dsimp [j2] at this; omega
            have hmod : (j2.val + 3 - f.val) % 3 ≠ 1 := by dsimp [j2]; omega
            dsimp [q, cubePt, h]; rw [if_neg hne, if_neg hmod]
          constructor
          · have := PiLp.norm_apply_le (q - v) j1
            rw [Real.norm_eq_abs] at this
            simpa [hq1] using this.trans hqv_norm
          · have := PiLp.norm_apply_le (q - v) j2
            rw [Real.norm_eq_abs] at this
            simpa [hq2] using this.trans hqv_norm
        have h1d : ∀ y : ℝ,
            ((Finset.univ : Finset (Fin (N + 1))).filter
              fun a => |(-1 + (a.val : ℝ) * h) - y| ≤ 20 * θ).card ≤ 101 := by
          intro y
          let S := (Finset.univ : Finset (Fin (N + 1))).filter
            fun a => |(-1 + (a.val : ℝ) * h) - y| ≤ 20 * θ
          by_cases hS : S.Nonempty
          · obtain ⟨a₀, ha₀, hmin⟩ := S.exists_min_image (fun a => a.val) hS
            have hsub : S.image (fun a => a.val) ⊆ Finset.Icc a₀.val (a₀.val + 100) := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨a, ha, rfl⟩
              rw [Finset.mem_Icc]
              refine ⟨hmin a ha, ?_⟩
              have ha_bd := (Finset.mem_filter.mp ha).2
              have ha₀_bd := (Finset.mem_filter.mp ha₀).2
              have hdiff_le : ((a.val : ℝ) - (a₀.val : ℝ)) * h ≤ 40 * θ := by
                have h1 := (abs_le.mp ha_bd).2
                have h2 := (abs_le.mp ha₀_bd).1
                linarith
              have hnn : 0 ≤ (a.val : ℝ) - (a₀.val : ℝ) := by
                have hle_nat := hmin a ha
                have : (a₀.val : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hle_nat
                linarith
              have hmul : ((a.val : ℝ) - (a₀.val : ℝ)) * (2 * θ / 5) ≤ 40 * θ :=
                (mul_le_mul_of_nonneg_left hh_ge hnn).trans hdiff_le
              have hreal : (a.val : ℝ) - (a₀.val : ℝ) ≤ 100 := by nlinarith
              have hcast : (a.val : ℝ) ≤ ((a₀.val + 100 : ℕ) : ℝ) := by
                push_cast; linarith
              exact_mod_cast hcast
            have hcard_eq : (S.image (fun a => a.val)).card = S.card :=
              Finset.card_image_of_injective S Fin.val_injective
            rw [← hcard_eq]
            calc (S.image (fun a => a.val)).card
                ≤ (Finset.Icc a₀.val (a₀.val + 100)).card := Finset.card_le_card hsub
              _ = 101 := by rw [Nat.card_Icc]; omega
          · change S.card ≤ 101
            rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; omega
        let S1 := (Finset.univ : Finset (Fin (N + 1))).filter fun a => |(-1 + (a.val : ℝ) * h) - v j1| ≤ 20 * θ
        let S2 := (Finset.univ : Finset (Fin (N + 1))).filter fun b => |(-1 + (b.val : ℝ) * h) - v j2| ≤ 20 * θ
        have hsub : ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ) ⊆ S1 ×ˢ S2 := by
          intro ab hab
          have hsp := (Finset.mem_filter.mp hab).2
          obtain ⟨h1, h2⟩ := hbound_ab ab hsp
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
        calc ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
              fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).card
            ≤ (S1 ×ˢ S2).card := Finset.card_le_card hsub
          _ = S1.card * S2.card := Finset.card_product S1 S2
          _ ≤ 101 * 101 := Nat.mul_le_mul (h1d (v j1)) (h1d (v j2))
          _ = 10201 := by norm_num
    let F : Finset ι := Finset.univ.filter fun k => sPerp ω (cubeDir N k) ≤ 2 * θ
    have hF_eq : F = (Finset.univ : Finset (Fin 3)).biUnion (fun f =>
        ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
          fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).map
            ⟨fun ab => (f, ab), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨f, a, b⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map]
      constructor
      · intro hsp
        exact ⟨f, (a, b), hsp, rfl⟩
      · rintro ⟨f', ⟨a', b'⟩, hsp, heq⟩
        change (f', a', b') = (f, a, b) at heq
        have hf : f' = f := (Prod.mk.inj heq).1
        have ha : a' = a := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hb : b' = b := (Prod.mk.inj (Prod.mk.inj heq).2).2
        subst hf; subst ha; subst hb
        exact hsp
    calc F.card
        ≤ ∑ f : Fin 3, (((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).map
              ⟨fun ab => (f, ab), fun _ _ h => (Prod.mk.inj h).2⟩).card := by
          rw [hF_eq]; exact Finset.card_biUnion_le
      _ = ∑ f : Fin 3, ((Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).filter
            fun ab => sPerp ω (cubeDir N (f, ab.1, ab.2)) ≤ 2 * θ).card := by
          refine Finset.sum_congr rfl fun f _ => Finset.card_map _
      _ ≤ ∑ _f : Fin 3, 10201 := Finset.sum_le_sum fun f _ => hface f
      _ = 30603 := by norm_num
      _ ≤ 31000 := by omega
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun k => cubeDir N (e k), ?_, ?_⟩
  · intro ω
    obtain ⟨k, hk⟩ := hcov_ι ω
    exact ⟨e.symm k, by simpa using hk⟩
  · intro ω
    have hbij : (Finset.univ.filter fun k : Fin (Fintype.card ι) => sPerp ω (cubeDir N (e k)) ≤ 2 * θ).card =
        (Finset.univ.filter fun k : ι => sPerp ω (cubeDir N k) ≤ 2 * θ).card := by
      refine Finset.card_bij (fun k _ => e k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        exact hk
      · intro k₁ _ k₂ _ heq; exact e.injective heq
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨e.symm k, by simp [hk], by simp⟩
    rw [hbij]
    exact hov_ι ω

private lemma exists_frame_with_e2 (u : Direction 3) :
    ∃ U : Space 3 ≃ₗᵢ[ℝ] Space 3,
      U (EuclideanSpace.single (2 : Fin 3) 1) = (u : Space 3) := by
  have hcard : Module.finrank ℝ (Space 3) = Fintype.card (Fin 3) := by
    simp [Space]
  let v : Fin 3 → Space 3 := fun _ => (u : Space 3)
  have horth : Orthonormal ℝ (({(2 : Fin 3)} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi2 : i = 2 := by simpa using hi
    have hj2 : j = 2 := by simpa using hj
    have heq : (⟨i, hi⟩ : ({(2 : Fin 3)} : Set (Fin 3))) = ⟨j, hj⟩ := Subtype.ext (hi2.trans hj2.symm)
    simp only [Set.domRestrict_apply, v, heq, ↓reduceIte, real_inner_self_eq_norm_sq, dir_norm, one_pow]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b.repr.symm, ?_⟩
  have h1 : b.repr (b 2) = EuclideanSpace.single (2 : Fin 3) 1 := b.repr_self 2
  calc b.repr.symm (EuclideanSpace.single (2 : Fin 3) 1)
      = b.repr.symm (b.repr (b 2)) := by rw [h1]
    _ = b 2 := b.repr.symm_apply_apply _
    _ = (u : Space 3) := hb 2 (by simp)

private lemma volume_box (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (_h2 : a₂ ≤ b₂) :
    volume {z : Space 3 | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁) * (b₂ - a₂)) := by
  let S : Set (Fin 3 → ℝ) := Set.univ.pi ![Icc a₀ b₀, Icc a₁ b₁, Icc a₂ b₂]
  have hpre : {z : Space 3 | z 0 ∈ Icc a₀ b₀ ∧ z 1 ∈ Icc a₁ b₁ ∧ z 2 ∈ Icc a₂ b₂} =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' S := by
    ext z
    simp only [mem_ofPred_eq, mem_preimage, S, mem_univ_pi]
    constructor
    · rintro ⟨h0', h1', h2'⟩ i
      fin_cases i
      · exact h0'
      · exact h1'
      · exact h2'
    · intro hz
      exact ⟨hz 0, hz 1, hz 2⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet]
  rw [volume_pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (sub_nonneg.mpr h0), ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr h1))]

private lemma volume_tube_le (δ : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (p : Direction 3 × Space 3) :
    volume (tube δ p) ≤ ENNReal.ofReal (8 * δ ^ 2) := by
  obtain ⟨U, hU⟩ := exists_frame_with_e2 p.1
  let B : Set (Space 3) :=
    {z : Space 3 | z 0 ∈ Icc (-δ) δ ∧ z 1 ∈ Icc (-δ) δ ∧ z 2 ∈ Icc (-δ) (1 + δ)}
  have hsub : tube δ p ⊆ (fun z : Space 3 => U z + p.2) '' B := by
    intro x hx
    rcases hx with ⟨t, ht, hdist⟩
    refine ⟨U.symm (x - p.2), ?_, ?_⟩
    · let w : Space 3 := U.symm (x - (p.2 + t • (p.1 : Space 3)))
      have hw_norm : ‖w‖ ≤ δ := by
        dsimp [w]
        rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
        exact hdist
      have hUsym_p : U.symm (p.1 : Space 3) = EuclideanSpace.single (2 : Fin 3) 1 := by
        rw [← hU, LinearIsometryEquiv.symm_apply_apply]
      have hcoord : U.symm (x - p.2) = w + t • EuclideanSpace.single (2 : Fin 3) 1 := by
        dsimp [w]
        rw [← hUsym_p, ← map_smul, ← map_add]
        congr 1; abel
      have hw0 : |w 0| ≤ δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 0).trans hw_norm
      have hw1 : |w 1| ≤ δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 1).trans hw_norm
      have hw2 : |w 2| ≤ δ := by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w 2).trans hw_norm
      have hs0 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0 := by simp [PiLp.single_apply]
      have hs1 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = 0 := by simp [PiLp.single_apply]
      have hs2 : (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = 1 := by simp [PiLp.single_apply]
      rw [hcoord]
      refine ⟨?_, ?_, ?_⟩
      · have h0' : (w + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = w 0 := by
          change w 0 + t * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = w 0
          rw [hs0, mul_zero, add_zero]
        rw [h0']; exact abs_le.mp hw0
      · have h1' : (w + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = w 1 := by
          change w 1 + t * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = w 1
          rw [hs1, mul_zero, add_zero]
        rw [h1']; exact abs_le.mp hw1
      · have h2' : (w + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = w 2 + t := by
          change w 2 + t * (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = w 2 + t
          rw [hs2, mul_one]
        rw [h2']
        have h2 := abs_le.mp hw2
        constructor <;> linarith [ht.1, ht.2]
    · simp
  have hU_vol : volume ((fun z : Space 3 => U z + p.2) '' B) = volume B := by
    have heq : (fun z : Space 3 => U z + p.2) '' B = (fun y => y + p.2) '' (U '' B) := by
      rw [Set.image_image]
    rw [heq, Set.image_add_right, measure_preimage_add_right]
    have hdet : |LinearMap.det (U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
      have h1 := U.toLinearIsometry.normDet_eq_one
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
      exact h1
    change volume ((U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) '' B) = volume B
    rw [Measure.addHaar_image_linearMap, hdet, ENNReal.ofReal_one, one_mul]
  calc volume (tube δ p)
      ≤ volume ((fun z : Space 3 => U z + p.2) '' B) := measure_mono hsub
    _ = volume B := hU_vol
    _ = ENNReal.ofReal ((δ - -δ) * (δ - -δ) * ((1 + δ) - -δ)) :=
          volume_box (-δ) δ (-δ) δ (-δ) (1 + δ) (by linarith) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (8 * δ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith

private lemma linear_image_prism_subset (L : Space 3 ≃ₗ[ℝ] Space 3)
    (Ut : Space 3 ≃ₗᵢ[ℝ] Space 3) (y₀ : Space 3) (b₀ b₁ b₂ : ℝ)
    (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
      0 < a₀ ∧ 0 < a₁ ∧ 0 < a₂ ∧
      (L '' prism Ut y₀ b₀ b₁ b₂) ⊆ prism U x₀ a₀ a₁ a₂ ∧
      a₀ * a₁ * a₂ ≤ 6 * |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| * (b₀ * b₁ * b₂) := by
  let bvec : Fin 3 → ℝ := ![b₀, b₁, b₂]
  let D : Space 3 →ₗ[ℝ] Space 3 :=
    { toFun := fun y => WithLp.toLp 2 fun i => bvec i * y i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun r x => by ext i; simp [mul_left_comm] }
  let M : Space 3 →ₗ[ℝ] Space 3 := (L : Space 3 →ₗ[ℝ] Space 3) ∘ₗ (Ut.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) ∘ₗ D
  let S : Space 3 →ₗ[ℝ] Space 3 := M ∘ₗ M.adjoint
  have hS_symm : S.IsSymmetric := by
    intro x y
    calc ⟪S x, y⟫ = ⟪M (M.adjoint x), y⟫ := rfl
      _ = ⟪M.adjoint x, M.adjoint y⟫ := (LinearMap.adjoint_inner_right M _ _).symm
      _ = ⟪x, M (M.adjoint y)⟫ := LinearMap.adjoint_inner_left M _ _
      _ = ⟪x, S y⟫ := rfl
  have hrank : Module.finrank ℝ (Space 3) = 3 := by simp [Space]
  let e : OrthonormalBasis (Fin 3) ℝ (Space 3) := hS_symm.eigenvectorBasis hrank
  let ev : Fin 3 → ℝ := hS_symm.eigenvalues hrank
  have hev_eq : ∀ i : Fin 3, ev i = ‖M.adjoint (e i)‖ ^ 2 := by
    intro i
    have h1 : S (e i) = ev i • e i := hS_symm.apply_eigenvectorBasis hrank i
    have h2 : ⟪S (e i), e i⟫ = ev i := by
      rw [h1, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]
    have h3 : ⟪S (e i), e i⟫ = ‖M.adjoint (e i)‖ ^ 2 := by
      dsimp only [S]
      rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact h2.symm.trans h3
  have hD_det : LinearMap.det D = b₀ * b₁ * b₂ := by
    let bstd := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← LinearMap.det_toMatrix bstd.toBasis]
    have hmat : LinearMap.toMatrix bstd.toBasis bstd.toBasis D = Matrix.diagonal bvec := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (D (bstd j)) i = _
      simp only [D, bstd, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.basisFun_apply,
        PiLp.toLp_apply, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    simp [bvec]
  have hUt_det : |LinearMap.det (Ut.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
    have h1 := Ut.toLinearIsometry.normDet_eq_one
    rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
    exact h1
  have hM_det : |LinearMap.det M| = |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| * (b₀ * b₁ * b₂) := by
    dsimp [M]
    rw [LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul, hUt_det, one_mul, hD_det,
      abs_of_pos (mul_pos (mul_pos hb₀ hb₁) hb₂)]
  have hL_det_ne : LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3) ≠ 0 :=
    (LinearEquiv.isUnit_det' L).ne_zero
  have hM_det_ne : LinearMap.det M ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hM_det
    have hpos : 0 < |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| * (b₀ * b₁ * b₂) :=
      mul_pos (abs_pos.mpr hL_det_ne) (by positivity)
    linarith
  have hS_det : LinearMap.det S = (LinearMap.det M) ^ 2 := by
    have h1 := M.adjoint.normDet_sq
    rw [LinearMap.adjoint_adjoint] at h1
    have h2 : M.adjoint.normDet = |LinearMap.det M| := by
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs]
      have h3 : (M.adjoint).det = M.det := by
        let bstd := EuclideanSpace.basisFun (Fin 3) ℝ
        rw [← LinearMap.det_toMatrix bstd.toBasis, ← LinearMap.det_toMatrix bstd.toBasis,
          LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose]
        simp
      rw [h3]
    change (M.adjoint.normDet ^ 2) = LinearMap.det S at h1
    rw [h2, sq_abs] at h1
    exact h1.symm
  have hS_det_prod : LinearMap.det S = ev 0 * ev 1 * ev 2 := by
    rw [← LinearMap.det_toMatrix e.toBasis]
    have hmat : LinearMap.toMatrix e.toBasis e.toBasis S = Matrix.diagonal ev := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply, OrthonormalBasis.coe_toBasis]
      have h1 : S (e j) = ev j • e j := hS_symm.apply_eigenvectorBasis hrank j
      rw [h1, map_smul, Finsupp.smul_apply, ← OrthonormalBasis.coe_toBasis, Module.Basis.repr_self,
        Finsupp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
  have hev_pos : ∀ i : Fin 3, 0 < ev i := by
    intro i
    have hnn : 0 ≤ ev i := by rw [hev_eq i]; positivity
    have hne : ev i ≠ 0 := by
      intro h0
      have hprod0 : ev 0 * ev 1 * ev 2 = 0 := by
        match i with
        | ⟨0, _⟩ => change ev 0 = 0 at h0; simp [h0]
        | ⟨1, _⟩ => change ev 1 = 0 at h0; simp [h0]
        | ⟨2, _⟩ => change ev 2 = 0 at h0; simp [h0]
      rw [← hS_det_prod, hS_det] at hprod0
      exact hM_det_ne (sq_eq_zero_iff.mp hprod0)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  let σ : Fin 3 → ℝ := fun i => Real.sqrt (ev i)
  have hσ_pos : ∀ i : Fin 3, 0 < σ i := fun i => Real.sqrt_pos.mpr (hev_pos i)
  have hσ_eq : ∀ i : Fin 3, σ i = ‖M.adjoint (e i)‖ := fun i => by
    dsimp [σ]; rw [hev_eq i, Real.sqrt_sq (norm_nonneg _)]
  let a : Fin 3 → ℝ := fun i => Real.sqrt 3 * σ i
  have ha_pos : ∀ i : Fin 3, 0 < a i := fun i => mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hσ_pos i)
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 := e.repr.symm
  let mid_b : Space 3 := WithLp.toLp 2 fun i => bvec i / 2
  let mid_a : Space 3 := WithLp.toLp 2 fun i => a i / 2
  let y_c : Space 3 := Ut mid_b + y₀
  let x₀ : Space 3 := L y_c - U mid_a
  refine ⟨U, x₀, a 0, a 1, a 2, ha_pos 0, ha_pos 1, ha_pos 2, ?_, ?_⟩
  · rintro w ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    let y : Space 3 := WithLp.toLp 2 fun i => (z i - bvec i / 2) / bvec i
    have hy_coord : ∀ i : Fin 3, |y i| ≤ 1 / 2 := by
      intro i
      change |(z i - bvec i / 2) / bvec i| ≤ 1 / 2
      have hbi : 0 < bvec i := by fin_cases i <;> simpa [bvec]
      rw [abs_div, abs_of_pos hbi, div_le_iff₀ hbi, abs_le]
      match i with
      | ⟨0, _⟩ => dsimp [bvec]; constructor <;> linarith [hz.1.1, hz.1.2]
      | ⟨1, _⟩ => dsimp [bvec]; constructor <;> linarith [hz.2.1.1, hz.2.1.2]
      | ⟨2, _⟩ => dsimp [bvec]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    have hy_norm : ‖y‖ ≤ Real.sqrt 3 / 2 := by
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 3, ‖y i‖ ^ 2 ≤ 3 / 4 := by
        have h1 : ∀ i : Fin 3, ‖y i‖ ^ 2 ≤ 1 / 4 := by
          intro i
          rw [Real.norm_eq_abs, sq_abs]
          have h := hy_coord i
          nlinarith [sq_abs (y i), abs_nonneg (y i)]
        calc ∑ i : Fin 3, ‖y i‖ ^ 2
            ≤ ∑ _i : Fin 3, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
          _ = 3 / 4 := by norm_num
      calc Real.sqrt (∑ i : Fin 3, ‖y i‖ ^ 2)
          ≤ Real.sqrt (3 / 4) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 3 / 2 := by
            rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hz_eq : z = mid_b + D y := by
      ext i
      have hbi : bvec i ≠ 0 := by fin_cases i <;> simp [bvec] <;> positivity
      change z i = bvec i / 2 + bvec i * ((z i - bvec i / 2) / bvec i)
      rw [mul_div_cancel₀ _ hbi]
      ring
    have hL_diff : L (Ut z + y₀) - L y_c = M y := by
      rw [hz_eq]
      dsimp only [y_c, M, LinearMap.comp_apply]
      rw [map_add, map_add, map_add, map_add]
      change L (Ut mid_b) + L (Ut (D y)) + L y₀ - (L (Ut mid_b) + L y₀) = L (Ut (D y))
      abel
    let q : Space 3 := e.repr (M y) + mid_a
    refine ⟨q, ?_, ?_⟩
    · have hq_coord : ∀ i : Fin 3, q i ∈ Icc 0 (a i) := by
        intro i
        change (e.repr (M y)) i + a i / 2 ∈ Icc 0 (a i)
        rw [OrthonormalBasis.repr_apply_apply]
        have hinner : |⟪e i, M y⟫| ≤ a i / 2 := by
          rw [real_inner_comm, ← LinearMap.adjoint_inner_right]
          calc |⟪y, M.adjoint (e i)⟫|
              ≤ ‖y‖ * ‖M.adjoint (e i)‖ := abs_real_inner_le_norm _ _
            _ ≤ (Real.sqrt 3 / 2) * σ i := by rw [← hσ_eq i]; gcongr
            _ = a i / 2 := by dsimp [a]; ring
        have h := abs_le.mp hinner
        exact ⟨by linarith, by linarith⟩
      exact ⟨hq_coord 0, hq_coord 1, hq_coord 2⟩
    · dsimp [q, U, x₀]
      rw [map_add, LinearIsometryEquiv.symm_apply_apply]
      have : M y + e.repr.symm mid_a + (L y_c - e.repr.symm mid_a) = M y + L y_c := by abel
      rw [this, ← hL_diff]
      abel
  · have hprod_sq : (a 0 * a 1 * a 2) ^ 2 = 27 * (LinearMap.det M) ^ 2 := by
      dsimp [a, σ]
      have h0 : 0 ≤ ev 0 := (hev_pos 0).le
      have h1 : 0 ≤ ev 1 := (hev_pos 1).le
      have h2 : 0 ≤ ev 2 := (hev_pos 2).le
      calc (Real.sqrt 3 * Real.sqrt (ev 0) * (Real.sqrt 3 * Real.sqrt (ev 1)) * (Real.sqrt 3 * Real.sqrt (ev 2))) ^ 2
          = (Real.sqrt 3 ^ 2) ^ 3 * (Real.sqrt (ev 0) ^ 2 * Real.sqrt (ev 1) ^ 2 * Real.sqrt (ev 2) ^ 2) := by ring
        _ = 27 * (ev 0 * ev 1 * ev 2) := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt h0, Real.sq_sqrt h1, Real.sq_sqrt h2]
            norm_num
        _ = 27 * (LinearMap.det M) ^ 2 := by rw [← hS_det_prod, hS_det]
    have hprod_le : (a 0 * a 1 * a 2) ^ 2 ≤ (6 * |LinearMap.det M|) ^ 2 := by
      rw [hprod_sq, mul_pow, sq_abs]
      nlinarith [sq_nonneg (LinearMap.det M)]
    have hnn1 : 0 ≤ a 0 * a 1 * a 2 := by positivity
    have hnn2 : 0 ≤ 6 * |LinearMap.det M| := by positivity
    have hle : a 0 * a 1 * a 2 ≤ 6 * |LinearMap.det M| := by nlinarith
    rw [hM_det] at hle
    linarith

private lemma rescale_cell
    (δ θ η η' : ℝ) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hθ : 0 < θ) (hθ_le : θ ≤ 1 / 50)
    (T : Finset (Direction 3 × Space 3)) (hTne : T.Nonempty)
    (hcwaT : cwa δ (δ ^ (-η)) T)
    (u : Direction 3) (U : Space 3 ≃ₗᵢ[ℝ] Space 3)
    (hUe2 : U (EuclideanSpace.single (2 : Fin 3) 1) = (u : Space 3))
    (lo₀ lo₁ : ℝ)
    (T_cell : Finset (Direction 3 × Space 3)) (hTsub : T_cell ⊆ T) (hTcne : T_cell.Nonempty)
    (V_cell : Set (Space 3)) (hVm : MeasurableSet V_cell)
    (hbd : ∀ p ∈ T_cell, ‖p.2‖ ≤ 2)
    (hdir : ∀ p ∈ T_cell, sPerp p.1 u ≤ 2 * θ)
    (hcol : ∀ p ∈ T_cell, tube δ p ⊆ U '' {z : Space 3 |
      z 0 ∈ Ico lo₀ (lo₀ + 12 * θ) ∧ z 1 ∈ Ico lo₁ (lo₁ + 12 * θ)})
    (hshade : ∀ p ∈ T_cell,
      ENNReal.ofReal (6 * (δ / (50 * θ)) ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ V_cell)) :
    let δt := δ / (50 * θ)
    let K := 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ)
    ∃ (Ts : Finset (Direction 3 × Space 3)) (Vs : Set (Space 3)),
      MeasurableSet Vs ∧ Ts.Nonempty ∧ 1 ≤ K ∧
      (∀ p ∈ Ts, ‖p.2‖ ≤ 1) ∧ cwa δt K Ts ∧
      (∀ p ∈ Ts, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs)) ∧
      ENNReal.ofReal ((50 * θ) ^ 2) * volume Vs ≤ volume V_cell ∧
      (50 * θ) ^ 2 / K = (T_cell.card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) := by
  classical
  let δt : ℝ := δ / (50 * θ)
  let r : ℝ := 50 * θ
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le1 : r ≤ 1 := by dsimp [r]; linarith
  let K : ℝ := 36 * r ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ)
  let svec : Fin 3 → ℝ := ![r⁻¹, r⁻¹, (6 : ℝ)⁻¹]
  let svecInv : Fin 3 → ℝ := ![r, r, 6]
  let Alin : Space 3 ≃ₗ[ℝ] Space 3 :=
    { toFun := fun z => WithLp.toLp 2 fun i => svec i * z i
      invFun := fun z => WithLp.toLp 2 fun i => svecInv i * z i
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm]
      left_inv := fun z => by
        ext i
        match i with
        | ⟨0, _⟩ => change r * (r⁻¹ * z 0) = z 0; rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        | ⟨1, _⟩ => change r * (r⁻¹ * z 1) = z 1; rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
        | ⟨2, _⟩ => change (6 : ℝ) * ((6 : ℝ)⁻¹ * z 2) = z 2; ring
      right_inv := fun z => by
        ext i
        match i with
        | ⟨0, _⟩ => change r⁻¹ * (r * z 0) = z 0; rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        | ⟨1, _⟩ => change r⁻¹ * (r * z 1) = z 1; rw [← mul_assoc, inv_mul_cancel₀ hr_pos.ne', one_mul]
        | ⟨2, _⟩ => change (6 : ℝ)⁻¹ * ((6 : ℝ) * z 2) = z 2; ring }
  have hAlin_det : LinearMap.det (Alin : Space 3 →ₗ[ℝ] Space 3) = (6 * r ^ 2)⁻¹ := by
    let bstd := EuclideanSpace.basisFun (Fin 3) ℝ
    rw [← LinearMap.det_toMatrix bstd.toBasis]
    have hmat : LinearMap.toMatrix bstd.toBasis bstd.toBasis (Alin : Space 3 →ₗ[ℝ] Space 3) =
        Matrix.diagonal svec := by
      ext i j
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      change (Alin (bstd j)) i = _
      simp only [Alin, bstd, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        EuclideanSpace.basisFun_apply, PiLp.toLp_apply, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hmat, Matrix.det_diagonal, Fin.prod_univ_three]
    dsimp [svec]
    field_simp [hr_pos.ne']
  have hAlin_symm_det : LinearMap.det (Alin.symm : Space 3 →ₗ[ℝ] Space 3) = 6 * r ^ 2 := by
    have hmul := LinearEquiv.det_symm_mul_det Alin
    rw [hAlin_det] at hmul
    have hne : (6 * r ^ 2 : ℝ) ≠ 0 := by positivity
    calc LinearMap.det (Alin.symm : Space 3 →ₗ[ℝ] Space 3)
        = LinearMap.det (Alin.symm : Space 3 →ₗ[ℝ] Space 3) * (6 * r ^ 2)⁻¹ * (6 * r ^ 2) := by
          rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      _ = 1 * (6 * r ^ 2) := by rw [hmul]
      _ = 6 * r ^ 2 := one_mul _
  let xc : Space 3 := WithLp.toLp 2 ![lo₀ + 6 * θ, lo₁ + 6 * θ, 0]
  let φ : Space 3 → Space 3 := fun x => Alin (U.symm x - xc)
  let φ_inv : Space 3 → Space 3 := fun y => U (Alin.symm y + xc)
  have hφ_left : ∀ x, φ_inv (φ x) = x := fun x => by
    dsimp [φ, φ_inv]
    rw [LinearEquiv.symm_apply_apply, sub_add_cancel, LinearIsometryEquiv.apply_symm_apply]
  have hφ_right : ∀ y, φ (φ_inv y) = y := fun y => by
    dsimp [φ, φ_inv]
    rw [LinearIsometryEquiv.symm_apply_apply, add_sub_cancel_right, LinearEquiv.apply_symm_apply]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hφ_left
  have hφ_vol : ∀ S : Set (Space 3),
      volume (φ '' S) = ENNReal.ofReal ((6 * r ^ 2)⁻¹) * volume S := by
    intro S
    have heq : φ '' S = (Alin : Space 3 →ₗ[ℝ] Space 3) ''
        ((fun z => z + (-xc)) '' ((U.symm.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) '' S)) := by
      ext y
      simp only [mem_image, φ]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨U.symm x - xc, ⟨U.symm x, ⟨x, hx, rfl⟩, sub_eq_add_neg _ _⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hx, by simp [sub_eq_add_neg]⟩
    rw [heq, Measure.addHaar_image_linearMap, hAlin_det, abs_of_pos (by positivity),
      Set.image_add_right, measure_preimage_add_right, Measure.addHaar_image_linearMap]
    have hUsym_det : |LinearMap.det (U.symm.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
      have h1 := U.symm.toLinearIsometry.normDet_eq_one
      rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
      exact h1
    rw [hUsym_det, ENNReal.ofReal_one, one_mul]
  let dirVec : Direction 3 → Space 3 := fun ω => Alin (U.symm (ω : Space 3))
  have hdirVec_bounds : ∀ p ∈ T_cell, 0 < ‖dirVec p.1‖ ∧ ‖dirVec p.1‖ ≤ 1 := by
    intro p hp
    let w : Space 3 := U.symm (p.1 : Space 3)
    have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [LinearIsometryEquiv.norm_map, dir_norm]
    have hw2_eq : w 2 = ⟪(p.1 : Space 3), (u : Space 3)⟫ := by
      have h1 : w 2 = ⟪w, EuclideanSpace.single (2 : Fin 3) 1⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1]
      dsimp [w]
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hUe2]
    have hsp := hdir p hp
    have hsq_sum : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hperp_sq : (w 0) ^ 2 + (w 1) ^ 2 ≤ (2 * θ) ^ 2 := by
      have h1 : (w 0) ^ 2 + (w 1) ^ 2 = sPerp p.1 u ^ 2 := by
        rw [sPerp_sq, ← hw2_eq]; linarith
      rw [h1]
      exact pow_le_pow_left₀ (sPerp_nonneg _ _) hsp 2
    have hv_sq : ‖dirVec p.1‖ ^ 2 = ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 + (w 2) ^ 2 / 36 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      change |r⁻¹ * w 0| ^ 2 + |r⁻¹ * w 1| ^ 2 + |(6 : ℝ)⁻¹ * w 2| ^ 2 = _
      rw [sq_abs, sq_abs, sq_abs]
      ring
    have hw2_sq : 1 - (2 * θ) ^ 2 ≤ (w 2) ^ 2 := by linarith
    have hv_pos_sq : 0 < ‖dirVec p.1‖ ^ 2 := by
      rw [hv_sq]
      have h1 : 0 ≤ ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 := by positivity
      have h2 : 0 < (w 2) ^ 2 / 36 := by nlinarith
      linarith
    have hv_le1_sq : ‖dirVec p.1‖ ^ 2 ≤ 1 := by
      rw [hv_sq]
      have h1 : ((w 0) ^ 2 + (w 1) ^ 2) / r ^ 2 ≤ (2 * θ) ^ 2 / (50 * θ) ^ 2 :=
        div_le_div_of_nonneg_right hperp_sq (sq_nonneg r)
      have h2 : (2 * θ) ^ 2 / (50 * θ) ^ 2 = 4 / 2500 := by field_simp [hθ.ne']; ring
      have h3 : (w 2) ^ 2 ≤ 1 := by nlinarith
      linarith
    exact ⟨by nlinarith [norm_nonneg (dirVec p.1)], by nlinarith [norm_nonneg (dirVec p.1)]⟩
  let mapDir : Direction 3 → Direction 3 := fun ω =>
    if h : dirVec ω ≠ 0 then
      ⟨‖dirVec ω‖⁻¹ • dirVec ω, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    else u
  let mapTube : Direction 3 × Space 3 → Direction 3 × Space 3 := fun p => (mapDir p.1, φ p.2)
  have hmap_inj : Set.InjOn mapTube (T_cell : Set (Direction 3 × Space 3)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    have hc : p₁.2 = p₂.2 := hφ_inj h2
    have hv1 : dirVec p₁.1 ≠ 0 := norm_ne_zero_iff.mp (hdirVec_bounds p₁ hp₁).1.ne'
    have hv2 : dirVec p₂.1 ≠ 0 := norm_ne_zero_iff.mp (hdirVec_bounds p₂ hp₂).1.ne'
    have hval := congrArg Subtype.val h1
    dsimp [mapDir] at hval
    rw [dif_pos hv1, dif_pos hv2] at hval
    have hback := congrArg (fun y => U (Alin.symm y)) hval
    dsimp [dirVec] at hback
    rw [map_smul, map_smul, map_smul, map_smul, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply] at hback
    have hnorm_eq := congrArg norm hback
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
      abs_norm, abs_norm, dir_norm, dir_norm, mul_one, mul_one] at hnorm_eq
    rw [hnorm_eq] at hback
    have hne : (‖dirVec p₂.1‖⁻¹ : ℝ) ≠ 0 := inv_ne_zero (hdirVec_bounds p₂ hp₂).1.ne'
    have hd_val : (p₁.1 : Space 3) = (p₂.1 : Space 3) := smul_right_injective (Space 3) hne hback
    exact Prod.ext (Subtype.ext hd_val) hc
  let Ts : Finset (Direction 3 × Space 3) := T_cell.image mapTube
  let Vs : Set (Space 3) := φ '' V_cell
  have hTs_card : Ts.card = T_cell.card := Finset.card_image_of_injOn hmap_inj
  have hφ_tube : ∀ p ∈ T_cell, φ '' (tube δ p) ⊆ tube δt (mapTube p) := by
    rintro p hp y ⟨x, ⟨t, ht, hdist⟩, rfl⟩
    have hv_bds := hdirVec_bounds p hp
    have hv_ne : dirVec p.1 ≠ 0 := norm_ne_zero_iff.mp hv_bds.1.ne'
    refine ⟨t * ‖dirVec p.1‖, ⟨mul_nonneg ht.1 hv_bds.1.le, by nlinarith [ht.2, hv_bds.2]⟩, ?_⟩
    let err : Space 3 := U.symm (x - (p.2 + t • (p.1 : Space 3)))
    have herr_norm : ‖err‖ ≤ δ := by
      dsimp [err]
      rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hdist
    have hdiff : φ x - ((mapTube p).2 + (t * ‖dirVec p.1‖) • ((mapTube p).1 : Space 3)) = Alin err := by
      dsimp [mapTube, mapDir]
      rw [dif_pos hv_ne]
      dsimp [φ, dirVec, err]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_bds.1.ne', mul_one,
        ← map_smul, ← map_add, ← map_sub]
      congr 1
      rw [map_sub, map_add, map_smul]
      abel
    rw [dist_eq_norm, hdiff]
    have hAlin_err : ‖Alin err‖ ^ 2 ≤ (‖err‖ / r) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      change |r⁻¹ * err 0| ^ 2 + |r⁻¹ * err 1| ^ 2 + |(6 : ℝ)⁻¹ * err 2| ^ 2 ≤ _
      rw [sq_abs, sq_abs, sq_abs]
      have herr_sq : (err 0) ^ 2 + (err 1) ^ 2 + (err 2) ^ 2 = ‖err‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      have hinv_le : ((6 : ℝ)⁻¹) ^ 2 ≤ (r⁻¹) ^ 2 := by
        have h1 : (6 : ℝ)⁻¹ ≤ r⁻¹ := by
          rw [inv_le_inv₀ (by norm_num : (0 : ℝ) < 6) hr_pos]; linarith
        exact pow_le_pow_left₀ (by positivity) h1 2
      have hterm : ((6 : ℝ)⁻¹ * err 2) ^ 2 ≤ (r⁻¹ * err 2) ^ 2 := by
        rw [mul_pow, mul_pow]
        exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      calc (r⁻¹ * err 0) ^ 2 + (r⁻¹ * err 1) ^ 2 + ((6 : ℝ)⁻¹ * err 2) ^ 2
          ≤ (r⁻¹ * err 0) ^ 2 + (r⁻¹ * err 1) ^ 2 + (r⁻¹ * err 2) ^ 2 := by linarith
        _ = (r⁻¹) ^ 2 * ((err 0) ^ 2 + (err 1) ^ 2 + (err 2) ^ 2) := by ring
        _ = (r⁻¹) ^ 2 * ‖err‖ ^ 2 := by rw [herr_sq]
        _ = (‖err‖ / r) ^ 2 := by ring
    have hnorm_le : ‖Alin err‖ ≤ ‖err‖ / r := by
      have hrt := Real.sqrt_le_sqrt hAlin_err
      simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (div_nonneg (norm_nonneg _) hr_pos.le)] using hrt
    exact hnorm_le.trans (div_le_div_of_nonneg_right herr_norm hr_pos.le)
  refine ⟨Ts, Vs, ?_, hTcne.image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hpre : Vs = φ_inv ⁻¹' V_cell := by
      ext y
      simp only [Vs, mem_image, mem_preimage]
      constructor
      · rintro ⟨x, hx, rfl⟩; rwa [hφ_left]
      · intro hy; exact ⟨φ_inv y, hy, hφ_right y⟩
    rw [hpre]
    have hcont : Continuous φ_inv := by
      dsimp [φ_inv]
      exact U.continuous.comp ((Alin.symm.toContinuousLinearMap.continuous).add continuous_const)
    exact hVm.preimage hcont.measurable
  · let base : Space 3 := WithLp.toLp 2 ![lo₀, lo₁, -4]
    have hsub_P : ∀ p ∈ T_cell, tube δ p ⊆ prism U (U base) (12 * θ) (12 * θ) 8 := by
      intro p hp x hx
      have hcol_x := hcol p hp hx
      rcases hcol_x with ⟨z, ⟨hz0, hz1⟩, rfl⟩
      have hx_norm : ‖U z‖ ≤ 4 := by
        rcases hx with ⟨t, ht, hdist⟩
        have h1 : ‖U z‖ ≤ ‖p.2 + t • (p.1 : Space 3)‖ + ‖U z - (p.2 + t • (p.1 : Space 3))‖ :=
          norm_le_insert' _ _
        have h2 : ‖p.2 + t • (p.1 : Space 3)‖ ≤ ‖p.2‖ + ‖t • (p.1 : Space 3)‖ := norm_add_le _ _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, dir_norm, mul_one] at h2
        rw [← dist_eq_norm] at h1
        linarith [hbd p hp, ht.2]
      have hz2 : |z 2| ≤ 4 := by
        have := (PiLp.norm_apply_le z 2).trans (by simpa [LinearIsometryEquiv.norm_map] using hx_norm)
        simpa [Real.norm_eq_abs] using this
      refine ⟨z - base, ?_, by simp only [map_sub, sub_add_cancel]⟩
      have hz2' := abs_le.mp hz2
      refine ⟨?_, ?_, ?_⟩
      · have hb0 : base 0 = lo₀ := rfl
        change z 0 - base 0 ∈ Icc 0 (12 * θ)
        rw [hb0]; exact ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
      · have hb1 : base 1 = lo₁ := rfl
        change z 1 - base 1 ∈ Icc 0 (12 * θ)
        rw [hb1]; exact ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
      · have hb2 : base 2 = -4 := rfl
        change z 2 - base 2 ∈ Icc 0 8
        rw [hb2]; exact ⟨by linarith [hz2'.1], by linarith [hz2'.2]⟩
    have hc := hcwaT U (U base) (12 * θ) (12 * θ) 8
      (mul_pos (by norm_num) hθ) (mul_pos (by norm_num) hθ) (by norm_num)
      T_cell hTsub hsub_P
    have hTc_pos : (0 : ℝ) < (T_cell.card : ℝ) := Nat.cast_pos.mpr hTcne.card_pos
    rw [one_le_div hTc_pos]
    have hvol_le : 12 * θ * (12 * θ) * 8 ≤ 36 * r ^ 2 := by
      dsimp [r]; have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ; linarith
    calc (T_cell.card : ℝ)
        ≤ δ ^ (-η) * (12 * θ * (12 * θ) * 8) * (T.card : ℝ) := hc
      _ ≤ δ ^ (-η) * (36 * r ^ 2) * (T.card : ℝ) := by
            have h1 : 0 ≤ δ ^ (-η) := Real.rpow_nonneg hδ.le _
            have h2 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvol_le h1) h2
      _ = 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) := by dsimp [r]; ring
  · intro pt hpt
    rcases Finset.mem_image.mp hpt with ⟨p, hp, rfl⟩
    have hp2_mem : p.2 ∈ tube δ p := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hδ.le]⟩
    rcases hcol p hp hp2_mem with ⟨z, ⟨hz0, hz1⟩, hUz⟩
    have hzp : U.symm p.2 = z := by rw [← hUz, LinearIsometryEquiv.symm_apply_apply]
    have hz_norm : ‖z‖ ≤ 2 := by
      rw [← hzp, LinearIsometryEquiv.norm_map]; exact hbd p hp
    have hz2_le : |z 2| ≤ 2 := by
      have := (PiLp.norm_apply_le z 2).trans hz_norm
      simpa [Real.norm_eq_abs] using this
    let w : Space 3 := φ p.2
    have hw_eq : w = Alin (z - xc) := by dsimp [w, φ]; rw [hzp]
    have hxc0 : xc 0 = lo₀ + 6 * θ := rfl
    have hxc1 : xc 1 = lo₁ + 6 * θ := rfl
    have hxc2 : xc 2 = 0 := rfl
    have hw0 : w 0 = r⁻¹ * (z 0 - (lo₀ + 6 * θ)) := by rw [hw_eq]; change svec 0 * (z 0 - xc 0) = _; rw [hxc0]; rfl
    have hw1 : w 1 = r⁻¹ * (z 1 - (lo₁ + 6 * θ)) := by rw [hw_eq]; change svec 1 * (z 1 - xc 1) = _; rw [hxc1]; rfl
    have hw2 : w 2 = (6 : ℝ)⁻¹ * z 2 := by rw [hw_eq]; change svec 2 * (z 2 - xc 2) = _; rw [hxc2, sub_zero]; rfl
    have h0 : |z 0 - (lo₀ + 6 * θ)| ≤ 6 * θ := abs_le.mpr ⟨by linarith [hz0.1], by linarith [hz0.2]⟩
    have h1 : |z 1 - (lo₁ + 6 * θ)| ≤ 6 * θ := abs_le.mpr ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
    have h0abs : |w 0| ≤ 6 / 50 := by
      rw [hw0, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div, div_le_iff₀ hr_pos]
      dsimp [r]; linarith
    have h1abs : |w 1| ≤ 6 / 50 := by
      rw [hw1, abs_mul, abs_inv, abs_of_pos hr_pos, inv_mul_eq_div, div_le_iff₀ hr_pos]
      dsimp [r]; linarith
    have h2abs : |w 2| ≤ 2 / 6 := by
      rw [hw2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6⁻¹)]; linarith
    have h0sq : |w 0| ^ 2 ≤ (6 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0abs 2
    have h1sq : |w 1| ^ 2 ≤ (6 / 50 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1abs 2
    have h2sq : |w 2| ^ 2 ≤ (2 / 6 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2abs 2
    have hnorm_sq : ‖w‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      linarith
    change ‖w‖ ≤ 1
    have hrt := Real.sqrt_le_sqrt hnorm_sq
    simpa [Real.sqrt_sq (norm_nonneg w)] using hrt
  · intro Ut y₀ b₀ b₁ b₂ hb₀ hb₁ hb₂ Ts' hTs'sub hTs'in
    let T' : Finset (Direction 3 × Space 3) := T_cell.filter (fun p => mapTube p ∈ Ts')
    have hT'_card : T'.card = Ts'.card := by
      have himg : T'.image mapTube = Ts' := by
        ext pt
        simp only [Finset.mem_image, T', Finset.mem_filter]
        constructor
        · rintro ⟨p, ⟨_, hp'⟩, rfl⟩; exact hp'
        · intro hpt
          rcases Finset.mem_image.mp (hTs'sub hpt) with ⟨p, hp, rfl⟩
          exact ⟨p, ⟨hp, hpt⟩, rfl⟩
      rw [← himg]
      exact (Finset.card_image_of_injOn (hmap_inj.mono (Finset.filter_subset _ _))).symm
    let L : Space 3 ≃ₗ[ℝ] Space 3 := Alin.symm.trans U.toLinearEquiv
    obtain ⟨U', x₀', a₀, a₁, a₂, ha₀, ha₁, ha₂, hLsub, hLvol⟩ :=
      linear_image_prism_subset L Ut y₀ b₀ b₁ b₂ hb₀ hb₁ hb₂
    have hLdet : |LinearMap.det (L : Space 3 →ₗ[ℝ] Space 3)| = 6 * r ^ 2 := by
      have hcomp : (L : Space 3 →ₗ[ℝ] Space 3) =
          (U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3) ∘ₗ (Alin.symm : Space 3 →ₗ[ℝ] Space 3) := rfl
      rw [hcomp, LinearMap.det_comp, abs_mul]
      have hUdet : |LinearMap.det (U.toLinearEquiv : Space 3 →ₗ[ℝ] Space 3)| = 1 := by
        have h1 := U.toLinearIsometry.normDet_eq_one
        rw [LinearMap.normDet_eq_norm_det, Real.norm_eq_abs] at h1
        exact h1
      rw [hUdet, one_mul, hAlin_symm_det, abs_of_pos (mul_pos (by norm_num) (sq_pos_of_pos hr_pos))]
    have hT'_in : ∀ p ∈ T', tube δ p ⊆ prism U' (x₀' + U xc) a₀ a₁ a₂ := by
      intro p hp x hx
      have hp_cell : p ∈ T_cell := (Finset.mem_filter.mp hp).1
      have hp_in : mapTube p ∈ Ts' := (Finset.mem_filter.mp hp).2
      have hφx : φ x ∈ prism Ut y₀ b₀ b₁ b₂ := hTs'in (mapTube p) hp_in (hφ_tube p hp_cell ⟨x, hx, rfl⟩)
      have hLx : L (φ x) ∈ prism U' x₀' a₀ a₁ a₂ := hLsub ⟨φ x, hφx, rfl⟩
      rcases hLx with ⟨z, hz, hzx⟩
      refine ⟨z, hz, ?_⟩
      have hxeq : x = L (φ x) + U xc := by
        have := hφ_left x
        dsimp [φ_inv, L] at this ⊢
        rw [map_add] at this
        exact this.symm
      dsimp only at hzx ⊢
      rw [hxeq, ← hzx, add_assoc]
    have hc := hcwaT U' (x₀' + U xc) a₀ a₁ a₂ ha₀ ha₁ ha₂ T'
      ((Finset.filter_subset _ _).trans hTsub) hT'_in
    rw [hT'_card] at hc
    rw [hLdet] at hLvol
    have hTc_pos : (0 : ℝ) < (T_cell.card : ℝ) := Nat.cast_pos.mpr hTcne.card_pos
    calc (Ts'.card : ℝ)
        ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ) := hc
      _ ≤ δ ^ (-η) * (6 * (6 * r ^ 2) * (b₀ * b₁ * b₂)) * (T.card : ℝ) := by
            have h1 : 0 ≤ δ ^ (-η) := Real.rpow_nonneg hδ.le _
            have h2 : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLvol h1) h2
      _ = (36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ)) * (b₀ * b₁ * b₂) * (Ts.card : ℝ) := by
            rw [hTs_card]; dsimp [r]
            have hne : (T_cell.card : ℝ) ≠ 0 := hTc_pos.ne'
            rw [show 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / (T_cell.card : ℝ) * (b₀ * b₁ * b₂) * (T_cell.card : ℝ) =
              ((T_cell.card : ℝ) / (T_cell.card : ℝ)) *
                (δ ^ (-η) * (6 * (6 * (50 * θ) ^ 2) * (b₀ * b₁ * b₂)) * (T.card : ℝ)) by ring,
              div_self hne, one_mul]
  · intro pt hpt
    rcases Finset.mem_image.mp hpt with ⟨p, hp, rfl⟩
    have hsub : φ '' (tube δ p ∩ V_cell) ⊆ tube δt (mapTube p) ∩ Vs := by
      rintro y ⟨x, ⟨hxt, hxv⟩, rfl⟩
      exact ⟨hφ_tube p hp ⟨x, hxt, rfl⟩, ⟨x, hxv, rfl⟩⟩
    have h6r_nn : 0 ≤ (6 * r ^ 2)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) (sq_nonneg _))
    calc ENNReal.ofReal ((δ / (50 * θ)) ^ η' * (δ / (50 * θ)) ^ 2)
        = ENNReal.ofReal ((6 * r ^ 2)⁻¹ * (6 * (δ / (50 * θ)) ^ η' * δ ^ 2)) := by
            congr 1; dsimp [r]; ring
      _ = ENNReal.ofReal ((6 * r ^ 2)⁻¹) * ENNReal.ofReal (6 * (δ / (50 * θ)) ^ η' * δ ^ 2) :=
            ENNReal.ofReal_mul h6r_nn
      _ ≤ ENNReal.ofReal ((6 * r ^ 2)⁻¹) * volume (tube δ p ∩ V_cell) := by
            gcongr; exact hshade p hp
      _ = volume (φ '' (tube δ p ∩ V_cell)) := (hφ_vol _).symm
      _ ≤ volume (tube δt (mapTube p) ∩ Vs) := measure_mono hsub
  · rw [hφ_vol V_cell, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    have hfac : (50 * θ) ^ 2 * (6 * r ^ 2)⁻¹ = 1 / 6 := by
      dsimp [r]
      have hne : (50 * θ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hθ.ne')
      rw [show (50 * θ) ^ 2 * (6 * (50 * θ) ^ 2)⁻¹ = ((50 * θ) ^ 2 / (50 * θ) ^ 2) * (1 / 6) by ring,
        div_self hne, one_mul]
    rw [hfac]
    calc ENNReal.ofReal (1 / 6) * volume V_cell
        ≤ 1 * volume V_cell := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
      _ = volume V_cell := one_mul _
  · have hTc_pos : (0 : ℝ) < (T_cell.card : ℝ) := Nat.cast_pos.mpr hTcne.card_pos
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    have hrpow : δ ^ (-η) = (δ ^ η)⁻¹ := Real.rpow_neg hδ.le η
    have hd_pos : 0 < δ ^ η := Real.rpow_pos_of_pos hδ η
    have hne_r : (50 * θ) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) hθ.ne')
    have hne_tc : (T_cell.card : ℝ) ≠ 0 := hTc_pos.ne'
    have hne_t : (T.card : ℝ) ≠ 0 := hT_pos.ne'
    have hne_d : δ ^ η ≠ 0 := hd_pos.ne'
    have hden_ne : 36 * (50 * θ) ^ 2 * (δ ^ η)⁻¹ * (T.card : ℝ) / (T_cell.card : ℝ) ≠ 0 := by
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hne_r) (inv_ne_zero hne_d)) hne_t) hne_tc
    rw [hrpow, div_eq_div_iff hden_ne (mul_ne_zero (by norm_num) hne_t)]
    rw [show (T_cell.card : ℝ) * δ ^ η * (36 * (50 * θ) ^ 2 * (δ ^ η)⁻¹ * (T.card : ℝ) / (T_cell.card : ℝ)) =
      ((T_cell.card : ℝ) / (T_cell.card : ℝ)) * (δ ^ η * (δ ^ η)⁻¹) * ((50 * θ) ^ 2 * (36 * (T.card : ℝ))) by ring,
      div_self hne_tc, mul_inv_cancel₀ hne_d, one_mul, one_mul]

-- 1D 2-shift covering lemma
private lemma exists_shift_1d (W r c : ℝ) (hW : 0 < W) (_hr : 0 ≤ r) (hrW : r < W / 4) :
    ∃ (s : Fin 2) (a : ℤ),
      Icc (c - r) (c + r) ⊆
        Ico ((s.val : ℝ) * (W / 2) + (a : ℝ) * W) ((s.val : ℝ) * (W / 2) + (a : ℝ) * W + W) := by
  let b : ℤ := Int.floor ((c + W / 4) / (W / 2))
  have hb1 : (b : ℝ) ≤ (c + W / 4) / (W / 2) := Int.floor_le _
  have hb2 : (c + W / 4) / (W / 2) < (b : ℝ) + 1 := Int.lt_floor_add_one _
  have hW2 : 0 < W / 2 := by linarith
  rw [le_div_iff₀ hW2] at hb1
  rw [div_lt_iff₀ hW2] at hb2
  let a : ℤ := b / 2
  by_cases hrem : b % 2 = 0
  · have hbeq : b = 2 * a := by omega
    have hbeqR : (b : ℝ) = 2 * (a : ℝ) := by exact_mod_cast hbeq
    rw [hbeqR] at hb1 hb2
    refine ⟨1, a - 1, fun x hx => ?_⟩
    simp only [Fin.val_one, Nat.cast_one, one_mul, Int.cast_sub, Int.cast_one, mem_Ico]
    constructor <;> linarith [hx.1, hx.2]
  · have hbeq : b = 2 * a + 1 := by omega
    have hbeqR : (b : ℝ) = 2 * (a : ℝ) + 1 := by exact_mod_cast hbeq
    rw [hbeqR] at hb1 hb2
    refine ⟨0, a, fun x hx => ?_⟩
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_add, mem_Ico]
    constructor <;> linarith [hx.1, hx.2]

-- Measurability of narrow cap set
private lemma measurableSet_capSet (δ θ : ℝ) (T : Finset (Direction 3 × Space 3))
    (u : Direction 3) {Nset : Set (Space 3)} (hN : MeasurableSet Nset) :
    MeasurableSet (open Classical in
      {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
        2 * ((T.filter fun p => sPerp p.1 u ≤ 2 * θ).filter fun p => x ∈ tube δ p).card}) := by
  classical
  let Tk : Finset (Direction 3 × Space 3) := T.filter fun p => sPerp p.1 u ≤ 2 * θ
  let good : Finset (Finset (Direction 3 × Space 3)) :=
    T.powerset.filter fun A => A.card < 2 * (A.filter fun p => sPerp p.1 u ≤ 2 * θ).card
  let cell : Finset (Direction 3 × Space 3) → Set (Space 3) := fun A =>
    (⋂ p ∈ A, tube δ p) ∩ (⋂ p ∈ T \ A, (tube δ p)ᶜ)
  have heq : {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
      2 * (Tk.filter fun p => x ∈ tube δ p).card} = Nset ∩ ⋃ A ∈ good, cell A := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
    have hfilt : (Tk.filter fun p => x ∈ tube δ p) =
        (T.filter fun p => x ∈ tube δ p).filter (fun p => sPerp p.1 u ≤ 2 * θ) := by
      ext p; simp only [Tk, Finset.mem_filter]; tauto
    constructor
    · rintro ⟨hxN, hlt⟩
      refine ⟨hxN, T.filter (fun p => x ∈ tube δ p), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        rwa [← hfilt]
      · refine ⟨?_, ?_⟩
        · simp only [mem_iInter]
          intro p hp; exact (Finset.mem_filter.mp hp).2
        · simp only [mem_iInter, mem_compl_iff]
          intro p hp hxp
          have hmem := Finset.mem_sdiff.mp hp
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hxp⟩)
    · rintro ⟨hxN, A, hAgood, hxA, hxNA⟩
      have hAeq : A = T.filter (fun p => x ∈ tube δ p) := by
        have hAsub : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hAgood).1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · intro hpA; exact ⟨hAsub hpA, (mem_iInter₂.mp hxA) p hpA⟩
        · rintro ⟨hpT, hpx⟩
          by_contra hpNA
          exact (mem_iInter₂.mp hxNA) p (Finset.mem_sdiff.mpr ⟨hpT, hpNA⟩) hpx
      refine ⟨hxN, ?_⟩
      have hprop := (Finset.mem_filter.mp hAgood).2
      rw [hAeq, ← hfilt] at hprop
      exact hprop
  change MeasurableSet {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
      2 * (Tk.filter fun p => x ∈ tube δ p).card}
  rw [heq]
  refine hN.inter (Finset.measurableSet_biUnion good fun A _ => ?_)
  refine (Finset.measurableSet_biInter A fun p _ => measurableSet_tube δ p).inter ?_
  exact Finset.measurableSet_biInter (T \ A) fun p _ => (measurableSet_tube δ p).compl

private lemma ennreal_le_of_mul_le {c : ℝ} {a b : ℝ≥0∞} (hc : 0 < c)
    (h : ENNReal.ofReal c * a ≤ ENNReal.ofReal c * b) : a ≤ b := by
  have h1 : ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * a) ≤
      ENNReal.ofReal c⁻¹ * (ENNReal.ofReal c * b) := by gcongr
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le),
    inv_mul_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul, one_mul] at h1
  exact h1

-- Step A: Disjoint measurable partition of Nset across direction caps
private lemma narrow_cap_step
    (δ θ η : ℝ) (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3))
    (hVmeas : MeasurableSet V)
    (hN_int : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
      ∫⁻ x in V \ (open Classical in {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
          (T.filter fun p => x ∈ tube δ p).card}),
        ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
    (M : ℕ) (u : Fin M → Direction 3)
    (hcov : ∀ ω : Direction 3, ∃ k : Fin M, sPerp ω (u k) ≤ θ) :
    ∃ Vk : Fin M → Set (Space 3),
      (∀ k, MeasurableSet (Vk k)) ∧
      (∀ k, Vk k ⊆ V) ∧
      Pairwise (Function.onFun Disjoint Vk) ∧
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4) ≤
        ∑ k : Fin M, ∑ p ∈ (open Classical in T.filter fun p => sPerp p.1 (u k) ≤ 2 * θ),
          volume (tube δ p ∩ Vk k) := by
  classical
  let Bset : Set (Space 3) :=
    {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
      2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
        (T.filter fun p => x ∈ tube δ p).card}
  let Nset : Set (Space 3) := V \ Bset
  have hBmeas : MeasurableSet Bset := measurableSet_broadSet δ θ T hVmeas
  have hNmeas : MeasurableSet Nset := hVmeas.diff hBmeas
  let Tk : Fin M → Finset (Direction 3 × Space 3) :=
    fun k => T.filter fun p => sPerp p.1 (u k) ≤ 2 * θ
  let Ek : Fin M → Set (Space 3) := fun k =>
    {x ∈ Nset | (T.filter fun p => x ∈ tube δ p).card <
      2 * ((Tk k).filter fun p => x ∈ tube δ p).card}
  have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k =>
    measurableSet_capSet δ θ T (u k) hNmeas
  have hEk_cover : Nset ⊆ ⋃ k : Fin M, Ek k := by
    intro x hxN
    have hxV : x ∈ V := hxN.1
    have hxNB : x ∉ Bset := hxN.2
    have hnot : ¬ (∀ p₀ ∈ T, x ∈ tube δ p₀ →
        2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
          (T.filter fun p => x ∈ tube δ p).card) := fun h => hxNB ⟨hxV, h⟩
    push Not at hnot
    obtain ⟨p₀, hp₀T, hp₀x, hlt⟩ := hnot
    obtain ⟨k, hk⟩ := hcov p₀.1
    refine mem_iUnion.mpr ⟨k, hxN, ?_⟩
    have hsub : (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ θ) ⊆
        (Tk k).filter fun p => x ∈ tube δ p := by
      intro p hp
      obtain ⟨hpT, hpx, hsp⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, ?_⟩, hpx⟩
      calc sPerp p.1 (u k)
          ≤ sPerp p.1 p₀.1 + sPerp p₀.1 (u k) := sPerp_triangle p.1 p₀.1 (u k)
        _ = sPerp p₀.1 p.1 + sPerp p₀.1 (u k) := by rw [sPerp_symm p.1 p₀.1]
        _ ≤ θ + θ := add_le_add hsp hk
        _ = 2 * θ := by ring
    have hcard_le := Finset.card_le_card hsub
    omega
  let Vk : Fin M → Set (Space 3) := fun k => Ek k \ ⋃ (j : Fin M) (_ : j < k), Ek j
  have hVk_meas : ∀ k, MeasurableSet (Vk k) := fun k =>
    (hEk_meas k).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hEk_meas j)
  have hVk_sub_Ek : ∀ k, Vk k ⊆ Ek k := fun k => sdiff_subset
  have hVk_sub_V : ∀ k, Vk k ⊆ V := fun k _ hx => (hx.1.1).1
  have hVk_disj : Pairwise (Function.onFun Disjoint Vk) := by
    intro i j hij
    change Disjoint (Vk i) (Vk j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hVk_union : (⋃ k : Fin M, Vk k) = Nset := by
    apply Subset.antisymm
    · exact iUnion_subset fun k _ hx => hx.1.1
    · intro x hxN
      have hne : (Finset.univ.filter fun k : Fin M => x ∈ Ek k).Nonempty := by
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hEk_cover hxN)
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      obtain ⟨k₀, hk₀, hmin⟩ := (Finset.univ.filter fun k : Fin M => x ∈ Ek k).exists_min_image
        (fun k => k.val) hne
      refine mem_iUnion.mpr ⟨k₀, (Finset.mem_filter.mp hk₀).2, ?_⟩
      intro hmem
      obtain ⟨j, hjlt, hxj⟩ := mem_iUnion₂.mp hmem
      have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
      exact not_lt_of_ge hle hjlt
  let mult : Space 3 → ℝ≥0∞ := fun x =>
    ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x
  refine ⟨Vk, hVk_meas, hVk_sub_V, hVk_disj, ?_⟩
  have hsplit : ∫⁻ x in Nset, mult x = ∑ k : Fin M, ∫⁻ x in Vk k, mult x := by
    rw [← hVk_union, lintegral_iUnion hVk_meas hVk_disj, tsum_fintype]
  have hterm : ∀ k : Fin M,
      ∫⁻ x in Vk k, mult x ≤ 2 * ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := by
    intro k
    have hpt : ∀ x ∈ Vk k,
        mult x ≤ 2 * ∑ p ∈ Tk k, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x := by
      intro x hx
      have hlt : (T.filter fun p => x ∈ tube δ p).card <
          2 * ((Tk k).filter fun p => x ∈ tube δ p).card := (hVk_sub_Ek k hx).2
      have hsum_card : ∀ (A : Finset (Direction 3 × Space 3)),
          ∑ p ∈ A, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x =
            ((A.filter fun p => x ∈ tube δ p).card : ℝ≥0∞) := by
        intro A
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hxp : x ∈ tube δ p
        · simp [hxp]
        · simp [hxp]
      dsimp [mult]
      rw [hsum_card T, hsum_card (Tk k)]
      have hle_nat : (T.filter fun p => x ∈ tube δ p).card ≤
          2 * ((Tk k).filter fun p => x ∈ tube δ p).card := hlt.le
      exact_mod_cast hle_nat
    calc ∫⁻ x in Vk k, mult x
        ≤ ∫⁻ x in Vk k, (2 * ∑ p ∈ Tk k, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x) :=
          setLIntegral_mono' (hVk_meas k) hpt
      _ = 2 * ∫⁻ x in Vk k, ∑ p ∈ Tk k, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x :=
          lintegral_const_mul 2 (Finset.measurable_sum _ fun p _ =>
            measurable_const.indicator (measurableSet_myTube δ p))
      _ = 2 * ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := by
          congr 1
          rw [lintegral_finsetSum (Tk k)
            (f := fun p x => (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x)
            (fun p _ => measurable_const.indicator (measurableSet_myTube δ p))]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [lintegral_indicator_one (measurableSet_myTube δ p),
            Measure.restrict_apply (measurableSet_myTube δ p)]
  have h2S : ENNReal.ofReal 2 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4) ≤
      ENNReal.ofReal 2 * ∑ k : Fin M, ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := by
    have h2eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4) =
        (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2 by ring, ← h2eq]
    calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2)
        ≤ ∫⁻ x in Nset, mult x := hN_int
      _ = ∑ k : Fin M, ∫⁻ x in Vk k, mult x := hsplit
      _ ≤ ∑ k : Fin M, 2 * ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = 2 * ∑ k : Fin M, ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := (Finset.mul_sum _ _ _).symm
  exact ennreal_le_of_mul_le (by norm_num : (0 : ℝ) < 2) h2S

-- Step B: 4-shift grid pigeonholing for each direction k
private lemma grid_shift_step
    (δ θ : ℝ) (hδ : 0 < δ) (hθ : 0 < θ) (hδ_lt_θ : δ < θ)
    (u : Direction 3) (Tk : Finset (Direction 3 × Space 3)) (Vk : Set (Space 3))
    (hTk_dir : ∀ p ∈ Tk, sPerp p.1 u ≤ 2 * θ) :
    ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Fin 2 × Fin 2),
      U (EuclideanSpace.single (2 : Fin 3) 1) = (u : Space 3) ∧
      let W : ℝ := 12 * θ
      let lo : Fin 2 → ℤ → ℝ := fun si a => (si.val : ℝ) * (W / 2) + (a : ℝ) * W
      let col : (ℤ × ℤ) → Set (Space 3) := fun ab =>
        U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
          z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}
      (∀ ab, MeasurableSet (col ab)) ∧
      Pairwise (Function.onFun Disjoint col) ∧
      ∑ p ∈ Tk, volume (tube δ p ∩ Vk) ≤
        4 * ∑ p ∈ (open Classical in Tk.filter fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ col ab),
          volume (tube δ p ∩ Vk) := by
  classical
  let W : ℝ := 12 * θ
  have hW_pos : 0 < W := by dsimp [W]; positivity
  obtain ⟨U, hUe2⟩ := exists_frame_with_e2 u
  let lo : Fin 2 → ℤ → ℝ := fun si a => (si.val : ℝ) * (W / 2) + (a : ℝ) * W
  let colS : (Fin 2 × Fin 2) → (ℤ × ℤ) → Set (Space 3) := fun s ab =>
    U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
      z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}
  have hcol_meas : ∀ s ab, MeasurableSet (colS s ab) := by
    intro s ab
    have hpre : colS s ab = U.symm ⁻¹'
        {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
          z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)} := by
      ext x
      simp only [colS, mem_image, mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hx; exact ⟨U.symm x, hx, by simp⟩
    rw [hpre]
    have hset : MeasurableSet {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
        z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)} := by
      have hm0 : Measurable (fun z : Space 3 => z 0) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (0 : Fin 3)).measurable
      have hm1 : Measurable (fun z : Space 3 => z 1) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (1 : Fin 3)).measurable
      exact (measurableSet_Ico.preimage hm0).inter (measurableSet_Ico.preimage hm1)
    exact hset.preimage U.symm.continuous.measurable
  have hcol_disj : ∀ s, Pairwise (Function.onFun Disjoint (colS s)) := by
    intro s ab₁ ab₂ hne
    change Disjoint (colS s ab₁) (colS s ab₂)
    rw [Set.disjoint_left]
    rintro x ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
    have hz : z₁ = z₂ := U.injective hzeq.symm
    subst hz
    have h1d : ∀ (si : Fin 2) (a₁ a₂ : ℤ) (y : ℝ),
        y ∈ Ico (lo si a₁) (lo si a₁ + W) → y ∈ Ico (lo si a₂) (lo si a₂ + W) → a₁ = a₂ := by
      intro si a₁ a₂ y h₁ h₂
      have hlt1 : (a₁ : ℝ) < (a₂ : ℝ) + 1 := by
        have hmul : (a₁ : ℝ) * W < ((a₂ : ℝ) + 1) * W := by
          dsimp [lo] at h₁ h₂; linarith [h₁.1, h₂.2]
        exact lt_of_mul_lt_mul_right hmul hW_pos.le
      have hlt2 : (a₂ : ℝ) < (a₁ : ℝ) + 1 := by
        have hmul : (a₂ : ℝ) * W < ((a₁ : ℝ) + 1) * W := by
          dsimp [lo] at h₁ h₂; linarith [h₂.1, h₁.2]
        exact lt_of_mul_lt_mul_right hmul hW_pos.le
      have hle1 : a₁ ≤ a₂ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt1)
      have hle2 : a₂ ≤ a₁ := Int.lt_add_one_iff.mp (by exact_mod_cast hlt2)
      omega
    exact hne (Prod.ext (h1d s.1 ab₁.1 ab₂.1 (z₁ 0) hz₁.1 hz₂.1)
      (h1d s.2 ab₁.2 ab₂.2 (z₁ 1) hz₁.2 hz₂.2))
  have htube_shift : ∀ p ∈ Tk, ∃ (s : Fin 2 × Fin 2) (ab : ℤ × ℤ), tube δ p ⊆ colS s ab := by
    intro p hp
    have hsp : sPerp p.1 u ≤ 2 * θ := hTk_dir p hp
    let w : Space 3 := U.symm (p.1 : Space 3)
    have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [LinearIsometryEquiv.norm_map, dir_norm]
    have hw2_eq : w 2 = ⟪(p.1 : Space 3), (u : Space 3)⟫ := by
      have h1 : w 2 = ⟪w, EuclideanSpace.single (2 : Fin 3) 1⟫ := by
        rw [EuclideanSpace.inner_single_right]; simp
      rw [h1]; dsimp [w]
      rw [← U.inner_map_map, LinearIsometryEquiv.apply_symm_apply, hUe2]
    have hsq_sum : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hw_norm
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hperp_sq : (w 0) ^ 2 + (w 1) ^ 2 ≤ (2 * θ) ^ 2 := by
      have h1 : (w 0) ^ 2 + (w 1) ^ 2 = sPerp p.1 u ^ 2 := by
        rw [sPerp_sq, ← hw2_eq]; linarith
      rw [h1]; exact pow_le_pow_left₀ (sPerp_nonneg _ _) hsp 2
    have hw0 : |w 0| ≤ 2 * θ := by
      have hsq0 : (w 0) ^ 2 ≤ (2 * θ) ^ 2 := by linarith [sq_nonneg (w 1)]
      have hrt := Real.sqrt_le_sqrt hsq0
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * θ)] using hrt
    have hw1 : |w 1| ≤ 2 * θ := by
      have hsq1 : (w 1) ^ 2 ≤ (2 * θ) ^ 2 := by linarith [sq_nonneg (w 0)]
      have hrt := Real.sqrt_le_sqrt hsq1
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * θ)] using hrt
    let c : Space 3 := U.symm p.2
    have hr_lt : 2 * θ + δ < W / 4 := by dsimp [W]; linarith
    obtain ⟨s0, a0, h0⟩ := exists_shift_1d W (2 * θ + δ) (c 0) hW_pos (by positivity) hr_lt
    obtain ⟨s1, a1, h1⟩ := exists_shift_1d W (2 * θ + δ) (c 1) hW_pos (by positivity) hr_lt
    refine ⟨(s0, s1), (a0, a1), fun x hx => ?_⟩
    rcases hx with ⟨t, ht, hdist⟩
    let z : Space 3 := U.symm x
    have hz_err : ‖z - (c + t • w)‖ ≤ δ := by
      dsimp [z, c, w]
      rw [← map_smul, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hdist
    have hz0 : z 0 ∈ Icc (c 0 - (2 * θ + δ)) (c 0 + (2 * θ + δ)) := by
      have hdiff0 : |z 0 - (c 0 + t * w 0)| ≤ δ := by
        have := (PiLp.norm_apply_le (z - (c + t • w)) 0).trans hz_err
        simpa [Real.norm_eq_abs] using this
      have htw0 : |t * w 0| ≤ 2 * θ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |w 0| ≤ 1 * (2 * θ) := mul_le_mul ht.2 hw0 (abs_nonneg _) zero_le_one
          _ = 2 * θ := one_mul _
      have h1' := abs_le.mp hdiff0
      have h2' := abs_le.mp htw0
      exact ⟨by linarith, by linarith⟩
    have hz1 : z 1 ∈ Icc (c 1 - (2 * θ + δ)) (c 1 + (2 * θ + δ)) := by
      have hdiff1 : |z 1 - (c 1 + t * w 1)| ≤ δ := by
        have := (PiLp.norm_apply_le (z - (c + t • w)) 1).trans hz_err
        simpa [Real.norm_eq_abs] using this
      have htw1 : |t * w 1| ≤ 2 * θ := by
        rw [abs_mul, abs_of_nonneg ht.1]
        calc t * |w 1| ≤ 1 * (2 * θ) := mul_le_mul ht.2 hw1 (abs_nonneg _) zero_le_one
          _ = 2 * θ := one_mul _
      have h1' := abs_le.mp hdiff1
      have h2' := abs_le.mp htw1
      exact ⟨by linarith, by linarith⟩
    exact ⟨z, ⟨h0 hz0, h1 hz1⟩, by dsimp [z]; simp⟩
  let Tks : (Fin 2 × Fin 2) → Finset (Direction 3 × Space 3) := fun s =>
    Tk.filter fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ colS s ab
  obtain ⟨s_best, _, hs_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 2))
    (fun s => ∑ p ∈ Tks s, volume (tube δ p ∩ Vk)) Finset.univ_nonempty
  refine ⟨U, s_best, hUe2, hcol_meas s_best, hcol_disj s_best, ?_⟩
  calc ∑ p ∈ Tk, volume (tube δ p ∩ Vk)
      ≤ ∑ p ∈ Tk, ∑ s : Fin 2 × Fin 2, if p ∈ Tks s then volume (tube δ p ∩ Vk) else 0 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨s, ab, hab⟩ := htube_shift p hp
        have hps : p ∈ Tks s := Finset.mem_filter.mpr ⟨hp, ab, hab⟩
        calc volume (tube δ p ∩ Vk)
            = if p ∈ Tks s then volume (tube δ p ∩ Vk) else 0 := (if_pos hps).symm
          _ ≤ ∑ s' : Fin 2 × Fin 2, if p ∈ Tks s' then volume (tube δ p ∩ Vk) else 0 :=
              Finset.single_le_sum (f := fun s' => if p ∈ Tks s' then volume (tube δ p ∩ Vk) else 0)
                (fun _ _ => bot_le) (Finset.mem_univ s)
    _ = ∑ s : Fin 2 × Fin 2, ∑ p ∈ Tk, if p ∈ Tks s then volume (tube δ p ∩ Vk) else 0 :=
        Finset.sum_comm
    _ = ∑ s : Fin 2 × Fin 2, ∑ p ∈ Tks s, volume (tube δ p ∩ Vk) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext p
        simp only [Finset.mem_filter, Tks]
        tauto
    _ ≤ ∑ _s : Fin 2 × Fin 2, ∑ p ∈ Tks s_best, volume (tube δ p ∩ Vk) :=
        Finset.sum_le_sum fun s _ => hs_max s (Finset.mem_univ s)
    _ = 4 * ∑ p ∈ Tks s_best, volume (tube δ p ∩ Vk) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        norm_num

-- Main proof of H3
private theorem main_H3 : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  classical
  intro α hα0 hα1 η' hη' ηₘ hηₘ
  let η : ℝ := min ηₘ ((1 - α) * η' / 2)
  have hη_pos : 0 < η := lt_min hηₘ (by positivity)
  have hη_le : η ≤ ηₘ := min_le_left _ _
  have hη_half : η ≤ (1 - α) * η' / 2 := min_le_right _ _
  let β : ℝ := (1 - α) * η' - η
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  obtain ⟨d₁, hd₁, hd₁_le⟩ := exists_rpow_le_pos hα0 (show (0 : ℝ) < 1 / 50 by norm_num)
  obtain ⟨d₂, hd₂, hd₂_le⟩ := exists_rpow_le_pos hβ_pos (show (0 : ℝ) < 1 / (6 * 31000 * 32) by norm_num)
  let δ₀ : ℝ := min (1 / 2) (min d₁ d₂)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min hd₁ hd₂)
  refine ⟨η, hη_pos, hη_le, δ₀, hδ₀_pos, 1 / 18432, by norm_num, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne hTbd hWolff _hShade hN_int
  have hδ_half : δ ≤ 1 / 2 := hδle.trans (min_le_left _ _)
  have hδ_d1 : δ ≤ d₁ := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_d2 : δ ≤ d₂ := (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  let θ : ℝ := δ ^ α
  have hθ_pos : 0 < θ := Real.rpow_pos_of_pos hδpos α
  have hθ_le : θ ≤ 1 / 50 := hd₁_le δ hδpos hδ_d1
  have hδ_lt_θ : δ < θ := by
    have h1 : δ < 1 := by linarith
    have := Real.rpow_lt_rpow_of_exponent_gt hδpos h1 hα1
    simpa [Real.rpow_one, θ] using this
  let δt : ℝ := δ / (50 * θ)
  have hδt_pos : 0 < δt := by dsimp [δt]; positivity
  have hδt_le_pow : δt ≤ δ ^ (1 - α) := by
    dsimp [δt, θ]
    rw [Real.rpow_sub hδpos, Real.rpow_one, div_le_div_iff₀ (by positivity) hθ_pos]
    nlinarith
  have hδt_rpow_le : δt ^ η' ≤ δ ^ η / (6 * 31000 * 32) := by
    calc δt ^ η'
        ≤ (δ ^ (1 - α)) ^ η' := Real.rpow_le_rpow hδt_pos.le hδt_le_pow hη'.le
      _ = δ ^ ((1 - α) * η') := (Real.rpow_mul hδpos.le _ _).symm
      _ = δ ^ (η + β) := by congr 1; dsimp [β]; ring
      _ = δ ^ η * δ ^ β := Real.rpow_add hδpos η β
      _ ≤ δ ^ η * (1 / (6 * 31000 * 32)) :=
            mul_le_mul_of_nonneg_left (hd₂_le δ hδpos hδ_d2) (Real.rpow_nonneg hδpos.le _)
      _ = δ ^ η / (6 * 31000 * 32) := by ring
  -- Step A: Direction net and disjoint measurable partition of Nset
  obtain ⟨M, u, hcov, hov⟩ := exists_direction_net θ hθ_pos hθ_le
  let Tk : Fin M → Finset (Direction 3 × Space 3) :=
    fun k => T.filter fun p => sPerp p.1 (u k) ≤ 2 * θ
  obtain ⟨Vk, hVk_meas, hVk_sub_V, hVk_disj, hStepA⟩ :=
    narrow_cap_step δ θ η T V hVmeas hN_int M u hcov
  -- Step B: 4-shift grid pigeonholing for each direction k
  let W : ℝ := 12 * θ
  let lo : Fin 2 → ℤ → ℝ := fun si a => (si.val : ℝ) * (W / 2) + (a : ℝ) * W
  have hGrid : ∀ k : Fin M,
      ∃ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (s : Fin 2 × Fin 2),
        U (EuclideanSpace.single (2 : Fin 3) 1) = (u k : Space 3) ∧
        (∀ ab : ℤ × ℤ, MeasurableSet (U '' {z : Space 3 |
          z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
          z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)})) ∧
        Pairwise (Function.onFun Disjoint fun ab : ℤ × ℤ =>
          U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
            z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}) ∧
        ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) ≤
          4 * ∑ p ∈ (Tk k).filter (fun p => ∃ ab : ℤ × ℤ,
            tube δ p ⊆ U '' {z : Space 3 | z 0 ∈ Ico (lo s.1 ab.1) (lo s.1 ab.1 + W) ∧
              z 1 ∈ Ico (lo s.2 ab.2) (lo s.2 ab.2 + W)}),
            volume (tube δ p ∩ Vk k) := fun k =>
    grid_shift_step δ θ hδpos hθ_pos hδ_lt_θ (u k) (Tk k) (Vk k)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  let Uk : Fin M → (Space 3 ≃ₗᵢ[ℝ] Space 3) := fun k => (hGrid k).choose
  let sk : Fin M → (Fin 2 × Fin 2) := fun k => (hGrid k).choose_spec.choose
  let col : Fin M → (ℤ × ℤ) → Set (Space 3) := fun k ab =>
    Uk k '' {z : Space 3 | z 0 ∈ Ico (lo (sk k).1 ab.1) (lo (sk k).1 ab.1 + W) ∧
      z 1 ∈ Ico (lo (sk k).2 ab.2) (lo (sk k).2 ab.2 + W)}
  have hUk_e2 : ∀ k, Uk k (EuclideanSpace.single (2 : Fin 3) 1) = (u k : Space 3) :=
    fun k => (hGrid k).choose_spec.choose_spec.1
  have hcol_meas : ∀ k ab, MeasurableSet (col k ab) :=
    fun k => (hGrid k).choose_spec.choose_spec.2.1
  have hcol_disj : ∀ k, Pairwise (Function.onFun Disjoint (col k)) :=
    fun k => (hGrid k).choose_spec.choose_spec.2.2.1
  have hStepB_k : ∀ k : Fin M,
      ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) ≤
        4 * ∑ p ∈ (Tk k).filter (fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab),
          volume (tube δ p ∩ Vk k) :=
    fun k => (hGrid k).choose_spec.choose_spec.2.2.2
  let Tks : Fin M → Finset (Direction 3 × Space 3) := fun k =>
    (Tk k).filter fun p => ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab
  have hStepB : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤
      ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) := by
    have h4S : ENNReal.ofReal 4 * ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) ≤
        ENNReal.ofReal 4 * ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) := by
      have h4eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        show (4 : ℝ) * ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) =
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / 4 by ring, ← h4eq]
      calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 4)
          ≤ ∑ k : Fin M, ∑ p ∈ Tk k, volume (tube δ p ∩ Vk k) := hStepA
        _ ≤ ∑ k : Fin M, 4 * ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) :=
            Finset.sum_le_sum fun k _ => hStepB_k k
        _ = 4 * ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) :=
            (Finset.mul_sum _ _ _).symm
    exact ennreal_le_of_mul_le (by norm_num : (0 : ℝ) < 4) h4S
  -- Step C: Heavy-tube pruning and double-counting
  let thresh : ℝ := 6 * δt ^ η' * δ ^ 2
  let Theavy : Fin M → Finset (Direction 3 × Space 3) := fun k =>
    (Tks k).filter fun p => ENNReal.ofReal thresh ≤ volume (tube δ p ∩ Vk k)
  let Tlight : Fin M → Finset (Direction 3 × Space 3) := fun k =>
    (Tks k).filter fun p => ¬ (ENNReal.ofReal thresh ≤ volume (tube δ p ∩ Vk k))
  have hcard_Tk_sum : (∑ k : Fin M, (Tk k).card) ≤ 31000 * T.card := by
    have hswap : ∑ k : Fin M, (Tk k).card =
        ∑ p ∈ T, (Finset.univ.filter fun k : Fin M => sPerp p.1 (u k) ≤ 2 * θ).card := by
      simp only [Tk, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    calc ∑ p ∈ T, (Finset.univ.filter fun k : Fin M => sPerp p.1 (u k) ≤ 2 * θ).card
        ≤ ∑ _p ∈ T, 31000 := Finset.sum_le_sum fun p _ => hov p.1
      _ = 31000 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hlight_le : ∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k) ≤
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) := by
    have h1 : ∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k) ≤
        ∑ k : Fin M, ((Tlight k).card : ℝ≥0∞) * ENNReal.ofReal thresh := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)
          ≤ ∑ _p ∈ Tlight k, ENNReal.ofReal thresh := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hlt : volume (tube δ p ∩ Vk k) < ENNReal.ofReal thresh :=
              lt_of_not_ge (Finset.mem_filter.mp hp).2
            exact hlt.le
        _ = ((Tlight k).card : ℝ≥0∞) * ENNReal.ofReal thresh := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ k : Fin M, (Tlight k).card ≤ 31000 * T.card := by
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) hcard_Tk_sum
      exact Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    calc ∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)
        ≤ (∑ k : Fin M, ((Tlight k).card : ℝ≥0∞)) * ENNReal.ofReal thresh := by
          rw [Finset.sum_mul]; exact h1
      _ = ((∑ k : Fin M, (Tlight k).card : ℕ) : ℝ≥0∞) * ENNReal.ofReal thresh := by
          rw [Nat.cast_sum]
      _ ≤ ((31000 * T.card : ℕ) : ℝ≥0∞) * ENNReal.ofReal thresh := by
          gcongr
      _ = ENNReal.ofReal (((31000 * T.card : ℕ) : ℝ) * thresh) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) := by
          apply ENNReal.ofReal_le_ofReal
          push_cast
          dsimp [thresh]
          have hTnn : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
          have hd2nn : 0 ≤ δ ^ 2 := sq_nonneg δ
          have hstep : 31000 * (6 * δt ^ η') ≤ δ ^ η / 32 := by linarith [hδt_rpow_le]
          calc (31000 : ℝ) * (T.card : ℝ) * (6 * δt ^ η' * δ ^ 2)
              = (T.card : ℝ) * ((31000 * (6 * δt ^ η')) * δ ^ 2) := by ring
            _ ≤ (T.card : ℝ) * ((δ ^ η / 32) * δ ^ 2) := by gcongr
            _ = (T.card : ℝ) * (δ ^ η * δ ^ 2) / 32 := by ring
  have hsplit_hl : ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) =
      (∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)) +
      (∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hheavy_int : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) ≤
      ∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k) := by
    have hsum_le : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) ≤
        (∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)) +
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) := by
      have hnn32 : 0 ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) / 32 :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hδpos.le _) (sq_nonneg _))) (by norm_num)
      have h2x : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) +
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 32) =
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16) := by
        rw [← ENNReal.ofReal_add hnn32 hnn32]; congr 1; ring
      rw [h2x]
      calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 16)
          ≤ ∑ k : Fin M, ∑ p ∈ Tks k, volume (tube δ p ∩ Vk k) := hStepB
        _ = (∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)) +
            (∑ k : Fin M, ∑ p ∈ Tlight k, volume (tube δ p ∩ Vk k)) := hsplit_hl
        _ ≤ _ := by gcongr
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum_le
  have hheavy_card : (T.card : ℝ) * δ ^ η / 256 ≤ ∑ k : Fin M, ((Theavy k).card : ℝ) := by
    have hvol_ub : ∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k) ≤
        ENNReal.ofReal ((∑ k : Fin M, ((Theavy k).card : ℝ)) * (8 * δ ^ 2)) := by
      calc ∑ k : Fin M, ∑ p ∈ Theavy k, volume (tube δ p ∩ Vk k)
          ≤ ∑ k : Fin M, ∑ _p ∈ Theavy k, ENNReal.ofReal (8 * δ ^ 2) := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun p _ => ?_
            exact (measure_mono inter_subset_left).trans (volume_tube_le δ hδpos hδ_half p)
        _ = ∑ k : Fin M, ((Theavy k).card : ℝ≥0∞) * ENNReal.ofReal (8 * δ ^ 2) := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (∑ k : Fin M, ((Theavy k).card : ℝ≥0∞)) * ENNReal.ofReal (8 * δ ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ = (∑ k : Fin M, ENNReal.ofReal ((Theavy k).card : ℝ)) * ENNReal.ofReal (8 * δ ^ 2) := by
            congr 1; exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_natCast _).symm
        _ = ENNReal.ofReal (∑ k : Fin M, ((Theavy k).card : ℝ)) * ENNReal.ofReal (8 * δ ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Nat.cast_nonneg _)]
        _ = ENNReal.ofReal ((∑ k : Fin M, ((Theavy k).card : ℝ)) * (8 * δ ^ 2)) :=
            (ENNReal.ofReal_mul (Finset.sum_nonneg fun k _ => Nat.cast_nonneg _)).symm
    have hd2_pos : 0 < 8 * δ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hδpos)
    have hrhs_nn : 0 ≤ (∑ k : Fin M, ((Theavy k).card : ℝ)) * (8 * δ ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hd2_pos.le
    have hreal := (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (hheavy_int.trans hvol_ub)
    have hlhs_eq : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 32 =
        ((T.card : ℝ) * δ ^ η / 256) * (8 * δ ^ 2) := by ring
    rw [hlhs_eq] at hreal
    exact le_of_mul_le_mul_right hreal hd2_pos
  -- Step D: Partition Theavy k by cell and rescale each active cell
  let cellOf : Fin M → (Direction 3 × Space 3) → (ℤ × ℤ) := fun k p =>
    if h : ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab then h.choose else (0, 0)
  have hcellOf_spec : ∀ k (p : Direction 3 × Space 3), p ∈ Theavy k →
      tube δ p ⊆ col k (cellOf k p) := by
    intro k p hp
    have hex : ∃ ab : ℤ × ℤ, tube δ p ⊆ col k ab :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    dsimp [cellOf]
    rw [dif_pos hex]
    exact hex.choose_spec
  let Cells : Fin M → Finset (ℤ × ℤ) := fun k => (Theavy k).image (cellOf k)
  let Tcell : Fin M → (ℤ × ℤ) → Finset (Direction 3 × Space 3) := fun k ab =>
    (Theavy k).filter fun p => cellOf k p = ab
  have hTcell_sum : ∀ k, ∑ ab ∈ Cells k, (Tcell k ab).card = (Theavy k).card := by
    intro k
    have hpart : Theavy k = (Cells k).biUnion (Tcell k) := by
      ext p
      simp only [Finset.mem_biUnion, Cells, Tcell, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hp; exact ⟨cellOf k p, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    conv_rhs => rw [hpart]
    rw [Finset.card_biUnion]
    intro ab₁ _ ab₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  let Active : Finset (Fin M × (ℤ × ℤ)) :=
    Finset.univ.biUnion fun k : Fin M => (Cells k).image fun ab => (k, ab)
  have hActive_mem : ∀ k ab, (k, ab) ∈ Active ↔ ab ∈ Cells k := by
    intro k ab
    simp only [Active, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k', ab', hab', heq⟩
      have hk : k' = k := (Prod.mk.inj heq).1
      have hab : ab' = ab := (Prod.mk.inj heq).2
      subst hk; subst hab; exact hab'
    · intro hab; exact ⟨k, ab, hab, rfl⟩
  have hcell_res : ∀ (x : Active),
      ∃ (Ts_x : Finset (Direction 3 × Space 3)) (Vs_x : Set (Space 3)) (K_x : ℝ),
        MeasurableSet Vs_x ∧ Ts_x.Nonempty ∧ 1 ≤ K_x ∧
        (∀ p ∈ Ts_x, ‖p.2‖ ≤ 1) ∧ cwa δt K_x Ts_x ∧
        (∀ p ∈ Ts_x, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs_x)) ∧
        ENNReal.ofReal ((50 * θ) ^ 2) * volume Vs_x ≤ volume (Vk x.1.1 ∩ col x.1.1 x.1.2) ∧
        ((Tcell x.1.1 x.1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) = (50 * θ) ^ 2 / K_x := by
    rintro ⟨⟨k, ab⟩, hx⟩
    have hab : ab ∈ Cells k := (hActive_mem k ab).mp hx
    have hTc_ne : (Tcell k ab).Nonempty := by
      rcases Finset.mem_image.mp hab with ⟨p, hp, rfl⟩
      exact ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hTc_sub : Tcell k ab ⊆ T :=
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    have hVcell_meas : MeasurableSet (Vk k ∩ col k ab) :=
      (hVk_meas k).inter (hcol_meas k ab)
    have hbd_c : ∀ p ∈ Tcell k ab, ‖p.2‖ ≤ 2 := fun p hp => hTbd p (hTc_sub hp)
    have hdir_c : ∀ p ∈ Tcell k ab, sPerp p.1 (u k) ≤ 2 * θ := fun p hp => by
      have hp1 : p ∈ Theavy k := (Finset.mem_filter.mp hp).1
      have hp2 : p ∈ Tks k := (Finset.mem_filter.mp hp1).1
      have hp3 : p ∈ Tk k := (Finset.mem_filter.mp hp2).1
      exact (Finset.mem_filter.mp hp3).2
    have hcol_c : ∀ p ∈ Tcell k ab, tube δ p ⊆ Uk k '' {z : Space 3 |
        z 0 ∈ Ico (lo (sk k).1 ab.1) (lo (sk k).1 ab.1 + 12 * θ) ∧
        z 1 ∈ Ico (lo (sk k).2 ab.2) (lo (sk k).2 ab.2 + 12 * θ)} := by
      intro p hp
      have hp1 : p ∈ Theavy k := (Finset.mem_filter.mp hp).1
      have hp_eq : cellOf k p = ab := (Finset.mem_filter.mp hp).2
      have hsub := hcellOf_spec k p hp1
      rw [hp_eq] at hsub
      exact hsub
    have hshade_c : ∀ p ∈ Tcell k ab,
        ENNReal.ofReal (6 * (δ / (50 * θ)) ^ η' * δ ^ 2) ≤
          volume (tube δ p ∩ (Vk k ∩ col k ab)) := by
      intro p hp
      have hp1 : p ∈ Theavy k := (Finset.mem_filter.mp hp).1
      have hsh : ENNReal.ofReal thresh ≤ volume (tube δ p ∩ Vk k) := (Finset.mem_filter.mp hp1).2
      have hinter : tube δ p ∩ (Vk k ∩ col k ab) = tube δ p ∩ Vk k := by
        ext x
        simp only [mem_inter_iff]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hcol_c p hp h1⟩⟩
      rw [hinter]
      exact hsh
    obtain ⟨Ts_x, Vs_x, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      rescale_cell δ θ η η' hδpos hδ_half hθ_pos hθ_le T hTne hWolff
        (u k) (Uk k) (hUk_e2 k) (lo (sk k).1 ab.1) (lo (sk k).2 ab.2)
        (Tcell k ab) hTc_sub hTc_ne (Vk k ∩ col k ab) hVcell_meas
        hbd_c hdir_c hcol_c hshade_c
    exact ⟨Ts_x, Vs_x, 36 * (50 * θ) ^ 2 * δ ^ (-η) * (T.card : ℝ) / ((Tcell k ab).card : ℝ),
      h1, h2, h3, h4, h5, h6, h7, h8.symm⟩
  let m : ℕ := Fintype.card Active
  let eA : Fin m ≃ Active := (Fintype.equivFin Active).symm
  let Ts : Fin m → Finset (Direction 3 × Space 3) := fun j => (hcell_res (eA j)).choose
  let Vs : Fin m → Set (Space 3) := fun j => (hcell_res (eA j)).choose_spec.choose
  let Ks : Fin m → ℝ := fun j => (hcell_res (eA j)).choose_spec.choose_spec.choose
  have hspec : ∀ j : Fin m,
      MeasurableSet (Vs j) ∧ (Ts j).Nonempty ∧ 1 ≤ Ks j ∧
      (∀ p ∈ Ts j, ‖p.2‖ ≤ 1) ∧ cwa δt (Ks j) (Ts j) ∧
      (∀ p ∈ Ts j, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs j)) ∧
      ENNReal.ofReal ((50 * θ) ^ 2) * volume (Vs j) ≤
        volume (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) ∧
      ((Tcell (eA j).1.1 (eA j).1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) =
        (50 * θ) ^ 2 / Ks j :=
    fun j => (hcell_res (eA j)).choose_spec.choose_spec.choose_spec
  refine ⟨m, Ts, Vs, Ks, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨h1, h2, h3, h4, h5, h6, _, _⟩ := hspec j
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · have hdisj_j : Pairwise (Function.onFun Disjoint fun j : Fin m =>
        Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) := by
      intro j₁ j₂ hne
      change Disjoint (Vk (eA j₁).1.1 ∩ col (eA j₁).1.1 (eA j₁).1.2)
        (Vk (eA j₂).1.1 ∩ col (eA j₂).1.1 (eA j₂).1.2)
      have hneA : (eA j₁).1 ≠ (eA j₂).1 := fun h => hne (eA.injective (Subtype.ext h))
      by_cases hk : (eA j₁).1.1 = (eA j₂).1.1
      · have hab : (eA j₁).1.2 ≠ (eA j₂).1.2 := fun h => hneA (Prod.ext hk h)
        rw [hk]
        exact (hcol_disj (eA j₂).1.1 hab).mono inter_subset_right inter_subset_right
      · exact (hVk_disj hk).mono inter_subset_left inter_subset_left
    have hmeas_j : ∀ j : Fin m, MeasurableSet (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) :=
      fun j => (hVk_meas _).inter (hcol_meas _ _)
    calc ∑ j : Fin m, ENNReal.ofReal ((50 * θ) ^ 2) * volume (Vs j)
        ≤ ∑ j : Fin m, volume (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2) :=
          Finset.sum_le_sum fun j _ => (hspec j).2.2.2.2.2.2.1
      _ = volume (⋃ j : Fin m, (Vk (eA j).1.1 ∩ col (eA j).1.1 (eA j).1.2)) := by
          rw [measure_iUnion hdisj_j hmeas_j, tsum_fintype]
      _ ≤ volume V := measure_mono (iUnion_subset fun j => inter_subset_left.trans (hVk_sub_V _))
  · have hsum_eq : ∑ j : Fin m, (50 * θ) ^ 2 / Ks j =
        ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) := by
      calc ∑ j : Fin m, (50 * θ) ^ 2 / Ks j
          = ∑ j : Fin m, ((Tcell (eA j).1.1 (eA j).1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) :=
            Finset.sum_congr rfl fun j _ => (hspec j).2.2.2.2.2.2.2.symm
        _ = ∑ x : Active, ((Tcell x.1.1 x.1.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) :=
            Fintype.sum_equiv eA _ _ (fun _ => rfl)
        _ = ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) :=
            Finset.sum_coe_sort Active (fun x => ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)))
    have hActive_sum : ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) =
        ∑ k : Fin M, ((Theavy k).card : ℝ) := by
      rw [show Active = Finset.univ.biUnion (fun k : Fin M => (Cells k).image fun ab => (k, ab)) from rfl]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image (fun ab₁ _ ab₂ _ h => (Prod.mk.inj h).2)]
        exact_mod_cast hTcell_sum k
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    rw [hsum_eq]
    have hfactor : ∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ) * δ ^ η / (36 * (T.card : ℝ)) =
        (∑ x ∈ Active, ((Tcell x.1 x.2).card : ℝ)) * (δ ^ η / (36 * (T.card : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor, hActive_sum]
    have h2eta : δ ^ (2 * η) = δ ^ η * δ ^ η := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [h2eta]
    have hfac_nn : 0 ≤ δ ^ η / (36 * (T.card : ℝ)) :=
      div_nonneg (Real.rpow_nonneg hδpos.le _) (mul_nonneg (by norm_num) hT_pos.le)
    calc (1 / 18432 : ℝ) * (δ ^ η * δ ^ η)
        ≤ (1 / 9216 : ℝ) * (δ ^ η * δ ^ η) := by
          have : 0 ≤ δ ^ η * δ ^ η :=
            mul_nonneg (Real.rpow_nonneg hδpos.le _) (Real.rpow_nonneg hδpos.le _)
          linarith
      _ = ((T.card : ℝ) * δ ^ η / 256) * (δ ^ η / (36 * (T.card : ℝ))) := by
          rw [show ((T.card : ℝ) * δ ^ η / 256) * (δ ^ η / (36 * (T.card : ℝ))) =
            ((T.card : ℝ) / (T.card : ℝ)) * ((1 / 9216 : ℝ) * (δ ^ η * δ ^ η)) by ring,
            div_self hT_pos.ne', one_mul]
      _ ≤ (∑ k : Fin M, ((Theavy k).card : ℝ)) * (δ ^ η / (36 * (T.card : ℝ))) :=
          mul_le_mul_of_nonneg_right hheavy_card hfac_nn

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3.main_H3
