import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Elementary proof of `OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1.H2`:
for every prime `p = 2 * M + 1` with `M >= 50000` and `p % 3 = 1`, the small-modulus dual
tangent sum over `1 <= K < 15` (`k = 2 * K + 1 in {3, 5, ..., 29}`) satisfies
`-(3 / 2) * p <= B_small(M)`.

Because `p % 3 = 1`, the `K = 1` (`k = 3`) term equals
`2 * (cot(3 * pi / (2 * p)) / 3) * tan(pi / 3) >= 0`.
For each `2 <= K < 15`, primality of `p > k` implies that folding `(p * (j + 1)) % k` into
`{1, ..., K}` is injective, so `|sum_{j < K} tan(pi * p * (j + 1) / k)| <= (2 * k / pi) * H_odd(K)`.
Together with `cot(pi * k / (2 * p)) <= 2 * p / (pi * k)`, this bounds the `2 <= K < 15`
contribution in magnitude by `(8 * p / pi^2) * sum_{K = 2}^{14} H_odd(K) / (2 * K + 1) < (3 / 2) * p`.
-/

open Finset

namespace OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H2

private noncomputable def H_odd (N : ℕ) : ℝ :=
  ∑ s ∈ range N, (1 : ℝ) / ((2 * s + 1 : ℕ) : ℝ)

private lemma cot_nonneg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    0 ≤ Real.cot x := by
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx1⟩
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg hcos.le hsin.le

private lemma cot_le_inv {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.pi / 2) :
    Real.cot x ≤ 1 / x := by
  have hle : x ≤ Real.tan x := Real.le_tan hx0.le hx1
  rw [← Real.tan_inv_eq_cot, ← one_div]
  exact one_div_le_one_div_of_le hx0 hle

private lemma tan_mod_nat (N k : ℕ) (hk : 0 < k) :
    Real.tan (Real.pi * (N : ℝ) / (k : ℝ)) = Real.tan (Real.pi * ((N % k : ℕ) : ℝ) / (k : ℝ)) := by
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcast : (N : ℝ) = ((N % k : ℕ) : ℝ) + (k : ℝ) * ((N / k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div N k).symm
  have harg : Real.pi * (N : ℝ) / (k : ℝ) =
      Real.pi * ((N % k : ℕ) : ℝ) / (k : ℝ) + ((N / k : ℕ) : ℝ) * Real.pi := by
    rw [hcast]; field_simp [hkR]
  rw [harg, Real.tan_add_nat_mul_pi]

private lemma tan_pi_sub (x : ℝ) : Real.tan (Real.pi - x) = -Real.tan x := by
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_pi_sub, Real.cos_pi_sub, div_neg]

private lemma tan_eq_cot_pi_div_two_sub (x : ℝ) : Real.tan x = Real.cot (Real.pi / 2 - x) := by
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

private lemma tan_sum_abs_le (p K : ℕ) (hp : p.Prime) (hK : 1 ≤ K) (hkp : 2 * K + 1 < p) :
    |∑ j ∈ range K, Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))| ≤
      (2 * ((2 * K + 1 : ℕ) : ℝ) / Real.pi) * H_odd K := by
  set k := 2 * K + 1
  have hk : 0 < k := by omega
  have hcop : Nat.Coprime p k :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)
  let fold : ℕ → ℕ := fun j =>
    let r := (p * (j + 1)) % k
    if 2 * r < k then r else k - r
  have hmem : ∀ j ∈ range K, fold j ∈ Ico 1 (K + 1) := by
    intro j hj
    have hjK : j < K := mem_range.mp hj
    set r := (p * (j + 1)) % k
    have hr_lt : r < k := Nat.mod_lt _ hk
    have hr_pos : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hdvd : k ∣ p * (j + 1) := Nat.dvd_of_mod_eq_zero hz
      have hdvd2 : k ∣ j + 1 := hcop.symm.dvd_of_dvd_mul_left hdvd
      have hle : k ≤ j + 1 := Nat.le_of_dvd (by omega) hdvd2
      omega
    dsimp only [fold]
    rw [mem_Ico]
    split_ifs with h2r <;> omega
  have hinj : Set.InjOn fold (range K) := by
    intro j1 hj1 j2 hj2 heq
    have hj1K : j1 < K := mem_range.mp hj1
    have hj2K : j2 < K := mem_range.mp hj2
    set r1 := (p * (j1 + 1)) % k
    set r2 := (p * (j2 + 1)) % k
    have hr1 : r1 < k := Nat.mod_lt _ hk
    have hr2 : r2 < k := Nat.mod_lt _ hk
    have hcases : r1 = r2 ∨ r1 + r2 = k := by
      dsimp only [fold] at heq
      split_ifs at heq with c1 c2 <;> omega
    rcases hcases with hsame | hsum
    · have hmod : p * (j1 + 1) ≡ p * (j2 + 1) [MOD k] := hsame
      have hcancel : j1 + 1 ≡ j2 + 1 [MOD k] :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      change (j1 + 1) % k = (j2 + 1) % k at hcancel
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hcancel
      omega
    · have hdvd : k ∣ p * (j1 + 1) + p * (j2 + 1) := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        change (r1 + r2) % k = 0
        rw [hsum, Nat.mod_self]
      have hdvd' : k ∣ p * (j1 + j2 + 2) := by
        simpa only [show p * (j1 + 1) + p * (j2 + 1) = p * (j1 + j2 + 2) by ring] using hdvd
      have hdvd2 : k ∣ j1 + j2 + 2 := hcop.symm.dvd_of_dvd_mul_left hdvd'
      have hle : k ≤ j1 + j2 + 2 := Nat.le_of_dvd (by omega) hdvd2
      omega
  have habs_eq : ∀ j ∈ range K,
      |Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))| =
        Real.tan (Real.pi * (fold j : ℝ) / (k : ℝ)) := by
    intro j hj
    have hfm := mem_Ico.mp (hmem j hj)
    have hmul : Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ) =
        Real.pi * ((p * (j + 1) : ℕ) : ℝ) / (k : ℝ) := by push_cast; ring
    rw [hmul, tan_mod_nat (p * (j + 1)) k hk]
    set r := (p * (j + 1)) % k
    have hr_lt : r < k := Nat.mod_lt _ hk
    have htan_nn : ∀ u : ℕ, 1 ≤ u → u ≤ K → 0 ≤ Real.tan (Real.pi * (u : ℝ) / (k : ℝ)) := by
      intro u hu1 huK
      have harg_pos : 0 < Real.pi * (u : ℝ) / (k : ℝ) := by positivity
      have harg_lt : Real.pi * (u : ℝ) / (k : ℝ) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have : 2 * (u : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 * u < k by omega)
        nlinarith [Real.pi_pos]
      exact (Real.tan_pos_of_pos_of_lt_pi_div_two harg_pos harg_lt).le
    dsimp only [fold]
    split_ifs with h2r
    · exact abs_of_nonneg (htan_nn r (by dsimp [fold] at hfm; rw [if_pos h2r] at hfm; exact hfm.1)
        (by dsimp [fold] at hfm; rw [if_pos h2r] at hfm; omega))
    · have hsub : Real.pi * (r : ℝ) / (k : ℝ) = Real.pi - Real.pi * ((k - r : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hr_lt.le]
        have hkR : (k : ℝ) ≠ 0 := by positivity
        field_simp [hkR]; ring
      rw [hsub, tan_pi_sub, abs_neg]
      exact abs_of_nonneg (htan_nn (k - r) (by dsimp [fold] at hfm; rw [if_neg h2r] at hfm; exact hfm.1)
        (by dsimp [fold] at hfm; rw [if_neg h2r] at hfm; omega))
  have h1 : |∑ j ∈ range K, Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))| ≤
      ∑ u ∈ Ico 1 (K + 1), Real.tan (Real.pi * (u : ℝ) / (k : ℝ)) := by
    calc
      |∑ j ∈ range K, Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))|
          ≤ ∑ j ∈ range K, |Real.tan (Real.pi * (p : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ range K, Real.tan (Real.pi * (fold j : ℝ) / (k : ℝ)) := sum_congr rfl habs_eq
      _ = ∑ u ∈ (range K).image fold, Real.tan (Real.pi * (u : ℝ) / (k : ℝ)) :=
            (Finset.sum_image (g := fold) (f := fun u : ℕ => Real.tan (Real.pi * (u : ℝ) / (k : ℝ)))
              (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ u ∈ Ico 1 (K + 1), Real.tan (Real.pi * (u : ℝ) / (k : ℝ)) := by
            apply sum_le_sum_of_subset_of_nonneg
            · intro u hu
              rcases mem_image.mp hu with ⟨j, hj, rfl⟩
              exact hmem j hj
            · intro u hu _
              obtain ⟨hu1, huK⟩ := mem_Ico.mp hu
              have harg_pos : 0 < Real.pi * (u : ℝ) / (k : ℝ) := by positivity
              have harg_lt : Real.pi * (u : ℝ) / (k : ℝ) < Real.pi / 2 := by
                rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
                have : 2 * (u : ℝ) < (k : ℝ) := by exact_mod_cast (show 2 * u < k by omega)
                nlinarith [Real.pi_pos]
              exact (Real.tan_pos_of_pos_of_lt_pi_div_two harg_pos harg_lt).le
  have h2 : ∑ u ∈ Ico 1 (K + 1), Real.tan (Real.pi * (u : ℝ) / (k : ℝ)) ≤
      (2 * (k : ℝ) / Real.pi) * H_odd K := by
    have hterm : ∀ u ∈ Ico 1 (K + 1),
        Real.tan (Real.pi * (u : ℝ) / (k : ℝ)) ≤
          (2 * (k : ℝ) / Real.pi) * (1 / ((k - 2 * u : ℕ) : ℝ)) := by
      intro u hu
      obtain ⟨hu1, huK⟩ := mem_Ico.mp hu
      have harg : Real.pi / 2 - Real.pi * (u : ℝ) / (k : ℝ) =
          Real.pi * ((k - 2 * u : ℕ) : ℝ) / (2 * (k : ℝ)) := by
        rw [Nat.cast_sub (show 2 * u ≤ k by omega)]
        have hkR : (k : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hkR]
      rw [tan_eq_cot_pi_div_two_sub, harg]
      have hpos : 0 < Real.pi * ((k - 2 * u : ℕ) : ℝ) / (2 * (k : ℝ)) := by
        have : 0 < k - 2 * u := by omega
        positivity
      have hlt : Real.pi * ((k - 2 * u : ℕ) : ℝ) / (2 * (k : ℝ)) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have : ((k - 2 * u : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 2 * u < k by omega)
        nlinarith [Real.pi_pos]
      have hle := cot_le_inv hpos hlt
      have hden0 : ((k - 2 * u : ℕ) : ℝ) ≠ 0 := by
        have : 0 < k - 2 * u := by omega
        positivity
      have he : 1 / (Real.pi * ((k - 2 * u : ℕ) : ℝ) / (2 * (k : ℝ))) =
          (2 * (k : ℝ) / Real.pi) * (1 / ((k - 2 * u : ℕ) : ℝ)) := by
        field_simp [Real.pi_ne_zero, show (k : ℝ) ≠ 0 by positivity, hden0]
      rwa [he] at hle
    have hsum := sum_le_sum hterm
    rw [← mul_sum] at hsum
    have hbij : (∑ u ∈ Ico 1 (K + 1), (1 : ℝ) / ((k - 2 * u : ℕ) : ℝ)) = H_odd K := by
      unfold H_odd
      refine sum_bij (fun u _ => K - u) ?_ ?_ ?_ ?_
      · intro u hu; rw [mem_Ico] at hu; rw [mem_range]; omega
      · intro u1 hu1 u2 hu2 he; rw [mem_Ico] at hu1 hu2; omega
      · intro m hm; rw [mem_range] at hm
        exact ⟨K - m, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro u hu; rw [mem_Ico] at hu
        congr 2; exact_mod_cast (show k - 2 * u = 2 * (K - u) + 1 by omega)
    rwa [hbij] at hsum
  exact h1.trans h2

private lemma H_odd_succ (n : ℕ) : H_odd (n + 1) = H_odd n + (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) := by
  unfold H_odd
  rw [sum_range_succ]

private lemma small_const_bound :
    (8 / (3.1415 : ℝ) ^ 2) * ∑ K ∈ Ico 2 15, H_odd K / ((2 * K + 1 : ℕ) : ℝ) ≤ 3 / 2 := by
  have h2 : H_odd 2 ≤ 134 / 100 := by unfold H_odd; norm_num [sum_range_succ]
  have h3 : H_odd 3 ≤ 154 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h4 : H_odd 4 ≤ 169 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h5 : H_odd 5 ≤ 181 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h6 : H_odd 6 ≤ 191 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h7 : H_odd 7 ≤ 199 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h8 : H_odd 8 ≤ 206 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h9 : H_odd 9 ≤ 212 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h10 : H_odd 10 ≤ 218 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h11 : H_odd 11 ≤ 223 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h12 : H_odd 12 ≤ 228 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h13 : H_odd 13 ≤ 232 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have h14 : H_odd 14 ≤ 236 / 100 := by rw [H_odd_succ]; norm_num at *; linarith
  have hexpand : ∑ K ∈ Ico 2 15, H_odd K / ((2 * K + 1 : ℕ) : ℝ) =
      H_odd 2 / 5 + H_odd 3 / 7 + H_odd 4 / 9 + H_odd 5 / 11 +
      H_odd 6 / 13 + H_odd 7 / 15 + H_odd 8 / 17 + H_odd 9 / 19 +
      H_odd 10 / 21 + H_odd 11 / 23 + H_odd 12 / 25 + H_odd 13 / 27 +
      H_odd 14 / 29 := by
    rw [Finset.sum_Ico_succ_top (by decide : 2 ≤ 14),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 13),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 12),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 11),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 10),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 9),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 8),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 7),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 6),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 5),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 4),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 3),
        Finset.sum_Ico_succ_top (by decide : 2 ≤ 2),
        Finset.Ico_self, Finset.sum_empty, zero_add]
    norm_num
  rw [hexpand]
  have hsum : H_odd 2 / 5 + H_odd 3 / 7 + H_odd 4 / 9 + H_odd 5 / 11 +
      H_odd 6 / 13 + H_odd 7 / 15 + H_odd 8 / 17 + H_odd 9 / 19 +
      H_odd 10 / 21 + H_odd 11 / 23 + H_odd 12 / 25 + H_odd 13 / 27 +
      H_odd 14 / 29 ≤ 1816 / 1000 := by
    linarith
  have hconst : (8 / (3.1415 : ℝ) ^ 2) * (1816 / 1000) ≤ 3 / 2 := by norm_num
  have hpos : (0 : ℝ) ≤ 8 / (3.1415 : ℝ) ^ 2 := by positivity
  nlinarith

private lemma K_one_nonneg (M : ℕ) (hM : 50000 ≤ M) (hmod : (2 * M + 1) % 3 = 1) :
    0 ≤ (Real.cot (Real.pi * ((2 * 1 + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) /
          ((2 * 1 + 1 : ℕ) : ℝ)) *
        ∑ j ∈ range 1,
          Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)) := by
  rw [sum_range_one]
  have hcot_nn : 0 ≤ Real.cot (Real.pi * ((2 * 1 + 1 : ℕ) : ℝ) / (2 * ((2 * M + 1 : ℕ) : ℝ))) := by
    apply cot_nonneg_of_Ioo (by positivity)
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hlt : ((2 * 1 + 1 : ℕ) : ℝ) < ((2 * M + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 < 2 * M + 1 by omega)
    nlinarith [Real.pi_pos]
  have htan_eq : Real.tan (Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ)) =
      Real.tan (Real.pi / 3) := by
    have h1 : Real.pi * ((2 * M + 1 : ℕ) : ℝ) * ((0 + 1 : ℕ) : ℝ) / ((2 * 1 + 1 : ℕ) : ℝ) =
        Real.pi * ((2 * M + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) := by
      norm_num
    rw [h1, tan_mod_nat (2 * M + 1) 3 (by decide), hmod]
    norm_num
  rw [htan_eq]
  have htan_nn : 0 ≤ Real.tan (Real.pi / 3) := by
    exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])).le
  exact mul_nonneg (div_nonneg hcot_nn (by positivity)) htan_nn

end OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H2

open OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro M hp hM hmod
  set p : ℝ := ((2 * M + 1 : ℕ) : ℝ)
  let term : ℕ → ℝ := fun K =>
    (Real.cot (Real.pi * ((2 * K + 1 : ℕ) : ℝ) / (2 * p)) / ((2 * K + 1 : ℕ) : ℝ)) *
    ∑ j ∈ range K,
      Real.tan (Real.pi * p * ((j + 1 : ℕ) : ℝ) / ((2 * K + 1 : ℕ) : ℝ))
  change -(3 / 2 : ℝ) * p ≤ 2 * ∑ K ∈ Ico 1 15, term K
  have hsplit : ∑ K ∈ Ico 1 15, term K = term 1 + ∑ K ∈ Ico 2 15, term K := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by decide : 1 < 15)]
  have h1_nn : 0 ≤ term 1 := K_one_nonneg M hM hmod
  have hB_abs : |2 * ∑ K ∈ Ico 2 15, term K| ≤ (3 / 2 : ℝ) * p := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : |∑ K ∈ Ico 2 15, term K| ≤
        ∑ K ∈ Ico 2 15, (4 * p / Real.pi ^ 2) * (H_odd K / ((2 * K + 1 : ℕ) : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro K hK
      obtain ⟨hK2, hK15⟩ := mem_Ico.mp hK
      set k : ℝ := ((2 * K + 1 : ℕ) : ℝ)
      have hkp : 2 * K + 1 < 2 * M + 1 := by omega
      have harg_pos : 0 < Real.pi * k / (2 * p) := by positivity
      have harg_lt : Real.pi * k / (2 * p) < Real.pi / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        have : k < p := by dsimp only [k, p]; exact_mod_cast hkp
        nlinarith [Real.pi_pos]
      have hcot_nn : 0 ≤ Real.cot (Real.pi * k / (2 * p)) := cot_nonneg_of_Ioo harg_pos harg_lt
      have hcot_ub : Real.cot (Real.pi * k / (2 * p)) ≤ 2 * p / (Real.pi * k) := by
        have h := cot_le_inv harg_pos harg_lt
        have he : 1 / (Real.pi * k / (2 * p)) = 2 * p / (Real.pi * k) := by
          field_simp [Real.pi_ne_zero, show k ≠ 0 by positivity, show p ≠ 0 by positivity]
        rwa [he] at h
      have htan := tan_sum_abs_le (2 * M + 1) K hp (by omega) hkp
      dsimp only [term]
      rw [abs_mul, abs_div, abs_of_nonneg hcot_nn, abs_of_nonneg (by positivity : 0 ≤ k)]
      have hdiv_ub : Real.cot (Real.pi * k / (2 * p)) / k ≤ 2 * p / (Real.pi * k ^ 2) := by
        have := div_le_div_of_nonneg_right hcot_ub (by positivity : 0 ≤ k)
        have he : 2 * p / (Real.pi * k) / k = 2 * p / (Real.pi * k ^ 2) := by
          field_simp [Real.pi_ne_zero, show k ≠ 0 by positivity]
        rwa [he] at this
      have hprod := mul_le_mul hdiv_ub htan (abs_nonneg _) (by positivity)
      have he : 2 * p / (Real.pi * k ^ 2) * (2 * k / Real.pi * H_odd K) =
          (4 * p / Real.pi ^ 2) * (H_odd K / k) := by
        field_simp [Real.pi_ne_zero, show k ≠ 0 by positivity]
        ring
      exact hprod.trans_eq he
    have h2 : 2 * ∑ K ∈ Ico 2 15, (4 * p / Real.pi ^ 2) * (H_odd K / ((2 * K + 1 : ℕ) : ℝ)) ≤
        (3 / 2 : ℝ) * p := by
      rw [← mul_sum]
      have hpi_sq : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d4]
      have hsum_nn : 0 ≤ ∑ K ∈ Ico 2 15, H_odd K / ((2 * K + 1 : ℕ) : ℝ) := by
        apply sum_nonneg; intro K _; unfold H_odd; positivity
      have hpi_le : 8 / Real.pi ^ 2 ≤ 8 / (3.1415 : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_sq.le
      have hrew : 2 * ((4 * p / Real.pi ^ 2) *
            ∑ K ∈ Ico 2 15, H_odd K / ((2 * K + 1 : ℕ) : ℝ)) =
          p * ((8 / Real.pi ^ 2) * ∑ K ∈ Ico 2 15, H_odd K / ((2 * K + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have hc : (8 / Real.pi ^ 2) * ∑ K ∈ Ico 2 15, H_odd K / ((2 * K + 1 : ℕ) : ℝ) ≤ 3 / 2 :=
        (mul_le_mul_of_nonneg_right hpi_le hsum_nn).trans small_const_bound
      nlinarith [show 0 ≤ p by positivity]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2
  have hlow := neg_abs_le (2 * ∑ K ∈ Ico 2 15, term K)
  rw [hsplit]
  linarith
