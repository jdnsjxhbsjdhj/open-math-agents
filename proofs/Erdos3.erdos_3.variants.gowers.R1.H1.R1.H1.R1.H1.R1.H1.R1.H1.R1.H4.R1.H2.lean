import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2

open Finset Real
open scoped Classical

private abbrev Mat (s b : ℕ) := Matrix (Fin (s + 1) × Fin b) (Fin (s + 1) × Fin b) ℝ

private def IsU (s b : ℕ) (A : Mat s b) : Prop :=
  (∀ i j p q, j < i → A (i, p) (j, q) = 0) ∧
  (∀ i p q, A (i, p) (i, q) = if p = q then 1 else 0)

private def IsZ (s b : ℕ) (γ : Mat s b) : Prop :=
  IsU s b γ ∧ ∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)

private theorem isU_one (s b : ℕ) : IsU s b (1 : Mat s b) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hji (congrArg Prod.fst h)
    simp [Matrix.one_apply, hne]
  · intro i p q
    simp [Matrix.one_apply]

private theorem isZ_one (s b : ℕ) : IsZ s b (1 : Mat s b) := by
  refine ⟨isU_one s b, fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact ⟨1, by simp⟩
  · exact ⟨0, by simp [Matrix.one_apply, huv]⟩

private theorem isU_mul {s b : ℕ} {A B : Mat s b} (hA : IsU s b A) (hB : IsU s b B) :
    IsU s b (A * B) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro r _
    by_cases hki : k < i
    · rw [hA.1 i k p r hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      rw [hB.1 k j r q hjk, mul_zero]
  · intro i p q
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hother : ∀ k : Fin (s + 1), k ≠ i →
        ∑ r : Fin b, A (i, p) (k, r) * B (k, r) (i, q) = 0 := by
      intro k hki
      apply Finset.sum_eq_zero
      intro r _
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA.1 i k p r hlt, zero_mul]
      · rw [hB.1 k i r q hgt, mul_zero]
    rw [Finset.sum_eq_single i (fun k _ hk => hother k hk) (by simp)]
    calc ∑ r : Fin b, A (i, p) (i, r) * B (i, r) (i, q)
        = ∑ r : Fin b, (if p = r then (1 : ℝ) else 0) * (if r = q then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [hA.2 i p r, hB.2 i r q]
      _ = ∑ r : Fin b, if r = p then (if r = q then (1 : ℝ) else 0) else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            by_cases h : r = p
            · subst h; simp
            · have h' : p ≠ r := Ne.symm h
              simp [h, h']
      _ = if p = q then 1 else 0 := by simp

private theorem isZ_mul {s b : ℕ} {A B : Mat s b} (hA : IsZ s b A) (hB : IsZ s b B) :
    IsZ s b (A * B) := by
  refine ⟨isU_mul hA.1 hB.1, fun u v => ?_⟩
  rw [Matrix.mul_apply]
  choose zA hzA using hA.2
  choose zB hzB using hB.2
  refine ⟨∑ w, zA u w * zB w v, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hzA u w, hzB w v]

private theorem sub_one_zero_of_le {s b : ℕ} {A : Mat s b} (hA : IsU s b A)
    {i j : Fin (s + 1)} {p q : Fin b} (hji : j ≤ i) :
    (A - 1) (i, p) (j, q) = 0 := by
  rcases lt_or_eq_of_le hji with hlt | heq
  · have hne : (i, p) ≠ (j, q) := fun h => ne_of_gt hlt (congrArg Prod.fst h)
    simp [Matrix.sub_apply, Matrix.one_apply, hne, hA.1 i j p q hlt]
  · subst heq
    simp [Matrix.sub_apply, Matrix.one_apply, hA.2 j p q]

private theorem sub_one_pow_zero {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    ∀ m : ℕ, ∀ (i j : Fin (s + 1)) (p q : Fin b), j.val < i.val + m →
      ((A - 1) ^ m) (i, p) (j, q) = 0 := by
  intro m
  induction m with
  | zero =>
    intro i j p q hlt
    have hne : (i, p) ≠ (j, q) := by
      intro h
      have := congrArg (fun x => x.1.val) h
      dsimp at this
      omega
    simp [pow_zero, Matrix.one_apply, hne]
  | succ m ih =>
    intro i j p q hlt
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro r _
    by_cases hk : k.val < i.val + m
    · rw [ih i k p r hk, zero_mul]
    · have hjk : j ≤ k := by
        change j.val ≤ k.val
        omega
      rw [sub_one_zero_of_le hA hjk, mul_zero]

private theorem sub_one_pow_succ_eq_zero {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    (A - 1) ^ (s + 1) = 0 := by
  ext ⟨i, p⟩ ⟨j, q⟩
  exact sub_one_pow_zero hA (s + 1) i j p q (by omega)

private noncomputable def uInv {s b : ℕ} (A : Mat s b) : Mat s b :=
  ∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • (A - 1) ^ m

private theorem mul_uInv {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    A * uInv A = 1 := by
  let N := A - 1
  have hAeq : A = 1 + N := by dsimp [N]; abel
  have hnil : N ^ (s + 1) = 0 := sub_one_pow_succ_eq_zero hA
  have hsum : (1 + N) * (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) =
      1 - ((-1 : ℝ) ^ (s + 1)) • N ^ (s + 1) := by
    have h1 : (1 + N) * (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) =
        (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) -
        (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ (m + 1)) • N ^ (m + 1)) := by
      rw [add_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.mul_smul, ← pow_succ' N m, pow_succ (-1 : ℝ) m]
      simp [neg_smul]
    rw [h1]
    have htel := Finset.sum_range_sub' (fun m => ((-1 : ℝ) ^ m) • N ^ m) (s + 1)
    simpa [pow_zero, one_smul] using htel
  change A * (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) = 1
  rw [hAeq, hsum, hnil, smul_zero, sub_zero]

private theorem uInv_mul {s b : ℕ} {A : Mat s b} (hA : IsU s b A) :
    uInv A * A = 1 := by
  let N := A - 1
  have hAeq : A = 1 + N := by dsimp [N]; abel
  have hnil : N ^ (s + 1) = 0 := sub_one_pow_succ_eq_zero hA
  have hsum : (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) * (1 + N) =
      1 - ((-1 : ℝ) ^ (s + 1)) • N ^ (s + 1) := by
    have h1 : (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) * (1 + N) =
        (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) -
        (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ (m + 1)) • N ^ (m + 1)) := by
      rw [mul_add, mul_one, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Matrix.smul_mul, pow_succ, pow_succ]
      simp [neg_smul]
    rw [h1]
    have htel := Finset.sum_range_sub' (fun m => ((-1 : ℝ) ^ m) • N ^ m) (s + 1)
    simpa [pow_zero, one_smul] using htel
  change (∑ m ∈ range (s + 1), ((-1 : ℝ) ^ m) • N ^ m) * A = 1
  rw [hAeq, hsum, hnil, smul_zero, sub_zero]

private theorem isU_uInv {s b : ℕ} {A : Mat s b} (hA : IsU s b A) : IsU s b (uInv A) := by
  dsimp [uInv]
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro m _
    rw [Matrix.smul_apply, smul_eq_mul]
    have hzero : ((A - 1) ^ m) (i, p) (j, q) = 0 :=
      sub_one_pow_zero hA m i j p q (by have : j.val < i.val := hji; omega)
    rw [hzero, mul_zero]
  · intro i p q
    rw [Matrix.sum_apply, Finset.sum_eq_single 0]
    · simp [Matrix.one_apply]
    · intro m _ hm
      rw [Matrix.smul_apply, smul_eq_mul]
      have hzero : ((A - 1) ^ m) (i, p) (i, q) = 0 :=
        sub_one_pow_zero hA m i i p q (by omega)
      rw [hzero, mul_zero]
    · simp

private theorem isZ_pow_sub_one {s b : ℕ} {γ : Mat s b} (hγ : IsZ s b γ) :
    ∀ m : ℕ, ∀ u v, ∃ z : ℤ, ((γ - 1) ^ m) u v = (z : ℝ) := by
  have hsub : ∀ u v, ∃ z : ℤ, (γ - 1) u v = (z : ℝ) := by
    intro u v
    obtain ⟨z, hz⟩ := hγ.2 u v
    by_cases huv : u = v
    · subst huv; exact ⟨z - 1, by simp [Matrix.sub_apply, Matrix.one_apply, hz]⟩
    · exact ⟨z, by simp [Matrix.sub_apply, Matrix.one_apply, huv, hz]⟩
  intro m
  induction m with
  | zero =>
    intro u v
    by_cases huv : u = v
    · subst huv; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Matrix.one_apply, huv]⟩
  | succ m ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    choose z1 hz1 using ih
    choose z2 hz2 using hsub
    refine ⟨∑ w, z1 u w * z2 w v, ?_⟩
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hz1 u w, hz2 w v]

private theorem isZ_uInv {s b : ℕ} {γ : Mat s b} (hγ : IsZ s b γ) : IsZ s b (uInv γ) := by
  refine ⟨isU_uInv hγ.1, fun u v => ?_⟩
  dsimp [uInv]
  rw [Matrix.sum_apply]
  choose zp hzp using isZ_pow_sub_one hγ
  refine ⟨∑ m ∈ range (s + 1), (-1 : ℤ) ^ m * zp m u v, ?_⟩
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, hzp m u v]

private theorem abs_pow_entry_le {s b : ℕ} {N : Mat s b} {c : ℝ} (hc : 0 ≤ c)
    (hN : ∀ u v, |N u v| ≤ c) :
    ∀ m : ℕ, 1 ≤ m → ∀ u v, |(N ^ m) u v| ≤ (((s + 1) * b : ℝ) ^ (m - 1)) * c ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro u v
      simpa using hN u v
    | succ m =>
      intro u v
      rw [pow_succ, Matrix.mul_apply]
      calc |∑ w, (N ^ (m + 1)) u w * N w v|
          ≤ ∑ w, |(N ^ (m + 1)) u w * N w v| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w : Fin (s + 1) × Fin b, ((((s + 1) * b : ℝ) ^ m) * c ^ (m + 1)) * c := by
            refine Finset.sum_le_sum fun w _ => ?_
            rw [abs_mul]
            exact mul_le_mul (ih (by omega) u w) (hN w v) (abs_nonneg _) (by positivity)
        _ = ((Fintype.card (Fin (s + 1) × Fin b) : ℕ) : ℝ) *
              (((((s + 1) * b : ℝ) ^ m) * c ^ (m + 1)) * c) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (((s + 1) * b : ℝ) ^ (m + 1)) * c ^ (m + 2) := by
            rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
            push_cast
            ring

private theorem uInv_entry_le_of_fund {s b : ℕ} (hb : 1 ≤ b) {Y : Mat s b}
    (hY : ∀ u v, |(Y - 1) u v| ≤ 1 / 2) :
    ∀ u v, |uInv Y u v| ≤ ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ s) := by
  intro u v
  let n : ℝ := ((s + 1) * b : ℝ)
  have hn1 : 1 ≤ n := by
    have h1 : (1 : ℝ) ≤ (((s + 1) * b : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (s + 1) * b by nlinarith)
    dsimp [n]
    push_cast at h1 ⊢
    exact h1
  dsimp [uInv]
  rw [Matrix.sum_apply]
  calc |∑ m ∈ range (s + 1), (((-1 : ℝ) ^ m) • (Y - 1) ^ m) u v|
      ≤ ∑ m ∈ range (s + 1), |(((-1 : ℝ) ^ m) • (Y - 1) ^ m) u v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range (s + 1), n ^ s := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        cases m with
        | zero =>
          have h1 : |(1 : Mat s b) u v| ≤ 1 := by
            by_cases huv : u = v <;> simp [Matrix.one_apply, huv]
          exact h1.trans (one_le_pow₀ hn1)
        | succ m =>
          have hlt : m + 1 < s + 1 := mem_range.mp hm
          have hbd := abs_pow_entry_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hY (m + 1) (by omega) u v
          have hhalf : ((1 / 2 : ℝ) ^ (m + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hnpow : n ^ m ≤ n ^ s := pow_le_pow_right₀ hn1 (by omega)
          have h1 : n ^ m * (1 / 2 : ℝ) ^ (m + 1) ≤ n ^ m := by
            calc n ^ m * (1 / 2 : ℝ) ^ (m + 1) ≤ n ^ m * 1 :=
                  mul_le_mul_of_nonneg_left hhalf (by positivity)
              _ = n ^ m := mul_one _
          exact le_trans (by simpa [n] using hbd) (h1.trans hnpow)
    _ = ((s + 1 : ℕ) : ℝ) * n ^ s := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem uInv_sub_one_le_of_small {s b : ℕ} {E : Mat s b} {d : ℝ} (hd : 0 ≤ d)
    (hE : ∀ u v, |(E - 1) u v| ≤ d) (hsmall : ((s + 1) * b : ℝ) * d ≤ 1 / 2) :
    ∀ u v, |(uInv E - 1) u v| ≤ 2 * d := by
  intro u v
  let n : ℝ := ((s + 1) * b : ℝ)
  have hnd : n * d ≤ 1 / 2 := hsmall
  have hnd0 : 0 ≤ n * d := by positivity
  have hdecomp : (uInv E - 1) u v =
      ∑ m ∈ Ico 1 (s + 1), ((-1 : ℝ) ^ m) * (((E - 1) ^ m) u v) := by
    rw [Matrix.sub_apply]
    dsimp [uInv]
    rw [Matrix.sum_apply, ← Finset.add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos s))]
    have hdiff : (range (s + 1)).erase 0 = Ico 1 (s + 1) := by
      ext m; simp [mem_Ico]; omega
    rw [hdiff]
    simp [pow_zero, Matrix.smul_apply, smul_eq_mul]
  rw [hdecomp]
  calc |∑ m ∈ Ico 1 (s + 1), ((-1 : ℝ) ^ m) * (((E - 1) ^ m) u v)|
      ≤ ∑ m ∈ Ico 1 (s + 1), |((-1 : ℝ) ^ m) * (((E - 1) ^ m) u v)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Ico 1 (s + 1), (1 / 2 : ℝ) ^ (m - 1) * d := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (mem_Ico.mp hm).1
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hbd := abs_pow_entry_le hd hE m hm1 u v
        have hrew : n ^ (m - 1) * d ^ m = (n * d) ^ (m - 1) * d := by
          have hd_eq : d ^ m = d ^ (m - 1) * d := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          rw [hd_eq, mul_pow n d]
          ring
        have hpow : (n * d) ^ (m - 1) ≤ (1 / 2 : ℝ) ^ (m - 1) :=
          pow_le_pow_left₀ hnd0 hnd (m - 1)
        exact le_trans (by simpa [n, hrew] using hbd) (mul_le_mul_of_nonneg_right hpow hd)
    _ = (∑ m ∈ range s, (1 / 2 : ℝ) ^ m) * d := by
        rw [← Finset.sum_mul]
        congr 1
        refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
        · intro m hm; rw [mem_Ico] at hm; rw [mem_range]; omega
        · intro m1 hm1 m2 hm2 heq; rw [mem_Ico] at hm1 hm2; omega
        · intro k hk; rw [mem_range] at hk; exact ⟨k + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m _; rfl
    _ ≤ 2 * d := by
        apply mul_le_mul_of_nonneg_right _ hd
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
        have hsimp : ((1 / 2 : ℝ) ^ s - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ s := by ring
        linarith

private theorem exists_gamma_in_fund {s b : ℕ} {X : Mat s b} (hX : IsU s b X) :
    ∃ γ : Mat s b, IsZ s b γ ∧ ∀ u v, |(X * γ - 1) u v| ≤ 1 / 2 := by
  have hstep : ∀ k : ℕ, ∃ γ : Mat s b, IsZ s b γ ∧
      ∀ (i j : Fin (s + 1)) (p q : Fin b), j.val ≤ i.val + k →
        |(X * γ - 1) (i, p) (j, q)| ≤ 1 / 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, isZ_one s b, fun i j p q hle => ?_⟩
      rw [mul_one, sub_one_zero_of_le hX (show j ≤ i from hle)]
      norm_num
    | succ k ih =>
      obtain ⟨γ, hγ, hbd⟩ := ih
      let R := X * γ
      have hR : IsU s b R := isU_mul hX hγ.1
      let Δ : Mat s b := fun u v =>
        if u.1 = v.1 then (if u.2 = v.2 then 1 else 0)
        else if v.1.val = u.1.val + (k + 1) then -((⌊R u v + 1 / 2⌋ : ℤ) : ℝ)
        else 0
      have hΔ : IsZ s b Δ := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i j p q hji
          have hne : i ≠ j := ne_of_gt hji
          have hne2 : j.val ≠ i.val + (k + 1) := by have : j.val < i.val := hji; omega
          simp [Δ, hne, hne2]
        · intro i p q; simp [Δ]
        · intro u v
          dsimp only [Δ]
          split_ifs
          · exact ⟨1, by simp⟩
          · exact ⟨0, by simp⟩
          · exact ⟨-⌊R u v + 1 / 2⌋, by simp⟩
          · exact ⟨0, by simp⟩
      refine ⟨γ * Δ, isZ_mul hγ hΔ, fun i j p q hle => ?_⟩
      have hmul_eq : X * (γ * Δ) = R * Δ := by dsimp [R]; rw [Matrix.mul_assoc]
      rw [hmul_eq]
      by_cases hle_k : j.val ≤ i.val + k
      · have hentry : (R * Δ) (i, p) (j, q) = R (i, p) (j, q) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single j]
          · calc ∑ r : Fin b, R (i, p) (j, r) * Δ (j, r) (j, q)
                = ∑ r : Fin b, R (i, p) (j, r) * (if r = q then (1 : ℝ) else 0) := by
                    refine Finset.sum_congr rfl fun r _ => by simp [Δ]
              _ = ∑ r : Fin b, if r = q then R (i, p) (j, r) else 0 := by
                    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
              _ = R (i, p) (j, q) := by simp
          · intro m _ hmj
            apply Finset.sum_eq_zero
            intro r _
            by_cases hmi : m < i
            · rw [hR.1 i m p r hmi, zero_mul]
            · have hne2 : j.val ≠ m.val + (k + 1) := by
                have : i.val ≤ m.val := not_lt.mp hmi
                omega
              have hΔ0 : Δ (m, r) (j, q) = 0 := by simp [Δ, hmj, hne2]
              rw [hΔ0, mul_zero]
          · simp
        rw [Matrix.sub_apply, hentry]
        exact hbd i j p q hle_k
      · have hjeq : j.val = i.val + (k + 1) := by omega
        have hij : i ≠ j := by intro h; subst h; omega
        have hentry : (R * Δ) (i, p) (j, q) =
            R (i, p) (j, q) - ((⌊R (i, p) (j, q) + 1 / 2⌋ : ℤ) : ℝ) := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          rw [Finset.sum_eq_add i j hij]
          · have hi_sum : ∑ r : Fin b, R (i, p) (i, r) * Δ (i, r) (j, q) = Δ (i, p) (j, q) := by
              calc ∑ r : Fin b, R (i, p) (i, r) * Δ (i, r) (j, q)
                  = ∑ r : Fin b, (if p = r then (1 : ℝ) else 0) * Δ (i, r) (j, q) := by
                      refine Finset.sum_congr rfl fun r _ => by rw [hR.2 i p r]
                _ = ∑ r : Fin b, if r = p then Δ (i, r) (j, q) else 0 := by
                      refine Finset.sum_congr rfl fun r _ => by
                        by_cases h : r = p
                        · subst h; simp
                        · have h' : p ≠ r := Ne.symm h; simp [h, h']
                _ = Δ (i, p) (j, q) := by simp
            have hj_sum : ∑ r : Fin b, R (i, p) (j, r) * Δ (j, r) (j, q) = R (i, p) (j, q) := by
              calc ∑ r : Fin b, R (i, p) (j, r) * Δ (j, r) (j, q)
                  = ∑ r : Fin b, R (i, p) (j, r) * (if r = q then (1 : ℝ) else 0) := by
                      refine Finset.sum_congr rfl fun r _ => by simp [Δ]
                _ = ∑ r : Fin b, if r = q then R (i, p) (j, r) else 0 := by
                      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
                _ = R (i, p) (j, q) := by simp
            rw [hi_sum, hj_sum]
            have hΔij : Δ (i, p) (j, q) = -((⌊R (i, p) (j, q) + 1 / 2⌋ : ℤ) : ℝ) := by
              simp [Δ, hij, hjeq]
            rw [hΔij]; ring
          · intro m _ hm
            apply Finset.sum_eq_zero
            intro r _
            by_cases hmi : m < i
            · rw [hR.1 i m p r hmi, zero_mul]
            · have hgt : i.val < m.val := by
                have h1 : i.val ≤ m.val := not_lt.mp hmi
                have h2 : m.val ≠ i.val := fun h => hm.1 (Fin.ext h)
                omega
              have hne2 : j.val ≠ m.val + (k + 1) := by omega
              have hΔ0 : Δ (m, r) (j, q) = 0 := by simp [Δ, hm.2, hne2]
              rw [hΔ0, mul_zero]
          · simp
          · simp
        have hne_pair : (i, p) ≠ (j, q) := fun h => hij (congrArg Prod.fst h)
        rw [Matrix.sub_apply, Matrix.one_apply, if_neg hne_pair, sub_zero, hentry, abs_le]
        have hfl1 : ((⌊R (i, p) (j, q) + 1 / 2⌋ : ℤ) : ℝ) ≤ R (i, p) (j, q) + 1 / 2 :=
          Int.floor_le _
        have hfl2 : R (i, p) (j, q) + 1 / 2 < ((⌊R (i, p) (j, q) + 1 / 2⌋ : ℤ) : ℝ) + 1 :=
          Int.lt_floor_add_one _
        constructor <;> linarith
  obtain ⟨γ, hγ, hbd⟩ := hstep s
  refine ⟨γ, hγ, fun ⟨i, p⟩ ⟨j, q⟩ => hbd i j p q (by omega)⟩

private abbrev UpIdx (s b : ℕ) :=
  { p : (Fin (s + 1) × Fin b) × (Fin (s + 1) × Fin b) // p.1.1 < p.2.1 }

private abbrev GridIdx (s b Q : ℕ) := UpIdx s b → Fin (2 * Q + 1)

private noncomputable def gridMat {s b Q : ℕ} (idx : GridIdx s b Q) : Mat s b :=
  fun u v =>
    if u.1 = v.1 then (if u.2 = v.2 then 1 else 0)
    else if h : u.1 < v.1 then (((idx ⟨(u, v), h⟩).val : ℝ) / (2 * (Q : ℝ))) - 1 / 2
    else 0

private theorem gridMat_isU {s b Q : ℕ} (idx : GridIdx s b Q) : IsU s b (gridMat idx) := by
  refine ⟨?_, ?_⟩
  · intro i j p q hji
    have hne : i ≠ j := ne_of_gt hji
    have hnot : ¬(i < j) := not_lt_of_gt hji
    simp [gridMat, hne, hnot]
  · intro i p q; simp [gridMat]

private theorem gridMat_in_fund {s b Q : ℕ} (hQ : 1 ≤ Q) (idx : GridIdx s b Q) :
    ∀ u v, |(gridMat idx - 1) u v| ≤ 1 / 2 := by
  intro ⟨i, p⟩ ⟨j, q⟩
  by_cases hij : i = j
  · subst hij
    simp [Matrix.sub_apply, Matrix.one_apply, gridMat]
  · by_cases hlt : i < j
    · have hne : (i, p) ≠ (j, q) := fun h => hij (congrArg Prod.fst h)
      rw [Matrix.sub_apply, Matrix.one_apply, if_neg hne, sub_zero]
      dsimp only [gridMat]
      rw [if_neg hij, dif_pos hlt]
      have hk_le : ((idx ⟨((i, p), (j, q)), hlt⟩).val : ℝ) ≤ 2 * (Q : ℝ) := by
        have hlt' := (idx ⟨((i, p), (j, q)), hlt⟩).isLt
        exact_mod_cast (show (idx ⟨((i, p), (j, q)), hlt⟩).val ≤ 2 * Q by omega)
      have hQpos : (0 : ℝ) < 2 * (Q : ℝ) := by
        have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
        linarith
      have h0 : (0 : ℝ) ≤ ((idx ⟨((i, p), (j, q)), hlt⟩).val : ℝ) / (2 * (Q : ℝ)) := by positivity
      have h1 : ((idx ⟨((i, p), (j, q)), hlt⟩).val : ℝ) / (2 * (Q : ℝ)) ≤ 1 :=
        (div_le_one hQpos).mpr hk_le
      rw [abs_le]
      constructor <;> linarith
    · have hne : (i, p) ≠ (j, q) := fun h => hij (congrArg Prod.fst h)
      rw [Matrix.sub_apply, Matrix.one_apply, if_neg hne, sub_zero]
      dsimp only [gridMat]
      rw [if_neg hij, dif_neg hlt]
      norm_num

private theorem exists_gridMat_close {s b Q : ℕ} (hb : 1 ≤ b) (hQ : 1 ≤ Q) {r : ℝ} (hr : 0 < r)
    (hQbig : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / (2 * (Q : ℝ)) ≤ r / 2)
    {X : Mat s b} (hX : IsU s b X) :
    ∃ (idx : GridIdx s b Q) (γ : Mat s b), IsZ s b γ ∧
      ∀ u v, |(X * γ * uInv (gridMat idx) - 1) u v| ≤ r / 2 := by
  obtain ⟨γ, hγ, hfund⟩ := exists_gamma_in_fund hX
  let R := X * γ
  have hR : IsU s b R := isU_mul hX hγ.1
  have hQpos : (0 : ℝ) < 2 * (Q : ℝ) := by
    have : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    linarith
  let idx : GridIdx s b Q := fun p =>
    ⟨min (2 * Q) ⌊(R p.1.1 p.1.2 + 1 / 2) * (2 * (Q : ℝ))⌋₊, by omega⟩
  refine ⟨idx, γ, hγ, ?_⟩
  have hdiff_entry : ∀ u v, |(R - gridMat idx) u v| ≤ 1 / (2 * (Q : ℝ)) := by
    intro ⟨i, p⟩ ⟨j, q⟩
    rw [Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      rw [hR.2 i p q]
      simp [gridMat]
    · by_cases hlt : i < j
      · dsimp only [gridMat]
        rw [if_neg hij, dif_pos hlt]
        have hne : (i, p) ≠ (j, q) := fun h => hij (congrArg Prod.fst h)
        have hRbd : |R (i, p) (j, q)| ≤ 1 / 2 := by
          have := hfund (i, p) (j, q)
          simpa [R, Matrix.sub_apply, Matrix.one_apply, hne] using this
        rw [abs_le] at hRbd
        let t : ℝ := (R (i, p) (j, q) + 1 / 2) * (2 * (Q : ℝ))
        have ht0 : 0 ≤ t := by dsimp [t]; nlinarith
        have ht_le : t ≤ 2 * (Q : ℝ) := by dsimp [t]; nlinarith
        have hfl_le : ⌊t⌋₊ ≤ 2 * Q := by
          have : ⌊t⌋₊ ≤ ⌊(2 * (Q : ℝ))⌋₊ := Nat.floor_mono ht_le
          have h2Q : ⌊(2 * (Q : ℝ))⌋₊ = 2 * Q := by
            have : (2 * (Q : ℝ)) = ((2 * Q : ℕ) : ℝ) := by push_cast; rfl
            rw [this, Nat.floor_natCast]
          omega
        have hk_eq : ((idx ⟨((i, p), (j, q)), hlt⟩).val : ℝ) = (⌊t⌋₊ : ℝ) := by
          dsimp [idx, t]
          rw [min_eq_right hfl_le]
        rw [hk_eq]
        have hfl1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
        have hfl2 : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
        have heq : R (i, p) (j, q) - ((⌊t⌋₊ : ℝ) / (2 * (Q : ℝ)) - 1 / 2) =
            (t - (⌊t⌋₊ : ℝ)) / (2 * (Q : ℝ)) := by
          dsimp [t]; field_simp [hQpos.ne']; ring
        rw [heq, abs_div, abs_of_pos hQpos]
        apply (div_le_div_iff_of_pos_right hQpos).mpr
        rw [abs_le]
        constructor <;> linarith
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        rw [hR.1 i j p q hgt]
        dsimp only [gridMat]
        rw [if_neg hij, dif_neg hlt, sub_zero, abs_zero]
        positivity
  have hYinv := uInv_entry_le_of_fund hb (gridMat_in_fund hQ idx)
  have hmul_sub : R * uInv (gridMat idx) - 1 = (R - gridMat idx) * uInv (gridMat idx) := by
    rw [sub_mul, mul_uInv (gridMat_isU idx)]
  intro u v
  change |(R * uInv (gridMat idx) - 1) u v| ≤ r / 2
  rw [hmul_sub, Matrix.mul_apply]
  calc |∑ w, (R - gridMat idx) u w * uInv (gridMat idx) w v|
      ≤ ∑ w, |(R - gridMat idx) u w * uInv (gridMat idx) w v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (s + 1) × Fin b,
          (1 / (2 * (Q : ℝ))) * (((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ s)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hdiff_entry u w) (hYinv w v) (abs_nonneg _) (by positivity)
    _ = ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / (2 * (Q : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
        push_cast
        ring
    _ ≤ r / 2 := hQbig

private noncomputable def distR {s b Q : ℕ} (idx : GridIdx s b Q) (X : Mat s b) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ ∃ γ : Mat s b, IsZ s b γ ∧
    ∀ u v, |(X * γ * uInv (gridMat idx) - 1) u v| ≤ t }

private theorem distR_nonempty {s b Q : ℕ} (idx : GridIdx s b Q) (X : Mat s b) :
    { t : ℝ | 0 ≤ t ∧ ∃ γ : Mat s b, IsZ s b γ ∧
      ∀ u v, |(X * γ * uInv (gridMat idx) - 1) u v| ≤ t }.Nonempty := by
  let M : Mat s b := X * 1 * uInv (gridMat idx) - 1
  refine ⟨∑ u, ∑ v, |M u v|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
    1, isZ_one s b, fun u v => ?_⟩
  have h1 : |M u v| ≤ ∑ v', |M u v'| :=
    Finset.single_le_sum (f := fun v' => |M u v'|) (fun _ _ => abs_nonneg _) (mem_univ v)
  have h2 : ∑ v', |M u v'| ≤ ∑ u', ∑ v', |M u' v'| :=
    Finset.single_le_sum (f := fun u' => ∑ v', |M u' v'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ u)
  exact h1.trans h2

private theorem distR_nonneg {s b Q : ℕ} (idx : GridIdx s b Q) (X : Mat s b) :
    0 ≤ distR idx X :=
  Real.sInf_nonneg fun _ ht => ht.1

private theorem distR_le {s b Q : ℕ} (idx : GridIdx s b Q) {X γ : Mat s b} {t : ℝ}
    (ht : 0 ≤ t) (hγ : IsZ s b γ)
    (hbd : ∀ u v, |(X * γ * uInv (gridMat idx) - 1) u v| ≤ t) :
    distR idx X ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, γ, hγ, hbd⟩

private theorem distR_mul_gamma {s b Q : ℕ} (idx : GridIdx s b Q) {X γ0 : Mat s b}
    (hγ0 : IsZ s b γ0) : distR idx (X * γ0) = distR idx X := by
  dsimp [distR]
  congr 1
  ext t
  constructor
  · rintro ⟨ht, γ, hγ, hbd⟩
    refine ⟨ht, γ0 * γ, isZ_mul hγ0 hγ, fun u v => ?_⟩
    simpa [Matrix.mul_assoc] using hbd u v
  · rintro ⟨ht, γ, hγ, hbd⟩
    refine ⟨ht, uInv γ0 * γ, isZ_mul (isZ_uInv hγ0) hγ, fun u v => ?_⟩
    have heq : X * γ0 * (uInv γ0 * γ) = X * γ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc γ0, mul_uInv hγ0.1, one_mul]
    rw [heq]
    exact hbd u v

private noncomputable def bump {s b Q : ℕ} (r : ℝ) (idx : GridIdx s b Q) (X : Mat s b) : ℝ :=
  max 0 (1 - distR idx X / r)

private theorem bump_bounds {s b Q : ℕ} {r : ℝ} (hr : 0 < r) (idx : GridIdx s b Q) (X : Mat s b) :
    0 ≤ bump r idx X ∧ bump r idx X ≤ 1 := by
  dsimp [bump]
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  have h0 : 0 ≤ distR idx X / r := div_nonneg (distR_nonneg idx X) hr.le
  linarith

private theorem bump_mul_gamma {s b Q : ℕ} (r : ℝ) (idx : GridIdx s b Q) {X γ0 : Mat s b}
    (hγ0 : IsZ s b γ0) : bump r idx (X * γ0) = bump r idx X := by
  dsimp [bump]
  rw [distR_mul_gamma idx hγ0]

private theorem entry_mul_sub_one_le {s b : ℕ} {A B : Mat s b} {dA dB : ℝ}
    (hdA : 0 ≤ dA) (hdB : 0 ≤ dB)
    (hA : ∀ u v, |(A - 1) u v| ≤ dA) (hB : ∀ u v, |(B - 1) u v| ≤ dB) :
    ∀ u v, |(A * B - 1) u v| ≤ dA + dB + ((s + 1) * b : ℝ) * dA * dB := by
  intro u v
  have hid : A * B - 1 = (A - 1) + (B - 1) + (A - 1) * (B - 1) := by
    noncomm_ring
  rw [hid, Matrix.add_apply, Matrix.add_apply]
  have hprod : |((A - 1) * (B - 1)) u v| ≤ ((s + 1) * b : ℝ) * dA * dB := by
    rw [Matrix.mul_apply]
    calc |∑ w, (A - 1) u w * (B - 1) w v|
        ≤ ∑ w, |(A - 1) u w * (B - 1) w v| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w : Fin (s + 1) × Fin b, dA * dB := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hA u w) (hB w v) (abs_nonneg _) hdA
      _ = ((s + 1) * b : ℝ) * dA * dB := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fin]
          push_cast; ring
  calc |(A - 1) u v + (B - 1) u v + ((A - 1) * (B - 1)) u v|
      ≤ |(A - 1) u v + (B - 1) u v| + |((A - 1) * (B - 1)) u v| := abs_add_le _ _
    _ ≤ |(A - 1) u v| + |(B - 1) u v| + |((A - 1) * (B - 1)) u v| := by
        linarith [abs_add_le ((A - 1) u v) ((B - 1) u v)]
    _ ≤ dA + dB + ((s + 1) * b : ℝ) * dA * dB := by linarith [hA u v, hB u v, hprod]

private theorem bump_sub_le_left {s b Q : ℕ} {r d : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (idx : GridIdx s b Q) {X E : Mat s b}
    (hEbd : ∀ u v, |(E - 1) u v| ≤ d) :
    bump r idx X - bump r idx (E * X) ≤ (2 * (1 + ((s + 1) * b : ℝ)) / r) * d := by
  let n : ℝ := ((s + 1) * b : ℝ)
  have hL_ge : (1 + n * r) / r ≤ 2 * (1 + n) / r := by
    apply (div_le_div_iff_of_pos_right hr).mpr
    have hn0 : 0 ≤ n := by positivity
    nlinarith
  by_cases hpos : bump r idx X = 0
  · rw [hpos, zero_sub]
    have h0 : 0 ≤ bump r idx (E * X) := (bump_bounds hr idx _).1
    have h1 : 0 ≤ (2 * (1 + n) / r) * d := by positivity
    linarith
  · have hlt : distR idx X < r := by
      by_contra hge
      push Not at hge
      have hdiv : 1 ≤ distR idx X / r := (one_le_div hr).mpr hge
      have : bump r idx X = 0 := max_eq_left (by linarith)
      exact hpos this
    have hdist_le : distR idx (E * X) ≤ distR idx X + (1 + n * r) * d := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hmin : distR idx X < min r (distR idx X + ε) := lt_min hlt (by linarith)
      obtain ⟨t, ⟨ht0, γ, hγ, hUbd⟩, ht_lt⟩ :=
        Real.lt_sInf_add_pos (distR_nonempty idx X) (sub_pos.mpr hmin)
      change t < distR idx X + (min r (distR idx X + ε) - distR idx X) at ht_lt
      have ht_lt' : t < min r (distR idx X + ε) := by linarith
      have ht_r : t ≤ r := (lt_of_lt_of_le ht_lt' (min_le_left _ _)).le
      have ht_e : t ≤ distR idx X + ε := (lt_of_lt_of_le ht_lt' (min_le_right _ _)).le
      have hEU := entry_mul_sub_one_le hd ht0 hEbd hUbd
      have hle_t : distR idx (E * X) ≤ d + t + n * d * t := by
        apply distR_le idx (by positivity) hγ
        intro u v
        have heq : E * X * γ * uInv (gridMat idx) = E * (X * γ * uInv (gridMat idx)) := by
          simp [Matrix.mul_assoc]
        rw [heq]
        exact hEU u v
      have hn0 : 0 ≤ n := by positivity
      have hnt : n * d * t ≤ n * d * r := mul_le_mul_of_nonneg_left ht_r (by positivity)
      linarith
    have hbX : bump r idx X = 1 - distR idx X / r := by
      dsimp [bump]
      have hdiv : distR idx X / r < 1 := (div_lt_one hr).mpr hlt
      exact max_eq_right (by linarith)
    have hbEX : 1 - distR idx (E * X) / r ≤ bump r idx (E * X) := le_max_right _ _
    have hdiff : bump r idx X - bump r idx (E * X) ≤ (distR idx (E * X) - distR idx X) / r := by
      rw [hbX, sub_div]
      linarith
    calc bump r idx X - bump r idx (E * X)
        ≤ (distR idx (E * X) - distR idx X) / r := hdiff
      _ ≤ ((1 + n * r) * d) / r := (div_le_div_iff_of_pos_right hr).mpr (by linarith)
      _ = ((1 + n * r) / r) * d := by ring
      _ ≤ (2 * (1 + n) / r) * d := mul_le_mul_of_nonneg_right hL_ge hd

private theorem bump_lip {s b Q : ℕ} {r d : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (idx : GridIdx s b Q) {X E : Mat s b} (hE : IsU s b E)
    (hEbd : ∀ u v, |(E - 1) u v| ≤ d) :
    |bump r idx (E * X) - bump r idx X| ≤ (4 * (1 + ((s + 1) * b : ℝ)) / r) * d := by
  let n : ℝ := ((s + 1) * b : ℝ)
  have hn0 : 0 ≤ n := by positivity
  by_cases hbig : r / (2 * (1 + n)) ≤ d
  · have h1 := bump_bounds hr idx (E * X)
    have h2 := bump_bounds hr idx X
    have habs : |bump r idx (E * X) - bump r idx X| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hge1 : 1 ≤ (4 * (1 + n) / r) * d := by
      have hpos : 0 < 2 * (1 + n) := by linarith
      have := (div_le_iff₀ hpos).mp hbig
      rw [div_mul_eq_mul_div, one_le_div hr]
      linarith
    exact habs.trans hge1
  · push Not at hbig
    have hnd : n * d ≤ 1 / 2 := by
      have hpos : 0 < 2 * (1 + n) := by linarith
      have hlt : d * (2 * (1 + n)) < r := (lt_div_iff₀ hpos).mp hbig
      nlinarith
    have hinv_bd : ∀ u v, |(uInv E - 1) u v| ≤ 2 * d :=
      uInv_sub_one_le_of_small hd hEbd hnd
    rw [abs_le]
    constructor
    · have h := bump_sub_le_left hr hr1 hd idx (X := X) hEbd
      have h2 : (2 * (1 + n) / r) * d ≤ (4 * (1 + n) / r) * d := by
        apply mul_le_mul_of_nonneg_right _ hd
        apply (div_le_div_iff_of_pos_right hr).mpr
        linarith
      linarith
    · have hEX : uInv E * (E * X) = X := by
        rw [← Matrix.mul_assoc, uInv_mul hE, one_mul]
      have h := bump_sub_le_left hr hr1 (by linarith : 0 ≤ 2 * d) idx (X := E * X) hinv_bd
      rw [hEX] at h
      have hrew : (2 * (1 + n) / r) * (2 * d) = (4 * (1 + n) / r) * d := by ring
      linarith

private noncomputable def weight {s b Q : ℕ} (r : ℝ) (X : Mat s b) : ℝ :=
  ∑ idx : GridIdx s b Q, bump r idx X

private noncomputable def partUnity {s b Q : ℕ} (r : ℝ) (idx : GridIdx s b Q) (X : Mat s b) : ℝ :=
  bump r idx X / weight (Q := Q) r X

private theorem weight_ge_half {s b Q : ℕ} (hb : 1 ≤ b) (hQ : 1 ≤ Q) {r : ℝ} (hr : 0 < r)
    (hQbig : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / (2 * (Q : ℝ)) ≤ r / 2)
    {X : Mat s b} (hX : IsU s b X) :
    (1 / 2 : ℝ) ≤ weight (Q := Q) r X := by
  obtain ⟨idx, γ, hγ, hclose⟩ := exists_gridMat_close hb hQ hr hQbig hX
  have hdist : distR idx X ≤ r / 2 := distR_le idx (by linarith) hγ hclose
  have hbump : (1 / 2 : ℝ) ≤ bump r idx X := by
    dsimp [bump]
    apply le_trans _ (le_max_right _ _)
    have hdiv : distR idx X / r ≤ 1 / 2 := by
      rw [div_le_iff₀ hr]; linarith
    linarith
  have hle : bump r idx X ≤ weight (Q := Q) r X :=
    Finset.single_le_sum (f := fun j : GridIdx s b Q => bump r j X)
      (fun j _ => (bump_bounds hr j X).1) (mem_univ idx)
  exact hbump.trans hle

private theorem weight_mul_gamma {s b Q : ℕ} (r : ℝ) {X γ : Mat s b} (hγ : IsZ s b γ) :
    weight (Q := Q) r (X * γ) = weight (Q := Q) r X := by
  dsimp [weight]
  refine Finset.sum_congr rfl fun idx _ => bump_mul_gamma r idx hγ

private theorem partUnity_bounds {s b Q : ℕ} {r : ℝ} (hr : 0 < r) (idx : GridIdx s b Q)
    {X : Mat s b} (hW : (1 / 2 : ℝ) ≤ weight (Q := Q) r X) :
    0 ≤ partUnity r idx X ∧ partUnity r idx X ≤ 1 := by
  have hWpos : 0 < weight (Q := Q) r X := by linarith
  have hb0 : 0 ≤ bump r idx X := (bump_bounds hr idx X).1
  have hble : bump r idx X ≤ weight (Q := Q) r X :=
    Finset.single_le_sum (f := fun j : GridIdx s b Q => bump r j X)
      (fun j _ => (bump_bounds hr j X).1) (mem_univ idx)
  dsimp [partUnity]
  exact ⟨div_nonneg hb0 hWpos.le, (div_le_one hWpos).mpr hble⟩

private theorem partUnity_sum_one {s b Q : ℕ} {r : ℝ} {X : Mat s b}
    (hW : (1 / 2 : ℝ) ≤ weight (Q := Q) r X) :
    ∑ idx : GridIdx s b Q, partUnity r idx X = 1 := by
  have hWne : weight (Q := Q) r X ≠ 0 := by linarith
  dsimp [partUnity]
  rw [← Finset.sum_div]
  exact div_self hWne

private theorem partUnity_mul_gamma {s b Q : ℕ} (r : ℝ) (idx : GridIdx s b Q)
    {X γ : Mat s b} (hγ : IsZ s b γ) :
    partUnity r idx (X * γ) = partUnity r idx X := by
  dsimp [partUnity]
  rw [bump_mul_gamma r idx hγ, weight_mul_gamma r hγ]

private theorem partUnity_lip {s b Q : ℕ} (hb : 1 ≤ b) (hQ : 1 ≤ Q) {r d : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hd : 0 ≤ d)
    (hQbig : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / (2 * (Q : ℝ)) ≤ r / 2)
    (idx : GridIdx s b Q) {X E : Mat s b} (hX : IsU s b X) (hE : IsU s b E)
    (hEbd : ∀ u v, |(E - 1) u v| ≤ d) :
    |partUnity r idx (E * X) - partUnity r idx X| ≤
      (8 * (1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (1 + ((s + 1) * b : ℝ)) / r) * d := by
  let L0 : ℝ := 4 * (1 + ((s + 1) * b : ℝ)) / r
  have hWX : (1 / 2 : ℝ) ≤ weight (Q := Q) r X := weight_ge_half hb hQ hr hQbig hX
  have hWEX : (1 / 2 : ℝ) ≤ weight (Q := Q) r (E * X) :=
    weight_ge_half hb hQ hr hQbig (isU_mul hE hX)
  have hWXpos : 0 < weight (Q := Q) r X := by linarith
  have hWEXpos : 0 < weight (Q := Q) r (E * X) := by linarith
  have hdiff_b : |bump r idx (E * X) - bump r idx X| ≤ L0 * d :=
    bump_lip hr hr1 hd idx hE hEbd
  have hdiff_W : |weight (Q := Q) r (E * X) - weight (Q := Q) r X| ≤
      (Fintype.card (GridIdx s b Q) : ℝ) * (L0 * d) := by
    dsimp [weight]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : GridIdx s b Q, (bump r j (E * X) - bump r j X)|
        ≤ ∑ j : GridIdx s b Q, |bump r j (E * X) - bump r j X| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : GridIdx s b Q, L0 * d :=
          Finset.sum_le_sum fun j _ => bump_lip hr hr1 hd j hE hEbd
      _ = (Fintype.card (GridIdx s b Q) : ℝ) * (L0 * d) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnum : partUnity r idx (E * X) - partUnity r idx X =
      ((bump r idx (E * X) - bump r idx X) +
       partUnity r idx X * (weight (Q := Q) r X - weight (Q := Q) r (E * X))) /
      weight (Q := Q) r (E * X) := by
    dsimp [partUnity]
    field_simp [hWXpos.ne', hWEXpos.ne']
    ring
  rw [hnum, abs_div, abs_of_pos hWEXpos]
  have hp_bd := partUnity_bounds hr idx hWX
  have htop : |(bump r idx (E * X) - bump r idx X) +
      partUnity r idx X * (weight (Q := Q) r X - weight (Q := Q) r (E * X))| ≤
      (1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (L0 * d) := by
    calc |(bump r idx (E * X) - bump r idx X) +
            partUnity r idx X * (weight (Q := Q) r X - weight (Q := Q) r (E * X))|
        ≤ |bump r idx (E * X) - bump r idx X| +
          |partUnity r idx X * (weight (Q := Q) r X - weight (Q := Q) r (E * X))| := abs_add_le _ _
      _ = |bump r idx (E * X) - bump r idx X| +
          partUnity r idx X * |weight (Q := Q) r (E * X) - weight (Q := Q) r X| := by
          rw [abs_mul, abs_of_nonneg hp_bd.1, abs_sub_comm (weight (Q := Q) r X)]
      _ ≤ L0 * d + 1 * ((Fintype.card (GridIdx s b Q) : ℝ) * (L0 * d)) := by
          have hmul : partUnity r idx X * |weight (Q := Q) r (E * X) - weight (Q := Q) r X| ≤
              1 * ((Fintype.card (GridIdx s b Q) : ℝ) * (L0 * d)) :=
            mul_le_mul hp_bd.2 hdiff_W (abs_nonneg _) zero_le_one
          linarith
      _ = (1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (L0 * d) := by ring
  calc |(bump r idx (E * X) - bump r idx X) +
          partUnity r idx X * (weight (Q := Q) r X - weight (Q := Q) r (E * X))| /
        weight (Q := Q) r (E * X)
      ≤ ((1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (L0 * d)) / (1 / 2) := by
        have h1 : |(bump r idx (E * X) - bump r idx X) +
            partUnity r idx X * (weight (Q := Q) r X - weight (Q := Q) r (E * X))| /
            weight (Q := Q) r (E * X) ≤
            ((1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (L0 * d)) / weight (Q := Q) r (E * X) :=
          (div_le_div_iff_of_pos_right hWEXpos).mpr htop
        have h2 : ((1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (L0 * d)) / weight (Q := Q) r (E * X) ≤
            ((1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (L0 * d)) / (1 / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hWEX
        exact h1.trans h2
    _ = (8 * (1 + (Fintype.card (GridIdx s b Q) : ℝ)) * (1 + ((s + 1) * b : ℝ)) / r) * d := by
        dsimp [L0]; ring

private theorem approx_by_partUnity {s b Q : ℕ} (hb : 1 ≤ b) (hQ : 1 ≤ Q) {M r : ℝ}
    (hr : 0 < r)
    (hQbig : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / (2 * (Q : ℝ)) ≤ r / 2)
    {F : Mat s b → ℝ}
    (hFgam : ∀ X γ, IsU s b X → IsU s b γ → (∀ u v, ∃ z : ℤ, γ u v = (z : ℝ)) → F (X * γ) = F X)
    (hFlip : ∀ X E, IsU s b X → IsU s b E →
      ∀ d : ℝ, 0 ≤ d → (∀ u v, |(E - 1) u v| ≤ d) → |F (E * X) - F X| ≤ M * d)
    {X : Mat s b} (hX : IsU s b X) :
    |F X - ∑ idx : GridIdx s b Q, F (gridMat idx) * partUnity r idx X| ≤ M * r := by
  have hWX : (1 / 2 : ℝ) ≤ weight (Q := Q) r X := weight_ge_half hb hQ hr hQbig hX
  have hsum1 : ∑ idx : GridIdx s b Q, partUnity r idx X = 1 := partUnity_sum_one hWX
  have hdiff : F X - ∑ idx : GridIdx s b Q, F (gridMat idx) * partUnity r idx X =
      ∑ idx : GridIdx s b Q, (F X - F (gridMat idx)) * partUnity r idx X := by
    have h1 : F X = ∑ idx : GridIdx s b Q, F X * partUnity r idx X := by
      rw [← Finset.mul_sum, hsum1, mul_one]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun idx _ => by ring
  rw [hdiff]
  calc |∑ idx : GridIdx s b Q, (F X - F (gridMat idx)) * partUnity r idx X|
      ≤ ∑ idx : GridIdx s b Q, |(F X - F (gridMat idx)) * partUnity r idx X| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ idx : GridIdx s b Q, (M * r) * partUnity r idx X := by
        refine Finset.sum_le_sum fun idx _ => ?_
        have hp := (partUnity_bounds hr idx hWX).1
        rw [abs_mul, abs_of_nonneg hp]
        by_cases hp0 : partUnity r idx X = 0
        · rw [hp0, mul_zero, mul_zero]
        · have hbump_pos : 0 < bump r idx X := by
            have hWpos : 0 < weight (Q := Q) r X := by linarith
            have hp_pos : 0 < partUnity r idx X := lt_of_le_of_ne hp (Ne.symm hp0)
            exact (div_pos_iff_of_pos_right hWpos).mp hp_pos
          have hdist_lt : distR idx X < r := by
            by_contra hge
            push Not at hge
            have hdiv : 1 ≤ distR idx X / r := (one_le_div hr).mpr hge
            have : bump r idx X = 0 := max_eq_left (by linarith)
            linarith
          obtain ⟨t, ⟨ht0, γ, hγ, hUbd⟩, ht_lt⟩ :=
            Real.lt_sInf_add_pos (distR_nonempty idx X) (sub_pos.mpr hdist_lt)
          change t < distR idx X + (r - distR idx X) at ht_lt
          have ht_le : t ≤ r := by linarith
          let E : Mat s b := X * γ * uInv (gridMat idx)
          have hE : IsU s b E := isU_mul (isU_mul hX hγ.1) (isU_uInv (gridMat_isU idx))
          have hEY : E * gridMat idx = X * γ := by
            dsimp [E]
            rw [Matrix.mul_assoc, uInv_mul (gridMat_isU idx), mul_one]
          have hFX : F X = F (E * gridMat idx) := by
            rw [hEY, hFgam X γ hX hγ.1 hγ.2]
          have hosc : |F X - F (gridMat idx)| ≤ M * r := by
            rw [hFX]
            exact hFlip (gridMat idx) E (gridMat_isU idx) hE r hr.le
              (fun u v => (hUbd u v).trans ht_le)
          exact mul_le_mul_of_nonneg_right hosc hp
    _ = M * r := by rw [← Finset.mul_sum, hsum1, mul_one]

private theorem card_upIdx_le (s b : ℕ) :
    Fintype.card (UpIdx s b) ≤ ((s + 1) * b) ^ 2 := by
  calc Fintype.card (UpIdx s b)
      ≤ Fintype.card ((Fin (s + 1) × Fin b) × (Fin (s + 1) × Fin b)) :=
        Fintype.card_subtype_le _
    _ = ((s + 1) * b) ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        ring

private theorem card_gridIdx_le (s b Q : ℕ) :
    (Fintype.card (GridIdx s b Q) : ℝ) ≤ ((2 * Q + 1 : ℕ) : ℝ) ^ (((s + 1) * b) ^ 2) := by
  have h1 : Fintype.card (GridIdx s b Q) = (2 * Q + 1) ^ Fintype.card (UpIdx s b) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have h2 : (2 * Q + 1) ^ Fintype.card (UpIdx s b) ≤ (2 * Q + 1) ^ (((s + 1) * b) ^ 2) :=
    Nat.pow_le_pow_right (by omega) (card_upIdx_le s b)
  exact_mod_cast (h1.le.trans h2)

private theorem nat_pow_le_exp_mul (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x ^ m ≤ Real.exp ((m : ℝ) * x) := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc x ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nat_mul]

private theorem exp_bounds_H2 (s : ℕ) {A K : ℝ} (hK1 : 1 ≤ K) :
    let C : ℝ := ((s + 1 : ℕ) : ℝ) ^ 2 * A + (s + 20 : ℕ)
    (7 + ((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + ((s + 1 : ℕ) : ℝ) + K + K + K ≤ C * K ^ 3) ∧
    (1 + ((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + K ≤ C * K ^ 3) ∧
    (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + K ≤ C * K ^ 3) := by
  intro C
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK1
  have hKK3 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by omega)
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hCK : C * K ^ 3 = ((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + ((s : ℝ) + 20) * K ^ 3 := by
    dsimp [C]; push_cast; ring
  have hs1 : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  have hsK : ((s : ℝ) + 1) + 7 + 3 * K ≤ ((s : ℝ) + 20) * K ^ 3 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hCK, hs1]; linarith
  · rw [hCK]; linarith
  · rw [hCK]; linarith

end OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2

theorem OMA.solution :
    OMA.R_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  open Finset Real OMA.P_Erdos3_erdos_3_variants_gowers_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2 in
  intro s hs
  let A : ℝ := 40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) + (s + 4 : ℕ)
  let C : ℝ := ((s + 1 : ℕ) : ℝ) ^ 2 * A + (s + 20 : ℕ)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, 3, ?_⟩
  intro N b M η δ h H hN hb hM hηpos hηle1 hδpos hδle1 hhbd _ hHsub hHcard _ _ _ _ hcorr K
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlogM : 0 ≤ log M := log_nonneg hM
  have hlogη : 0 ≤ log (1 / η) := log_nonneg ((one_le_div hηpos).mpr hηle1)
  have hlogδ : 0 ≤ log (1 / δ) := log_nonneg ((one_le_div hδpos).mpr hδle1)
  have hK_ge1 : 1 ≤ K := by dsimp [K]; linarith
  have hb_le_K : (b : ℝ) ≤ K := by dsimp [K]; linarith
  have hlogM_le_K : log M ≤ K := by dsimp [K]; linarith
  have hlogη_le_K : log (1 / η) ≤ K := by dsimp [K]; linarith
  have hlogδ_le_K : log (1 / δ) ≤ K := by dsimp [K]; linarith
  let r : ℝ := η / (4 * M)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_le1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one (by positivity)]
    linarith
  let Q : ℕ := ⌈((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r⌉₊ + 1
  have hQ_ge1 : 1 ≤ Q := by dsimp [Q]; omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hQbig : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / (2 * (Q : ℝ)) ≤ r / 2 := by
    have hceil : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r ≤ (Q : ℝ) := by
      have h1 : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r ≤
          (⌈((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r⌉₊ : ℝ) := Nat.le_ceil _
      dsimp [Q]; push_cast at h1 ⊢; linarith
    have hmul : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) ≤ (Q : ℝ) * r :=
      (div_le_iff₀ hr_pos).mp hceil
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h2Q1_le : ((2 * Q + 1 : ℕ) : ℝ) ≤ exp (A * K) := by
    have hceil_lt : (⌈((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r⌉₊ : ℝ) <
        ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hterm : ((s + 1 : ℕ) : ℝ) * (((s + 1) * b : ℝ) ^ (s + 1)) / r =
        4 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * ((b : ℝ) ^ (s + 1)) * (M * (1 / η)) := by
      dsimp [r]; rw [mul_pow]; push_cast; field_simp [hηpos.ne']; ring
    have h2Q_bound : ((2 * Q + 1 : ℕ) : ℝ) ≤
        (40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2))) * ((b : ℝ) ^ (s + 1)) * (M * (1 / η)) := by
      have h1 : (1 : ℝ) ≤ ((b : ℝ) ^ (s + 1)) := one_le_pow₀ hb_ge1
      have h2 : (1 : ℝ) ≤ M * (1 / η) :=
        one_le_mul_of_one_le_of_one_le hM ((one_le_div hηpos).mpr hηle1)
      have h3 : (1 : ℝ) ≤ (((s + 1 : ℕ) : ℝ) ^ (s + 2)) :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ s + 1 by omega))
      have hprod1 : (1 : ℝ) ≤ (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * ((b : ℝ) ^ (s + 1)) * (M * (1 / η)) := by
        have h12 : (1 : ℝ) ≤ (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * ((b : ℝ) ^ (s + 1)) :=
          one_le_mul_of_one_le_of_one_le h3 h1
        exact one_le_mul_of_one_le_of_one_le h12 h2
      dsimp [Q] at *
      push_cast at hceil_lt hterm hprod1 ⊢
      linarith [hceil_lt, hterm, hprod1]
    have hcoef_exp : 40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) ≤
        exp (40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * K) := by
      have h1 : 40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) ≤ 40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * K := by
        nlinarith [show (0 : ℝ) < 40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) by positivity]
      exact h1.trans (by linarith [add_one_le_exp (40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * K)])
    have hb_exp : (b : ℝ) ^ (s + 1) ≤ exp (((s + 1 : ℕ) : ℝ) * K) := by
      calc (b : ℝ) ^ (s + 1) ≤ K ^ (s + 1) := pow_le_pow_left₀ (by positivity) hb_le_K (s + 1)
        _ ≤ exp (((s + 1 : ℕ) : ℝ) * K) := nat_pow_le_exp_mul (s + 1) hK_ge1
    have hMη_exp : M * (1 / η) ≤ exp (2 * K) := by
      have hMeq : M = exp (log M) := (exp_log (by linarith)).symm
      have hηeq : 1 / η = exp (log (1 / η)) := (exp_log (div_pos zero_lt_one hηpos)).symm
      rw [hMeq, hηeq, ← exp_add]
      exact exp_le_exp.mpr (by linarith)
    calc ((2 * Q + 1 : ℕ) : ℝ)
        ≤ (40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2))) * ((b : ℝ) ^ (s + 1)) * (M * (1 / η)) := h2Q_bound
      _ ≤ exp (40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) * K) * exp (((s + 1 : ℕ) : ℝ) * K) *
            exp (2 * K) := by
          have h12 := mul_le_mul hcoef_exp hb_exp (by positivity) (exp_pos _).le
          exact mul_le_mul h12 hMη_exp (by positivity) (by positivity)
      _ = exp ((40 * (((s + 1 : ℕ) : ℝ) ^ (s + 2)) + ((s + 1 : ℕ) : ℝ) + 2) * K) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
      _ ≤ exp (A * K) := by
          apply exp_le_exp.mpr
          dsimp [A]; push_cast; nlinarith
  let cardG : ℝ := (Fintype.card (GridIdx s b Q) : ℝ)
  have hcardG_pos : 0 < cardG := by
    have : 0 < Fintype.card (GridIdx s b Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]; positivity
    dsimp [cardG]
    exact_mod_cast this
  have hcardG_ge1 : 1 ≤ cardG := by
    have : 1 ≤ Fintype.card (GridIdx s b Q) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.one_le_pow _ _ (by omega)
    dsimp [cardG]
    exact_mod_cast this
  have hcardG_le : cardG ≤ exp (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3) := by
    calc cardG ≤ ((2 * Q + 1 : ℕ) : ℝ) ^ (((s + 1) * b) ^ 2) := card_gridIdx_le s b Q
      _ ≤ (exp (A * K)) ^ (((s + 1) * b) ^ 2) := pow_le_pow_left₀ (by positivity) h2Q1_le _
      _ = exp (((((s + 1) * b) ^ 2 : ℕ) : ℝ) * (A * K)) := by rw [← exp_nat_mul]
      _ ≤ exp (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3) := by
          apply exp_le_exp.mpr
          have hbk : ((b : ℝ) ^ 2) ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) hb_le_K 2
          have hcast : (((((s + 1) * b) ^ 2 : ℕ) : ℝ)) = ((s + 1 : ℕ) : ℝ) ^ 2 * (b : ℝ) ^ 2 := by
            push_cast; ring
          rw [hcast]
          have hnonneg : 0 ≤ ((s + 1 : ℕ) : ℝ) ^ 2 * (A * K) := by positivity
          have := mul_le_mul_of_nonneg_left hbk hnonneg
          linarith
  have hpick : ∀ a ∈ H, ∃ idx : GridIdx s b Q, ∃ g : ℕ → Mat s b,
      ((∀ n, IsU s b (g n)) ∧
       (∀ i j : Fin (s + 1), i < j → ∀ p q : Fin b,
         ∃ P : Polynomial ℝ, P.natDegree ≤ j.val - i.val ∧
           ∀ n : ℕ, g n (i, p) (j, q) = P.eval (n : ℝ))) ∧
      (3 * η / (4 * cardG)) * (N : ℝ) ≤ |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)| := by
    intro a ha
    obtain ⟨g, Fa, ⟨hg, hpoly⟩, ⟨hFbd, hFgam, hFlip⟩, hFcorr⟩ := hcorr a ha
    have happrox_sum :
        |∑ x ∈ Icc 1 N, h x * h (x + a) * Fa (g x) -
         ∑ x ∈ Icc 1 N, h x * h (x + a) *
           (∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x))| ≤
        (η / 4) * (N : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ x ∈ Icc 1 N, (h x * h (x + a) * Fa (g x) -
              h x * h (x + a) * (∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x)))|
          ≤ ∑ x ∈ Icc 1 N, |h x * h (x + a) * Fa (g x) -
              h x * h (x + a) * (∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ Icc 1 N, η / 4 := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [← mul_sub, abs_mul, abs_mul]
            have hhh : |h x| * |h (x + a)| ≤ 1 := by
              calc |h x| * |h (x + a)| ≤ 1 * 1 := mul_le_mul (hhbd x) (hhbd (x + a)) (abs_nonneg _) zero_le_one
                _ = 1 := one_mul 1
            have herr := approx_by_partUnity hb hQ_ge1 hr_pos hQbig hFgam hFlip (hg x)
            have hMr : M * r = η / 4 := by dsimp [r]; field_simp [show (M : ℝ) ≠ 0 by linarith]
            rw [hMr] at herr
            calc |h x| * |h (x + a)| *
                    |Fa (g x) - ∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x)|
                ≤ 1 * (η / 4) := mul_le_mul hhh herr (abs_nonneg _) zero_le_one
              _ = η / 4 := one_mul _
        _ = (η / 4) * (N : ℝ) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : N + 1 - 1 = N := by omega
            rw [this]; ring
    have htri := abs_sub_abs_le_abs_sub
      (∑ x ∈ Icc 1 N, h x * h (x + a) * Fa (g x))
      (∑ x ∈ Icc 1 N, h x * h (x + a) *
        (∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x)))
    have h34 : (3 * η / 4) * (N : ℝ) ≤
        |∑ x ∈ Icc 1 N, h x * h (x + a) *
          (∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x))| := by
      linarith
    have hswap :
        ∑ x ∈ Icc 1 N, h x * h (x + a) *
          (∑ idx : GridIdx s b Q, Fa (gridMat idx) * partUnity r idx (g x)) =
        ∑ idx : GridIdx s b Q, Fa (gridMat idx) *
          (∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)) := by
      trans ∑ x ∈ Icc 1 N, ∑ idx : GridIdx s b Q,
          Fa (gridMat idx) * (h x * h (x + a) * partUnity r idx (g x))
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun idx _ => by rw [Finset.mul_sum]
    have hsum_idx : (3 * η / 4) * (N : ℝ) ≤
        ∑ idx : GridIdx s b Q, |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)| := by
      calc (3 * η / 4) * (N : ℝ)
          ≤ |∑ idx : GridIdx s b Q, Fa (gridMat idx) *
              (∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x))| := by rwa [← hswap]
        _ ≤ ∑ idx : GridIdx s b Q, |Fa (gridMat idx) *
              (∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ idx : GridIdx s b Q, |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)| := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [abs_mul]
            calc |Fa (gridMat idx)| * |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)|
                ≤ 1 * |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)| :=
                  mul_le_mul_of_nonneg_right (hFbd (gridMat idx) (gridMat_isU idx)) (abs_nonneg _)
              _ = _ := one_mul _
    have hex_idx : ∃ idx : GridIdx s b Q,
        (3 * η / (4 * cardG)) * (N : ℝ) ≤
          |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)| := by
      by_contra hall
      push Not at hall
      have hne : (Finset.univ : Finset (GridIdx s b Q)).Nonempty := by
        rw [Finset.univ_nonempty_iff]
        exact ⟨fun _ => ⟨0, by omega⟩⟩
      have hlt : ∑ idx : GridIdx s b Q, |∑ x ∈ Icc 1 N, h x * h (x + a) * partUnity r idx (g x)| <
          ∑ _idx : GridIdx s b Q, ((3 * η / (4 * cardG)) * (N : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne (fun idx _ => hall idx)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      have heq : cardG * ((3 * η / (4 * cardG)) * (N : ℝ)) = (3 * η / 4) * (N : ℝ) := by
        field_simp [hcardG_pos.ne']
      linarith
    obtain ⟨idx, hidx⟩ := hex_idx
    exact ⟨idx, g, ⟨hg, hpoly⟩, hidx⟩
  choose idxOf gOf hgOf hcorrOf using hpick
  let fiber (idx : GridIdx s b Q) : Finset ℕ :=
    H.filter (fun a => ∃ ha : a ∈ H, idxOf a ha = idx)
  have hsum_fib : ∑ idx : GridIdx s b Q, ((fiber idx).card : ℝ) = (H.card : ℝ) := by
    have hnat : ∑ idx : GridIdx s b Q, (fiber idx).card = H.card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, fiber, Finset.mem_filter]
        constructor
        · rintro ⟨_, ha, _, _⟩; exact ha
        · intro ha; exact ⟨idxOf a ha, ha, ha, rfl⟩
      · intro idx1 _ idx2 _ hne
        change Disjoint (fiber idx1) (fiber idx2)
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨_, h1⟩ := (Finset.mem_filter.mp ha1).2
        obtain ⟨_, h2⟩ := (Finset.mem_filter.mp ha2).2
        exact hne (h1.symm.trans h2)
    exact_mod_cast hnat
  have hex_fib : ∃ idx0 : GridIdx s b Q, (δ / cardG) * (N : ℝ) ≤ ((fiber idx0).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hne : (Finset.univ : Finset (GridIdx s b Q)).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact ⟨fun _ => ⟨0, by omega⟩⟩
    have hlt : ∑ idx : GridIdx s b Q, ((fiber idx).card : ℝ) <
        ∑ _idx : GridIdx s b Q, ((δ / cardG) * (N : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne (fun idx _ => hall idx)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_fib] at hlt
    have heq : cardG * ((δ / cardG) * (N : ℝ)) = δ * (N : ℝ) := by
      field_simp [hcardG_pos.ne']
    linarith
  obtain ⟨idx0, hidx0⟩ := hex_fib
  have hK3_ge1 : 1 ≤ K ^ 3 := one_le_pow₀ hK_ge1
  have hK_le_K3 : K ≤ K ^ 3 := by
    calc K = K ^ 1 := (pow_one K).symm
      _ ≤ K ^ 3 := pow_le_pow_right₀ hK_ge1 (by omega)
  have hlip_le :
      8 * (1 + cardG) * (1 + ((s + 1) * b : ℝ)) / r ≤ exp (C * K ^ 3) := by
    have h1 : 1 + cardG ≤ 2 * cardG := by linarith
    have h2 : 1 + ((s + 1) * b : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) * (b : ℝ) := by
      have h1sb : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * (b : ℝ) :=
        one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ s + 1 by omega)) hb_ge1
      push_cast at h1sb ⊢; linarith
    have h3 : 8 * (1 + cardG) * (1 + ((s + 1) * b : ℝ)) / r ≤
        128 * cardG * ((s + 1 : ℕ) : ℝ) * (b : ℝ) * M * (1 / η) := by
      have hrw : 128 * cardG * ((s + 1 : ℕ) : ℝ) * (b : ℝ) * M * (1 / η) =
          8 * (2 * cardG) * (2 * ((s + 1 : ℕ) : ℝ) * (b : ℝ)) / r := by
        dsimp [r]; field_simp [hηpos.ne']; ring
      rw [hrw]
      apply (div_le_div_iff_of_pos_right hr_pos).mpr
      have hm1 : 8 * (1 + cardG) ≤ 8 * (2 * cardG) := by linarith
      exact mul_le_mul hm1 h2 (by positivity) (by positivity)
    have h128' : (128 : ℝ) ≤ exp 7 := by
      have he : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
      have h7 : (2 : ℝ) ^ 7 ≤ (exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
      rw [← exp_nat_mul] at h7
      norm_num at h7
      exact h7
    have hs1_exp : ((s + 1 : ℕ) : ℝ) ≤ exp ((s + 1 : ℕ) : ℝ) := by
      linarith [add_one_le_exp ((s + 1 : ℕ) : ℝ)]
    have hb_exp : (b : ℝ) ≤ exp K := hb_le_K.trans (by linarith [add_one_le_exp K])
    have hM_exp : M ≤ exp K := by
      rw [← exp_log (by linarith : 0 < M)]; exact exp_le_exp.mpr hlogM_le_K
    have hη_exp : 1 / η ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hηpos)]; exact exp_le_exp.mpr hlogη_le_K
    calc 8 * (1 + cardG) * (1 + ((s + 1) * b : ℝ)) / r
        ≤ 128 * cardG * ((s + 1 : ℕ) : ℝ) * (b : ℝ) * M * (1 / η) := h3
      _ ≤ exp 7 * exp (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3) * exp ((s + 1 : ℕ) : ℝ) *
            exp K * exp K * exp K := by
          have m1 := mul_le_mul h128' hcardG_le hcardG_pos.le (exp_pos _).le
          have m2 := mul_le_mul m1 hs1_exp (by positivity) (by positivity)
          have m3 := mul_le_mul m2 hb_exp (by positivity) (by positivity)
          have m4 := mul_le_mul m3 hM_exp (by positivity) (by positivity)
          exact mul_le_mul m4 hη_exp (by positivity) (by positivity)
      _ = exp (7 + ((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + ((s + 1 : ℕ) : ℝ) + K + K + K) := by
          simp only [← exp_add]
      _ ≤ exp (C * K ^ 3) := exp_le_exp.mpr (exp_bounds_H2 s hK_ge1).1
  have hη'_le : exp (-(C * K ^ 3)) ≤ 3 * η / (4 * cardG) := by
    have h43 : (4 / 3 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hη_inv : 1 / η ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hηpos)]; exact exp_le_exp.mpr hlogη_le_K
    have hinv_le : (4 * cardG) / (3 * η) ≤ exp (C * K ^ 3) := by
      have hrw : (4 * cardG) / (3 * η) = (4 / 3) * cardG * (1 / η) := by field_simp [hηpos.ne']
      rw [hrw]
      calc (4 / 3) * cardG * (1 / η)
          ≤ exp 1 * exp (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3) * exp K := by
            have m1 := mul_le_mul h43 hcardG_le hcardG_pos.le (exp_pos _).le
            exact mul_le_mul m1 hη_inv (by positivity) (by positivity)
        _ = exp (1 + ((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + K) := by
            rw [← exp_add, ← exp_add]
        _ ≤ exp (C * K ^ 3) := exp_le_exp.mpr (exp_bounds_H2 s hK_ge1).2.1
    rw [exp_neg]
    have h1 : (exp (C * K ^ 3))⁻¹ ≤ ((4 * cardG) / (3 * η))⁻¹ :=
      inv_anti₀ (by positivity) hinv_le
    rwa [inv_div] at h1
  have hδ'_le : exp (-(C * K ^ 3)) ≤ δ / cardG := by
    have hδ_inv : 1 / δ ≤ exp K := by
      rw [← exp_log (div_pos zero_lt_one hδpos)]; exact exp_le_exp.mpr hlogδ_le_K
    have hinv_le : cardG / δ ≤ exp (C * K ^ 3) := by
      rw [div_eq_mul_one_div]
      calc cardG * (1 / δ)
          ≤ exp (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3) * exp K :=
            mul_le_mul hcardG_le hδ_inv (by positivity) (exp_pos _).le
        _ = exp (((s + 1 : ℕ) : ℝ) ^ 2 * A * K ^ 3 + K) := by rw [← exp_add]
        _ ≤ exp (C * K ^ 3) := exp_le_exp.mpr (exp_bounds_H2 s hK_ge1).2.2
    rw [exp_neg]
    have h1 : (exp (C * K ^ 3))⁻¹ ≤ (cardG / δ)⁻¹ :=
      inv_anti₀ (by positivity) hinv_le
    rwa [inv_div] at h1
  refine ⟨partUnity r idx0, fiber idx0, ⟨?_, ?_, ?_⟩, Finset.filter_subset _ _, ?_, ?_⟩
  · intro X hX
    have hbd := partUnity_bounds hr_pos idx0 (weight_ge_half hb hQ_ge1 hr_pos hQbig hX)
    rw [abs_le]; constructor <;> linarith
  · intro X γ _ hγ hγz
    exact partUnity_mul_gamma r idx0 ⟨hγ, hγz⟩
  · intro X E hX hE d hd hEbd
    exact (partUnity_lip hb hQ_ge1 hr_pos hr_le1 hd hQbig idx0 hX hE hEbd).trans
      (mul_le_mul_of_nonneg_right hlip_le hd)
  · exact (mul_le_mul_of_nonneg_right hδ'_le hNpos.le).trans hidx0
  · intro a ha
    have haH : a ∈ H := (Finset.mem_filter.mp ha).1
    obtain ⟨haH', hidx_eq⟩ := (Finset.mem_filter.mp ha).2
    refine ⟨gOf a haH', hgOf a haH', ?_⟩
    have hcorr_a := hcorrOf a haH'
    rw [hidx_eq] at hcorr_a
    exact (mul_le_mul_of_nonneg_right hη'_le hNpos.le).trans hcorr_a
