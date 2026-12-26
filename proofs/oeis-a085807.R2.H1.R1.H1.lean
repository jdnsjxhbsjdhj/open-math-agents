import OMAReductions.R_oeis_a085807_R2_H1_R1

-- Step oeis-a085807.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a085807.R2.H1.R1
-- Credit: @ordinarybob

open Finset

namespace BandOccupancyMonotone

/-- Distance `|i - j|` as a natural number. -/
private def dval {n : ℕ} (i j : Fin n) : ℕ := ((i.val : ℤ) - j.val).natAbs

private lemma dval_comm {n : ℕ} (i j : Fin n) : dval i j = dval j i := by
  unfold dval
  rw [← Int.natAbs_neg, neg_sub]

private lemma dval_eq_sub_of_le {n : ℕ} {i j : Fin n} (h : i.val ≤ j.val) :
    dval i j = j.val - i.val := by
  unfold dval
  omega

private lemma dval_eq_sub_of_ge {n : ℕ} {i j : Fin n} (h : j.val ≤ i.val) :
    dval i j = i.val - j.val := by
  unfold dval
  omega

private lemma dval_rev {n : ℕ} (i j : Fin n) : dval i.rev j.rev = dval i j := by
  unfold dval
  have hi := i.isLt
  have hj := j.isLt
  simp only [Fin.val_rev]
  omega

/-- Definitional mirror of `ToeplitzComparison.band`. -/
private def band' {n : ℕ} (i j : Fin n) : Fin n :=
  ⟨((i.val : ℤ) - j.val).natAbs, by
    have := i.isLt
    have := j.isLt
    omega⟩

private def term' {n : ℕ} (f : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ i, (f (band' i (σ i)).val : ℝ)

private noncomputable def score' (n : ℕ) (d : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if band' i (σ i) = d then term' id σ else 0

/-- Natural-number weight of a permutation `σ` in the distance matrix. -/
private def termNat {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ i : Fin n, dval i (σ i)

/-- Natural-number score of band `d`. -/
private def scoreNat (n : ℕ) (d : Fin n) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
    if band' i (σ i) = d then termNat σ else 0

private lemma score'_eq_natCast (n : ℕ) (d : Fin n) :
    score' n d = (scoreNat n d : ℝ) := by
  unfold score' scoreNat term' termNat dval band'
  push_cast
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- Product of `dval j (σ j)` over all rows `j ≠ r`. -/
private def minorProd {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∏ j ∈ Finset.univ.erase r, dval j (σ j)

/-- Minor permanent `W(r, c)`: sum of `minorProd r σ` over `σ` with `σ r = c`. -/
private def W {n : ℕ} (r c : Fin n) : ℕ :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c), minorProd r σ

private lemma termNat_eq_mul_minorProd {n : ℕ} (r : Fin n) (σ : Equiv.Perm (Fin n)) :
    termNat σ = dval r (σ r) * minorProd r σ := by
  unfold termNat minorProd
  rw [← Finset.mul_prod_erase Finset.univ (fun j => dval j (σ j)) (Finset.mem_univ r)]

/-- Transpose symmetry: `W c r = W r c`. -/
private lemma W_transpose {n : ℕ} (r c : Fin n) : W c r = W r c := by
  unfold W
  refine Finset.sum_bij (fun σ _ => σ⁻¹) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact (Equiv.symm_apply_eq σ).mpr hσ.symm
  · intro σ₁ _ σ₂ _ h
    exact inv_injective h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨τ⁻¹, ?_, inv_inv τ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.symm_apply_eq τ).mpr hτ.symm
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    unfold minorProd
    refine Finset.prod_bij (fun j _ => σ j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      intro hEq
      exact hj (σ.injective (hEq.trans hσ.symm))
    · intro j₁ _ j₂ _ h
      exact σ.injective h
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      refine ⟨σ⁻¹ b, ?_, σ.apply_symm_apply b⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hEq
      apply hb
      have := congrArg σ hEq
      simpa [hσ] using this
    · intro j _
      rw [show σ⁻¹ (σ j) = j from σ.symm_apply_apply j, dval_comm]

/-- Reversal symmetry: `W r.rev c.rev = W r c`. -/
private lemma W_rev {n : ℕ} (r c : Fin n) : W r.rev c.rev = W r c := by
  let revP : Equiv.Perm (Fin n) := Fin.revPerm
  have hrev_mul : revP * revP = 1 := by ext x; simp [revP]
  unfold W
  refine Finset.sum_bij (fun σ _ => revP * σ * revP) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp only [Equiv.Perm.mul_apply, revP, Fin.revPerm_apply]
    rw [hσ, Fin.rev_rev]
  · intro σ₁ _ σ₂ _ h
    have h1 := congrArg (fun τ => revP * τ * revP) h
    have h2 : ∀ τ : Equiv.Perm (Fin n), revP * (revP * τ * revP) * revP = τ := fun τ => by
      calc revP * (revP * τ * revP) * revP
          = (revP * revP) * τ * (revP * revP) := by simp [mul_assoc]
        _ = τ := by rw [hrev_mul, one_mul, mul_one]
    rwa [h2, h2] at h1
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨revP * τ * revP, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, revP,
        Fin.revPerm_apply]
      rw [Fin.rev_rev, hτ]
    · calc revP * (revP * τ * revP) * revP
          = (revP * revP) * τ * (revP * revP) := by simp [mul_assoc]
        _ = τ := by rw [hrev_mul, one_mul, mul_one]
  · intro σ _
    unfold minorProd
    refine Finset.prod_bij (fun j _ => j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
      intro hEq
      exact hj (Fin.rev_injective (by simpa using hEq))
    · intro j₁ _ j₂ _ h
      exact Fin.rev_injective h
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      refine ⟨b.rev, ?_, Fin.rev_rev b⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hEq
      exact hb (Fin.rev_injective (by simpa using hEq))
    · intro j _
      simp only [Equiv.Perm.mul_apply, revP, Fin.revPerm_apply]
      rw [Fin.rev_rev, dval_rev]

/-- Band score decomposes into `2 * d * ∑ r, W(r, r + d)`. -/
private lemma scoreNat_eq {n d : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) :
    scoreNat n ⟨d, hdn⟩ =
      2 * d * ∑ r : Fin (n - d), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) := by
  unfold scoreNat
  rw [Finset.sum_comm]
  have hrow : ∀ i : Fin n,
      (∑ σ : Equiv.Perm (Fin n),
        if band' i (σ i) = ⟨d, hdn⟩ then termNat σ else 0) =
      ∑ j : Fin n, if dval i j = d then d * W i j else 0 := by
    intro i
    have hpart : ∀ σ : Equiv.Perm (Fin n),
        (if band' i (σ i) = ⟨d, hdn⟩ then termNat σ else 0) =
        ∑ j : Fin n, if σ i = j then (if dval i j = d then d * minorProd i σ else 0) else 0 := by
      intro σ
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hiff : band' i (σ i) = ⟨d, hdn⟩ ↔ dval i (σ i) = d := by
        simp [band', dval, Fin.ext_iff]
      by_cases h : dval i (σ i) = d
      · rw [if_pos (hiff.mpr h), if_pos h, termNat_eq_mul_minorProd i σ, h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    simp_rw [hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : dval i j = d
    · simp only [h, ↓reduceIte, W, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    · simp [h]
  simp_rw [hrow]
  have hsplit : ∀ i j : Fin n,
      (if dval i j = d then d * W i j else 0) =
      (if j.val = i.val + d then d * W i j else 0) +
      (if i.val = j.val + d then d * W i j else 0) := by
    intro i j
    unfold dval
    by_cases h1 : j.val = i.val + d
    · have h2 : ¬ (i.val = j.val + d) := by omega
      have h3 : ((i.val : ℤ) - j.val).natAbs = d := by omega
      rw [if_pos h3, if_pos h1, if_neg h2, add_zero]
    · by_cases h2 : i.val = j.val + d
      · have h3 : ((i.val : ℤ) - j.val).natAbs = d := by omega
        rw [if_pos h3, if_neg h1, if_pos h2, zero_add]
      · have h3 : ((i.val : ℤ) - j.val).natAbs ≠ d := by omega
        rw [if_neg h3, if_neg h1, if_neg h2, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hupper : (∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + d then d * W i j else 0) =
      d * ∑ r : Fin (n - d), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) := by
    rw [Finset.mul_sum]
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, if j.val = i.val + d then d * W i j else 0) =
        if h : i.val < n - d then d * W i ⟨i.val + d, by omega⟩ else 0 := by
      intro i
      by_cases h : i.val < n - d
      · rw [dif_pos h]
        have hlt : i.val + d < n := by omega
        rw [Finset.sum_eq_single ⟨i.val + d, hlt⟩]
        · simp
        · intro j _ hj
          have hne : j.val ≠ i.val + d := fun heq => hj (Fin.ext heq)
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : j.val ≠ i.val + d := by have := j.isLt; omega
        simp [hne]
    simp_rw [hinner]
    rw [← Finset.sum_subset (Finset.filter_subset (fun i : Fin n => i.val < n - d) Finset.univ)]
    · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r _
        refine ⟨⟨r.val, by omega⟩, ?_, by ext; rfl⟩
        simp [r.isLt]
      · intro i hi
        simp [(Finset.mem_filter.mp hi).2]
    · intro i _ hi
      have hnot : ¬ (i.val < n - d) := by simpa using hi
      rw [dif_neg hnot]
  have hlower : (∑ i : Fin n, ∑ j : Fin n, if i.val = j.val + d then d * W i j else 0) =
      d * ∑ r : Fin (n - d), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) := by
    rw [Finset.sum_comm]
    have htr : ∀ j i : Fin n,
        (if i.val = j.val + d then d * W i j else 0) =
        (if i.val = j.val + d then d * W j i else 0) := by
      intro j i; rw [W_transpose]
    simp_rw [htr]
    exact hupper
  rw [hupper, hlower]
  ring

/-! ### 2-swap and 3-cycle minor product identities -/

private lemma minorProd_swap {n : ℕ} {r i : Fin n} (hri : r ≠ i) (σ : Equiv.Perm (Fin n)) :
    minorProd r (σ * Equiv.swap r i) =
      dval i (σ r) * ∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j) := by
  unfold minorProd
  have hi_mem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hi_mem]
  have h1 : (σ * Equiv.swap r i) i = σ r := by simp
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj1 : j ≠ i := (Finset.mem_erase.mp hj).1
  have hj2 : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  simp [Equiv.swap_apply_of_ne_of_ne hj2 hj1]

private lemma minorProd_factor_i {n : ℕ} {r i : Fin n} (hri : r ≠ i) (σ : Equiv.Perm (Fin n)) :
    minorProd r σ = dval i (σ i) * ∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j) := by
  unfold minorProd
  have hi_mem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hi_mem]

private lemma minorProd_three_cycle {n : ℕ} {r i u : Fin n}
    (hri : r ≠ i) (hru : r ≠ u) (hiu : i ≠ u) (σ : Equiv.Perm (Fin n)) :
    minorProd r (σ * Equiv.swap r u * Equiv.swap r i) =
      dval i (σ u) * dval u (σ r) *
        ∏ j ∈ ((Finset.univ.erase r).erase i).erase u, dval j (σ j) := by
  unfold minorProd
  have hi_mem : i ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hri.symm, Finset.mem_univ i⟩
  have hu_mem : u ∈ (Finset.univ.erase r).erase i :=
    Finset.mem_erase.mpr ⟨hiu.symm, Finset.mem_erase.mpr ⟨hru.symm, Finset.mem_univ u⟩⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase r) _ hi_mem]
  rw [← Finset.mul_prod_erase ((Finset.univ.erase r).erase i) _ hu_mem]
  have h1 : (σ * Equiv.swap r u * Equiv.swap r i) i = σ u := by
    simp [Equiv.Perm.mul_apply]
  have h2 : (σ * Equiv.swap r u * Equiv.swap r i) u = σ r := by
    simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hru.symm hiu.symm]
  rw [h1, h2, ← mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hju : j ≠ u := (Finset.mem_erase.mp hj).1
  have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
  have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hjr hji,
    Equiv.swap_apply_of_ne_of_ne hjr hju]

private lemma three_cycle_apply_r {n : ℕ} {r i u : Fin n} (hri : r ≠ i) (hiu : i ≠ u)
    (σ : Equiv.Perm (Fin n)) :
    (σ * Equiv.swap r u * Equiv.swap r i) r = σ i := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hri.symm hiu]

private lemma three_cycle_apply_u {n : ℕ} {r i u : Fin n} (hru : r ≠ u) (hiu : i ≠ u)
    (σ : Equiv.Perm (Fin n)) :
    (σ * Equiv.swap r u * Equiv.swap r i) u = σ r := by
  simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hru.symm hiu.symm]

/-- Bijection `{σ | σ r = c} ≃ {τ | τ r = c₀}` via `σ ↦ σ * swap r (σ⁻¹ c₀)`. -/
private lemma sum_swap_eq_W {n : ℕ} {r c₀ c : Fin n} :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c),
      minorProd r (σ * Equiv.swap r (σ⁻¹ c₀)) = W r c₀ := by
  unfold W
  refine Finset.sum_bij (fun σ _ => σ * Equiv.swap r (σ⁻¹ c₀)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply,
      Equiv.swap_apply_left]
    exact σ.apply_symm_apply c₀
  · intro σ₁ hσ₁ σ₂ hσ₂ hEq
    have h1 : σ₁ r = c := (Finset.mem_filter.mp hσ₁).2
    have h2 : σ₂ r = c := (Finset.mem_filter.mp hσ₂).2
    let τ := σ₁ * Equiv.swap r (σ₁⁻¹ c₀)
    have hu1 : τ (σ₁⁻¹ c₀) = c := by simp [τ, h1]
    have hu2 : τ (σ₂⁻¹ c₀) = c := by rw [show τ = σ₂ * Equiv.swap r (σ₂⁻¹ c₀) from hEq]; simp [h2]
    have hi : σ₁⁻¹ c₀ = σ₂⁻¹ c₀ := τ.injective (hu1.trans hu2.symm)
    rw [hi] at hEq
    exact mul_right_cancel hEq
  · intro τ hτ
    have hτr : τ r = c₀ := (Finset.mem_filter.mp hτ).2
    let σ := τ * Equiv.swap r (τ⁻¹ c)
    have hσr : σ r = c := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact τ.apply_symm_apply c
    have hσi : σ⁻¹ c₀ = τ⁻¹ c := by
      apply σ.injective
      rw [show σ (σ⁻¹ c₀) = c₀ from σ.apply_symm_apply c₀]
      simp [σ, hτr]
    refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσr⟩, ?_⟩
    rw [hσi]
    dsimp only [σ]
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]

/-! ### Generic 3-cycle double-counting bound -/

private lemma bad_sum_bound {n : ℕ} (r c₀ c : Fin n)
    (BadI Pool : Finset (Fin n))
    (hr_not_BadI : r ∉ BadI) (hc₀_not_Pool : c₀ ∉ Pool) (hc_not_Pool : c ∉ Pool)
    (hdisj : Disjoint BadI Pool)
    (D_lo D_hi : ℕ)
    (hD : ∀ i ∈ BadI, ∀ u ∈ Pool, ∀ v ∈ Pool, D_lo ≤ dval i v * dval u c ∧ dval u v ≤ D_hi) :
    (2 * Pool.card + 1 - n) * D_lo *
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
        ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j)) ≤
    D_hi * BadI.card * W r c₀ := by
  let Sbad := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI)
  let Tset := Finset.univ.filter (fun τ : Equiv.Perm (Fin n) => τ r = c₀)
  let U : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => Pool.filter (fun u => σ u ∈ Pool)
  have hU_card : ∀ σ ∈ Sbad, 2 * Pool.card + 1 - n ≤ (U σ).card := by
    intro σ hσ
    obtain ⟨_, hσi⟩ := (Finset.mem_filter.mp hσ).2
    let i := σ⁻¹ c₀
    have hi_not_Pool : i ∉ Pool := Finset.disjoint_left.mp hdisj hσi
    let Q := Finset.univ.filter (fun u : Fin n => σ u ∈ Pool)
    have hQ_card : Q.card = Pool.card := by
      refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
      · intro u hu; exact (Finset.mem_filter.mp hu).2
      · intro u₁ _ u₂ _ h; exact σ.injective h
      · intro v hv
        exact ⟨σ⁻¹ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩, by simp⟩
    have hPQ_sub : Pool ∪ Q ⊆ Finset.univ.erase i := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      rcases Finset.mem_union.mp hx with hxP | hxQ
      · exact hi_not_Pool hxP
      · have h1 : σ i ∈ Pool := (Finset.mem_filter.mp hxQ).2
        have h2 : σ i = c₀ := by simp [i]
        exact hc₀_not_Pool (h2 ▸ h1)
    have hPQ_card : (Pool ∪ Q).card ≤ n - 1 := by
      have h1 := Finset.card_le_card hPQ_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hU_eq : U σ = Pool ∩ Q := by ext u; simp [U, Q]
    have hinc := Finset.card_union_add_card_inter Pool Q
    rw [hQ_card, ← hU_eq] at hinc
    omega
  have hstep : ∀ σ ∈ Sbad,
      (2 * Pool.card + 1 - n) * D_lo *
        (∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j)) ≤
      D_hi * ∑ u ∈ U σ, minorProd r (σ * Equiv.swap r u * Equiv.swap r (σ⁻¹ c₀)) := by
    intro σ hσ
    obtain ⟨hσr, hσi⟩ := (Finset.mem_filter.mp hσ).2
    let i := σ⁻¹ c₀
    have hri : r ≠ i := fun h => hr_not_BadI (h ▸ hσi)
    have hterm : ∀ u ∈ U σ,
        D_lo * (∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j)) ≤
        D_hi * minorProd r (σ * Equiv.swap r u * Equiv.swap r i) := by
      intro u hu
      have huP : u ∈ Pool := (Finset.mem_filter.mp hu).1
      have hσuP : σ u ∈ Pool := (Finset.mem_filter.mp hu).2
      have hru : r ≠ u := fun h => hc_not_Pool (hσr ▸ (h ▸ hσuP))
      have hiu : i ≠ u := fun h => Finset.disjoint_left.mp hdisj hσi (by change i ∈ Pool; rwa [h])
      have hu_mem : u ∈ (Finset.univ.erase r).erase i :=
        Finset.mem_erase.mpr ⟨hiu.symm, Finset.mem_erase.mpr ⟨hru.symm, Finset.mem_univ u⟩⟩
      rw [← Finset.mul_prod_erase ((Finset.univ.erase r).erase i) _ hu_mem]
      rw [minorProd_three_cycle hri hru hiu σ, hσr]
      obtain ⟨hlo, hhi⟩ := hD i hσi u huP (σ u) hσuP
      set P := ∏ j ∈ ((Finset.univ.erase r).erase i).erase u, dval j (σ j)
      calc D_lo * (dval u (σ u) * P)
          = (D_lo * dval u (σ u)) * P := by ring
        _ ≤ ((dval i (σ u) * dval u c) * D_hi) * P :=
            Nat.mul_le_mul_right P (Nat.mul_le_mul hlo hhi)
        _ = D_hi * (dval i (σ u) * dval u c * P) := by ring
    calc (2 * Pool.card + 1 - n) * D_lo *
          (∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j))
        ≤ (U σ).card * (D_lo * ∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j)) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_right _ (hU_card σ hσ)
      _ = ∑ _u ∈ U σ, (D_lo * ∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U σ, (D_hi * minorProd r (σ * Equiv.swap r u * Equiv.swap r i)) :=
          Finset.sum_le_sum hterm
      _ = D_hi * ∑ u ∈ U σ, minorProd r (σ * Equiv.swap r u * Equiv.swap r i) := by
          rw [Finset.mul_sum]
  let F : (Σ _ : Equiv.Perm (Fin n), Fin n) → Equiv.Perm (Fin n) × Fin n :=
    fun x => (x.1 * Equiv.swap r x.2 * Equiv.swap r (x.1⁻¹ c₀), x.1⁻¹ c₀)
  have hF_mem : ∀ x ∈ Sbad.sigma U, F x ∈ Tset ×ˢ BadI := by
    intro x hx
    obtain ⟨hσ, hu⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hσr, hσi⟩ := (Finset.mem_filter.mp hσ).2
    have huP : x.2 ∈ Pool := (Finset.mem_filter.mp hu).1
    have hσuP : x.1 x.2 ∈ Pool := (Finset.mem_filter.mp hu).2
    have hri : r ≠ x.1⁻¹ c₀ := fun h => hr_not_BadI (h ▸ hσi)
    have hiu : x.1⁻¹ c₀ ≠ x.2 := fun h => Finset.disjoint_left.mp hdisj hσi (by rwa [h])
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hσi⟩
    dsimp only [F]
    rw [three_cycle_apply_r hri hiu x.1]
    exact x.1.apply_symm_apply c₀
  have hF_inj : ∀ x₁ ∈ Sbad.sigma U, ∀ x₂ ∈ Sbad.sigma U, F x₁ = F x₂ → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq
    obtain ⟨hσ₁, hu₁⟩ := Finset.mem_sigma.mp hx₁
    obtain ⟨hσ₂, hu₂⟩ := Finset.mem_sigma.mp hx₂
    obtain ⟨hσ₁r, hσ₁i⟩ := (Finset.mem_filter.mp hσ₁).2
    obtain ⟨hσ₂r, hσ₂i⟩ := (Finset.mem_filter.mp hσ₂).2
    have hru₁ : r ≠ x₁.2 := fun h => hc_not_Pool (hσ₁r ▸ (h ▸ (Finset.mem_filter.mp hu₁).2))
    have hiu₁ : x₁.1⁻¹ c₀ ≠ x₁.2 := fun h => Finset.disjoint_left.mp hdisj hσ₁i (by rw [h]; exact (Finset.mem_filter.mp hu₁).1)
    have hru₂ : r ≠ x₂.2 := fun h => hc_not_Pool (hσ₂r ▸ (h ▸ (Finset.mem_filter.mp hu₂).2))
    have hiu₂ : x₂.1⁻¹ c₀ ≠ x₂.2 := fun h => Finset.disjoint_left.mp hdisj hσ₂i (by rw [h]; exact (Finset.mem_filter.mp hu₂).1)
    have hτ : (F x₁).1 = (F x₂).1 := congrArg Prod.fst hEq
    have hi : x₁.1⁻¹ c₀ = x₂.1⁻¹ c₀ := congrArg Prod.snd hEq
    have hu1 : (F x₁).1 x₁.2 = c := by dsimp only [F]; rw [three_cycle_apply_u hru₁ hiu₁, hσ₁r]
    have hu2 : (F x₁).1 x₂.2 = c := by rw [hτ]; dsimp only [F]; rw [three_cycle_apply_u hru₂ hiu₂, hσ₂r]
    have hu : x₁.2 = x₂.2 := (F x₁).1.injective (hu1.trans hu2.symm)
    have hσ_eq : x₁.1 = x₂.1 := by
      dsimp only [F] at hτ
      rw [hi, hu] at hτ
      exact mul_right_cancel (mul_right_cancel hτ)
    cases x₁; cases x₂
    simp only at hσ_eq hu
    subst hσ_eq; subst hu; rfl
  have hsum1 :
      (2 * Pool.card + 1 - n) * D_lo *
        (∑ σ ∈ Sbad, ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j)) ≤
      D_hi * ∑ x ∈ Sbad.sigma U, minorProd r (F x).1 := by
    rw [Finset.mul_sum, Finset.sum_sigma, Finset.mul_sum]
    exact Finset.sum_le_sum hstep
  have hsum2 :
      ∑ x ∈ Sbad.sigma U, minorProd r (F x).1 ≤ ∑ y ∈ Tset ×ˢ BadI, minorProd r y.1 := by
    calc ∑ x ∈ Sbad.sigma U, minorProd r (F x).1
        = ∑ y ∈ (Sbad.sigma U).image F, minorProd r y.1 :=
          (Finset.sum_image (f := fun y : Equiv.Perm (Fin n) × Fin n => minorProd r y.1)
            fun x₁ hx₁ x₂ hx₂ h =>
            hF_inj x₁ (Finset.mem_coe.mp hx₁) x₂ (Finset.mem_coe.mp hx₂) h).symm
      _ ≤ ∑ y ∈ Tset ×ˢ BadI, minorProd r y.1 :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hF_mem)
  have hprod : ∑ y ∈ Tset ×ˢ BadI, minorProd r y.1 = BadI.card * W r c₀ := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    rfl
  calc (2 * Pool.card + 1 - n) * D_lo *
        (∑ σ ∈ Sbad, ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j))
      ≤ D_hi * ∑ x ∈ Sbad.sigma U, minorProd r (F x).1 := hsum1
    _ ≤ D_hi * ∑ y ∈ Tset ×ˢ BadI, minorProd r y.1 := Nat.mul_le_mul_left D_hi hsum2
    _ = D_hi * BadI.card * W r c₀ := by rw [hprod, mul_assoc]

/-! ### Cardinality helpers for intervals in `Fin n` -/

private lemma card_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun x : Fin n => x.val < m)).card = m := by
  have h : (Finset.univ.filter (fun x : Fin n => x.val < m)).card = (Finset.range m).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    · intro x₁ _ x₂ _ h; exact Fin.ext h
    · intro a ha
      have ham : a < m := Finset.mem_range.mp ha
      exact ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ham⟩, rfl⟩
  rw [h, Finset.card_range]

private lemma card_filter_gt {n a : ℕ} (ha : a < n) :
    (Finset.univ.filter (fun x : Fin n => a < x.val)).card = n - 1 - a := by
  have h : (Finset.univ.filter (fun x : Fin n => a < x.val)).card = (Finset.range (n - 1 - a)).card := by
    refine Finset.card_bij (fun x _ => x.val - (a + 1)) ?_ ?_ ?_
    · intro x hx
      have h1 : a < x.val := (Finset.mem_filter.mp hx).2
      have h2 := x.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 : a < x₁.val := (Finset.mem_filter.mp hx₁).2
      have h2 : a < x₂.val := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro b hb
      have hbn : b < n - 1 - a := Finset.mem_range.mp hb
      exact ⟨⟨b + (a + 1), by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  rw [h, Finset.card_range]

private lemma card_filter_ge {n t : ℕ} (ht : t ≤ n) :
    (Finset.univ.filter (fun x : Fin n => t ≤ x.val)).card = n - t := by
  have h : (Finset.univ.filter (fun x : Fin n => t ≤ x.val)).card = (Finset.range (n - t)).card := by
    refine Finset.card_bij (fun x _ => x.val - t) ?_ ?_ ?_
    · intro x hx
      have h1 : t ≤ x.val := (Finset.mem_filter.mp hx).2
      have h2 := x.isLt
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 : t ≤ x₁.val := (Finset.mem_filter.mp hx₁).2
      have h2 : t ≤ x₂.val := (Finset.mem_filter.mp hx₂).2
      exact Fin.ext (by omega)
    · intro b hb
      have hbn : b < n - t := Finset.mem_range.mp hb
      exact ⟨⟨b + t, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  rw [h, Finset.card_range]

/-! ### Three instantiations of the 3-cycle bound -/

/-- Tight 1-step column shift: `c = c₀ + 1`. -/
private lemma W_step_bound {n : ℕ} (r c₀ : Fin n) (hrc : r.val < c₀.val)
    (hc1 : c₀.val + 1 < n) (m : ℕ) (hm1 : 1 ≤ m) (hmc : m ≤ c₀.val) :
    (2 * m + 1 - n) * (c₀.val + 2 - m) ^ 2 * W r ⟨c₀.val + 1, hc1⟩ ≤
    ((2 * m + 1 - n) * (c₀.val + 2 - m) ^ 2 + (n - 1 - c₀.val) * (m - 1)) * W r c₀ := by
  let c : Fin n := ⟨c₀.val + 1, hc1⟩
  let BadI : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => c₀.val < i.val)
  let Pool : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < m)
  have hPool : Pool.card = m := card_filter_lt (by omega)
  have hBadI : BadI.card = n - 1 - c₀.val := card_filter_gt c₀.isLt
  have hsplit : W r c ≤ W r c₀ +
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
        ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j) := by
    rw [← sum_swap_eq_W (r := r) (c := c) (c₀ := c₀)]
    unfold W
    have hfilt :
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c)).filter
          (fun σ => σ⁻¹ c₀ ∈ BadI) := by
      ext σ; simp
    rw [hfilt, Finset.sum_filter (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hσr : σ r = c := (Finset.mem_filter.mp hσ).2
    let i := σ⁻¹ c₀
    have hri : r ≠ i := by
      intro hEq
      have : c = c₀ := by rw [← hσr, hEq]; simp [i]
      have := congrArg Fin.val this
      dsimp only [c] at this
      omega
    rw [minorProd_factor_i hri σ, minorProd_swap hri σ, hσr, show σ i = c₀ by simp [i]]
    set P := ∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j)
    by_cases hi : i ∈ BadI
    · rw [if_pos hi]
      have hilt : c₀.val < i.val := (Finset.mem_filter.mp hi).2
      have h1 : dval i c₀ = i.val - c₀.val := dval_eq_sub_of_ge (by omega)
      have h2 : dval i c = i.val - (c₀.val + 1) := dval_eq_sub_of_ge (by dsimp [c]; omega)
      rw [h1, h2]
      have hsub : i.val - c₀.val = (i.val - (c₀.val + 1)) + 1 := by omega
      rw [hsub, add_mul, one_mul]
    · rw [if_neg hi, add_zero]
      have hile : i.val ≤ c₀.val := by
        simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact hi
      have h1 : dval i c₀ = c₀.val - i.val := dval_eq_sub_of_le hile
      have h2 : dval i c = c₀.val + 1 - i.val := dval_eq_sub_of_le (by dsimp [c]; omega)
      rw [h1, h2]
      exact Nat.mul_le_mul_right P (by omega)
  have hbad := bad_sum_bound r c₀ c BadI Pool
    (by simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (by simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (by simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, c]; omega)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    ((c₀.val + 2 - m) ^ 2) (m - 1)
    (fun i hi u hu v hv => by
      have hi' : c₀.val < i.val := (Finset.mem_filter.mp hi).2
      have hu' : u.val < m := (Finset.mem_filter.mp hu).2
      have hv' : v.val < m := (Finset.mem_filter.mp hv).2
      refine ⟨?_, ?_⟩
      · have h1 : dval i v = i.val - v.val := dval_eq_sub_of_ge (by omega)
        have h2 : dval u c = c₀.val + 1 - u.val := dval_eq_sub_of_le (by dsimp [c]; omega)
        rw [h1, h2, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      · unfold dval; omega)
  rw [hPool, hBadI] at hbad
  set A := (2 * m + 1 - n) * (c₀.val + 2 - m) ^ 2
  have h1 := Nat.mul_le_mul_left A hsplit
  rw [mul_add] at h1
  calc A * W r c
      ≤ A * W r c₀ + A * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
          ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j) := h1
    _ ≤ A * W r c₀ + (m - 1) * (n - 1 - c₀.val) * W r c₀ := Nat.add_le_add_left hbad _
    _ = (A + (n - 1 - c₀.val) * (m - 1)) * W r c₀ := by ring

/-- Multi-step column shift: `r < c₀ < c`. -/
private lemma W_col_jump {n : ℕ} (r c₀ c : Fin n) (hrc : r.val < c₀.val)
    (hcc : c₀.val < c.val) (m : ℕ) (hmc : m ≤ c₀.val) :
    (2 * m + 1 - n) * (c₀.val + 2 - m) ^ 2 * W r c ≤
    ((2 * m + 1 - n) * (c₀.val + 2 - m) ^ 2 + (n - 1 - c₀.val) ^ 2 * (m - 1)) * W r c₀ := by
  let BadI : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => c₀.val < i.val)
  let Pool : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x.val < m)
  have hPool : Pool.card = m := card_filter_lt (by omega)
  have hBadI : BadI.card = n - 1 - c₀.val := card_filter_gt c₀.isLt
  have hsplit : W r c ≤ W r c₀ + (n - 1 - c₀.val) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
        ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j) := by
    rw [← sum_swap_eq_W (r := r) (c := c) (c₀ := c₀)]
    unfold W
    have hfilt :
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c)).filter
          (fun σ => σ⁻¹ c₀ ∈ BadI) := by
      ext σ; simp
    rw [hfilt, Finset.sum_filter (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hσr : σ r = c := (Finset.mem_filter.mp hσ).2
    let i := σ⁻¹ c₀
    have hri : r ≠ i := by
      intro hEq
      have : c = c₀ := by rw [← hσr, hEq]; simp [i]
      have := congrArg Fin.val this
      omega
    rw [minorProd_factor_i hri σ, minorProd_swap hri σ, hσr, show σ i = c₀ by simp [i]]
    set P := ∏ j ∈ (Finset.univ.erase r).erase i, dval j (σ j)
    by_cases hi : i ∈ BadI
    · rw [if_pos hi]
      have hilt : c₀.val < i.val := (Finset.mem_filter.mp hi).2
      have h1 : dval i c₀ = i.val - c₀.val := dval_eq_sub_of_ge (by omega)
      rw [h1]
      have hle : i.val - c₀.val ≤ n - 1 - c₀.val := by have := i.isLt; omega
      exact (Nat.mul_le_mul_right P hle).trans (Nat.le_add_left _ _)
    · rw [if_neg hi, mul_zero, add_zero]
      have hile : i.val ≤ c₀.val := by
        simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
        exact hi
      have h1 : dval i c₀ = c₀.val - i.val := dval_eq_sub_of_le hile
      have h2 : dval i c = c.val - i.val := dval_eq_sub_of_le (by omega)
      rw [h1, h2]
      exact Nat.mul_le_mul_right P (by omega)
  have hbad := bad_sum_bound r c₀ c BadI Pool
    (by simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (by simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (by simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; omega)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    ((c₀.val + 2 - m) ^ 2) (m - 1)
    (fun i hi u hu v hv => by
      have hi' : c₀.val < i.val := (Finset.mem_filter.mp hi).2
      have hu' : u.val < m := (Finset.mem_filter.mp hu).2
      have hv' : v.val < m := (Finset.mem_filter.mp hv).2
      refine ⟨?_, ?_⟩
      · have h1 : dval i v = i.val - v.val := dval_eq_sub_of_ge (by omega)
        have h2 : dval u c = c.val - u.val := dval_eq_sub_of_le (by omega)
        rw [h1, h2, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      · unfold dval; omega)
  rw [hPool, hBadI] at hbad
  set A := (2 * m + 1 - n) * (c₀.val + 2 - m) ^ 2
  have h1 := Nat.mul_le_mul_left A hsplit
  rw [mul_add, show A * ((n - 1 - c₀.val) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
        ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j)) =
      (n - 1 - c₀.val) * (A *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
        ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j)) by ring] at h1
  have h2 := Nat.mul_le_mul_left (n - 1 - c₀.val) hbad
  calc A * W r c
      ≤ A * W r c₀ + (n - 1 - c₀.val) * (A * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ r = c ∧ σ⁻¹ c₀ ∈ BadI),
          ∏ j ∈ (Finset.univ.erase r).erase (σ⁻¹ c₀), dval j (σ j)) := h1
    _ ≤ A * W r c₀ + (n - 1 - c₀.val) * ((m - 1) * (n - 1 - c₀.val) * W r c₀) :=
        Nat.add_le_add_left h2 _
    _ = (A + (n - 1 - c₀.val) ^ 2 * (m - 1)) * W r c₀ := by ring

/-- Row shift via transpose: compares `W r d` to `W 0 d` when `0 < r ≤ k` and `2k ≤ t ≤ d`. -/
private lemma W_row_jump {n k t : ℕ} (r d : Fin n) (hn0 : 0 < n)
    (hr0 : 0 < r.val) (hrk : r.val ≤ k) (hkt : 2 * k ≤ t) (htd : t ≤ d.val) :
    (2 * (n - t) + 1 - n) * (t + 1 - 2 * k) ^ 2 * W r d ≤
    (2 * ((2 * (n - t) + 1 - n) * (t + 1 - 2 * k) ^ 2) + (2 * k) ^ 2 * (n - 1 - t)) *
      W ⟨0, hn0⟩ d := by
  rw [← W_transpose r d, ← W_transpose ⟨0, hn0⟩ d]
  let z0 : Fin n := ⟨0, hn0⟩
  let BadI : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => 0 < i.val ∧ i.val < 2 * k)
  let Pool : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => t ≤ x.val)
  have hPool : Pool.card = n - t := card_filter_ge (by have := d.isLt; omega)
  have hBadI_le : BadI.card ≤ 2 * k := by
    have hsub : BadI ⊆ Finset.univ.filter (fun i : Fin n => i.val < 2 * k) := by
      intro i hi
      simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.2
    exact (Finset.card_le_card hsub).trans (by rw [card_filter_lt (by have := d.isLt; omega)])
  have hsplit : W d r ≤ 2 * W d z0 + 2 * k *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r ∧ σ⁻¹ z0 ∈ BadI),
        ∏ j ∈ (Finset.univ.erase d).erase (σ⁻¹ z0), dval j (σ j) := by
    rw [← sum_swap_eq_W (r := d) (c := r) (c₀ := z0)]
    unfold W
    have hfilt :
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r ∧ σ⁻¹ z0 ∈ BadI) =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r)).filter
          (fun σ => σ⁻¹ z0 ∈ BadI) := by
      ext σ; simp
    rw [hfilt, Finset.sum_filter (s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r)),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun σ hσ => ?_
    have hσd : σ d = r := (Finset.mem_filter.mp hσ).2
    let i := σ⁻¹ z0
    have hdi : d ≠ i := by
      intro hEq
      have : r = z0 := by rw [← hσd, hEq]; simp [i]
      have := congrArg Fin.val this
      dsimp only [z0] at this
      omega
    rw [minorProd_factor_i hdi σ, minorProd_swap hdi σ, hσd, show σ i = z0 by simp [i]]
    set P := ∏ j ∈ (Finset.univ.erase d).erase i, dval j (σ j)
    by_cases hi : i ∈ BadI
    · rw [if_pos hi]
      have hilt : i.val < 2 * k := (Finset.mem_filter.mp hi).2.2
      have h1 : dval i z0 = i.val := by
        have := dval_eq_sub_of_ge (i := i) (j := z0) (by dsimp [z0]; omega)
        simpa [z0] using this
      rw [h1]
      exact (Nat.mul_le_mul_right P (by omega)).trans (Nat.le_add_left _ _)
    · rw [if_neg hi, mul_zero, add_zero]
      by_cases hi0 : i.val = 0
      · have h1 : dval i z0 = 0 := by unfold dval; dsimp [z0]; omega
        rw [h1, zero_mul]
        exact Nat.zero_le _
      · have hige : 2 * k ≤ i.val := by
          simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
          exact hi (by omega)
        have h1 : dval i z0 = i.val := by
          have := dval_eq_sub_of_ge (i := i) (j := z0) (by dsimp [z0]; omega)
          simpa [z0] using this
        have h2 : dval i r = i.val - r.val := dval_eq_sub_of_ge (by omega)
        rw [h1, h2, ← mul_assoc]
        exact Nat.mul_le_mul_right P (by omega)
  have hbad := bad_sum_bound d z0 r BadI Pool
    (by simp only [BadI, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
    (by simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, z0, not_le]; omega)
    (by simp only [Pool, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega)
    (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)
    ((t + 1 - 2 * k) ^ 2) (n - 1 - t)
    (fun i hi u hu v hv => by
      have hi' : i.val < 2 * k := (Finset.mem_filter.mp hi).2.2
      have hu' : t ≤ u.val := (Finset.mem_filter.mp hu).2
      have hv' : t ≤ v.val := (Finset.mem_filter.mp hv).2
      refine ⟨?_, ?_⟩
      · have h1 : dval i v = v.val - i.val := dval_eq_sub_of_le (by omega)
        have h2 : dval u r = u.val - r.val := dval_eq_sub_of_ge (by omega)
        rw [h1, h2, sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      · unfold dval; have := u.isLt; have := v.isLt; omega)
  rw [hPool] at hbad
  have hbad' : (2 * (n - t) + 1 - n) * (t + 1 - 2 * k) ^ 2 *
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r ∧ σ⁻¹ z0 ∈ BadI),
        ∏ j ∈ (Finset.univ.erase d).erase (σ⁻¹ z0), dval j (σ j)) ≤
      (n - 1 - t) * (2 * k) * W d z0 :=
    hbad.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBadI_le))
  set B := (2 * (n - t) + 1 - n) * (t + 1 - 2 * k) ^ 2
  have h1 := Nat.mul_le_mul_left B hsplit
  rw [mul_add, show B * (2 * k *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r ∧ σ⁻¹ z0 ∈ BadI),
        ∏ j ∈ (Finset.univ.erase d).erase (σ⁻¹ z0), dval j (σ j)) =
      2 * k * (B *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r ∧ σ⁻¹ z0 ∈ BadI),
        ∏ j ∈ (Finset.univ.erase d).erase (σ⁻¹ z0), dval j (σ j)) by ring] at h1
  have h2 := Nat.mul_le_mul_left (2 * k) hbad'
  calc B * W d r
      ≤ B * (2 * W d z0) + 2 * k * (B * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ d = r ∧ σ⁻¹ z0 ∈ BadI),
          ∏ j ∈ (Finset.univ.erase d).erase (σ⁻¹ z0), dval j (σ j)) := h1
    _ ≤ B * (2 * W d z0) + 2 * k * ((n - 1 - t) * (2 * k) * W d z0) :=
        Nat.add_le_add_left h2 _
    _ = (2 * B + (2 * k) ^ 2 * (n - 1 - t)) * W d z0 := by ring

/-! ### Main step inequality: `scoreNat n (d + 1) ≤ scoreNat n d` -/

private lemma scoreNat_step_le {n d : ℕ} (hn : 6 < n)
    (hd_lo : n - max 2 (1 + n / 152) ≤ d) (hd1 : d + 1 < n) :
    scoreNat n ⟨d + 1, hd1⟩ ≤ scoreNat n ⟨d, by omega⟩ := by
  have hd_pos : 1 ≤ d := by omega
  rw [scoreNat_eq (by omega) hd1, scoreNat_eq hd_pos (by omega)]
  set k := n - 1 - d
  have hk_pos : 1 ≤ k := by omega
  have hnd1 : n - (d + 1) = k := by omega
  have hnd : n - d = k + 1 := by omega
  have hS1 : (∑ r : Fin (n - (d + 1)), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + (d + 1), by omega⟩ : Fin n)) =
      ∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d + 1, by omega⟩ : Fin n) := by
    refine Finset.sum_bij (fun r _ => (⟨r.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro r _; exact congrArg (W _) (Fin.ext (by dsimp; omega))
  have hS0 : (∑ r : Fin (n - d), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)) =
      (∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)) +
      W (⟨k, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) := by
    have heq : (∑ r : Fin (n - d), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)) =
        ∑ r : Fin (k + 1), W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) := by
      refine Finset.sum_bij (fun r _ => (⟨r.val, by omega⟩ : Fin (k + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro r₁ _ r₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro r _; exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · intro r _; rfl
    rw [heq, Fin.sum_univ_castSucc]
    congr 1
    simp only [Fin.val_last]
    congr 1
    ext; dsimp; omega
  rw [hS1, hS0]
  have hW_end : W (⟨k, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) =
      W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) := by
    rw [← W_transpose]
    have hrev := W_rev (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
    rw [← hrev]
    exact congrArg₂ W (Fin.ext (by simp [Fin.val_rev])) (Fin.ext (by simp [Fin.val_rev]; omega))
  by_cases hk1 : k = 1
  · -- Case 1: k = 1 (d = n - 2), works for ALL n ≥ 7
    have hd_eq : d = n - 2 := by omega
    have hsum1 : (∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d + 1, by omega⟩ : Fin n)) =
        W (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
      · exact congrArg (W _) (Fin.ext (by dsimp; omega))
      · intro r _ hr; exact (hr (Fin.ext (by have := r.isLt; dsimp; omega))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hsum0 : (∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)) =
        W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin k)]
      · exact congrArg (W _) (Fin.ext (by dsimp; omega))
      · intro r _ hr; exact (hr (Fin.ext (by have := r.isLt; dsimp; omega))).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum1, hsum0, hW_end]
    let m := (2 * n + 1) / 3
    have hm_lo : 2 * n - 1 ≤ 3 * m := by omega
    have hm_hi : 3 * m ≤ 2 * n + 1 := by omega
    have hstep := W_step_bound (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
      (by dsimp; omega) (by dsimp; omega) m (by omega) (by dsimp; omega)
    have hce : (⟨d + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by ext; dsimp; omega
    rw [hce] at hstep
    have h1 : n - 1 - d = 1 := by omega
    have h2 : d + 2 - m = n - m := by omega
    rw [h1, one_mul, h2] at hstep
    set A := (2 * m + 1 - n) * (n - m) ^ 2
    have hA_pos : 0 < A := by
      have h1' : 0 < 2 * m + 1 - n := by omega
      have h2' : 0 < n - m := by omega
      positivity
    have hpoly : (d + 1) * (A + (m - 1)) ≤ 2 * d * A := by
      have hx : 3 * (2 * m + 1 - n) ≥ n + 1 := by omega
      have hy : 3 * (n - m) ≥ n - 1 := by omega
      have hz : 3 * (m - 1) ≤ 2 * n - 2 := by omega
      have hA27 : 27 * A ≥ (n + 1) * (n - 1) ^ 2 := by
        have hmul : 27 * A = (3 * (2 * m + 1 - n)) * (3 * (n - m)) ^ 2 := by dsimp [A]; ring
        rw [hmul]
        exact Nat.mul_le_mul hx (Nat.pow_le_pow_left hy 2)
      -- Need (n - 1) * (m - 1) ≤ (n - 3) * A
      have hkey : (n - 1) * (m - 1) ≤ (n - 3) * A := by
        have h27 : 27 * ((n - 1) * (m - 1)) ≤ 27 * ((n - 3) * A) := by
          have hL : 27 * ((n - 1) * (m - 1)) = 9 * (n - 1) * (3 * (m - 1)) := by ring
          have hR : 27 * ((n - 3) * A) = (n - 3) * (27 * A) := by ring
          rw [hL, hR]
          have h18 : 18 ≤ (n - 3) * (n + 1) := by
            have h1' : 4 ≤ n - 3 := by omega
            have h2' : 8 ≤ n + 1 := by omega
            exact le_trans (by decide) (Nat.mul_le_mul h1' h2')
          calc 9 * (n - 1) * (3 * (m - 1))
              ≤ 9 * (n - 1) * (2 * n - 2) := Nat.mul_le_mul_left _ hz
            _ = 18 * (n - 1) ^ 2 := by
                have : 2 * n - 2 = 2 * (n - 1) := by omega
                rw [this]; ring
            _ ≤ (n - 3) * (n + 1) * (n - 1) ^ 2 := Nat.mul_le_mul_right _ h18
            _ = (n - 3) * ((n + 1) * (n - 1) ^ 2) := by ring
            _ ≤ (n - 3) * (27 * A) := Nat.mul_le_mul_left _ hA27
        omega
      have hdn' : d + 1 = n - 1 := by omega
      have h2d : 2 * d = (n - 1) + (n - 3) := by omega
      rw [hdn', h2d, mul_add, add_mul]
      exact Nat.add_le_add_left hkey _
    have hmul : A * (2 * (d + 1) * W (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n)) ≤
        A * (2 * d * (W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) +
          W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n))) := by
      set w1 := W (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n)
      set w0 := W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
      calc A * (2 * (d + 1) * w1)
          = 2 * (d + 1) * (A * w1) := by ring
        _ ≤ 2 * (d + 1) * ((A + (m - 1)) * w0) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 * ((d + 1) * (A + (m - 1))) * w0 := by ring
        _ ≤ 2 * (2 * d * A) * w0 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpoly)
        _ = A * (2 * d * (w0 + w0)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hA_pos
  · -- Case 2: 2 ≤ k, so 152 * k ≤ n and 304 ≤ n
    have hk2 : 2 ≤ k := by omega
    have hkn : 152 * k ≤ n := by omega
    have hn304 : 304 ≤ n := by omega
    let m := (2 * n + 1) / 3
    let t := n / 3
    have hm_lo : 2 * n - 1 ≤ 3 * m := by omega
    have hm_hi : 3 * m ≤ 2 * n + 1 := by omega
    have ht_lo : n - 2 ≤ 3 * t := by omega
    have ht_hi : 3 * t ≤ n := by omega
    -- Sub-bound (I): for each r < k, n * W(r, r+d+1) ≤ (n + 1) * W(r, r+d)
    have hI : ∀ r : Fin k,
        n * W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d + 1, by omega⟩ : Fin n) ≤
        (n + 1) * W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) := by
      intro r
      have hst := W_step_bound (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)
        (by dsimp; omega) (by dsimp; omega) m (by omega) (by dsimp; omega)
      set A := (2 * m + 1 - n) * (r.val + d + 2 - m) ^ 2
      have hA_pos : 0 < A := by
        have h1 : 0 < 2 * m + 1 - n := by omega
        have h2 : 0 < r.val + d + 2 - m := by omega
        positivity
      have hknm : n * ((n - 1 - (r.val + d)) * (m - 1)) ≤ A := by
        have hs : n - 1 - (r.val + d) ≤ k := by omega
        have h27A : 27 * A ≥ n * (n - 3 * k) ^ 2 := by
          have hx : n ≤ 3 * (2 * m + 1 - n) := by omega
          have hy : n - 3 * k ≤ 3 * (r.val + d + 2 - m) := by omega
          have hmul : 27 * A = (3 * (2 * m + 1 - n)) * (3 * (r.val + d + 2 - m)) ^ 2 := by
            dsimp [A]; ring
          rw [hmul]
          exact Nat.mul_le_mul hx (Nat.pow_le_pow_left hy 2)
        have h27L : 27 * (n * ((n - 1 - (r.val + d)) * (m - 1))) ≤ 27 * A := by
          have hm3 : 3 * (m - 1) ≤ 2 * n := by omega
          have hnk : 149 * n ≤ 152 * (n - 3 * k) := by omega
          calc 27 * (n * ((n - 1 - (r.val + d)) * (m - 1)))
              = 9 * n * (n - 1 - (r.val + d)) * (3 * (m - 1)) := by ring
            _ ≤ 9 * n * k * (2 * n) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hs) hm3
            _ = 18 * k * n ^ 2 := by ring
            _ ≤ n * (n - 3 * k) ^ 2 := by
                have h1 : 152 ^ 2 * (18 * k * n ^ 2) ≤ 152 ^ 2 * (n * (n - 3 * k) ^ 2) := by
                  calc 152 ^ 2 * (18 * k * n ^ 2)
                      = (152 * 18) * (152 * k) * n ^ 2 := by ring
                    _ ≤ (152 * 18) * n * n ^ 2 :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkn)
                    _ ≤ 149 ^ 2 * n * n ^ 2 :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
                    _ = n * (149 * n) ^ 2 := by ring
                    _ ≤ n * (152 * (n - 3 * k)) ^ 2 :=
                        Nat.mul_le_mul_left n (Nat.pow_le_pow_left hnk 2)
                    _ = 152 ^ 2 * (n * (n - 3 * k) ^ 2) := by ring
                exact Nat.le_of_mul_le_mul_left h1 (by decide)
            _ ≤ 27 * A := h27A
        omega
      have hmul : A * (n * W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d + 1, by omega⟩ : Fin n)) ≤
          A * ((n + 1) * W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)) := by
        set w1 := W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d + 1, by omega⟩ : Fin n)
        set w0 := W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)
        calc A * (n * w1)
            = n * (A * w1) := by ring
          _ ≤ n * ((A + (n - 1 - (r.val + d)) * (m - 1)) * w0) :=
              Nat.mul_le_mul_left n hst
          _ = (n * A + n * ((n - 1 - (r.val + d)) * (m - 1))) * w0 := by ring
          _ ≤ (n * A + A) * w0 :=
              Nat.mul_le_mul_right _ (Nat.add_le_add_left hknm _)
          _ = A * ((n + 1) * w0) := by ring
      exact Nat.le_of_mul_le_mul_left hmul hA_pos
    -- Sub-bound (II) + (III): for each r < k, W(r, r+d) ≤ 4 * W(0, d)
    have hIV : ∀ r : Fin k,
        W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) ≤
        4 * W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) := by
      intro r
      -- Step II: 2 * W(r, r+d) ≤ 3 * W(r, d)
      have hII : 2 * W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n) ≤
          3 * W (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) := by
        by_cases hr0 : r.val = 0
        · have heq : (⟨r.val + d, by omega⟩ : Fin n) = ⟨d, by omega⟩ := by ext; dsimp; omega
          rw [heq]; omega
        · have hcj := W_col_jump (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
            (⟨r.val + d, by omega⟩ : Fin n) (by dsimp; omega) (by dsimp; omega) m (by dsimp; omega)
          set A := (2 * m + 1 - n) * (d + 2 - m) ^ 2
          have hA_pos : 0 < A := by
            have h1 : 0 < 2 * m + 1 - n := by omega
            have h2 : 0 < d + 2 - m := by omega
            positivity
          have hsmall : 2 * ((n - 1 - d) ^ 2 * (m - 1)) ≤ A := by
            have h27A : 27 * A ≥ n * (n - 3 * k) ^ 2 := by
              have hx : n ≤ 3 * (2 * m + 1 - n) := by omega
              have hy : n - 3 * k ≤ 3 * (d + 2 - m) := by omega
              have hmul : 27 * A = (3 * (2 * m + 1 - n)) * (3 * (d + 2 - m)) ^ 2 := by
                dsimp [A]; ring
              rw [hmul]
              exact Nat.mul_le_mul hx (Nat.pow_le_pow_left hy 2)
            have h27L : 27 * (2 * ((n - 1 - d) ^ 2 * (m - 1))) ≤ 27 * A := by
              have hs : n - 1 - d = k := rfl
              have hm3 : 3 * (m - 1) ≤ 2 * n := by omega
              have hnk : 149 * n ≤ 152 * (n - 3 * k) := by omega
              rw [hs]
              calc 27 * (2 * (k ^ 2 * (m - 1)))
                  = 18 * k ^ 2 * (3 * (m - 1)) := by ring
                _ ≤ 18 * k ^ 2 * (2 * n) := Nat.mul_le_mul_left _ hm3
                _ = 36 * k ^ 2 * n := by ring
                _ ≤ n * (n - 3 * k) ^ 2 := by
                    have h1 : 152 ^ 2 * (36 * k ^ 2 * n) ≤ 152 ^ 2 * (n * (n - 3 * k) ^ 2) := by
                      calc 152 ^ 2 * (36 * k ^ 2 * n)
                          = 36 * n * (152 * k) ^ 2 := by ring
                        _ ≤ 36 * n * n ^ 2 :=
                            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkn 2)
                        _ ≤ 149 ^ 2 * n * n ^ 2 :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
                        _ = n * (149 * n) ^ 2 := by ring
                        _ ≤ n * (152 * (n - 3 * k)) ^ 2 :=
                            Nat.mul_le_mul_left n (Nat.pow_le_pow_left hnk 2)
                        _ = 152 ^ 2 * (n * (n - 3 * k) ^ 2) := by ring
                    exact Nat.le_of_mul_le_mul_left h1 (by decide)
                _ ≤ 27 * A := h27A
            omega
          have hmul : A * (2 * W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)) ≤
              A * (3 * W (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)) := by
            set w1 := W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)
            set w0 := W (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
            calc A * (2 * w1)
                = 2 * (A * w1) := by ring
              _ ≤ 2 * ((A + (n - 1 - d) ^ 2 * (m - 1)) * w0) :=
                  Nat.mul_le_mul_left 2 hcj
              _ = (2 * A + 2 * ((n - 1 - d) ^ 2 * (m - 1))) * w0 := by ring
              _ ≤ (2 * A + A) * w0 :=
                  Nat.mul_le_mul_right _ (Nat.add_le_add_left hsmall _)
              _ = A * (3 * w0) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hA_pos
      -- Step III: 2 * W(r, d) ≤ 5 * W(0, d)
      have hIII : 2 * W (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) ≤
          5 * W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) := by
        by_cases hr0 : r.val = 0
        · have heq : (⟨r.val, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by ext; dsimp; omega
          rw [heq]; omega
        · have hrj := W_row_jump (k := k) (t := t) (⟨r.val, by omega⟩ : Fin n)
            (⟨d, by omega⟩ : Fin n) (by omega) (by dsimp; omega) (by dsimp; omega)
            (by omega) (by dsimp; omega)
          set B := (2 * (n - t) + 1 - n) * (t + 1 - 2 * k) ^ 2
          have hB_pos : 0 < B := by
            have h1 : 0 < 2 * (n - t) + 1 - n := by omega
            have h2 : 0 < t + 1 - 2 * k := by omega
            positivity
          have hsmall : 2 * ((2 * k) ^ 2 * (n - 1 - t)) ≤ B := by
            have h27B : 27 * B ≥ n * (n - 6 * k) ^ 2 := by
              have hx : n ≤ 3 * (2 * (n - t) + 1 - n) := by omega
              have hy : n - 6 * k ≤ 3 * (t + 1 - 2 * k) := by omega
              have hmul : 27 * B = (3 * (2 * (n - t) + 1 - n)) * (3 * (t + 1 - 2 * k)) ^ 2 := by
                dsimp [B]; ring
              rw [hmul]
              exact Nat.mul_le_mul hx (Nat.pow_le_pow_left hy 2)
            have h27L : 27 * (2 * ((2 * k) ^ 2 * (n - 1 - t))) ≤ 27 * B := by
              have ht3 : 3 * (n - 1 - t) ≤ 2 * n := by omega
              have hnk : 146 * n ≤ 152 * (n - 6 * k) := by omega
              calc 27 * (2 * ((2 * k) ^ 2 * (n - 1 - t)))
                  = 72 * k ^ 2 * (3 * (n - 1 - t)) := by ring
                _ ≤ 72 * k ^ 2 * (2 * n) := Nat.mul_le_mul_left _ ht3
                _ = 144 * k ^ 2 * n := by ring
                _ ≤ n * (n - 6 * k) ^ 2 := by
                    have h1 : 152 ^ 2 * (144 * k ^ 2 * n) ≤ 152 ^ 2 * (n * (n - 6 * k) ^ 2) := by
                      calc 152 ^ 2 * (144 * k ^ 2 * n)
                          = 144 * n * (152 * k) ^ 2 := by ring
                        _ ≤ 144 * n * n ^ 2 :=
                            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkn 2)
                        _ ≤ 146 ^ 2 * n * n ^ 2 :=
                            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
                        _ = n * (146 * n) ^ 2 := by ring
                        _ ≤ n * (152 * (n - 6 * k)) ^ 2 :=
                            Nat.mul_le_mul_left n (Nat.pow_le_pow_left hnk 2)
                        _ = 152 ^ 2 * (n * (n - 6 * k) ^ 2) := by ring
                    exact Nat.le_of_mul_le_mul_left h1 (by decide)
                _ ≤ 27 * B := h27B
            omega
          have hmul : B * (2 * W (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)) ≤
              B * (5 * W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)) := by
            set w1 := W (⟨r.val, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
            set w0 := W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)
            calc B * (2 * w1)
                = 2 * (B * w1) := by ring
              _ ≤ 2 * ((2 * B + (2 * k) ^ 2 * (n - 1 - t)) * w0) :=
                  Nat.mul_le_mul_left 2 hrj
              _ = (4 * B + 2 * ((2 * k) ^ 2 * (n - 1 - t))) * w0 := by ring
              _ ≤ (4 * B + B) * w0 :=
                  Nat.mul_le_mul_right _ (Nat.add_le_add_left hsmall _)
              _ = B * (5 * w0) := by ring
          exact Nat.le_of_mul_le_mul_left hmul hB_pos
      omega
    -- Combine hI and hIV to conclude!
    set S₁ := ∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d + 1, by omega⟩ : Fin n)
    set S₀ := ∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)
    have hS1_le : n * S₁ ≤ (n + 1) * S₀ := by
      dsimp only [S₁, S₀]
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun r _ => hI r
    have hS0_le : S₀ ≤ 4 * k * W (⟨k, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) := by
      rw [hW_end]
      dsimp only [S₀]
      calc ∑ r : Fin k, W (⟨r.val, by omega⟩ : Fin n) (⟨r.val + d, by omega⟩ : Fin n)
          ≤ ∑ _r : Fin k, (4 * W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n)) :=
              Finset.sum_le_sum fun r _ => hIV r
        _ = 4 * k * W (⟨0, by omega⟩ : Fin n) (⟨d, by omega⟩ : Fin n) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
    have hfinal : 4 * k * (d + 1) * (n + 1) ≤ d * n * (4 * k + 1) := by
      have hd_big : 150 * n ≤ 152 * d := by omega
      have hdn_sum : d + n + 1 ≤ 2 * n := by omega
      have hsub152 : 152 * (4 * k * (d + n + 1)) ≤ 152 * (d * n) := by
        calc 152 * (4 * k * (d + n + 1))
            = 4 * (152 * k) * (d + n + 1) := by ring
          _ ≤ 4 * n * (2 * n) := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hkn) hdn_sum
          _ = 8 * n * n := by ring
          _ ≤ 150 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (by decide))
          _ ≤ (152 * d) * n := Nat.mul_le_mul_right n hd_big
          _ = 152 * (d * n) := by ring
      have hsub : 4 * k * (d + n + 1) ≤ d * n := Nat.le_of_mul_le_mul_left hsub152 (by decide)
      calc 4 * k * (d + 1) * (n + 1)
          = 4 * k * d * n + 4 * k * (d + n + 1) := by ring
        _ ≤ 4 * k * d * n + d * n := Nat.add_le_add_left hsub _
        _ = d * n * (4 * k + 1) := by ring
    have hpos : 0 < 4 * k * n := by positivity
    have hmul : (4 * k * n) * (2 * (d + 1) * S₁) ≤
        (4 * k * n) * (2 * d * (S₀ + W (⟨k, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n))) := by
      set wend := W (⟨k, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n)
      calc (4 * k * n) * (2 * (d + 1) * S₁)
          = 2 * (4 * k * (d + 1)) * (n * S₁) := by ring
        _ ≤ 2 * (4 * k * (d + 1)) * ((n + 1) * S₀) := Nat.mul_le_mul_left _ hS1_le
        _ = 2 * (4 * k * (d + 1) * (n + 1)) * S₀ := by ring
        _ ≤ 2 * (d * n * (4 * k + 1)) * S₀ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hfinal)
        _ = 2 * d * n * (4 * k * S₀ + S₀) := by ring
        _ ≤ 2 * d * n * (4 * k * S₀ + 4 * k * wend) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left hS0_le _)
        _ = (4 * k * n) * (2 * d * (S₀ + wend)) := by ring
    exact Nat.le_of_mul_le_mul_left hmul hpos

private lemma scoreNat_antitone {n : ℕ} (hn : 6 < n) {d₁ d₂ : Fin n}
    (h₁ : n - max 2 (1 + n / 152) ≤ d₁.val) (hle : d₁.val ≤ d₂.val) :
    scoreNat n d₂ ≤ scoreNat n d₁ := by
  obtain ⟨diff, hdiff⟩ : ∃ diff, d₂.val = d₁.val + diff := ⟨d₂.val - d₁.val, by omega⟩
  induction diff generalizing d₂ with
  | zero =>
    have heq : d₂ = d₁ := Fin.ext (by omega)
    rw [heq]
  | succ diff ih =>
    have hlt : d₁.val + diff < n := by have := d₂.isLt; omega
    let d_mid : Fin n := ⟨d₁.val + diff, hlt⟩
    have hstep : scoreNat n d₂ ≤ scoreNat n d_mid := by
      have hd2_eq : d₂ = ⟨d_mid.val + 1, by dsimp [d_mid]; omega⟩ := by
        ext; dsimp [d_mid]; omega
      rw [hd2_eq]
      exact scoreNat_step_le hn (by dsimp [d_mid]; omega) (by dsimp [d_mid]; omega)
    exact hstep.trans (ih (d₂ := d_mid) (by dsimp [d_mid]; omega) rfl)

end BandOccupancyMonotone

theorem OMA.solution : OMA.R_oeis_a085807_R2_H1_R1.H1 := by
  intro n hn d₁ hd₁ d₂ hd₂ hlog
  have h1_pos : (0 : ℝ) < (d₁.val : ℝ) := by
    have : 0 < d₁.val := by
      have h1 : n - max 2 (1 + n / 152) ≤ d₁.val := hd₁
      omega
    exact_mod_cast this
  have h2_pos : (0 : ℝ) < (d₂.val : ℝ) := by
    have : 0 < d₂.val := by
      have h2 : n - max 2 (1 + n / 152) ≤ d₂.val := hd₂
      omega
    exact_mod_cast this
  have hlt_real : (d₁.val : ℝ) < (d₂.val : ℝ) :=
    (Real.log_lt_log_iff h1_pos h2_pos).mp hlog
  have hlt_nat : d₁.val < d₂.val := by exact_mod_cast hlt_real
  change BandOccupancyMonotone.score' n d₂ ≤ BandOccupancyMonotone.score' n d₁
  rw [BandOccupancyMonotone.score'_eq_natCast, BandOccupancyMonotone.score'_eq_natCast]
  exact_mod_cast BandOccupancyMonotone.scoreNat_antitone hn hd₁ (Nat.le_of_lt hlt_nat)
