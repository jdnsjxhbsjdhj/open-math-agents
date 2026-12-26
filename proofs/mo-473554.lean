import OMAStatements.S_mo_473554

open OMA.S_mo_473554

section Helpers

private lemma pairDot_comm {d : ℕ} (x y : Fin d → ℝ) :
    pairDot x y = pairDot y x := by
  unfold pairDot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma pairDot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    pairDot (x + y) z = pairDot x z + pairDot y z := by
  unfold pairDot
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma pairDot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    pairDot x (y + z) = pairDot x y + pairDot x z := by
  unfold pairDot
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma pairDot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    pairDot x (y - z) = pairDot x y - pairDot x z := by
  unfold pairDot
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma pairDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    pairDot (c • x) y = c * pairDot x y := by
  unfold pairDot
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma pairDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    pairDot x (c • y) = c * pairDot x y := by
  rw [pairDot_comm, pairDot_smul_left, pairDot_comm]

private lemma pairDot_zero_right {d : ℕ} (x : Fin d → ℝ) :
    pairDot x 0 = 0 := by
  simp [pairDot]

private lemma pairDot_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (x : Fin d → ℝ)
    (f : ι → (Fin d → ℝ)) :
    pairDot x (∑ i ∈ s, f i) = ∑ i ∈ s, pairDot x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairDot_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pairDot_add_right, ih]

private lemma pairDot_self_pos {d : ℕ} (x : Fin d → ℝ) (hx : x ≠ 0) :
    0 < pairDot x x := by
  unfold pairDot
  have hex : ∃ i : Fin d, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
  have hle : x i₀ * x i₀ ≤ ∑ i : Fin d, x i * x i :=
    Finset.single_le_sum (f := fun i => x i * x i) (fun i _ => mul_self_nonneg (x i))
      (Finset.mem_univ i₀)
  linarith

private lemma part1_kleiman_and_cy (d m : ℕ) (C : Fin m → (Fin d → ℝ)) :
    ((∃ a : Fin m → ℝ, (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) ∧ (∑ i : Fin m, a i • C i) = 0) →
      ¬ IsProjectiveCone C) ∧
    (∀ (K : Fin d → ℝ) (k : Fin m) (lam : ℝ) (c : Fin m → ℝ),
      (∀ i : Fin m, pairDot K (C i) = 0) →
      ∀ j : Fin m, pairDot K (flopCurves C k lam c j) = 0) := by
  constructor
  · rintro ⟨a, ha_nonneg, ⟨i₀, hi₀⟩, hsum⟩ ⟨H, hH⟩
    have h0 : pairDot H (∑ i : Fin m, a i • C i) = 0 := by
      rw [hsum, pairDot_zero_right]
    rw [pairDot_sum_right] at h0
    have hpos : 0 < ∑ i : Fin m, pairDot H (a i • C i) := by
      have hterm : 0 < pairDot H (a i₀ • C i₀) := by
        rw [pairDot_smul_right]
        exact mul_pos hi₀ (hH i₀)
      have hle : pairDot H (a i₀ • C i₀) ≤ ∑ i : Fin m, pairDot H (a i • C i) :=
        Finset.single_le_sum (f := fun i => pairDot H (a i • C i)) (fun i _ => by
          rw [pairDot_smul_right]
          exact mul_nonneg (ha_nonneg i) (le_of_lt (hH i))) (Finset.mem_univ i₀)
      linarith
    linarith
  · intro K k lam c hK j
    unfold flopCurves
    split_ifs
    · rw [pairDot_smul_right, hK k, mul_zero]
    · rw [pairDot_add_right, pairDot_smul_right, hK j, hK k, mul_zero, add_zero]

private lemma part2_single_flop (d m : ℕ) (C : Fin m → (Fin d → ℝ)) (k : Fin m)
    (lam : ℝ) (c : Fin m → ℝ) (D : Fin d → ℝ)
    (hlam : 0 < lam) (hcont : HasProjectiveContraction C k) (hD : pairDot D (C k) < 0) :
    IsProjectiveCone (flopCurves C k lam c) := by
  obtain ⟨H_Y, hHY0, hHYpos⟩ := hcont
  let B : Finset ℝ := (Finset.univ.erase k).image
    (fun j => (|pairDot D (flopCurves C k lam c j)| + 1) / pairDot H_Y (C j))
  let M : ℝ := (insert (0 : ℝ) B).sup' (Finset.insert_nonempty 0 B) id + 1
  have hM_pos : 0 < M := by
    have h0 : (0 : ℝ) ≤ (insert (0 : ℝ) B).sup' (Finset.insert_nonempty 0 B) id :=
      Finset.le_sup' id (Finset.mem_insert_self 0 B)
    linarith
  refine ⟨M • H_Y + D, fun j => ?_⟩
  rw [pairDot_add_left, pairDot_smul_left]
  by_cases hjk : j = k
  · subst hjk
    simp only [flopCurves, ite_true, pairDot_smul_right, hHY0, mul_zero, zero_add]
    nlinarith
  · have hHYj : 0 < pairDot H_Y (C j) := hHYpos j hjk
    have hHY_eq : pairDot H_Y (flopCurves C k lam c j) = pairDot H_Y (C j) := by
      simp only [flopCurves, if_neg hjk, pairDot_add_right, pairDot_smul_right, hHY0,
        mul_zero, add_zero]
    rw [hHY_eq]
    have hj_mem : (|pairDot D (flopCurves C k lam c j)| + 1) / pairDot H_Y (C j) ∈
        insert (0 : ℝ) B := by
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩, rfl⟩)
    have hle : (|pairDot D (flopCurves C k lam c j)| + 1) / pairDot H_Y (C j) < M := by
      have hsup := Finset.le_sup' id hj_mem
      dsimp only [id] at hsup
      linarith [show M = (insert (0 : ℝ) B).sup' (Finset.insert_nonempty 0 B) id + 1 from rfl]
    have hmul : |pairDot D (flopCurves C k lam c j)| + 1 < M * pairDot H_Y (C j) :=
      (div_lt_iff₀ hHYj).mp hle
    have habs : -pairDot D (flopCurves C k lam c j) ≤ |pairDot D (flopCurves C k lam c j)| :=
      neg_le_abs _
    linarith

private lemma part2_chain (d m : ℕ) (C₁ C₂ : Fin m → (Fin d → ℝ))
    (hproj : IsProjectiveCone C₁) (hchain : ProjectiveFlopChain C₁ C₂) :
    IsProjectiveCone C₂ := by
  induction hchain with
  | refl _ => exact hproj
  | step k lam c D hlam hcont hD hC2 _ ih =>
    apply ih
    rw [hC2]
    exact part2_single_flop d m _ k lam c D hlam hcont hD

private lemma part3_hironaka :
    IsProjectiveCone hironakaInit ∧
    ¬ HasProjectiveContraction hironakaInit ⟨2, by omega⟩ ∧
    (let D : Fin 2 → ℝ := ![-1, -1]
     let C' := flopCurves hironakaInit ⟨2, by omega⟩ 1 (fun _ => 0)
     pairDot D (hironakaInit ⟨2, by omega⟩) < 0 ∧
     0 < pairDot D (C' ⟨2, by omega⟩) ∧
     ¬ IsProjectiveCone C') := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨![1, 1], fun i => ?_⟩
    fin_cases i <;> simp [pairDot, hironakaInit, Fin.sum_univ_two]
  · rintro ⟨H_Y, h0, hpos⟩
    have h2 : H_Y 0 + H_Y 1 = 0 := by
      simpa [pairDot, hironakaInit, Fin.sum_univ_two] using h0
    have hp0 : 0 < H_Y 0 := by
      have := hpos ⟨0, by omega⟩ (by decide)
      simpa [pairDot, hironakaInit, Fin.sum_univ_two] using this
    have hp1 : 0 < H_Y 1 := by
      have := hpos ⟨1, by omega⟩ (by decide)
      simpa [pairDot, hironakaInit, Fin.sum_univ_two] using this
    linarith
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · simp [pairDot, hironakaInit, Fin.sum_univ_two]
    · simp [pairDot, flopCurves, hironakaInit, Fin.sum_univ_two]
    · apply (part1_kleiman_and_cy 2 3 _).1
      refine ⟨fun _ => 1, fun _ => by norm_num, ⟨⟨0, by omega⟩, by norm_num⟩, ?_⟩
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three, flopCurves, hironakaInit]

private lemma exists_not_orth_finset {d : ℕ} (U : Finset (Fin d → ℝ))
    (hU : ∀ u ∈ U, u ≠ 0) :
    ∃ v : Fin d → ℝ, ∀ u ∈ U, pairDot v u ≠ 0 := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert u₀ U hu₀ ih =>
    have hu₀_ne : u₀ ≠ 0 := hU u₀ (Finset.mem_insert_self _ _)
    obtain ⟨v₀, hv₀⟩ := ih (fun u hu => hU u (Finset.mem_insert_of_mem hu))
    by_cases h0 : pairDot v₀ u₀ ≠ 0
    · refine ⟨v₀, fun u hu => ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact h0
      · exact hv₀ u hu'
    · push Not at h0
      let bad : Finset ℝ := insert 0 (U.image (fun u => -(pairDot v₀ u) / pairDot u₀ u))
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
      have ht0 : t ≠ 0 := fun heq => ht (heq ▸ Finset.mem_insert_self 0 _)
      refine ⟨v₀ + t • u₀, fun u hu => ?_⟩
      rw [pairDot_add_left, pairDot_smul_left]
      rcases Finset.mem_insert.mp hu with hEq | hu'
      · rw [hEq, h0, zero_add]
        exact mul_ne_zero ht0 (ne_of_gt (pairDot_self_pos u₀ hu₀_ne))
      · by_cases hdu : pairDot u₀ u = 0
        · rw [hdu, mul_zero, add_zero]
          exact hv₀ u hu'
        · intro hzero
          have ht_eq : t = -(pairDot v₀ u) / pairDot u₀ u := by
            rw [eq_div_iff hdu]
            linarith
          apply ht
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu', ht_eq.symm⟩)

private lemma part4_kawamata_wall_crossing (d r : ℕ) (W : Fin r → (Fin d → ℝ))
    (hW_ne : ∀ i : Fin r, W i ≠ 0)
    (hW_nonprop : ∀ i j : Fin r, i ≠ j → ∀ c : ℝ, W i ≠ c • W j)
    (a b : Fin d → ℝ)
    (ha : ∀ i : Fin r, pairDot a (W i) ≠ 0)
    (hb : ∀ i : Fin r, pairDot b (W i) ≠ 0) :
    let k := (separatingWalls W a b).card
    ∃ p : Fin (k + 1) → (Fin d → ℝ),
      p ⟨0, Nat.zero_lt_succ k⟩ = a ∧
      (∀ i : Fin r, 0 < pairDot (p ⟨k, Nat.lt_succ_self k⟩) (W i) * pairDot b (W i)) ∧
      (∀ (m : Fin (k + 1)) (i : Fin r), pairDot (p m) (W i) ≠ 0) ∧
      (∀ m : Fin k, ∃! i : Fin r,
        pairDot (p ⟨m.1, by omega⟩) (W i) * pairDot (p ⟨m.1 + 1, by omega⟩) (W i) < 0) := by
  classical
  dsimp only
  set S : Finset (Fin r) := separatingWalls W a b
  set k : ℕ := S.card
  let uVec : Fin r → Fin r → (Fin d → ℝ) := fun i j =>
    (1 / pairDot a (W i)) • W i - (1 / pairDot a (W j)) • W j
  let pairs : Finset (Fin r × Fin r) := Finset.univ.filter (fun pq : Fin r × Fin r => pq.1 ≠ pq.2)
  let U : Finset (Fin d → ℝ) := pairs.image (fun pq => uVec pq.1 pq.2)
  have hU_ne : ∀ u ∈ U, u ≠ 0 := by
    intro u hu
    obtain ⟨⟨i, j⟩, hpq, rfl⟩ := Finset.mem_image.mp hu
    have hij : i ≠ j := (Finset.mem_filter.mp hpq).2
    intro hzero
    have heq : (1 / pairDot a (W i)) • W i = (1 / pairDot a (W j)) • W j := sub_eq_zero.mp hzero
    have hWi : W i = (pairDot a (W i) / pairDot a (W j)) • W j := by
      have h1 := congrArg (fun x : Fin d → ℝ => pairDot a (W i) • x) heq
      simp only [smul_smul, mul_one_div_cancel (ha i), one_smul] at h1
      simpa [div_eq_mul_inv] using h1
    exact hW_nonprop i j hij (pairDot a (W i) / pairDot a (W j)) hWi
  obtain ⟨v, hv⟩ := exists_not_orth_finset U hU_ne
  let bounds : Finset ℝ := Finset.univ.image
    (fun i : Fin r => (|pairDot v (W i) * pairDot b (W i)| + 1) / (pairDot b (W i) * pairDot b (W i)))
  let M : ℝ := (insert (0 : ℝ) bounds).sup' (Finset.insert_nonempty 0 bounds) id + 1
  have hM_pos : 0 < M := by
    have h0 : (0 : ℝ) ≤ (insert (0 : ℝ) bounds).sup' (Finset.insert_nonempty 0 bounds) id :=
      Finset.le_sup' id (Finset.mem_insert_self 0 bounds)
    linarith
  let δ : ℝ := 1 / M
  have hδ_pos : 0 < δ := one_div_pos.mpr hM_pos
  let badS : Finset ℝ := U.image (fun u => -(pairDot b u) / pairDot v u)
  have hex_n : ∃ n : ℕ, δ / ((n : ℝ) + 2) ∉ badS := by
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun n : ℕ => δ / ((n : ℝ) + 2)) := by
      intro n₁ n₂ heq
      have h1 : (0 : ℝ) < (n₁ : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < (n₂ : ℝ) + 2 := by positivity
      have hmul : δ * ((n₂ : ℝ) + 2) = δ * ((n₁ : ℝ) + 2) := by
        rw [div_eq_div_iff (ne_of_gt h1) (ne_of_gt h2)] at heq
        linarith
      have hcast : (n₂ : ℝ) + 2 = (n₁ : ℝ) + 2 := mul_left_cancel₀ (ne_of_gt hδ_pos) hmul
      exact_mod_cast (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
    have hsub : Set.range (fun n : ℕ => δ / ((n : ℝ) + 2)) ⊆ (badS : Set ℝ) := by
      rintro _ ⟨n, rfl⟩
      exact hall n
    exact (Set.infinite_range_of_injective hinj) (badS.finite_toSet.subset hsub)
  obtain ⟨n₀, hn₀⟩ := hex_n
  set s : ℝ := δ / ((n₀ : ℝ) + 2)
  have hs_pos : 0 < s := div_pos hδ_pos (by positivity)
  have hs_lt_δ : s < δ := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n₀ : ℝ) + 2)]
    have : (1 : ℝ) < (n₀ : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n₀]
    nlinarith
  set b' : Fin d → ℝ := b + s • v
  have hb'_same : ∀ i : Fin r, 0 < pairDot b' (W i) * pairDot b (W i) := by
    intro i
    have hbi2 : 0 < pairDot b (W i) * pairDot b (W i) := mul_self_pos.mpr (hb i)
    have hmem : (|pairDot v (W i) * pairDot b (W i)| + 1) / (pairDot b (W i) * pairDot b (W i)) ∈
        insert (0 : ℝ) bounds :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hle : (|pairDot v (W i) * pairDot b (W i)| + 1) / (pairDot b (W i) * pairDot b (W i)) < M := by
      have := Finset.le_sup' id hmem
      dsimp only [id] at this
      linarith [show M = (insert (0 : ℝ) bounds).sup' (Finset.insert_nonempty 0 bounds) id + 1 from rfl]
    have hbound : |pairDot v (W i) * pairDot b (W i)| + 1 < M * (pairDot b (W i) * pairDot b (W i)) :=
      (div_lt_iff₀ hbi2).mp hle
    have hsM : s * M < 1 := by
      have : s < 1 / M := hs_lt_δ
      rwa [lt_div_iff₀ hM_pos] at this
    have hmul_s : s * (|pairDot v (W i) * pairDot b (W i)| + 1) < pairDot b (W i) * pairDot b (W i) := by
      have h1 : s * (|pairDot v (W i) * pairDot b (W i)| + 1) < s * (M * (pairDot b (W i) * pairDot b (W i))) :=
        mul_lt_mul_of_pos_left hbound hs_pos
      have h2 : s * (M * (pairDot b (W i) * pairDot b (W i))) < 1 * (pairDot b (W i) * pairDot b (W i)) := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right hsM hbi2
      linarith
    have habs : -(pairDot v (W i) * pairDot b (W i)) ≤ |pairDot v (W i) * pairDot b (W i)| :=
      neg_le_abs _
    have hexp : pairDot b' (W i) * pairDot b (W i) =
        pairDot b (W i) * pairDot b (W i) + s * (pairDot v (W i) * pairDot b (W i)) := by
      simp only [b', pairDot_add_left, pairDot_smul_left]
      ring
    rw [hexp]
    nlinarith
  have hb'_ne : ∀ i : Fin r, pairDot b' (W i) ≠ 0 := fun i h0 => by
    have := hb'_same i
    rw [h0, zero_mul] at this
    exact lt_irrefl 0 this
  have hb'_u_ne : ∀ i j : Fin r, i ≠ j → pairDot b' (uVec i j) ≠ 0 := by
    intro i j hij hzero
    have hu_mem : uVec i j ∈ U :=
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    have hv_ne : pairDot v (uVec i j) ≠ 0 := hv (uVec i j) hu_mem
    have hexp : pairDot b (uVec i j) + s * pairDot v (uVec i j) = 0 := by
      simpa [b', pairDot_add_left, pairDot_smul_left] using hzero
    have hs_eq : s = -(pairDot b (uVec i j)) / pairDot v (uVec i j) := by
      rw [eq_div_iff hv_ne]
      linarith
    apply hn₀
    exact Finset.mem_image.mpr ⟨uVec i j, hu_mem, hs_eq.symm⟩
  have hS_iff : ∀ i : Fin r, i ∈ S ↔ pairDot a (W i) * pairDot b' (W i) < 0 := by
    intro i
    have hmem : i ∈ S ↔ pairDot a (W i) * pairDot b (W i) < 0 := by
      simp [S, separatingWalls]
    rw [hmem]
    have hsgn := hb'_same i
    constructor
    · intro hneg
      have hprod : (pairDot a (W i) * pairDot b' (W i)) * (pairDot b (W i) * pairDot b (W i)) < 0 := by
        have : (pairDot a (W i) * pairDot b' (W i)) * (pairDot b (W i) * pairDot b (W i)) =
            (pairDot a (W i) * pairDot b (W i)) * (pairDot b' (W i) * pairDot b (W i)) := by ring
        rw [this]
        exact mul_neg_of_neg_of_pos hneg hsgn
      have hb2 : 0 < pairDot b (W i) * pairDot b (W i) := mul_self_pos.mpr (hb i)
      nlinarith
    · intro hneg
      have hprod : (pairDot a (W i) * pairDot b (W i)) * (pairDot b' (W i) * pairDot b' (W i)) < 0 := by
        have : (pairDot a (W i) * pairDot b (W i)) * (pairDot b' (W i) * pairDot b' (W i)) =
            (pairDot a (W i) * pairDot b' (W i)) * (pairDot b' (W i) * pairDot b (W i)) := by ring
        rw [this]
        exact mul_neg_of_neg_of_pos hneg hsgn
      have hb'2 : 0 < pairDot b' (W i) * pairDot b' (W i) := mul_self_pos.mpr (hb'_ne i)
      nlinarith
  let τ : Fin r → ℝ := fun i => pairDot a (W i) / (pairDot a (W i) - pairDot b' (W i))
  have hτ_bounds : ∀ i ∈ S, 0 < τ i ∧ τ i < 1 ∧ pairDot a (W i) - pairDot b' (W i) ≠ 0 := by
    intro i hi
    have hneg := (hS_iff i).mp hi
    by_cases hpos : 0 < pairDot a (W i)
    · have hb'neg : pairDot b' (W i) < 0 := by nlinarith
      have hden : 0 < pairDot a (W i) - pairDot b' (W i) := by linarith
      refine ⟨div_pos hpos hden, (div_lt_one hden).mpr (by linarith), ne_of_gt hden⟩
    · have haneg : pairDot a (W i) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (ha i)
      have hb'pos : 0 < pairDot b' (W i) := by nlinarith
      have hden : pairDot a (W i) - pairDot b' (W i) < 0 := by linarith
      have hτ_pos : 0 < τ i := div_pos_of_neg_of_neg haneg hden
      have hτ_lt : τ i < 1 := by
        rw [show τ i = (-pairDot a (W i)) / (pairDot b' (W i) - pairDot a (W i)) by
          dsimp [τ]; rw [div_eq_div_iff (ne_of_lt hden) (by linarith)]; ring]
        exact (div_lt_one (by linarith)).mpr (by linarith)
      exact ⟨hτ_pos, hτ_lt, ne_of_lt hden⟩
  have hτ_inj : Set.InjOn τ S := by
    intro i hi j hj heq
    by_contra hij
    have hdi := (hτ_bounds i hi).2.2
    have hdj := (hτ_bounds j hj).2.2
    have hcross : pairDot a (W i) * (pairDot a (W j) - pairDot b' (W j)) =
        pairDot a (W j) * (pairDot a (W i) - pairDot b' (W i)) :=
      (div_eq_div_iff hdi hdj).mp heq
    have hrat : pairDot b' (W i) / pairDot a (W i) = pairDot b' (W j) / pairDot a (W j) := by
      rw [div_eq_div_iff (ha i) (ha j)]
      linarith
    have hu0 : pairDot b' (uVec i j) = 0 := by
      simp only [uVec, pairDot_sub_right, pairDot_smul_right, one_div]
      have : (pairDot a (W i))⁻¹ * pairDot b' (W i) = (pairDot a (W j))⁻¹ * pairDot b' (W j) := by
        simpa [div_eq_inv_mul] using hrat
      linarith
    exact hb'_u_ne i j hij hu0
  set T : Finset ℝ := S.image τ
  have hTcard : T.card = k := Finset.card_image_of_injOn hτ_inj
  let e : Fin k ↪o ℝ := T.orderEmbOfFin hTcard
  have he_mem : ∀ m : Fin k, e m ∈ T := fun m => T.orderEmbOfFin_mem hTcard m
  have he_bounds : ∀ m : Fin k, 0 < e m ∧ e m < 1 := by
    intro m
    obtain ⟨i, hi, hei⟩ := Finset.mem_image.mp (he_mem m)
    rw [← hei]
    exact ⟨(hτ_bounds i hi).1, (hτ_bounds i hi).2.1⟩
  let t : Fin (k + 1) → ℝ := fun m =>
    if hm0 : m.1 = 0 then 0
    else if hmk : m.1 = k then 1
    else (e ⟨m.1 - 1, by omega⟩ + e ⟨m.1, by omega⟩) / 2
  have ht_bounds : ∀ m : Fin (k + 1), 0 ≤ t m ∧ t m ≤ 1 := by
    intro m
    dsimp [t]
    split_ifs with hm0 hmk
    · norm_num
    · norm_num
    · have h1 := he_bounds ⟨m.1 - 1, by omega⟩
      have h2 := he_bounds ⟨m.1, by omega⟩
      constructor <;> linarith
  have ht_between : ∀ m : Fin k, t ⟨m.1, by omega⟩ < e m ∧ e m < t ⟨m.1 + 1, by omega⟩ := by
    intro m
    constructor
    · dsimp [t]
      split_ifs with hm0 hmk
      · exact (he_bounds m).1
      · omega
      · have hlt : e ⟨m.1 - 1, by omega⟩ < e m :=
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        linarith
    · dsimp [t]
      split_ifs with hmk
      · exact (he_bounds m).2
      · have hlt : e m < e ⟨m.1 + 1, by omega⟩ :=
          e.strictMono (Fin.mk_lt_mk.mpr (by omega))
        linarith
  have ht_strictMono : ∀ (m₁ m₂ : Fin (k + 1)), m₁.1 < m₂.1 → t m₁ < t m₂ := by
    have hstep : ∀ m : Fin k, t ⟨m.1, by omega⟩ < t ⟨m.1 + 1, by omega⟩ := fun m =>
      lt_trans (ht_between m).1 (ht_between m).2
    intro m₁ m₂ hlt
    have hrec : ∀ d j : ℕ, (hj : j + d + 1 ≤ k) →
        t ⟨j, by omega⟩ < t ⟨j + d + 1, by omega⟩ := by
      intro d
      induction d with
      | zero =>
        intro j hj
        simpa using hstep ⟨j, by omega⟩
      | succ d ih =>
        intro j hj
        exact lt_trans (ih j (by omega)) (hstep ⟨j + d + 1, by omega⟩)
    have hres := hrec (m₂.1 - m₁.1 - 1) m₁.1 (by omega)
    have hfin1 : (⟨m₁.1, by omega⟩ : Fin (k + 1)) = m₁ := Fin.ext rfl
    have hfin2 : (⟨m₁.1 + (m₂.1 - m₁.1 - 1) + 1, by omega⟩ : Fin (k + 1)) = m₂ :=
      Fin.ext (by dsimp; omega)
    rwa [hfin1, hfin2] at hres
  have ht_ne_e : ∀ (m : Fin (k + 1)) (j : Fin k), t m ≠ e j := by
    intro m j
    by_cases hle : m.1 ≤ j.1
    · have h1 : t m ≤ t ⟨j.1, by omega⟩ := by
        by_cases heq : m.1 = j.1
        · exact le_of_eq (congrArg t (Fin.ext heq))
        · exact le_of_lt (ht_strictMono m ⟨j.1, by omega⟩ (by change m.1 < j.1; omega))
      exact ne_of_lt (lt_of_le_of_lt h1 (ht_between j).1)
    · have h1 : t ⟨j.1 + 1, by omega⟩ ≤ t m := by
        by_cases heq : j.1 + 1 = m.1
        · exact le_of_eq (congrArg t (Fin.ext heq))
        · exact le_of_lt (ht_strictMono ⟨j.1 + 1, by omega⟩ m (by change j.1 + 1 < m.1; omega))
      exact ne_of_gt (lt_of_lt_of_le (ht_between j).2 h1)
  let p : Fin (k + 1) → (Fin d → ℝ) := fun m => (1 - t m) • a + t m • b'
  have hp_dot : ∀ (m : Fin (k + 1)) (i : Fin r),
      pairDot (p m) (W i) = (1 - t m) * pairDot a (W i) + t m * pairDot b' (W i) := by
    intro m i
    simp [p, pairDot_add_left, pairDot_smul_left]
  have hp_dot_S : ∀ (m : Fin (k + 1)) (i : Fin r), i ∈ S →
      pairDot (p m) (W i) = (pairDot a (W i) - pairDot b' (W i)) * (τ i - t m) := by
    intro m i hi
    rw [hp_dot]
    have hden := (hτ_bounds i hi).2.2
    dsimp [τ]
    field_simp [hden]
    ring
  have hp_dot_notS : ∀ (m : Fin (k + 1)) (i : Fin r), i ∉ S →
      0 < pairDot (p m) (W i) * pairDot a (W i) := by
    intro m i hi
    have hnonneg : 0 ≤ pairDot a (W i) * pairDot b' (W i) := not_lt.mp (fun h => hi ((hS_iff i).mpr h))
    have hpos : 0 < pairDot a (W i) * pairDot b' (W i) :=
      lt_of_le_of_ne hnonneg (Ne.symm (mul_ne_zero (ha i) (hb'_ne i)))
    have ha2 : 0 < pairDot a (W i) * pairDot a (W i) := mul_self_pos.mpr (ha i)
    have htb := ht_bounds m
    rw [hp_dot]
    have hexp : ((1 - t m) * pairDot a (W i) + t m * pairDot b' (W i)) * pairDot a (W i) =
        (1 - t m) * (pairDot a (W i) * pairDot a (W i)) + t m * (pairDot a (W i) * pairDot b' (W i)) := by
      ring
    rw [hexp]
    by_cases ht0 : t m = 0
    · rw [ht0]; linarith
    · have htpos : 0 < t m := lt_of_le_of_ne htb.1 (Ne.symm ht0)
      nlinarith
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simp [p, t]
  · intro i
    by_cases hk0 : k = 0
    · have htk : t ⟨k, Nat.lt_succ_self k⟩ = 0 := by simp [t, hk0]
      have hpeq : p ⟨k, Nat.lt_succ_self k⟩ = a := by simp [p, htk]
      rw [hpeq]
      have hi_notS : i ∉ S := by
        intro hi
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      have hab' : 0 < pairDot a (W i) * pairDot b' (W i) := by
        have hnn : 0 ≤ pairDot a (W i) * pairDot b' (W i) := not_lt.mp (fun h => hi_notS ((hS_iff i).mpr h))
        exact lt_of_le_of_ne hnn (Ne.symm (mul_ne_zero (ha i) (hb'_ne i)))
      have hbb' := hb'_same i
      have hb'2 : 0 < pairDot b' (W i) * pairDot b' (W i) := mul_self_pos.mpr (hb'_ne i)
      have hprod : (pairDot a (W i) * pairDot b (W i)) * (pairDot b' (W i) * pairDot b' (W i)) =
          (pairDot a (W i) * pairDot b' (W i)) * (pairDot b' (W i) * pairDot b (W i)) := by ring
      nlinarith
    · have htk : t ⟨k, Nat.lt_succ_self k⟩ = 1 := by simp [t, hk0]
      have hpeq : p ⟨k, Nat.lt_succ_self k⟩ = b' := by simp [p, htk]
      rw [hpeq]
      exact hb'_same i
  · intro m i
    by_cases hi : i ∈ S
    · rw [hp_dot_S m i hi]
      have hτ_mem : τ i ∈ T := Finset.mem_image.mpr ⟨i, hi, rfl⟩
      have hrange : Set.range e = (T : Set ℝ) := T.range_orderEmbOfFin hTcard
      have hmem_range : τ i ∈ Set.range e := by rw [hrange]; exact hτ_mem
      obtain ⟨j, hj⟩ := hmem_range
      exact mul_ne_zero (hτ_bounds i hi).2.2 (sub_ne_zero.mpr (by rw [← hj]; exact (ht_ne_e m j).symm))
    · intro h0
      have hpos := hp_dot_notS m i hi
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
  · intro m
    have hmlt : m.1 < k := m.2
    let m0 : Fin (k + 1) := ⟨m.1, by omega⟩
    let m1 : Fin (k + 1) := ⟨m.1 + 1, by omega⟩
    obtain ⟨i₀, hi₀S, hτi₀⟩ := Finset.mem_image.mp (he_mem m)
    refine ⟨i₀, ?_, ?_⟩
    · change pairDot (p m0) (W i₀) * pairDot (p m1) (W i₀) < 0
      rw [hp_dot_S m0 i₀ hi₀S, hp_dot_S m1 i₀ hi₀S]
      have hden2 : 0 < (pairDot a (W i₀) - pairDot b' (W i₀)) ^ 2 :=
        sq_pos_of_ne_zero (hτ_bounds i₀ hi₀S).2.2
      have hbtw : t m0 < e m ∧ e m < t m1 := ht_between m
      rw [← hτi₀] at hbtw
      have hprod : (τ i₀ - t m0) * (τ i₀ - t m1) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hexp :
          ((pairDot a (W i₀) - pairDot b' (W i₀)) * (τ i₀ - t m0)) *
          ((pairDot a (W i₀) - pairDot b' (W i₀)) * (τ i₀ - t m1)) =
          (pairDot a (W i₀) - pairDot b' (W i₀)) ^ 2 *
          ((τ i₀ - t m0) * (τ i₀ - t m1)) := by ring
      rw [hexp]
      exact mul_neg_of_pos_of_neg hden2 hprod
    · intro i hi_neg
      change pairDot (p m0) (W i) * pairDot (p m1) (W i) < 0 at hi_neg
      by_cases hiS : i ∈ S
      · rw [hp_dot_S m0 i hiS, hp_dot_S m1 i hiS] at hi_neg
        have hden2 : 0 < (pairDot a (W i) - pairDot b' (W i)) ^ 2 :=
          sq_pos_of_ne_zero (hτ_bounds i hiS).2.2
        have hexp :
            ((pairDot a (W i) - pairDot b' (W i)) * (τ i - t m0)) *
            ((pairDot a (W i) - pairDot b' (W i)) * (τ i - t m1)) =
            (pairDot a (W i) - pairDot b' (W i)) ^ 2 *
            ((τ i - t m0) * (τ i - t m1)) := by ring
        rw [hexp] at hi_neg
        have hneg_fac : (τ i - t m0) * (τ i - t m1) < 0 := by nlinarith
        have hbtw_m : t m0 < e m ∧ e m < t m1 := ht_between m
        have ht_lt : t m0 < t m1 := lt_trans hbtw_m.1 hbtw_m.2
        have hτ_btw : t m0 < τ i ∧ τ i < t m1 := by
          constructor <;> nlinarith
        have hτ_mem : τ i ∈ T := Finset.mem_image.mpr ⟨i, hiS, rfl⟩
        have hrange : Set.range e = (T : Set ℝ) := T.range_orderEmbOfFin hTcard
        have hmem_range : τ i ∈ Set.range e := by rw [hrange]; exact hτ_mem
        obtain ⟨j, hj⟩ := hmem_range
        have hjlt : j.1 < k := j.2
        have hj_eq : j = m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : e j < t ⟨j.1 + 1, by omega⟩ := (ht_between j).2
            have h2 : t ⟨j.1 + 1, by omega⟩ ≤ t m0 := by
              by_cases heq : j.1 + 1 = m.1
              · exact le_of_eq (congrArg t (Fin.ext heq))
              · exact le_of_lt (ht_strictMono ⟨j.1 + 1, by omega⟩ m0 (by
                  change j.1 + 1 < m.1
                  have : j.1 < m.1 := hlt
                  omega))
            linarith
          · have h1 : t ⟨j.1, by omega⟩ < e j := (ht_between j).1
            have h2 : t m1 ≤ t ⟨j.1, by omega⟩ := by
              by_cases heq : m.1 + 1 = j.1
              · exact le_of_eq (congrArg t (Fin.ext heq))
              · exact le_of_lt (ht_strictMono m1 ⟨j.1, by omega⟩ (by
                  change m.1 + 1 < j.1
                  have : m.1 < j.1 := hgt
                  omega))
            linarith
        have hτ_eq : τ i = τ i₀ := by rw [← hj, hj_eq, ← hτi₀]
        exact hτ_inj hiS hi₀S hτ_eq
      · exfalso
        have h1 := hp_dot_notS m0 i hiS
        have h2 := hp_dot_notS m1 i hiS
        have ha2 : 0 < pairDot a (W i) * pairDot a (W i) := mul_self_pos.mpr (ha i)
        have hprod : (pairDot (p m0) (W i) * pairDot (p m1) (W i)) *
            (pairDot a (W i) * pairDot a (W i)) =
            (pairDot (p m0) (W i) * pairDot a (W i)) *
            (pairDot (p m1) (W i) * pairDot a (W i)) := by ring
        nlinarith

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_473554.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact part1_kleiman_and_cy
  · exact part2_single_flop
  · exact part2_chain
  · exact part3_hironaka
  · exact part4_kawamata_wall_crossing
