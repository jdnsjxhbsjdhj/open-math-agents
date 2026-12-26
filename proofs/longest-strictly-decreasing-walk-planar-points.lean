import OMAStatements.S_longest_strictly_decreasing_walk_planar_points

open OMA.S_longest_strictly_decreasing_walk_planar_points

namespace OMA_LongestStrictlyDecreasingWalk

/-! ### Part A: Upper bound `maxWalkLength n ≤ n.choose 2` -/

private lemma walk_le_choose_two {S : Finset (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    (h : IsStrictlyDecreasingWalk S k) : k ≤ S.card.choose 2 := by
  rcases h with ⟨p, hpS, hpne, hanti⟩
  let f : Fin k → Finset (EuclideanSpace ℝ (Fin 2)) := fun i => {p i.castSucc, p i.succ}
  have hf_mem : ∀ i : Fin k, f i ∈ S.powersetCard 2 := by
    intro i
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (hpne i)⟩
    intro x hx
    simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpS i.castSucc
    · exact hpS i.succ
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hdist : dist (p i.castSucc) (p i.succ) = dist (p j.castSucc) (p j.succ) := by
      have hi1 : p i.castSucc ∈ f j := by rw [← hij]; simp [f]
      have hi2 : p i.succ ∈ f j := by rw [← hij]; simp [f]
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
      rcases hi1 with h1 | h1 <;> rcases hi2 with h2 | h2
      · exfalso; exact hpne i (h1.trans h2.symm)
      · rw [h1, h2]
      · rw [h1, h2, dist_comm]
      · exfalso; exact hpne i (h1.trans h2.symm)
    exact hanti.injective hdist
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = ((Finset.univ : Finset (Fin k)).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (S.powersetCard 2).card := by
      apply Finset.card_le_card
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hf_mem i
    _ = S.card.choose 2 := Finset.card_powersetCard 2 S

private lemma walkSet_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
      S.card = n ∧ IsStrictlyDecreasingWalk S k} := by
  refine ⟨n.choose 2, ?_⟩
  rintro k ⟨S, rfl, hk⟩
  exact walk_le_choose_two hk

private lemma maxWalkLength_le {n : ℕ} (hn : 1 ≤ n) : maxWalkLength n ≤ n.choose 2 := by
  unfold maxWalkLength
  set s := {k : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
    S.card = n ∧ IsStrictlyDecreasingWalk S k}
  have hne : s.Nonempty := by
    let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun m => WithLp.toLp 2 ![(m : ℝ), 0]
    have hf_inj : Function.Injective f := by
      intro a b hab
      have h0 : (f a) 0 = (f b) 0 := congrFun (congrArg WithLp.ofLp hab) 0
      simp only [f, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
      exact_mod_cast h0
    let S : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range n).image f
    refine ⟨0, S, by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range], ?_⟩
    refine ⟨fun _ => f 0, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    intro _
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
  exact csSup_le hne (by rintro k ⟨S, rfl, hk⟩; exact walk_le_choose_two hk)

private lemma le_maxWalkLength {n k : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin 2))) (hcard : S.card = n)
    (hk : IsStrictlyDecreasingWalk S k) : k ≤ maxWalkLength n := by
  exact le_csSup (walkSet_bddAbove n) ⟨S, hcard, hk⟩

/-! ### Part B: Explicit planar point configuration and recursive walk -/

private noncomputable def R (m : ℕ) : ℝ := (10 : ℝ) ^ (m + 1)
private noncomputable def α (m : ℕ) : ℝ := (1 / 2 : ℝ) / (4 : ℝ) ^ (m + 1)
private noncomputable def β (m : ℕ) : ℝ := (1 / 2 : ℝ) / (4 : ℝ) ^ (m + 2)

private noncomputable def pt (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

private noncomputable def ptB (m : ℕ) : EuclideanSpace ℝ (Fin 2) := pt (R m) (α m)
private noncomputable def ptA (m : ℕ) : EuclideanSpace ℝ (Fin 2) := pt (R m) (-β m)

private lemma R_pos (m : ℕ) : 0 < R m := by
  unfold R
  positivity

private lemma R_succ (m : ℕ) : R (m + 1) = 10 * R m := by
  unfold R
  ring

private lemma R_strictMono : StrictMono R := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  rw [R_succ]
  linarith [R_pos m]

private lemma R_mono : Monotone R := R_strictMono.monotone

private lemma α_pos (m : ℕ) : 0 < α m := by
  unfold α
  positivity

private lemma β_pos (m : ℕ) : 0 < β m := by
  unfold β
  positivity

private lemma β_eq_α_succ (m : ℕ) : β m = α (m + 1) := rfl

private lemma α_succ (m : ℕ) : α (m + 1) = α m / 4 := by
  unfold α
  ring

private lemma β_eq_quarter_α (m : ℕ) : β m = α m / 4 := by
  rw [β_eq_α_succ, α_succ]

private lemma α_strictAnti : StrictAnti α := by
  refine strictAnti_nat_of_succ_lt fun m => ?_
  rw [α_succ]
  linarith [α_pos m]

private lemma α_anti : Antitone α := α_strictAnti.antitone

private lemma β_strictAnti : StrictAnti β := by
  intro a b hab
  exact α_strictAnti (Nat.add_lt_add_right hab 1)

private lemma α_le_eighth (m : ℕ) : α m ≤ 1 / 8 := by
  have h0 : α m ≤ α 0 := α_anti (Nat.zero_le m)
  have h1 : α 0 = 1 / 8 := by unfold α; norm_num
  linarith

private lemma β_le_32 (m : ℕ) : β m ≤ 1 / 32 := by
  rw [β_eq_quarter_α]
  linarith [α_le_eighth m]

private lemma dist_pt_sq (r₁ θ₁ r₂ θ₂ : ℝ) :
    dist (pt r₁ θ₁) (pt r₂ θ₂) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_two, pt, Real.dist_eq, sq_abs,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]
  linear_combination r₁ ^ 2 * Real.cos_sq_add_sin_sq θ₁ + r₂ ^ 2 * Real.cos_sq_add_sin_sq θ₂

private lemma norm_pt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pt r θ‖ = r := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, pt, Real.norm_eq_abs, sq_abs,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [h, Real.sqrt_sq hr]

private lemma dist_lt_of_sq_lt {x y u v : EuclideanSpace ℝ (Fin 2)}
    (h : dist x y ^ 2 < dist u v ^ 2) : dist x y < dist u v := by
  by_contra hle
  rw [not_lt] at hle
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := u) (y := v)]

/-! #### The 5 core distance inequalities -/

private lemma dist_step1 {m j : ℕ} (hj : j ≤ m) :
    dist (ptB j) (ptB (m + 1)) < dist (ptA (m + 1)) (ptB j) := by
  apply dist_lt_of_sq_lt
  unfold ptA ptB
  rw [dist_pt_sq, dist_pt_sq]
  have hcos_eq : Real.cos (-β (m + 1) - α j) = Real.cos (α j + β (m + 1)) := by
    rw [show -β (m + 1) - α j = -(α j + β (m + 1)) by ring, Real.cos_neg]
  rw [hcos_eq]
  have hα_lt : α (m + 1) < α j := α_strictAnti (Nat.lt_succ_of_le hj)
  have hcos_lt : Real.cos (α j + β (m + 1)) < Real.cos (α j - α (m + 1)) := by
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith, by linarith [α_le_eighth j, α_pos (m + 1), Real.pi_gt_three]⟩
    · exact ⟨by linarith [α_pos j, β_pos (m + 1)],
        by linarith [α_le_eighth j, β_le_32 (m + 1), Real.pi_gt_three]⟩
    · linarith [α_pos (m + 1), β_pos (m + 1)]
  have hprod : 0 < 2 * R j * R (m + 1) := by have := R_pos j; have := R_pos (m + 1); positivity
  have hmul := mul_lt_mul_of_pos_left hcos_lt hprod
  linarith

private lemma dist_step2 {m j : ℕ} (hj : j ≤ m) :
    dist (ptB (m + 1)) (ptA j) < dist (ptB j) (ptB (m + 1)) := by
  apply dist_lt_of_sq_lt
  unfold ptA ptB
  rw [dist_pt_sq, dist_pt_sq]
  have hcos_eq : Real.cos (α (m + 1) - -β j) = Real.cos (β j + α (m + 1)) := by
    congr 1; ring
  rw [hcos_eq]
  have hα_le : α (m + 1) ≤ α j / 4 := by
    rw [← α_succ j]
    exact α_anti (Nat.add_le_add_right hj 1)
  have hβ_eq : β j = α j / 4 := β_eq_quarter_α j
  have hcos_lt : Real.cos (α j - α (m + 1)) < Real.cos (β j + α (m + 1)) := by
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith [β_pos j, α_pos (m + 1)],
        by linarith [β_le_32 j, α_le_eighth (m + 1), Real.pi_gt_three]⟩
    · exact ⟨by linarith [α_pos j],
        by linarith [α_le_eighth j, α_pos (m + 1), Real.pi_gt_three]⟩
    · linarith [α_pos j]
  have hprod : 0 < 2 * R j * R (m + 1) := by have := R_pos j; have := R_pos (m + 1); positivity
  have hmul := mul_lt_mul_of_pos_left hcos_lt hprod
  linarith

private lemma dist_step3 {m j : ℕ} (hj : j ≤ m) :
    dist (ptA j) (ptA (m + 1)) < dist (ptB (m + 1)) (ptA j) := by
  apply dist_lt_of_sq_lt
  unfold ptA ptB
  rw [dist_pt_sq, dist_pt_sq]
  have h1 : Real.cos (-β j - -β (m + 1)) = Real.cos (β j - β (m + 1)) := by
    rw [show -β j - -β (m + 1) = -(β j - β (m + 1)) by ring, Real.cos_neg]
  have h2 : Real.cos (α (m + 1) - -β j) = Real.cos (β j + α (m + 1)) := by
    congr 1; ring
  rw [h1, h2]
  have hβ_lt : β (m + 1) < β j := β_strictAnti (Nat.lt_succ_of_le hj)
  have hcos_lt : Real.cos (β j + α (m + 1)) < Real.cos (β j - β (m + 1)) := by
    apply Real.strictAntiOn_cos
    · exact ⟨by linarith, by linarith [β_le_32 j, β_pos (m + 1), Real.pi_gt_three]⟩
    · exact ⟨by linarith [β_pos j, α_pos (m + 1)],
        by linarith [β_le_32 j, α_le_eighth (m + 1), Real.pi_gt_three]⟩
    · linarith [β_pos (m + 1), α_pos (m + 1)]
  have hprod : 0 < 2 * R j * R (m + 1) := by have := R_pos j; have := R_pos (m + 1); positivity
  have hmul := mul_lt_mul_of_pos_left hcos_lt hprod
  linarith

private lemma dist_step4 {m j : ℕ} (hj : j < m) :
    dist (ptA (m + 1)) (ptB (j + 1)) < dist (ptA j) (ptA (m + 1)) := by
  apply dist_lt_of_sq_lt
  unfold ptA ptB
  rw [dist_pt_sq, dist_pt_sq]
  have h1 : Real.cos (-β (m + 1) - α (j + 1)) = Real.cos (α (j + 1) + β (m + 1)) := by
    rw [show -β (m + 1) - α (j + 1) = -(α (j + 1) + β (m + 1)) by ring, Real.cos_neg]
  rw [h1]
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (α (j + 1) + β (m + 1)) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [α_pos (j + 1), β_pos (m + 1)],
        by linarith [α_le_eighth (j + 1), β_le_32 (m + 1), Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [α_le_eighth (j + 1), β_le_32 (m + 1), Real.pi_gt_three])
  have hcos_le : Real.cos (-β j - -β (m + 1)) ≤ 1 := Real.cos_le_one _
  have hRj1 : R (j + 1) = 10 * R j := R_succ j
  have hRm1 : 100 * R j ≤ R (m + 1) := by
    have hle : j + 2 ≤ m + 1 := by omega
    have hmono : R (j + 2) ≤ R (m + 1) := R_mono hle
    rw [R_succ (j + 1), R_succ j] at hmono
    linarith
  have hRj_pos : 0 < R j := R_pos j
  have hRm1_pos : 0 < R (m + 1) := R_pos (m + 1)
  have hRj1_pos : 0 < R (j + 1) := R_pos (j + 1)
  have hterm1 : 2 * R (m + 1) * R (j + 1) * (1 / 2) ≤
      2 * R (m + 1) * R (j + 1) * Real.cos (α (j + 1) + β (m + 1)) :=
    mul_le_mul_of_nonneg_left hcos_ge (by positivity)
  have hterm2 : 2 * R j * R (m + 1) * Real.cos (-β j - -β (m + 1)) ≤
      2 * R j * R (m + 1) * 1 :=
    mul_le_mul_of_nonneg_left hcos_le (by positivity)
  nlinarith

private lemma dist_bridge (m : ℕ) :
    dist (ptA m) (ptB 0) < dist (ptB (m + 1)) (ptA m) := by
  have h_upper : dist (ptA m) (ptB 0) ≤ 2 * R m := by
    calc
      dist (ptA m) (ptB 0) ≤ dist (ptA m) 0 + dist 0 (ptB 0) := dist_triangle _ _ _
      _ = ‖ptA m‖ + ‖ptB 0‖ := by rw [dist_zero_right, dist_zero_left]
      _ = R m + R 0 := by
        unfold ptA ptB
        rw [norm_pt (le_of_lt (R_pos m)), norm_pt (le_of_lt (R_pos 0))]
      _ ≤ R m + R m := by linarith [R_mono (Nat.zero_le m)]
      _ = 2 * R m := by ring
  have h_lower : 9 * R m ≤ dist (ptB (m + 1)) (ptA m) := by
    have h1 : ‖ptB (m + 1)‖ = R (m + 1) := norm_pt (le_of_lt (R_pos (m + 1))) _
    have h2 : ‖ptA m‖ = R m := norm_pt (le_of_lt (R_pos m)) _
    have hnorm : ‖ptB (m + 1)‖ - ‖ptA m‖ ≤ ‖ptB (m + 1) - ptA m‖ := norm_sub_norm_le _ _
    rw [← dist_eq_norm, h1, h2, R_succ m] at hnorm
    linarith
  linarith [R_pos m]

private lemma dist_last_pos : 0 < dist (ptB 1) (ptA 0) := by
  have h := dist_bridge 0
  linarith [dist_nonneg (x := ptA 0) (y := ptB 0)]

/-! #### Point indexing and injectivity -/

private noncomputable def allPts (i : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if i % 2 = 0 then ptB (i / 2) else ptA (i / 2)

private lemma allPts_even (m : ℕ) : allPts (2 * m) = ptB m := by
  unfold allPts
  have h1 : (2 * m) % 2 = 0 := by omega
  have h2 : (2 * m) / 2 = m := by omega
  simp [h1, h2]

private lemma allPts_odd (m : ℕ) : allPts (2 * m + 1) = ptA m := by
  unfold allPts
  have h2 : (2 * m + 1) / 2 = m := by omega
  simp [h2]

private lemma norm_allPts (i : ℕ) : ‖allPts i‖ = R (i / 2) := by
  unfold allPts
  split_ifs
  · exact norm_pt (le_of_lt (R_pos _)) _
  · exact norm_pt (le_of_lt (R_pos _)) _

private lemma ptB_ne_ptA (m : ℕ) : ptB m ≠ ptA m := by
  intro heq
  have hcoord : (ptB m) 1 = (ptA m) 1 := congrFun (congrArg WithLp.ofLp heq) 1
  simp only [ptB, ptA, pt, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero,
    Real.sin_neg] at hcoord
  have hsin1 : 0 < Real.sin (α m) :=
    Real.sin_pos_of_pos_of_lt_pi (α_pos m) (by linarith [α_le_eighth m, Real.pi_gt_three])
  have hsin2 : 0 < Real.sin (β m) :=
    Real.sin_pos_of_pos_of_lt_pi (β_pos m) (by linarith [β_le_32 m, Real.pi_gt_three])
  have hpos : 0 < R m * Real.sin (α m) := mul_pos (R_pos m) hsin1
  have hneg : R m * -Real.sin (β m) < 0 := by nlinarith [R_pos m]
  linarith

private lemma allPts_injective : Function.Injective allPts := by
  intro i j hij
  have hdiv : i / 2 = j / 2 := by
    apply R_strictMono.injective
    rw [← norm_allPts i, ← norm_allPts j, hij]
  have hmod : i % 2 = j % 2 := by
    by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
    · omega
    · exfalso
      simp only [allPts, hi, hj, ↓reduceIte, hdiv] at hij
      exact ptB_ne_ptA (j / 2) hij
    · exfalso
      simp only [allPts, hi, hj, ↓reduceIte, hdiv] at hij
      exact ptB_ne_ptA (j / 2) hij.symm
    · omega
  omega

/-! #### Recursive walk list and its properties -/

private noncomputable def levelFrom (m : ℕ) :
    ℕ → List (EuclideanSpace ℝ (Fin 2)) → List (EuclideanSpace ℝ (Fin 2))
  | 0, rest => [ptA (m + 1), ptB m, ptB (m + 1)] ++ rest
  | d + 1, rest =>
      let j := m - (d + 1)
      [ptA (m + 1), ptB j, ptB (m + 1), ptA j] ++ levelFrom m d rest

private noncomputable def walkList : ℕ → List (EuclideanSpace ℝ (Fin 2))
  | 0 => [ptA 0]
  | m + 1 => levelFrom m m (walkList m)

private lemma levelFrom_cons (m d : ℕ) (rest : List (EuclideanSpace ℝ (Fin 2))) :
    ∃ tl, levelFrom m d rest = ptA (m + 1) :: ptB (m - d) :: tl := by
  cases d
  · exact ⟨ptB (m + 1) :: rest, rfl⟩
  · rename_i d
    exact ⟨ptB (m + 1) :: ptA (m - (d + 1)) :: levelFrom m d rest, rfl⟩

private lemma levelFrom_length (m d : ℕ) (rest : List (EuclideanSpace ℝ (Fin 2))) :
    (levelFrom m d rest).length = 4 * d + 3 + rest.length := by
  induction d with
  | zero => simp [levelFrom]; omega
  | succ d ih => simp [levelFrom, ih]; omega

private lemma walkList_length (M : ℕ) : (walkList M).length = 2 * M ^ 2 + M + 1 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [walkList, levelFrom_length, ih]
    ring

private lemma levelFrom_mem {m d : ℕ} {rest : List (EuclideanSpace ℝ (Fin 2))}
    (hrest : ∀ x ∈ rest, ∃ k ≤ m, x = ptB k ∨ x = ptA k) :
    ∀ x ∈ levelFrom m d rest, ∃ k ≤ m + 1, x = ptB k ∨ x = ptA k := by
  induction d with
  | zero =>
    intro x hx
    simp only [levelFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx
    · exact ⟨m + 1, le_rfl, Or.inr rfl⟩
    · exact ⟨m, Nat.le_succ m, Or.inl rfl⟩
    · exact ⟨m + 1, le_rfl, Or.inl rfl⟩
    · rcases hrest x hx with ⟨k, hk, h⟩
      exact ⟨k, Nat.le_trans hk (Nat.le_succ m), h⟩
  | succ d ih =>
    intro x hx
    simp only [levelFrom, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx
    · exact ⟨m + 1, le_rfl, Or.inr rfl⟩
    · exact ⟨m - (d + 1), by omega, Or.inl rfl⟩
    · exact ⟨m + 1, le_rfl, Or.inl rfl⟩
    · exact ⟨m - (d + 1), by omega, Or.inr rfl⟩
    · exact ih x hx

private lemma walkList_mem (M : ℕ) :
    ∀ x ∈ walkList M, ∃ k ≤ M, x = ptB k ∨ x = ptA k := by
  induction M with
  | zero =>
    intro x hx
    simp only [walkList, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact ⟨0, le_rfl, Or.inr rfl⟩
  | succ M ih =>
    exact levelFrom_mem ih

/-! #### Strictly decreasing edge lengths -/

private noncomputable def edgeDists : List (EuclideanSpace ℝ (Fin 2)) → List ℝ
  | [] => []
  | [_] => []
  | x :: y :: xs => dist x y :: edgeDists (y :: xs)

private def GoodDists : List ℝ → Prop
  | [] => True
  | [a] => 0 < a
  | a :: b :: xs => b < a ∧ GoodDists (b :: xs)

private lemma edgeDists_length (l : List (EuclideanSpace ℝ (Fin 2))) :
    (edgeDists l).length = l.length - 1 := by
  match l with
  | [] => rfl
  | [_] => rfl
  | x :: y :: xs =>
    simp only [edgeDists, List.length_cons]
    have ih := edgeDists_length (y :: xs)
    simp only [List.length_cons] at ih
    omega

private lemma edgeDists_getElem (l : List (EuclideanSpace ℝ (Fin 2)))
    (i : ℕ) (hi : i + 1 < l.length) :
    (edgeDists l)[i]'(by rw [edgeDists_length]; omega) =
      dist (l[i]'(by omega)) (l[i + 1]'hi) := by
  match l, i with
  | [], _ => simp at hi
  | [_], _ => simp at hi
  | x :: y :: xs, 0 => rfl
  | x :: y :: xs, i + 1 =>
    simp only [edgeDists, List.getElem_cons_succ]
    exact edgeDists_getElem (y :: xs) i (by simp at hi ⊢; omega)

private lemma GoodDists_getElem_pos {l : List ℝ} (h : GoodDists l)
    (i : ℕ) (hi : i < l.length) : 0 < l[i]'hi := by
  match l, i with
  | [], _ => simp at hi
  | [a], 0 => exact h
  | [a], _ + 1 => simp at hi
  | a :: b :: xs, 0 =>
    have hb : 0 < b := GoodDists_getElem_pos h.2 0 (by simp)
    exact lt_trans hb h.1
  | a :: b :: xs, i + 1 =>
    exact GoodDists_getElem_pos h.2 i (by simp at hi ⊢; omega)

private lemma GoodDists_getElem_succ_lt {l : List ℝ} (h : GoodDists l)
    (i : ℕ) (hi : i + 1 < l.length) :
    l[i + 1]'hi < l[i]'(by omega) := by
  match l, i with
  | [], _ => simp at hi
  | [_], _ => simp at hi
  | a :: b :: xs, 0 => exact h.1
  | a :: b :: xs, i + 1 =>
    exact GoodDists_getElem_succ_lt h.2 i (by simp at hi ⊢; omega)

private lemma GoodDists_getElem_anti {l : List ℝ} (h : GoodDists l)
    {i j : ℕ} (hij : i < j) (hj : j < l.length) :
    l[j]'hj < l[i]'(by omega) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hEq : i = j
    · subst hEq
      exact GoodDists_getElem_succ_lt h i hj
    · exact lt_trans (GoodDists_getElem_succ_lt h j hj) (ih (by omega) (by omega))

private lemma levelFrom_goodDists (m d : ℕ) (hd : d ≤ m)
    (rest : List (EuclideanSpace ℝ (Fin 2)))
    (hrest_good : GoodDists (edgeDists rest))
    (hbase : (rest = [ptA m] ∧ m = 0) ∨
      ∃ tl, rest = ptA m :: ptB 0 :: tl) :
    GoodDists (edgeDists (levelFrom m d rest)) := by
  induction d with
  | zero =>
    rcases hbase with ⟨rfl, rfl⟩ | ⟨tl, rfl⟩
    · simp only [levelFrom, List.cons_append, List.nil_append, edgeDists, GoodDists]
      exact ⟨dist_step1 (le_refl 0), dist_step2 (le_refl 0), dist_last_pos⟩
    · simp only [levelFrom, List.cons_append, List.nil_append, edgeDists, GoodDists]
      exact ⟨dist_step1 (le_refl m), dist_step2 (le_refl m), dist_bridge m, hrest_good⟩
  | succ d ih =>
    have hd' : d ≤ m := by omega
    have hgood_tail := ih hd'
    rcases levelFrom_cons m d rest with ⟨tl, htl⟩
    have hj_lt : m - (d + 1) < m := by omega
    have hj_le : m - (d + 1) ≤ m := le_of_lt hj_lt
    have hj_succ : m - (d + 1) + 1 = m - d := by omega
    simp only [levelFrom, List.cons_append, List.nil_append]
    rw [htl] at hgood_tail ⊢
    simp only [edgeDists, GoodDists] at hgood_tail ⊢
    refine ⟨dist_step1 hj_le, dist_step2 hj_le, dist_step3 hj_le, ?_, hgood_tail⟩
    rw [← hj_succ]
    exact dist_step4 hj_lt

private lemma walkList_goodDists (M : ℕ) : GoodDists (edgeDists (walkList M)) := by
  induction M with
  | zero => simp [walkList, edgeDists, GoodDists]
  | succ M ih =>
    apply levelFrom_goodDists M M (le_refl M) (walkList M) ih
    cases M with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ M' =>
      rcases levelFrom_cons M' M' (walkList M') with ⟨tl, htl⟩
      rw [Nat.sub_self] at htl
      exact Or.inr ⟨tl, htl⟩

private lemma maxWalkLength_lower {n M : ℕ} (hMn : 2 * M + 2 ≤ n) :
    2 * M ^ 2 + M ≤ maxWalkLength n := by
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := (Finset.range n).image allPts
  have hcard : S.card = n := by
    rw [Finset.card_image_of_injective _ allPts_injective, Finset.card_range]
  apply le_maxWalkLength S hcard
  let l := walkList M
  let k := 2 * M ^ 2 + M
  have hlen : l.length = k + 1 := walkList_length M
  have hedlen : (edgeDists l).length = k := by
    rw [edgeDists_length, hlen]
    omega
  have hgood : GoodDists (edgeDists l) := walkList_goodDists M
  refine ⟨fun i : Fin (k + 1) => l[i.1]'(by omega), ?_, ?_, ?_⟩
  · intro i
    have hmem : l[i.1]'(by omega) ∈ l := List.getElem_mem _
    rcases walkList_mem M _ hmem with ⟨j, hj, hEq | hEq⟩
    · change l[i.1]'(by omega) ∈ S
      rw [hEq, ← allPts_even j]
      exact Finset.mem_image.mpr ⟨2 * j, Finset.mem_range.mpr (by omega), rfl⟩
    · change l[i.1]'(by omega) ∈ S
      rw [hEq, ← allPts_odd j]
      exact Finset.mem_image.mpr ⟨2 * j + 1, Finset.mem_range.mpr (by omega), rfl⟩
  · intro i
    have hpos : 0 < dist (l[i.1]'(by omega)) (l[i.1 + 1]'(by omega)) := by
      have heq := edgeDists_getElem l i.1 (by omega)
      rw [← heq]
      exact GoodDists_getElem_pos hgood i.1 (by omega)
    intro heq
    simp only [Fin.val_castSucc, Fin.val_succ] at heq
    rw [heq, dist_self] at hpos
    exact lt_irrefl 0 hpos
  · intro i j hij
    have hi_eq := edgeDists_getElem l i.1 (by omega)
    have hj_eq := edgeDists_getElem l j.1 (by omega)
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [← hi_eq, ← hj_eq]
    exact GoodDists_getElem_anti hgood hij (by omega)

/-! ### Part C: Squeeze limit to 1 -/

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    simp only [Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih
      linarith

private lemma lower_ratio_bound {n : ℕ} (hn : 4 ≤ n) :
    1 - 6 / (n : ℝ) ≤ (maxWalkLength n : ℝ) / (n.choose 2 : ℝ) := by
  let M : ℕ := n / 2 - 1
  have hMn : 2 * M + 2 ≤ n := by omega
  have hM_ge : n ≤ 2 * M + 3 := by omega
  have hwalk : 2 * M ^ 2 + M ≤ maxWalkLength n := maxWalkLength_lower hMn
  have hwalk_real : (2 * (M : ℝ) ^ 2 + (M : ℝ)) ≤ (maxWalkLength n : ℝ) := by
    exact_mod_cast hwalk
  have hch_nat : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hch_real : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h1 : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hch_nat
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
    linarith
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    rw [hch_real]
    nlinarith
  have hM_real : (n : ℝ) - 3 ≤ 2 * (M : ℝ) := by
    have : (n : ℝ) ≤ 2 * (M : ℝ) + 3 := by exact_mod_cast hM_ge
    linarith
  have hM_quad : ((n : ℝ) ^ 2 - 5 * (n : ℝ) + 6) / 2 ≤ 2 * (M : ℝ) ^ 2 + (M : ℝ) := by
    nlinarith
  rw [le_div_iff₀ hch_pos]
  rw [hch_real]
  have hmul : (1 - 6 / (n : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
      ((n : ℝ) ^ 2 - 7 * (n : ℝ) + 6) / 2 := by
    field_simp
    ring
  rw [hmul]
  linarith

private lemma upper_ratio_bound {n : ℕ} (hn : 2 ≤ n) :
    (maxWalkLength n : ℝ) / (n.choose 2 : ℝ) ≤ 1 := by
  have hch_nat : 2 * n.choose 2 = n * (n - 1) := two_mul_choose_two n
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    have hpos_nat : 0 < n.choose 2 := by
      have : 2 ≤ n * (n - 1) := by
        rcases n with _ | _ | k
        · omega
        · omega
        · simp only [Nat.add_sub_cancel]; nlinarith
      omega
    exact_mod_cast hpos_nat
  rw [div_le_one hch_pos]
  exact_mod_cast maxWalkLength_le (by omega)

end OMA_LongestStrictlyDecreasingWalk

theorem OMA.solution :
    type_of% @OMA.S_longest_strictly_decreasing_walk_planar_points.main := by
  have h_lower_lim :
      Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 6 / (n : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (6 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with n hn
    exact OMA_LongestStrictlyDecreasingWalk.lower_ratio_bound hn
  · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact OMA_LongestStrictlyDecreasingWalk.upper_ratio_bound hn
