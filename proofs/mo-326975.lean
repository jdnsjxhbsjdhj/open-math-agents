import OMAStatements.S_mo_326975

open scoped BoundedContinuousFunction
open BoundedContinuousFunction
open OMA.S_mo_326975

namespace OMA.Mo326975

private noncomputable def weight (j : ℕ) : ℝ :=
  Real.sqrt (j + 1) - Real.sqrt j

private theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))

private theorem weight_mul (j : ℕ) :
    weight j * (Real.sqrt (j + 1) + Real.sqrt j) = 1 := by
  unfold weight
  nlinarith [Real.sq_sqrt (show 0 ≤ (j : ℝ) + 1 by positivity),
    Real.sq_sqrt (show 0 ≤ (j : ℝ) by positivity)]

private theorem weight_antitone : Antitone weight := by
  intro i j hij
  have h : Real.sqrt (i + 1) + Real.sqrt i ≤ Real.sqrt (j + 1) + Real.sqrt j :=
    add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hij))
      (Real.sqrt_le_sqrt (by exact_mod_cast hij))
  have hi : 0 < Real.sqrt (i + 1) + Real.sqrt i :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  apply (mul_le_mul_iff_left₀ hi).mp
  calc
    _ ≤ weight j * (Real.sqrt (j + 1) + Real.sqrt j) :=
      mul_le_mul_of_nonneg_left h (weight_nonneg j)
    _ = _ := (weight_mul j).trans (weight_mul i).symm

private theorem sum_weight (d : ℕ) : ∑ j : Fin d, weight j = Real.sqrt d := by
  rw [Fin.sum_univ_eq_sum_range]
  simpa only [weight, ← Nat.cast_succ, Nat.cast_zero, Real.sqrt_zero, sub_zero] using
    Finset.sum_range_sub (fun j : ℕ => Real.sqrt j) d

private theorem fin_le_of_strictMono {n : ℕ} {f : Fin n → ℕ} (hf : StrictMono f)
    (j : Fin n) : j.val ≤ f j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have h := hf (Fin.castSucc_lt_succ (i := j))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

-- Among sets of a given cardinality, the initial segment has the largest weight.
private theorem sum_weight_le {d : ℕ} (s : Finset (Fin d)) :
    ∑ j ∈ s, weight j ≤ Real.sqrt s.card := by
  classical
  let e := s.orderIsoOfFin rfl
  rw [← Finset.sum_attach, ← sum_weight s.card]
  calc
    _ = ∑ j : Fin s.card, weight (e j).1 := by
      exact ((e.toEquiv).sum_comp (fun j : s => weight j.1)).symm
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      weight_antitone (fin_le_of_strictMono (Fin.val_strictMono.comp e.strictMono) j)

private noncomputable def mass (d : ℕ) : ℝ := ∑ j : Fin d, weight j ^ 2

private theorem mass_nonneg (d : ℕ) : 0 ≤ mass d :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem harmonic_le_mass (j : ℕ) :
    1 / ((j : ℝ) + 1) ≤ 4 * weight j ^ 2 := by
  have h := Real.sqrt_le_sqrt (show (j : ℝ) ≤ j + 1 by linarith)
  have h₁ : 1 ≤ weight j * (2 * Real.sqrt (j + 1)) := by
    calc
      1 = weight j * (Real.sqrt (j + 1) + Real.sqrt j) := (weight_mul j).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (weight_nonneg j)
  have h₂ := (sq_le_sq₀ (show (0 : ℝ) ≤ 1 by norm_num) (le_trans zero_le_one h₁)).2 h₁
  apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 1)] at h₂
  nlinarith

private theorem exists_large_mass (A : ℝ) : ∃ d : ℕ, A < mass (d + 1) := by
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (4 * A + 1))
  refine ⟨d, ?_⟩
  have h := hd (d + 1) (Nat.le_succ d)
  have h' : (∑ j ∈ Finset.range (d + 1), 1 / ((j : ℝ) + 1)) ≤ 4 * mass (d + 1) := by
    unfold mass
    rw [Fin.sum_univ_eq_sum_range (fun j => weight j ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => harmonic_le_mass j
  linarith

private noncomputable def decay (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem decay_pos (n : ℕ) : 0 < decay n := by
  unfold decay
  positivity

private theorem decay_le_one (n : ℕ) : decay n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem summable_decay : Summable decay :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem tsum_decay : ∑' n, decay n = 2 := by
  unfold decay
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private abbrev Block (d : ℕ → ℕ) (n : ℕ) := Fin (d n + 1)

private abbrev Index (d : ℕ → ℕ) := Σ n : ℕ, Block d n

section Blocks

variable (d : ℕ → ℕ)

local instance : TopologicalSpace (Index d) := ⊥
local instance : DiscreteTopology (Index d) := ⟨rfl⟩

private abbrev Space := (Index d) →ᵇ ℝ

private noncomputable def scale (n : ℕ) : ℝ :=
  Real.sqrt (decay n / ((d n : ℝ) + 1))

private noncomputable def row (f : Space d) (k : Index d) : ℝ :=
  scale d k.1 * ∑ j : Block d k.1, weight (j + k.2).val * f ⟨k.1, j⟩

private noncomputable def share (f : Space d) (n : ℕ) : ℝ :=
  ((Finset.univ.filter fun j : Block d n => f ⟨n, j⟩ ≠ 0).card : ℝ) / ((d n : ℝ) + 1)

private theorem share_nonneg (f : Space d) (n : ℕ) : 0 ≤ share d f n := by
  unfold share
  positivity

private theorem share_le_one (f : Space d) (n : ℕ) : share d f n ≤ 1 := by
  rw [share, div_le_one (by positivity)]
  have h := Finset.card_le_univ (Finset.univ.filter fun j : Block d n => f ⟨n, j⟩ ≠ 0)
  rw [Fintype.card_fin] at h
  exact_mod_cast h

private theorem sum_rotated_weight_le {n : ℕ} (a : Block d n) (s : Finset (Block d n)) :
    ∑ j ∈ s, weight (j + a).val ≤ Real.sqrt s.card := by
  let e := (Equiv.addRight a).toEmbedding
  have h := sum_weight_le (s.map e)
  rw [Finset.sum_map, Finset.card_map] at h
  exact h

private theorem row_le (f : Space d) (k : Index d) :
    ‖row d f k‖ ≤ ‖f‖ * Real.sqrt (decay k.1 * share d f k.1) := by
  classical
  let s := Finset.univ.filter fun j : Block d k.1 => f ⟨k.1, j⟩ ≠ 0
  have hsum : (∑ j : Block d k.1, weight (j + k.2).val * f ⟨k.1, j⟩) =
      ∑ j ∈ s, weight (j + k.2).val * f ⟨k.1, j⟩ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : f ⟨k.1, j⟩ = 0 <;> simp [h]
  have hscale : 0 ≤ scale d k.1 := Real.sqrt_nonneg _
  rw [row, hsum, norm_mul, Real.norm_of_nonneg hscale]
  calc
    _ ≤ scale d k.1 * (∑ j ∈ s, weight (j + k.2).val * ‖f ⟨k.1, j⟩‖) := by
      apply mul_le_mul_of_nonneg_left _ hscale
      simpa only [norm_mul, Real.norm_of_nonneg (weight_nonneg _)] using
        (norm_sum_le s (fun j => weight (j + k.2).val * f ⟨k.1, j⟩))
    _ ≤ scale d k.1 * (∑ j ∈ s, weight (j + k.2).val * ‖f‖) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_coe_le_norm f _) (weight_nonneg _)) hscale
    _ ≤ scale d k.1 * (Real.sqrt s.card * ‖f‖) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_rotated_weight_le d k.2 s) (norm_nonneg f)) hscale
    _ = _ := by
      rw [← mul_assoc, mul_comm _ ‖f‖, scale, ← Real.sqrt_mul (div_nonneg (decay_pos _).le (by positivity))]
      congr 2
      unfold share
      dsimp [s]
      ring

private theorem row_le_norm (f : Space d) (k : Index d) : ‖row d f k‖ ≤ ‖f‖ := by
  refine (row_le d f k).trans ?_
  have h : Real.sqrt (decay k.1 * share d f k.1) ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt
      (mul_le_one₀ (decay_le_one _) (share_nonneg d f _) (share_le_one d f _))
  simpa using mul_le_mul_of_nonneg_left h (norm_nonneg f)

private noncomputable def operator : Space d →L[ℝ] Space d :=
  LinearMap.mkContinuous
    { toFun := fun f => ofNormedAddCommGroupDiscrete (row d f) ‖f‖ (row_le_norm d f)
      map_add' := by
        intro f g
        ext k
        change row d (f + g) k = row d f k + row d g k
        simp only [row, BoundedContinuousFunction.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a f
        ext k
        change row d (a • f) k = a * row d f k
        simp only [row, BoundedContinuousFunction.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring } 1 (by
          intro f
          simpa only [one_mul] using
            (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (row_le_norm d f))

private theorem operator_apply (f : Space d) (k : Index d) : operator d f k = row d f k := rfl

set_option maxHeartbeats 1000000 in
private theorem sq_norm_operator_le (f : Space d) (M : ℝ) (hM : ‖f‖ ≤ M) :
    ‖operator d f‖ ^ 2 ≤ ∑' n, decay n * share d f n * M ^ 2 := by
  let a := fun n => decay n * share d f n * M ^ 2
  have ha (n : ℕ) : 0 ≤ a n :=
    mul_nonneg (mul_nonneg (decay_pos n).le (share_nonneg d f n)) (sq_nonneg _)
  have hs : Summable a := by
    refine (summable_decay.mul_right (M ^ 2)).of_nonneg_of_le ha fun n => ?_
    dsimp [a]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (decay_pos n).le (share_le_one d f n)) (sq_nonneg _)
  have ht : 0 ≤ ∑' n, a n := tsum_nonneg ha
  apply (Real.le_sqrt (norm_nonneg _) ht).1
  apply (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).2
  intro k
  apply (Real.le_sqrt (norm_nonneg _) ht).2
  rw [operator_apply]
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg f) (Real.sqrt_nonneg _))).2
    (row_le d f k)
  rw [mul_pow, Real.sq_sqrt (mul_nonneg (decay_pos _).le (share_nonneg d f _)), mul_comm] at h
  refine h.trans ((mul_le_mul_of_nonneg_left ?_ ?_).trans
    (hs.le_tsum k.1 (fun n _ => ha n)))
  · exact (sq_le_sq₀ (norm_nonneg f) ((norm_nonneg f).trans hM)).2 hM
  · exact mul_nonneg (decay_pos _).le (share_nonneg d f _)

private theorem sum_share_le {m : ℕ} (x : Fin m → Space d)
    (hx : ∀ i j, i ≠ j → |x i| ⊓ |x j| = 0) (n : ℕ) :
    ∑ i, share d (x i) n ≤ 1 := by
  classical
  let s := fun i : Fin m => Finset.univ.filter fun j : Block d n => x i ⟨n, j⟩ ≠ 0
  have hdis : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint s := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro k hi hj
    have hab := congrArg (fun f : Space d => f ⟨n, k⟩) (hx i j hij)
    change min |x i ⟨n, k⟩| |x j ⟨n, k⟩| = 0 at hab
    rcases min_choice |x i ⟨n, k⟩| |x j ⟨n, k⟩| with h | h
    · exact (Finset.mem_filter.mp hi).2 (abs_eq_zero.mp (h.symm.trans hab))
    · exact (Finset.mem_filter.mp hj).2 (abs_eq_zero.mp (h.symm.trans hab))
  have h := Finset.card_le_univ (Finset.univ.biUnion s)
  rw [Finset.card_biUnion hdis, Fintype.card_fin] at h
  change (∑ i, ((s i).card : ℝ) / ((d n : ℝ) + 1)) ≤ 1
  rw [← Finset.sum_div, div_le_one (by positivity)]
  exact_mod_cast h

private abbrev DualBall := {φ : Space d →L[ℝ] ℝ // ‖φ‖ ≤ 1}

private noncomputable def zeroDual : DualBall d :=
  ⟨0, (norm_zero (E := Space d →L[ℝ] ℝ)).le.trans zero_le_one⟩

private instance : Nonempty (DualBall d) := ⟨zeroDual d⟩

private noncomputable def weakTwo {m : ℕ} (x : Fin m → Space d) : ℝ :=
  ⨆ φ : DualBall d, Real.sqrt (∑ i, (φ.1 (x i)) ^ 2)

private theorem dual_square_bound (φ : DualBall d) (f : Space d) :
    (φ.1 f) ^ 2 ≤ ‖f‖ ^ 2 := by
  have h : ‖φ.1 f‖ ≤ ‖f‖ :=
    (φ.1.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) φ.2)
  have hs : ‖φ.1 f‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg (φ.1 f)) (norm_nonneg f)).2 h
  rwa [Real.norm_eq_abs, sq_abs] at hs

private theorem weakTwo_bdd {m : ℕ} (x : Fin m → Space d) :
    BddAbove (Set.range fun φ : DualBall d => Real.sqrt (∑ j, (φ.1 (x j)) ^ 2)) := by
  refine ⟨Real.sqrt (∑ j, ‖x j‖ ^ 2), ?_⟩
  rintro _ ⟨φ, rfl⟩
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => dual_square_bound d φ (x j))

private theorem weakTwo_nonneg {m : ℕ} (x : Fin m → Space d) : 0 ≤ weakTwo d x :=
  (Real.sqrt_nonneg _).trans (le_ciSup (weakTwo_bdd d x) (zeroDual d))

private noncomputable def evalDual (k : Index d) : DualBall d := by
  let ev : Space d →L[ℝ] ℝ := evalCLM ℝ k
  refine ⟨ev, ev.opNorm_le_bound zero_le_one fun f => ?_⟩
  change ‖f k‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact norm_coe_le_norm f k

private theorem norm_le_weakTwo {m : ℕ} (x : Fin m → Space d) (i : Fin m) :
    ‖x i‖ ≤ weakTwo d x := by
  apply (BoundedContinuousFunction.norm_le (weakTwo_nonneg d x)).2
  intro k
  let a (j : Fin m) : ℝ := x j k
  have hs : 0 ≤ ∑ j, a j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsingle : a i ^ 2 ≤ ∑ j, a j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  have h : ‖a i‖ ≤ Real.sqrt (∑ j, a j ^ 2) := by
    apply (Real.le_sqrt (norm_nonneg (a i)) hs).2
    rwa [Real.norm_eq_abs, sq_abs]
  exact h.trans (le_ciSup (weakTwo_bdd d x) (evalDual d k))

private theorem rpow_two (a : ℝ) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
  exact_mod_cast Real.rpow_natCast a 2

set_option maxHeartbeats 1000000 in
private theorem disjoint_operator : DisjointSumming 2 (operator d) := by
  refine ⟨2, fun m x hx => ?_⟩
  simp only [rpow_two, ← Real.sqrt_eq_rpow, sq_abs]
  change Real.sqrt (∑ i, ‖operator d (x i)‖ ^ 2) ≤ 2 * weakTwo d x
  let M := weakTwo d x
  let a (i : Fin m) (n : ℕ) := decay n * share d (x i) n * M ^ 2
  have ha (i : Fin m) (n : ℕ) : 0 ≤ a i n :=
    mul_nonneg (mul_nonneg (decay_pos n).le (share_nonneg d _ n)) (sq_nonneg _)
  have hs (i : Fin m) : Summable (a i) := by
    refine (summable_decay.mul_right (M ^ 2)).of_nonneg_of_le (ha i) fun n => ?_
    dsimp [a]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (decay_pos n).le (share_le_one d _ n)) (sq_nonneg _)
  apply (Real.sqrt_le_iff).2
  refine ⟨mul_nonneg (by norm_num) (weakTwo_nonneg d x), ?_⟩
  change (∑ i, ‖operator d (x i)‖ ^ 2) ≤ (2 * M) ^ 2
  calc
    _ ≤ ∑ i, ∑' n, a i n := Finset.sum_le_sum fun i _ =>
      sq_norm_operator_le d (x i) M (norm_le_weakTwo d x i)
    _ = ∑' n, ∑ i, a i n := (Summable.tsum_finsetSum (fun i _ => hs i)).symm
    _ ≤ ∑' n, decay n * M ^ 2 := by
      have h (n : ℕ) : (∑ i, a i n) ≤ decay n * M ^ 2 := by
        dsimp [a]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (decay_pos n).le (sum_share_le d x hx n)) (sq_nonneg _)
      have hg := summable_decay.mul_right (M ^ 2)
      exact (hg.of_nonneg_of_le (fun n => Finset.sum_nonneg fun i _ => ha i n) h).tsum_mono hg h
    _ = 2 * M ^ 2 := by rw [tsum_mul_right, tsum_decay]
    _ ≤ _ := by nlinarith [sq_nonneg M]

private theorem weight_le_one (j : ℕ) : weight j ≤ 1 := by
  simpa [weight] using weight_antitone (Nat.zero_le j)

-- The test vectors are all cyclic shifts of the weight vector in one block.
private noncomputable def sample (n : ℕ) (i : Block d n) : Space d :=
  ofNormedAddCommGroupDiscrete
    (fun k : Index d => if h : k.1 = n then
      weight (Fin.cast (congrArg (fun t => d t + 1) h) k.2 + i).val else 0)
    1 (by
      intro k
      split
      · rw [Real.norm_of_nonneg (weight_nonneg _)]
        exact weight_le_one _
      · simp)

private theorem sample_apply_same (n : ℕ) (i j : Block d n) :
    sample d n i ⟨n, j⟩ = weight (j + i).val := by
  change (if h : n = n then
    weight (Fin.cast (congrArg (fun t => d t + 1) h) j + i).val else 0) = _
  simp

private theorem sample_apply_ne (n : ℕ) (i : Block d n) (k : Index d) (hk : k.1 ≠ n) :
    sample d n i k = 0 := by
  change (if h : k.1 = n then
    weight (Fin.cast (congrArg (fun t => d t + 1) h) k.2 + i).val else 0) = _
  exact dif_neg hk

private theorem sample_nonneg (n : ℕ) (i : Block d n) : 0 ≤ sample d n i := by
  intro k
  change 0 ≤ sample d n i k
  obtain ⟨b, j⟩ := k
  by_cases h : b = n
  · subst b
    rw [sample_apply_same]
    exact weight_nonneg _
  · rw [sample_apply_ne d n i ⟨b, j⟩ h]

private theorem rotated_mass (n : ℕ) (j : Block d n) :
    (∑ i : Block d n, weight (i + j).val ^ 2) = mass (d n + 1) :=
  Equiv.sum_comp (Equiv.addRight j) (fun i : Block d n => weight i.val ^ 2)

private theorem sample_coord_bound (n : ℕ) (k : Index d) :
    ∑ i : Block d n, sample d n i k ^ 2 ≤ mass (d n + 1) := by
  obtain ⟨b, j⟩ := k
  by_cases h : b = n
  · subst b
    simp_rw [sample_apply_same, add_comm j]
    exact (rotated_mass d n j).le
  · simp_rw [sample_apply_ne d n _ ⟨b, j⟩ h, zero_pow (by decide : (2 : ℕ) ≠ 0),
      Finset.sum_const_zero]
    exact mass_nonneg _

set_option maxHeartbeats 1000000 in
private theorem weakTwo_sample_le (n : ℕ) :
    weakTwo d (sample d n) ≤ Real.sqrt (mass (d n + 1)) := by
  apply ciSup_le
  intro φ
  let S := ∑ i : Block d n, (φ.1 (sample d n i)) ^ 2
  let H := mass (d n + 1)
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply Real.sqrt_le_sqrt
  change S ≤ H
  let f : Space d := ∑ i : Block d n, φ.1 (sample d n i) • sample d n i
  have hf : φ.1 f = S := by
    simp only [f, S, map_sum, map_smul, smul_eq_mul, pow_two]
  have hfn : ‖f‖ ≤ Real.sqrt (S * H) := by
    apply (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).2
    intro k
    apply (Real.le_sqrt (norm_nonneg _) (mul_nonneg hS (mass_nonneg _))).2
    rw [Real.norm_eq_abs, sq_abs]
    simp only [f, BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (sample_coord_bound d n k) hS)
  have hnorm := (φ.1.le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg f) φ.2)
  rw [Real.norm_eq_abs, hf, abs_of_nonneg hS] at hnorm
  have hsq := (Real.le_sqrt hS (mul_nonneg hS (mass_nonneg _))).1 (hnorm.trans hfn)
  by_contra! h
  have hpos : 0 < S := (mass_nonneg _).trans_lt h
  exact (not_lt_of_ge hsq) (by simpa only [pow_two] using (mul_lt_mul_of_pos_left h hpos))

private theorem sample_norm_lower (n : ℕ) (i : Block d n) :
    scale d n * mass (d n + 1) ≤ ‖operator d (sample d n i)‖ := by
  have h := (operator d (sample d n i)).norm_coe_le_norm ⟨n, i⟩
  rw [operator_apply, Real.norm_eq_abs] at h
  refine le_trans ?_ ((le_abs_self _).trans h)
  simp only [row, sample_apply_same, ← pow_two, rotated_mass, le_refl]

private theorem sample_sum_lower (n : ℕ) :
    decay n * mass (d n + 1) ^ 2 ≤ ∑ i : Block d n, ‖operator d (sample d n i)‖ ^ 2 := by
  calc
    _ = ∑ _ : Block d n, (scale d n * mass (d n + 1)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one, mul_pow, scale]
      rw [Real.sq_sqrt (div_nonneg (decay_pos _).le (by positivity))]
      field_simp
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mass_nonneg _)) (norm_nonneg _)).2
        (sample_norm_lower d n i)

set_option maxHeartbeats 1000000 in
private theorem not_positive_operator
    (hd : ∀ n : ℕ, ((n : ℝ) + 1) / decay n < mass (d n + 1)) :
    ¬ PositiveSumming 2 (operator d) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|C| ^ 2)
  let H := mass (d n + 1)
  have hH : 0 < H :=
    (div_pos (by positivity) (decay_pos n)).trans (hd n)
  have h := hC (d n + 1) (sample d n) (sample_nonneg d n)
  simp only [rpow_two, ← Real.sqrt_eq_rpow, sq_abs] at h
  change Real.sqrt (∑ i : Block d n, ‖operator d (sample d n i)‖ ^ 2) ≤
    C * weakTwo d (sample d n) at h
  have h' := h.trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
    (weakTwo_nonneg d _)).trans (mul_le_mul_of_nonneg_left (weakTwo_sample_le d n) (abs_nonneg C)))
  have hs := (Real.sqrt_le_iff.mp h').2
  rw [mul_pow, Real.sq_sqrt hH.le] at hs
  have hbound := (sample_sum_lower d n).trans hs
  have hstrict : ((n : ℝ) + 1) < decay n * H := by
    simpa only [mul_comm] using (div_lt_iff₀ (decay_pos n)).1 (hd n)
  have hratio : decay n * H ≤ |C| ^ 2 := by
    apply (mul_le_mul_iff_left₀ hH).mp
    calc
      _ = decay n * H ^ 2 := by ring
      _ ≤ |C| ^ 2 * H := hbound
  linarith

local instance : IsOrderedModule ℝ (Space d) where
  smul_le_smul_of_nonneg_left := by
    intro a ha f g h k
    exact mul_le_mul_of_nonneg_left (h k) ha
  smul_le_smul_of_nonneg_right := by
    intro f hf a b h k
    exact mul_le_mul_of_nonneg_right h (hf k)

private theorem block_counterexample
    (hd : ∀ n : ℕ, ((n : ℝ) + 1) / decay n < mass (d n + 1))
    (h : type_of% @OMA.S_mo_326975.main) : False := by
  have hiff := h 2 (by norm_num) (Space d) (Space d) (operator d)
  exact not_positive_operator d hd (hiff.mpr (disjoint_operator d))

end Blocks

end OMA.Mo326975

open OMA.Mo326975 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326975.main) := by
  intro h
  choose d hd using fun n : ℕ => exists_large_mass (((n : ℝ) + 1) / decay n)
  exact block_counterexample d hd h
