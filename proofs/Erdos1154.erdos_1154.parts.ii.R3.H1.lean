import OMAReductions.R_Erdos1154_erdos_1154_parts_ii_R3

/-!
Proof of `OMA.R_Erdos1154_erdos_1154_parts_ii_R3.H1`:
for every `a ∈ (0, 1)`, there exists a `G_δ` subset `D ⊆ ℝ` with Hausdorff dimension at most `a`
such that for every countable family of nonconstant rational functions `f_n = p_n / q_n`,
the simultaneous preimage `{x : ℝ | ∀ n, f_n(x) ∈ D}` has Hausdorff dimension at least `a`.

Construction and proof outline:
1. Define `D = ⋂_N ⋃_{j ≥ N} ⋃_{k : ℤ} Ioo (k / 2^j - (2^j)^(-1/a), k / 2^j + (2^j)^(-1/a))`.
   `D` is a countable intersection of open sets, hence `G_δ`.
2. For every `M : ℕ` and `d > a`, covering `D ∩ [-M, M]` by the `j ≥ N` intervals gives a
   geometric series of `d`-dimensional sums bounded uniformly by a finite real constant, so
   `μH[d] (D ∩ [-M, M]) ≠ ∞` via `hausdorffMeasure_le_liminf_tsum`, hence `dimH D ≤ a`.
3. For any countable family of nonconstant rational functions `f_n = p_n / q_n` and any `s ∈ (0, a)`:
   each `f_n` has finitely many poles and critical points (`p_n' q_n - p_n q_n' ≠ 0`), so on
   avoiding subintervals it is bi-Lipschitz. Using `Nat.unpair` to visit every pair `(n, N)`,
   we recursively construct a uniform Cantor tree `𝒞_m` of `cnt m` disjoint compact intervals of
   length `L m` and pairwise separation `G m > L m` whose intersection `K` lies in
   `{x | ∀ n, f_n(x) ∈ D}` and satisfies a uniform mass-distribution bound for finite counting
   weights `w_M(S) ≤ C_star * (diam S)^s`. Compactness of `K` yields `0 < μH[s] K`, hence
   `s ≤ dimH K ≤ dimH {x | ∀ n, f_n(x) ∈ D}`. Taking the supremum over `s < a` completes the proof.
-/

namespace OMA.Proof_Erdos1154_R3_H1

open Set Filter MeasureTheory Metric Polynomial TopologicalSpace
open scoped ENNReal NNReal Topology Classical

/- ### Part 1: The limsup G_δ set `D` and its upper Hausdorff dimension bound -/

private noncomputable def rad (aR : ℝ) (j : ℕ) : ℝ :=
  ((2 : ℝ) ^ j) ^ (-aR⁻¹)

private def openLayer (aR : ℝ) (j : ℕ) : Set ℝ :=
  ⋃ k : ℤ, Ioo ((k : ℝ) / (2 : ℝ) ^ j - rad aR j) ((k : ℝ) / (2 : ℝ) ^ j + rad aR j)

private def tailLayer (aR : ℝ) (N : ℕ) : Set ℝ :=
  ⋃ (j : ℕ) (_ : N ≤ j), openLayer aR j

private def targetSet (aR : ℝ) : Set ℝ :=
  ⋂ N : ℕ, tailLayer aR N

private lemma rad_pos (aR : ℝ) (j : ℕ) : 0 < rad aR j := by
  unfold rad
  positivity

private lemma rad_le_one (aR : ℝ) (ha0 : 0 < aR) (j : ℕ) : rad aR j ≤ 1 := by
  unfold rad
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hneg : -aR⁻¹ ≤ 0 := by
    have : 0 < aR⁻¹ := inv_pos.mpr ha0
    linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 hneg

private lemma rad_eq_pow (aR : ℝ) (j : ℕ) :
    rad aR j = ((2 : ℝ) ^ (-aR⁻¹)) ^ j := by
  unfold rad
  rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]

private lemma rad_anti (aR : ℝ) (ha0 : 0 < aR) {i j : ℕ} (hij : i ≤ j) :
    rad aR j ≤ rad aR i := by
  rw [rad_eq_pow, rad_eq_pow]
  have hbase_pos : 0 ≤ (2 : ℝ) ^ (-aR⁻¹) := by positivity
  have hbase_le : (2 : ℝ) ^ (-aR⁻¹) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by have := inv_pos.mpr ha0; linarith)
  exact pow_le_pow_of_le_one hbase_pos hbase_le hij

private lemma tendsto_rad_zero (aR : ℝ) (ha0 : 0 < aR) :
    Tendsto (fun j : ℕ => rad aR j) atTop (𝓝 0) := by
  have hlt : (2 : ℝ) ^ (-aR⁻¹) < 1 := by
    have hneg : -aR⁻¹ < 0 := by have := inv_pos.mpr ha0; linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
  have hnn : 0 ≤ (2 : ℝ) ^ (-aR⁻¹) := by positivity
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
  simpa only [← rad_eq_pow] using h

private lemma isGδ_targetSet (aR : ℝ) : IsGδ (targetSet aR) := by
  refine IsGδ.iInter_of_isOpen fun N => ?_
  refine isOpen_iUnion fun j => isOpen_iUnion fun _ => ?_
  exact isOpen_iUnion fun k => isOpen_Ioo

private lemma ediam_Ioo_le (u v : ℝ) :
    ediam (Ioo u v) ≤ ENNReal.ofReal (v - u) := by
  refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma dimH_targetSet_inter_Icc_le (aR : ℝ) (ha0 : 0 < aR) (M : ℕ) :
    dimH (targetSet aR ∩ Icc (-(M : ℝ)) (M : ℝ)) ≤ ENNReal.ofReal aR := by
  refine dimH_le fun d hd => ?_
  by_contra hgt
  have hlt_real : aR < (d : ℝ) := by
    have h1 : ENNReal.ofReal aR < (d : ℝ≥0∞) := lt_of_not_ge hgt
    have h2 := ENNReal.toReal_strict_mono ENNReal.coe_ne_top h1
    rw [ENNReal.toReal_ofReal (le_of_lt ha0), ENNReal.coe_toReal] at h2
    exact h2
  have hd_pos : 0 < (d : ℝ) := lt_trans ha0 hlt_real
  let Bnd (j : ℕ) : ℕ := (M + 1) * 2 ^ j + 1
  let ι : ℕ → Type := fun N => Σ m : ℕ, Fin (2 * Bnd (N + m) + 1)
  have : ∀ N, Countable (ι N) := fun N => inferInstance
  let cov (N : ℕ) (idx : ι N) : Set ℝ :=
    let j := N + idx.1
    let k : ℤ := (idx.2.1 : ℤ) - (Bnd j : ℤ)
    Ioo ((k : ℝ) / (2 : ℝ) ^ j - rad aR j) ((k : ℝ) / (2 : ℝ) ^ j + rad aR j)
  let rSeq (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2 * rad aR N)
  have hr_tend : Tendsto rSeq atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => 2 * rad aR N) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rad_zero aR ha0).const_mul 2
    simpa only [Function.comp_def, rSeq, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h1
  have hdiam : ∀ N, ∀ idx : ι N, ediam (cov N idx) ≤ rSeq N := by
    intro N ⟨m, t⟩
    dsimp only [cov, rSeq]
    have hle1 := ediam_Ioo_le
      ((((t.1 : ℤ) - (Bnd (N + m) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (N + m) - rad aR (N + m))
      ((((t.1 : ℤ) - (Bnd (N + m) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (N + m) + rad aR (N + m))
    have hsub : ((((t.1 : ℤ) - (Bnd (N + m) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (N + m) + rad aR (N + m)) -
        ((((t.1 : ℤ) - (Bnd (N + m) : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ (N + m) - rad aR (N + m)) =
        2 * rad aR (N + m) := by ring
    rw [hsub] at hle1
    have hrad_le : rad aR (N + m) ≤ rad aR N := rad_anti aR ha0 (Nat.le_add_right N m)
    exact hle1.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hcov : ∀ N, targetSet aR ∩ Icc (-(M : ℝ)) (M : ℝ) ⊆ ⋃ idx : ι N, cov N idx := by
    intro N x hx
    have hxV : x ∈ tailLayer aR N := mem_iInter.mp hx.1 N
    rcases mem_iUnion.mp hxV with ⟨j, hj⟩
    rcases mem_iUnion.mp hj with ⟨hNj, hjU⟩
    rcases mem_iUnion.mp hjU with ⟨k, hk⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hrad1 : rad aR j ≤ 1 := rad_le_one aR ha0 j
    have hk_abs : |(k : ℝ)| ≤ ((Bnd j : ℕ) : ℝ) := by
      have h3 : |(k : ℝ) / (2 : ℝ) ^ j| ≤ (M : ℝ) + 1 := by
        rw [abs_le]; constructor <;> linarith [hk.1, hk.2, hx.2.1, hx.2.2, hrad1]
      rw [abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos] at h3
      have hB : ((Bnd j : ℕ) : ℝ) = ((M : ℝ) + 1) * (2 : ℝ) ^ j + 1 := by
        dsimp only [Bnd]; push_cast; ring
      linarith
    have hk_int : -(Bnd j : ℤ) ≤ k ∧ k ≤ (Bnd j : ℤ) := by
      have h1 : (-(Bnd j : ℤ) : ℝ) ≤ (k : ℝ) ∧ (k : ℝ) ≤ ((Bnd j : ℤ) : ℝ) := by
        simpa [abs_le] using hk_abs
      exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    have ht_lt : (k + (Bnd j : ℤ)).toNat < 2 * Bnd j + 1 := by omega
    refine mem_iUnion.mpr ⟨⟨j - N, ⟨(k + (Bnd j : ℤ)).toNat, ?_⟩⟩, ?_⟩
    · have hj_eq : N + (j - N) = j := by omega
      rw [hj_eq]; exact ht_lt
    · dsimp only [cov]
      have hj_eq : N + (j - N) = j := by omega
      have hk_eq : (((k + (Bnd j : ℤ)).toNat : ℤ) - (Bnd (N + (j - N)) : ℤ)) = k := by
        rw [hj_eq]; omega
      rw [hk_eq, hj_eq]
      exact hk
  have hμ := Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) (targetSet aR ∩ Icc (-(M : ℝ)) (M : ℝ))
    rSeq hr_tend cov (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  set q : ℝ := (2 : ℝ) ^ (1 - (d : ℝ) / aR)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    have hexp : 1 - (d : ℝ) / aR < 0 := by
      have : 1 < (d : ℝ) / aR := (one_lt_div ha0).mpr hlt_real
      linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
  set C0 : ℝ := (2 * (M : ℝ) + 5) * (2 : ℝ) ^ (d : ℝ)
  have hsum_le : ∀ N : ℕ, ∑' idx : ι N, ediam (cov N idx) ^ (d : ℝ) ≤
      ENNReal.ofReal (C0 / (1 - q)) := by
    intro N
    have hsplit : ∑' idx : ι N, ediam (cov N idx) ^ (d : ℝ) =
        ∑' m : ℕ, ∑ t : Fin (2 * Bnd (N + m) + 1), ediam (cov N ⟨m, t⟩) ^ (d : ℝ) := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun m => tsum_fintype _
    rw [hsplit]
    have hper_m : ∀ m : ℕ,
        ∑ t : Fin (2 * Bnd (N + m) + 1), ediam (cov N ⟨m, t⟩) ^ (d : ℝ) ≤
          ENNReal.ofReal (C0 * q ^ (N + m)) := by
      intro m
      set j := N + m
      have hterm : ∀ t : Fin (2 * Bnd j + 1),
          ediam (cov N ⟨m, t⟩) ^ (d : ℝ) ≤ ENNReal.ofReal ((2 * rad aR j) ^ (d : ℝ)) := by
        intro t
        have hd1 : ediam (cov N ⟨m, t⟩) ≤ ENNReal.ofReal (2 * rad aR j) := by
          dsimp only [cov]
          have h1 := ediam_Ioo_le
            ((((t.1 : ℤ) - (Bnd j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ j - rad aR j)
            ((((t.1 : ℤ) - (Bnd j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ j + rad aR j)
          have hsub : ((((t.1 : ℤ) - (Bnd j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ j + rad aR j) -
              ((((t.1 : ℤ) - (Bnd j : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ j - rad aR j) = 2 * rad aR j := by ring
          rwa [hsub] at h1
        calc ediam (cov N ⟨m, t⟩) ^ (d : ℝ)
            ≤ ENNReal.ofReal (2 * rad aR j) ^ (d : ℝ) :=
              ENNReal.rpow_le_rpow hd1 (le_of_lt hd_pos)
          _ = ENNReal.ofReal ((2 * rad aR j) ^ (d : ℝ)) :=
              ENNReal.ofReal_rpow_of_pos (mul_pos two_pos (rad_pos aR j))
      calc ∑ t : Fin (2 * Bnd j + 1), ediam (cov N ⟨m, t⟩) ^ (d : ℝ)
          ≤ ∑ _t : Fin (2 * Bnd j + 1), ENNReal.ofReal ((2 * rad aR j) ^ (d : ℝ)) :=
            Finset.sum_le_sum fun t _ => hterm t
        _ = ((2 * Bnd j + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 * rad aR j) ^ (d : ℝ)) := by simp
        _ = ENNReal.ofReal (((2 * Bnd j + 1 : ℕ) : ℝ) * (2 * rad aR j) ^ (d : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal (C0 * q ^ j) := by
            apply ENNReal.ofReal_le_ofReal
            have hcard_le : ((2 * Bnd j + 1 : ℕ) : ℝ) ≤ (2 * (M : ℝ) + 5) * (2 : ℝ) ^ j := by
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              dsimp only [Bnd]
              push_cast
              nlinarith
            have hpow_eq : (2 : ℝ) ^ j * (2 * rad aR j) ^ (d : ℝ) = (2 : ℝ) ^ (d : ℝ) * q ^ j := by
              rw [Real.mul_rpow (by norm_num) (le_of_lt (rad_pos aR j))]
              unfold rad
              rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)]
              have h2j : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
              have hmul : (2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-aR⁻¹ * (d : ℝ)) = q ^ j := by
                rw [h2j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                dsimp only [q]
                rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - (d : ℝ) / aR)) j,
                  ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                congr 1
                field_simp [ne_of_gt ha0]
                ring
              calc (2 : ℝ) ^ j * ((2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ j) ^ (-aR⁻¹ * (d : ℝ)))
                  = (2 : ℝ) ^ (d : ℝ) * ((2 : ℝ) ^ j * ((2 : ℝ) ^ j) ^ (-aR⁻¹ * (d : ℝ))) := by ring
                _ = (2 : ℝ) ^ (d : ℝ) * q ^ j := by rw [hmul]
            calc ((2 * Bnd j + 1 : ℕ) : ℝ) * (2 * rad aR j) ^ (d : ℝ)
                ≤ ((2 * (M : ℝ) + 5) * (2 : ℝ) ^ j) * (2 * rad aR j) ^ (d : ℝ) :=
                  mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg (by linarith [rad_pos aR j]) _)
              _ = (2 * (M : ℝ) + 5) * ((2 : ℝ) ^ j * (2 * rad aR j) ^ (d : ℝ)) := by ring
              _ = C0 * q ^ j := by rw [hpow_eq]; dsimp only [C0]; ring
    have hgeom : ∑' m : ℕ, ENNReal.ofReal (C0 * q ^ (N + m)) ≤ ENNReal.ofReal (C0 / (1 - q)) := by
      have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
      have hsumm : Summable (fun m : ℕ => C0 * q ^ (N + m)) := by
        have h1 : Summable (fun m : ℕ => q ^ m) := summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt
        have h2 : (fun m : ℕ => C0 * q ^ (N + m)) = fun m : ℕ => (C0 * q ^ N) * q ^ m := by
          ext m; rw [pow_add]; ring
        rw [h2]
        exact h1.mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm]
      apply ENNReal.ofReal_le_ofReal
      have htsum_eq : ∑' m : ℕ, C0 * q ^ (N + m) = (C0 * q ^ N) * (1 - q)⁻¹ := by
        have h2 : (fun m : ℕ => C0 * q ^ (N + m)) = fun m : ℕ => (C0 * q ^ N) * q ^ m := by
          ext m; rw [pow_add]; ring
        rw [h2, tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hq_pos) hq_lt]
      rw [htsum_eq, div_eq_mul_inv]
      have hqN : q ^ N ≤ 1 := pow_le_one₀ (le_of_lt hq_pos) (le_of_lt hq_lt)
      have hinv_nn : 0 ≤ (1 - q)⁻¹ := inv_nonneg.mpr (by linarith)
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0_nn hqN) hinv_nn
    exact (ENNReal.tsum_le_tsum hper_m).trans hgeom
  have hlim_le : liminf (fun N => ∑' idx : ι N, ediam (cov N idx) ^ (d : ℝ)) atTop ≤
      ENNReal.ofReal (C0 / (1 - q)) :=
    liminf_le_of_frequently_le' (Eventually.of_forall hsum_le).frequently
  have hle_fin : μH[(d : ℝ)] (targetSet aR ∩ Icc (-(M : ℝ)) (M : ℝ)) ≤ ENNReal.ofReal (C0 / (1 - q)) :=
    hμ.trans hlim_le
  rw [hd] at hle_fin
  exact absurd (top_le_iff.mp hle_fin) ENNReal.ofReal_ne_top

private lemma dimH_targetSet_le (aR : ℝ) (ha0 : 0 < aR) :
    dimH (targetSet aR) ≤ ENNReal.ofReal aR := by
  have hunion : targetSet aR = ⋃ M : ℕ, (targetSet aR ∩ Icc (-(M : ℝ)) (M : ℝ)) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, mem_Icc]
    constructor
    · intro hx
      obtain ⟨M, hM⟩ := exists_nat_gt |x|
      refine ⟨M, hx, ?_, ?_⟩
      · have := neg_abs_le x; linarith
      · have := le_abs_self x; linarith
    · rintro ⟨_, hx, _⟩; exact hx
  rw [hunion, dimH_iUnion]
  exact iSup_le fun M => dimH_targetSet_inter_Icc_le aR ha0 M

/- ### Part 2: Elementary calculus & avoiding-subinterval helpers for rational functions -/

private noncomputable def ratFn (p q : ℝ[X]) (x : ℝ) : ℝ :=
  p.eval x / q.eval x

private noncomputable def wronskian (p q : ℝ[X]) : ℝ[X] :=
  Polynomial.derivative p * q - p * Polynomial.derivative q

private noncomputable def badFinset (p q : ℝ[X]) : Finset ℝ :=
  q.roots.toFinset ∪ (wronskian p q).roots.toFinset

private lemma wronskian_ne_zero (p q : ℝ[X]) (hq : q ≠ 0) (hnc : ∀ c : ℝ, p ≠ C c * q) :
    wronskian p q ≠ 0 := by
  intro hW
  set R : ℝ := (insert (0 : ℝ) q.roots.toFinset).max' (Finset.insert_nonempty _ _)
  have hq_ne : ∀ x > R, q.eval x ≠ 0 := by
    intro x hx h0
    have hmem : x ∈ insert (0 : ℝ) q.roots.toFinset := by
      apply Finset.mem_insert_of_mem
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
      exact h0
    have hle : x ≤ R := Finset.le_max' _ _ hmem
    linarith
  have hderiv : ∀ x ∈ Ioi R, HasDerivAt (ratFn p q) 0 x := by
    intro x hx
    have hxq : q.eval x ≠ 0 := hq_ne x hx
    have hd : HasDerivAt (fun t => p.eval t / q.eval t)
        (((Polynomial.derivative p).eval x * q.eval x -
          p.eval x * (Polynomial.derivative q).eval x) / (q.eval x) ^ 2) x :=
      (p.hasDerivAt x).div (q.hasDerivAt x) hxq
    have hnum : (Polynomial.derivative p).eval x * q.eval x -
        p.eval x * (Polynomial.derivative q).eval x = 0 := by
      have h1 := congrArg (Polynomial.eval x) hW
      simpa [wronskian, Polynomial.eval_sub, Polynomial.eval_mul] using h1
    rw [hnum, zero_div] at hd
    exact hd
  set c : ℝ := ratFn p q (R + 1)
  have hconst : ∀ x > R, ratFn p q x = c := by
    intro x hx
    by_cases hxeq : x = R + 1
    · rw [hxeq]
    · rcases lt_or_gt_of_ne hxeq with hlt | hgt
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (ratFn p q) (fun _ => 0) hlt
          (fun t ht => (hderiv t (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => hderiv t (lt_trans hx ht.1))
        have hsub0 : c - ratFn p q x = 0 := by
          have hpos : R + 1 - x ≠ 0 := by linarith
          exact (div_eq_zero_iff.mp hslope.symm).resolve_right hpos
        linarith
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (ratFn p q) (fun _ => 0) hgt
          (fun t ht => (hderiv t (lt_of_lt_of_le (by linarith : R < R + 1) ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => hderiv t (lt_trans (by linarith : R < R + 1) ht.1))
        have hsub0 : ratFn p q x - c = 0 := by
          have hpos : x - (R + 1) ≠ 0 := by linarith
          exact (div_eq_zero_iff.mp hslope.symm).resolve_right hpos
        linarith
  have hzero : ∀ x > R, (p - C c * q).eval x = 0 := by
    intro x hx
    have heq : ratFn p q x = c := hconst x hx
    have hxq : q.eval x ≠ 0 := hq_ne x hx
    have hpx : p.eval x = c * q.eval x := (div_eq_iff hxq).mp heq
    simp [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hpx]
  have hp_sub_zero : p - C c * q = 0 := by
    by_contra hne
    set k : ℕ := (p - C c * q).roots.toFinset.card
    let pts : Finset ℝ := (Finset.range (k + 1)).image (fun m : ℕ => R + 1 + (m : ℝ))
    have hsub : pts ⊆ (p - C c * q).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      exact hzero _ (by linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m])
    have hcard_pts : pts.card = k + 1 := by
      rw [Finset.card_image_of_injective _ (fun a b h => by
        have : (a : ℝ) = (b : ℝ) := by linarith
        exact_mod_cast this), Finset.card_range]
    have hle := Finset.card_le_card hsub
    omega
  exact hnc c (sub_eq_zero.mp hp_sub_zero)

private lemma subinterval_avoiding_finset (u v : ℝ) (huv : u < v) (Z : Finset ℝ) :
    ∃ u' v' : ℝ, u ≤ u' ∧ v' ≤ v ∧ v' - u' = (v - u) / (2 * ((Z.card : ℝ) + 1)) ∧
      ∀ x ∈ Icc u' v', x ∉ Z := by
  set n : ℕ := Z.card + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by dsimp only [n]; positivity
  set h : ℝ := (v - u) / (n : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hn_pos
  let lo : Fin n → ℝ := fun k => u + (k.1 : ℝ) * h + h / 4
  let hi : Fin n → ℝ := fun k => u + (k.1 : ℝ) * h + 3 * h / 4
  have hdisj : ∀ k₁ k₂ : Fin n, k₁ ≠ k₂ → ∀ x, x ∈ Icc (lo k₁) (hi k₁) → x ∉ Icc (lo k₂) (hi k₂) := by
    intro k₁ k₂ hne x hx₁ hx₂
    have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := by
      have : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
      omega
    rcases hlt_or with hlt | hlt
    · have h1 : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
      have : hi k₁ < lo k₂ := by dsimp only [lo, hi]; nlinarith
      linarith [hx₁.2, hx₂.1]
    · have h1 : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hlt
      have : hi k₂ < lo k₁ := by dsimp only [lo, hi]; nlinarith
      linarith [hx₂.2, hx₁.1]
  have hex : ∃ k : Fin n, ∀ x ∈ Icc (lo k) (hi k), x ∉ Z := by
    by_contra hnone
    push Not at hnone
    choose g hg_mem hg_Z using hnone
    have hinj : Function.Injective g := by
      intro k₁ k₂ heq
      by_contra hne
      exact hdisj k₁ k₂ hne (g k₁) (hg_mem k₁) (heq ▸ hg_mem k₂)
    have hsub : Finset.univ.image g ⊆ Z := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact hg_Z k
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
    dsimp only [n] at hcard
    omega
  rcases hex with ⟨k, hk⟩
  refine ⟨lo k, hi k, ?_, ?_, ?_, hk⟩
  · dsimp only [lo]
    have : 0 ≤ (k.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hh_pos)
    linarith
  · dsimp only [hi]
    have hk_le : (k.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast k.2
    have hnh : (n : ℝ) * h = v - u := by dsimp only [h]; field_simp [ne_of_gt hn_pos]
    nlinarith
  · dsimp only [lo, hi, h, n]
    push_cast
    field_simp [ne_of_gt hn_pos]
    ring

private lemma ratFn_bilipschitz_on_Icc (p q : ℝ[X]) (hq : q ≠ 0) (hnc : ∀ c : ℝ, p ≠ C c * q)
    (u v : ℝ) (huv : u < v) (havoid : ∀ x ∈ Icc u v, x ∉ badFinset p q) :
    ContinuousOn (ratFn p q) (Icc u v) ∧
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      ∀ x ∈ Icc u v, ∀ y ∈ Icc u v,
        c * |x - y| ≤ |ratFn p q x - ratFn p q y| ∧
        |ratFn p q x - ratFn p q y| ≤ C * |x - y| := by
  have hWne : wronskian p q ≠ 0 := wronskian_ne_zero p q hq hnc
  have hq_ne : ∀ x ∈ Icc u v, q.eval x ≠ 0 := by
    intro x hx h0
    apply havoid x hx
    apply Finset.mem_union_left
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq]
    exact h0
  have hW_ne : ∀ x ∈ Icc u v, (wronskian p q).eval x ≠ 0 := by
    intro x hx h0
    apply havoid x hx
    apply Finset.mem_union_right
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hWne]
    exact h0
  have hderiv : ∀ x ∈ Icc u v,
      HasDerivAt (ratFn p q) ((wronskian p q).eval x / (q.eval x) ^ 2) x := by
    intro x hx
    have hd : HasDerivAt (fun t => p.eval t / q.eval t)
        (((Polynomial.derivative p).eval x * q.eval x -
          p.eval x * (Polynomial.derivative q).eval x) / (q.eval x) ^ 2) x :=
      (p.hasDerivAt x).div (q.hasDerivAt x) (hq_ne x hx)
    have hnum : (wronskian p q).eval x =
        (Polynomial.derivative p).eval x * q.eval x -
        p.eval x * (Polynomial.derivative q).eval x := by
      simp [wronskian]
    rw [hnum]
    exact hd
  have hcont : ContinuousOn (ratFn p q) (Icc u v) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  let g : ℝ → ℝ := fun x => |(wronskian p q).eval x / (q.eval x) ^ 2|
  have hg_cont : ContinuousOn g (Icc u v) := by
    refine ContinuousOn.abs ?_
    refine (wronskian p q).continuous.continuousOn.div ?_ ?_
    · exact (q.continuous.pow 2).continuousOn
    · intro x hx; exact pow_ne_zero 2 (hq_ne x hx)
  have hne_Icc : (Icc u v).Nonempty := ⟨u, left_mem_Icc.mpr (le_of_lt huv)⟩
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := isCompact_Icc.exists_isMinOn hne_Icc hg_cont
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hg_cont
  set c : ℝ := g xmin
  set C : ℝ := g xmax
  have hc_pos : 0 < c := by
    dsimp only [c, g]
    exact abs_pos.mpr (div_ne_zero (hW_ne xmin hxmin_mem) (pow_ne_zero 2 (hq_ne xmin hxmin_mem)))
  have hcC : c ≤ C := hxmin hxmax_mem
  refine ⟨hcont, c, C, hc_pos, hcC, fun x hx y hy => ?_⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hmvt : ∀ a b : ℝ, a ∈ Icc u v → b ∈ Icc u v → a < b →
        c * (b - a) ≤ |ratFn p q b - ratFn p q a| ∧ |ratFn p q b - ratFn p q a| ≤ C * (b - a) := by
      intro a b ha hb hab
      have hsub : Icc a b ⊆ Icc u v := Icc_subset_Icc ha.1 hb.2
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (ratFn p q)
        (fun z => (wronskian p q).eval z / (q.eval z) ^ 2) hab
        (hcont.mono hsub)
        (fun z hz => hderiv z (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))
      have hξ_uv : ξ ∈ Icc u v := hsub ⟨le_of_lt hξ_mem.1, le_of_lt hξ_mem.2⟩
      have hslope : |ratFn p q b - ratFn p q a| / (b - a) = g ξ := by
        rw [← abs_of_pos (sub_pos.mpr hab), ← abs_div, ← hξ_eq]
      have hba_pos : 0 < b - a := sub_pos.mpr hab
      have hlo : c ≤ g ξ := hxmin hξ_uv
      have hhi : g ξ ≤ C := hxmax hξ_uv
      rw [← hslope] at hlo hhi
      exact ⟨(le_div_iff₀ hba_pos).mp hlo, (div_le_iff₀ hba_pos).mp hhi⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have h := hmvt x y hx hy hlt
      have h1 : |x - y| = y - x := by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      have h2 : |ratFn p q x - ratFn p q y| = |ratFn p q y - ratFn p q x| := abs_sub_comm _ _
      rw [h1, h2]; exact h
    · have h := hmvt y x hy hx hgt
      have h1 : |x - y| = x - y := abs_of_pos (sub_pos.mpr hgt)
      rw [h1]; exact h

private lemma bilipschitz_children (aR : ℝ) (_ha0 : 0 < aR) (f : ℝ → ℝ)
    (u' v' c C : ℝ) (hu'v' : u' < v') (hc : 0 < c) (hcC : c ≤ C)
    (hcont : ContinuousOn f (Icc u' v'))
    (hbilip : ∀ x ∈ Icc u' v', ∀ y ∈ Icc u' v', c * |x - y| ≤ |f x - f y| ∧ |f x - f y| ≤ C * |x - y|)
    (j M : ℕ)
    (hrad_small : 4 * rad aR j < 1 / (2 : ℝ) ^ j)
    (hM_bound : ((M + 3 : ℕ) : ℝ) ≤ c * (v' - u') * (2 : ℝ) ^ j) :
    let L' : ℝ := rad aR j / (2 * C)
    let G' : ℝ := 1 / (2 * C * (2 : ℝ) ^ j)
    ∃ ch : Fin M → ℝ × ℝ,
      (∀ t, (ch t).2 - (ch t).1 = L') ∧
      (∀ t, Icc (ch t).1 (ch t).2 ⊆ Icc u' v') ∧
      (∀ t, ∀ x ∈ Icc (ch t).1 (ch t).2, f x ∈ openLayer aR j) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ → ∀ x ∈ Icc (ch t₁).1 (ch t₁).2, ∀ y ∈ Icc (ch t₂).1 (ch t₂).2,
        G' ≤ |x - y|) := by
  dsimp only
  set L' : ℝ := rad aR j / (2 * C)
  set G' : ℝ := 1 / (2 * C * (2 : ℝ) ^ j)
  have hC : 0 < C := lt_of_lt_of_le hc hcC
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hrad_pos : 0 < rad aR j := rad_pos aR j
  have hL'_pos : 0 < L' := div_pos hrad_pos (by positivity)
  have hL'_lt_G' : 4 * L' < G' := by
    dsimp only [L', G']
    rw [show 4 * (rad aR j / (2 * C)) = (4 * rad aR j) / (2 * C) by ring,
      show 1 / (2 * C * (2 : ℝ) ^ j) = (1 / (2 : ℝ) ^ j) / (2 * C) by field_simp]
    exact div_lt_div_of_pos_right hrad_small (by positivity)
  set ylo : ℝ := min (f u') (f v')
  set yhi : ℝ := max (f u') (f v')
  have hy_gap : c * (v' - u') ≤ yhi - ylo := by
    have hdiff : yhi - ylo = |f u' - f v'| := by
      dsimp only [ylo, yhi]
      rcases le_total (f u') (f v') with h | h
      · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)]
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    have h1 := (hbilip u' (left_mem_Icc.mpr (le_of_lt hu'v')) v' (right_mem_Icc.mpr (le_of_lt hu'v'))).1
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hu'v')] at h1
    linarith
  set k0 : ℤ := ⌊ylo * (2 : ℝ) ^ j⌋ + 2
  have hspan_all : ((M : ℝ) + 3) ≤ yhi * (2 : ℝ) ^ j - ylo * (2 : ℝ) ^ j := by
    have h1 : ((M + 3 : ℕ) : ℝ) ≤ (yhi - ylo) * (2 : ℝ) ^ j := by
      have := mul_le_mul_of_nonneg_right hy_gap (le_of_lt h2j)
      linarith
    push_cast at h1
    linarith
  have hex_center : ∀ t : Fin M, ∃ x ∈ Icc u' v', f x = ((k0 + (t.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ j := by
    intro t
    set val : ℝ := ((k0 + (t.1 : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ j
    have hlo_lt : ylo + 1 / (2 : ℝ) ^ j < val := by
      dsimp only [val, k0]
      have hfl := Int.lt_floor_add_one (ylo * (2 : ℝ) ^ j)
      have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := Nat.cast_nonneg _
      rw [show ylo + 1 / (2 : ℝ) ^ j = (ylo * (2 : ℝ) ^ j + 1) / (2 : ℝ) ^ j by field_simp]
      apply div_lt_div_of_pos_right _ h2j
      push_cast
      linarith
    have hhi_lt : val < yhi - 1 / (2 : ℝ) ^ j := by
      dsimp only [val, k0]
      have hfl := Int.floor_le (ylo * (2 : ℝ) ^ j)
      have htM : (t.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast t.2
      rw [show yhi - 1 / (2 : ℝ) ^ j = (yhi * (2 : ℝ) ^ j - 1) / (2 : ℝ) ^ j by field_simp]
      apply div_lt_div_of_pos_right _ h2j
      push_cast
      linarith
    have hval_mem : val ∈ Icc ylo yhi := ⟨by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ j by positivity],
      by linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ j by positivity]⟩
    rcases le_total (f u') (f v') with hle | hle
    · have hmem : val ∈ Icc (f u') (f v') := by
        simpa [ylo, yhi, min_eq_left hle, max_eq_right hle] using hval_mem
      exact intermediate_value_Icc (le_of_lt hu'v') hcont hmem
    · have hmem : val ∈ Icc (f v') (f u') := by
        simpa [ylo, yhi, min_eq_right hle, max_eq_left hle] using hval_mem
      exact intermediate_value_Icc' (le_of_lt hu'v') hcont hmem
  choose ctr hctr_mem hctr_eq using hex_center
  have h2G : 2 * G' = 1 / (C * (2 : ℝ) ^ j) := by dsimp only [G']; field_simp
  have hsub_ch : ∀ t : Fin M, Icc (ctr t - L' / 2) (ctr t + L' / 2) ⊆ Icc u' v' := by
    intro t x hx
    have hfl := Int.lt_floor_add_one (ylo * (2 : ℝ) ^ j)
    have hfl2 := Int.floor_le (ylo * (2 : ℝ) ^ j)
    have ht0 : (0 : ℝ) ≤ (t.1 : ℝ) := Nat.cast_nonneg _
    have htM : (t.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast t.2
    have hval_lo : ylo + 1 / (2 : ℝ) ^ j < f (ctr t) := by
      rw [hctr_eq t]
      rw [show ylo + 1 / (2 : ℝ) ^ j = (ylo * (2 : ℝ) ^ j + 1) / (2 : ℝ) ^ j by field_simp]
      apply div_lt_div_of_pos_right _ h2j
      dsimp only [k0]; push_cast; linarith
    have hval_hi : f (ctr t) < yhi - 1 / (2 : ℝ) ^ j := by
      rw [hctr_eq t]
      rw [show yhi - 1 / (2 : ℝ) ^ j = (yhi * (2 : ℝ) ^ j - 1) / (2 : ℝ) ^ j by field_simp]
      apply div_lt_div_of_pos_right _ h2j
      dsimp only [k0]; push_cast; linarith
    have hfu_far : 1 / (2 : ℝ) ^ j < |f (ctr t) - f u'| := by
      rcases le_total (f u') (f v') with h | h
      · have heq : ylo = f u' := min_eq_left h
        rw [abs_of_pos (by linarith)]; linarith
      · have heq : yhi = f u' := max_eq_left h
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
    have hfv_far : 1 / (2 : ℝ) ^ j < |f (ctr t) - f v'| := by
      rcases le_total (f u') (f v') with h | h
      · have heq : yhi = f v' := max_eq_right h
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have heq : ylo = f v' := min_eq_right h
        rw [abs_of_pos (by linarith)]; linarith
    have hu_dist : 1 / (C * (2 : ℝ) ^ j) < ctr t - u' := by
      have hlip := (hbilip (ctr t) (hctr_mem t) u' (left_mem_Icc.mpr (le_of_lt hu'v'))).2
      have habs : |ctr t - u'| = ctr t - u' := abs_of_nonneg (sub_nonneg.mpr (hctr_mem t).1)
      rw [habs] at hlip
      rw [div_lt_iff₀ (mul_pos hC h2j)]
      have h1 : 1 < |f (ctr t) - f u'| * (2 : ℝ) ^ j := (div_lt_iff₀ h2j).mp hfu_far
      nlinarith
    have hv_dist : 1 / (C * (2 : ℝ) ^ j) < v' - ctr t := by
      have hlip := (hbilip (ctr t) (hctr_mem t) v' (right_mem_Icc.mpr (le_of_lt hu'v'))).2
      have habs : |ctr t - v'| = v' - ctr t := by
        rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr (hctr_mem t).2)
      rw [habs] at hlip
      rw [div_lt_iff₀ (mul_pos hC h2j)]
      have h1 : 1 < |f (ctr t) - f v'| * (2 : ℝ) ^ j := (div_lt_iff₀ h2j).mp hfv_far
      nlinarith
    have hL2_lt : L' / 2 < 1 / (C * (2 : ℝ) ^ j) := by linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨fun t => (ctr t - L' / 2, ctr t + L' / 2), ?_, hsub_ch, ?_, ?_⟩
  · intro t; dsimp; ring
  · intro t x hx
    have hx_sub : x ∈ Icc u' v' := hsub_ch t hx
    dsimp at hx
    have hlip := (hbilip x hx_sub (ctr t) (hctr_mem t)).2
    have hxd : |x - ctr t| ≤ L' / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hfd : |f x - f (ctr t)| < rad aR j := by
      have h1 : C * (L' / 2) = rad aR j / 4 := by dsimp only [L']; field_simp [ne_of_gt hC]; ring
      nlinarith
    rw [hctr_eq t] at hfd
    refine mem_iUnion.mpr ⟨k0 + (t.1 : ℤ), ?_⟩
    rw [abs_lt] at hfd
    exact ⟨by linarith [hfd.1], by linarith [hfd.2]⟩
  · intro t₁ t₂ hne x hx y hy
    dsimp at hx hy
    have htd : (1 : ℝ) ≤ |((t₁.1 : ℤ) - (t₂.1 : ℤ) : ℝ)| := by
      have hne_nat : t₁.1 ≠ t₂.1 := fun h => hne (Fin.ext h)
      have hne_int : (t₁.1 : ℤ) - (t₂.1 : ℤ) ≠ 0 := by omega
      have h1 : (1 : ℤ) ≤ |(t₁.1 : ℤ) - (t₂.1 : ℤ)| := Int.one_le_abs hne_int
      exact_mod_cast h1
    have hfdiff : 1 / (2 : ℝ) ^ j ≤ |f (ctr t₁) - f (ctr t₂)| := by
      rw [hctr_eq t₁, hctr_eq t₂, ← sub_div, abs_div, abs_of_pos h2j]
      apply div_le_div_of_nonneg_right _ (le_of_lt h2j)
      have hsub : (((k0 + (t₁.1 : ℤ) : ℤ) : ℝ) - ((k0 + (t₂.1 : ℤ) : ℤ) : ℝ)) =
          ((t₁.1 : ℤ) - (t₂.1 : ℤ) : ℝ) := by push_cast; ring
      rw [hsub]; exact htd
    have hlip := (hbilip (ctr t₁) (hctr_mem t₁) (ctr t₂) (hctr_mem t₂)).2
    have hcd : 2 * G' ≤ |ctr t₁ - ctr t₂| := by
      rw [h2G, div_le_iff₀ (mul_pos hC h2j)]
      have h1 : 1 ≤ |f (ctr t₁) - f (ctr t₂)| * (2 : ℝ) ^ j := (div_le_iff₀ h2j).mp hfdiff
      nlinarith
    have htri : |ctr t₁ - ctr t₂| ≤ |x - y| + |ctr t₁ - x| + |y - ctr t₂| := by
      have hsplit : ctr t₁ - ctr t₂ = (x - y) + (ctr t₁ - x) + (y - ctr t₂) := by ring
      rw [hsplit]
      calc |(x - y) + (ctr t₁ - x) + (y - ctr t₂)|
          ≤ |(x - y) + (ctr t₁ - x)| + |y - ctr t₂| := abs_add_le _ _
        _ ≤ |x - y| + |ctr t₁ - x| + |y - ctr t₂| := by linarith [abs_add_le (x - y) (ctr t₁ - x)]
    have hx_c : |ctr t₁ - x| ≤ L' / 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hy_c : |y - ctr t₂| ≤ L' / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    linarith

/- ### Part 3: Uniform Cantor tree construction and finite counting mass-distribution bound -/

private structure StageData (p q : ℕ → ℝ[X]) (m : ℕ) where
  cnt : ℕ
  cnt_pos : 0 < cnt
  ivl : Fin cnt → ℝ × ℝ
  L : ℝ
  L_pos : 0 < L
  G : ℝ
  G_gt : L < G
  len_eq : ∀ i, (ivl i).2 - (ivl i).1 = L
  sep : ∀ i j, i ≠ j → ∀ x ∈ Icc (ivl i).1 (ivl i).2, ∀ y ∈ Icc (ivl j).1 (ivl j).2, G ≤ |x - y|
  c : ℝ
  C : ℝ
  c_pos : 0 < c
  c_le_C : c ≤ C
  cont : ∀ i, ContinuousOn (ratFn (p (Nat.unpair m).1) (q (Nat.unpair m).1)) (Icc (ivl i).1 (ivl i).2)
  bilip : ∀ i, ∀ x ∈ Icc (ivl i).1 (ivl i).2, ∀ y ∈ Icc (ivl i).1 (ivl i).2,
    c * |x - y| ≤ |ratFn (p (Nat.unpair m).1) (q (Nat.unpair m).1) x -
      ratFn (p (Nat.unpair m).1) (q (Nat.unpair m).1) y| ∧
    |ratFn (p (Nat.unpair m).1) (q (Nat.unpair m).1) x -
      ratFn (p (Nat.unpair m).1) (q (Nat.unpair m).1) y| ≤ C * |x - y|

private structure StageStep (p q : ℕ → ℝ[X]) (aR s : ℝ) (m : ℕ)
    (S : StageData p q m) (next : StageData p q (m + 1)) where
  branch : ℕ
  branch_ge : 2 ≤ branch
  cnt_eq : next.cnt = S.cnt * branch
  L_half : next.L ≤ S.L / 2
  nested : ∀ idx : Fin next.cnt,
    Icc (next.ivl idx).1 (next.ivl idx).2 ⊆
      Icc (S.ivl ⟨idx.1 / branch, by
        have h1 : idx.1 < S.cnt * branch := cnt_eq ▸ idx.2
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩).1
        (S.ivl ⟨idx.1 / branch, by
          have h1 : idx.1 < S.cnt * branch := cnt_eq ▸ idx.2
          exact (Nat.div_lt_iff_lt_mul (by omega)).mpr h1⟩).2
  in_tail : ∀ idx : Fin next.cnt, ∀ x ∈ Icc (next.ivl idx).1 (next.ivl idx).2,
    ratFn (p (Nat.unpair m).1) (q (Nat.unpair m).1) x ∈ tailLayer aR (Nat.unpair m).2
  mass_lower : 1 ≤ (next.cnt : ℝ) * next.L ^ s
  gap_lower : 64 * (((badFinset (p (Nat.unpair (m + 2)).1) (q (Nat.unpair (m + 2)).1)).card : ℝ) + 1) *
      (next.C / next.c) ≤ (next.cnt : ℝ) * next.L ^ s
  branch_gap : S.c * S.L / (32 * (((badFinset (p (Nat.unpair (m + 1)).1)
      (q (Nat.unpair (m + 1)).1)).card : ℝ) + 1) * S.C) ≤ (branch : ℝ) * next.G

private lemma exists_base_stage (p q : ℕ → ℝ[X])
    (hpq : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ C c * q n) :
    Nonempty (StageData p q 0) := by
  set n0 := (Nat.unpair 0).1
  obtain ⟨u, v, _, _, hlen, havoid⟩ := subinterval_avoiding_finset 0 1 (by norm_num) (badFinset (p n0) (q n0))
  have huv : u < v := by
    have hpos : (0 : ℝ) < (1 - 0) / (2 * (((badFinset (p n0) (q n0)).card : ℝ) + 1)) := by positivity
    linarith
  obtain ⟨hcont, c, C, hc, hcC, hbilip⟩ :=
    ratFn_bilipschitz_on_Icc (p n0) (q n0) (hpq n0).1 (hpq n0).2 u v huv havoid
  refine ⟨{
    cnt := 1
    cnt_pos := Nat.one_pos
    ivl := fun _ => (u, v)
    L := v - u
    L_pos := sub_pos.mpr huv
    G := (v - u) + 1
    G_gt := by linarith
    len_eq := fun _ => rfl
    sep := fun i j hne => False.elim (hne (Subsingleton.elim i j))
    c := c
    C := C
    c_pos := hc
    c_le_C := hcC
    cont := fun _ => hcont
    bilip := fun _ => hbilip
  }⟩

private lemma exists_stage_step (p q : ℕ → ℝ[X])
    (hpq : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ C c * q n)
    (aR s : ℝ) (ha0 : 0 < aR) (ha1 : aR < 1) (hs0 : 0 < s) (hsa : s < aR)
    (m : ℕ) (S : StageData p q m) :
    ∃ next : StageData p q (m + 1), Nonempty (StageStep p q aR s m S next) := by
  set n0 := (Nat.unpair m).1
  set N0 := (Nat.unpair m).2
  set n1 := (Nat.unpair (m + 1)).1
  set n2 := (Nat.unpair (m + 2)).1
  set Z1 := badFinset (p n1) (q n1)
  set Z2 := badFinset (p n2) (q n2)
  -- For each i : Fin S.cnt, choose subinterval [u' i, v' i] ⊆ [u i, v i] avoiding Z1
  have hsub_all : ∀ i : Fin S.cnt, ∃ u' v' : ℝ,
      (S.ivl i).1 ≤ u' ∧ v' ≤ (S.ivl i).2 ∧
      v' - u' = S.L / (2 * ((Z1.card : ℝ) + 1)) ∧
      (∀ x ∈ Icc u' v', x ∉ Z1) := by
    intro i
    have hlt : (S.ivl i).1 < (S.ivl i).2 := by linarith [S.len_eq i, S.L_pos]
    obtain ⟨u', v', hu, hv, hlen, hav⟩ := subinterval_avoiding_finset (S.ivl i).1 (S.ivl i).2 hlt Z1
    rw [S.len_eq i] at hlen
    exact ⟨u', v', hu, hv, hlen, hav⟩
  choose u' v' hu'_ge hv'_le hlen' havoid' using hsub_all
  set L' : ℝ := S.L / (2 * ((Z1.card : ℝ) + 1))
  have hL'_pos : 0 < L' := div_pos S.L_pos (by positivity)
  -- Get bi-Lipschitz constants c1, C1 for f_{n1} uniformly across ALL i : Fin S.cnt
  have hbl_each : ∀ i : Fin S.cnt,
      ContinuousOn (ratFn (p n1) (q n1)) (Icc (u' i) (v' i)) ∧
      ∃ ci Ci : ℝ, 0 < ci ∧ ci ≤ Ci ∧
        ∀ x ∈ Icc (u' i) (v' i), ∀ y ∈ Icc (u' i) (v' i),
          ci * |x - y| ≤ |ratFn (p n1) (q n1) x - ratFn (p n1) (q n1) y| ∧
          |ratFn (p n1) (q n1) x - ratFn (p n1) (q n1) y| ≤ Ci * |x - y| := by
    intro i
    have hlt : u' i < v' i := by linarith [hlen' i, hL'_pos]
    exact ratFn_bilipschitz_on_Icc (p n1) (q n1) (hpq n1).1 (hpq n1).2 (u' i) (v' i) hlt (havoid' i)
  have hcont1 : ∀ i, ContinuousOn (ratFn (p n1) (q n1)) (Icc (u' i) (v' i)) := fun i => (hbl_each i).1
  choose ci Ci hci_pos hci_le hbl1 using fun i => (hbl_each i).2
  have hne_fin : (Finset.univ : Finset (Fin S.cnt)).Nonempty := ⟨⟨0, S.cnt_pos⟩, Finset.mem_univ _⟩
  set c1 : ℝ := Finset.univ.inf' hne_fin ci
  set C1 : ℝ := Finset.univ.sup' hne_fin Ci
  have hc1_pos : 0 < c1 := by
    rw [Finset.lt_inf'_iff]; intro i _; exact hci_pos i
  have hc1_le_C1 : c1 ≤ C1 := by
    have i0 : Fin S.cnt := ⟨0, S.cnt_pos⟩
    exact (Finset.inf'_le ci (Finset.mem_univ i0)).trans
      ((hci_le i0).trans (Finset.le_sup' Ci (Finset.mem_univ i0)))
  -- Target lower bound B for next.cnt * next.L ^ s
  set B : ℝ := max 1 (64 * ((Z2.card : ℝ) + 1) * (C1 / c1))
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Choose j ≥ N0 large enough for ALL requirements simultaneously
  have hex_j : ∃ j : ℕ, N0 ≤ j ∧
      4 * rad aR j < 1 / (2 : ℝ) ^ j ∧
      rad aR j / (2 * S.C) ≤ S.L / 2 ∧
      1 / (2 * S.C * (2 : ℝ) ^ j) ≤ S.G ∧
      4 ≤ S.c * L' * (2 : ℝ) ^ j / 8 ∧
      B ≤ (S.cnt : ℝ) * (S.c * L' * (2 : ℝ) ^ j / 8) * (rad aR j / (2 * S.C)) ^ s := by
    have hC_pos : 0 < S.C := lt_of_lt_of_le S.c_pos S.c_le_C
    have hc_pos : 0 < S.c := S.c_pos
    have hL_pos : 0 < S.L := S.L_pos
    -- 1. 4 * rad aR j * 2^j = 4 * (2^(1 - 1/aR))^j -> 0
    have hbase1_lt : (2 : ℝ) ^ (1 - aR⁻¹) < 1 := by
      have hexp : 1 - aR⁻¹ < 0 := by
        have : 1 < aR⁻¹ := (one_lt_inv₀ ha0).mpr ha1
        linarith
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
    have ht1 : Tendsto (fun j : ℕ => 4 * ((2 : ℝ) ^ (1 - aR⁻¹)) ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase1_lt).const_mul 4
    have hev1 : ∀ᶠ j : ℕ in atTop, 4 * rad aR j < 1 / (2 : ℝ) ^ j := by
      filter_upwards [ht1.eventually (gt_mem_nhds zero_lt_one)] with j hj
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      rw [lt_div_iff₀ h2j]
      have hprod : 4 * rad aR j * (2 : ℝ) ^ j = 4 * ((2 : ℝ) ^ (1 - aR⁻¹)) ^ j := by
        rw [rad_eq_pow, mul_assoc, ← mul_pow]
        congr 1
        have h2e : (2 : ℝ) ^ (-aR⁻¹) * 2 = (2 : ℝ) ^ (1 - aR⁻¹) := by
          conv_lhs => rhs; rw [← Real.rpow_one (2 : ℝ)]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [h2e]
      linarith
    -- 2. rad aR j / (2 * S.C) -> 0
    have hev2 : ∀ᶠ j : ℕ in atTop, rad aR j / (2 * S.C) ≤ S.L / 2 := by
      have ht2 : Tendsto (fun j => rad aR j / (2 * S.C)) atTop (𝓝 0) := by
        simpa only [zero_div] using (tendsto_rad_zero aR ha0).div_const (2 * S.C)
      filter_upwards [ht2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < S.L / 2))] with j hj
      exact le_of_lt hj
    -- 3. 1 / (2 * S.C * 2^j) -> 0
    have hev3 : ∀ᶠ j : ℕ in atTop, 1 / (2 * S.C * (2 : ℝ) ^ j) ≤ S.G := by
      have ht3 : Tendsto (fun j : ℕ => (1 / (2 * S.C)) * ((1 / 2 : ℝ) ^ j)) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (1 / (2 * S.C))
      filter_upwards [ht3.eventually (gt_mem_nhds (lt_trans hL_pos S.G_gt))] with j hj
      have heq : 1 / (2 * S.C * (2 : ℝ) ^ j) = (1 / (2 * S.C)) * ((1 / 2 : ℝ) ^ j) := by
        rw [one_div_pow]; field_simp
      linarith
    -- 4. S.c * L' * 2^j / 8 -> atTop
    have hev4 : ∀ᶠ j : ℕ in atTop, 4 ≤ S.c * L' * (2 : ℝ) ^ j / 8 := by
      have ht4 : Tendsto (fun j : ℕ => (S.c * L' / 8) * (2 : ℝ) ^ j) atTop atTop :=
        Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      filter_upwards [ht4.eventually (eventually_ge_atTop 4)] with j hj
      linarith
    -- 5. growth of (2^(1 - s / aR))^j -> atTop
    have hbase5_gt : 1 < (2 : ℝ) ^ (1 - s / aR) := by
      have hexp : 0 < 1 - s / aR := by
        have : s / aR < 1 := (div_lt_one ha0).mpr hsa
        linarith
      exact Real.one_lt_rpow (by norm_num) hexp
    have hpref_pos : 0 < (S.cnt : ℝ) * (S.c * L' / 8) * (2 * S.C) ^ (-s) := by
      have hcntR_pos : (0 : ℝ) < (S.cnt : ℝ) := Nat.cast_pos.mpr S.cnt_pos
      have h2C_pos : 0 < 2 * S.C := mul_pos two_pos hC_pos
      have hrp_pos : 0 < (2 * S.C) ^ (-s) := Real.rpow_pos_of_pos h2C_pos (-s)
      positivity
    have hev5 : ∀ᶠ j : ℕ in atTop,
        B ≤ (S.cnt : ℝ) * (S.c * L' * (2 : ℝ) ^ j / 8) * (rad aR j / (2 * S.C)) ^ s := by
      have ht5 : Tendsto (fun j : ℕ => ((S.cnt : ℝ) * (S.c * L' / 8) * (2 * S.C) ^ (-s)) *
          ((2 : ℝ) ^ (1 - s / aR)) ^ j) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hpref_pos (tendsto_pow_atTop_atTop_of_one_lt hbase5_gt)
      filter_upwards [ht5.eventually (eventually_ge_atTop B)] with j hj
      have heq : (S.cnt : ℝ) * (S.c * L' * (2 : ℝ) ^ j / 8) * (rad aR j / (2 * S.C)) ^ s =
          ((S.cnt : ℝ) * (S.c * L' / 8) * (2 * S.C) ^ (-s)) * ((2 : ℝ) ^ (1 - s / aR)) ^ j := by
        have h2C_nn : (0 : ℝ) ≤ 2 * S.C := le_of_lt (mul_pos two_pos hC_pos)
        rw [Real.div_rpow (le_of_lt (rad_pos aR j)) h2C_nn, div_eq_mul_inv ((rad aR j) ^ s),
          ← Real.rpow_neg h2C_nn]
        have hpow : (2 : ℝ) ^ j * (rad aR j) ^ s = ((2 : ℝ) ^ (1 - s / aR)) ^ j := by
          unfold rad
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ j)]
          have h2j : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
          rw [h2j, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s / aR)) j,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          field_simp [ne_of_gt ha0]
          ring
        calc (S.cnt : ℝ) * (S.c * L' * (2 : ℝ) ^ j / 8) * ((rad aR j) ^ s * (2 * S.C) ^ (-s))
            = ((S.cnt : ℝ) * (S.c * L' / 8) * (2 * S.C) ^ (-s)) * ((2 : ℝ) ^ j * (rad aR j) ^ s) := by ring
          _ = ((S.cnt : ℝ) * (S.c * L' / 8) * (2 * S.C) ^ (-s)) * ((2 : ℝ) ^ (1 - s / aR)) ^ j := by
              rw [hpow]
      linarith
    have hall := (eventually_ge_atTop N0).and (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
    obtain ⟨j, hj⟩ := hall.exists
    exact ⟨j, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2⟩
  rcases hex_j with ⟨j, hjN0, hrad_small, hL_half, hG_le_S, hM_big, hB_le⟩
  set M : ℕ := ⌊S.c * L' * (2 : ℝ) ^ j / 4⌋.toNat
  have hM_ge_half : S.c * L' * (2 : ℝ) ^ j / 8 ≤ (M : ℝ) := by
    have hfl_nn : (0 : ℤ) ≤ ⌊S.c * L' * (2 : ℝ) ^ j / 4⌋ := Int.floor_nonneg.mpr (by linarith)
    have hMR : (M : ℝ) = (⌊S.c * L' * (2 : ℝ) ^ j / 4⌋ : ℝ) := by
      dsimp only [M]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hlt := Int.lt_floor_add_one (S.c * L' * (2 : ℝ) ^ j / 4)
    linarith
  have hM_ge2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_ub : ((M + 3 : ℕ) : ℝ) ≤ S.c * L' * (2 : ℝ) ^ j := by
    have hfl_nn : (0 : ℤ) ≤ ⌊S.c * L' * (2 : ℝ) ^ j / 4⌋ := Int.floor_nonneg.mpr (by linarith)
    have hMR : (M : ℝ) = (⌊S.c * L' * (2 : ℝ) ^ j / 4⌋ : ℝ) := by
      dsimp only [M]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
    have hle := Int.floor_le (S.c * L' * (2 : ℝ) ^ j / 4)
    push_cast
    linarith
  -- Construct M children inside each parent interval [u' i, v' i]
  have hch_all : ∀ i : Fin S.cnt,
      ∃ ch : Fin M → ℝ × ℝ,
        (∀ t, (ch t).2 - (ch t).1 = rad aR j / (2 * S.C)) ∧
        (∀ t, Icc (ch t).1 (ch t).2 ⊆ Icc (u' i) (v' i)) ∧
        (∀ t, ∀ x ∈ Icc (ch t).1 (ch t).2, ratFn (p n0) (q n0) x ∈ openLayer aR j) ∧
        (∀ t₁ t₂, t₁ ≠ t₂ → ∀ x ∈ Icc (ch t₁).1 (ch t₁).2, ∀ y ∈ Icc (ch t₂).1 (ch t₂).2,
          1 / (2 * S.C * (2 : ℝ) ^ j) ≤ |x - y|) := by
    intro i
    have hsub_i : Icc (u' i) (v' i) ⊆ Icc (S.ivl i).1 (S.ivl i).2 := Icc_subset_Icc (hu'_ge i) (hv'_le i)
    have hlt : u' i < v' i := by linarith [hlen' i, hL'_pos]
    have hM_i : ((M + 3 : ℕ) : ℝ) ≤ S.c * (v' i - u' i) * (2 : ℝ) ^ j := by
      rw [hlen' i]; exact hM_ub
    exact bilipschitz_children aR ha0 (ratFn (p n0) (q n0)) (u' i) (v' i) S.c S.C hlt S.c_pos S.c_le_C
      ((S.cont i).mono hsub_i) (fun x hx y hy => S.bilip i x (hsub_i hx) y (hsub_i hy))
      j M hrad_small hM_i
  choose ch hch_len hch_sub hch_layer hch_sep using hch_all
  have hC_pos : 0 < S.C := lt_of_lt_of_le S.c_pos S.c_le_C
  set Lnext : ℝ := rad aR j / (2 * S.C)
  set Gnext : ℝ := 1 / (2 * S.C * (2 : ℝ) ^ j)
  have hLnext_pos : 0 < Lnext := div_pos (rad_pos aR j) (by positivity)
  have hGnext_gt : Lnext < Gnext := by
    dsimp only [Lnext, Gnext]
    rw [show 1 / (2 * S.C * (2 : ℝ) ^ j) = (1 / (2 : ℝ) ^ j) / (2 * S.C) by field_simp]
    exact div_lt_div_of_pos_right (by linarith [rad_pos aR j]) (by positivity)
  let ivlNext : Fin (S.cnt * M) → ℝ × ℝ := fun idx =>
    ch ⟨idx.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2⟩
      ⟨idx.1 % M, Nat.mod_lt _ (by omega)⟩
  have hnext_sub_u' : ∀ idx : Fin (S.cnt * M),
      Icc (ivlNext idx).1 (ivlNext idx).2 ⊆
        Icc (u' ⟨idx.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2⟩)
            (v' ⟨idx.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2⟩) := fun idx =>
    hch_sub _ _
  let hnext_stage : StageData p q (m + 1) := {
    cnt := S.cnt * M
    cnt_pos := Nat.mul_pos S.cnt_pos (by omega)
    ivl := ivlNext
    L := Lnext
    L_pos := hLnext_pos
    G := Gnext
    G_gt := hGnext_gt
    len_eq := fun idx => hch_len _ _
    sep := by
      intro idx₁ idx₂ hne x hx y hy
      set p₁ : Fin S.cnt := ⟨idx₁.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx₁.2⟩
      set p₂ : Fin S.cnt := ⟨idx₂.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx₂.2⟩
      set t₁ : Fin M := ⟨idx₁.1 % M, Nat.mod_lt _ (by omega)⟩
      set t₂ : Fin M := ⟨idx₂.1 % M, Nat.mod_lt _ (by omega)⟩
      by_cases hp : p₁ = p₂
      · have ht : t₁ ≠ t₂ := by
          intro hteq
          apply hne
          apply Fin.ext
          have hd : idx₁.1 / M = idx₂.1 / M := congrArg Fin.val hp
          have hm : idx₁.1 % M = idx₂.1 % M := congrArg Fin.val hteq
          have h1 := Nat.div_add_mod idx₁.1 M
          have h2 := Nat.div_add_mod idx₂.1 M
          rw [← h1, ← h2, hd, hm]
        have hx' : x ∈ Icc (ch p₁ t₁).1 (ch p₁ t₁).2 := hx
        have hy' : y ∈ Icc (ch p₁ t₂).1 (ch p₁ t₂).2 := by
          have : ch p₂ t₂ = ch p₁ t₂ := by rw [hp]
          rwa [← this]
        exact hch_sep p₁ t₁ t₂ ht x hx' y hy'
      · have hx_par : x ∈ Icc (S.ivl p₁).1 (S.ivl p₁).2 :=
          (Icc_subset_Icc (hu'_ge p₁) (hv'_le p₁)) (hnext_sub_u' idx₁ hx)
        have hy_par : y ∈ Icc (S.ivl p₂).1 (S.ivl p₂).2 :=
          (Icc_subset_Icc (hu'_ge p₂) (hv'_le p₂)) (hnext_sub_u' idx₂ hy)
        exact hG_le_S.trans (S.sep p₁ p₂ hp x hx_par y hy_par)
    c := c1
    C := C1
    c_pos := hc1_pos
    c_le_C := hc1_le_C1
    cont := fun idx => (hcont1 _).mono (hnext_sub_u' idx)
    bilip := by
      intro idx x hx y hy
      set p_idx : Fin S.cnt := ⟨idx.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).mpr idx.2⟩
      have h := hbl1 p_idx x (hnext_sub_u' idx hx) y (hnext_sub_u' idx hy)
      have hc_le : c1 ≤ ci p_idx := Finset.inf'_le ci (Finset.mem_univ p_idx)
      have hC_le : Ci p_idx ≤ C1 := Finset.le_sup' Ci (Finset.mem_univ p_idx)
      exact ⟨(mul_le_mul_of_nonneg_right hc_le (abs_nonneg _)).trans h.1,
        h.2.trans (mul_le_mul_of_nonneg_right hC_le (abs_nonneg _))⟩
  }
  have hB_next : B ≤ (hnext_stage.cnt : ℝ) * hnext_stage.L ^ s := by
    have hcntR : (hnext_stage.cnt : ℝ) = (S.cnt : ℝ) * (M : ℝ) := by
      change ((S.cnt * M : ℕ) : ℝ) = _; push_cast; rfl
    change B ≤ (hnext_stage.cnt : ℝ) * Lnext ^ s
    rw [hcntR]
    have hpow_nn : 0 ≤ Lnext ^ s := Real.rpow_nonneg (le_of_lt hLnext_pos) s
    have h1 : (S.cnt : ℝ) * (S.c * L' * (2 : ℝ) ^ j / 8) * Lnext ^ s ≤
        (S.cnt : ℝ) * (M : ℝ) * Lnext ^ s := by
      apply mul_le_mul_of_nonneg_right _ hpow_nn
      exact mul_le_mul_of_nonneg_left hM_ge_half (Nat.cast_nonneg _)
    exact hB_le.trans h1
  refine ⟨hnext_stage, ⟨{
    branch := M
    branch_ge := hM_ge2
    cnt_eq := rfl
    L_half := hL_half
    nested := fun idx => (hnext_sub_u' idx).trans (Icc_subset_Icc (hu'_ge _) (hv'_le _))
    in_tail := fun idx x hx => mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjN0, hch_layer _ _ x hx⟩⟩
    mass_lower := (le_max_left _ _).trans hB_next
    gap_lower := (le_max_right _ _).trans hB_next
    branch_gap := by
      have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      have h1 : (S.c * L' * (2 : ℝ) ^ j / 8) * Gnext ≤ (M : ℝ) * Gnext :=
        mul_le_mul_of_nonneg_right hM_ge_half (by positivity)
      have h2 : (S.c * L' * (2 : ℝ) ^ j / 8) * Gnext =
          S.c * S.L / (32 * ((Z1.card : ℝ) + 1) * S.C) := by
        dsimp only [L', Gnext]
        have hZ1 : (Z1.card : ℝ) + 1 ≠ 0 := by positivity
        field_simp [ne_of_gt hC_pos, ne_of_gt h2j, hZ1]
        ring
      linarith
  }⟩⟩

/- ### Part 4: Finite counting mass-distribution bound and lower Hausdorff measure -/

private lemma card_separated_hits_le {n : ℕ} (ivl : Fin n → ℝ × ℝ) (G : ℝ) (hG : 0 < G)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc (ivl i).1 (ivl i).2, ∀ y ∈ Icc (ivl j).1 (ivl j).2, G ≤ |x - y|)
    (U : Set ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hdiam : ∀ x ∈ U, ∀ y ∈ U, |x - y| ≤ ρ) :
    let hits := (Finset.univ : Finset (Fin n)).filter (fun i => (Icc (ivl i).1 (ivl i).2 ∩ U).Nonempty)
    (hits.card : ℝ) ≤ (if ρ < G then (1 : ℝ) else 2 * ρ / G) := by
  dsimp only
  set hits := (Finset.univ : Finset (Fin n)).filter (fun i => (Icc (ivl i).1 (ivl i).2 ∩ U).Nonempty)
  by_cases hne : hits.Nonempty
  · by_cases hlt : ρ < G
    · rw [if_pos hlt]
      have hle1 : hits.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        by_contra hne_ij
        rcases (Finset.mem_filter.mp hi).2 with ⟨x, hxI, hxU⟩
        rcases (Finset.mem_filter.mp hj).2 with ⟨y, hyI, hyU⟩
        have h1 := hsep i j hne_ij x hxI y hyI
        have h2 := hdiam x hxU y hyU
        linarith
      exact_mod_cast hle1
    · rw [if_neg hlt]
      have hG_le : G ≤ ρ := le_of_not_gt hlt
      choose pick hpickI hpickU using fun (i : Fin n) (hi : i ∈ hits) => (Finset.mem_filter.mp hi).2
      -- Find leftmost witness x0
      let wit : Finset ℝ := hits.attach.image (fun i => pick i.1 i.2)
      have hwit_ne : wit.Nonempty := by
        rcases hne with ⟨i0, hi0⟩
        exact ⟨pick i0 hi0, Finset.mem_image.mpr ⟨⟨i0, hi0⟩, Finset.mem_attach _ _, rfl⟩⟩
      set x0 : ℝ := wit.min' hwit_ne
      have hx0_U : x0 ∈ U := by
        have hmem : x0 ∈ wit := Finset.min'_mem wit hwit_ne
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi_eq⟩
        rw [← hi_eq]
        exact hpickU i.1 i.2
      let bucket : {i // i ∈ hits} → ℕ := fun i => ⌊(pick i.1 i.2 - x0) / G⌋.toNat
      have hinj : Function.Injective bucket := by
        intro i₁ i₂ heq
        by_contra hne_sub
        have hne_ij : i₁.1 ≠ i₂.1 := fun h => hne_sub (Subtype.ext h)
        have h1 : x0 ≤ pick i₁.1 i₁.2 :=
          Finset.min'_le wit _ (Finset.mem_image.mpr ⟨i₁, Finset.mem_attach _ _, rfl⟩)
        have h2 : x0 ≤ pick i₂.1 i₂.2 :=
          Finset.min'_le wit _ (Finset.mem_image.mpr ⟨i₂, Finset.mem_attach _ _, rfl⟩)
        have hfl1 : (0 : ℤ) ≤ ⌊(pick i₁.1 i₁.2 - x0) / G⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (by linarith) (le_of_lt hG))
        have hfl2 : (0 : ℤ) ≤ ⌊(pick i₂.1 i₂.2 - x0) / G⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (by linarith) (le_of_lt hG))
        have hfleq : ⌊(pick i₁.1 i₁.2 - x0) / G⌋ = ⌊(pick i₂.1 i₂.2 - x0) / G⌋ := by
          dsimp only [bucket] at heq; omega
        have hdiff_lt : |(pick i₁.1 i₁.2 - x0) / G - (pick i₂.1 i₂.2 - x0) / G| < 1 := by
          have ha1 := Int.floor_le ((pick i₁.1 i₁.2 - x0) / G)
          have ha2 := Int.lt_floor_add_one ((pick i₁.1 i₁.2 - x0) / G)
          have hb1 := Int.floor_le ((pick i₂.1 i₂.2 - x0) / G)
          have hb2 := Int.lt_floor_add_one ((pick i₂.1 i₂.2 - x0) / G)
          rw [hfleq] at ha1 ha2
          rw [abs_lt]; constructor <;> linarith
        have hdiv_eq : (pick i₁.1 i₁.2 - x0) / G - (pick i₂.1 i₂.2 - x0) / G =
            (pick i₁.1 i₁.2 - pick i₂.1 i₂.2) / G := by ring
        rw [hdiv_eq, abs_div, abs_of_pos hG, div_lt_one hG] at hdiff_lt
        have hfar := hsep i₁.1 i₂.1 hne_ij _ (hpickI i₁.1 i₁.2) _ (hpickI i₂.1 i₂.2)
        linarith
      have hsub_rng : Finset.univ.image bucket ⊆ Finset.range (⌊ρ / G⌋.toNat + 1) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨i, _, rfl⟩
        rw [Finset.mem_range]
        have h1 : x0 ≤ pick i.1 i.2 :=
          Finset.min'_le wit _ (Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩)
        have h2 : pick i.1 i.2 - x0 ≤ ρ := by
          have := hdiam (pick i.1 i.2) (hpickU i.1 i.2) x0 hx0_U
          rw [abs_of_nonneg (by linarith)] at this
          exact this
        have hdiv : (pick i.1 i.2 - x0) / G ≤ ρ / G :=
          div_le_div_of_nonneg_right h2 (le_of_lt hG)
        have hfl_le : ⌊(pick i.1 i.2 - x0) / G⌋ ≤ ⌊ρ / G⌋ := Int.floor_mono hdiv
        have hfl_nn : (0 : ℤ) ≤ ⌊(pick i.1 i.2 - x0) / G⌋ :=
          Int.floor_nonneg.mpr (div_nonneg (by linarith) (le_of_lt hG))
        have hfl_nn2 : (0 : ℤ) ≤ ⌊ρ / G⌋ :=
          Int.floor_nonneg.mpr (div_nonneg hρ (le_of_lt hG))
        dsimp only [bucket]
        omega
      have hcard_le : hits.card ≤ ⌊ρ / G⌋.toNat + 1 := by
        have h1 := Finset.card_le_card hsub_rng
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe,
          Finset.card_range] at h1
        exact h1
      have hfl_nn2 : (0 : ℤ) ≤ ⌊ρ / G⌋ := Int.floor_nonneg.mpr (div_nonneg hρ (le_of_lt hG))
      have hflR : ((⌊ρ / G⌋.toNat : ℕ) : ℝ) ≤ ρ / G := by
        have h1 : ((⌊ρ / G⌋.toNat : ℕ) : ℝ) = (⌊ρ / G⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hfl_nn2
        rw [h1]; exact Int.floor_le _
      have h1le : (1 : ℝ) ≤ ρ / G := (one_le_div hG).mpr hG_le
      have hcardR : (hits.card : ℝ) ≤ ((⌊ρ / G⌋.toNat : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      have h2div : 2 * ρ / G = 2 * (ρ / G) := by ring
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    split_ifs <;> positivity

private lemma rpow_add_le_rpow_add_rpow {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (x + y) ^ s ≤ x ^ s + y ^ s := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    subst hx0; subst hy0
    simp [Real.zero_rpow (ne_of_gt hs0)]
  · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
    have h1 : x / (x + y) ≤ (x / (x + y)) ^ s := by
      have hle : x / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hnn : 0 ≤ x / (x + y) := div_nonneg hx (le_of_lt hpos)
      calc x / (x + y) = (x / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (x / (x + y)) ^ s := Real.rpow_le_rpow_of_exponent_ge' hnn hle (le_of_lt hs0) hs1
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ s := by
      have hle : y / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hnn : 0 ≤ y / (x + y) := div_nonneg hy (le_of_lt hpos)
      calc y / (x + y) = (y / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (y / (x + y)) ^ s := Real.rpow_le_rpow_of_exponent_ge' hnn hle (le_of_lt hs0) hs1
    have hsum : (1 : ℝ) ≤ (x / (x + y)) ^ s + (y / (x + y)) ^ s := by
      have : x / (x + y) + y / (x + y) = 1 := by field_simp [ne_of_gt hpos]
      linarith
    rw [Real.div_rpow hx (le_of_lt hpos), Real.div_rpow hy (le_of_lt hpos), ← add_div,
      one_le_div (Real.rpow_pos_of_pos hpos s)] at hsum
    exact hsum

private noncomputable def stageSeq (aR s : ℝ) (ha0 : 0 < aR) (ha1 : aR < 1)
    (hs0 : 0 < s) (hsa : s < aR)
    (p q : ℕ → ℝ[X]) (hpq : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ C c * q n) :
    ∀ m : ℕ, StageData p q m
  | 0 => Classical.choice (exists_base_stage p q hpq)
  | m + 1 =>
    (exists_stage_step p q hpq aR s ha0 ha1 hs0 hsa m
      (stageSeq aR s ha0 ha1 hs0 hsa p q hpq m)).choose

private noncomputable def stepSeq (aR s : ℝ) (ha0 : 0 < aR) (ha1 : aR < 1)
    (hs0 : 0 < s) (hsa : s < aR)
    (p q : ℕ → ℝ[X]) (hpq : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ C c * q n) (m : ℕ) :
    StageStep p q aR s m (stageSeq aR s ha0 ha1 hs0 hsa p q hpq m)
      (stageSeq aR s ha0 ha1 hs0 hsa p q hpq (m + 1)) :=
  Classical.choice (exists_stage_step p q hpq aR s ha0 ha1 hs0 hsa m
    (stageSeq aR s ha0 ha1 hs0 hsa p q hpq m)).choose_spec

private lemma le_dimH_of_tower (aR s : ℝ) (ha1 : aR < 1) (hs0 : 0 < s) (hsa : s < aR)
    (p q : ℕ → ℝ[X])
    (stage : ∀ m : ℕ, StageData p q m)
    (stAt : ∀ m : ℕ, StageStep p q aR s m (stage m) (stage (m + 1))) :
    ENNReal.ofReal s ≤ dimH {x : ℝ | ∀ n, ratFn (p n) (q n) x ∈ targetSet aR} := by
  have hs1 : s < 1 := lt_trans hsa ha1
  let E : ℕ → Set ℝ := fun m => ⋃ i : Fin (stage m).cnt, Icc ((stage m).ivl i).1 ((stage m).ivl i).2
  let K : Set ℝ := ⋂ m : ℕ, E m
  have hE_compact : ∀ m, IsCompact (E m) := fun m => isCompact_iUnion fun _ => isCompact_Icc
  have hE_anti : Antitone E := by
    refine antitone_nat_of_succ_le fun m x hx => ?_
    rcases mem_iUnion.mp hx with ⟨idx, hidx⟩
    have hnest := (stAt m).nested idx hidx
    exact mem_iUnion.mpr ⟨_, hnest⟩
  have hK_compact : IsCompact K :=
    (hE_compact 0).of_isClosed_subset (isClosed_iInter fun m => (hE_compact m).isClosed) (iInter_subset E 0)
  have hK_sub : K ⊆ {x : ℝ | ∀ n, ratFn (p n) (q n) x ∈ targetSet aR} := by
    intro x hx n
    refine mem_iInter.mpr fun N => ?_
    set m : ℕ := Nat.pair n N
    have hxEm1 : x ∈ E (m + 1) := mem_iInter.mp hx (m + 1)
    rcases mem_iUnion.mp hxEm1 with ⟨idx, hidx⟩
    have htail := (stAt m).in_tail idx x hidx
    simpa [m, Nat.unpair_pair] using htail
  have hL_decay : ∀ m, (stage m).L ≤ (stage 0).L * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hh : (stage (m + 1)).L ≤ (stage m).L / 2 := (stAt m).L_half
      rw [pow_succ]; linarith
  let hitCount : ∀ m : ℕ, Set ℝ → ℕ := fun m U =>
    ((Finset.univ : Finset (Fin (stage m).cnt)).filter
      (fun i => (Icc ((stage m).ivl i).1 ((stage m).ivl i).2 ∩ U).Nonempty)).card
  have hhit_mono : ∀ (U : Set ℝ) (m M : ℕ), m ≤ M →
      (hitCount M U : ℝ) / ((stage M).cnt : ℝ) ≤ (hitCount m U : ℝ) / ((stage m).cnt : ℝ) := by
    intro U m M hmM
    induction M, hmM using Nat.le_induction with
    | base => exact le_rfl
    | succ k hmk ih =>
      set st := stAt k
      have hcnt_eq : (stage (k + 1)).cnt = (stage k).cnt * st.branch := st.cnt_eq
      have hbranch_pos : 0 < st.branch := by have := st.branch_ge; omega
      let par : Fin (stage (k + 1)).cnt → Fin (stage k).cnt := fun idx =>
        ⟨idx.1 / st.branch, (Nat.div_lt_iff_lt_mul hbranch_pos).mpr (hcnt_eq ▸ idx.2)⟩
      set Hk1 := (Finset.univ : Finset (Fin (stage (k + 1)).cnt)).filter
        (fun i => (Icc ((stage (k + 1)).ivl i).1 ((stage (k + 1)).ivl i).2 ∩ U).Nonempty)
      set Hk := (Finset.univ : Finset (Fin (stage k).cnt)).filter
        (fun i => (Icc ((stage k).ivl i).1 ((stage k).ivl i).2 ∩ U).Nonempty)
      have hmaps : ∀ idx ∈ Hk1, par idx ∈ Hk := by
        intro idx hidx
        rw [Finset.mem_filter] at hidx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hidx.2 with ⟨x, hxI, hxU⟩
        exact ⟨x, st.nested idx hxI, hxU⟩
      have hfiber_le : ∀ p0 ∈ Hk, (Hk1.filter (fun idx => par idx = p0)).card ≤ st.branch := by
        intro p0 _
        let fmod : Fin (stage (k + 1)).cnt → Fin st.branch := fun idx =>
          ⟨idx.1 % st.branch, Nat.mod_lt _ hbranch_pos⟩
        have hinj : Set.InjOn fmod (Hk1.filter (fun idx => par idx = p0)) := by
          intro a ha b hb heq
          have ha' : par a = p0 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
          have hb' : par b = p0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
          have hd : a.1 / st.branch = b.1 / st.branch := by
            have := ha'.trans hb'.symm
            exact congrArg Fin.val this
          have hm : a.1 % st.branch = b.1 % st.branch := congrArg Fin.val heq
          have h1 := Nat.div_add_mod a.1 st.branch
          have h2 := Nat.div_add_mod b.1 st.branch
          exact Fin.ext (by rw [← h1, ← h2, hd, hm])
        calc (Hk1.filter (fun idx => par idx = p0)).card
            = ((Hk1.filter (fun idx => par idx = p0)).image fmod).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ : Finset (Fin st.branch)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = st.branch := by simp
      have hcard_step : Hk1.card ≤ Hk.card * st.branch := by
        calc Hk1.card = ∑ p0 ∈ Hk, (Hk1.filter (fun idx => par idx = p0)).card :=
              Finset.card_eq_sum_card_fiberwise hmaps
          _ ≤ ∑ _p0 ∈ Hk, st.branch := Finset.sum_le_sum hfiber_le
          _ = Hk.card * st.branch := by simp
      have hstep_div : (hitCount (k + 1) U : ℝ) / ((stage (k + 1)).cnt : ℝ) ≤
          (hitCount k U : ℝ) / ((stage k).cnt : ℝ) := by
        change (Hk1.card : ℝ) / ((stage (k + 1)).cnt : ℝ) ≤ (Hk.card : ℝ) / ((stage k).cnt : ℝ)
        have hcntR : ((stage (k + 1)).cnt : ℝ) = ((stage k).cnt : ℝ) * (st.branch : ℝ) := by
          exact_mod_cast hcnt_eq
        rw [hcntR]
        have hck : (0 : ℝ) < ((stage k).cnt : ℝ) := Nat.cast_pos.mpr (stage k).cnt_pos
        have hbr : (0 : ℝ) < (st.branch : ℝ) := Nat.cast_pos.mpr hbranch_pos
        rw [div_le_div_iff₀ (mul_pos hck hbr) hck]
        have hcr : (Hk1.card : ℝ) ≤ (Hk.card : ℝ) * (st.branch : ℝ) := by exact_mod_cast hcard_step
        nlinarith
      exact hstep_div.trans ih
  -- Uniform mass-distribution bound for ALL sets U of diameter ρ < (stage 0).L
  set Z1_0 := badFinset (p (Nat.unpair 1).1) (q (Nat.unpair 1).1)
  set Cstar : ℝ := max 1 ((64 * ((Z1_0.card : ℝ) + 1) * ((stage 0).C / (stage 0).c)) /
    (((stage 0).cnt : ℝ) * (stage 0).L ^ s))
  have hCstar_ge1 : 1 ≤ Cstar := le_max_left _ _
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le zero_lt_one hCstar_ge1
  have hcoeff_all : ∀ r : ℕ,
      64 * (((badFinset (p (Nat.unpair (r + 1)).1) (q (Nat.unpair (r + 1)).1)).card : ℝ) + 1) *
        ((stage r).C / (stage r).c) ≤ Cstar * (((stage r).cnt : ℝ) * (stage r).L ^ s) := by
    rintro (_ | k)
    · have hden_pos : 0 < ((stage 0).cnt : ℝ) * (stage 0).L ^ s :=
        mul_pos (Nat.cast_pos.mpr (stage 0).cnt_pos) (Real.rpow_pos_of_pos (stage 0).L_pos s)
      have hle : (64 * ((Z1_0.card : ℝ) + 1) * ((stage 0).C / (stage 0).c)) /
          (((stage 0).cnt : ℝ) * (stage 0).L ^ s) ≤ Cstar :=
        le_max_right (1 : ℝ) _
      exact (div_le_iff₀ hden_pos).mp hle
    · have hgap : 64 * (((badFinset (p (Nat.unpair (k + 2)).1) (q (Nat.unpair (k + 2)).1)).card : ℝ) + 1) *
          ((stage (k + 1)).C / (stage (k + 1)).c) ≤ ((stage (k + 1)).cnt : ℝ) * (stage (k + 1)).L ^ s :=
        (stAt k).gap_lower
      have hnn : 0 ≤ ((stage (k + 1)).cnt : ℝ) * (stage (k + 1)).L ^ s :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt (stage (k + 1)).L_pos) s)
      exact hgap.trans (le_mul_of_one_le_left hnn hCstar_ge1)
  have hmass_bound : ∀ (U : Set ℝ) (ρ : ℝ), 0 < ρ → ρ < (stage 0).L →
      (∀ x ∈ U, ∀ y ∈ U, |x - y| ≤ ρ) →
      ∃ m0 : ℕ, ∀ M ≥ m0, (hitCount M U : ℝ) / ((stage M).cnt : ℝ) ≤ Cstar * ρ ^ s := by
    intro U ρ hρ0 hρL hdiamU
    -- Find m with (stage (m + 1)).L ≤ ρ < (stage m).L
    have hex_small : ∃ k : ℕ, (stage k).L ≤ ρ := by
      have ht : Tendsto (fun k : ℕ => (stage 0).L * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (stage 0).L
      obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hρ0)).exists
      exact ⟨k, (hL_decay k).trans (le_of_lt hk)⟩
    set kmin : ℕ := Nat.find hex_small
    have hkmin_le : (stage kmin).L ≤ ρ := Nat.find_spec hex_small
    have hkmin_pos : 0 < kmin := by
      by_contra h0
      have hkeq : kmin = 0 := by omega
      rw [hkeq] at hkmin_le
      linarith
    set m : ℕ := kmin - 1
    have hm1_eq : m + 1 = kmin := by omega
    have hLm1_le : (stage (m + 1)).L ≤ ρ := hm1_eq.symm ▸ hkmin_le
    have hρ_lt_Lm : ρ < (stage m).L := by
      by_contra hge
      have hle : (stage m).L ≤ ρ := le_of_not_gt hge
      have := Nat.find_min hex_small (show m < kmin by omega) hle
      exact this
    refine ⟨m + 1, fun M hM => ?_⟩
    have hmono := hhit_mono U (m + 1) M hM
    refine hmono.trans ?_
    set st := stAt m
    have hsep_bound := card_separated_hits_le (stage (m + 1)).ivl (stage (m + 1)).G
      (lt_trans (stage (m + 1)).L_pos (stage (m + 1)).G_gt) (stage (m + 1)).sep U ρ (le_of_lt hρ0) hdiamU
    have hcnt_posR : (0 : ℝ) < ((stage (m + 1)).cnt : ℝ) := Nat.cast_pos.mpr (stage (m + 1)).cnt_pos
    by_cases hltG : ρ < (stage (m + 1)).G
    · rw [if_pos hltG] at hsep_bound
      have h1 : (hitCount (m + 1) U : ℝ) / ((stage (m + 1)).cnt : ℝ) ≤
          1 / ((stage (m + 1)).cnt : ℝ) :=
        div_le_div_of_nonneg_right hsep_bound (le_of_lt hcnt_posR)
      have h2 : 1 / ((stage (m + 1)).cnt : ℝ) ≤ (stage (m + 1)).L ^ s := by
        rw [div_le_iff₀ hcnt_posR, mul_comm]
        exact st.mass_lower
      have h3 : (stage (m + 1)).L ^ s ≤ ρ ^ s :=
        Real.rpow_le_rpow (le_of_lt (stage (m + 1)).L_pos) hLm1_le (le_of_lt hs0)
      have h4 : ρ ^ s ≤ Cstar * ρ ^ s := le_mul_of_one_le_left (Real.rpow_nonneg (le_of_lt hρ0) s) hCstar_ge1
      linarith
    · rw [if_neg hltG] at hsep_bound
      have hcnt_eqR : ((stage (m + 1)).cnt : ℝ) = ((stage m).cnt : ℝ) * (st.branch : ℝ) := by
        exact_mod_cast st.cnt_eq
      have hGm1_pos : 0 < (stage (m + 1)).G := lt_trans (stage (m + 1)).L_pos (stage (m + 1)).G_gt
      have hbr_pos : (0 : ℝ) < (st.branch : ℝ) := by have := st.branch_ge; exact_mod_cast (show 0 < st.branch by omega)
      have hcm_pos : (0 : ℝ) < ((stage m).cnt : ℝ) := Nat.cast_pos.mpr (stage m).cnt_pos
      have hZm1 : (0 : ℝ) < ((badFinset (p (Nat.unpair (m + 1)).1) (q (Nat.unpair (m + 1)).1)).card : ℝ) + 1 := by
        positivity
      set coeff_m : ℝ := 64 * (((badFinset (p (Nat.unpair (m + 1)).1) (q (Nat.unpair (m + 1)).1)).card : ℝ) + 1) *
        ((stage m).C / (stage m).c)
      have hcoeff_le : coeff_m ≤ Cstar * (((stage m).cnt : ℝ) * (stage m).L ^ s) := hcoeff_all m
      have hdiv1 : (hitCount (m + 1) U : ℝ) / ((stage (m + 1)).cnt : ℝ) ≤
          2 * ρ / (((stage m).cnt : ℝ) * ((st.branch : ℝ) * (stage (m + 1)).G)) := by
        calc (hitCount (m + 1) U : ℝ) / ((stage (m + 1)).cnt : ℝ)
            ≤ (2 * ρ / (stage (m + 1)).G) / ((stage (m + 1)).cnt : ℝ) :=
              div_le_div_of_nonneg_right hsep_bound (le_of_lt hcnt_posR)
          _ = 2 * ρ / (((stage m).cnt : ℝ) * ((st.branch : ℝ) * (stage (m + 1)).G)) := by
              rw [hcnt_eqR]; field_simp [ne_of_gt hGm1_pos, ne_of_gt hcm_pos, ne_of_gt hbr_pos]
      have hbg := st.branch_gap
      have hC_pos : 0 < (stage m).C := lt_of_lt_of_le (stage m).c_pos (stage m).c_le_C
      have hbg_pos : 0 < (stage m).c * (stage m).L /
          (32 * (((badFinset (p (Nat.unpair (m + 1)).1) (q (Nat.unpair (m + 1)).1)).card : ℝ) + 1) * (stage m).C) :=
        div_pos (mul_pos (stage m).c_pos (stage m).L_pos) (by positivity)
      have hdiv2 : 2 * ρ / (((stage m).cnt : ℝ) * ((st.branch : ℝ) * (stage (m + 1)).G)) ≤
          coeff_m * (ρ / (stage m).L) / ((stage m).cnt : ℝ) := by
        have hden_le : ((stage m).cnt : ℝ) * ((stage m).c * (stage m).L /
            (32 * (((badFinset (p (Nat.unpair (m + 1)).1) (q (Nat.unpair (m + 1)).1)).card : ℝ) + 1) * (stage m).C)) ≤
            ((stage m).cnt : ℝ) * ((st.branch : ℝ) * (stage (m + 1)).G) :=
          mul_le_mul_of_nonneg_left hbg (le_of_lt hcm_pos)
        calc 2 * ρ / (((stage m).cnt : ℝ) * ((st.branch : ℝ) * (stage (m + 1)).G))
            ≤ 2 * ρ / (((stage m).cnt : ℝ) * ((stage m).c * (stage m).L /
                (32 * (((badFinset (p (Nat.unpair (m + 1)).1) (q (Nat.unpair (m + 1)).1)).card : ℝ) + 1) *
                  (stage m).C))) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hcm_pos hbg_pos) hden_le
          _ = coeff_m * (ρ / (stage m).L) / ((stage m).cnt : ℝ) := by
              dsimp only [coeff_m]
              field_simp [ne_of_gt hcm_pos, ne_of_gt (stage m).c_pos, ne_of_gt (stage m).L_pos,
                ne_of_gt hZm1, ne_of_gt hC_pos]
              ring
      have hratio : ρ / (stage m).L ≤ ρ ^ s / (stage m).L ^ s := by
        rw [← Real.div_rpow (le_of_lt hρ0) (le_of_lt (stage m).L_pos)]
        have hle1 : ρ / (stage m).L ≤ 1 := (div_le_one (stage m).L_pos).mpr (le_of_lt hρ_lt_Lm)
        have hnn : 0 ≤ ρ / (stage m).L := div_nonneg (le_of_lt hρ0) (le_of_lt (stage m).L_pos)
        calc ρ / (stage m).L = (ρ / (stage m).L) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (ρ / (stage m).L) ^ s := Real.rpow_le_rpow_of_exponent_ge' hnn hle1 (le_of_lt hs0) (le_of_lt hs1)
      have hdiv3 : coeff_m * (ρ / (stage m).L) / ((stage m).cnt : ℝ) ≤ Cstar * ρ ^ s := by
        have hcoeff_nn : 0 ≤ coeff_m := by
          dsimp only [coeff_m]
          have hc0 := (stage m).c_pos
          positivity
        calc coeff_m * (ρ / (stage m).L) / ((stage m).cnt : ℝ)
            ≤ coeff_m * (ρ ^ s / (stage m).L ^ s) / ((stage m).cnt : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hcoeff_nn) (le_of_lt hcm_pos)
          _ = (coeff_m / (((stage m).cnt : ℝ) * (stage m).L ^ s)) * ρ ^ s := by
              field_simp [ne_of_gt hcm_pos, ne_of_gt (Real.rpow_pos_of_pos (stage m).L_pos s)]
          _ ≤ Cstar * ρ ^ s := by
              have h1 : coeff_m / (((stage m).cnt : ℝ) * (stage m).L ^ s) ≤ Cstar :=
                (div_le_iff₀ (mul_pos hcm_pos (Real.rpow_pos_of_pos (stage m).L_pos s))).mpr hcoeff_le
              exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hρ0) s)
      exact hdiv1.trans (hdiv2.trans hdiv3)
  -- Deduce 0 < μH[s] K directly from hausdorffMeasure_apply and compactness of K
  have hμ_pos : ENNReal.ofReal (1 / (Cstar * (2 : ℝ) ^ s)) ≤ μH[s] K := by
    rw [Measure.hausdorffMeasure_apply]
    set δ0 : ℝ≥0∞ := ENNReal.ofReal ((stage 0).L / 4)
    have hδ0_pos : 0 < δ0 := ENNReal.ofReal_pos.mpr (by linarith [(stage 0).L_pos])
    refine le_iSup₂_of_le δ0 hδ0_pos ?_
    refine le_iInf fun t => le_iInf fun ht_cov => le_iInf fun ht_diam => ?_
    -- Show ENNReal.ofReal (1 / (Cstar * 2^s)) ≤ ∑' n, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s
    by_cases htop : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) = ∞
    · rw [htop]; exact le_top
    have hfin_tsum : (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s) ≠ ∞ := htop
    set S_val : ℝ := (∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s).toReal
    suffices hreal : 1 / (Cstar * (2 : ℝ) ^ s) ≤ S_val by
      calc ENNReal.ofReal (1 / (Cstar * (2 : ℝ) ^ s))
          ≤ ENNReal.ofReal S_val := ENNReal.ofReal_le_ofReal hreal
        _ = ∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s := ENNReal.ofReal_toReal hfin_tsum
    -- Prove 1 ≤ Cstar * 2^s * S_val + Cstar * 2^s * ε^s * G_s for every small ε > 0
    have hgeom_s : Summable (fun n : ℕ => ((1 / 2 : ℝ) ^ s) ^ n) := by
      apply summable_geometric_of_lt_one (by positivity)
      exact Real.rpow_lt_one (by norm_num) (by norm_num) hs0
    set Gs : ℝ := ∑' n : ℕ, ((1 / 2 : ℝ) ^ s) ^ n
    have hGs_pos : 0 ≤ Gs := tsum_nonneg fun _ => by positivity
    have hfor_eps : ∀ ε : ℝ, 0 < ε → ε ≤ (stage 0).L / 8 →
        1 ≤ Cstar * (2 : ℝ) ^ s * S_val + Cstar * (2 : ℝ) ^ s * ε ^ s * Gs := by
      intro ε hε0 hεL
      -- Build open neighborhoods U n ⊇ t n
      let ρn : ℕ → ℝ := fun n => (ediam (t n)).toReal + ε * (1 / 2 : ℝ) ^ n
      let U : ℕ → Set ℝ := fun n =>
        if hne : (t n).Nonempty then
          Ioo (hne.some - ρn n) (hne.some + ρn n)
        else ∅
      have hU_open : ∀ n, IsOpen (U n) := fun n => by
        dsimp only [U]; split_ifs <;> [exact isOpen_Ioo; exact isOpen_empty]
      have ht_sub_U : ∀ n, t n ⊆ U n := by
        intro n x hx
        have hne : (t n).Nonempty := ⟨x, hx⟩
        dsimp only [U]
        rw [dif_pos hne]
        have hdist : dist x hne.some ≤ (ediam (t n)).toReal := by
          have h1 : edist x hne.some ≤ ediam (t n) := Metric.edist_le_ediam_of_mem hx hne.some_mem
          have h2 : ediam (t n) ≠ ∞ := ne_of_lt (lt_of_le_of_lt (ht_diam n) ENNReal.ofReal_lt_top)
          rw [← ENNReal.toReal_le_toReal (edist_ne_top _ _) h2] at h1
          simpa [dist_edist] using h1
        have hρ_gt : (ediam (t n)).toReal < ρn n := by
          dsimp only [ρn]; linarith [show 0 < ε * (1 / 2 : ℝ) ^ n by positivity]
        rw [Real.dist_eq, abs_le] at hdist
        exact ⟨by linarith, by linarith⟩
      have hK_cov_U : K ⊆ ⋃ n : ℕ, U n :=
        ht_cov.trans (iUnion_mono ht_sub_U)
      obtain ⟨F, hKF⟩ := hK_compact.elim_finite_subcover U hU_open hK_cov_U
      -- By Cantor intersection, ∃ M0, E M0 ⊆ ⋃ n ∈ F, U n
      have hOpen_F : IsOpen (⋃ n ∈ F, U n) := isOpen_biUnion fun n _ => hU_open n
      have hex_M0 : ∃ M0 : ℕ, E M0 ⊆ ⋃ n ∈ F, U n := by
        by_contra hnone
        push Not at hnone
        have hne_diff : ∀ m, (E m \ ⋃ n ∈ F, U n).Nonempty := by
          intro m
          rcases not_subset.mp (hnone m) with ⟨x, hxE, hxU⟩
          exact ⟨x, hxE, hxU⟩
        have hcomp_diff : ∀ m, IsCompact (E m \ ⋃ n ∈ F, U n) := fun m =>
          (hE_compact m).diff hOpen_F
        have hanti_diff : Antitone (fun m => E m \ ⋃ n ∈ F, U n) := fun i j hij =>
          sdiff_subset_sdiff_left (hE_anti hij)
        obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          (fun m => E m \ ⋃ n ∈ F, U n) (fun m => hanti_diff (Nat.le_succ m))
          hne_diff (hcomp_diff 0) (fun m => (hcomp_diff m).isClosed)
        have hxK : x ∈ K := mem_iInter.mpr fun m => (mem_iInter.mp hx m).1
        have hxNotU : x ∉ ⋃ n ∈ F, U n := (mem_iInter.mp hx 0).2
        exact hxNotU (hKF hxK)
      rcases hex_M0 with ⟨M0, hEM0⟩
      -- Choose M ≥ M0 large enough for hmass_bound on every n ∈ F with (t n).Nonempty
      have hex_m_all : ∀ n : ℕ, ∃ m_n : ℕ, ∀ M ≥ m_n,
          (hitCount M (U n) : ℝ) / ((stage M).cnt : ℝ) ≤
            if (t n).Nonempty then Cstar * (2 * ρn n) ^ s else 0 := by
        intro n
        by_cases hne : (t n).Nonempty
        · rw [if_pos hne]
          have hρn_pos : 0 < 2 * ρn n := by
            dsimp only [ρn]
            have : 0 ≤ (ediam (t n)).toReal := ENNReal.toReal_nonneg
            have : 0 < ε * (1 / 2 : ℝ) ^ n := by positivity
            linarith
          have hρn_lt : 2 * ρn n < (stage 0).L := by
            have hd_le : (ediam (t n)).toReal ≤ (stage 0).L / 4 := by
              have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht_diam n)
              rwa [ENNReal.toReal_ofReal (by linarith [(stage 0).L_pos])] at h1
            have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            dsimp only [ρn]
            nlinarith
          have hdiamUn : ∀ x ∈ U n, ∀ y ∈ U n, |x - y| ≤ 2 * ρn n := by
            intro x hx y hy
            dsimp only [U] at hx hy
            rw [dif_pos hne] at hx hy
            rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
          exact hmass_bound (U n) (2 * ρn n) hρn_pos hρn_lt hdiamUn
        · rw [if_neg hne]
          refine ⟨0, fun M _ => ?_⟩
          have hUn_empty : U n = ∅ := by dsimp only [U]; rw [dif_neg hne]
          have hhc : hitCount M (U n) = 0 := by
            dsimp only [hitCount]
            rw [hUn_empty]
            simp
          rw [hhc]; simp
      choose m_fn hm_fn using hex_m_all
      set M : ℕ := max M0 (F.sup m_fn)
      have hM_M0 : M0 ≤ M := le_max_left _ _
      have hEM : E M ⊆ ⋃ n ∈ F, U n := (hE_anti hM_M0).trans hEM0
      -- Every interval i : Fin (stage M).cnt intersects some U n (n ∈ F)
      have hcover_idx : (Finset.univ : Finset (Fin (stage M).cnt)) ⊆
          F.biUnion (fun n => (Finset.univ : Finset (Fin (stage M).cnt)).filter
            (fun i => (Icc ((stage M).ivl i).1 ((stage M).ivl i).2 ∩ U n).Nonempty)) := by
        intro i _
        have hxI : ((stage M).ivl i).1 ∈ Icc ((stage M).ivl i).1 ((stage M).ivl i).2 :=
          left_mem_Icc.mpr (by linarith [(stage M).len_eq i, (stage M).L_pos])
        have hxE : ((stage M).ivl i).1 ∈ E M := mem_iUnion.mpr ⟨i, hxI⟩
        have hxU := hEM hxE
        simp only [mem_iUnion, exists_prop] at hxU
        rcases hxU with ⟨n, hnF, hxnU⟩
        rw [Finset.mem_biUnion]
        exact ⟨n, hnF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨((stage M).ivl i).1, hxI, hxnU⟩⟩⟩
      have hcard_sum : (stage M).cnt ≤ ∑ n ∈ F, hitCount M (U n) := by
        calc (stage M).cnt = (Finset.univ : Finset (Fin (stage M).cnt)).card := by simp
          _ ≤ (F.biUnion (fun n => (Finset.univ : Finset (Fin (stage M).cnt)).filter
                (fun i => (Icc ((stage M).ivl i).1 ((stage M).ivl i).2 ∩ U n).Nonempty))).card :=
              Finset.card_le_card hcover_idx
          _ ≤ ∑ n ∈ F, hitCount M (U n) := Finset.card_biUnion_le
      have h1_le_sum : (1 : ℝ) ≤ ∑ n ∈ F, (hitCount M (U n) : ℝ) / ((stage M).cnt : ℝ) := by
        rw [← Finset.sum_div]
        have hcnt_posR : (0 : ℝ) < ((stage M).cnt : ℝ) := Nat.cast_pos.mpr (stage M).cnt_pos
        rw [one_le_div hcnt_posR]
        exact_mod_cast hcard_sum
      have hsum_ub : ∑ n ∈ F, (hitCount M (U n) : ℝ) / ((stage M).cnt : ℝ) ≤
          ∑ n ∈ F, (if (t n).Nonempty then Cstar * (2 : ℝ) ^ s *
            ((ediam (t n)).toReal ^ s + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ n) else 0) := by
        refine Finset.sum_le_sum fun n hnF => ?_
        have hMn : m_fn n ≤ M := le_trans (Finset.le_sup (f := m_fn) hnF) (le_max_right _ _)
        have hbn := hm_fn n M hMn
        split_ifs at hbn ⊢ with hne
        · refine hbn.trans ?_
          have h2r : (2 * ρn n) ^ s = (2 : ℝ) ^ s * (ρn n) ^ s :=
            Real.mul_rpow (by norm_num) (by
              dsimp only [ρn]; linarith [ENNReal.toReal_nonneg (a := ediam (t n)),
                show 0 < ε * (1 / 2 : ℝ) ^ n by positivity])
          have hadd : (ρn n) ^ s ≤ (ediam (t n)).toReal ^ s + (ε * (1 / 2 : ℝ) ^ n) ^ s :=
            rpow_add_le_rpow_add_rpow ENNReal.toReal_nonneg (by positivity) hs0 (le_of_lt hs1)
          have hmul_eps : (ε * (1 / 2 : ℝ) ^ n) ^ s = ε ^ s * ((1 / 2 : ℝ) ^ s) ^ n := by
            rw [Real.mul_rpow (le_of_lt hε0) (by positivity),
              ← Real.rpow_natCast ((1 / 2 : ℝ) ^ s) n,
              ← Real.rpow_natCast (1 / 2 : ℝ) n,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_comm (n : ℝ) s]
          rw [h2r, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hmul_eps ▸ hadd) (by positivity)
        · exact hbn
      have hterm_split : ∀ n ∈ F,
          (if (t n).Nonempty then Cstar * (2 : ℝ) ^ s *
            ((ediam (t n)).toReal ^ s + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ n) else 0) ≤
          Cstar * (2 : ℝ) ^ s * (⨆ _ : (t n).Nonempty, ediam (t n) ^ s).toReal +
          Cstar * (2 : ℝ) ^ s * ε ^ s * ((1 / 2 : ℝ) ^ s) ^ n := by
        intro n _
        by_cases hne : (t n).Nonempty
        · rw [if_pos hne]
          have hsup_eq : (⨆ _ : (t n).Nonempty, ediam (t n) ^ s).toReal = (ediam (t n)).toReal ^ s := by
            rw [ciSup_pos hne, ENNReal.toReal_rpow]
          rw [hsup_eq]; ring_nf; exact le_rfl
        · rw [if_neg hne]
          positivity
      have hF_diam_le : ∑ n ∈ F, (⨆ _ : (t n).Nonempty, ediam (t n) ^ s).toReal ≤ S_val := by
        have hF_enn : ∑ n ∈ F, (⨆ _ : (t n).Nonempty, ediam (t n) ^ s) ≤
            ∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ s :=
          ENNReal.sum_le_tsum F
        have hF_fin : ∀ n ∈ F, (⨆ _ : (t n).Nonempty, ediam (t n) ^ s) ≠ ∞ := fun n hn =>
          ne_of_lt (lt_of_le_of_lt ((Finset.single_le_sum (fun _ _ => zero_le) hn).trans hF_enn)
            (lt_top_iff_ne_top.mpr hfin_tsum))
        rw [← ENNReal.toReal_sum hF_fin]
        exact ENNReal.toReal_mono hfin_tsum hF_enn
      have hF_geom_le : ∑ n ∈ F, ((1 / 2 : ℝ) ^ s) ^ n ≤ Gs :=
        hgeom_s.sum_le_tsum F (fun _ _ => by positivity)
      calc (1 : ℝ) ≤ ∑ n ∈ F, (hitCount M (U n) : ℝ) / ((stage M).cnt : ℝ) := h1_le_sum
        _ ≤ ∑ n ∈ F, (if (t n).Nonempty then Cstar * (2 : ℝ) ^ s *
              ((ediam (t n)).toReal ^ s + ε ^ s * ((1 / 2 : ℝ) ^ s) ^ n) else 0) := hsum_ub
        _ ≤ ∑ n ∈ F, (Cstar * (2 : ℝ) ^ s * (⨆ _ : (t n).Nonempty, ediam (t n) ^ s).toReal +
              Cstar * (2 : ℝ) ^ s * ε ^ s * ((1 / 2 : ℝ) ^ s) ^ n) := Finset.sum_le_sum hterm_split
        _ = Cstar * (2 : ℝ) ^ s * (∑ n ∈ F, (⨆ _ : (t n).Nonempty, ediam (t n) ^ s).toReal) +
            Cstar * (2 : ℝ) ^ s * ε ^ s * (∑ n ∈ F, ((1 / 2 : ℝ) ^ s) ^ n) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ Cstar * (2 : ℝ) ^ s * S_val + Cstar * (2 : ℝ) ^ s * ε ^ s * Gs := by
            have h1 := mul_le_mul_of_nonneg_left hF_diam_le (by positivity : 0 ≤ Cstar * (2 : ℝ) ^ s)
            have h2 := mul_le_mul_of_nonneg_left hF_geom_le (by positivity : 0 ≤ Cstar * (2 : ℝ) ^ s * ε ^ s)
            linarith
    -- Let ε -> 0+ to conclude 1 ≤ Cstar * 2^s * S_val
    have h1_le : 1 ≤ Cstar * (2 : ℝ) ^ s * S_val := by
      by_contra hlt
      push Not at hlt
      set gap : ℝ := 1 - Cstar * (2 : ℝ) ^ s * S_val
      have hgap_pos : 0 < gap := by linarith
      set denom : ℝ := Cstar * (2 : ℝ) ^ s * (Gs + 1)
      have hdenom_pos : 0 < denom := by positivity
      set ε : ℝ := min ((stage 0).L / 8) ((gap / (2 * denom)) ^ s⁻¹)
      have hε_pos : 0 < ε := lt_min (by linarith [(stage 0).L_pos]) (Real.rpow_pos_of_pos (by positivity) _)
      have hε_le1 : ε ≤ (stage 0).L / 8 := min_le_left _ _
      have hε_le2 : ε ≤ (gap / (2 * denom)) ^ s⁻¹ := min_le_right _ _
      have hεs : ε ^ s ≤ gap / (2 * denom) := by
        calc ε ^ s ≤ ((gap / (2 * denom)) ^ s⁻¹) ^ s :=
              Real.rpow_le_rpow (le_of_lt hε_pos) hε_le2 (le_of_lt hs0)
          _ = gap / (2 * denom) := by
              rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hs0), Real.rpow_one]
      have htail_small : Cstar * (2 : ℝ) ^ s * ε ^ s * Gs ≤ gap / 2 := by
        have hGs_lt : Gs ≤ Gs + 1 := by linarith
        have h1 : Cstar * (2 : ℝ) ^ s * ε ^ s * Gs ≤ denom * (gap / (2 * denom)) := by
          dsimp only [denom]
          calc Cstar * (2 : ℝ) ^ s * ε ^ s * Gs
              ≤ Cstar * (2 : ℝ) ^ s * (gap / (2 * (Cstar * (2 : ℝ) ^ s * (Gs + 1)))) * (Gs + 1) := by
                have ha : Cstar * (2 : ℝ) ^ s * ε ^ s ≤
                    Cstar * (2 : ℝ) ^ s * (gap / (2 * (Cstar * (2 : ℝ) ^ s * (Gs + 1)))) :=
                  mul_le_mul_of_nonneg_left hεs (by positivity)
                exact mul_le_mul ha hGs_lt hGs_pos (by positivity)
            _ = Cstar * (2 : ℝ) ^ s * (Gs + 1) * (gap / (2 * (Cstar * (2 : ℝ) ^ s * (Gs + 1)))) := by ring
        have h2 : denom * (gap / (2 * denom)) = gap / 2 := by field_simp [ne_of_gt hdenom_pos]
        linarith
      have hcontra := hfor_eps ε hε_pos hε_le1
      linarith
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < Cstar * (2 : ℝ) ^ s)).mpr (by linarith)
  have hμ_ne_zero : μH[s] K ≠ 0 := by
    intro h0
    rw [h0, nonpos_iff_eq_zero] at hμ_pos
    exact absurd hμ_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  let sNN : ℝ≥0 := ⟨s, le_of_lt hs0⟩
  have hsNN_eq : (sNN : ℝ) = s := rfl
  have hμ_ne_zero' : μH[(sNN : ℝ)] K ≠ 0 := by simpa [hsNN_eq] using hμ_ne_zero
  have hdimK : (sNN : ℝ≥0∞) ≤ dimH K := le_dimH_of_hausdorffMeasure_ne_zero hμ_ne_zero'
  have hofReal : ENNReal.ofReal s = (sNN : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hs0)]
    rfl
  rw [hofReal]
  exact hdimK.trans (dimH_mono hK_sub)

private lemma le_dimH_preimage_fixed_s (aR s : ℝ) (ha0 : 0 < aR) (ha1 : aR < 1)
    (hs0 : 0 < s) (hsa : s < aR)
    (p q : ℕ → ℝ[X]) (hpq : ∀ n, q n ≠ 0 ∧ ∀ c : ℝ, p n ≠ C c * q n) :
    ENNReal.ofReal s ≤ dimH {x : ℝ | ∀ n, ratFn (p n) (q n) x ∈ targetSet aR} :=
  le_dimH_of_tower aR s ha1 hs0 hsa p q
    (stageSeq aR s ha0 ha1 hs0 hsa p q hpq)
    (stepSeq aR s ha0 ha1 hs0 hsa p q hpq)

end OMA.Proof_Erdos1154_R3_H1

open Set MeasureTheory Polynomial in
open scoped ENNReal in
theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_ii_R3.H1 := by
  intro a ha
  set aR : ℝ := a.toReal
  have ha_ne_top : a ≠ ∞ := ne_of_lt (lt_trans ha.2 ENNReal.one_lt_top)
  have haR_pos : 0 < aR := ENNReal.toReal_pos (ne_of_gt ha.1) ha_ne_top
  have haR_lt1 : aR < 1 := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.one_ne_top ha.2
    simpa using h1
  have ha_eq : ENNReal.ofReal aR = a := ENNReal.ofReal_toReal ha_ne_top
  refine ⟨OMA.Proof_Erdos1154_R3_H1.targetSet aR,
    OMA.Proof_Erdos1154_R3_H1.isGδ_targetSet aR,
    ha_eq ▸ OMA.Proof_Erdos1154_R3_H1.dimH_targetSet_le aR haR_pos, ?_⟩
  intro p q hpq
  by_contra hlt
  push Not at hlt
  set dVal : ℝ := (dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈
      OMA.Proof_Erdos1154_R3_H1.targetSet aR}).toReal
  have hlt_real : dVal < aR := ENNReal.toReal_strict_mono ha_ne_top hlt
  set s : ℝ := (dVal + aR) / 2
  have hs0 : 0 < s := by
    have hd0 : 0 ≤ dVal := ENNReal.toReal_nonneg
    dsimp only [s]
    linarith
  have hsa : s < aR := by dsimp only [s]; linarith
  have hs_le := OMA.Proof_Erdos1154_R3_H1.le_dimH_preimage_fixed_s aR s haR_pos haR_lt1 hs0 hsa p q hpq
  have hdim_lt : dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈
      OMA.Proof_Erdos1154_R3_H1.targetSet aR} < ENNReal.ofReal s := by
    have hdim_ne_top : dimH {x : ℝ | ∀ n, (p n).eval x / (q n).eval x ∈
        OMA.Proof_Erdos1154_R3_H1.targetSet aR} ≠ ∞ := ne_of_lt (lt_trans hlt (lt_trans ha.2 ENNReal.one_lt_top))
    rw [← ENNReal.ofReal_toReal hdim_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hs0).mpr (by dsimp only [s, dVal] at hlt_real ⊢; linarith)
  exact not_lt_of_ge hs_le hdim_lt
