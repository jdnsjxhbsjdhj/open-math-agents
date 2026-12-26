import OMAStatements.S_mo_98078
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.PartitionOfUnity
namespace MO98078Proof

universe u v

section BanachPowerSeries

variable {E : Type u} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]

private class NormOneLeOne (E : Type*) [Norm E] [One E] : Prop where
  le_one : ‖(1 : E)‖ ≤ 1

open scoped Matrix.Norms.Operator in
local instance instNormOneLeOneMatrix (R : Type*) [NormedRing R] [NormOneClass R] (n : ℕ) :
    NormOneLeOne (Matrix (Fin n) (Fin n) R) := by
  refine ⟨?_⟩
  rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.sup_le fun i _ => by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h :
      (Finset.univ.sup fun i : Fin n => ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) R) i j‖₊) ≤ 1)

variable [NormOneLeOne E]

omit [NormedAlgebra ℂ E] [CompleteSpace E] in
private lemma norm_pow_le_pow {x : E} {c : ℝ} (hx : ‖x‖ ≤ c) :
    ∀ k : ℕ, ‖x ^ k‖ ≤ c ^ k
  | 0 => by simpa using (NormOneLeOne.le_one (E := E))
  | k + 1 => by
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (norm_pow_le_pow hx k) hx (norm_nonneg _)
          (pow_nonneg ((norm_nonneg x).trans hx) k))

omit [CompleteSpace E] [NormOneLeOne E] in
private lemma eq_of_hasDerivAt_zero_on_Ioo {F : ℝ → E} {a b : ℝ} (ha : a < 0) (hb : 1 < b)
    (hF : ∀ t ∈ Set.Ioo a b, HasDerivAt F 0 t) : F 1 = F 0 :=
  ((convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
    (fun s hs => (hF s ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩).differentiableAt.differentiableWithinAt)
    (fun s hs => ((hF s ⟨lt_of_lt_of_le ha hs.1, lt_of_le_of_lt hs.2 hb⟩).hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)).trans (by ext; simp))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)).symm

omit [CompleteSpace E] [NormOneLeOne E] in
private lemma hasDerivAt_pow_of_commute {f : ℝ → E} {f' : E} {t : ℝ}
    (hf : HasDerivAt f f' t) (hc : Commute (f t) f') :
    ∀ k : ℕ, HasDerivAt (fun s => f s ^ k) ((k : ℂ) • (f t ^ (k - 1) * f')) t
  | 0 => by simpa using hasDerivAt_const t (1 : E)
  | 1 => by simpa using hf
  | k + 2 => by
      have ih := hasDerivAt_pow_of_commute hf hc (k + 1)
      have hmul : HasDerivAt (fun s => f s ^ (k + 1) * f s)
          (((k + 1 : ℕ) : ℂ) • (f t ^ k * f') * f t + f t ^ (k + 1) * f') t :=
        ih.mul hf
      have hrw : ((k + 1 : ℕ) : ℂ) • (f t ^ k * f') * f t + f t ^ (k + 1) * f' =
          ((k + 2 : ℕ) : ℂ) • (f t ^ (k + 1) * f') := by
        rw [smul_mul_assoc, mul_assoc, hc.symm.eq, ← mul_assoc, ← pow_succ,
          show ((k + 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
          add_smul, one_smul]
      rw [hrw] at hmul; simpa only [pow_succ, show k + 2 - 1 = k + 1 from rfl] using hmul

omit [NormOneLeOne E] in
private lemma hasDerivAt_tsum_on_Ioo {g g' : ℕ → ℝ → E} {u : ℕ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hu : Summable u)
    (hderiv : ∀ k, ∀ s ∈ Set.Icc a b, HasDerivAt (g k) (g' k s) s)
    (hbound : ∀ k, ∀ s ∈ Set.Icc a b, ‖g' k s‖ ≤ u k)
    (hsum0 : ∀ s ∈ Set.Icc a b, Summable (fun k => g k s)) :
    HasDerivAt (fun s => ∑' k, g k s) (∑' k, g' k t) t := by
  have htI : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
  have hsum' : ∀ s ∈ Set.Icc a b, Summable (fun k => g' k s) := fun s hs =>
    Summable.of_norm_bounded hu (fun k => hbound k s hs)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' k : ℕ, u (k + N) ≤ ε / 4 := by
    have h1 := hu.hasSum.tendsto_sum_nat
    have h2 : ∀ N : ℕ, ∑' k : ℕ, u (k + N) = (∑' k, u k) - ∑ k ∈ Finset.range N, u k :=
      fun N => eq_sub_iff_add_eq'.mpr (hu.sum_add_tsum_nat_add N)
    have htend : Filter.Tendsto (fun N : ℕ => ∑' k : ℕ, u (k + N)) Filter.atTop (nhds 0) := by
      simpa only [h2, sub_self] using (tendsto_const_nhds (x := ∑' k, u k)).sub h1
    obtain ⟨N, hN⟩ := ((tendsto_order.mp htend).2 (ε / 4) (by linarith)).exists
    exact ⟨N, hN.le⟩
  have hfin : HasDerivAt (fun s => ∑ k ∈ Finset.range N, g k s)
      (∑ k ∈ Finset.range N, g' k t) t :=
    HasDerivAt.fun_sum (u := Finset.range N) (fun k _ => hderiv k t htI)
  have hfinO := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hfin) (half_pos hε)
  filter_upwards [hfinO, Icc_mem_nhds ht.1 ht.2] with s hs hsI
  have hsplit_s := (hsum0 s hsI).sum_add_tsum_nat_add N
  have hsplit_t := (hsum0 t htI).sum_add_tsum_nat_add N
  have hsplit_d := (hsum' t htI).sum_add_tsum_nat_add N
  have htail_diff : ∀ k : ℕ, ‖g (k + N) s - g (k + N) t‖ ≤ u (k + N) * ‖s - t‖ := fun k =>
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hderiv (k + N) r hr).hasDerivWithinAt)
      (fun r hr => hbound (k + N) r hr) htI hsI
  have hst1 : Summable (fun k : ℕ => g (k + N) s) := (summable_nat_add_iff N).mpr (hsum0 s hsI)
  have hst2 : Summable (fun k : ℕ => g (k + N) t) := (summable_nat_add_iff N).mpr (hsum0 t htI)
  have hst3 : Summable (fun k : ℕ => g' (k + N) t) := (summable_nat_add_iff N).mpr (hsum' t htI)
  have htu : Summable (fun k : ℕ => u (k + N)) := (summable_nat_add_iff N).mpr hu
  have htsub : Summable (fun k : ℕ => ‖g (k + N) s - g (k + N) t‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) htail_diff (htu.mul_right _)
  have hrem1 : ‖(∑' k, g (k + N) s) - (∑' k, g (k + N) t)‖ ≤ (ε / 4) * ‖s - t‖ := by
    rw [← hst1.tsum_sub hst2]
    calc ‖∑' k, (g (k + N) s - g (k + N) t)‖
        ≤ ∑' k, ‖g (k + N) s - g (k + N) t‖ := norm_tsum_le_tsum_norm htsub
      _ ≤ ∑' k, u (k + N) * ‖s - t‖ := htsub.tsum_le_tsum htail_diff (htu.mul_right _)
      _ = (∑' k, u (k + N)) * ‖s - t‖ := tsum_mul_right
      _ ≤ (ε / 4) * ‖s - t‖ := mul_le_mul_of_nonneg_right hN (norm_nonneg _)
  have hrem2 : ‖(s - t) • ∑' k, g' (k + N) t‖ ≤ (ε / 4) * ‖s - t‖ := by
    rw [norm_smul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have hst3n : Summable (fun k : ℕ => ‖g' (k + N) t‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound (k + N) t htI) htu
    calc ‖∑' k, g' (k + N) t‖
        ≤ ∑' k, ‖g' (k + N) t‖ := norm_tsum_le_tsum_norm hst3n
      _ ≤ ∑' k, u (k + N) := hst3n.tsum_le_tsum (fun k => hbound (k + N) t htI) htu
      _ ≤ ε / 4 := hN
  have heq : (∑' k, g k s) - (∑' k, g k t) - (s - t) • (∑' k, g' k t) =
      ((∑ k ∈ Finset.range N, g k s) - (∑ k ∈ Finset.range N, g k t) -
        (s - t) • (∑ k ∈ Finset.range N, g' k t)) +
      (((∑' k, g (k + N) s) - (∑' k, g (k + N) t)) -
        (s - t) • (∑' k, g' (k + N) t)) := by
    rw [← hsplit_s, ← hsplit_t, ← hsplit_d, smul_add]; abel
  rw [heq]
  calc ‖((∑ k ∈ Finset.range N, g k s) - (∑ k ∈ Finset.range N, g k t) -
          (s - t) • (∑ k ∈ Finset.range N, g' k t)) +
        (((∑' k, g (k + N) s) - (∑' k, g (k + N) t)) -
          (s - t) • (∑' k, g' (k + N) t))‖
      ≤ ε / 2 * ‖s - t‖ + ((ε / 4) * ‖s - t‖ + (ε / 4) * ‖s - t‖) :=
        (norm_add_le _ _).trans (add_le_add hs ((norm_sub_le _ _).trans (add_le_add hrem1 hrem2)))
    _ = ε * ‖s - t‖ := by ring

omit [NormOneLeOne E] in
private lemma exp_add_comm {a b : E} (h : Commute a b) :
    NormedSpace.exp (a + b) = NormedSpace.exp a * NormedSpace.exp b := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  exact NormedSpace.exp_add_of_commute h

omit [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneLeOne E] in
private lemma commute_tsum_left {f : ℕ → E} {y : E} (hc : ∀ k, Commute (f k) y) :
    Commute (∑' k, f k) y := by
  by_cases hs : Summable f
  · change (∑' k, f k) * y = y * (∑' k, f k)
    have h1 : HasSum (fun k => f k * y) ((∑' k, f k) * y) :=
      hs.hasSum.mul_right y
    have h2 : HasSum (fun k => y * f k) (y * (∑' k, f k)) :=
      hs.hasSum.mul_left y
    have heq : (fun k => f k * y) = (fun k => y * f k) := funext fun k => (hc k).eq
    rw [heq] at h1
    exact h1.unique h2
  · simp [tsum_eq_zero_of_not_summable hs]

private lemma hasDerivAt_exp_of_commute {f f' : ℝ → E} {M M' a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hM : 0 ≤ M)
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hc : ∀ s ∈ Set.Icc a b, Commute (f s) (f' s))
    (hb : ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ M)
    (hb' : ∀ s ∈ Set.Icc a b, ‖f' s‖ ≤ M') :
    HasDerivAt (fun s => NormedSpace.exp (f s)) (NormedSpace.exp (f t) * f' t) t := by
  have hexp : ∀ x : E, NormedSpace.exp x = ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) • x ^ k := fun x => by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp_rw [hexp]
  let g : ℕ → ℝ → E := fun k s => ((k.factorial : ℂ)⁻¹) • f s ^ k
  let g' : ℕ → ℝ → E := fun k s =>
    ((k.factorial : ℂ)⁻¹) • ((k : ℂ) • (f s ^ (k - 1) * f' s))
  let u : ℕ → ℝ := fun k => (k.factorial : ℝ)⁻¹ * ((k : ℝ) * (M ^ (k - 1) * M'))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hsimp : (fun k : ℕ => u (k + 1)) =
        fun k : ℕ => M' * ((k.factorial : ℝ)⁻¹ * M ^ k) := by
      ext k
      simp only [u, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk]
    rw [hsimp]
    exact ((Real.summable_pow_div_factorial M).mul_left M').congr fun k => by ring
  have hd : HasDerivAt (fun s => ∑' k, g k s) (∑' k, g' k t) t :=
    hasDerivAt_tsum_on_Ioo ht hu
      (fun k s hs => HasDerivAt.const_smul ((k.factorial : ℂ)⁻¹) (hasDerivAt_pow_of_commute (hf s hs) (hc s hs) k))
      (fun k s hs => by
        simp only [g', u, norm_smul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul
          (norm_pow_le_pow (hb s hs) (k - 1))
          (hb' s hs) (norm_nonneg _) (pow_nonneg hM _)))
      (fun s hs => Summable.of_norm_bounded (Real.summable_pow_div_factorial M) fun k => by
        simp only [g, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_pow_le_pow (hb s hs) k)
          (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hsum_eq : (∑' k, g' k t) = (∑' k, g k t) * f' t := by
    have hg0 : g' 0 t = 0 := by simp [g']
    have hshift : ∀ k : ℕ, g' (k + 1) t = g k t * f' t := fun k => by
      simp only [g', g, Nat.add_sub_cancel, smul_smul, smul_mul_assoc, Nat.factorial_succ,
        Nat.cast_mul]
      congr 1
      have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hk]
    have hsg : Summable (fun k => g k t) :=
      Summable.of_norm_bounded (Real.summable_pow_div_factorial M) fun k => by
        simp only [g, norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_pow_le_pow (hb t (Set.Ioo_subset_Icc_self ht)) k)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hsg' : Summable (fun k => g' k t) :=
      Summable.of_norm_bounded hu fun k => by
        have hs := Set.Ioo_subset_Icc_self ht
        simp only [g', u, norm_smul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul
          (norm_pow_le_pow (hb t hs) (k - 1))
          (hb' t hs) (norm_nonneg _) (pow_nonneg hM _))
    rw [hsg'.tsum_eq_zero_add, hg0, zero_add]
    simp_rw [hshift]
    exact (hsg.hasSum.mul_right (f' t)).tsum_eq
  rwa [hsum_eq] at hd

noncomputable def banachNegLog (w : E) : E :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℂ)⁻¹) • w ^ (k + 1)

noncomputable def banachLog (u : E) : E :=
  -banachNegLog (1 - u)

lemma summable_banachNegLog {w : E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : ‖w‖ ≤ r) :
    Summable (fun k : ℕ => (((k + 1 : ℕ) : ℂ)⁻¹) • w ^ (k + 1)) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_right r) fun k => by
    simp only [norm_smul, norm_inv, Complex.norm_natCast, pow_succ]
    have hinv : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    calc ((k + 1 : ℕ) : ℝ)⁻¹ * ‖w ^ k * w‖
        ≤ 1 * ‖w ^ k * w‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      _ ≤ r ^ k * r := by
          rw [one_mul]
          exact (norm_mul_le _ _).trans (mul_le_mul
            (norm_pow_le_pow hw k)
            hw (norm_nonneg _) (pow_nonneg hr0 k))

omit [CompleteSpace E] in
lemma norm_banachNegLog_le {w : E} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : ‖w‖ ≤ r) :
    ‖banachNegLog w‖ ≤ r / (1 - r) := by
  have hgeom : Summable (fun k : ℕ => r ^ k * r) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right r
  have hbd : ∀ k : ℕ, ‖(((k + 1 : ℕ) : ℂ)⁻¹) • w ^ (k + 1)‖ ≤ r ^ k * r := fun k => by
    simp only [norm_smul, norm_inv, Complex.norm_natCast, pow_succ]
    calc ((k + 1 : ℕ) : ℝ)⁻¹ * ‖w ^ k * w‖
        ≤ 1 * ‖w ^ k * w‖ := mul_le_mul_of_nonneg_right
            (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)) (norm_nonneg _)
      _ ≤ r ^ k * r := by
          rw [one_mul]
          exact (norm_mul_le _ _).trans (mul_le_mul
            (norm_pow_le_pow hw k)
            hw (norm_nonneg _) (pow_nonneg hr0 k))
  calc ‖banachNegLog w‖
      ≤ ∑' k : ℕ, ‖(((k + 1 : ℕ) : ℂ)⁻¹) • w ^ (k + 1)‖ :=
        norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgeom)
    _ ≤ ∑' k : ℕ, r ^ k * r :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgeom).tsum_le_tsum hbd hgeom
    _ = r / (1 - r) := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1]; ring

omit [NormedAlgebra ℂ E] in
lemma geom_mul_one_sub {y : E} (hy : ‖y‖ < 1) :
    (∑' k : ℕ, y ^ k) * (1 - y) = 1 := by
  have hs : Summable (fun k : ℕ => y ^ k) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg y) hy)
      (fun k => norm_pow_le_pow le_rfl k)
  rw [mul_sub, mul_one]
  have h1 : (∑' k : ℕ, y ^ k) * y = ∑' k : ℕ, y ^ (k + 1) := by
    simpa [pow_succ] using (hs.hasSum.mul_right y).tsum_eq.symm
  rw [h1, hs.tsum_eq_zero_add, pow_zero, add_sub_cancel_right]

lemma exp_banachLog {u : E} (hu : ‖1 - u‖ ≤ 1 / 2) :
    NormedSpace.exp (banachLog u) = u := by
  set w : E := 1 - u
  have hw : ‖w‖ ≤ 1 / 2 := hu
  let f : ℝ → E := fun s => banachNegLog ((s : ℂ) • w)
  let f' : ℝ → E := fun s => (∑' k : ℕ, ((s : ℂ) • w) ^ k) * w
  have hs_norm : ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ‖(s : ℂ) • w‖ ≤ 3 / 4 := fun s hs => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |s| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    calc |s| * ‖w‖ ≤ (3 / 2) * (1 / 2) :=
          mul_le_mul habs hw (norm_nonneg _) (by norm_num)
      _ = 3 / 4 := by norm_num
  have hf_deriv : ∀ t ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2), HasDerivAt f (f' t) t := fun t ht => by
    have hd := hasDerivAt_tsum_on_Ioo (a := -3 / 2) (b := 3 / 2)
      (g := fun k s => (((k + 1 : ℕ) : ℂ)⁻¹) • ((s : ℂ) • w) ^ (k + 1))
      (g' := fun k s => ((s : ℂ) • w) ^ k * w)
      (u := fun k => (3 / 4 : ℝ) ^ k * (1 / 2))
      ht ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
      (fun k s _ => by
        have hlin : HasDerivAt (fun r : ℝ => (r : ℂ) • w) w s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).smul_const w
        have hp := (hasDerivAt_pow_of_commute hlin ((Commute.refl w).smul_left _) (k + 1)).const_smul
          (((k + 1 : ℕ) : ℂ)⁻¹)
        have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.add_sub_cancel, smul_smul, inv_mul_cancel₀ hk, one_smul] at hp
        exact hp)
      (fun k s hs => (norm_mul_le _ _).trans (mul_le_mul
        (norm_pow_le_pow (hs_norm s hs) k)
        hw (norm_nonneg _) (by positivity)))
      (fun s hs => summable_banachNegLog (by norm_num) (by norm_num) (hs_norm s hs))
    have hsg : Summable (fun k : ℕ => ((t : ℂ) • w) ^ k) :=
      Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num) (by norm_num))
        fun k => norm_pow_le_pow (hs_norm t (Set.Ioo_subset_Icc_self ht)) k
    rwa [(hsg.hasSum.mul_right w).tsum_eq] at hd
  have hf_comm : ∀ s ∈ Set.Icc (-5 / 4 : ℝ) (5 / 4), Commute (f s) (f' s) := fun s _ => by
    have hcw : ∀ k : ℕ, Commute (((s : ℂ) • w) ^ k) w := fun k =>
      ((Commute.refl w).smul_left s).pow_left k
    refine commute_tsum_left fun k => Commute.smul_left ?_ _
    refine Commute.mul_right (commute_tsum_left fun j =>
      ((Commute.refl ((s : ℂ) • w)).pow_left j).pow_right (k + 1)).symm (hcw (k + 1))
  let G : ℝ → E := fun s => NormedSpace.exp (f s) * (1 - (s : ℂ) • w)
  have hG_deriv : ∀ t ∈ Set.Ioo (-5 / 4 : ℝ) (5 / 4), HasDerivAt G 0 t := fun t ht => by
    have hexp_d : HasDerivAt (fun s => NormedSpace.exp (f s))
        (NormedSpace.exp (f t) * f' t) t :=
      hasDerivAt_exp_of_commute (M := 3) (M' := 2) ht (by norm_num)
        (fun s hs => hf_deriv s ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        hf_comm
        (fun s hs => (norm_banachNegLog_le (by norm_num) (by norm_num)
          (hs_norm s ⟨by linarith [hs.1], by linarith [hs.2]⟩)).trans (by norm_num))
        (fun s hs => by
          have hsI : s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hbd : ∀ k : ℕ, ‖((s : ℂ) • w) ^ k‖ ≤ (3 / 4 : ℝ) ^ k := fun k =>
            norm_pow_le_pow (hs_norm s hsI) k
          have hgs : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
            summable_geometric_of_lt_one (by norm_num) (by norm_num)
          calc ‖f' s‖ ≤ ‖∑' k : ℕ, ((s : ℂ) • w) ^ k‖ * ‖w‖ := norm_mul_le _ _
            _ ≤ (∑' k : ℕ, (3 / 4 : ℝ) ^ k) * (1 / 2) := mul_le_mul
                ((norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                  hbd hgs)).trans ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
                    hbd hgs).tsum_le_tsum hbd hgs))
                hw (norm_nonneg _) (by positivity)
            _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
    have hlin : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) • w) (-w) t := by
      have h1 : HasDerivAt (fun _ : ℝ => (1 : E)) 0 t := hasDerivAt_const t (1 : E)
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const w
      have h3 := h1.sub h2
      rw [zero_sub] at h3
      exact h3
    have hm := hexp_d.mul hlin
    have hcancel : NormedSpace.exp (f t) * f' t * (1 - (t : ℂ) • w) +
        NormedSpace.exp (f t) * (-w) = 0 := by
      have hwc : w * (1 - (t : ℂ) • w) = (1 - (t : ℂ) • w) * w := by
        simp [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      have hfg : f' t * (1 - (t : ℂ) • w) = w := by
        dsimp only [f']
        rw [mul_assoc, hwc, ← mul_assoc, geom_mul_one_sub
          (lt_of_le_of_lt (hs_norm t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by norm_num)),
          one_mul]
      rw [mul_assoc, hfg, mul_neg, add_neg_cancel]
    rwa [hcancel] at hm
  have hG_const : G 1 = G 0 := eq_of_hasDerivAt_zero_on_Ioo (by norm_num) (by norm_num) hG_deriv
  have hG0 : G 0 = 1 := by
    simp [G, f, banachNegLog, zero_pow (Nat.succ_ne_zero _), NormedSpace.exp_zero]
  have hG1 : NormedSpace.exp (banachNegLog w) * u = 1 := by
    have : G 1 = NormedSpace.exp (banachNegLog w) * u := by simp [G, f, w]
    rw [← this, hG_const, hG0]
  have hexp_inv : NormedSpace.exp (-banachNegLog w) * NormedSpace.exp (banachNegLog w) = 1 := by
    rw [← exp_add_comm (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  calc NormedSpace.exp (banachLog u)
      = NormedSpace.exp (-banachNegLog w) * (NormedSpace.exp (banachNegLog w) * u) := by
        rw [hG1, mul_one]; rfl
    _ = u := by rw [← mul_assoc, hexp_inv, one_mul]

lemma eq_zero_of_exp_eq_one {x : E} (hx : ‖x‖ ≤ 1 / 2) (hexp : NormedSpace.exp x = 1) :
    x = 0 := by
  have hs_w : ∀ s ∈ Set.Icc (-1 / 10 : ℝ) (11 / 10),
      ‖1 - NormedSpace.exp ((s : ℂ) • x)‖ ≤ 4 / 5 := fun s hs => by
    have hsn : ‖(s : ℂ) • x‖ ≤ 11 / 20 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |s| ≤ 11 / 10 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      calc |s| * ‖x‖ ≤ (11 / 10) * (1 / 2) :=
            mul_le_mul habs hx (norm_nonneg _) (by norm_num)
        _ = 11 / 20 := by norm_num
    rw [norm_sub_rev]
    calc ‖NormedSpace.exp ((s : ℂ) • x) - 1‖
        ≤ Real.exp ‖(s : ℂ) • x‖ - 1 := by
          set z := (s : ℂ) • x
          have hsum : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • z ^ k) :=
            Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun k => by
              simp only [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_left (norm_pow_le_pow le_rfl k)
                (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hsub : NormedSpace.exp z - 1 =
              ∑' k : ℕ, (((k + 1).factorial : ℂ)⁻¹) • z ^ (k + 1) := by
            rw [congrFun (NormedSpace.exp_eq_tsum ℂ) z, hsum.tsum_eq_zero_add]
            simp
          have hrsum := Real.summable_pow_div_factorial ‖z‖
          have hrsub : Real.exp ‖z‖ - 1 = ∑' k : ℕ, ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [Real.exp_eq_exp_ℝ, congrFun NormedSpace.exp_eq_tsum_div ‖z‖, hrsum.tsum_eq_zero_add]
            simp
          have hbd : ∀ k : ℕ, ‖(((k + 1).factorial : ℂ)⁻¹) • z ^ (k + 1)‖ ≤
              ‖z‖ ^ (k + 1) / ((k + 1).factorial : ℝ) := fun k => by
            simp only [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (norm_pow_le_pow le_rfl (k + 1))
              (inv_nonneg.mpr (Nat.cast_nonneg _))
          have hrt := (summable_nat_add_iff 1).mpr hrsum
          have hnt := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hrt
          rw [hsub, hrsub]
          exact (norm_tsum_le_tsum_norm hnt).trans (hnt.tsum_le_tsum hbd hrt)
      _ ≤ Real.exp (11 / 20) - 1 := sub_le_sub_right (Real.exp_le_exp.mpr hsn) 1
      _ ≤ 4 / 5 := by
          have h1 : (11 / 20 : ℝ) ≤ 3 / 5 := by norm_num
          have h2 : Real.exp (11 / 20) ≤ 18 / 10 := by
            have := Real.exp_bound (x := (11 / 20 : ℝ)) (by norm_num) (n := 4) (by norm_num)
            rw [abs_le] at this
            simp [Finset.sum_range_succ, Nat.factorial] at this
            linarith
          linarith
  let H : ℝ → E := fun s => -banachNegLog (1 - NormedSpace.exp ((s : ℂ) • x))
  have hH_deriv : ∀ t ∈ Set.Ioo (-1 / 10 : ℝ) (11 / 10), HasDerivAt H x t := fun t ht => by
    have hexp_s : ∀ s : ℝ, HasDerivAt (fun r : ℝ => NormedSpace.exp ((r : ℂ) • x))
        (NormedSpace.exp ((s : ℂ) • x) * x) s := fun s =>
      hasDerivAt_exp_of_commute (a := s - 1) (b := s + 1)
        (M := (|s| + 1) * ‖x‖) (M' := ‖x‖)
        ⟨by linarith, by linarith⟩ (by positivity)
        (fun r _ => by simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).smul_const x)
        (fun r _ => (Commute.refl x).smul_left _)
        (fun r hr => by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
          rw [abs_le]; constructor <;> cases abs_cases s <;> linarith [hr.1, hr.2])
        (fun _ _ => le_rfl)
    have hcx : ∀ s : ℝ, Commute (NormedSpace.exp ((s : ℂ) • x)) x := fun s => by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      exact commute_tsum_left fun k => (((Commute.refl x).smul_left _).pow_left k).smul_left _
    have hbd_e : ∀ s ∈ Set.Icc (-1 / 10 : ℝ) (11 / 10),
        ‖NormedSpace.exp ((s : ℂ) • x) * x‖ ≤ 1 := fun s hs => by
      have he : ‖NormedSpace.exp ((s : ℂ) • x)‖ ≤ 9 / 5 := by
        have := hs_w s hs
        have htri := norm_sub_norm_le (NormedSpace.exp ((s : ℂ) • x)) 1
        rw [norm_sub_rev] at this
        have hn1 : ‖(1 : E)‖ ≤ 1 := NormOneLeOne.le_one
        linarith
      calc ‖NormedSpace.exp ((s : ℂ) • x) * x‖
          ≤ ‖NormedSpace.exp ((s : ℂ) • x)‖ * ‖x‖ := norm_mul_le _ _
        _ ≤ (9 / 5) * (1 / 2) := mul_le_mul he hx (norm_nonneg _) (by norm_num)
        _ ≤ 1 := by norm_num
    have hd := hasDerivAt_tsum_on_Ioo (a := -1 / 10) (b := 11 / 10)
      (g := fun k s => (((k + 1 : ℕ) : ℂ)⁻¹) • (1 - NormedSpace.exp ((s : ℂ) • x)) ^ (k + 1))
      (g' := fun k s => -((1 - NormedSpace.exp ((s : ℂ) • x)) ^ k *
        (NormedSpace.exp ((s : ℂ) • x) * x)))
      (u := fun k => (4 / 5 : ℝ) ^ k)
      ht (summable_geometric_of_lt_one (by norm_num) (by norm_num))
      (fun k s _ => by
        have hw_d : HasDerivAt (fun r : ℝ => 1 - NormedSpace.exp ((r : ℂ) • x))
            (-(NormedSpace.exp ((s : ℂ) • x) * x)) s := by
          have h3 := (hasDerivAt_const s (1 : E)).sub (hexp_s s)
          rw [zero_sub] at h3; exact h3
        have hwc : Commute (1 - NormedSpace.exp ((s : ℂ) • x))
            (-(NormedSpace.exp ((s : ℂ) • x) * x)) :=
          ((Commute.one_left _).sub_left ((Commute.refl _).mul_right (hcx s))).neg_right
        have hp := (hasDerivAt_pow_of_commute hw_d hwc (k + 1)).const_smul
          (((k + 1 : ℕ) : ℂ)⁻¹)
        have hk : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        rw [Nat.add_sub_cancel, smul_smul, inv_mul_cancel₀ hk, one_smul, mul_neg] at hp
        exact hp)
      (fun k s hs => by
        rw [norm_neg]
        calc ‖(1 - NormedSpace.exp ((s : ℂ) • x)) ^ k * (NormedSpace.exp ((s : ℂ) • x) * x)‖
            ≤ (4 / 5 : ℝ) ^ k * 1 := (norm_mul_le _ _).trans (mul_le_mul
                (norm_pow_le_pow (hs_w s hs) k)
                (hbd_e s hs) (norm_nonneg _) (by positivity))
          _ = (4 / 5 : ℝ) ^ k := mul_one _)
      (fun s hs => summable_banachNegLog (by norm_num) (by norm_num) (hs_w s hs))
    have hneg := hd.neg
    have hval : -(∑' k : ℕ, -((1 - NormedSpace.exp ((t : ℂ) • x)) ^ k *
        (NormedSpace.exp ((t : ℂ) • x) * x))) = x := by
      rw [tsum_neg, neg_neg]
      set y := 1 - NormedSpace.exp ((t : ℂ) • x)
      have hy : ‖y‖ < 1 := lt_of_le_of_lt (hs_w t (Set.Ioo_subset_Icc_self ht)) (by norm_num)
      have hsy : Summable (fun k : ℕ => y ^ k) :=
        Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg y) hy)
          (fun k => norm_pow_le_pow le_rfl k)
      have hpull : (∑' k : ℕ, y ^ k * (NormedSpace.exp ((t : ℂ) • x) * x)) =
          (∑' k : ℕ, y ^ k) * (NormedSpace.exp ((t : ℂ) • x) * x) :=
        (hsy.hasSum.mul_right _).tsum_eq
      change (∑' k : ℕ, y ^ k * (NormedSpace.exp ((t : ℂ) • x) * x)) = x
      rw [hpull, ← mul_assoc]
      have h1y : 1 - y = NormedSpace.exp ((t : ℂ) • x) := sub_sub_cancel _ _
      rw [← h1y, geom_mul_one_sub hy, one_mul]
    rwa [hval] at hneg
  let K : ℝ → E := fun s => H s - (s : ℂ) • x
  have hK : ∀ t ∈ Set.Ioo (-1 / 10 : ℝ) (11 / 10), HasDerivAt K 0 t := fun t ht => by
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) • x) x t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const x
    have h3 := (hH_deriv t ht).sub hlin
    rw [sub_self] at h3; exact h3
  have hK_eq : K 1 = K 0 := eq_of_hasDerivAt_zero_on_Ioo (by norm_num) (by norm_num) hK
  have hH0 : H 0 = 0 := by
    simp [H, banachNegLog, NormedSpace.exp_zero, zero_pow (Nat.succ_ne_zero _)]
  have hH1 : H 1 = 0 := by
    simp [H, hexp, banachNegLog, zero_pow (Nat.succ_ne_zero _)]
  have : -x = 0 := by simpa [K, hH0, hH1] using hK_eq
  exact neg_eq_zero.mp this

noncomputable def binomHalf : ℕ → ℝ
  | 0 => 1
  | k + 1 => binomHalf k * (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 2)

lemma binomHalf_nonneg : ∀ k : ℕ, 0 ≤ binomHalf k
  | 0 => by norm_num [binomHalf]
  | k + 1 => div_nonneg (mul_nonneg (binomHalf_nonneg k) (by positivity)) (by positivity)

lemma binomHalf_le_one : ∀ k : ℕ, binomHalf k ≤ 1
  | 0 => by norm_num [binomHalf]
  | k + 1 => by
      rw [binomHalf, div_le_one (by positivity)]
      calc binomHalf k * (2 * (k : ℝ) + 1)
          ≤ 1 * (2 * (k : ℝ) + 1) := mul_le_mul_of_nonneg_right (binomHalf_le_one k) (by positivity)
        _ ≤ 2 * (k : ℝ) + 2 := by linarith

lemma binomHalf_rec (k : ℕ) :
    2 * ((k + 1 : ℕ) : ℝ) * binomHalf (k + 1) = (2 * (k : ℝ) + 1) * binomHalf k := by
  rw [binomHalf]
  have hd : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hd]

noncomputable def invSqrtOneSub (r : E) : E :=
  ∑' k : ℕ, (binomHalf k : ℂ) • r ^ k

lemma summable_invSqrtOneSub {r : E} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hr : ‖r‖ ≤ c) :
    Summable (fun k : ℕ => (binomHalf k : ℂ) • r ^ k) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one hc0 hc1) fun k => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomHalf_nonneg k)]
    calc binomHalf k * ‖r ^ k‖
        ≤ 1 * c ^ k := mul_le_mul (binomHalf_le_one k)
            (norm_pow_le_pow hr k)
            (norm_nonneg _) zero_le_one
      _ = c ^ k := one_mul _

lemma norm_invSqrtOneSub_sub_one_le {r : E} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (hr : ‖r‖ ≤ c) :
    ‖invSqrtOneSub r - 1‖ ≤ c / (1 - c) := by
  have hs := summable_invSqrtOneSub hc0 hc1 hr
  have hsplit : invSqrtOneSub r - 1 =
      ∑' k : ℕ, (binomHalf (k + 1) : ℂ) • r ^ (k + 1) := by
    rw [invSqrtOneSub, hs.tsum_eq_zero_add]
    simp [binomHalf]
  rw [hsplit]
  have hgeom : Summable (fun k : ℕ => c ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hc0 hc1)
  have hbd : ∀ k : ℕ, ‖(binomHalf (k + 1) : ℂ) • r ^ (k + 1)‖ ≤ c ^ (k + 1) := fun k => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomHalf_nonneg _)]
    calc binomHalf (k + 1) * ‖r ^ (k + 1)‖
        ≤ 1 * c ^ (k + 1) := mul_le_mul (binomHalf_le_one _)
            (norm_pow_le_pow hr _)
            (norm_nonneg _) zero_le_one
      _ = c ^ (k + 1) := one_mul _
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd hgeom
  calc ‖∑' k : ℕ, (binomHalf (k + 1) : ℂ) • r ^ (k + 1)‖
      ≤ ∑' k : ℕ, ‖(binomHalf (k + 1) : ℂ) • r ^ (k + 1)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k : ℕ, c ^ (k + 1) := hsn.tsum_le_tsum hbd hgeom
    _ = c / (1 - c) := by
        simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one hc0 hc1]; ring

lemma one_sub_mul_invSqrtOneSub_sq {r : E} (hr : ‖r‖ ≤ 1 / 2) :
    (1 - r) * (invSqrtOneSub r * invSqrtOneSub r) = 1 := by
  have hs_norm : ∀ s ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2), ‖(s : ℂ) • r‖ ≤ 3 / 4 := fun s hs => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |s| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    calc |s| * ‖r‖ ≤ (3 / 2) * (1 / 2) :=
          mul_le_mul habs hr (norm_nonneg _) (by norm_num)
      _ = 3 / 4 := by norm_num
  let S : ℝ → E := fun s => invSqrtOneSub ((s : ℂ) • r)
  let D : ℝ → E := fun s =>
    ∑' k : ℕ, (((k + 1 : ℕ) * binomHalf (k + 1) : ℝ) : ℂ) • (((s : ℂ) • r) ^ k * r)
  have huD : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k) := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (3 / 4 : ℝ)) (by norm_num)
    have h2 : Summable (fun k : ℕ => (3 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h1.add h2).congr fun k => by push_cast; ring
  have hS_deriv : ∀ t ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2), HasDerivAt S (D t) t := fun t ht => by
    have hd := hasDerivAt_tsum_on_Ioo (a := -3 / 2) (b := 3 / 2)
      (g := fun k s => (binomHalf k : ℂ) • ((s : ℂ) • r) ^ k)
      (g' := fun k s => (((k : ℝ) * binomHalf k : ℝ) : ℂ) • (((s : ℂ) • r) ^ (k - 1) * r))
      (u := fun k => (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1))
      ht
      (by
        rw [← summable_nat_add_iff 1]
        simpa using huD)
      (fun k s _ => by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) • r) r s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).smul_const r
        have hp := (hasDerivAt_pow_of_commute hlin ((Commute.refl r).smul_left _) k).const_smul
          (binomHalf k : ℂ)
        rw [smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_comm (binomHalf k)] at hp
        exact hp)
      (fun k s hs => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (Nat.cast_nonneg k) (binomHalf_nonneg k))]
        calc (k : ℝ) * binomHalf k * ‖((s : ℂ) • r) ^ (k - 1) * r‖
            ≤ (k : ℝ) * 1 * ((3 / 4 : ℝ) ^ (k - 1) * 1) := mul_le_mul
                (mul_le_mul_of_nonneg_left (binomHalf_le_one k) (Nat.cast_nonneg k))
                ((norm_mul_le _ _).trans (mul_le_mul
                  (norm_pow_le_pow (hs_norm s hs) _)
                  (hr.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (norm_nonneg _) (by positivity)))
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k) zero_le_one)
          _ = (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) := by ring)
      (fun s hs => summable_invSqrtOneSub (by norm_num) (by norm_num) (hs_norm s hs))
    have hsum' : Summable (fun k : ℕ =>
        (((k : ℝ) * binomHalf k : ℝ) : ℂ) • (((t : ℂ) • r) ^ (k - 1) * r)) := by
      rw [← summable_nat_add_iff 1]
      refine Summable.of_norm_bounded huD fun k => ?_
      have htI := Set.Ioo_subset_Icc_self ht
      simp only [Nat.add_sub_cancel]
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (binomHalf_nonneg _))]
      calc ((k + 1 : ℕ) : ℝ) * binomHalf (k + 1) * ‖((t : ℂ) • r) ^ k * r‖
          ≤ ((k + 1 : ℕ) : ℝ) * 1 * ((3 / 4 : ℝ) ^ k * 1) := mul_le_mul
              (mul_le_mul_of_nonneg_left (binomHalf_le_one _) (Nat.cast_nonneg _))
              ((norm_mul_le _ _).trans (mul_le_mul
                (norm_pow_le_pow (hs_norm t htI) _)
                (hr.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (norm_nonneg _) (by positivity)))
              (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
        _ = ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k := by ring
    have heq : (∑' k : ℕ,
        (((k : ℝ) * binomHalf k : ℝ) : ℂ) • (((t : ℂ) • r) ^ (k - 1) * r)) = D t := by
      rw [hsum'.tsum_eq_zero_add]
      simp [D]
    rwa [heq] at hd
  have hode : ∀ t ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2),
      (1 - (t : ℂ) • r) * ((2 : ℂ) • D t) = r * S t := fun t ht => by
    set y := (t : ℂ) • r
    have hy : ‖y‖ ≤ 3 / 4 := hs_norm t (Set.Ioo_subset_Icc_self ht)
    have h2D : (2 : ℂ) • D t = r * ∑' k : ℕ, (((2 * (k : ℝ) + 1) * binomHalf k : ℝ) : ℂ) • y ^ k := by
      have hs1 : Summable (fun k : ℕ => (((2 * (k : ℝ) + 1) * binomHalf k : ℝ) : ℂ) • y ^ k) :=
        Summable.of_norm_bounded (huD.mul_left 2) fun k => by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (by positivity) (binomHalf_nonneg k))]
          have h2k : (2 * (k : ℝ) + 1) * binomHalf k ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
            calc (2 * (k : ℝ) + 1) * binomHalf k ≤ (2 * (k : ℝ) + 1) * 1 :=
                  mul_le_mul_of_nonneg_left (binomHalf_le_one k) (by positivity)
              _ ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
          calc (2 * (k : ℝ) + 1) * binomHalf k * ‖y ^ k‖
              ≤ 2 * ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k := mul_le_mul h2k
                  (norm_pow_le_pow hy k)
                  (norm_nonneg _) (by positivity)
            _ = 2 * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k) := by ring
      have hsD : Summable (fun k : ℕ =>
          (((k + 1 : ℕ) * binomHalf (k + 1) : ℝ) : ℂ) • (y ^ k * r)) :=
        Summable.of_norm_bounded huD fun k => by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
            (mul_nonneg (Nat.cast_nonneg _) (binomHalf_nonneg _))]
          calc ((k + 1 : ℕ) : ℝ) * binomHalf (k + 1) * ‖y ^ k * r‖
              ≤ ((k + 1 : ℕ) : ℝ) * 1 * ((3 / 4 : ℝ) ^ k * 1) := mul_le_mul
                  (mul_le_mul_of_nonneg_left (binomHalf_le_one _) (Nat.cast_nonneg _))
                  ((norm_mul_le _ _).trans (mul_le_mul (norm_pow_le_pow hy k)
                    (hr.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (norm_nonneg _) (by positivity)))
                  (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
            _ = ((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k := by ring
      rw [← (hs1.hasSum.mul_left r).tsum_eq, show D t = _ from rfl, ← hsD.tsum_const_smul (2 : ℂ)]
      refine tsum_congr fun k => ?_
      have hcr : y ^ k * r = r * y ^ k := (((Commute.refl r).smul_left _).pow_left k).eq
      rw [smul_smul, hcr, Algebra.mul_smul_comm]
      congr 1
      have hbr := binomHalf_rec k
      push_cast at hbr ⊢
      exact_mod_cast (by linarith : 2 * (((k : ℝ) + 1) * binomHalf (k + 1)) =
        (2 * (k : ℝ) + 1) * binomHalf k)
    have hsA : Summable (fun k : ℕ => (((2 * (k : ℝ) + 1) * binomHalf k : ℝ) : ℂ) • y ^ k) :=
      Summable.of_norm_bounded (huD.mul_left 2) fun k => by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg (by positivity) (binomHalf_nonneg k))]
        calc (2 * (k : ℝ) + 1) * binomHalf k * ‖y ^ k‖
            ≤ (2 * ((k + 1 : ℕ) : ℝ)) * (3 / 4 : ℝ) ^ k := mul_le_mul
                (by calc (2 * (k : ℝ) + 1) * binomHalf k ≤ (2 * (k : ℝ) + 1) * 1 :=
                          mul_le_mul_of_nonneg_left (binomHalf_le_one k) (by positivity)
                      _ ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith)
                (norm_pow_le_pow hy k)
                (norm_nonneg _) (by positivity)
          _ = 2 * (((k + 1 : ℕ) : ℝ) * (3 / 4 : ℝ) ^ k) := by ring
    have hcomm_r : (1 - y) * r = r * (1 - y) :=
      ((Commute.one_left r).sub_left ((Commute.refl r).smul_left _)).eq
    rw [h2D, ← mul_assoc, hcomm_r, mul_assoc]
    congr 1
    rw [sub_mul, one_mul]
    have hyA : y * (∑' k : ℕ, (((2 * (k : ℝ) + 1) * binomHalf k : ℝ) : ℂ) • y ^ k) =
        ∑' k : ℕ, (((2 * (k : ℝ) + 1) * binomHalf k : ℝ) : ℂ) • y ^ (k + 1) := by
      rw [← (hsA.hasSum.mul_left y).tsum_eq]
      congr 1; ext k
      rw [Algebra.mul_smul_comm, ← pow_succ']
    have hsA1 : Summable (fun k : ℕ =>
        (((2 * ((k + 1 : ℕ) : ℝ) + 1) * binomHalf (k + 1) : ℝ) : ℂ) • y ^ (k + 1)) :=
      (summable_nat_add_iff 1).mpr hsA
    have hsA2 : Summable (fun k : ℕ =>
        (((2 * (k : ℝ) + 1) * binomHalf k : ℝ) : ℂ) • y ^ (k + 1)) :=
      (hsA.hasSum.mul_left y).summable.congr fun k => by rw [Algebra.mul_smul_comm, ← pow_succ']
    rw [hyA, hsA.tsum_eq_zero_add, add_sub_assoc, ← hsA1.tsum_sub hsA2]
    have hSsplit : S t = (binomHalf 0 : ℂ) • (1 : E) +
        ∑' k : ℕ, (binomHalf (k + 1) : ℂ) • y ^ (k + 1) := by
      change (∑' k : ℕ, (binomHalf k : ℂ) • y ^ k) = _
      rw [(summable_invSqrtOneSub (by norm_num) (by norm_num) hy).tsum_eq_zero_add, pow_zero]
    rw [hSsplit]
    congr 1
    · simp [binomHalf]
    · congr 1; ext k
      rw [← sub_smul]
      congr 1
      have hrec := binomHalf_rec k
      exact_mod_cast (show (2 * ((k + 1 : ℕ) : ℝ) + 1) * binomHalf (k + 1) -
          (2 * (k : ℝ) + 1) * binomHalf k = binomHalf (k + 1) by push_cast at hrec ⊢; linarith)
  let P : ℝ → E := fun s => (1 - (s : ℂ) • r) * (S s * S s)
  have hP_deriv : ∀ t ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2), HasDerivAt P 0 t := fun t ht => by
    have hlin : HasDerivAt (fun s : ℝ => 1 - (s : ℂ) • r) (-r) t := by
      have h1 : HasDerivAt (fun _ : ℝ => (1 : E)) 0 t := hasDerivAt_const t (1 : E)
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) • r) r t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const r
      have h3 := h1.sub h2
      rw [zero_sub] at h3
      exact h3
    have hSd := hS_deriv t ht
    have hSD_comm : D t * S t = S t * D t := by
      refine (commute_tsum_left fun k => Commute.smul_left ?_ _).eq
      refine (commute_tsum_left fun j => Commute.smul_left ?_ _).symm
      have hc1 : Commute (((t : ℂ) • r) ^ j) (((t : ℂ) • r) ^ k) :=
        ((Commute.refl _).pow_left j).pow_right k
      have hc2 : Commute (((t : ℂ) • r) ^ j) r :=
        ((Commute.refl r).smul_left _).pow_left j
      exact hc1.mul_right hc2
    have hS2 : HasDerivAt (fun s => S s * S s) ((2 : ℂ) • D t * S t) t := by
      have hm : HasDerivAt (fun s => S s * S s) (D t * S t + S t * D t) t := hSd.mul hSd
      have hrw : D t * S t + S t * D t = (2 : ℂ) • D t * S t := by
        rw [← hSD_comm, two_smul, add_mul]
      rwa [hrw] at hm
    have hm : HasDerivAt P ((-r) * (S t * S t) + (1 - (t : ℂ) • r) * ((2 : ℂ) • D t * S t)) t := hlin.mul hS2
    have hcancel : (-r) * (S t * S t) + (1 - (t : ℂ) • r) * ((2 : ℂ) • D t * S t) = 0 := by
      rw [← mul_assoc (1 - (t : ℂ) • r), hode t ht, mul_assoc, neg_mul, neg_add_cancel]
    rwa [hcancel] at hm
  have hP_eq : P 1 = P 0 := eq_of_hasDerivAt_zero_on_Ioo (by norm_num) (by norm_num) hP_deriv
  have hP0 : P 0 = 1 := by
    have hS0 : S 0 = 1 := by
      have hs0 : Summable (fun k : ℕ => (binomHalf k : ℂ) • (0 : E) ^ k) :=
        summable_invSqrtOneSub (c := 0) le_rfl zero_lt_one (by simp)
      change invSqrtOneSub (((0 : ℝ) : ℂ) • r) = 1
      rw [Complex.ofReal_zero, zero_smul, invSqrtOneSub, hs0.tsum_eq_zero_add]
      simp [binomHalf, zero_pow (Nat.succ_ne_zero _)]
    simp [P, hS0]
  have hP1 : P 1 = (1 - r) * (invSqrtOneSub r * invSqrtOneSub r) := by simp [P, S]
  rw [← hP1, hP_eq, hP0]

end BanachPowerSeries

open OMA.S_mo_98078

section MatrixProofs
open scoped Matrix.Norms.Operator

local instance instNormOneLeOneMatrixAll (R : Type*) [NormedRing R] [NormOneClass R] (n : ℕ) :
    NormOneLeOne (Matrix (Fin n) (Fin n) R) := by
  refine ⟨?_⟩; rw [Matrix.linfty_opNorm_def]
  exact_mod_cast (Finset.sup_le fun i _ => by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji; simp [Ne.symm hji] :
      (Finset.univ.sup fun i : Fin n => ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) R) i j‖₊) ≤ 1)

local instance instCompleteSpaceMatAll (R : Type*) [NormedRing R] [CompleteSpace R] (n : ℕ) :
    @CompleteSpace (Matrix (Fin n) (Fin n) R) PseudoMetricSpace.toUniformSpace :=
  @Pi.complete (Fin n) (fun _ => Fin n → R) (fun _ => @Pi.uniformSpace (Fin n) (fun _ => R) _)
    (fun _ => Pi.complete _)

local instance instContinuousStarMat (R : Type*) [TopologicalSpace R] [Star R]
    [ContinuousStar R] (n : ℕ) : ContinuousStar (Matrix (Fin n) (Fin n) R) :=
  ⟨continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))⟩

local instance instContinuousStarMatNorm (R : Type*) [NormedRing R] [Star R]
    [ContinuousStar R] (n : ℕ) :
    @ContinuousStar (Matrix (Fin n) (Fin n) R)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ :=
  @instContinuousStarMat R _ _ _ n

private noncomputable def scalarStarHom (R : Type*) [Semiring R] [StarRing R]
    [Algebra ℂ R] [StarModule ℂ R] : ℂ →⋆ₐ[ℂ] R :=
  { Algebra.ofId ℂ R with
    map_star' := fun c => by
      change algebraMap ℂ R (star c) = star (algebraMap ℂ R c)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one] }

private lemma scalarStarHom_apply (R : Type*) [Semiring R] [StarRing R]
    [Algebra ℂ R] [StarModule ℂ R] (c : ℂ) : scalarStarHom R c = algebraMap ℂ R c := rfl
private lemma unitization_algMap_fst {D : Type*} [NonUnitalCStarAlgebra D] (c : ℂ) :
    (algebraMap ℂ (Unitization ℂ D) c).fst = c := Unitization.fst_inl D c
private lemma unitizationAug_algMap {D : Type u} [NonUnitalCStarAlgebra D] (c : ℂ) :
    unitizationAug D (algebraMap ℂ (Unitization ℂ D) c) = c := Unitization.fst_inl D c
private lemma unitizationAug_scalar {D : Type u} [NonUnitalCStarAlgebra D] (c : ℂ) :
    unitizationAug D (scalarStarHom (Unitization ℂ D) c) = c := Unitization.fst_inl D c
private lemma unitization_algMap_snd {D : Type*} [NonUnitalCStarAlgebra D] (c : ℂ) :
    (algebraMap ℂ (Unitization ℂ D) c).snd = 0 := Unitization.snd_inl D c
private lemma matrix_map_mul {R S : Type*} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Algebra ℂ R] [Algebra ℂ S] (ψ : R →⋆ₐ[ℂ] S) {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map ψ = A.map ψ * B.map ψ := Matrix.ext fun i j => RingHom.map_matrix_mul A B i j ψ.toRingHom
private lemma matrix_map_star {R S : Type*} [Semiring R] [StarRing R] [Semiring S] [StarRing S]
    [Algebra ℂ R] [Algebra ℂ S] (ψ : R →⋆ₐ[ℂ] S) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (star A).map ψ = star (A.map ψ) := Matrix.ext fun i j => map_star ψ (A j i)

private def unitaryStar {R : Type*} [Semiring R] [StarRing R] {n : ℕ}
    (u : OMA.S_mo_98078.UnitaryMat R n) : OMA.S_mo_98078.UnitaryMat R n :=
  ⟨star u.1, by rw [star_star]; exact u.2.2, by rw [star_star]; exact u.2.1⟩

private lemma isStarProj_zero (R : Type*) [Semiring R] [StarRing R] (n : ℕ) :
    IsStarProjection (0 : Matrix (Fin n) (Fin n) R) :=
  ⟨by change (0 : Matrix (Fin n) (Fin n) R) * 0 = 0; exact zero_mul 0,
   by change star (0 : Matrix (Fin n) (Fin n) R) = 0; exact star_zero _⟩

private lemma isStarProj_one (R : Type*) [Semiring R] [StarRing R] (n : ℕ) :
    IsStarProjection (1 : Matrix (Fin n) (Fin n) R) :=
  ⟨by change (1 : Matrix (Fin n) (Fin n) R) * 1 = 1; exact one_mul 1,
   by change star (1 : Matrix (Fin n) (Fin n) R) = 1; exact star_one _⟩

private lemma isStarProj_compl {R : Type*} [Ring R] [StarRing R] {n : ℕ}
    {p : Matrix (Fin n) (Fin n) R} (hp : IsStarProjection p) :
    IsStarProjection (1 - p) :=
  ⟨by change (1 - p) * (1 - p) = 1 - p
      simp only [mul_sub, sub_mul, mul_one, one_mul, hp.isIdempotentElem.eq]; abel,
   by change star (1 - p) = 1 - p
      rw [star_sub, star_one, hp.isSelfAdjoint.star_eq]⟩

private lemma continuous_exp_banach {E : Type*} [NormedRing E] [NormedAlgebra ℂ E]
    [CompleteSpace E] : Continuous (NormedSpace.exp : E → E) := by
  let _ : NormedAlgebra ℚ E := NormedAlgebra.restrictScalars ℚ ℂ E
  exact NormedSpace.exp_continuous

private lemma map_tsum_of_continuous_add {A : Type*} {B : Type*}
    [AddCommMonoid A] [TopologicalSpace A] [AddCommMonoid B] [TopologicalSpace B] [T2Space B]
    (g : A → B) (hg : Continuous g) (h0 : g 0 = 0) (hadd : ∀ x y, g (x + y) = g x + g y)
    {f : ℕ → A} (hf : Summable f) :
    g (∑' k, f k) = ∑' k, g (f k) := by
  have hsum_g : ∀ s : Finset ℕ, g (∑ k ∈ s, f k) = ∑ k ∈ s, g (f k) := by
    classical
    intro s; refine Finset.induction_on s h0 fun a s ha ih => ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  have h1 : HasSum (fun k => g (f k)) (g (∑' k, f k)) := by
    have ht := (hg.tendsto (∑' k, f k)).comp hf.hasSum
    exact ht.congr fun s => hsum_g s
  exact h1.tsum_eq.symm

private lemma star_banachLog_eq_neg {E : Type u} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E]
    [StarModule ℂ E] [CompleteSpace E] [NormOneLeOne E] [ContinuousStar E] {u : E}
    (hu1 : star u * u = 1) (hu2 : u * star u = 1)
    (hn1 : ‖1 - u‖ ≤ 1 / 5) (hn2 : ‖1 - star u‖ ≤ 1 / 5) :
    star (banachLog u) = -banachLog u := by
  have hstar_neg : star (banachNegLog (1 - u)) = banachNegLog (1 - star u) := by
    unfold banachNegLog
    have hs := summable_banachNegLog (r := 1 / 5) (by norm_num) (by norm_num) hn1
    rw [map_tsum_of_continuous_add star continuous_star (star_zero _) star_add hs]
    refine tsum_congr fun k => ?_
    simp [star_smul, star_pow, star_sub, star_one]
  have hstar_log : star (banachLog u) = banachLog (star u) := by
    simp [banachLog, hstar_neg]
  have hw_comm : Commute (1 - u) (1 - star u) := by
    change (1 - u) * (1 - star u) = (1 - star u) * (1 - u)
    simp only [mul_sub, sub_mul, mul_one, one_mul, hu1, hu2]; abel
  have hlog_comm : Commute (banachLog u) (star (banachLog u)) := by
    rw [hstar_log]
    refine (commute_tsum_left fun k => Commute.smul_left ?_ _).neg_left.neg_right
    exact (commute_tsum_left fun j =>
      ((hw_comm.symm.pow_left (j + 1)).pow_right (k + 1)).smul_left _).symm
  have hexp_sum : NormedSpace.exp (banachLog u + star (banachLog u)) = 1 := by
    rw [exp_add_comm hlog_comm, hstar_log,
      exp_banachLog (hn1.trans (by norm_num)), exp_banachLog (hn2.trans (by norm_num)), hu2]
  have hnorm_sum : ‖banachLog u + star (banachLog u)‖ ≤ 1 / 2 := by
    have h1 : ‖banachLog u‖ ≤ 1 / 4 := by
      rw [banachLog, norm_neg]
      exact (norm_banachNegLog_le (r := 1 / 5) (by norm_num) (by norm_num) hn1).trans (by norm_num)
    have h2 : ‖star (banachLog u)‖ ≤ 1 / 4 := by
      rw [hstar_log, banachLog, norm_neg]
      exact (norm_banachNegLog_le (r := 1 / 5) (by norm_num) (by norm_num) hn2).trans (by norm_num)
    exact (norm_add_le _ _).trans (by linarith)
  have hzero : banachLog u + star (banachLog u) = 0 :=
    eq_zero_of_exp_eq_one hnorm_sum hexp_sum
  exact eq_neg_of_add_eq_zero_right (add_comm (banachLog u) (star (banachLog u)) ▸ hzero)

private lemma continuous_star_banach {E : Type u} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E]
    [StarModule ℂ E] [CompleteSpace E] [NormOneLeOne E] [ContinuousStar E] (x : E) :
    star (NormedSpace.exp x) = NormedSpace.exp (star x) := by
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) _, congrFun (NormedSpace.exp_eq_tsum ℂ) _]
  have hs : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • x ^ k) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖x‖) fun k => by
      simp only [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le_pow le_rfl k) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [map_tsum_of_continuous_add star continuous_star (star_zero _) star_add hs]
  exact tsum_congr fun k => by simp [star_smul, star_pow]

private lemma exp_skew_unitary {E : Type u} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E]
    [StarModule ℂ E] [CompleteSpace E] [NormOneLeOne E] [ContinuousStar E] {b : E} (hb : star b = -b) :
    star (NormedSpace.exp b) * NormedSpace.exp b = 1 ∧
      NormedSpace.exp b * star (NormedSpace.exp b) = 1 := by
  rw [continuous_star_banach, hb,
    ← exp_add_comm (Commute.refl b).neg_left,
    ← exp_add_comm (Commute.refl b).neg_right,
    neg_add_cancel, add_neg_cancel, NormedSpace.exp_zero]
  exact ⟨rfl, rfl⟩

private def map_starAlgHom_matrix {R : Type*} {S : Type*}
    [NormedRing R] [NormOneClass R] [StarRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [NormedRing S] [NormOneClass S] [StarRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (ψ : R →⋆ₐ[ℂ] S) (n : ℕ) :
    Matrix (Fin n) (Fin n) R →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) S where
  toFun M := M.map ψ
  map_one' := Matrix.map_one ψ (map_zero ψ) (map_one ψ)
  map_mul' M N := Matrix.ext fun i j => RingHom.map_matrix_mul M N i j ψ.toRingHom
  map_zero' := Matrix.map_zero ψ (map_zero ψ)
  map_add' M N := Matrix.ext fun i j => map_add ψ (M i j) (N i j)
  commutes' c := by
    ext i j
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · simp [hij, map_smul, map_one]
    · simp [hij]
  map_star' M := Matrix.ext fun i j => map_star ψ (M j i)

private lemma continuous_map_matrix {R : Type*} {S : Type*}
    [TopologicalSpace R] [TopologicalSpace S] {f : R → S} (hf : Continuous f) (n : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) R => M.map f) :=
  continuous_pi fun i => continuous_pi fun j =>
    hf.comp ((continuous_apply j).comp (continuous_apply i))

private lemma map_exp_matrix {R : Type*} {S : Type*}
    [NormedRing R] [NormOneClass R] [StarRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [NormedRing S] [NormOneClass S] [StarRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (ψ : R →⋆ₐ[ℂ] S) (hψ : Continuous ψ) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
        (NormedSpace.exp M).map ψ = NormedSpace.exp (M.map ψ) := by
  let Φ := map_starAlgHom_matrix ψ n
  have hΦ : Continuous (fun X : Matrix (Fin n) (Fin n) R => Φ X) := continuous_map_matrix hψ n
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) _, congrFun (NormedSpace.exp_eq_tsum ℂ) _]
  have hs : Summable (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • M ^ k) :=
    Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖M‖) fun k => by
      simp only [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (norm_pow_le_pow le_rfl k) (inv_nonneg.mpr (Nat.cast_nonneg _))
  change Φ _ = _; rw [map_tsum_of_continuous_add (fun X => Φ X) hΦ (map_zero Φ) (map_add Φ) hs]
  exact tsum_congr fun k => by rw [map_smul, map_pow]; rfl

private lemma map_banachLog_matrix {R : Type*} {S : Type*}
    [NormedRing R] [NormOneClass R] [StarRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [NormedRing S] [NormOneClass S] [StarRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (ψ : R →⋆ₐ[ℂ] S) (hψ : Continuous ψ) {n : ℕ} {u : Matrix (Fin n) (Fin n) R} (hu : ‖1 - u‖ < 1) :
    (banachLog u).map ψ = banachLog (u.map ψ) := by
  let Φ := map_starAlgHom_matrix ψ n
  have hΦ : Continuous (fun X : Matrix (Fin n) (Fin n) R => Φ X) := continuous_map_matrix hψ n
  rw [banachLog, banachLog, show (-banachNegLog (1 - u)).map ψ = -((banachNegLog (1 - u)).map ψ) from map_neg Φ _,
    neg_inj, banachNegLog, banachNegLog]
  have hs := summable_banachNegLog (norm_nonneg (1 - u)) hu le_rfl
  exact (map_tsum_of_continuous_add (fun X => Φ X) hΦ (map_zero Φ) (map_add Φ) hs).trans
    (tsum_congr fun k => by rw [map_smul, map_pow, map_sub, map_one]; rfl)

private lemma banachLog_one {E : Type u} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneLeOne E] :
    banachLog (1 : E) = 0 := by
  simp [banachLog, banachNegLog, zero_pow (Nat.succ_ne_zero _)]

private lemma continuous_banachLog_comp {T : Type*} [TopologicalSpace T]
    {E : Type u} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneLeOne E]
    {f : T → E} (hf : Continuous f) (hbd : ∀ t, ‖1 - f t‖ ≤ 1 / 4) :
    Continuous (fun t => banachLog (f t)) := by
  refine Continuous.neg (continuous_tsum
    (fun k => continuous_const.smul ((continuous_const.sub hf).pow (k + 1)))
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
    fun k t => ?_)
  simp only [norm_smul, norm_inv, Complex.norm_natCast]
  calc ((k + 1 : ℕ) : ℝ)⁻¹ * ‖(1 - f t) ^ (k + 1)‖
      ≤ 1 * (1 / 4 : ℝ) ^ (k + 1) := mul_le_mul
          (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k))
          (norm_pow_le_pow (hbd t) _)
          (norm_nonneg _) zero_le_one
    _ ≤ (1 / 4 : ℝ) ^ k := by rw [one_mul, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]

noncomputable def nagyTrans {E : Type u} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneLeOne E]
    (q₂ q₁ : E) : E :=
  (q₂ * q₁ + (1 - q₂) * (1 - q₁)) * invSqrtOneSub ((q₂ - q₁) ^ 2)

private lemma nagyTrans_props {E : Type u} [NormedRing E] [StarRing E] [NormedAlgebra ℂ E]
    [StarModule ℂ E] [CompleteSpace E] [NormOneLeOne E] [ContinuousStar E]
    {q₂ q₁ : E} (hq₂ : IsStarProjection q₂) (hq₁ : IsStarProjection q₁)
    {M : ℝ} (hM : 0 ≤ M) (hn₁ : ‖q₁‖ ≤ M)
    (hdiff : ‖q₂ - q₁‖ ≤ min (1 / 4) (1 / (20 * (1 + 2 * M)))) :
    star (nagyTrans q₂ q₁) * nagyTrans q₂ q₁ = 1 ∧
      nagyTrans q₂ q₁ * star (nagyTrans q₂ q₁) = 1 ∧
      nagyTrans q₂ q₁ * q₁ * star (nagyTrans q₂ q₁) = q₂ ∧
      ‖1 - nagyTrans q₂ q₁‖ ≤ 1 / 5 ∧
      ‖1 - star (nagyTrans q₂ q₁)‖ ≤ 1 / 5 := by
  have hp₁ : q₁ * q₁ = q₁ := hq₁.isIdempotentElem.eq
  have hs₁ : star q₁ = q₁ := hq₁.isSelfAdjoint.star_eq
  have hp₂ : q₂ * q₂ = q₂ := hq₂.isIdempotentElem.eq
  have hs₂ : star q₂ = q₂ := hq₂.isSelfAdjoint.star_eq
  set z : E := q₂ * q₁ + (1 - q₂) * (1 - q₁)
  set r : E := (q₂ - q₁) ^ 2
  set h : E := invSqrtOneSub r
  have hd1 : ‖q₂ - q₁‖ ≤ 1 / 4 := hdiff.trans (min_le_left _ _)
  have hd2 : ‖q₂ - q₁‖ ≤ 1 / (20 * (1 + 2 * M)) := hdiff.trans (min_le_right _ _)
  have hr_norm : ‖r‖ ≤ 1 / 16 :=
    (norm_pow_le_pow hd1 2).trans (by norm_num)
  have hr_star : star r = r := by simp [r, sq, star_mul, star_sub, hs₁, hs₂]
  have hh_star : star h = h := by
    have hsum := summable_invSqrtOneSub (c := 1 / 16) (by norm_num) (by norm_num) hr_norm
    change star (∑' k : ℕ, (binomHalf k : ℂ) • r ^ k) = ∑' k : ℕ, (binomHalf k : ℂ) • r ^ k
    rw [map_tsum_of_continuous_add star continuous_star (star_zero _) star_add hsum]
    exact tsum_congr fun k => by simp [star_smul, star_pow, hr_star]
  have hzq : z * q₁ = q₂ * z := by
    have h1 : z * q₁ = q₂ * q₁ := by
      simp [z, add_mul, sub_mul, mul_sub, mul_assoc, hp₁]
    have h2 : q₂ * z = q₂ * q₁ := by
      simp [z, mul_add, sub_mul, mul_sub, ← mul_assoc, hp₂]
    exact h1.trans h2.symm
  have hzx : z = 1 - q₁ - q₂ + 2 * (q₂ * q₁) := by
    have : (2 : E) * (q₂ * q₁) = q₂ * q₁ + q₂ * q₁ := two_mul _
    rw [this]; simp only [z, mul_sub, sub_mul, mul_one, one_mul]; abel
  have hszx : star z = 1 - q₁ - q₂ + 2 * (q₁ * q₂) := by
    have : star z = q₁ * q₂ + (1 - q₁) * (1 - q₂) := by
      simp [z, star_mul, hs₁, hs₂]
    have h2 : (2 : E) * (q₁ * q₂) = q₁ * q₂ + q₁ * q₂ := two_mul _
    rw [this, h2]; simp only [mul_sub, sub_mul, mul_one, one_mul]; abel
  have hrx : 1 - r = 1 - q₁ - q₂ + q₁ * q₂ + q₂ * q₁ := by
    simp only [r, sq, mul_sub, sub_mul, hp₁, hp₂]; abel
  have hzz1 : star z * z = 1 - r := by
    have h12 : (q₁ * q₂) * (q₂ * q₁) = q₁ * q₂ * q₁ := by
      rw [mul_assoc q₁ q₂, ← mul_assoc q₂ q₂, hp₂, mul_assoc]
    have h1 : star z = q₁ * q₂ + (1 - q₁) * (1 - q₂) := by simp [z, star_mul, hs₁, hs₂]
    have h2 : (q₁ * q₂) * ((1 - q₂) * (1 - q₁)) = 0 := by
      have : q₂ * (1 - q₂) = 0 := by rw [mul_sub, mul_one, hp₂, sub_self]
      rw [mul_assoc q₁ q₂, ← mul_assoc q₂ (1 - q₂), this, zero_mul, mul_zero]
    have h3 : ((1 - q₁) * (1 - q₂)) * (q₂ * q₁) = 0 := by
      have : (1 - q₂) * q₂ = 0 := by rw [sub_mul, one_mul, hp₂, sub_self]
      rw [mul_assoc (1 - q₁), ← mul_assoc (1 - q₂) q₂, this, zero_mul, mul_zero]
    have h4 : (1 - q₂) * (1 - q₂) = 1 - q₂ := by simp [mul_sub, sub_mul, hp₂]
    have h6 : ((1 - q₁) * (1 - q₂)) * ((1 - q₂) * (1 - q₁)) = (1 - q₁) * (1 - q₂) * (1 - q₁) := by
      rw [mul_assoc (1 - q₁), ← mul_assoc (1 - q₂) (1 - q₂), h4, ← mul_assoc]
    rw [h1, hrx]
    change (q₁ * q₂ + (1 - q₁) * (1 - q₂)) * (q₂ * q₁ + (1 - q₂) * (1 - q₁)) = _
    rw [add_mul, mul_add, mul_add, h12, h2, h3, h6, add_zero, zero_add]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hp₁]; abel
  have hzz2 : z * star z = 1 - r := by
    have h21 : (q₂ * q₁) * (q₁ * q₂) = q₂ * q₁ * q₂ := by
      rw [mul_assoc q₂ q₁, ← mul_assoc q₁ q₁, hp₁, mul_assoc]
    have h1 : star z = q₁ * q₂ + (1 - q₁) * (1 - q₂) := by simp [z, star_mul, hs₁, hs₂]
    have h2 : (q₂ * q₁) * ((1 - q₁) * (1 - q₂)) = 0 := by
      have : q₁ * (1 - q₁) = 0 := by rw [mul_sub, mul_one, hp₁, sub_self]
      rw [mul_assoc q₂ q₁, ← mul_assoc q₁ (1 - q₁), this, zero_mul, mul_zero]
    have h3 : ((1 - q₂) * (1 - q₁)) * (q₁ * q₂) = 0 := by
      have : (1 - q₁) * q₁ = 0 := by rw [sub_mul, one_mul, hp₁, sub_self]
      rw [mul_assoc (1 - q₂), ← mul_assoc (1 - q₁) q₁, this, zero_mul, mul_zero]
    have h4 : (1 - q₁) * (1 - q₁) = 1 - q₁ := by simp [mul_sub, sub_mul, hp₁]
    have h6 : ((1 - q₂) * (1 - q₁)) * ((1 - q₁) * (1 - q₂)) = (1 - q₂) * (1 - q₁) * (1 - q₂) := by
      rw [mul_assoc (1 - q₂), ← mul_assoc (1 - q₁) (1 - q₁), h4, ← mul_assoc]
    rw [h1, hrx]
    change (q₂ * q₁ + (1 - q₂) * (1 - q₁)) * (q₁ * q₂ + (1 - q₁) * (1 - q₂)) = _
    rw [add_mul, mul_add, mul_add, h21, h2, h3, h6, add_zero, zero_add]
    simp only [mul_sub, sub_mul, mul_one, one_mul, hp₂]; abel
  have _ := hzx; have _ := hszx
  have hr_exp : r = q₂ - q₂ * q₁ - q₁ * q₂ + q₁ := by
    simp only [r, sq, mul_sub, sub_mul, hp₁, hp₂]; abel
  have hrq₁ : Commute r q₁ := by
    change r * q₁ = q₁ * r
    rw [hr_exp]
    simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc, hp₁]
    rw [← mul_assoc q₁ q₁, hp₁]; abel
  have hrq₂ : Commute r q₂ := by
    change r * q₂ = q₂ * r
    rw [hr_exp]
    simp only [add_mul, sub_mul, mul_add, mul_sub, mul_assoc, hp₂]
    rw [← mul_assoc q₂ q₂, hp₂]; abel
  have hrz : Commute r z :=
    (hrq₂.mul_right hrq₁).add_right
      (((Commute.one_right r).sub_right hrq₂).mul_right ((Commute.one_right r).sub_right hrq₁))
  have hhq₁ : Commute h q₁ :=
    commute_tsum_left fun k => (hrq₁.pow_left k).smul_left _
  have hhz : Commute h z :=
    commute_tsum_left fun k => (hrz.pow_left k).smul_left _
  have hhr : Commute (1 - r) h :=
    (commute_tsum_left fun k =>
      (((Commute.one_right r).sub_right (Commute.refl r)).pow_left k).smul_left _).symm
  have hinv1 : (1 - r) * (h * h) = 1 :=
    one_sub_mul_invSqrtOneSub_sq (hr_norm.trans (by norm_num))
  have h1 : star (z * h) * (z * h) = 1 := by
    rw [star_mul, hh_star, mul_assoc, ← mul_assoc (star z), hzz1,
      ← mul_assoc, hhr.symm.eq, mul_assoc, hinv1]
  have h2 : (z * h) * star (z * h) = 1 := by
    have h2c : (h * h) * star z = star z * (h * h) := by
      have := congrArg star (hhz.mul_left hhz).eq
      simpa [star_mul, hh_star] using this.symm
    rw [star_mul, hh_star, mul_assoc, ← mul_assoc h, h2c, ← mul_assoc, hzz2, hinv1]
  have h3 : (z * h) * q₁ * star (z * h) = q₂ := by
    calc z * h * q₁ * star (z * h)
        = z * (h * q₁) * star (z * h) := by rw [mul_assoc z h q₁]
      _ = (z * q₁) * h * star (z * h) := by rw [hhq₁.eq, mul_assoc z q₁ h]
      _ = q₂ * ((z * h) * star (z * h)) := by simp only [hzq, mul_assoc]
      _ = q₂ := by rw [h2, mul_one]
  have h1z : 1 - z = (q₂ - q₁) * (1 - (2 : ℂ) • q₁) := by
    simp only [z, two_smul, mul_sub, sub_mul, mul_add, one_mul, mul_one, hp₁]
    abel
  have h1zs : 1 - star z = (1 - (2 : ℂ) • q₁) * (q₂ - q₁) := by
    have := congrArg star h1z
    simpa [star_mul, star_smul, hs₁, hs₂] using this
  have h2q : ‖1 - (2 : ℂ) • q₁‖ ≤ 1 + 2 * M := by
    calc ‖1 - (2 : ℂ) • q₁‖ ≤ ‖(1 : E)‖ + ‖(2 : ℂ) • q₁‖ := norm_sub_le _ _
      _ ≤ 1 + 2 * M := add_le_add NormOneLeOne.le_one (by
          rw [norm_smul, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
          exact mul_le_mul_of_nonneg_left hn₁ (by norm_num : (0 : ℝ) ≤ 2))
  have hnz : ‖1 - z‖ ≤ 1 / 20 := by
    rw [h1z]
    calc ‖(q₂ - q₁) * (1 - (2 : ℂ) • q₁)‖
        ≤ (1 / (20 * (1 + 2 * M))) * (1 + 2 * M) := (norm_mul_le _ _).trans
            (mul_le_mul hd2 h2q (norm_nonneg _) (by positivity))
      _ = 1 / 20 := by field_simp [show (1 + 2 * M) ≠ 0 by positivity]
  have hnzs : ‖1 - star z‖ ≤ 1 / 20 := by
    rw [h1zs]
    calc ‖(1 - (2 : ℂ) • q₁) * (q₂ - q₁)‖
        ≤ (1 + 2 * M) * (1 / (20 * (1 + 2 * M))) := (norm_mul_le _ _).trans
            (mul_le_mul h2q hd2 (norm_nonneg _) (by positivity))
      _ = 1 / 20 := by field_simp [show (1 + 2 * M) ≠ 0 by positivity]
  have hnh : ‖1 - h‖ ≤ 1 / 15 := by
    rw [norm_sub_rev]
    exact (norm_invSqrtOneSub_sub_one_le (by norm_num) (by norm_num) hr_norm).trans (by norm_num)
  have h4 : ‖1 - z * h‖ ≤ 1 / 5 := by
    have hsplit : 1 - z * h = (1 - z) + z * (1 - h) := by simp [mul_sub]
    have hzn : ‖z‖ ≤ 21 / 20 := by
      have := norm_sub_norm_le z 1
      rw [norm_sub_rev] at hnz
      have h1le : ‖(1 : E)‖ ≤ 1 := NormOneLeOne.le_one
      linarith
    rw [hsplit]
    calc ‖(1 - z) + z * (1 - h)‖
        ≤ 1 / 20 + (21 / 20) * (1 / 15) := (norm_add_le _ _).trans
            (add_le_add hnz ((norm_mul_le _ _).trans
              (mul_le_mul hzn hnh (norm_nonneg _) (by norm_num))))
      _ ≤ 1 / 5 := by norm_num
  have h5 : ‖1 - star (z * h)‖ ≤ 1 / 5 := by
    rw [star_mul, hh_star]
    have hsplit : 1 - h * star z = (1 - star z) + (1 - h) * star z := by simp [sub_mul]
    have hzsn : ‖star z‖ ≤ 21 / 20 := by
      have := norm_sub_norm_le (star z) 1
      rw [norm_sub_rev] at hnzs
      have h1le : ‖(1 : E)‖ ≤ 1 := NormOneLeOne.le_one
      linarith
    rw [hsplit]
    calc ‖(1 - star z) + (1 - h) * star z‖
        ≤ 1 / 20 + (1 / 15) * (21 / 20) := (norm_add_le _ _).trans
            (add_le_add hnzs ((norm_mul_le _ _).trans
              (mul_le_mul hnh hzsn (norm_nonneg _) (by norm_num))))
      _ ≤ 1 / 5 := by norm_num
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma nagyTrans_self {E : Type u} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneLeOne E]
    {q : E} (hq : q * q = q) : nagyTrans q q = 1 := by
  have h0 : invSqrtOneSub (0 : E) = 1 := by
    have hs := summable_invSqrtOneSub (E := E) (r := 0) (c := 0) le_rfl zero_lt_one (by simp)
    rw [invSqrtOneSub, hs.tsum_eq_zero_add]
    simp only [binomHalf, Complex.ofReal_one, pow_zero, one_smul, zero_pow (Nat.succ_ne_zero _), smul_zero, tsum_zero, add_zero]
  have hz : q * q + (1 - q) * (1 - q) = 1 := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, hq]; abel
  simp [nagyTrans, sq, h0, hz]

private lemma map_nagyTrans_matrix {R : Type*} {S : Type*}
    [NormedRing R] [NormOneClass R] [StarRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [NormedRing S] [NormOneClass S] [StarRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    (ψ : R →⋆ₐ[ℂ] S) (hψ : Continuous ψ) {n : ℕ} {q₂ q₁ : Matrix (Fin n) (Fin n) R}
    (hd : ‖q₂ - q₁‖ ≤ 1 / 4) :
    (nagyTrans q₂ q₁).map ψ = nagyTrans (q₂.map ψ) (q₁.map ψ) := by
  let Φ := map_starAlgHom_matrix ψ n
  have hΦ : Continuous (fun X : Matrix (Fin n) (Fin n) R => Φ X) := continuous_map_matrix hψ n
  change Φ ((q₂ * q₁ + (1 - q₂) * (1 - q₁)) * invSqrtOneSub ((q₂ - q₁) ^ 2)) = (Φ q₂ * Φ q₁ + (1 - Φ q₂) * (1 - Φ q₁)) * invSqrtOneSub ((Φ q₂ - Φ q₁) ^ 2)
  rw [map_mul]
  congr 1
  · change Φ (q₂ * q₁ + (1 - q₂) * (1 - q₁)) = Φ q₂ * Φ q₁ + (1 - Φ q₂) * (1 - Φ q₁)
    simp [map_add, map_mul, map_sub, map_one]
  have hr : ‖(q₂ - q₁) ^ 2‖ ≤ 1 / 16 :=
    (norm_pow_le_pow hd 2).trans (by norm_num)
  have hs := summable_invSqrtOneSub (c := 1 / 16) (by norm_num) (by norm_num) hr
  exact (map_tsum_of_continuous_add (fun X => Φ X) hΦ (map_zero Φ) (map_add Φ) hs).trans
    (tsum_congr fun k => by rw [map_smul, map_pow, map_pow, map_sub])

private lemma continuous_nagyTrans_comp {T : Type*} [TopologicalSpace T]
    {E : Type u} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E] [NormOneLeOne E]
    {f₂ f₁ : T → E} (hf₂ : Continuous f₂) (hf₁ : Continuous f₁)
    (hd : ∀ t, ‖f₂ t - f₁ t‖ ≤ 1 / 4) :
    Continuous (fun t => nagyTrans (f₂ t) (f₁ t)) := by
  refine Continuous.mul
    ((hf₂.mul hf₁).add ((continuous_const.sub hf₂).mul (continuous_const.sub hf₁))) ?_
  refine continuous_tsum
    (fun k => continuous_const.smul (((hf₂.sub hf₁).pow 2).pow k))
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num))
    fun k t => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (binomHalf_nonneg k)]
  have hr : ‖(f₂ t - f₁ t) ^ 2‖ ≤ 1 / 16 :=
    (norm_pow_le_pow (hd t) 2).trans (by norm_num)
  calc binomHalf k * ‖((f₂ t - f₁ t) ^ 2) ^ k‖
      ≤ 1 * (1 / 16 : ℝ) ^ k := mul_le_mul (binomHalf_le_one k)
          (norm_pow_le_pow hr k)
          (norm_nonneg _) zero_le_one
    _ = (1 / 16 : ℝ) ^ k := one_mul _

open OMA.S_mo_98078

private def stdProj (R : Type u) [Zero R] [One R] (m n : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if i = j ∧ i.1 < m then 1 else 0

private lemma isStarProjection_stdProj (R : Type u) [Semiring R] [StarRing R] (m n : ℕ) :
    IsStarProjection (stdProj R m n) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.mul_apply, stdProj]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · by_cases hi : i.1 < m <;> simp [hi]
      · intro k _ hki; simp [hki.symm]
    · simp only [hij]; refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hik : i = k
      · subst hik; simp [hij]
      · simp [hik]
  · ext i j
    simp only [Matrix.star_apply, stdProj]
    by_cases hij : j = i
    · subst hij; by_cases hj : j.1 < m <;> simp [hj]
    · simp [hij, Ne.symm hij]

private lemma map_stdProj {R : Type u} {S : Type v} [Semiring R] [Semiring S]
    (φ : R →+* S) (m n : ℕ) :
    (stdProj R m n).map φ = stdProj S m n := by
  ext i j; simp [stdProj, apply_ite φ]

private lemma trace_stdProj_complex {m n : ℕ} (hmn : m ≤ n) :
    (stdProj ℂ m n).trace = (m : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, stdProj, true_and]
  have hcard : (Finset.univ.filter fun i : Fin n => i.1 < m).card = m := by
    have hbij : Finset.map ⟨fun k : Fin m => (⟨k.1, lt_of_lt_of_le k.2 hmn⟩ : Fin n),
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ Finset.univ =
        Finset.univ.filter (fun i : Fin n => i.1 < m) := by
      ext i
      simp only [Finset.mem_map, Finset.mem_univ, true_and,
        Finset.mem_filter]
      exact ⟨fun ⟨k, hk⟩ => hk ▸ k.2, fun hi => ⟨⟨i.1, hi⟩, rfl⟩⟩
    rw [← hbij, Finset.card_map, Finset.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]

private def vecInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

private lemma planeRot_unitary {n : ℕ} {e w : Fin n → ℂ}
    (he : vecInner e e = 1) (hw : vecInner w w = 1) (hew : vecInner e w = 0) (t : ℝ) :
    let G : Matrix (Fin n) (Fin n) ℂ := fun i j =>
      (if i = j then 1 else 0) +
        ((Real.cos t - 1 : ℝ) : ℂ) * (e i * star (e j) + w i * star (w j)) +
        ((Real.sin t : ℝ) : ℂ) * (e i * star (w j) - w i * star (e j))
    star G * G = 1 ∧ G * star G = 1 := by
  have hwe : vecInner w e = 0 := by
    have := congrArg star hew
    simpa [vecInner, star_sum, star_mul, mul_comm] using this
  intro G
  have hmul_entry : ∀ (s : ℝ) (i j : Fin n),
      let Gs : Matrix (Fin n) (Fin n) ℂ := fun p q =>
        (if p = q then 1 else 0) +
          ((Real.cos s - 1 : ℝ) : ℂ) * (e p * star (e q) + w p * star (w q)) +
          ((Real.sin s : ℝ) : ℂ) * (e p * star (w q) - w p * star (e q))
      let Gms : Matrix (Fin n) (Fin n) ℂ := fun p q =>
        (if p = q then 1 else 0) +
          ((Real.cos s - 1 : ℝ) : ℂ) * (e p * star (e q) + w p * star (w q)) +
          ((-Real.sin s : ℝ) : ℂ) * (e p * star (w q) - w p * star (e q))
      (Gms * Gs) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
    intro s i j
    set c : ℂ := ((Real.cos s - 1 : ℝ) : ℂ)
    set sn : ℂ := ((Real.sin s : ℝ) : ℂ)
    have hcs : (c + 1) ^ 2 + sn ^ 2 = 1 := by
      have h := Real.cos_sq_add_sin_sq s
      have hc : ((((Real.cos s) ^ 2 + (Real.sin s) ^ 2 : ℝ) : ℂ)) = 1 := by exact_mod_cast h
      simp only [c, sn] at hc ⊢
      push_cast at hc ⊢
      linear_combination hc
    have hcs2 : 2 * c + c * c + sn * sn = 0 := by linear_combination hcs
    have hmul_v : ∀ (u : Fin n → ℂ) (p : Fin n),
        (∑ k : Fin n, ((if p = k then (1 : ℂ) else 0) +
            c * (e p * star (e k) + w p * star (w k)) +
            (-sn) * (e p * star (w k) - w p * star (e k))) * u k) =
          u p + (c * vecInner e u - sn * vecInner w u) * e p +
            (c * vecInner w u + sn * vecInner e u) * w p := fun u p => by
      have hite : (∑ k : Fin n, (if p = k then (1 : ℂ) else 0) * u k) = u p := by
        simp
      have h1 : (∑ k : Fin n, star (e k) * u k) = vecInner e u := rfl
      have h2 : (∑ k : Fin n, star (w k) * u k) = vecInner w u := rfl
      calc _ = (∑ k : Fin n, (if p = k then (1 : ℂ) else 0) * u k) +
              c * e p * (∑ k, star (e k) * u k) + c * w p * (∑ k, star (w k) * u k) -
              sn * e p * (∑ k, star (w k) * u k) + sn * w p * (∑ k, star (e k) * u k) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by rw [hite, h1, h2]; ring
    change (∑ k : Fin n, _) = _
    have hcol : ∀ k : Fin n,
        ((if k = j then (1 : ℂ) else 0) + c * (e k * star (e j) + w k * star (w j)) +
          sn * (e k * star (w j) - w k * star (e j))) =
        (if k = j then (1 : ℂ) else 0) +
          (c * star (e j) + sn * star (w j)) * e k +
          (c * star (w j) - sn * star (e j)) * w k := fun k => by ring
    let α : ℂ := c * star (e j) + sn * star (w j)
    let β : ℂ := c * star (w j) - sn * star (e j)
    let u : Fin n → ℂ := fun k => (if k = j then 1 else 0) + α * e k + β * w k
    have heu : vecInner e u = star (e j) + α := by
      simp only [vecInner, u, mul_add, Finset.sum_add_distrib]
      have h0 : (∑ k : Fin n, star (e k) * (if k = j then (1 : ℂ) else 0)) = star (e j) := by
        simp
      have h1 : (∑ k : Fin n, star (e k) * (α * e k)) = α * vecInner e e := by
        simp only [vecInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ k : Fin n, star (e k) * (β * w k)) = β * vecInner e w := by
        simp only [vecInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h0, h1, h2, he, hew]; ring
    have hwu : vecInner w u = star (w j) + β := by
      simp only [vecInner, u, mul_add, Finset.sum_add_distrib]
      have h0 : (∑ k : Fin n, star (w k) * (if k = j then (1 : ℂ) else 0)) = star (w j) := by
        simp
      have h1 : (∑ k : Fin n, star (w k) * (α * e k)) = α * vecInner w e := by
        simp only [vecInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have h2 : (∑ k : Fin n, star (w k) * (β * w k)) = β * vecInner w w := by
        simp only [vecInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h0, h1, h2, hwe, hw]; ring
    have hu_eq : ∀ k, ((if k = j then (1 : ℂ) else 0) + c * (e k * star (e j) + w k * star (w j)) + sn * (e k * star (w j) - w k * star (e j))) = u k := hcol
    have hcs_c : ((Real.cos s : ℝ) : ℂ) ^ 2 + ((Real.sin s : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq s
    have htrig : c + c + c ^ 2 + sn ^ 2 = 0 := by
      dsimp only [c, sn]; rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination hcs_c
    have hns : ((-Real.sin s : ℝ) : ℂ) = -sn := by dsimp only [sn]; exact Complex.ofReal_neg _
    refine (Finset.sum_congr rfl fun k _ => by dsimp only; rw [hns, hu_eq k]).trans
      ((hmul_v u i).trans ?_)
    rw [heu, hwu]; dsimp only [α, β]
    by_cases hij : i = j
    · subst hij; dsimp only [u]; rw [if_pos rfl, Matrix.one_apply_eq]
      linear_combination (e i * star (e i) + w i * star (w i)) * htrig
    · dsimp only [u]; rw [if_neg hij, Matrix.one_apply_ne hij]
      linear_combination (e i * star (e j) + w i * star (w j)) * htrig
  have hstarG : star G = (fun p q : Fin n =>
        (if p = q then (1 : ℂ) else 0) +
          ((Real.cos t - 1 : ℝ) : ℂ) * (e p * star (e q) + w p * star (w q)) +
          ((-Real.sin t : ℝ) : ℂ) * (e p * star (w q) - w p * star (e q))) := by
    ext p q
    by_cases hpq : q = p
    · subst hpq
      have hc1 : star ((Real.cos t - 1 : ℝ) : ℂ) = ((Real.cos t - 1 : ℝ) : ℂ) := by
        simpa [Complex.star_def] using Complex.conj_ofReal (Real.cos t - 1)
      have hs1 : star ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) := by
        simpa [Complex.star_def] using Complex.conj_ofReal (Real.sin t)
      change star (G q q) = _; dsimp only [G]
      rw [if_pos rfl, star_add, star_add, star_one, star_mul, hc1, star_add,
        star_mul, star_mul, star_star, star_star, star_mul, hs1, star_sub, star_mul, star_mul,
        star_star, star_star, Complex.ofReal_neg]; ring
    · have hc1 : star ((Real.cos t - 1 : ℝ) : ℂ) = ((Real.cos t - 1 : ℝ) : ℂ) := by
        simpa [Complex.star_def] using Complex.conj_ofReal (Real.cos t - 1)
      have hs1 : star ((Real.sin t : ℝ) : ℂ) = ((Real.sin t : ℝ) : ℂ) := by
        simpa [Complex.star_def] using Complex.conj_ofReal (Real.sin t)
      change star (G q p) = _; dsimp only [G]
      rw [if_neg hpq, if_neg (Ne.symm hpq), star_add, star_add, star_zero, star_mul, hc1,
        star_add, star_mul, star_mul, star_star, star_star, star_mul, hs1, star_sub, star_mul,
        star_mul, star_star, star_star, Complex.ofReal_neg]; ring
  constructor
  · ext i j; rw [hstarG]; exact hmul_entry t i j
  · ext i j
    have h1 := hmul_entry (-t) i j
    have hG1 : (fun p q : Fin n => (if p = q then (1 : ℂ) else 0) +
        ((Real.cos (-t) - 1 : ℝ) : ℂ) * (e p * star (e q) + w p * star (w q)) +
        ((-Real.sin (-t) : ℝ) : ℂ) * (e p * star (w q) - w p * star (e q))) = G := by
      ext p q; simp [G, Real.cos_neg, Real.sin_neg]
    have hG2 : (fun p q : Fin n => (if p = q then (1 : ℂ) else 0) +
        ((Real.cos (-t) - 1 : ℝ) : ℂ) * (e p * star (e q) + w p * star (w q)) +
        ((Real.sin (-t) : ℝ) : ℂ) * (e p * star (w q) - w p * star (e q))) = star G := by
      rw [hstarG]; ext p q; simp [Real.cos_neg, Real.sin_neg]
    dsimp only at h1; rw [hG1, hG2] at h1; exact h1

private lemma exists_unitary_path_col {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : vecInner v v = 1) :
    ∃ γ : C(unitInterval, UnitaryMat ℂ (n + 1)),
      γ 0 = ⟨1, by simp⟩ ∧
      ∀ i : Fin (n + 1), (∑ k, (γ 1).1 i k * v k) = if i = 0 then 1 else 0 := by
  let r₀ : ℝ := ‖v 0‖
  have hr₀_nn : 0 ≤ r₀ := norm_nonneg _
  have hr₀_sq_le : r₀ ^ 2 ≤ 1 := by
    have hv_re : ∑ i : Fin (n + 1), ‖v i‖ ^ 2 = 1 := by
      have := congrArg Complex.re hv
      simp only [vecInner, Complex.re_sum, Complex.one_re] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hsub : ‖v 0‖ ^ 2 ≤ ∑ i : Fin (n + 1), ‖v i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖v i‖) (Finset.mem_univ 0)
    exact hsub.trans hv_re.le
  have hr₀_le : r₀ ≤ 1 := by nlinarith
  have _ := hr₀_le
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, NormedSpace.exp (-(θ : ℂ) * Complex.I) * v 0 = (r₀ : ℂ) := by
    by_cases hv0 : v 0 = 0
    · refine ⟨0, by simp [hv0, r₀]⟩
    · refine ⟨Complex.arg (v 0), ?_⟩
      have hmul := Complex.norm_mul_exp_arg_mul_I (v 0)
      calc NormedSpace.exp (-(Complex.arg (v 0) : ℂ) * Complex.I) * v 0
          = Complex.exp (-(Complex.arg (v 0) : ℂ) * Complex.I) *
              ((r₀ : ℂ) * Complex.exp ((Complex.arg (v 0) : ℂ) * Complex.I)) := by
            rw [← Complex.exp_eq_exp_ℂ, hmul]
        _ = (r₀ : ℂ) * (Complex.exp (-(Complex.arg (v 0) : ℂ) * Complex.I) *
              Complex.exp ((Complex.arg (v 0) : ℂ) * Complex.I)) := by ring
        _ = (r₀ : ℂ) := by rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  let P : ℝ → UnitaryMat ℂ (n + 1) := fun s =>
    ⟨Matrix.diagonal (fun i : Fin (n + 1) =>
      if i = 0 then Complex.exp (-(s * θ : ℝ) * Complex.I) else 1), by
      have hnorm : ∀ x : ℝ, star (Complex.exp ((x : ℂ) * Complex.I)) *
          Complex.exp ((x : ℂ) * Complex.I) = 1 := fun x => by
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
          mul_neg, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      constructor <;> ext i j <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
      · by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
          · by_cases hi : i = 0
            · subst hi; simp only [↓reduceIte]; simpa [neg_mul] using hnorm (-(s * θ))
            · simp [hi]
          · intro k _ hki; simp [hki]
        · simp only [hij, ite_false]; refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [hki]
      · by_cases hij : i = j
        · subst hij
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
          · by_cases hi : i = 0
            · subst hi; simp only [↓reduceIte]; rw [mul_comm]; simpa [neg_mul] using hnorm (-(s * θ))
            · simp [hi]
          · intro k _ hki; simp [hki.symm]
        · simp only [hij, ite_false]; refine Finset.sum_eq_zero fun k _ => ?_
          by_cases hik : i = k
          · subst hik; simp [Ne.symm hij]
          · simp [hik]⟩
  have hP_cont : Continuous P :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
      simp only [Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · simp only [if_pos hi, ite_true]
          exact Complex.continuous_exp.comp
            (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg).mul
              continuous_const)
        · simp only [if_neg hi, ite_true]; exact continuous_const
      · simp only [if_neg hij]; exact continuous_const) _
  let v' : Fin (n + 1) → ℂ := fun i => ∑ k, (P 1).1 i k * v k
  have hv'0 : v' 0 = (r₀ : ℂ) := by
    simp only [v', P, Matrix.diagonal_apply, one_mul]
    rw [Finset.sum_eq_single 0]
    · simpa [Complex.exp_eq_exp_ℂ, neg_mul] using hθ
    · intro k _ hk; simp [hk.symm]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hv'_norm : vecInner v' v' = 1 := by
    have hp1 := (P 1).2.1
    calc vecInner v' v'
        = ∑ k, ∑ l, (star (P 1).1 * (P 1).1) k l * (star (v k) * v l) := by
          have h1 : vecInner v' v' =
              ∑ i, ∑ k, ∑ l, star ((P 1).1 i k * v k) * ((P 1).1 i l * v l) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [v']; rw [star_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
          have hsw : ∀ (f : Fin (n + 1) → Fin (n + 1) → ℂ),
              (∑ i, ∑ k, ∑ l, star (f i k) * f i l) = ∑ k, ∑ l, ∑ i, star (f i k) * f i l := fun f => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [h1, hsw]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [Matrix.star_apply, star_mul]; ring
      _ = vecInner v v := by
          rw [hp1]
          simp only [vecInner, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
      _ = 1 := hv
  have hv'_tail_sq : ∑ i : Fin (n + 1), (if i = 0 then (0 : ℝ) else ‖v' i‖ ^ 2) = 1 - r₀ ^ 2 := by
    have hre : ∑ i : Fin (n + 1), ‖v' i‖ ^ 2 = 1 := by
      have := congrArg Complex.re hv'_norm
      simp only [vecInner, Complex.re_sum, Complex.one_re] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have h0 : ‖v' 0‖ ^ 2 = r₀ ^ 2 := by
      rw [hv'0, Complex.norm_real, Real.norm_of_nonneg hr₀_nn]
    have hsplit : (∑ i : Fin (n + 1), ‖v' i‖ ^ 2) =
        ‖v' 0‖ ^ 2 + ∑ i : Fin (n + 1), (if i = 0 then (0 : ℝ) else ‖v' i‖ ^ 2) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
      congr 1
      have her : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else ‖v' i‖ ^ 2) =
          ∑ i ∈ Finset.univ.erase 0, (if i = 0 then (0 : ℝ) else ‖v' i‖ ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1))),
          if_pos rfl, zero_add]
      rw [her]
      exact Finset.sum_congr rfl fun i hi => by
        rw [if_neg (Finset.ne_of_mem_erase hi)]
    linarith
  by_cases hr1 : r₀ = 1
  · refine ⟨⟨fun t => P t.1, hP_cont.comp continuous_subtype_val⟩, ?_, ?_⟩
    · ext i j; simp [P, Matrix.one_apply]
    · intro i
      change v' i = if i = 0 then 1 else 0
      by_cases hi : i = 0
      · subst hi; simp [hv'0, hr1]
      · simp only [if_neg hi]
        have hsum0 : ∑ k : Fin (n + 1), (if k = 0 then (0 : ℝ) else ‖v' k‖ ^ 2) = 0 := by
          rw [hv'_tail_sq, hr1]; ring
        have hle : ‖v' i‖ ^ 2 ≤ 0 := by
          have := Finset.single_le_sum
            (f := fun k : Fin (n + 1) => if k = 0 then (0 : ℝ) else ‖v' k‖ ^ 2)
            (fun k _ => by split_ifs <;> positivity) (Finset.mem_univ i)
          simpa [hi, hsum0] using this
        have hn0 : ‖v' i‖ = 0 := by nlinarith [norm_nonneg (v' i)]
        exact norm_eq_zero.mp hn0
  · let σ : ℝ := Real.sqrt (1 - r₀ ^ 2)
    have h1r_pos : 0 < 1 - r₀ ^ 2 := by
      have hlt : r₀ < 1 := lt_of_le_of_ne hr₀_le hr1; nlinarith
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1r_pos
    have hσ_sq : σ ^ 2 = 1 - r₀ ^ 2 := Real.sq_sqrt h1r_pos.le
    let e : Fin (n + 1) → ℂ := fun i => if i = 0 then 1 else 0
    let w : Fin (n + 1) → ℂ := fun i => if i = 0 then 0 else ((σ⁻¹ : ℝ) : ℂ) * v' i
    have he : vecInner e e = 1 := by simp [vecInner, e]
    have hew : vecInner e w = 0 := Finset.sum_eq_zero fun i _ => by by_cases hi : i = 0 <;> simp [e, w, hi]
    have hw : vecInner w w = 1 := by
      simp only [vecInner, w]
      have hterm : ∀ i : Fin (n + 1),
          star (if i = 0 then (0 : ℂ) else ((σ⁻¹ : ℝ) : ℂ) * v' i) *
            (if i = 0 then 0 else ((σ⁻¹ : ℝ) : ℂ) * v' i) =
          (((if i = 0 then (0 : ℝ) else (σ⁻¹) ^ 2 * ‖v' i‖ ^ 2) : ℝ) : ℂ) := fun i => by
        by_cases hi : i = 0
        · simp [hi]
        · simp only [if_neg hi]
          have hvc : (starRingEnd ℂ) (v' i) * v' i = ((‖v' i‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc star (((σ⁻¹ : ℝ) : ℂ) * v' i) * (((σ⁻¹ : ℝ) : ℂ) * v' i)
              = ((σ⁻¹ : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) (v' i) * v' i) := by
                simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
            _ = _ := by rw [hvc]; push_cast; ring
      simp_rw [hterm, ← Complex.ofReal_sum]
      have hpull : (∑ i : Fin (n + 1), if i = 0 then (0 : ℝ) else (σ⁻¹) ^ 2 * ‖v' i‖ ^ 2) =
          (σ⁻¹) ^ 2 * ∑ i : Fin (n + 1), (if i = 0 then (0 : ℝ) else ‖v' i‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      rw [hpull, hv'_tail_sq, ← hσ_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ_pos.ne'),
        Complex.ofReal_one]
    let α : ℝ := Real.arccos r₀
    have hcos : Real.cos α = r₀ := Real.cos_arccos (by linarith) hr₀_le
    have hsin : Real.sin α = σ := Real.sin_arccos r₀
    let R : ℝ → UnitaryMat ℂ (n + 1) := fun s =>
      ⟨fun i j => (if i = j then 1 else 0) +
        ((Real.cos (s * α) - 1 : ℝ) : ℂ) * (e i * star (e j) + w i * star (w j)) +
        ((Real.sin (s * α) : ℝ) : ℂ) * (e i * star (w j) - w i * star (e j)),
       planeRot_unitary he hw hew (s * α)⟩
    have hR_cont : Continuous R :=
      Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
        have hc1 : Continuous (fun s : ℝ => ((Real.cos (s * α) - 1 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).sub continuous_const)
        have hc2 : Continuous (fun s : ℝ => ((Real.sin (s * α) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (Real.continuous_sin.comp (continuous_id.mul continuous_const))
        exact (continuous_const.add (hc1.mul continuous_const)).add (hc2.mul continuous_const)) _
    have hRP_u : ∀ t : unitInterval,
        star ((R t.1).1 * (P t.1).1) * ((R t.1).1 * (P t.1).1) = 1 ∧
          ((R t.1).1 * (P t.1).1) * star ((R t.1).1 * (P t.1).1) = 1 := fun t => by
      have hr := (R t.1).2; have hp := (P t.1).2
      exact ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star (R t.1).1), hr.1, one_mul, hp.1],
             by rw [star_mul, mul_assoc, ← mul_assoc (P t.1).1, hp.2, one_mul, hr.2]⟩
    let γRP : C(unitInterval, UnitaryMat ℂ (n + 1)) :=
      ⟨fun t => ⟨(R t.1).1 * (P t.1).1, hRP_u t⟩,
       Continuous.subtype_mk
        ((continuous_subtype_val.comp (hR_cont.comp continuous_subtype_val)).mul
          (continuous_subtype_val.comp (hP_cont.comp continuous_subtype_val))) hRP_u⟩
    refine ⟨γRP, ?_, ?_⟩
    · ext i j
      have hR0 : (R 0).1 = 1 := by
        ext a b; by_cases hab : a = b <;> simp [R, Matrix.one_apply, hab]
      have hP0 : (P 0).1 = 1 := by
        ext a b; by_cases hab : a = b <;> simp [P, Matrix.one_apply, hab]
      change ((R 0).1 * (P 0).1) i j = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j
      rw [hR0, hP0, one_mul]
    · intro i
      change (∑ k, ((R 1).1 * (P 1).1) i k * v k) = if i = 0 then 1 else 0
      have hmul_assoc : (∑ k, ((R 1).1 * (P 1).1) i k * v k) = ∑ k, (R 1).1 i k * v' k := by
        simp only [Matrix.mul_apply, v', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hmul_assoc]
      have hv'_decomp : ∀ k, v' k = (r₀ : ℂ) * e k + (σ : ℂ) * w k := fun k => by
        by_cases hk : k = 0
        · subst hk; simp [e, w, hv'0]
        · simp only [e, w, if_neg hk, mul_zero, zero_add, ← mul_assoc]
          have : (σ : ℂ) * ((σ⁻¹ : ℝ) : ℂ) = 1 := by
            exact_mod_cast mul_inv_cancel₀ hσ_pos.ne'
          rw [this, one_mul]
      have hev' : vecInner e v' = (r₀ : ℂ) := by
        rw [show v' = fun k => (r₀ : ℂ) * e k + (σ : ℂ) * w k from funext hv'_decomp]
        have : vecInner e (fun k => (r₀ : ℂ) * e k + (σ : ℂ) * w k) =
            (r₀ : ℂ) * vecInner e e + (σ : ℂ) * vecInner e w := by
          simp only [vecInner, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, he, hew]; ring
      have hwv' : vecInner w v' = (σ : ℂ) := by
        have hwe : vecInner w e = 0 := by
          have := congrArg star hew; simpa [vecInner, star_sum, star_mul, mul_comm] using this
        rw [show v' = fun k => (r₀ : ℂ) * e k + (σ : ℂ) * w k from funext hv'_decomp]
        have : vecInner w (fun k => (r₀ : ℂ) * e k + (σ : ℂ) * w k) =
            (r₀ : ℂ) * vecInner w e + (σ : ℂ) * vecInner w w := by
          simp only [vecInner, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hwe, hw]; ring
      have hcalc : (∑ k, (R 1).1 i k * v' k) = v' i +
          (((r₀ - 1 : ℝ) : ℂ) * vecInner e v' + (σ : ℂ) * vecInner w v') * e i +
          (((r₀ - 1 : ℝ) : ℂ) * vecInner w v' - (σ : ℂ) * vecInner e v') * w i := by
        simp only [R, one_mul, hcos, hsin]
        have h0 : (∑ k, (if i = k then (1 : ℂ) else 0) * v' k) = v' i := by simp
        calc _ = (∑ k, (if i = k then (1 : ℂ) else 0) * v' k) +
              ((r₀ - 1 : ℝ) : ℂ) * e i * vecInner e v' +
              ((r₀ - 1 : ℝ) : ℂ) * w i * vecInner w v' +
              (σ : ℂ) * e i * vecInner w v' -
              (σ : ℂ) * w i * vecInner e v' := by
              simp only [vecInner, Finset.mul_sum, ← Finset.sum_add_distrib,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [h0]; ring
      rw [hcalc, hev', hwv', hv'_decomp i]
      have hsq : (r₀ : ℂ) ^ 2 + (σ : ℂ) ^ 2 = 1 := by
        have : r₀ ^ 2 + σ ^ 2 = 1 := by linarith
        exact_mod_cast this
      change _ = e i
      push_cast
      linear_combination e i * hsq

private def borderMat {n : ℕ} (u : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
  if hi : i = 0 then if j = 0 then 1 else 0
  else if hj : j = 0 then 0 else u (i.pred hi) (j.pred hj)

private lemma borderMat_mul_left {n : ℕ} {u : Matrix (Fin n) (Fin n) ℂ}
    (hu : star u * u = 1) : star (borderMat u) * borderMat u = 1 :=
  Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp [borderMat, Matrix.star_apply, Fin.succ_ne_zero]
    · subst hi; simp [borderMat, Matrix.star_apply, Fin.succ_ne_zero, hj, Ne.symm hj]
    · subst hj; simp [borderMat, Matrix.star_apply, Fin.succ_ne_zero, hi]
    · have h0 : (star (borderMat u)) i 0 * borderMat u 0 j = 0 := by
        simp [borderMat, Matrix.star_apply, hi, hj]
      rw [h0, zero_add]
      have hs : (∑ k : Fin n, (star (borderMat u)) i k.succ * borderMat u k.succ j) =
          (star u * u) (i.pred hi) (j.pred hj) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
        simp [borderMat, Matrix.star_apply, hi, hj, Fin.succ_ne_zero, Fin.pred_succ]
      rw [hs, hu, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, show i.pred hi ≠ j.pred hj from fun e => hij (Fin.pred_inj.mp e)]

private def borderUnitary {n : ℕ} (w : UnitaryMat ℂ n) : UnitaryMat ℂ (n + 1) :=
  have hMs : star (borderMat w.1) = borderMat (star w.1) := Matrix.ext fun i j => by
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [borderMat, Matrix.star_apply, hi, hj]
  ⟨borderMat w.1, borderMat_mul_left w.2.1, by
    have h2 := borderMat_mul_left (u := star w.1) (by rw [star_star]; exact w.2.2)
    rwa [← hMs, star_star] at h2⟩

private lemma joined_one_unitary_complex :
    ∀ (n : ℕ) (u : UnitaryMat ℂ n), Joined (⟨1, by simp⟩ : UnitaryMat ℂ n) u
  | 0, u => by
      have hu : u = ⟨1, by simp⟩ := Subtype.ext (Matrix.ext fun i => Fin.elim0 i)
      exact hu ▸ Joined.refl _
  | n + 1, u => by
      let v : Fin (n + 1) → ℂ := fun i => u.1 i 0
      have hv : vecInner v v = 1 := by
        have := congrFun (congrFun u.2.1 0) 0
        simpa [vecInner, v, Matrix.mul_apply, Matrix.star_apply] using this
      obtain ⟨γ, hγ0, hγ1⟩ := exists_unitary_path_col v hv
      let u₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (γ 1).1 * u.1
      have hu₁ : star u₁ * u₁ = 1 ∧ u₁ * star u₁ = 1 := by
        have h1 := (γ 1).2; have h2 := u.2
        exact ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star (γ 1).1), h1.1, one_mul, h2.1],
               by rw [star_mul, mul_assoc, ← mul_assoc u.1, h2.2, one_mul, h1.2]⟩
      have hu₁_col0 : ∀ i : Fin (n + 1), u₁ i 0 = if i = 0 then 1 else 0 := hγ1
      have hu₁_row0 : ∀ j : Fin (n + 1), u₁ 0 j = if j = 0 then 1 else 0 := fun j => by
        by_cases hj : j = 0
        · subst hj; simpa using hu₁_col0 0
        · simp only [if_neg hj]
          have h := congrFun (congrFun hu₁.1 0) j
          rw [Matrix.mul_apply, Matrix.one_apply, if_neg (Ne.symm hj)] at h
          rw [Finset.sum_eq_single 0] at h
          · simpa [Matrix.star_apply, hu₁_col0] using h
          · intro k _ hk; simp [Matrix.star_apply, hu₁_col0, hk]
          · intro h0; exact absurd (Finset.mem_univ _) h0
      let u' : UnitaryMat ℂ n :=
        ⟨fun i j => u₁ i.succ j.succ, by
          constructor <;> ext i j
          · have h := congrFun (congrFun hu₁.1 i.succ) j.succ
            rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h
            simp only [Matrix.star_apply, hu₁_row0, Fin.succ_ne_zero, ite_false, star_zero,
              zero_mul, zero_add, Fin.succ_inj] at h
            exact h
          · have h := congrFun (congrFun hu₁.2 i.succ) j.succ
            rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h
            simp only [Matrix.star_apply, hu₁_col0, Fin.succ_ne_zero, ite_false, star_zero,
              mul_zero, zero_add, Fin.succ_inj] at h
            exact h⟩
      obtain ⟨δ⟩ := joined_one_unitary_complex n u'
      let emb : UnitaryMat ℂ n → UnitaryMat ℂ (n + 1) := borderUnitary
      have hemb_cont : Continuous emb :=
        Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
          by_cases hi : i = 0
          · simp only [borderMat, dif_pos hi]; exact continuous_const
          · by_cases hj : j = 0
            · simp only [borderMat, dif_neg hi, dif_pos hj]; exact continuous_const
            · simp only [borderMat, dif_neg hi, dif_neg hj]
              exact (continuous_apply (j.pred hj)).comp
                ((continuous_apply (i.pred hi)).comp continuous_subtype_val)) _
      have hemb1 : emb ⟨1, by simp⟩ = ⟨1, by simp⟩ := Subtype.ext (Matrix.ext fun i j => by
        change (if hi : i = 0 then if j = 0 then (1 : ℂ) else 0
          else if hj : j = 0 then 0 else (1 : Matrix (Fin n) (Fin n) ℂ) (i.pred hi) (j.pred hj)) =
          (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j
        by_cases hi : i = 0 <;> by_cases hj : j = 0
        · subst hi hj; simp
        · subst hi; simp [hj, Ne.symm hj]
        · subst hj; simp [hi]
        · simp [hi, hj, Matrix.one_apply, Fin.pred_inj])
      have hemb_u' : emb u' = ⟨u₁, hu₁⟩ := by
        ext i j
        by_cases hi : i = 0
        · subst hi; simp [emb, borderUnitary, borderMat, hu₁_row0]
        · by_cases hj : j = 0
          · subst hj; simp [emb, borderUnitary, borderMat, hi, hu₁_col0]
          · simp [emb, borderUnitary, borderMat, hi, hj, u', Fin.succ_pred]
      have hj1 : Joined (⟨1, by simp⟩ : UnitaryMat ℂ (n + 1)) ⟨u₁, hu₁⟩ := by
        rw [← hemb1, ← hemb_u']
        exact Joined.map (⟨δ⟩ : Joined _ _) hemb_cont
      have hj2 : Joined (⟨u₁, hu₁⟩ : UnitaryMat ℂ (n + 1)) u :=
        ⟨{ toFun := fun t =>
             ⟨star (γ t).1 * u₁, by
               have hg := (γ t).2
               exact ⟨by rw [star_mul, star_star, mul_assoc, ← mul_assoc (γ t).1, hg.2,
                           one_mul, hu₁.1],
                      by rw [star_mul, star_star, mul_assoc, ← mul_assoc u₁, hu₁.2,
                           one_mul, hg.1]⟩⟩
           continuous_toFun := Continuous.subtype_mk
             ((continuous_star.comp (continuous_subtype_val.comp γ.continuous)).mul
               (continuous_const : Continuous fun _ : unitInterval => u₁))
             (fun t =>
               ⟨by change star (star (γ t).1 * u₁) * (star (γ t).1 * u₁) = 1
                   rw [star_mul, star_star, mul_assoc, ← mul_assoc (γ t).1, (γ t).2.2, one_mul, hu₁.1],
                by change (star (γ t).1 * u₁) * star (star (γ t).1 * u₁) = 1
                   rw [star_mul, star_star, mul_assoc, ← mul_assoc u₁, hu₁.2, one_mul, (γ t).2.1]⟩)
           source' := Subtype.ext (by change star (γ 0).1 * u₁ = u₁; simp [hγ0])
           target' := Subtype.ext (by
             change star (γ 1).1 * ((γ 1).1 * u.1) = u.1
             rw [← mul_assoc, (γ 1).2.1, one_mul]) }⟩
      exact hj1.trans hj2

private lemma scalar_proj_unitary_stdProj :
    ∀ (n : ℕ) (p : Matrix (Fin n) (Fin n) ℂ), IsStarProjection p →
      ∃ (m : ℕ), m ≤ n ∧ ∃ U : UnitaryMat ℂ n, U.1 * p * star U.1 = stdProj ℂ m n
  | 0, p, _ => ⟨0, le_rfl, ⟨1, by simp⟩, Matrix.ext fun i => Fin.elim0 i⟩
  | n + 1, p, hp => by
      by_cases hp0 : p = 0
      · refine ⟨0, Nat.zero_le _, ⟨1, by simp⟩, ?_⟩
        rw [hp0, mul_zero, zero_mul]; ext i j; simp [stdProj]
      · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), (fun i => p i j₀) ≠ 0 := by
          by_contra hall; push Not at hall; apply hp0
          ext i j; exact congrFun (hall j) i
        let c : Fin (n + 1) → ℂ := fun i => p i j₀
        let ν : ℝ := Real.sqrt (∑ i : Fin (n + 1), ‖c i‖ ^ 2)
        have hν_pos : 0 < ν := by
          refine Real.sqrt_pos.mpr ?_
          obtain ⟨i₀, hi₀⟩ : ∃ i₀, c i₀ ≠ 0 := Function.ne_iff.mp hj₀
          exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
            (Finset.single_le_sum (fun i _ => sq_nonneg ‖c i‖) (Finset.mem_univ i₀))
        let v : Fin (n + 1) → ℂ := fun i => ((ν⁻¹ : ℝ) : ℂ) * c i
        have hv : vecInner v v = 1 := by
          have hterm : ∀ i, star (v i) * v i = ((((ν⁻¹) ^ 2 * ‖c i‖ ^ 2 : ℝ)) : ℂ) := fun i => by
            have hcc : (starRingEnd ℂ) (c i) * c i = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc star (v i) * v i
                = ((ν⁻¹ : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) (c i) * c i) := by
                  simp only [v, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
              _ = _ := by rw [hcc]; push_cast; ring
          simp only [vecInner, hterm, ← Complex.ofReal_sum, ← Finset.mul_sum]
          have hsq : ν ^ 2 = ∑ i : Fin (n + 1), ‖c i‖ ^ 2 :=
            Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
          rw [← hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hν_pos.ne'), Complex.ofReal_one]
        have hpv : ∀ i, (∑ k, p i k * v k) = v i := fun i => by
          have : (∑ k, p i k * (((ν⁻¹ : ℝ) : ℂ) * p k j₀)) =
              ((ν⁻¹ : ℝ) : ℂ) * ∑ k, p i k * p k j₀ := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          dsimp only [v, c]; rw [this]
          congr 1; exact congrFun (congrFun hp.isIdempotentElem.eq i) j₀
        obtain ⟨γ, _, hγ1⟩ := exists_unitary_path_col v hv
        let G := γ 1
        let q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := G.1 * p * star G.1
        have hq : IsStarProjection q :=
          ⟨by change (G.1 * p * star G.1) * (G.1 * p * star G.1) = G.1 * p * star G.1
              simp only [mul_assoc]; rw [← mul_assoc (star G.1), G.2.1, one_mul,
                ← mul_assoc p, hp.isIdempotentElem.eq],
           by change star (G.1 * p * star G.1) = G.1 * p * star G.1
              simp [star_mul, mul_assoc, hp.isSelfAdjoint.star_eq]⟩
        have hq_col0 : ∀ i, q i 0 = if i = 0 then 1 else 0 := fun i => by
          have hGs : ∀ k, (star G.1) k 0 = v k := fun k => by
            have : ∀ l, (∑ r, (star G.1) l r * (if r = 0 then (1 : ℂ) else 0)) = v l := fun l => by
              simp_rw [← hγ1]
              calc (∑ r, (star G.1) l r * ∑ s, G.1 r s * v s)
                  = ∑ s, (star G.1 * G.1) l s * v s := by
                    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                    rw [Finset.sum_comm]
                    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                _ = v l := by simp [G.2.1, Matrix.one_apply]
            simpa using this k
          calc q i 0 = ∑ r, G.1 i r * (∑ k, p r k * (star G.1) k 0) := by
                simp only [q, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ r, G.1 i r * v r := by simp_rw [hGs, hpv]
            _ = if i = 0 then 1 else 0 := hγ1 i
        have hq_row0 : ∀ j, q 0 j = if j = 0 then 1 else 0 := fun j => by
          rw [← hq.isSelfAdjoint.star_eq, Matrix.star_apply, hq_col0]
          by_cases hj : j = 0 <;> simp [hj]
        let q' : Matrix (Fin n) (Fin n) ℂ := fun i j => q i.succ j.succ
        have hq' : IsStarProjection q' := by
          refine ⟨?_, ?_⟩
          · change q' * q' = q'; ext i j
            have h := congrFun (congrFun hq.isIdempotentElem.eq i.succ) j.succ
            rw [Matrix.mul_apply, Fin.sum_univ_succ] at h
            simp only [hq_col0, Fin.succ_ne_zero, ite_false, zero_mul, zero_add] at h
            exact h
          · change star q' = q'; ext i j
            exact congrFun (congrFun hq.isSelfAdjoint.star_eq i.succ) j.succ
        obtain ⟨m', hm', U', hU'⟩ := scalar_proj_unitary_stdProj n q' hq'
        let W : UnitaryMat ℂ (n + 1) := borderUnitary U'
        have hWq : W.1 * q * star W.1 = stdProj ℂ (m' + 1) (n + 1) := by
          have hW0r : ∀ b : Fin (n + 1), W.1 0 b = if b = 0 then 1 else 0 := fun b => rfl
          have hW0c : ∀ a : Fin (n + 1), W.1 a 0 = if a = 0 then 1 else 0 := fun a => by
            by_cases ha : a = 0 <;> simp [W, borderUnitary, borderMat, ha]
          have hWq0r : ∀ b : Fin (n + 1), (W.1 * q) 0 b = if b = 0 then 1 else 0 := fun b => by
            simp [Matrix.mul_apply, hW0r, hq_row0]
          have hWq0c : ∀ a : Fin (n + 1), (W.1 * q) a 0 = if a = 0 then 1 else 0 := fun a => by
            simp [Matrix.mul_apply, hq_col0, hW0c]
          ext i j
          by_cases hi : i = 0 <;> by_cases hj : j = 0
          · subst hi hj; simp [Matrix.mul_apply, Matrix.star_apply, hWq0r, hW0r, stdProj]
          · subst hi; simp [Matrix.mul_apply, Matrix.star_apply, hWq0r, hW0c, hj, Ne.symm hj, stdProj]
          · subst hj; have hc0 := hWq0c i; rw [if_neg hi, Matrix.mul_apply] at hc0; simp [Matrix.mul_apply, Matrix.star_apply, hW0r, stdProj, hi, hc0]
          · have hsub : (W.1 * q * star W.1) i j = (U'.1 * q' * star U'.1) (i.pred hi) (j.pred hj) := by
              simp only [Matrix.mul_apply, Matrix.star_apply]
              rw [Fin.sum_univ_succ]
              simp only [W, borderUnitary, borderMat, hi, hj, Fin.succ_ne_zero, ↓reduceDIte, star_zero, mul_zero,
                zero_add, Fin.pred_succ]
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              rw [Fin.sum_univ_succ]
              simp [Fin.succ_ne_zero, Fin.pred_succ, q']
            have hgoal : (W.1 * q * star W.1) i j = stdProj ℂ (m' + 1) (n + 1) i j := by
              rw [hsub, hU']
              have hip : (i.pred hi).1 < m' ↔ i.1 < m' + 1 := by
                have := Fin.succ_pred i hi
                have hv : (i.pred hi).1 + 1 = i.1 := congrArg Fin.val this
                omega
              by_cases hij : i = j
              · subst hij; simp only [stdProj, true_and, hip]
              · have hne : i.pred hi ≠ j.pred hj := fun e => hij ((Fin.pred_inj.mp e))
                simp [stdProj, hij, hne]
            exact hgoal
        refine ⟨m' + 1, Nat.succ_le_succ hm', ⟨W.1 * G.1,
          by rw [star_mul, mul_assoc, ← mul_assoc (star W.1), W.2.1, one_mul, G.2.1],
          by rw [star_mul, mul_assoc, ← mul_assoc G.1, G.2.2, one_mul, W.2.2]⟩, ?_⟩
        change (W.1 * G.1) * p * star (W.1 * G.1) = _; rw [star_mul]; simpa only [q, mul_assoc] using hWq

private lemma k0Unital_complex_eq_imp_unitary {n m : ℕ} (hmn : m ≤ n)
    {p : Matrix (Fin n) (Fin n) ℂ} (hp : IsStarProjection p)
    (heq : (QuotientAddGroup.mk (FreeAbelianGroup.of ⟨n, ⟨p, hp⟩⟩) : K0Unital ℂ) =
      QuotientAddGroup.mk (FreeAbelianGroup.of ⟨n, ⟨stdProj ℂ m n, isStarProjection_stdProj ℂ m n⟩⟩)) :
    ∃ U : UnitaryMat ℂ n, U.1 * p * star U.1 = stdProj ℂ m n := by
  let trFree : FreeAbelianGroup (ProjSigma ℂ) →+ ℂ :=
    FreeAbelianGroup.lift (fun x => x.2.1.trace)
  have htr_ker : AddSubgroup.closure (k0Rel ℂ) ≤ trFree.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ (⟨x, y, ⟨v, hv1, hv2⟩, rfl⟩ | ⟨x, y, z, hz, rfl⟩)
    · change trFree _ = 0; rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, ← hv1, ← hv2, Matrix.trace_mul_comm, sub_self]
    · change trFree _ = 0
      have hbd_tr : (blockDiag x.2.1 y.2.1).trace = x.2.1.trace + y.2.1.trace := by
        simp only [Matrix.trace, Matrix.diag, blockDiag]
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          simp [Fin.val_castAdd, i.2]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hn : ¬ (Fin.natAdd x.1 j).1 < x.1 := by simp [Fin.val_natAdd]
          simp [Fin.val_natAdd]
      have hof : ∀ w : ProjSigma ℂ, trFree (FreeAbelianGroup.of w) = w.2.1.trace :=
        fun w => FreeAbelianGroup.lift_apply_of (f := fun x : ProjSigma ℂ => x.2.1.trace) w
      rw [map_sub, map_sub, hof ⟨x.1 + y.1, z⟩, hof x, hof y, hz, hbd_tr]; ring
  let trK0 : K0Unital ℂ →+ ℂ := QuotientAddGroup.lift _ trFree htr_ker
  have htr_eq : p.trace = (stdProj ℂ m n).trace := by
    have h := congrArg trK0 heq
    exact (FreeAbelianGroup.lift_apply_of (f := fun x : ProjSigma ℂ => x.2.1.trace) ⟨n, ⟨p, hp⟩⟩).symm.trans (h.trans (FreeAbelianGroup.lift_apply_of (f := fun x : ProjSigma ℂ => x.2.1.trace) _))
  obtain ⟨k, hkn, U, hU⟩ := scalar_proj_unitary_stdProj n p hp
  have htr_p : p.trace = (k : ℂ) := by
    rw [← trace_stdProj_complex hkn, ← hU, Matrix.trace_mul_comm (U.1 * p),
      ← mul_assoc, U.2.1, one_mul]
  have hkm : k = m := by
    have : (k : ℂ) = (m : ℂ) := by rw [← htr_p, htr_eq, trace_stdProj_complex hmn]
    exact Nat.cast_injective this
  subst hkm
  exact ⟨U, hU⟩

open OMA.S_mo_98078
open scoped Matrix.Norms.Operator

private lemma blockDiag_mul {R : Type u} [Semiring R] {m n : ℕ}
    (a₁ a₂ : Matrix (Fin m) (Fin m) R) (b₁ b₂ : Matrix (Fin n) (Fin n) R) :
    blockDiag a₁ b₁ * blockDiag a₂ b₂ = blockDiag (a₁ * a₂) (b₁ * b₂) := by
  have hnot : ∀ k : Fin n, ¬ m + k.1 < m := fun k => by omega
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp [blockDiag, hi, hj, Fin.val_castAdd, Fin.val_natAdd, hnot, Matrix.mul_apply]
  · simp [blockDiag, hi, hj, Fin.val_castAdd, Fin.val_natAdd, hnot]
  · simp [blockDiag, hi, hj, Fin.val_castAdd, Fin.val_natAdd, hnot]
  · simp only [blockDiag, hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.is_lt, zero_mul,
      Finset.sum_const_zero, zero_add, Fin.val_natAdd, hnot, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by
      have hk : (⟨m + k.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt (hnot k)) (Fin.natAdd m k).2⟩ : Fin n) = k :=
        Fin.ext (Nat.add_sub_cancel_left m k.1)
      rw [hk]

private lemma blockDiag_star {R : Type u} [Semiring R] [StarRing R] {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R) :
    star (blockDiag a b) = blockDiag (star a) (star b) := by
  ext i j
  simp only [Matrix.star_apply, blockDiag]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj]

private lemma isStarProj_blockDiag {R : Type u} [Semiring R] [StarRing R] {m n : ℕ}
    {a : Matrix (Fin m) (Fin m) R} {b : Matrix (Fin n) (Fin n) R}
    (ha : IsStarProjection a) (hb : IsStarProjection b) :
    IsStarProjection (blockDiag a b) :=
  ⟨by change blockDiag a b * blockDiag a b = blockDiag a b
      rw [blockDiag_mul, ha.isIdempotentElem.eq, hb.isIdempotentElem.eq],
   by change star (blockDiag a b) = blockDiag a b
      rw [blockDiag_star, ha.isSelfAdjoint.star_eq, hb.isSelfAdjoint.star_eq]⟩

private lemma blockDiag_one {R : Type u} [Semiring R] (m n : ℕ) :
    blockDiag (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [blockDiag, Matrix.one_apply, Fin.ext_iff]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp [hi, hj]
  · have : i.1 ≠ j.1 := fun h => by omega
    simp [hi, hj, this]
  · have : i.1 ≠ j.1 := fun h => by omega
    simp [hi, hj, this]
  · have : (i.1 - m = j.1 - m) ↔ (i.1 = j.1) := ⟨fun h => by omega, fun h => by rw [h]⟩
    simp [hi, hj, this]

private lemma blockDiag_map {R S F : Type*} [Zero R] [Zero S] [FunLike F R S] [ZeroHomClass F R S]
    (φ : F) {m n : ℕ} (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R) :
    (blockDiag a b).map φ = blockDiag (a.map φ) (b.map φ) := by
  ext i j
  simp only [Matrix.map_apply, blockDiag]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp [hi, hj]

private lemma unitary_blockDiag {R : Type u} [Semiring R] [StarRing R] {m n : ℕ}
    (u : UnitaryMat R m) (v : UnitaryMat R n) :
    star (blockDiag u.1 v.1) * blockDiag u.1 v.1 = 1 ∧
      blockDiag u.1 v.1 * star (blockDiag u.1 v.1) = 1 := by
  simp [blockDiag_star, blockDiag_mul, u.2.1, u.2.2, v.2.1, v.2.2, blockDiag_one]

private lemma stabilizeMat_eq_blockDiag {R : Type u} [Semiring R] {m k : ℕ}
    (u : Matrix (Fin m) (Fin m) R) :
    (stabilizeMat u : Matrix (Fin (m + k)) (Fin (m + k)) R) =
      blockDiag u (1 : Matrix (Fin k) (Fin k) R) := by
  ext i j
  simp only [stabilizeMat, blockDiag, Matrix.one_apply, Fin.ext_iff]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp [hi, hj]
  · simp [hi, hj]
  · have : i.1 ≠ j.1 := fun h => by omega
    simp [hi, hj, this]
  · have : (i.1 = j.1) ↔ (i.1 - m = j.1 - m) := ⟨fun h => by rw [h], fun h => by omega⟩
    simp [hi, hj, this]

private lemma stabilizeMat_mul {R : Type u} [Semiring R] {m n : ℕ} (h : m ≤ n)
    (u v : Matrix (Fin m) (Fin m) R) :
    (stabilizeMat (u * v) : Matrix (Fin n) (Fin n) R) = stabilizeMat u * stabilizeMat v := by
  ext i j
  simp only [stabilizeMat, Matrix.mul_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp only [hi, hj, ↓reduceDIte]
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨fun k : Fin m => (⟨k.1, lt_of_lt_of_le k.2 h⟩ : Fin n), fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩))]
    · rw [Finset.sum_map]; refine Finset.sum_congr rfl fun k _ => ?_
      change (if hk : k.1 < m then u ⟨i.1, hi⟩ ⟨k.1, hk⟩ else _) * (if hk : k.1 < m then v ⟨k.1, hk⟩ ⟨j.1, hj⟩ else _) = _
      simp [k.2]
    · intro k _ hk; simp [show ¬ k.1 < m from fun hlt => hk (Finset.mem_map.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, rfl⟩)]
  · simp only [hi, hj, ↓reduceDIte]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hk : k.1 < m
    · have hkj : k ≠ j := fun h => hj (h ▸ hk)
      simp [hk]
    · simp [hk]
  · simp only [hi, hj, ↓reduceDIte, show i ≠ j from fun h => hi (h ▸ hj), ite_false]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases hki : i = k
    · subst hki; simp [hi, show i ≠ j from fun e => hi (e ▸ hj)]
    · simp [hki]
  · simp only [hi, hj, ↓reduceDIte]
    symm
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij]
    · intro k _ hki; simp [Ne.symm hki]

private lemma stabilizeMat_star {R : Type u} [Semiring R] [StarRing R] {m n : ℕ}
    (u : Matrix (Fin m) (Fin m) R) :
    star (stabilizeMat u : Matrix (Fin n) (Fin n) R) = stabilizeMat (star u) := by
  ext i j
  simp only [Matrix.star_apply, stabilizeMat]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp [hi, hj]
  · have : j ≠ i := fun h => hj (h ▸ hi)
    simp [hi, hj, this]
  · have : i ≠ j := fun h => hi (h ▸ hj)
    simp [hi, hj, this]
  · by_cases hij : j = i
    · subst hij; simp [hi]
    · simp [hi, hj, hij, Ne.symm hij]

private lemma stabilizeMat_one {R : Type u} [Semiring R] (m n : ℕ) :
    (stabilizeMat (1 : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  simp only [stabilizeMat, Matrix.one_apply, Fin.ext_iff]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp [hi, hj]
  · have : i.1 ≠ j.1 := fun h => by omega
    simp [hi, hj, this]
  · have : i.1 ≠ j.1 := fun h => by omega
    simp [hi, this]
  · simp [hi]

private lemma stabilizeMat_trans {R : Type u} [Semiring R] {l m n : ℕ} (h₁ : l ≤ m)
    (u : Matrix (Fin l) (Fin l) R) :
    (stabilizeMat (stabilizeMat u : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R) =
      stabilizeMat u := by
  ext i j
  simp only [stabilizeMat]
  by_cases hi : i.1 < l
  · have him : i.1 < m := lt_of_lt_of_le hi h₁
    by_cases hj : j.1 < l
    · simp [hi, him, hj, lt_of_lt_of_le hj h₁]
    · by_cases hjm : j.1 < m <;> simp [hi, him, hj, hjm]
  · by_cases him : i.1 < m
    · by_cases hjm : j.1 < m
      · simp [hi, him, hjm, Fin.ext_iff]
      · have hij : i ≠ j := fun h => hjm (h ▸ him)
        simp [hi, him, hjm, hij]
    · simp [hi, him]

private lemma stabilizeMat_self {R : Type u} [Semiring R] {n : ℕ}
    (u : Matrix (Fin n) (Fin n) R) :
    (stabilizeMat u : Matrix (Fin n) (Fin n) R) = u := by
  ext i j; simp [stabilizeMat, i.2, j.2]

private def stabilizeU {R : Type u} [Semiring R] [StarRing R] {m n : ℕ} (h : m ≤ n)
    (u : UnitaryMat R m) : UnitaryMat R n :=
  ⟨stabilizeMat u.1,
    by rw [stabilizeMat_star, ← stabilizeMat_mul h, u.2.1, stabilizeMat_one],
    by rw [stabilizeMat_star, ← stabilizeMat_mul h, u.2.2, stabilizeMat_one]⟩

private lemma continuous_stabilizeU {R : Type u} [TopologicalSpace R] [Semiring R] [StarRing R]
    {m n : ℕ} (h : m ≤ n) : Continuous (stabilizeU (R := R) h) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    simp only [stabilizeMat]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · simp only [dif_pos hi, dif_pos hj]
        exact (continuous_apply (⟨j.1, hj⟩ : Fin m)).comp
          ((continuous_apply (⟨i.1, hi⟩ : Fin m)).comp continuous_subtype_val)
      · simp only [dif_pos hi, dif_neg hj]; exact continuous_const
    · simp only [dif_neg hi]; exact continuous_const) _

private lemma k1Equiv_iff {R : Type u} [TopologicalSpace R] [Semiring R] [StarRing R]
    (x y : UnitarySigma R) :
    K1Equiv x y ↔ ∃ (N : ℕ) (hx : x.1 ≤ N) (hy : y.1 ≤ N),
      Joined (stabilizeU hx x.2) (stabilizeU hy y.2) := by
  constructor
  · rintro ⟨N, hx, hy, ux, uy, hux, huy, hj⟩
    have h1 : ux = stabilizeU hx x.2 := Subtype.ext hux
    have h2 : uy = stabilizeU hy y.2 := Subtype.ext huy
    exact ⟨N, hx, hy, h1 ▸ h2 ▸ hj⟩
  · rintro ⟨N, hx, hy, hj⟩
    exact ⟨N, hx, hy, stabilizeU hx x.2, stabilizeU hy y.2, rfl, rfl, hj⟩

private def k1Setoid (R : Type u) [TopologicalSpace R] [Semiring R] [StarRing R] :
    Setoid (UnitarySigma R) where
  r := K1Equiv
  iseqv :=
    ⟨fun x => ⟨x.1, le_rfl, le_rfl, stabilizeU le_rfl x.2, stabilizeU le_rfl x.2, rfl, rfl, Joined.refl _⟩,
     fun {x y} h => by
       obtain ⟨N, hx, hy, hj⟩ := (k1Equiv_iff x y).mp h
       exact (k1Equiv_iff y x).mpr ⟨N, hy, hx, hj.symm⟩,
     fun {x y z} h1 h2 => by
       obtain ⟨N₁, hx₁, hy₁, hj₁⟩ := (k1Equiv_iff x y).mp h1
       obtain ⟨N₂, hy₂, hz₂, hj₂⟩ := (k1Equiv_iff y z).mp h2
       let N := max N₁ N₂
       have hN₁ : N₁ ≤ N := le_max_left _ _
       have hN₂ : N₂ ≤ N := le_max_right _ _
       refine (k1Equiv_iff x z).mpr ⟨N, hx₁.trans hN₁, hz₂.trans hN₂, ?_⟩
       have j1 : Joined (stabilizeU hN₁ (stabilizeU hx₁ x.2)) (stabilizeU hN₁ (stabilizeU hy₁ y.2)) :=
         hj₁.map (continuous_stabilizeU hN₁)
       have j2 : Joined (stabilizeU hN₂ (stabilizeU hy₂ y.2)) (stabilizeU hN₂ (stabilizeU hz₂ z.2)) :=
         hj₂.map (continuous_stabilizeU hN₂)
       have ex : stabilizeU hN₁ (stabilizeU hx₁ x.2) = stabilizeU (hx₁.trans hN₁) x.2 :=
         Subtype.ext (stabilizeMat_trans hx₁ x.2.1)
       have ey1 : stabilizeU hN₁ (stabilizeU hy₁ y.2) = stabilizeU (hy₁.trans hN₁) y.2 :=
         Subtype.ext (stabilizeMat_trans hy₁ y.2.1)
       have ey2 : stabilizeU hN₂ (stabilizeU hy₂ y.2) = stabilizeU (hy₁.trans hN₁) y.2 :=
         Subtype.ext (stabilizeMat_trans hy₂ y.2.1)
       have ez : stabilizeU hN₂ (stabilizeU hz₂ z.2) = stabilizeU (hz₂.trans hN₂) z.2 :=
         Subtype.ext (stabilizeMat_trans hz₂ z.2.1)
       have j1' : Joined (stabilizeU (hx₁.trans hN₁) x.2) (stabilizeU (hy₁.trans hN₁) y.2) := by
         rwa [ex, ey1] at j1
       have j2' : Joined (stabilizeU (hy₁.trans hN₁) y.2) (stabilizeU (hz₂.trans hN₂) z.2) := by
         have ey2' : stabilizeU hN₂ (stabilizeU hy₂ y.2) = stabilizeU (hy₂.trans hN₂) y.2 :=
           Subtype.ext (stabilizeMat_trans hy₂ y.2.1)
         rwa [ey2', ez] at j2
       exact j1'.trans j2'
   ⟩

private def fromB2 {R : Type*} {M : ℕ} (a b c d : Matrix (Fin M) (Fin M) R) : Matrix (Fin (M + M)) (Fin (M + M)) R :=
  fun i j => if hi : i.1 < M then if hj : j.1 < M then a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else b ⟨i.1, hi⟩ ⟨j.1 - M, by omega⟩
    else if hj : j.1 < M then c ⟨i.1 - M, by omega⟩ ⟨j.1, hj⟩ else d ⟨i.1 - M, by omega⟩ ⟨j.1 - M, by omega⟩
private lemma fromB2_mul {R : Type*} [Semiring R] {M : ℕ} (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Matrix (Fin M) (Fin M) R) :
    fromB2 a₁ b₁ c₁ d₁ * fromB2 a₂ b₂ c₂ d₂ = fromB2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  have hnotM : ∀ k : Fin M, ¬ M + k.1 < M := fun _ => by omega
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  by_cases hi : i.1 < M <;> by_cases hj : j.1 < M <;>
    simp only [fromB2, hi, hj, ↓reduceDIte, Fin.val_castAdd, Fin.isLt, Fin.val_natAdd, hnotM, add_tsub_cancel_left, Fin.eta, Matrix.add_apply, Matrix.mul_apply]
private lemma fromB2_star {R : Type*} [Star R] {M : ℕ} (a b c d : Matrix (Fin M) (Fin M) R) :
    star (fromB2 a b c d) = fromB2 (star a) (star c) (star b) (star d) := by
  ext i j; simp only [Matrix.star_apply, fromB2]; by_cases hi : i.1 < M <;> by_cases hj : j.1 < M <;> simp only [hi, hj, ↓reduceDIte]
private lemma fromB2_diag {R : Type*} [Zero R] {M : ℕ} (a d : Matrix (Fin M) (Fin M) R) : fromB2 a 0 0 d = OMA.S_mo_98078.blockDiag a d := rfl
private noncomputable def blockRot (R : Type u) [NormedRing R] [StarRing R] [NormedAlgebra ℂ R]
    [StarModule ℂ R] (n : ℕ) (θ : ℝ) : UnitaryMat R (n + n) :=
  let c : Matrix (Fin n) (Fin n) R := ((Real.cos θ : ℝ) : ℂ) • 1
  let sn : Matrix (Fin n) (Fin n) R := ((Real.sin θ : ℝ) : ℂ) • 1
  ⟨fromB2 c (-sn) sn c, by
    have hcs : c * c + sn * sn = 1 := by
      simp only [c, sn, smul_mul_smul_comm, mul_one, ← add_smul]
      have h1 : (((Real.cos θ : ℝ) : ℂ) * Real.cos θ + ((Real.sin θ : ℝ) : ℂ) * Real.sin θ) = 1 := by
        exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq θ, sq (Real.cos θ), sq (Real.sin θ)] :
          Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
      rw [h1, one_smul]
    have hcs' : sn * sn + c * c = 1 := (add_comm _ _).trans hcs
    have hcomm : c * sn = sn * c := by
      simp only [c, sn, smul_mul_smul_comm, mul_one, mul_comm]
    have hsc : star c = c := by
      simp only [c, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    have hss : star sn = sn := by
      simp only [sn, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    constructor
    · rw [fromB2_star, fromB2_mul, star_neg, hsc, hss]
      simp only [mul_neg, neg_mul, neg_neg, hcs, hcs', hcomm, neg_add_cancel]
      rw [fromB2_diag, blockDiag_one]
    · rw [fromB2_star, fromB2_mul, star_neg, hsc, hss]
      simp only [mul_neg, neg_mul, neg_neg, hcs, hcs', hcomm, add_neg_cancel]
      rw [fromB2_diag, blockDiag_one]⟩

private lemma continuous_blockRot (R : Type u) [NormedRing R] [StarRing R] [NormedAlgebra ℂ R]
    [StarModule ℂ R] (n : ℕ) : Continuous (blockRot R n) := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have hc : Continuous (fun θ : ℝ => (((Real.cos θ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) R))) :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).smul continuous_const
  have hs : Continuous (fun θ : ℝ => (((Real.sin θ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) R))) :=
    (Complex.continuous_ofReal.comp Real.continuous_sin).smul continuous_const
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n <;> simp only [fromB2, hi, hj, ↓reduceDIte]
  · exact (continuous_apply _).comp ((continuous_apply _).comp hc)
  · exact (continuous_apply _).comp ((continuous_apply _).comp hs.neg)
  · exact (continuous_apply _).comp ((continuous_apply _).comp hs)
  · exact (continuous_apply _).comp ((continuous_apply _).comp hc)

private lemma blockRot_zero (R : Type u) [NormedRing R] [StarRing R] [NormedAlgebra ℂ R]
    [StarModule ℂ R] (n : ℕ) : (blockRot R n 0).1 = 1 := by
  simp only [blockRot, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero,
    one_smul, zero_smul, neg_zero, fromB2_diag, blockDiag_one]

private lemma blockRot_pi_div_two_conj {R : Type u} [NormedRing R] [StarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] {n : ℕ} (a b : Matrix (Fin n) (Fin n) R) :
    (blockRot R n (Real.pi / 2)).1 * blockDiag a b * star (blockRot R n (Real.pi / 2)).1 =
      blockDiag b a := by
  have hr : (blockRot R n (Real.pi / 2)).1 = fromB2 0 (-1) 1 0 := by
    simp only [blockRot, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero,
      Complex.ofReal_one, zero_smul, one_smul]
  rw [hr, ← fromB2_diag a b, ← fromB2_diag b a, fromB2_star, fromB2_mul, fromB2_mul]
  simp

private lemma whitehead_path {R : Type u} [NormedRing R] [StarRing R] [NormedAlgebra ℂ R]
    [StarModule ℂ R] [ContinuousStar R] {n : ℕ} (u : UnitaryMat R n) :
    ∃ γ : C(unitInterval, UnitaryMat R (n + n)),
      γ 0 = ⟨1, by simp⟩ ∧
      γ 1 = ⟨blockDiag u.1 (star u.1), unitary_blockDiag u (unitaryStar u)⟩ ∧
      ∀ t, (γ t).1 = blockDiag u.1 1 * (blockRot R n (t.1 * (Real.pi / 2))).1 *
        blockDiag (star u.1) 1 * star (blockRot R n (t.1 * (Real.pi / 2))).1 := by
  let hu1 : UnitaryMat R (n + n) := ⟨blockDiag u.1 1, unitary_blockDiag u ⟨1, by simp⟩⟩
  let hu2 : UnitaryMat R (n + n) :=
    ⟨blockDiag (star u.1) 1, unitary_blockDiag (unitaryStar u) ⟨1, by simp⟩⟩
  have hmulU : ∀ a b : UnitaryMat R (n + n), UnitaryMat R (n + n) := fun a b =>
    ⟨a.1 * b.1,
      by rw [star_mul, mul_assoc, ← mul_assoc (star a.1), a.2.1, one_mul, b.2.1],
      by rw [star_mul, mul_assoc, ← mul_assoc b.1, b.2.2, one_mul, a.2.2]⟩
  have hmulP : ∀ {a b : Matrix (Fin (n + n)) (Fin (n + n)) R},
      (star a * a = 1 ∧ a * star a = 1) → (star b * b = 1 ∧ b * star b = 1) →
      star (a * b) * (a * b) = 1 ∧ (a * b) * star (a * b) = 1 := fun {a b} ha hb =>
    ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star a), ha.1, one_mul, hb.1],
     by rw [star_mul, mul_assoc, ← mul_assoc b, hb.2, one_mul, ha.2]⟩
  let f : unitInterval → UnitaryMat R (n + n) := fun t =>
    let r := blockRot R n (t.1 * (Real.pi / 2))
    ⟨hu1.1 * r.1 * hu2.1 * star r.1,
      hmulP (hmulP (hmulP hu1.2 r.2) hu2.2) ⟨by simpa using r.2.2, by simpa using r.2.1⟩⟩
  have hr1 : Continuous (fun t : unitInterval => (blockRot R n (t.1 * (Real.pi / 2))).1) :=
    continuous_subtype_val.comp ((continuous_blockRot R n).comp (continuous_subtype_val.mul continuous_const))
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (((continuous_const.mul hr1).mul continuous_const).mul (continuous_star.comp hr1)) _
  refine ⟨⟨f, hf_cont⟩, ?_, ?_, fun _ => rfl⟩
  · apply Subtype.ext
    change hu1.1 * (blockRot R n (0 * (Real.pi / 2))).1 * hu2.1 * star (blockRot R n (0 * (Real.pi / 2))).1 = 1
    simp [zero_mul, blockRot_zero, hu1, hu2, blockDiag_mul, u.2.2, blockDiag_one]
  · apply Subtype.ext
    change hu1.1 * (blockRot R n (1 * (Real.pi / 2))).1 * hu2.1 *
      star (blockRot R n (1 * (Real.pi / 2))).1 = blockDiag u.1 (star u.1)
    rw [one_mul]
    calc hu1.1 * (blockRot R n (Real.pi / 2)).1 * hu2.1 * star (blockRot R n (Real.pi / 2)).1
        = hu1.1 * ((blockRot R n (Real.pi / 2)).1 * blockDiag (star u.1) 1 *
            star (blockRot R n (Real.pi / 2)).1) := by simp only [hu2, mul_assoc]
      _ = blockDiag u.1 (star u.1) := by
          rw [blockRot_pi_div_two_conj]; simp [hu1, blockDiag_mul]

private lemma joined_blockDiag_mul {R : Type u} [NormedRing R] [StarRing R] [NormedAlgebra ℂ R]
    [StarModule ℂ R] [ContinuousStar R] {n : ℕ} (u v : UnitaryMat R n) :
    Joined (⟨blockDiag u.1 v.1, unitary_blockDiag u v⟩ : UnitaryMat R (n + n))
      ⟨blockDiag (u.1 * v.1) 1, unitary_blockDiag
        ⟨u.1 * v.1,
          by rw [star_mul, mul_assoc, ← mul_assoc (star u.1), u.2.1, one_mul, v.2.1],
          by rw [star_mul, mul_assoc, ← mul_assoc v.1, v.2.2, one_mul, u.2.2]⟩
        ⟨1, by simp⟩⟩ := by
  let f : unitInterval → UnitaryMat R (n + n) := fun t =>
    let r := blockRot R n (t.1 * (Real.pi / 2))
    ⟨blockDiag u.1 1 * (r.1 * blockDiag 1 v.1 * star r.1), by
      have hu1 := unitary_blockDiag u (⟨1, by simp⟩ : UnitaryMat R n)
      have hv1 := unitary_blockDiag (⟨1, by simp⟩ : UnitaryMat R n) v
      have hrv : star (r.1 * blockDiag 1 v.1 * star r.1) * (r.1 * blockDiag 1 v.1 * star r.1) = 1 ∧
          (r.1 * blockDiag 1 v.1 * star r.1) * star (r.1 * blockDiag 1 v.1 * star r.1) = 1 := by
        simp only [star_mul, star_star, mul_assoc]
        constructor
        · rw [← mul_assoc (star r.1) r.1, r.2.1, one_mul,
            ← mul_assoc (star (blockDiag 1 v.1)), hv1.1, one_mul, r.2.2]
        · rw [← mul_assoc (star r.1) r.1, r.2.1, one_mul,
            ← mul_assoc (blockDiag 1 v.1), hv1.2, one_mul, r.2.2]
      exact ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star (blockDiag u.1 1)), hu1.1,
                  one_mul, hrv.1],
             by rw [star_mul, mul_assoc, ← mul_assoc (r.1 * _ * _), hrv.2, one_mul, hu1.2]⟩⟩
  have hr_cont : Continuous (fun t : unitInterval => (blockRot R n (t.1 * (Real.pi / 2))).1) :=
    continuous_subtype_val.comp
      ((continuous_blockRot R n).comp (continuous_subtype_val.mul continuous_const))
  refine ⟨{
    toFun := f
    continuous_toFun := Continuous.subtype_mk
      (continuous_const.mul ((hr_cont.mul continuous_const).mul (continuous_star.comp hr_cont))) _
    source' := Subtype.ext (by
      simp [f, blockRot_zero, blockDiag_mul])
    target' := Subtype.ext (by
      simp [f, blockRot_pi_div_two_conj, blockDiag_mul]) }⟩

private lemma k1Equiv_blockDiag_eq_mul {R : Type u} [NormedRing R] [StarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] [ContinuousStar R] (x y : UnitarySigma R) :
    let N := x.1 + y.1
    let ux := stabilizeU (Nat.le_add_right x.1 y.1) x.2
    let uy := stabilizeU (Nat.le_add_left y.1 x.1) y.2
    let uxy : UnitaryMat R N := ⟨ux.1 * uy.1,
      by rw [star_mul, mul_assoc, ← mul_assoc (star ux.1), ux.2.1, one_mul, uy.2.1],
      by rw [star_mul, mul_assoc, ← mul_assoc uy.1, uy.2.2, one_mul, ux.2.2]⟩
    K1Equiv ⟨x.1 + y.1, ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩⟩ ⟨N, uxy⟩ := by
  intro N ux uy uxy
  let e : Fin N ≃ Fin N :=
    { toFun := fun i => if hi : i.1 < x.1 then ⟨y.1 + i.1, by change y.1 + i.1 < x.1 + y.1; omega⟩
        else ⟨i.1 - x.1, by have h2 : i.1 < x.1 + y.1 := i.2; change i.1 - x.1 < x.1 + y.1; omega⟩
      invFun := fun j => if hj : j.1 < y.1 then ⟨x.1 + j.1, by change x.1 + j.1 < x.1 + y.1; omega⟩
        else ⟨j.1 - y.1, by have h2 : j.1 < x.1 + y.1 := j.2; change j.1 - y.1 < x.1 + y.1; omega⟩
      left_inv := fun i => by
        have h2 : i.1 < x.1 + y.1 := i.2
        by_cases hi : i.1 < x.1
        · apply Fin.ext; simp only [hi, ↓reduceDIte]
          have hn : ¬ y.1 + i.1 < y.1 := by omega
          simp only [hn, ↓reduceDIte]; omega
        · apply Fin.ext; simp only [hi, ↓reduceDIte]
          have hp : i.1 - x.1 < y.1 := by omega
          simp only [hp, ↓reduceDIte]; omega
      right_inv := fun j => by
        have h2 : j.1 < x.1 + y.1 := j.2
        by_cases hj : j.1 < y.1
        · apply Fin.ext; simp only [hj, ↓reduceDIte]
          have hn : ¬ x.1 + j.1 < x.1 := by omega
          simp only [hn, ↓reduceDIte]; omega
        · apply Fin.ext; simp only [hj, ↓reduceDIte]
          have hp : j.1 - y.1 < x.1 := by omega
          simp only [hp, ↓reduceDIte]; omega }
  let P : UnitaryMat ℂ N :=
    ⟨fun i j => if e i = j then 1 else 0, by
      constructor <;> ext i j
      · change ∑ k : Fin N, star (if e k = i then (1 : ℂ) else 0) * (if e k = j then 1 else 0) = if i = j then 1 else 0
        rw [Finset.sum_eq_single_of_mem (e.symm i) (Finset.mem_univ _)]
        · simp
        · intro k _ hk; simp [show e k ≠ i from fun h => hk (by rw [← h, e.symm_apply_apply])]
      · change ∑ k : Fin N, (if e i = k then (1 : ℂ) else 0) * star (if e j = k then 1 else 0) = if i = j then 1 else 0
        rw [Finset.sum_eq_single_of_mem (e i) (Finset.mem_univ _)]
        · by_cases hij : i = j
          · subst hij; simp
          · rw [if_pos rfl, if_neg (show e j ≠ e i from fun h => hij (e.injective h.symm)), if_neg hij, star_zero, mul_zero]
        · intro k _ hk; simp [Ne.symm hk]⟩
  obtain ⟨γ⟩ := joined_one_unitary_complex N P
  let η : ℂ →⋆ₐ[ℂ] R := scalarStarHom R
  have hη : Continuous (fun c : ℂ => η c) := continuous_algebraMap ℂ R
  let pR : unitInterval → UnitaryMat R N := fun t => (unitarySigmaMap η ⟨N, γ t⟩).2
  have hpR_cont : Continuous (fun t => (pR t).1) :=
    (continuous_map_matrix hη N).comp (continuous_subtype_val.comp γ.continuous)
  have hconj : (pR 1).1 * uy.1 * star (pR 1).1 = blockDiag (1 : Matrix (Fin x.1) (Fin x.1) R) y.2.1 := by
    have hp1 : (pR 1).1 = fun i j => if e i = j then (1 : R) else 0 := by
      change (γ 1).1.map η = _; rw [γ.target]; ext i j; change η (if e i = j then 1 else 0) = _; by_cases h : e i = j <;> simp [h]
    ext i j
    have hval : ((pR 1).1 * uy.1 * star (pR 1).1) i j = uy.1 (e i) (e j) := by
      have hm : ((pR 1).1 * uy.1) i (e j) = uy.1 (e i) (e j) := by rw [Matrix.mul_apply, hp1]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem (e j) (Finset.mem_univ _)]
      · have hs : (star (pR 1).1) (e j) j = 1 := by change star ((pR 1).1 j (e j)) = 1; rw [hp1]; simp
        rw [hm, hs, mul_one]
      · intro k _ hk; have hs : (star (pR 1).1) k j = 0 := by change star ((pR 1).1 j k) = 0; simp [hp1, Ne.symm hk]
        rw [hs, mul_zero]
    rw [hval]; have hi2 : i.1 < x.1 + y.1 := i.2; have hj2 : j.1 < x.1 + y.1 := j.2
    simp only [uy, stabilizeU, stabilizeMat, blockDiag, Matrix.one_apply, Fin.ext_iff]
    by_cases hi : i.1 < x.1 <;> by_cases hj : j.1 < x.1
    · have hei : (e i).1 = y.1 + i.1 := by simp [e, hi]
      have hej : (e j).1 = y.1 + j.1 := by simp [e, hj]
      simp only [hi, hj, ↓reduceDIte, hei, hej, show ¬ y.1 + i.1 < y.1 by omega]
      by_cases hij : i.1 = j.1 <;> [simp [hij]; simp [hij]]
    · have hei : (e i).1 = y.1 + i.1 := by simp [e, hi]
      have hej : (e j).1 = j.1 - x.1 := by simp [e, hj]
      simp [hi, hj, hei, hej, show ¬ y.1 + i.1 < y.1 by omega, show y.1 + i.1 ≠ j.1 - x.1 by omega]
    · have hei : (e i).1 = i.1 - x.1 := by simp [e, hi]
      have hej : (e j).1 = y.1 + j.1 := by simp [e, hj]
      simp [hi, hj, hei, hej, show i.1 - x.1 < y.1 by omega, show ¬ y.1 + j.1 < y.1 by omega]
    · have hei : (e i).1 = i.1 - x.1 := by simp [e, hi]
      have hej : (e j).1 = j.1 - x.1 := by simp [e, hj]
      have h1 : i.1 - x.1 < y.1 := by omega
      have h2 : j.1 - x.1 < y.1 := by omega
      have hfi : (⟨(e i).1, hei ▸ h1⟩ : Fin y.1) = ⟨i.1 - x.1, h1⟩ := Fin.ext hei
      have hfj : (⟨(e j).1, hej ▸ h2⟩ : Fin y.1) = ⟨j.1 - x.1, h2⟩ := Fin.ext hej
      simp [hi, hj, hfi, hfj, show (e i).1 < y.1 from hei ▸ h1, show (e j).1 < y.1 from hej ▸ h2]
  have hj : Joined uxy ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩ := ⟨{
    toFun := fun t => ⟨ux.1 * ((pR t).1 * uy.1 * star (pR t).1), by
      have hp := (pR t).2
      have hc : star ((pR t).1 * uy.1 * star (pR t).1) * ((pR t).1 * uy.1 * star (pR t).1) = 1 ∧
          ((pR t).1 * uy.1 * star (pR t).1) * star ((pR t).1 * uy.1 * star (pR t).1) = 1 := by
        constructor <;> simp only [star_mul, star_star, mul_assoc]
        · rw [← mul_assoc (star (pR t).1), hp.1, one_mul, ← mul_assoc (star uy.1), uy.2.1,
            one_mul, hp.2]
        · rw [← mul_assoc (star (pR t).1), hp.1, one_mul, ← mul_assoc uy.1, uy.2.2,
            one_mul, hp.2]
      exact ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star ux.1), ux.2.1, one_mul, hc.1],
             by rw [star_mul, mul_assoc, ← mul_assoc ((pR t).1 * _ * _), hc.2, one_mul, ux.2.2]⟩⟩
    continuous_toFun := Continuous.subtype_mk
      (continuous_const.mul ((hpR_cont.mul continuous_const).mul (continuous_star.comp hpR_cont)))
      (fun t => by
        change star (ux.1 * ((pR t).1 * uy.1 * star (pR t).1)) *
            (ux.1 * ((pR t).1 * uy.1 * star (pR t).1)) = 1 ∧
          (ux.1 * ((pR t).1 * uy.1 * star (pR t).1)) *
            star (ux.1 * ((pR t).1 * uy.1 * star (pR t).1)) = 1
        have hp := (pR t).2
        have hc1 : star ((pR t).1 * uy.1 * star (pR t).1) * ((pR t).1 * uy.1 * star (pR t).1) = 1 := by
          simp only [star_mul, star_star, mul_assoc]
          rw [← mul_assoc (star (pR t).1), hp.1, one_mul, ← mul_assoc (star uy.1), uy.2.1, one_mul, hp.2]
        have hc2 : ((pR t).1 * uy.1 * star (pR t).1) * star ((pR t).1 * uy.1 * star (pR t).1) = 1 := by
          simp only [star_mul, star_star, mul_assoc]
          rw [← mul_assoc (star (pR t).1), hp.1, one_mul, ← mul_assoc uy.1, uy.2.2, one_mul, hp.2]
        exact ⟨by rw [star_mul, mul_assoc, ← mul_assoc (star ux.1), ux.2.1, one_mul, hc1],
               by rw [star_mul, mul_assoc, ← mul_assoc ((pR t).1 * uy.1 * star (pR t).1), hc2, one_mul, ux.2.2]⟩)
    source' := Subtype.ext (by
      have hp0 : (pR 0).1 = 1 := by
        change (γ 0).1.map η = 1; rw [γ.source]; exact Matrix.map_one η (map_zero η) (map_one η)
      simp [uxy, hp0])
    target' := Subtype.ext (by
      have hux : ux.1 = blockDiag x.2.1 (1 : Matrix (Fin y.1) (Fin y.1) R) :=
        stabilizeMat_eq_blockDiag x.2.1
      change ux.1 * ((pR 1).1 * uy.1 * star (pR 1).1) = blockDiag x.2.1 y.2.1
      rw [hconj, hux, blockDiag_mul, mul_one, one_mul]) }⟩
  refine (k1Equiv_iff _ _).mpr ⟨N, le_rfl, le_rfl, ?_⟩
  simpa [stabilizeU, stabilizeMat_self] using hj.symm

private abbrev k1Quot (R : Type u) [TopologicalSpace R] [Semiring R] [StarRing R] : Type u :=
  Quotient (k1Setoid R)

private def k1MulU {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (u v : UnitaryMat R n) : UnitaryMat R n :=
  ⟨u.1 * v.1,
    by rw [star_mul, mul_assoc, ← mul_assoc (star u.1), u.2.1, one_mul, v.2.1],
    by rw [star_mul, mul_assoc, ← mul_assoc v.1, v.2.2, one_mul, u.2.2]⟩

noncomputable local instance instAddCommGroupK1Quot (R : Type u) [NormedRing R] [StarRing R]
    [NormedAlgebra ℂ R] [StarModule ℂ R] [ContinuousStar R] : AddCommGroup (k1Quot R) := by
  let addFn : UnitarySigma R → UnitarySigma R → k1Quot R := fun x y =>
    Quotient.mk (k1Setoid R) ⟨max x.1 y.1,
      k1MulU (stabilizeU (le_max_left _ _) x.2) (stabilizeU (le_max_right _ _) y.2)⟩
  have hmul_joined : ∀ {N : ℕ} {a₁ a₂ b₁ b₂ : UnitaryMat R N},
      Joined a₁ a₂ → Joined b₁ b₂ → Joined (k1MulU a₁ b₁) (k1MulU a₂ b₂) := by
    rintro N a₁ a₂ b₁ b₂ ⟨γ₁⟩ ⟨γ₂⟩
    exact ⟨{
      toFun := fun t => k1MulU (γ₁.toContinuousMap t) (γ₂.toContinuousMap t)
      continuous_toFun := Continuous.subtype_mk
        ((continuous_subtype_val.comp γ₁.continuous).mul
          (continuous_subtype_val.comp γ₂.continuous)) _
      source' := Subtype.ext (by simp [k1MulU])
      target' := Subtype.ext (by simp [k1MulU]) }⟩
  have hadd_wd : ∀ (a₁ b₁ a₂ b₂ : UnitarySigma R),
      K1Equiv a₁ a₂ → K1Equiv b₁ b₂ → addFn a₁ b₁ = addFn a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ ha hb
    obtain ⟨N₁, ha₁, ha₂, hja⟩ := (k1Equiv_iff _ _).mp ha
    obtain ⟨N₂, hb₁, hb₂, hjb⟩ := (k1Equiv_iff _ _).mp hb
    let N := max (max a₁.1 b₁.1) (max (max a₂.1 b₂.1) (max N₁ N₂))
    apply Quotient.sound
    refine (k1Equiv_iff _ _).mpr ⟨N, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    have hN₁ : N₁ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hN₂ : N₂ ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have ja := hja.map (continuous_stabilizeU hN₁)
    have jb := hjb.map (continuous_stabilizeU hN₂)
    have jm := hmul_joined ja jb
    have eq1 : stabilizeU (le_max_left _ _)
        (k1MulU (stabilizeU (le_max_left a₁.1 b₁.1) a₁.2)
          (stabilizeU (le_max_right a₁.1 b₁.1) b₁.2)) =
        k1MulU (stabilizeU hN₁ (stabilizeU ha₁ a₁.2))
          (stabilizeU hN₂ (stabilizeU hb₁ b₁.2)) :=
      Subtype.ext (by
        simp only [stabilizeU, k1MulU]
        rw [stabilizeMat_mul (le_max_left _ _),
          stabilizeMat_trans (le_max_left a₁.1 b₁.1),
          stabilizeMat_trans (le_max_right a₁.1 b₁.1),
          stabilizeMat_trans ha₁, stabilizeMat_trans hb₁])
    have eq2 : stabilizeU ((le_max_left _ _).trans (le_max_right _ _))
        (k1MulU (stabilizeU (le_max_left a₂.1 b₂.1) a₂.2)
          (stabilizeU (le_max_right a₂.1 b₂.1) b₂.2)) =
        k1MulU (stabilizeU hN₁ (stabilizeU ha₂ a₂.2))
          (stabilizeU hN₂ (stabilizeU hb₂ b₂.2)) :=
      Subtype.ext (by
        simp only [stabilizeU, k1MulU]
        rw [stabilizeMat_mul ((le_max_left _ _).trans (le_max_right _ _)),
          stabilizeMat_trans (le_max_left a₂.1 b₂.1),
          stabilizeMat_trans (le_max_right a₂.1 b₂.1),
          stabilizeMat_trans ha₂, stabilizeMat_trans hb₂])
    rw [eq1, eq2]; exact jm
  let addQ : k1Quot R → k1Quot R → k1Quot R := Quotient.lift₂ addFn hadd_wd
  let zeroQ : k1Quot R := Quotient.mk (k1Setoid R) ⟨0, ⟨1, by simp⟩⟩
  let negQ : k1Quot R → k1Quot R := Quotient.lift
    (fun x => Quotient.mk (k1Setoid R) ⟨x.1, unitaryStar x.2⟩)
    (fun x y h => by
      obtain ⟨N, hx, hy, ⟨γ⟩⟩ := (k1Equiv_iff _ _).mp h
      apply Quotient.sound
      refine (k1Equiv_iff _ _).mpr ⟨N, hx, hy, ⟨{
        toFun := fun t => unitaryStar (γ t)
        continuous_toFun := Continuous.subtype_mk
          (continuous_star.comp (continuous_subtype_val.comp γ.continuous)) _
        source' := Subtype.ext (by change star (γ 0).1 = _; rw [γ.source]; exact stabilizeMat_star x.2.1)
        target' := Subtype.ext (by change star (γ 1).1 = _; rw [γ.target]; exact stabilizeMat_star y.2.1) }⟩⟩)
  have hcomm : ∀ a b : k1Quot R, addQ a b = addQ b a :=
    Quotient.ind₂ fun x y => Quotient.sound <| by
      let m := max x.1 y.1
      let ux := stabilizeU (le_max_left x.1 y.1) x.2
      let uy := stabilizeU (le_max_right x.1 y.1) y.2
      refine (k1Equiv_iff _ _).mpr ⟨m + m, Nat.le_add_right m m,
        (Nat.max_comm y.1 x.1).le.trans (Nat.le_add_right m m), ?_⟩
      have j1 := (joined_blockDiag_mul ux uy).symm
      have j2 := joined_blockDiag_mul uy ux
      have jswap : Joined (⟨blockDiag ux.1 uy.1, unitary_blockDiag ux uy⟩ : UnitaryMat R (m + m))
          ⟨blockDiag uy.1 ux.1, unitary_blockDiag uy ux⟩ := by
        let hr : Continuous (fun t : unitInterval => (blockRot R m (t.1 * (Real.pi / 2))).1) :=
          continuous_subtype_val.comp
            ((continuous_blockRot R m).comp (continuous_subtype_val.mul continuous_const))
        exact ⟨{
          toFun := fun t =>
            let r := blockRot R m (t.1 * (Real.pi / 2))
            let bd : UnitaryMat R (m + m) := ⟨blockDiag ux.1 uy.1, unitary_blockDiag ux uy⟩
            ⟨r.1 * bd.1 * star r.1, by
              constructor <;> simp only [star_mul, star_star, mul_assoc]
              · rw [← mul_assoc (star r.1) r.1, r.2.1, one_mul, ← mul_assoc (star bd.1),
                  bd.2.1, one_mul, r.2.2]
              · rw [← mul_assoc (star r.1) r.1, r.2.1, one_mul, ← mul_assoc bd.1,
                  bd.2.2, one_mul, r.2.2]⟩
          continuous_toFun := Continuous.subtype_mk
            ((hr.mul continuous_const).mul (continuous_star.comp hr)) _
          source' := Subtype.ext (by simp [blockRot_zero])
          target' := Subtype.ext (by simp [blockRot_pi_div_two_conj]) }⟩
      have e1 : stabilizeU (Nat.le_add_right m m) (k1MulU ux uy) =
          ⟨blockDiag (ux.1 * uy.1) 1, unitary_blockDiag (k1MulU ux uy) ⟨1, by simp⟩⟩ :=
        Subtype.ext (stabilizeMat_eq_blockDiag _)
      have e2 : stabilizeU ((Nat.max_comm y.1 x.1).le.trans (Nat.le_add_right m m))
          (k1MulU (stabilizeU (le_max_left y.1 x.1) y.2)
            (stabilizeU (le_max_right y.1 x.1) x.2)) =
          ⟨blockDiag (uy.1 * ux.1) 1, unitary_blockDiag (k1MulU uy ux) ⟨1, by simp⟩⟩ :=
        Subtype.ext (by
          change stabilizeMat (stabilizeMat y.2.1 * stabilizeMat x.2.1) =
            blockDiag (uy.1 * ux.1) 1
          rw [← stabilizeMat_eq_blockDiag,
            stabilizeMat_mul ((Nat.max_comm y.1 x.1).le.trans (Nat.le_add_right m m)),
            stabilizeMat_mul (Nat.le_add_right m m),
            stabilizeMat_trans (le_max_left y.1 x.1),
            stabilizeMat_trans (le_max_right y.1 x.1)]
          exact congrArg₂ (· * ·) (stabilizeMat_trans (le_max_right x.1 y.1) y.2.1).symm (stabilizeMat_trans (le_max_left x.1 y.1) x.2.1).symm)
      have jall := (j1.trans jswap).trans j2
      rw [← e1, ← e2] at jall; exact jall
  exact {
    add := addQ
    add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <|
      (k1Equiv_iff _ _).mpr ⟨max (max x.1 y.1) z.1, le_rfl, (max_assoc x.1 y.1 z.1).ge,
        by
          have : stabilizeU le_rfl
              (k1MulU (stabilizeU (le_max_left _ _)
                (k1MulU (stabilizeU (le_max_left x.1 y.1) x.2)
                  (stabilizeU (le_max_right x.1 y.1) y.2)))
                (stabilizeU (le_max_right _ _) z.2)) =
              stabilizeU (max_assoc x.1 y.1 z.1).ge
                (k1MulU (stabilizeU (le_max_left _ _) x.2)
                  (stabilizeU (le_max_right _ _)
                    (k1MulU (stabilizeU (le_max_left y.1 z.1) y.2)
                      (stabilizeU (le_max_right y.1 z.1) z.2)))) :=
            Subtype.ext (by
              simp only [stabilizeU, k1MulU]
              change stabilizeMat (stabilizeMat (stabilizeMat x.2.1 * stabilizeMat y.2.1) * stabilizeMat z.2.1) =
                stabilizeMat (stabilizeMat x.2.1 * stabilizeMat (stabilizeMat y.2.1 * stabilizeMat z.2.1))
              rw [stabilizeMat_self, stabilizeMat_mul (le_max_left (max x.1 y.1) z.1),
                stabilizeMat_mul (max_assoc x.1 y.1 z.1).ge,
                stabilizeMat_trans (le_max_right x.1 (max y.1 z.1)),
                stabilizeMat_mul ((le_max_right x.1 (max y.1 z.1)).trans (max_assoc x.1 y.1 z.1).ge),
                stabilizeMat_trans (le_max_left x.1 y.1),
                stabilizeMat_trans (le_max_right x.1 y.1),
                stabilizeMat_trans (le_max_left x.1 (max y.1 z.1)),
                stabilizeMat_trans (le_max_left y.1 z.1),
                stabilizeMat_trans (le_max_right y.1 z.1), mul_assoc])
          rw [this]⟩
    zero := zeroQ
    zero_add := Quotient.ind fun x => Quotient.sound <|
      (k1Equiv_iff _ _).mpr ⟨x.1, by simp, le_rfl, by
        have : stabilizeU (by simp : max 0 x.1 ≤ x.1)
            (k1MulU (stabilizeU (le_max_left 0 x.1) ⟨1, by simp⟩)
              (stabilizeU (le_max_right 0 x.1) x.2)) = stabilizeU le_rfl x.2 :=
          Subtype.ext (by
            change stabilizeMat (stabilizeMat (1 : Matrix (Fin 0) (Fin 0) R) * stabilizeMat x.2.1) =
              stabilizeMat x.2.1
            rw [stabilizeMat_one, one_mul, stabilizeMat_trans (le_max_right 0 x.1)])
        rw [this]⟩
    add_zero := Quotient.ind fun x => Quotient.sound <|
      (k1Equiv_iff _ _).mpr ⟨x.1, by simp, le_rfl, by
        have : stabilizeU (by simp : max x.1 0 ≤ x.1)
            (k1MulU (stabilizeU (le_max_left x.1 0) x.2)
              (stabilizeU (le_max_right x.1 0) ⟨1, by simp⟩)) = stabilizeU le_rfl x.2 :=
          Subtype.ext (by
            change stabilizeMat (stabilizeMat x.2.1 * stabilizeMat (1 : Matrix (Fin 0) (Fin 0) R)) =
              stabilizeMat x.2.1
            rw [stabilizeMat_one, mul_one, stabilizeMat_trans (le_max_left x.1 0)])
        rw [this]⟩
    neg := negQ
    neg_add_cancel := Quotient.ind fun x => Quotient.sound <|
      (k1Equiv_iff _ _).mpr ⟨x.1, by simp, Nat.zero_le _, by
        have : stabilizeU (by simp : max x.1 x.1 ≤ x.1)
            (k1MulU (stabilizeU (le_max_left x.1 x.1) (unitaryStar x.2))
              (stabilizeU (le_max_right x.1 x.1) x.2)) =
            stabilizeU (Nat.zero_le x.1) ⟨1, by simp⟩ :=
          Subtype.ext (by
            change stabilizeMat (stabilizeMat (star x.2.1) * stabilizeMat x.2.1) =
              stabilizeMat (1 : Matrix (Fin 0) (Fin 0) R)
            have h1 : (stabilizeMat (star x.2.1) : Matrix (Fin (max x.1 x.1)) (Fin (max x.1 x.1)) R) *
                (stabilizeMat x.2.1 : Matrix (Fin (max x.1 x.1)) (Fin (max x.1 x.1)) R) =
                stabilizeMat (star x.2.1 * x.2.1) := (stabilizeMat_mul (le_max_left x.1 x.1) _ _).symm
            rw [h1, x.2.2.1, stabilizeMat_one, stabilizeMat_one, stabilizeMat_one])
        rw [this]⟩
    add_comm := hcomm
    nsmul := @nsmulRec _ ⟨zeroQ⟩ ⟨addQ⟩
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := @zsmulRec _ ⟨zeroQ⟩ ⟨addQ⟩ ⟨negQ⟩ (@nsmulRec _ ⟨zeroQ⟩ ⟨addQ⟩)
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

private noncomputable def k1ToQuot (D : Type u) [NonUnitalCStarAlgebra D] :
    K1 D ≃+ k1Quot (Unitization ℂ D) := by
  let R := Unitization ℂ D
  letI : AddCommGroup (k1Quot R) := instAddCommGroupK1Quot R
  let toF : FreeAbelianGroup (UnitarySigma R) →+ k1Quot R :=
    FreeAbelianGroup.lift (Quotient.mk (k1Setoid R))
  have hker : AddSubgroup.closure (k1Rel R) ≤ toF.ker := by
    rw [AddSubgroup.closure_le]
    have hof : ∀ w : UnitarySigma R, toF (FreeAbelianGroup.of w) = Quotient.mk (k1Setoid R) w :=
      fun w => FreeAbelianGroup.lift_apply_of (f := Quotient.mk (k1Setoid R)) w
    rintro _ (⟨x, y, hxy, rfl⟩ | ⟨x, y, z, hz, rfl⟩)
    · change toF _ = 0; rw [map_sub, hof, hof]
      exact sub_eq_zero.mpr (@Quotient.sound (UnitarySigma R) (k1Setoid R) x y hxy)
    · have hz_eq : z = ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩ := Subtype.ext hz
      change toF _ = 0
      rw [map_sub, map_sub, hof ⟨x.1 + y.1, z⟩, hof x, hof y, hz_eq, sub_sub, sub_eq_zero]
      have hbd := k1Equiv_blockDiag_eq_mul x y
      refine @Quotient.sound (UnitarySigma R) (k1Setoid R) _ _ ((k1Setoid R).iseqv.trans hbd ?_)
      have hm : max x.1 y.1 ≤ x.1 + y.1 :=
        max_le (Nat.le_add_right x.1 y.1) (Nat.le_add_left y.1 x.1)
      refine (k1Equiv_iff _ _).mpr ⟨x.1 + y.1, le_rfl, hm, ?_⟩
      have heq : stabilizeU (le_rfl : x.1 + y.1 ≤ x.1 + y.1)
          ⟨(stabilizeU (Nat.le_add_right x.1 y.1) x.2).1 *
            (stabilizeU (Nat.le_add_left y.1 x.1) y.2).1,
            (k1MulU (stabilizeU (Nat.le_add_right x.1 y.1) x.2)
              (stabilizeU (Nat.le_add_left y.1 x.1) y.2)).2⟩ =
          stabilizeU hm
            (k1MulU (stabilizeU (le_max_left x.1 y.1) x.2)
              (stabilizeU (le_max_right x.1 y.1) y.2)) :=
        Subtype.ext (by
          simp only [stabilizeU, k1MulU]
          rw [stabilizeMat_self, stabilizeMat_mul hm,
            stabilizeMat_trans (le_max_left x.1 y.1),
            stabilizeMat_trans (le_max_right x.1 y.1)])
      exact heq ▸ Joined.refl _
  let fwd : K1 D →+ k1Quot R := QuotientAddGroup.lift _ toF hker
  let bwd : k1Quot R → K1 D := Quotient.lift
    (fun x => QuotientAddGroup.mk (FreeAbelianGroup.of x))
    (fun x y h => eq_of_sub_eq_zero ((QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inl ⟨x, y, h, rfl⟩))))
  have hleft : Function.LeftInverse bwd fwd := by
    have hbd_rel : ∀ x y : UnitarySigma R,
        (QuotientAddGroup.mk (FreeAbelianGroup.of x) : K1 D) +
          QuotientAddGroup.mk (FreeAbelianGroup.of y) =
        QuotientAddGroup.mk (FreeAbelianGroup.of
          ⟨x.1 + y.1, ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩⟩) := fun x y => by
      symm; rw [← sub_eq_zero, ← sub_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (Or.inr ⟨x, y, _, rfl, rfl⟩))
    have hbwd_add : ∀ a b : k1Quot R, bwd (a + b) = bwd a + bwd b :=
      Quotient.ind₂ fun x y => by
        refine Eq.trans ?_ (hbd_rel x y).symm
        change bwd (Quotient.mk (k1Setoid R) x + Quotient.mk (k1Setoid R) y) =
          bwd (Quotient.mk (k1Setoid R) ⟨x.1 + y.1, ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩⟩)
        congr 1; symm
        exact sub_eq_zero.mp (by
          have := hker (AddSubgroup.subset_closure (Or.inr ⟨x, y,
            ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩, rfl, rfl⟩))
          have hof : ∀ w : UnitarySigma R, toF (FreeAbelianGroup.of w) =
              Quotient.mk (k1Setoid R) w :=
            fun w => FreeAbelianGroup.lift_apply_of (f := Quotient.mk (k1Setoid R)) w
          change toF _ = 0 at this
          rw [map_sub, map_sub,
            hof ⟨x.1 + y.1, ⟨blockDiag x.2.1 y.2.1, unitary_blockDiag x.2 y.2⟩⟩,
            hof x, hof y, sub_sub] at this
          exact this)
    have hbwd_zero : bwd 0 = 0 := by
      have h := hbwd_add 0 0; rw [add_zero] at h; exact left_eq_add.mp h
    let bwdHom : k1Quot R →+ K1 D :=
      { toFun := bwd, map_zero' := hbwd_zero, map_add' := hbwd_add }
    intro q
    refine QuotientAddGroup.induction_on q fun a => ?_
    change (bwdHom.comp (fwd.comp (QuotientAddGroup.mk' _))) a =
      (QuotientAddGroup.mk' _) a
    have hext : bwdHom.comp (fwd.comp (QuotientAddGroup.mk' (AddSubgroup.closure (k1Rel R)))) =
        QuotientAddGroup.mk' (AddSubgroup.closure (k1Rel R)) :=
      FreeAbelianGroup.lift.symm.injective (funext fun x => by
        change bwd (FreeAbelianGroup.lift (Quotient.mk (k1Setoid R)) (FreeAbelianGroup.of x)) =
          QuotientAddGroup.mk (FreeAbelianGroup.of x)
        rw [FreeAbelianGroup.lift_apply_of]; rfl)
    exact DFunLike.congr_fun hext a
  have hright : Function.RightInverse bwd fwd := Quotient.ind fun x => FreeAbelianGroup.lift_apply_of (f := Quotient.mk (k1Setoid R)) x
  exact { toFun := fwd, invFun := bwd, left_inv := hleft, right_inv := hright, map_add' := fwd.map_add' }

private lemma k1_surj_norm {D : Type u} [NonUnitalCStarAlgebra D] (z : K1 D) :
    ∃ (n : ℕ) (u : UnitaryMat (Unitization ℂ D) n),
      u.1.map (unitizationAug D) = 1 ∧
      k1ToQuot D z = Quotient.mk (k1Setoid (Unitization ℂ D)) ⟨n, u⟩ := by
  obtain ⟨⟨n, u⟩, hu⟩ := Quotient.exists_rep (k1ToQuot D z)
  let η : ℂ →⋆ₐ[ℂ] Unitization ℂ D := scalarStarHom (Unitization ℂ D)
  let c : UnitaryMat ℂ n := (unitarySigmaMap (unitizationAug D) ⟨n, u⟩).2
  let cs : UnitaryMat ℂ n := unitaryStar c
  let u₀ : UnitaryMat (Unitization ℂ D) n :=
    k1MulU u (unitarySigmaMap η ⟨n, cs⟩).2
  have hu₀_aug : u₀.1.map (unitizationAug D) = 1 := by
    have hmul : (u₀.1).map (unitizationAug D) =
        u.1.map (unitizationAug D) * ((cs.1.map η).map (unitizationAug D)) :=
      Matrix.ext fun i j => RingHom.map_matrix_mul _ _ i j (unitizationAug D).toRingHom
    have hη : (cs.1.map η).map (unitizationAug D) = cs.1 := by
      ext i j; simp [η, unitizationAug_scalar]
    rw [hmul, hη]; exact c.2.2
  have hjoined : Joined u u₀ := by
    obtain ⟨γ⟩ := joined_one_unitary_complex n cs
    have hη_cont : Continuous (fun c : ℂ => η c) := continuous_algebraMap ℂ (Unitization ℂ D)
    have hγc : Continuous (fun t : unitInterval => (γ t).1.map η) :=
      (continuous_map_matrix hη_cont n).comp (continuous_subtype_val.comp γ.continuous)
    have hm : Continuous (fun t : unitInterval => k1MulU u (unitarySigmaMap η ⟨n, γ t⟩).2) :=
      Continuous.subtype_mk (continuous_const.mul hγc) _
    exact ⟨{
      toFun := fun t => k1MulU u (unitarySigmaMap η ⟨n, γ t⟩).2
      continuous_toFun := hm
      source' := Subtype.ext (by
        have h1 : ((1 : Matrix (Fin n) (Fin n) ℂ).map η) = 1 :=
          Matrix.map_one η (map_zero η) (map_one η)
        simp [k1MulU, unitarySigmaMap, h1])
      target' := Subtype.ext (by change u.1 * (γ 1).1.map η = u.1 * cs.1.map η; rw [γ.target]) }⟩
  refine ⟨n, u₀, hu₀_aug, hu.symm.trans (Quotient.sound ?_)⟩
  exact (k1Equiv_iff _ _).mpr ⟨n, le_rfl, le_rfl, by
    simpa [stabilizeU, stabilizeMat_self] using hjoined⟩

private lemma k1_zero_iff {D : Type u} [NonUnitalCStarAlgebra D] {n : ℕ}
    (u : UnitaryMat (Unitization ℂ D) n) :
    Quotient.mk (k1Setoid (Unitization ℂ D)) ⟨n, u⟩ = 0 ↔
      ∃ (N : ℕ) (h : n ≤ N),
        Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ D) N) (stabilizeU h u) := by
  refine (@Quotient.eq _ (k1Setoid (Unitization ℂ D)) ⟨n, u⟩ ⟨0, ⟨1, by simp⟩⟩).trans ?_
  refine (k1Equiv_iff (⟨n, u⟩ : UnitarySigma (Unitization ℂ D)) ⟨0, ⟨1, by simp⟩⟩).trans ?_
  constructor
  · rintro ⟨N, hn, _, hj⟩
    refine ⟨N, hn, ?_⟩
    have h1 : stabilizeU (Nat.zero_le N) (⟨1, ⟨by simp, by simp⟩⟩ : UnitaryMat (Unitization ℂ D) 0) = ⟨1, ⟨by simp, by simp⟩⟩ :=
      Subtype.ext (stabilizeMat_one 0 N)
    rw [h1] at hj; exact hj.symm
  · rintro ⟨N, hn, hj⟩
    refine ⟨N, hn, Nat.zero_le N, ?_⟩
    have h1 : stabilizeU (Nat.zero_le N) (⟨1, ⟨by simp, by simp⟩⟩ : UnitaryMat (Unitization ℂ D) 0) = ⟨1, ⟨by simp, by simp⟩⟩ :=
      Subtype.ext (stabilizeMat_one 0 N)
    rw [h1]; exact hj.symm

private lemma k1ToQuot_map {D₁ D₂ : Type u} [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) (hφ : Continuous φ) (x : UnitarySigma (Unitization ℂ D₁)) :
    k1ToQuot D₂ (k1Map φ hφ ((k1ToQuot D₁).symm (Quotient.mk (k1Setoid _) x))) =
      Quotient.mk (k1Setoid _) (unitarySigmaMap (unitizationMap φ) x) := by
  let _ := instAddCommGroupK1Quot (Unitization ℂ D₂)
  exact FreeAbelianGroup.lift_apply_of
    (f := Quotient.mk (k1Setoid (Unitization ℂ D₂))) (unitarySigmaMap (unitizationMap φ) x)

-- Now standard picture of K0!
private def mvNSetoid' (R : Type u) [Semiring R] [StarRing R] : Setoid (ProjSigma R) where
  r := MvNEquiv
  iseqv :=
    ⟨fun x => ⟨x.2.1,
      by change star x.2.1 * x.2.1 = x.2.1; rw [ x.2.2.isSelfAdjoint.star_eq, x.2.2.isIdempotentElem.eq],
      by change x.2.1 * star x.2.1 = x.2.1; rw [ x.2.2.isSelfAdjoint.star_eq, x.2.2.isIdempotentElem.eq]⟩,
     fun ⟨v, h1, h2⟩ => ⟨v.conjTranspose, by simpa using h2, by simpa using h1⟩,
     fun {x _ z} ⟨v, hv1, hv2⟩ ⟨w, hw1, hw2⟩ => ⟨w * v,
       by calc (w * v).conjTranspose * (w * v)
            = v.conjTranspose * (w.conjTranspose * w) * v := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (v.conjTranspose * v) * (v.conjTranspose * v) := by rw [hw1, ← hv2]; simp only [Matrix.mul_assoc]
          _ = x.2.1 := by rw [hv1, x.2.2.isIdempotentElem.eq],
       by calc (w * v) * (w * v).conjTranspose
            = w * (v * v.conjTranspose) * w.conjTranspose := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = (w * w.conjTranspose) * (w * w.conjTranspose) := by rw [hv2, ← hw1]; simp only [Matrix.mul_assoc]
          _ = z.2.1 := by rw [hw2, z.2.2.isIdempotentElem.eq]⟩⟩

private def projAdd {R : Type u} [Semiring R] [StarRing R] (x y : ProjSigma R) : ProjSigma R :=
  ⟨x.1 + y.1, ⟨blockDiag x.2.1 y.2.1, isStarProj_blockDiag x.2.2 y.2.2⟩⟩

private def mvNDiagMat {R : Type u} [Zero R] {a₁ a₂ b₁ b₂ : ℕ}
    (A : Matrix (Fin a₂) (Fin a₁) R) (B : Matrix (Fin b₂) (Fin b₁) R) :
    Matrix (Fin (a₂ + b₂)) (Fin (a₁ + b₁)) R := fun i j =>
  if hi : i.1 < a₂ then if hj : j.1 < a₁ then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
  else if hj : j.1 < a₁ then 0
    else B ⟨i.1 - a₂, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
           ⟨j.1 - a₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩

private lemma mvNDiagMat_mul {R : Type u} [Semiring R] [StarRing R] {a₁ a₂ b₁ b₂ : ℕ}
    (p : Matrix (Fin a₁) (Fin a₁) R) (q : Matrix (Fin b₁) (Fin b₁) R)
    (A : Matrix (Fin a₂) (Fin a₁) R) (B : Matrix (Fin b₂) (Fin b₁) R)
    (hA : A.conjTranspose * A = p) (hB : B.conjTranspose * B = q) :
    (mvNDiagMat A B).conjTranspose * mvNDiagMat A B = blockDiag p q := by
  let M := mvNDiagMat A B
  exact
    Matrix.ext fun i j => by
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hn2 : ∀ k : Fin b₂, ¬ a₂ + k.1 < a₂ := fun k => by omega
      by_cases hi : i.1 < a₁ <;> by_cases hj : j.1 < a₁
      · have s1 : (∑ k : Fin a₂, star (M (Fin.castAdd b₂ k) i) * M (Fin.castAdd b₂ k) j) =
            (A.conjTranspose * A) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Matrix.conjTranspose_apply, M, mvNDiagMat]
          simp only [Fin.val_castAdd, k.2, hi, hj, ↓reduceDIte]
        have s2 : (∑ k : Fin b₂, star (M (Fin.natAdd a₂ k) i) * M (Fin.natAdd a₂ k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [M, mvNDiagMat]; simp [hi]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [add_zero, hA]; simp [blockDiag, hi, hj])
      · have s1 : (∑ k : Fin a₂, star (M (Fin.castAdd b₂ k) i) * M (Fin.castAdd b₂ k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [M, mvNDiagMat]; simp [Fin.val_castAdd, k.2, hj]
        have s2 : (∑ k : Fin b₂, star (M (Fin.natAdd a₂ k) i) * M (Fin.natAdd a₂ k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [M, mvNDiagMat]; simp [hi]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [add_zero]; simp [blockDiag, hi, hj])
      · have s1 : (∑ k : Fin a₂, star (M (Fin.castAdd b₂ k) i) * M (Fin.castAdd b₂ k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [M, mvNDiagMat]; simp [Fin.val_castAdd, k.2, hi]
        have s2 : (∑ k : Fin b₂, star (M (Fin.natAdd a₂ k) i) * M (Fin.natAdd a₂ k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [M, mvNDiagMat]; simp [hj]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [add_zero]; simp [blockDiag, hi, hj])
      · have s1 : (∑ k : Fin a₂, star (M (Fin.castAdd b₂ k) i) * M (Fin.castAdd b₂ k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [M, mvNDiagMat]; simp [Fin.val_castAdd, k.2, hi]
        have s2 : (∑ k : Fin b₂, star (M (Fin.natAdd a₂ k) i) * M (Fin.natAdd a₂ k) j) =
            (B.conjTranspose * B) ⟨i.1 - a₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
              ⟨j.1 - a₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Matrix.conjTranspose_apply, M, mvNDiagMat]
          simp only [Fin.val_natAdd, hn2 k, hi, hj, ↓reduceDIte, add_tsub_cancel_left]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [zero_add, hB]; simp [blockDiag, hi, hj])
private lemma mvNEquiv_add {R : Type u} [Semiring R] [StarRing R]
    {x₁ x₂ y₁ y₂ : ProjSigma R} (hx : MvNEquiv x₁ x₂) (hy : MvNEquiv y₁ y₂) :
    MvNEquiv (projAdd x₁ y₁) (projAdd x₂ y₂) := by
  obtain ⟨v, hv1, hv2⟩ := hx; obtain ⟨w, hw1, hw2⟩ := hy
  refine ⟨mvNDiagMat v w, mvNDiagMat_mul x₁.2.1 y₁.2.1 v w hv1 hw1, ?_⟩
  have h2 := mvNDiagMat_mul x₂.2.1 y₂.2.1 v.conjTranspose w.conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hv2)
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hw2)
  have hvw_s : mvNDiagMat v.conjTranspose w.conjTranspose = (mvNDiagMat v w).conjTranspose :=
    Matrix.ext fun i j => by
      change mvNDiagMat v.conjTranspose w.conjTranspose i j = star (mvNDiagMat v w j i)
      by_cases hi : i.1 < x₁.1 <;> by_cases hj : j.1 < x₂.1 <;>
        simp [mvNDiagMat, Matrix.conjTranspose_apply, hi, hj]
  rwa [hvw_s, Matrix.conjTranspose_conjTranspose] at h2

private def mvNSwapMat {R : Type u} [Zero R] {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + m)) (Fin (m + n)) R := fun i j =>
  if hi : i.1 < n then
    if hj : j.1 < m then 0
    else b ⟨i.1, hi⟩ ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
  else
    if hj : j.1 < m then
      a ⟨i.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩ ⟨j.1, hj⟩
    else 0

private lemma mvNSwapMat_mul {R : Type u} [Semiring R] [StarRing R] {m n : ℕ}
    (a : Matrix (Fin m) (Fin m) R) (b : Matrix (Fin n) (Fin n) R)
    (ha : IsStarProjection a) (hb : IsStarProjection b) :
    (mvNSwapMat a b).conjTranspose * mvNSwapMat a b = blockDiag a b := by
  let S := mvNSwapMat a b
  exact
    Matrix.ext fun i j => by
      have ha' : a.conjTranspose * a = a := by
        change star a * a = a; rw [ha.isSelfAdjoint.star_eq, ha.isIdempotentElem.eq]
      have hb' : b.conjTranspose * b = b := by
        change star b * b = b; rw [hb.isSelfAdjoint.star_eq, hb.isIdempotentElem.eq]
      rw [Matrix.mul_apply, Fin.sum_univ_add]
      have hn : ∀ k : Fin m, ¬ n + k.1 < n := fun k => by omega
      by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
      · have s1 : (∑ k : Fin n, star (S (Fin.castAdd m k) i) * S (Fin.castAdd m k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [S, mvNSwapMat]; simp [Fin.val_castAdd, k.2, hi]
        have s2 : (∑ k : Fin m, star (S (Fin.natAdd n k) i) * S (Fin.natAdd n k) j) =
            (a.conjTranspose * a) ⟨i.1, hi⟩ ⟨j.1, hj⟩ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Matrix.conjTranspose_apply, S, mvNSwapMat]
          simp only [Fin.val_natAdd, hn k, hi, hj, ↓reduceDIte, add_tsub_cancel_left]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [zero_add, ha']; simp [blockDiag, hi, hj])
      · have s1 : (∑ k : Fin n, star (S (Fin.castAdd m k) i) * S (Fin.castAdd m k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [S, mvNSwapMat]; simp [Fin.val_castAdd, k.2, hi]
        have s2 : (∑ k : Fin m, star (S (Fin.natAdd n k) i) * S (Fin.natAdd n k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [S, mvNSwapMat]; simp [hj]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [add_zero]; simp [blockDiag, hi, hj])
      · have s1 : (∑ k : Fin n, star (S (Fin.castAdd m k) i) * S (Fin.castAdd m k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [S, mvNSwapMat]; simp [Fin.val_castAdd, k.2, hj]
        have s2 : (∑ k : Fin m, star (S (Fin.natAdd n k) i) * S (Fin.natAdd n k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [S, mvNSwapMat]; simp [hi]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [add_zero]; simp [blockDiag, hi, hj])
      · have s1 : (∑ k : Fin n, star (S (Fin.castAdd m k) i) * S (Fin.castAdd m k) j) =
            (b.conjTranspose * b) ⟨i.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.2⟩
              ⟨j.1 - m, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Matrix.conjTranspose_apply, S, mvNSwapMat]
          simp only [Fin.val_castAdd, k.2, hi, hj, ↓reduceDIte]
        have s2 : (∑ k : Fin m, star (S (Fin.natAdd n k) i) * S (Fin.natAdd n k) j) = 0 :=
          Finset.sum_eq_zero fun k _ => by dsimp only [S, mvNSwapMat]; simp [hi]
        exact (congrArg₂ (· + ·) s1 s2).trans (by rw [add_zero, hb']; simp [blockDiag, hi, hj])
private lemma mvNEquiv_comm {R : Type u} [Semiring R] [StarRing R] (x y : ProjSigma R) :
    MvNEquiv (projAdd x y) (projAdd y x) := by
  refine ⟨mvNSwapMat x.2.1 y.2.1, mvNSwapMat_mul x.2.1 y.2.1 x.2.2 y.2.2, ?_⟩
  have h2 := mvNSwapMat_mul y.2.1 x.2.1 y.2.2 x.2.2
  have hvs : mvNSwapMat y.2.1 x.2.1 = (mvNSwapMat x.2.1 y.2.1).conjTranspose :=
    Matrix.ext fun i j => by
      change mvNSwapMat y.2.1 x.2.1 i j = star (mvNSwapMat x.2.1 y.2.1 j i)
      have hxs : ∀ a b, star (x.2.1 a b) = x.2.1 b a :=
        fun a b => congrFun (congrFun x.2.2.isSelfAdjoint.star_eq b) a
      have hys : ∀ a b, star (y.2.1 a b) = y.2.1 b a :=
        fun a b => congrFun (congrFun y.2.2.isSelfAdjoint.star_eq b) a
      by_cases hi : i.1 < x.1 <;> by_cases hj : j.1 < y.1 <;>
        simp [mvNSwapMat, hi, hj, hxs, hys]
  rwa [hvs, Matrix.conjTranspose_conjTranspose] at h2

private lemma mvNEquiv_cast {R : Type u} [Semiring R] [StarRing R] {x y : ProjSigma R}
    (hn : x.1 = y.1) (hp : ∀ i j : Fin x.1, x.2.1 i j = y.2.1 (i.cast hn) (j.cast hn)) :
    MvNEquiv x y := by
  rcases x with ⟨m, p, hp'⟩; rcases y with ⟨n, q, hq'⟩
  dsimp only at hn hp; subst hn
  have heq : p = q := Matrix.ext hp; subst heq
  exact (mvNSetoid' R).iseqv.1 ⟨m, p, hp'⟩

local instance instAddCommMonoidV (R : Type u) [Semiring R] [StarRing R] :
    AddCommMonoid (Quotient (mvNSetoid' R)) :=
  let zeroV : Quotient (mvNSetoid' R) := Quotient.mk (mvNSetoid' R) ⟨0, ⟨0, isStarProj_zero _ _⟩⟩
  let addV : Quotient (mvNSetoid' R) → Quotient (mvNSetoid' R) → Quotient (mvNSetoid' R) :=
    Quotient.lift₂ (fun x y => Quotient.mk (mvNSetoid' R) (projAdd x y))
      (fun _ _ _ _ h₁ h₂ => Quotient.sound (mvNEquiv_add h₁ h₂))
  {
  add := Quotient.lift₂ (fun x y => Quotient.mk (mvNSetoid' R) (projAdd x y))
    (fun _ _ _ _ hx hy => Quotient.sound (mvNEquiv_add hx hy))
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z => Quotient.sound <|
    mvNEquiv_cast (Nat.add_assoc x.1 y.1 z.1) fun i j => by
      have h_i := i.2; have h_j := j.2
      have h_ix : i.1 < (x.1 + y.1) + z.1 := i.2; have h_jx : j.1 < (x.1 + y.1) + z.1 := j.2; change blockDiag (blockDiag x.2.1 y.2.1) z.2.1 i j = blockDiag x.2.1 (blockDiag y.2.1 z.2.1) ⟨i.1, by omega⟩ ⟨j.1, by omega⟩; simp only [blockDiag]
      by_cases hi1 : i.1 < x.1
      · have hi2 : i.1 < x.1 + y.1 := by omega
        by_cases hj1 : j.1 < x.1
        · simp [hi1, hi2, hj1, show j.1 < x.1 + y.1 by omega]
        · by_cases hj2 : j.1 < x.1 + y.1 <;> simp [hi1, hi2, hj1, hj2]
      · by_cases hi2 : i.1 < x.1 + y.1
        · have hi3 : i.1 - x.1 < y.1 := by omega
          by_cases hj1 : j.1 < x.1
          · simp [hi1, hi2, hj1, show j.1 < x.1 + y.1 by omega]
          · by_cases hj2 : j.1 < x.1 + y.1
            · simp [hi1, hi2, hi3, hj1, hj2, show j.1 - x.1 < y.1 by omega]
            · simp [hi1, hi2, hi3, hj1, hj2, show ¬ j.1 - x.1 < y.1 by omega]
        · have hi3 : ¬ i.1 - x.1 < y.1 := by omega
          by_cases hj1 : j.1 < x.1
          · simp [hi1, hi2, hj1, show j.1 < x.1 + y.1 by omega]
          · by_cases hj2 : j.1 < x.1 + y.1
            · simp [hi1, hi2, hi3, hj1, hj2, show j.1 - x.1 < y.1 by omega]
            · have hi_eq : (⟨i.1 - (x.1 + y.1), by omega⟩ : Fin z.1) = ⟨i.1 - x.1 - y.1, by rw [Nat.sub_sub]; omega⟩ := Fin.ext (Nat.sub_sub i.1 x.1 y.1).symm
              have hj_eq : (⟨j.1 - (x.1 + y.1), by omega⟩ : Fin z.1) = ⟨j.1 - x.1 - y.1, by rw [Nat.sub_sub]; omega⟩ := Fin.ext (Nat.sub_sub j.1 x.1 y.1).symm
              simp [hi1, hi2, hi3, hj1, hj2, show ¬ j.1 - x.1 < y.1 by omega, hi_eq, hj_eq]
  zero := Quotient.mk (mvNSetoid' R) ⟨0, ⟨0, isStarProj_zero _ _⟩⟩
  zero_add := Quotient.ind fun x => Quotient.sound <|
    mvNEquiv_cast (Nat.zero_add x.1) fun i j => by simp [projAdd, blockDiag]; rfl
  add_zero := Quotient.ind fun x => Quotient.sound <|
    mvNEquiv_cast (Nat.add_zero x.1) fun i j => by have hi : i.1 < x.1 := i.2; have hj : j.1 < x.1 := j.2; change blockDiag x.2.1 (0 : Matrix (Fin 0) (Fin 0) R) i j = x.2.1 ⟨i.1, hi⟩ ⟨j.1, hj⟩; simp [blockDiag, hi, hj]
  add_comm := Quotient.ind₂ fun x y => Quotient.sound (mvNEquiv_comm x y)
  nsmul := @nsmulRec _ ⟨zeroV⟩ ⟨addV⟩
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl }

private lemma mvNEquiv_compl {R : Type u} [Ring R] [StarRing R] {n : ℕ}
    (p : {q : Matrix (Fin n) (Fin n) R // IsStarProjection q}) :
    let pc : {q : Matrix (Fin n) (Fin n) R // IsStarProjection q} :=
      ⟨1 - p.1, isStarProj_compl p.2⟩
    MvNEquiv (projAdd ⟨n, p⟩ ⟨n, pc⟩) ⟨n, ⟨1, isStarProj_one _ _⟩⟩ := by
  intro pc
  let v : Matrix (Fin n) (Fin (n + n)) R := fun i j =>
    if hj : j.1 < n then p.1 i ⟨j.1, hj⟩ else (1 - p.1) i ⟨j.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hj) j.2⟩
  have hp := p.2.isIdempotentElem.eq
  have hs := p.2.isSelfAdjoint.star_eq
  have hpc : (1 - p.1) * (1 - p.1) = 1 - p.1 := pc.2.isIdempotentElem.eq
  have hsc : star (1 - p.1) = 1 - p.1 := pc.2.isSelfAdjoint.star_eq
  have horth1 : p.1 * (1 - p.1) = 0 := by simp [mul_sub, hp]
  have horth2 : (1 - p.1) * p.1 = 0 := by simp [sub_mul, hp]
  have hsp : ∀ a b : Fin n, star (p.1 a b) = p.1 b a :=
    fun a b => congrFun (congrFun hs b) a
  have hspc : ∀ a b : Fin n, star ((1 - p.1) a b) = (1 - p.1) b a :=
    fun a b => congrFun (congrFun hsc b) a
  refine ⟨v, ?_, ?_⟩
  · refine Matrix.ext fun i j => ?_
    change (∑ k : Fin n, star (v k i) * v k j) = blockDiag p.1 pc i j
    simp only [blockDiag, pc]
    have _ : i.1 < n + n := i.2; have _ : j.1 < n + n := j.2
    by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
    · simp only [hi, hj, ↓reduceDIte]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans
        (by simpa only [Matrix.mul_apply] using congrFun (congrFun hp ⟨i.1, hi⟩) ⟨j.1, hj⟩)
      dsimp only [v]; simp only [hi, hj, ↓reduceDIte, hsp]
    · simp only [hi, hj, ↓reduceDIte]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans
        (by simpa only [Matrix.mul_apply, Matrix.zero_apply] using
          congrFun (congrFun horth1 ⟨i.1, hi⟩) ⟨j.1 - n, by omega⟩)
      dsimp only [v]; simp only [hi, hj, ↓reduceDIte, hsp]
    · simp only [hi, hj, ↓reduceDIte]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans
        (by simpa only [Matrix.mul_apply, Matrix.zero_apply] using
          congrFun (congrFun horth2 ⟨i.1 - n, by omega⟩) ⟨j.1, hj⟩)
      dsimp only [v]; simp only [hi, hj, ↓reduceDIte, hspc]
    · simp only [hi, hj, ↓reduceDIte]
      refine (Finset.sum_congr rfl fun k _ => ?_).trans
        (by simpa only [Matrix.mul_apply] using
          congrFun (congrFun hpc ⟨i.1 - n, by omega⟩) ⟨j.1 - n, by omega⟩)
      dsimp only [v]; simp only [hi, hj, ↓reduceDIte, hspc]
  · refine Matrix.ext fun i j => ?_
    change (∑ k : Fin (n + n), v i k * star (v j k)) = (1 : Matrix (Fin n) (Fin n) R) i j
    rw [Fin.sum_univ_add]
    have h1 : (∑ k : Fin n, v i (Fin.castAdd n k) * star (v j (Fin.castAdd n k))) =
        p.1 i j :=
      (Finset.sum_congr rfl (g := fun k : Fin n => p.1 i k * p.1 k j) fun k _ => by
        dsimp only [v]; simp only [Fin.val_castAdd, k.2, ↓reduceDIte, hsp]).trans
        (by simpa only [Matrix.mul_apply] using congrFun (congrFun hp i) j)
    have h2 : (∑ k : Fin n, v i (Fin.natAdd n k) * star (v j (Fin.natAdd n k))) =
        (1 - p.1) i j :=
      (Finset.sum_congr rfl (g := fun k : Fin n => (1 - p.1) i k * (1 - p.1) k j) fun k _ => by
        have hn : ¬ n + k.1 < n := by omega
        dsimp only [v]
        simp only [Fin.val_natAdd, hn, ↓reduceDIte, add_tsub_cancel_left, hspc]).trans
        (by simpa only [Matrix.mul_apply] using congrFun (congrFun hpc i) j)
    rw [h1, h2, Matrix.sub_apply, add_sub_cancel]

private lemma k0Unital_mk_eq_iff {R : Type u} [Semiring R] [StarRing R] (x y : ProjSigma R) :
    (QuotientAddGroup.mk (FreeAbelianGroup.of x) : K0Unital R) =
      QuotientAddGroup.mk (FreeAbelianGroup.of y) ↔
      ∃ w : ProjSigma R, MvNEquiv (projAdd x w) (projAdd y w) := by
  constructor
  · intro heq
    let V := Quotient (mvNSetoid' R)
    let gSet : Setoid (V × V) :=
      { r := fun a b => ∃ c : V, a.1 + b.2 + c = b.1 + a.2 + c
        iseqv := ⟨fun a => ⟨0, rfl⟩,
          fun ⟨c, hc⟩ => ⟨c, hc.symm⟩,
          fun {a b d} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨b.2 + c₁ + c₂, by
            calc a.1 + d.2 + (b.2 + c₁ + c₂)
                = (a.1 + b.2 + c₁) + d.2 + c₂ := by ac_rfl
              _ = b.1 + a.2 + c₁ + d.2 + c₂ := by rw [h₁]
              _ = (b.1 + d.2 + c₂) + a.2 + c₁ := by ac_rfl
              _ = d.1 + b.2 + c₂ + a.2 + c₁ := by rw [h₂]
              _ = d.1 + a.2 + (b.2 + c₁ + c₂) := by ac_rfl⟩⟩ }
    let zeroG : Quotient gSet := Quotient.mk gSet (0, 0)
    let addG : Quotient gSet → Quotient gSet → Quotient gSet :=
      Quotient.lift₂ (fun p q => Quotient.mk gSet (p.1 + q.1, p.2 + q.2))
        (fun a₁ a₂ b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => Quotient.sound ⟨c₁ + c₂, by
          dsimp at *
          calc a₁.1 + a₂.1 + (b₁.2 + b₂.2) + (c₁ + c₂)
              = (a₁.1 + b₁.2 + c₁) + (a₂.1 + b₂.2 + c₂) := by ac_rfl
            _ = (b₁.1 + a₁.2 + c₁) + (b₂.1 + a₂.2 + c₂) := by rw [h₁, h₂]
            _ = b₁.1 + b₂.1 + (a₁.2 + a₂.2) + (c₁ + c₂) := by ac_rfl⟩)
    let negG : Quotient gSet → Quotient gSet :=
      Quotient.lift (fun p => Quotient.mk gSet (p.2, p.1))
        (fun a b ⟨c, hc⟩ => Quotient.sound ⟨c, by
          dsimp; calc a.2 + b.1 + c = b.1 + a.2 + c := by ac_rfl
            _ = a.1 + b.2 + c := hc.symm
            _ = b.2 + a.1 + c := by ac_rfl⟩)
    let : AddCommGroup (Quotient gSet) :=
      { add := Quotient.lift₂ (fun a b => Quotient.mk gSet (a.1 + b.1, a.2 + b.2))
          (fun a₁ b₁ a₂ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => Quotient.sound ⟨c₁ + c₂, by
            calc a₁.1 + b₁.1 + (a₂.2 + b₂.2) + (c₁ + c₂)
                = (a₁.1 + a₂.2 + c₁) + (b₁.1 + b₂.2 + c₂) := by ac_rfl
              _ = (a₂.1 + a₁.2 + c₁) + (b₂.1 + b₁.2 + c₂) := by rw [h₁, h₂]
              _ = a₂.1 + b₂.1 + (a₁.2 + b₁.2) + (c₁ + c₂) := by ac_rfl⟩)
        add_assoc := fun a b d => Quotient.inductionOn₃ a b d fun p q r =>
          Quotient.sound ⟨0, by dsimp; ac_rfl⟩
        zero := Quotient.mk gSet (0, 0)
        zero_add := Quotient.ind fun p => Quotient.sound ⟨0, by dsimp; ac_rfl⟩
        add_zero := Quotient.ind fun p => Quotient.sound ⟨0, by dsimp; ac_rfl⟩
        neg := Quotient.lift (fun p => Quotient.mk gSet (p.2, p.1))
          (fun a b ⟨c, hc⟩ => Quotient.sound ⟨c, by dsimp; calc a.2 + b.1 + c = b.1 + a.2 + c := by ac_rfl
              _ = a.1 + b.2 + c := hc.symm
              _ = b.2 + a.1 + c := by ac_rfl⟩)
        neg_add_cancel := Quotient.ind fun p => Quotient.sound ⟨0, by dsimp; ac_rfl⟩
        add_comm := Quotient.ind₂ fun p q => Quotient.sound ⟨0, by dsimp; ac_rfl⟩
        nsmul := @nsmulRec _ ⟨zeroG⟩ ⟨addG⟩, nsmul_zero := fun _ => rfl, nsmul_succ := fun _ _ => rfl
        zsmul := @zsmulRec _ ⟨zeroG⟩ ⟨addG⟩ ⟨negG⟩ (@nsmulRec _ ⟨zeroG⟩ ⟨addG⟩),
        zsmul_zero' := fun _ => rfl, zsmul_succ' := fun _ _ => rfl,
        zsmul_neg' := fun _ _ => rfl }
    let gOf : V →+ Quotient gSet :=
      { toFun := fun v => Quotient.mk gSet (v, 0)
        map_zero' := rfl
        map_add' := fun u v => Quotient.sound ⟨0, by dsimp; ac_rfl⟩ }
    let toG : FreeAbelianGroup (ProjSigma R) →+ Quotient gSet :=
      FreeAbelianGroup.lift (fun p => gOf (Quotient.mk (mvNSetoid' R) p))
    have hker : AddSubgroup.closure (k0Rel R) ≤ toG.ker := by
      rw [AddSubgroup.closure_le]
      rintro _ (⟨a, b, hab, rfl⟩ | ⟨a, b, z, hz, rfl⟩)
      · simp only [toG]
        change toG _ = 0; simp only [toG, map_sub, FreeAbelianGroup.lift_apply_of]; exact sub_eq_zero.mpr (congrArg gOf (Quotient.sound hab))
      · change toG _ = 0
        have hzeq : (⟨a.1 + b.1, z⟩ : ProjSigma R) = projAdd a b :=
          Sigma.ext rfl (heq_of_eq (Subtype.ext hz))
        simp only [toG, map_sub, FreeAbelianGroup.lift_apply_of, hzeq]
        have hadd : Quotient.mk (mvNSetoid' R) (projAdd a b) =
            Quotient.mk (mvNSetoid' R) a + Quotient.mk (mvNSetoid' R) b := rfl
        rw [hadd, map_add]; abel
    let liftG : K0Unital R →+ Quotient gSet := QuotientAddGroup.lift _ toG hker
    have hGeq : Quotient.mk gSet (Quotient.mk (mvNSetoid' R) x, 0) =
        Quotient.mk gSet (Quotient.mk (mvNSetoid' R) y, 0) := by
      have h0 := congrArg liftG heq
      change toG (FreeAbelianGroup.of x) = toG (FreeAbelianGroup.of y) at h0
      rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of] at h0; exact h0
    obtain ⟨wq, hwq⟩ := Quotient.exact hGeq
    dsimp only at hwq; rw [add_zero, add_zero] at hwq
    obtain ⟨w, rfl⟩ := Quotient.exists_rep wq
    exact ⟨w, Quotient.exact hwq⟩
  · rintro ⟨w, hw⟩
    have hrel : ∀ a b : ProjSigma R,
        (QuotientAddGroup.mk (FreeAbelianGroup.of (projAdd a b)) : K0Unital R) =
          QuotientAddGroup.mk (FreeAbelianGroup.of a) +
          QuotientAddGroup.mk (FreeAbelianGroup.of b) := fun a b => by
      rw [← sub_eq_zero, ← sub_sub]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (Or.inr ⟨a, b, (projAdd a b).2, rfl, rfl⟩))
    have hmv : (QuotientAddGroup.mk (FreeAbelianGroup.of (projAdd x w)) : K0Unital R) =
        QuotientAddGroup.mk (FreeAbelianGroup.of (projAdd y w)) := by
      rw [← sub_eq_zero]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (AddSubgroup.subset_closure (Or.inl ⟨projAdd x w, projAdd y w, hw, rfl⟩))
    rw [hrel, hrel] at hmv
    exact add_right_cancel hmv

private def k0Cls {R : Type u} [Semiring R] [StarRing R] (x : ProjSigma R) : K0Unital R :=
  QuotientAddGroup.mk (FreeAbelianGroup.of x)

private lemma k0Cls_add {R : Type u} [Semiring R] [StarRing R] (x y : ProjSigma R) :
    k0Cls (projAdd x y) = k0Cls x + k0Cls y := by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of (projAdd x y) -
      FreeAbelianGroup.of x - FreeAbelianGroup.of y) :
      FreeAbelianGroup (ProjSigma R) ⧸ AddSubgroup.closure (k0Rel R)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr
      (AddSubgroup.subset_closure (Or.inr ⟨x, y, (projAdd x y).2, rfl, rfl⟩))
  rw [sub_sub, QuotientAddGroup.mk_sub] at h
  exact sub_eq_zero.mp h

private lemma k0Cls_addU {D : Type u} [NonUnitalCStarAlgebra D]
    (x y : ProjSigma (Unitization ℂ D)) : k0Cls (projAdd x y) = k0Cls x + k0Cls y :=
  k0Cls_add x y

private lemma k0Cls_of_mvN {R : Type u} [Semiring R] [StarRing R] {x y : ProjSigma R}
    (h : MvNEquiv x y) : k0Cls x = k0Cls y := by
  have h0 : (QuotientAddGroup.mk (FreeAbelianGroup.of x - FreeAbelianGroup.of y) :
      FreeAbelianGroup (ProjSigma R) ⧸ AddSubgroup.closure (k0Rel R)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure (Or.inl ⟨x, y, h, rfl⟩))
  rw [QuotientAddGroup.mk_sub] at h0
  exact sub_eq_zero.mp h0

private lemma k0Cls_zero {R : Type u} [Semiring R] [StarRing R] (n : ℕ) :
    k0Cls (⟨n, ⟨0, isStarProj_zero _ _⟩⟩ : ProjSigma R) = 0 := by
  have h0 : k0Cls (⟨0, ⟨0, isStarProj_zero _ _⟩⟩ : ProjSigma R) = 0 := by
    have := k0Cls_add (⟨0, ⟨0, isStarProj_zero _ _⟩⟩ : ProjSigma R) ⟨0, ⟨0, isStarProj_zero _ _⟩⟩
    have heq : projAdd (⟨0, ⟨0, isStarProj_zero _ _⟩⟩ : ProjSigma R) ⟨0, ⟨0, isStarProj_zero _ _⟩⟩ =
        ⟨0, ⟨0, isStarProj_zero _ _⟩⟩ :=
      Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)))
    rw [heq] at this; exact left_eq_add.mp this
  rw [← h0]; exact k0Cls_of_mvN ⟨0, by simp, by simp⟩

private lemma k0Cls_zeroU {D : Type u} [NonUnitalCStarAlgebra D] (n : ℕ) :
    k0Cls (⟨n, ⟨0, isStarProj_zero _ _⟩⟩ : ProjSigma (Unitization ℂ D)) = 0 :=
  k0Cls_zero n

private lemma k0Cls_unitary_conj {R : Type u} [Semiring R] [StarRing R] {n : ℕ}
    (U : UnitaryMat R n) (p : {q : Matrix (Fin n) (Fin n) R // IsStarProjection q}) :
    let up : {q : Matrix (Fin n) (Fin n) R // IsStarProjection q} :=
      ⟨U.1 * p.1 * star U.1,
        ⟨by change (U.1 * p.1 * star U.1) * (U.1 * p.1 * star U.1) = _; simp only [mul_assoc]; rw [← mul_assoc (star U.1), U.2.1, one_mul, ← mul_assoc p.1, p.2.isIdempotentElem.eq],
         by change star (U.1 * p.1 * star U.1) = _; simp [star_mul, mul_assoc, p.2.isSelfAdjoint.star_eq]⟩⟩
    MvNEquiv ⟨n, p⟩ ⟨n, up⟩ := by
  intro up
  refine ⟨U.1 * p.1, ?_, ?_⟩
  · change star (U.1 * p.1) * (U.1 * p.1) = p.1; rw [ star_mul, p.2.isSelfAdjoint.star_eq,
      mul_assoc, ← mul_assoc (star U.1), U.2.1, one_mul, p.2.isIdempotentElem.eq]
  · change (U.1 * p.1) * star (U.1 * p.1) = U.1 * p.1 * star U.1; rw [star_mul, p.2.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p.1, p.2.isIdempotentElem.eq, mul_assoc]

private lemma k0Unital_diff_rep {R : Type u} [Ring R] [StarRing R] (z : K0Unital R) :
    ∃ x y : ProjSigma R, z = k0Cls x - k0Cls y := by
  refine QuotientAddGroup.induction_on z fun a => ?_
  refine FreeAbelianGroup.induction_on a
    ⟨⟨0, ⟨0, isStarProj_zero _ _⟩⟩, ⟨0, ⟨0, isStarProj_zero _ _⟩⟩, by rw [sub_self]; rfl⟩
    (fun x => ⟨x, ⟨0, ⟨0, isStarProj_zero _ _⟩⟩, by
      change k0Cls x = k0Cls x - k0Cls _; rw [k0Cls_zero, sub_zero]⟩)
    (fun b ⟨p, q, hpq⟩ => ⟨q, p, by
      change -(QuotientAddGroup.mk (FreeAbelianGroup.of b) : K0Unital R) = _; rw [hpq]; abel⟩)
    (fun a₁ a₂ ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ => ⟨projAdd p₁ p₂, projAdd q₁ q₂, by
      change (QuotientAddGroup.mk a₁ : K0Unital R) + QuotientAddGroup.mk a₂ = _; rw [h₁, h₂, k0Cls_add, k0Cls_add]; abel⟩)

private noncomputable def k0Diff {D : Type u} [NonUnitalCStarAlgebra D] {n : ℕ}
    (p : {q : Matrix (Fin n) (Fin n) (Unitization ℂ D) // IsStarProjection q})
    (S : {q : Matrix (Fin n) (Fin n) ℂ // IsStarProjection q})
    (hpS : p.1.map (unitizationAug D) = S.1) : K0 D :=
  ⟨k0Cls ⟨n, p⟩ - k0Cls (projSigmaMap (scalarStarHom (Unitization ℂ D)) ⟨n, S⟩), by
    rw [AddMonoidHom.mem_ker, map_sub]; dsimp only [k0Cls]
    have h1 : k0UnitalMap (unitizationAug D) (QuotientAddGroup.mk (FreeAbelianGroup.of ⟨n, p⟩)) =
        QuotientAddGroup.mk (FreeAbelianGroup.of ⟨n, S⟩) := by
      change QuotientAddGroup.mk (FreeAbelianGroup.of (projSigmaMap (unitizationAug D) ⟨n, p⟩)) = _
      congr 2; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hpS))
    have h2 : k0UnitalMap (unitizationAug D)
        (QuotientAddGroup.mk (FreeAbelianGroup.of
          (projSigmaMap (scalarStarHom (Unitization ℂ D)) ⟨n, S⟩))) =
        QuotientAddGroup.mk (FreeAbelianGroup.of ⟨n, S⟩) := by
      change QuotientAddGroup.mk (FreeAbelianGroup.of
        (projSigmaMap (unitizationAug D)
          (projSigmaMap (scalarStarHom (Unitization ℂ D)) ⟨n, S⟩))) = _
      have heq : projSigmaMap (unitizationAug D) (projSigmaMap (scalarStarHom (Unitization ℂ D)) ⟨n, S⟩) = ⟨n, S⟩ :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => unitizationAug_scalar (D := D) (S.1 i j))))
      rw [heq]
    rw [h1, h2]; exact sub_self _⟩

private lemma k0_standard_rep {D : Type u} [NonUnitalCStarAlgebra D] (z : K0 D) :
    ∃ (n : ℕ) (p : {q : Matrix (Fin n) (Fin n) (Unitization ℂ D) // IsStarProjection q})
      (S : {q : Matrix (Fin n) (Fin n) ℂ // IsStarProjection q})
      (hpS : p.1.map (unitizationAug D) = S.1),
      z = k0Diff p S hpS := by
  obtain ⟨x, y, hxy⟩ := k0Unital_diff_rep z.1
  let yc : {q : Matrix (Fin y.1) (Fin y.1) (Unitization ℂ D) // IsStarProjection q} :=
    ⟨1 - y.2.1, isStarProj_compl y.2.2⟩
  let p₀ := projAdd ⟨y.1, yc⟩ x
  let N := y.1 + x.1
  have hz1 : z.1 = k0Cls p₀ - k0Cls ⟨N, ⟨stdProj (Unitization ℂ D) y.1 N,
      isStarProjection_stdProj _ y.1 N⟩⟩ := by
    have hstd : (⟨N, ⟨stdProj (Unitization ℂ D) y.1 N, isStarProjection_stdProj _ y.1 N⟩⟩ :
        ProjSigma (Unitization ℂ D)) =
        projAdd ⟨y.1, ⟨1, isStarProj_one _ _⟩⟩ ⟨x.1, ⟨0, isStarProj_zero _ _⟩⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => ?_)))
      simp only [stdProj, projAdd, blockDiag, Matrix.one_apply, Matrix.zero_apply, Fin.ext_iff]
      by_cases hi : i.1 < y.1 <;> by_cases hj : j.1 < y.1
      · simp [hi, hj]
      · have : i.1 ≠ j.1 := fun h => by omega
        simp [hi, hj, this]
      · simp [hi, hj]
      · simp [hi, hj]
    have hcompl : k0Cls y + k0Cls ⟨y.1, yc⟩ = k0Cls ⟨y.1, ⟨1, isStarProj_one _ _⟩⟩ := (k0Cls_addU y ⟨y.1, yc⟩).symm.trans (k0Cls_of_mvN (mvNEquiv_compl y.2))
    rw [hxy, show k0Cls p₀ = k0Cls ⟨y.1, yc⟩ + k0Cls x from k0Cls_add ⟨y.1, yc⟩ x, hstd, k0Cls_add ⟨y.1, _⟩ ⟨x.1, _⟩, k0Cls_zero, add_zero, ← hcompl]; abel
  have haug_eq : (QuotientAddGroup.mk (FreeAbelianGroup.of
      (projSigmaMap (unitizationAug D) p₀)) : K0Unital ℂ) =
      QuotientAddGroup.mk (FreeAbelianGroup.of
        ⟨N, ⟨stdProj ℂ y.1 N, isStarProjection_stdProj ℂ y.1 N⟩⟩) := by
    have hker : k0UnitalMap (unitizationAug D) z.1 = 0 := z.2
    rw [hz1, map_sub, sub_eq_zero] at hker
    refine hker.trans ?_
    change QuotientAddGroup.mk (FreeAbelianGroup.of (projSigmaMap (unitizationAug D) _)) = _
    congr 2; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
    exact map_stdProj (unitizationAug D).toRingHom y.1 N
  obtain ⟨U, hU⟩ := k0Unital_complex_eq_imp_unitary (Nat.le_add_right y.1 x.1)
    (projSigmaMap (unitizationAug D) p₀).2.2 haug_eq
  let η : ℂ →⋆ₐ[ℂ] Unitization ℂ D := scalarStarHom (Unitization ℂ D)
  let Uη : UnitaryMat (Unitization ℂ D) N := (unitarySigmaMap η ⟨N, U⟩).2
  let p₀q : {q : Matrix (Fin N) (Fin N) (Unitization ℂ D) // IsStarProjection q} := p₀.2
  let p : {q : Matrix (Fin N) (Fin N) (Unitization ℂ D) // IsStarProjection q} :=
    ⟨Uη.1 * p₀q.1 * star Uη.1,
      ⟨by change (Uη.1 * p₀q.1 * star Uη.1) * (Uη.1 * p₀q.1 * star Uη.1) = _; simp only [mul_assoc]; rw [← mul_assoc (star Uη.1), Uη.2.1, one_mul, ← mul_assoc p₀q.1, p₀q.2.isIdempotentElem.eq],
       by change star (Uη.1 * p₀q.1 * star Uη.1) = _; simp [star_mul, mul_assoc, p₀q.2.isSelfAdjoint.star_eq]⟩⟩
  let S : {q : Matrix (Fin N) (Fin N) ℂ // IsStarProjection q} :=
    ⟨stdProj ℂ y.1 N, isStarProjection_stdProj ℂ y.1 N⟩
  have hpS : p.1.map (unitizationAug D) = S.1 := by
    have hmul : ∀ {A B : Matrix (Fin N) (Fin N) (Unitization ℂ D)},
        (A * B).map (unitizationAug D) = A.map (unitizationAug D) * B.map (unitizationAug D) :=
      fun {A B} => Matrix.ext fun i j =>
        RingHom.map_matrix_mul A B i j (unitizationAug D).toRingHom
    have hUη : Uη.1.map (unitizationAug D) = U.1 := by
      ext i j; simp [Uη, unitarySigmaMap, η, unitizationAug_scalar]
    have hsUη : (star Uη.1).map (unitizationAug D) = star U.1 := by
      ext i j
      change unitizationAug D (star (Uη.1 j i)) = star (U.1 j i)
      rw [map_star]; exact congrArg star (congrFun (congrFun hUη j) i)
    change (Uη.1 * p₀q.1 * star Uη.1).map (unitizationAug D) = stdProj ℂ y.1 N
    rw [hmul, hmul, hUη, hsUη]; exact hU
  refine ⟨N, p, S, hpS, Subtype.ext ?_⟩
  change z.1 = k0Cls ⟨N, p⟩ - k0Cls (projSigmaMap η ⟨N, S⟩)
  have hp_eq : k0Cls p₀ = k0Cls ⟨N, p⟩ := k0Cls_of_mvN (k0Cls_unitary_conj Uη p₀q)
  have hS_eq : projSigmaMap η ⟨N, S⟩ =
      ⟨N, ⟨stdProj (Unitization ℂ D) y.1 N, isStarProjection_stdProj _ y.1 N⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (map_stdProj η.toRingHom y.1 N)))
  rw [hz1, hp_eq, hS_eq]

private lemma partial_isom_mul_proj {A : Type u} [CStarAlgebra A] {n : ℕ}
    {v P Q : Matrix (Fin n) (Fin n) A} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hv1 : star v * v = P) (hv2 : v * star v = Q) :
    v * (1 - P) = 0 ∧ (1 - Q) * v = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hzero_of_star_mul_self : ∀ y : Matrix (Fin n) (Fin n) A, star y * y = 0 → y = 0 := by
    intro y hy; ext i j
    have hdiag : ∑ k : Fin n, star (y k j) * y k j = 0 := by
      simpa [Matrix.mul_apply, Matrix.star_apply] using congrFun (congrFun hy j) j
    have hnn : ∀ k : Fin n, (0 : A) ≤ star (y k j) * y k j := fun k => star_mul_self_nonneg _
    have hle : star (y i j) * y i j ≤ 0 := by
      have := Finset.single_le_sum (fun k _ => hnn k) (Finset.mem_univ i)
      rwa [hdiag] at this
    have heq : star (y i j) * y i j = 0 := le_antisymm hle (hnn i)
    have hn := CStarRing.norm_star_mul_self (x := y i j); exact norm_eq_zero.mp (by rw [heq, norm_zero] at hn; nlinarith [norm_nonneg (y i j)])
  constructor
  · apply hzero_of_star_mul_self
    rw [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc (star v), hv1, ← mul_assoc, sub_mul, one_mul, hP.isIdempotentElem.eq,
      sub_self, zero_mul]
  · have h := hzero_of_star_mul_self (star v * (1 - Q)) (by
      rw [star_mul, star_star, star_sub, star_one, hQ.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc v, hv2, ← mul_assoc, sub_mul, one_mul, hQ.isIdempotentElem.eq,
        sub_self, zero_mul])
    have := congrArg star h
    simpa [star_mul, star_sub, star_one, hQ.isSelfAdjoint.star_eq] using this

private lemma k0Diff_eq_zero_imp_unitary {D : Type u} [NonUnitalCStarAlgebra D] {n : ℕ}
    (p : {q : Matrix (Fin n) (Fin n) (Unitization ℂ D) // IsStarProjection q})
    (S : {q : Matrix (Fin n) (Fin n) ℂ // IsStarProjection q})
    (hpS : p.1.map (unitizationAug D) = S.1)
    (h0 : k0Diff p S hpS = 0) :
    ∃ (r : ℕ) (U : UnitaryMat (Unitization ℂ D) ((n + r) + (n + r))),
      U.1.map (unitizationAug D) = 1 ∧
      U.1 * blockDiag (blockDiag p.1 (1 : Matrix (Fin r) (Fin r) _))
          (0 : Matrix (Fin (n + r)) (Fin (n + r)) _) * star U.1 =
        (blockDiag (blockDiag S.1 (1 : Matrix (Fin r) (Fin r) ℂ))
          (0 : Matrix (Fin (n + r)) (Fin (n + r)) ℂ)).map
          (scalarStarHom (Unitization ℂ D)) := by
  let R := Unitization ℂ D
  let η : ℂ →⋆ₐ[ℂ] R := scalarStarHom R
  have hcls : k0Cls ⟨n, p⟩ = k0Cls (projSigmaMap η ⟨n, S⟩) :=
    sub_eq_zero.mp (congrArg Subtype.val h0)
  obtain ⟨w, hw⟩ := (k0Unital_mk_eq_iff _ _).mp hcls
  let r := w.1
  let wc : {q : Matrix (Fin r) (Fin r) R // IsStarProjection q} :=
    ⟨1 - w.2.1, isStarProj_compl w.2.2⟩
  have h1 : MvNEquiv (projAdd (projAdd ⟨n, p⟩ w) ⟨r, wc⟩)
      (projAdd (projAdd (projSigmaMap η ⟨n, S⟩) w) ⟨r, wc⟩) :=
    mvNEquiv_add hw ((mvNSetoid' R).iseqv.1 _)
  have hassoc : ∀ a : ProjSigma R,
      MvNEquiv (projAdd a ⟨r, ⟨1, isStarProj_one _ _⟩⟩) (projAdd (projAdd a w) ⟨r, wc⟩) := fun a => by
    apply Quotient.exact (s := mvNSetoid' R)
    have hwc : Quotient.mk (mvNSetoid' R) (projAdd w ⟨r, wc⟩) =
        Quotient.mk (mvNSetoid' R) ⟨r, ⟨1, isStarProj_one _ _⟩⟩ :=
      Quotient.sound (mvNEquiv_compl w.2)
    change Quotient.mk (mvNSetoid' R) a + Quotient.mk (mvNSetoid' R) ⟨r, ⟨1, _⟩⟩ =
      Quotient.mk (mvNSetoid' R) a + Quotient.mk (mvNSetoid' R) w + Quotient.mk (mvNSetoid' R) ⟨r, wc⟩
    rw [add_assoc, ← hwc]; rfl
  have hmv : MvNEquiv (projAdd ⟨n, p⟩ ⟨r, ⟨1, isStarProj_one _ _⟩⟩)
      (projAdd (projSigmaMap η ⟨n, S⟩) ⟨r, ⟨1, isStarProj_one _ _⟩⟩) :=
    (mvNSetoid' R).iseqv.3 (hassoc ⟨n, p⟩)
      ((mvNSetoid' R).iseqv.3 h1 ((mvNSetoid' R).iseqv.2 (hassoc _)))
  let M := n + r
  obtain ⟨v, hv1, hv2⟩ := hmv
  change Matrix (Fin M) (Fin M) R at v
  let P : Matrix (Fin M) (Fin M) R := blockDiag p.1 1
  let Q : Matrix (Fin M) (Fin M) R := blockDiag (S.1.map η) 1
  have hP : IsStarProjection P := isStarProj_blockDiag p.2 (isStarProj_one _ _)
  have hQ : IsStarProjection Q :=
    isStarProj_blockDiag (projSigmaMap η ⟨n, S⟩).2.2 (isStarProj_one _ _)
  have hv1' : star v * v = P := hv1
  have hv2' : v * star v = Q := hv2
  obtain ⟨hvP, hQv⟩ := partial_isom_mul_proj hP hQ hv1' hv2'
  have hv_mul_P : v * P = v := (sub_eq_zero.mp (by simpa [mul_sub] using hvP)).symm
  have hP_vs : (1 - P) * star v = 0 := by
    simpa [star_mul, star_sub, star_one, hP.isSelfAdjoint.star_eq] using congrArg star hvP
  have hvs_Q : star v * (1 - Q) = 0 := by
    simpa [star_mul, star_sub, star_one, hQ.isSelfAdjoint.star_eq] using congrArg star hQv
  let hfromB_mul := @fromB2_mul R _ M
  let hfromB_star := @fromB2_star R _ M
  let hfromB_diag := @fromB2_diag R _ M
  let U₁ : UnitaryMat R (M + M) :=
    ⟨fromB2 v (1 - Q) (1 - P) (star v), by
      have hPc : (1 - P) * (1 - P) = 1 - P := by simp [mul_sub, sub_mul, hP.isIdempotentElem.eq]
      have hQc : (1 - Q) * (1 - Q) = 1 - Q := by simp [mul_sub, sub_mul, hQ.isIdempotentElem.eq]
      have hPs : star (1 - P) = 1 - P := by simp [star_sub, hP.isSelfAdjoint.star_eq]
      have hQs : star (1 - Q) = 1 - Q := by simp [star_sub, hQ.isSelfAdjoint.star_eq]
      constructor
      · rw [hfromB_star, hfromB_mul, star_star, hPs, hQs, hv1', hPc, hvs_Q, hP_vs, hQv, hvP,
          hQc, hv2']
        simp [hfromB_diag, blockDiag_one]
      · rw [hfromB_star, hfromB_mul, star_star, hPs, hQs, hv2', hQc, hQv, hvP, hP_vs, hvs_Q,
          hPc, hv1']
        simp [hfromB_diag, blockDiag_one]⟩
  have hU₁_conj : U₁.1 * blockDiag P 0 * star U₁.1 = blockDiag Q 0 := by
    have hPs : star (1 - P) = 1 - P := by simp [star_sub, hP.isSelfAdjoint.star_eq]
    have hQs : star (1 - Q) = 1 - Q := by simp [star_sub, hQ.isSelfAdjoint.star_eq]
    have hPP : (1 - P) * P = 0 := by simp [sub_mul, hP.isIdempotentElem.eq]
    rw [← hfromB_diag P 0, ← hfromB_diag Q 0]
    simp only [U₁, hfromB_star, hfromB_mul, star_star, hPs, hQs, hv_mul_P, hvP, hPP, mul_zero, zero_mul, add_zero, hv2']
  -- Normalize scalar part of U₁!
  let S₂ : Matrix (Fin (M + M)) (Fin (M + M)) ℂ :=
    blockDiag (blockDiag S.1 (1 : Matrix (Fin r) (Fin r) ℂ)) 0
  have hQ0_eq : blockDiag Q (0 : Matrix (Fin M) (Fin M) R) = S₂.map η := by
    simp only [S₂, Q, blockDiag_map η, Matrix.map_one η (map_zero η) (map_one η),
      Matrix.map_zero η (map_zero η)]
  have hP0_aug : (blockDiag P (0 : Matrix (Fin M) (Fin M) R)).map (unitizationAug D) = S₂ := by
    simp only [S₂, P, blockDiag_map (unitizationAug D), hpS,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
  have hQ0_aug : (blockDiag Q (0 : Matrix (Fin M) (Fin M) R)).map (unitizationAug D) = S₂ := by
    rw [hQ0_eq]; exact Matrix.ext fun i j => unitizationAug_scalar (D := D) (S₂ i j)
  let W : UnitaryMat ℂ (M + M) := (unitarySigmaMap (unitizationAug D) ⟨M + M, U₁⟩).2
  have hWS : W.1 * S₂ * star W.1 = S₂ := by
    have hmul : ∀ A B : Matrix (Fin (M + M)) (Fin (M + M)) R,
        (A * B).map (unitizationAug D) = A.map (unitizationAug D) * B.map (unitizationAug D) :=
      fun A B => Matrix.ext fun i j =>
        RingHom.map_matrix_mul A B i j (unitizationAug D).toRingHom
    have hst : (star U₁.1).map (unitizationAug D) = star W.1 :=
      Matrix.ext fun i j => map_star (unitizationAug D) (U₁.1 j i)
    have := congrArg (fun X => X.map (unitizationAug D)) hU₁_conj
    rwa [hmul, hmul, hP0_aug, hQ0_aug, hst] at this
  have hWsS : star W.1 * S₂ * W.1 = S₂ := by
    calc star W.1 * S₂ * W.1 = star W.1 * (W.1 * S₂ * star W.1) * W.1 := by rw [hWS]
      _ = S₂ := by simp only [mul_assoc]; rw [W.2.1, mul_one, ← mul_assoc, W.2.1, one_mul]
  let Ws : UnitaryMat ℂ (M + M) := unitaryStar W
  let U : UnitaryMat R (M + M) := k1MulU (unitarySigmaMap η ⟨M + M, Ws⟩).2 U₁
  refine ⟨r, U, ?_, ?_⟩
  · have hmul : U.1.map (unitizationAug D) =
        (Ws.1.map η).map (unitizationAug D) * U₁.1.map (unitizationAug D) :=
      Matrix.ext fun i j => RingHom.map_matrix_mul _ _ i j (unitizationAug D).toRingHom
    have h1' : (Ws.1.map η).map (unitizationAug D) = star W.1 := Matrix.ext fun i j => unitizationAug_scalar (D := D) (Ws.1 i j)
    rw [hmul, h1']; exact W.2.1
  · have hmul_η : ∀ A B : Matrix (Fin (M + M)) (Fin (M + M)) ℂ,
        (A * B).map η = A.map η * B.map η :=
      fun A B => Matrix.ext fun i j => RingHom.map_matrix_mul A B i j η.toRingHom
    have hst_η : star (Ws.1.map η) = W.1.map η := (matrix_map_star η Ws.1).symm.trans (by change (star (star W.1)).map η = _; rw [star_star])
    change (Ws.1.map η * U₁.1) * blockDiag P 0 * star (Ws.1.map η * U₁.1) = S₂.map η
    have hstep : (Ws.1.map η * U₁.1) * blockDiag P 0 * (star U₁.1 * W.1.map η) =
        Ws.1.map η * (U₁.1 * blockDiag P 0 * star U₁.1) * W.1.map η := by simp only [mul_assoc]
    rw [star_mul, hst_η, hstep, hU₁_conj, hQ0_eq, ← hmul_η, ← hmul_η]
    exact congrArg (fun X => X.map η) hWsS

private lemma mvNEquiv_of_proj_path {D : Type u} [NonUnitalCStarAlgebra D] {n : ℕ}
    (γ : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ D)))
    (hproj : ∀ t, IsStarProjection (γ t)) :
    MvNEquiv ⟨n, ⟨γ 0, hproj 0⟩⟩ ⟨n, ⟨γ 1, hproj 1⟩⟩ := by
  obtain ⟨M, hM⟩ := (isCompact_range γ.continuous).isBounded.exists_norm_le
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  have hbd : ∀ t, ‖γ t‖ ≤ M' := fun t => (hM _ (Set.mem_range_self t)).trans (le_max_left M 0)
  let δ : ℝ := min (1 / 4) (1 / (20 * (1 + 2 * M')))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have huc := CompactSpace.uniformContinuous_of_continuous γ.continuous
  obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (one_div_pos.mpr hε) hN
    exact_mod_cast this
  let pt : ℕ → unitInterval := fun k =>
    ⟨min ((k : ℝ) / N) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have hstep : ∀ k : ℕ, MvNEquiv ⟨n, ⟨γ (pt k), hproj _⟩⟩ ⟨n, ⟨γ (pt (k + 1)), hproj _⟩⟩ := by
    intro k
    have hdist : dist (pt (k + 1)) (pt k) < ε := by
      change |min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1| < ε
      have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
      have hdiff : min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1 ≤ 1 / N := by
        have hstep1 : (((k + 1 : ℕ) : ℝ) / N) - (k : ℝ) / N = 1 / N := by push_cast; ring
        have h1N : 0 ≤ (1 : ℝ) / N := by positivity
        rcases le_total (((k + 1 : ℕ) : ℝ) / N) 1 with h1 | h1
        · rw [min_eq_left h1, min_eq_left (hle.trans h1), hstep1]
        · rw [min_eq_right h1]
          rcases le_total ((k : ℝ) / N) 1 with h2 | h2
          · rw [min_eq_left h2]; linarith
          · rw [min_eq_right h2, sub_self]; exact h1N
      have hnn : 0 ≤ min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1 :=
        sub_nonneg.mpr (min_le_min_right 1 hle)
      rw [abs_of_nonneg hnn]
      refine lt_of_le_of_lt hdiff ?_
      rwa [one_div_lt (by exact_mod_cast hN_pos : (0 : ℝ) < N) hε]
    have hn : ‖γ (pt (k + 1)) - γ (pt k)‖ ≤ δ := by
      rw [← dist_eq_norm]; exact (hclose hdist).le
    obtain ⟨hu1, hu2, hconj, _, _⟩ :=
      nagyTrans_props (hproj (pt (k + 1))) (hproj (pt k)) hM' (hbd (pt k)) hn
    let U : UnitaryMat (Unitization ℂ D) n := ⟨nagyTrans (γ (pt (k + 1))) (γ (pt k)), hu1, hu2⟩
    refine ⟨U.1 * γ (pt k), ?_, ?_⟩
    · change star (U.1 * γ (pt k)) * (U.1 * γ (pt k)) = γ (pt k)
      rw [star_mul, (hproj (pt k)).isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (star U.1) U.1, hu1, one_mul, (hproj (pt k)).isIdempotentElem.eq]
    · change (U.1 * γ (pt k)) * star (U.1 * γ (pt k)) = γ (pt (k + 1))
      rw [star_mul, (hproj (pt k)).isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc U.1, (hproj (pt k)).isIdempotentElem.eq]; exact hconj
  have hchain : ∀ k : ℕ, MvNEquiv ⟨n, ⟨γ (pt 0), hproj _⟩⟩ ⟨n, ⟨γ (pt k), hproj _⟩⟩ :=
    fun k => Nat.rec ((mvNSetoid' _).iseqv.1 _) (fun m ih => (mvNSetoid' _).iseqv.trans ih (hstep m)) k
  have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt])
  have hptN : pt N = 1 := Subtype.ext (by
    simp [pt, div_self (show (N : ℝ) ≠ 0 by exact_mod_cast hN_pos.ne')])
  have res := hchain N
  rwa [hpt0, hptN] at res

open OMA.S_mo_98078
open scoped Matrix.Norms.Operator

private lemma continuous_unitizationMap {D₁ D₂ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    {φ : D₁ →⋆ₙₐ[ℂ] D₂} (hφ : Continuous φ) :
    Continuous (unitizationMap φ) :=
  Continuous.add
    ((continuous_algebraMap ℂ (Unitization ℂ D₂)).comp Unitization.continuous_fst)
    (Unitization.continuous_inr.comp (hφ.comp Unitization.continuous_snd))

private lemma unitizationMap_fst {D₁ D₂ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) (x : Unitization ℂ D₁) :
    (unitizationMap φ x).fst = x.fst := by
  change (algebraMap ℂ (Unitization ℂ D₂) x.fst + (φ x.snd : Unitization ℂ D₂)).fst = x.fst
  rw [Unitization.fst_add, unitization_algMap_fst, Unitization.fst_inr ℂ, add_zero]

private lemma unitizationMap_snd {D₁ D₂ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) (x : Unitization ℂ D₁) :
    (unitizationMap φ x).snd = φ x.snd := by
  change (algebraMap ℂ (Unitization ℂ D₂) x.fst + (φ x.snd : Unitization ℂ D₂)).snd = φ x.snd
  rw [Unitization.snd_add, unitization_algMap_snd, Unitization.snd_inr ℂ, zero_add]

private lemma unitization_eq_inl_add_inr {D : Type u} [NonUnitalCStarAlgebra D]
    (x : Unitization ℂ D) :
    x = algebraMap ℂ (Unitization ℂ D) x.fst + (x.snd : Unitization ℂ D) := by
  apply Unitization.ext
  · rw [Unitization.fst_add, unitization_algMap_fst, Unitization.fst_inr ℂ, add_zero]
  · rw [Unitization.snd_add, unitization_algMap_snd, Unitization.snd_inr ℂ, zero_add]

private lemma unitizationMap_injective {D₁ D₂ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    {φ : D₁ →⋆ₙₐ[ℂ] D₂} (hφ : Function.Injective φ) :
    Function.Injective (unitizationMap φ) := fun x y h => by
  apply Unitization.ext
  · have := congrArg (fun z => z.fst) h
    rwa [unitizationMap_fst, unitizationMap_fst] at this
  · apply hφ
    have := congrArg (fun z => z.snd) h
    rwa [unitizationMap_snd, unitizationMap_snd] at this

private structure ExactContractibleData (J E Q : Type u)
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q] where
  ι : J →⋆ₙₐ[ℂ] E
  π : E →⋆ₙₐ[ℂ] Q
  hι_isom : Isometry ι
  hπ_cont : Continuous π
  hπ_surj : Function.Surjective π
  hexact : ∀ e : E, π e = 0 ↔ ∃ j : J, ι j = e
  hpath_lift : ∀ a : C(unitInterval, Q), a 0 = 0 → a 1 = 0 →
    ∃ b : C(unitInterval, E), b 0 = 0 ∧ b 1 = 0 ∧ ∀ t, π (b t) = a t
  Φ : unitInterval → (Q →⋆ₙₐ[ℂ] Q)
  hΦ_cont : Continuous (fun p : unitInterval × Q => Φ p.1 p.2)
  hΦ0 : ∀ q : Q, Φ 0 q = q
  hΦ1 : ∀ q : Q, Φ 1 q = 0

private lemma ec_joint_cont_unitization {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) :
    Continuous (fun p : unitInterval × Unitization ℂ Q => unitizationMap (d.Φ p.1) p.2) := by
  have heq : (fun p : unitInterval × Unitization ℂ Q => unitizationMap (d.Φ p.1) p.2) =
      fun p => algebraMap ℂ (Unitization ℂ Q) p.2.fst +
        (d.Φ p.1 p.2.snd : Unitization ℂ Q) := funext fun _ => rfl
  rw [heq]
  exact Continuous.add
    ((continuous_algebraMap ℂ _).comp (Unitization.continuous_fst.comp continuous_snd))
    (Unitization.continuous_inr.comp
      (d.hΦ_cont.comp (continuous_fst.prodMk (Unitization.continuous_snd.comp continuous_snd))))

private lemma ec_lift_skew {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) {n : ℕ}
    {a : Matrix (Fin n) (Fin n) (Unitization ℂ Q)}
    (ha_skew : star a = -a) (ha_aug : a.map (unitizationAug Q) = 0) :
    ∃ b : Matrix (Fin n) (Fin n) (Unitization ℂ E),
      star b = -b ∧ b.map (unitizationAug E) = 0 ∧ b.map (unitizationMap d.π) = a := by
  choose pre hpre using d.hπ_surj
  let b₀ : Matrix (Fin n) (Fin n) (Unitization ℂ E) :=
    fun i j => (pre (a i j).snd : Unitization ℂ E)
  let b : Matrix (Fin n) (Fin n) (Unitization ℂ E) := ((2 : ℂ)⁻¹) • (b₀ - star b₀)
  have hb₀_map : b₀.map (unitizationMap d.π) = a := Matrix.ext fun i j => by
    have hfst : (a i j).fst = 0 := congrFun (congrFun ha_aug i) j
    refine Unitization.ext ?_ ?_
    · exact (unitizationMap_fst d.π (b₀ i j)).trans ((Unitization.fst_inr ℂ _).trans hfst.symm)
    · exact (unitizationMap_snd d.π (b₀ i j)).trans ((congrArg d.π (Unitization.snd_inr ℂ _)).trans (hpre _))
  refine ⟨b, ?_, ?_, ?_⟩
  · dsimp only [b]; rw [star_smul, Complex.star_def, map_inv₀, map_ofNat, star_sub, star_star, ← smul_neg, neg_sub]
  · refine Matrix.ext fun i j => ?_
    change (unitizationAug E) (((2 : ℂ)⁻¹) • (b₀ i j - star (b₀ j i))) = 0
    have hf0 : ∀ p q, (unitizationAug E) (b₀ p q) = 0 := fun p q => Unitization.fst_inr ℂ (pre (a p q).snd)
    rw [map_smul, map_sub, map_star, hf0, hf0, star_zero, sub_zero, smul_zero]
  · have hst : (star b₀).map (unitizationMap d.π) = star a := by
      rw [← hb₀_map]; exact Matrix.ext fun i j => map_star (unitizationMap d.π) (b₀ j i)
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun hb₀_map i) j
    have h2 := congrFun (congrFun hst i) j
    have h3 := congrFun (congrFun ha_skew i) j
    change (unitizationMap d.π) (((2 : ℂ)⁻¹) • (b₀ i j - (star b₀) i j)) = a i j
    rw [map_smul, map_sub]
    change ((2 : ℂ)⁻¹) • ((b₀.map (unitizationMap d.π)) i j - ((star b₀).map (unitizationMap d.π)) i j) = a i j
    rw [h1, h2, h3, Matrix.neg_apply, sub_neg_eq_add, ← two_smul ℂ (a i j), smul_smul,
      inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]

private lemma ec_lift_skew_path {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) {n : ℕ}
    (a : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ Q)))
    (ha_skew : ∀ t, star (a t) = -a t)
    (ha_aug : ∀ t, (a t).map (unitizationAug Q) = 0)
    (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    ∃ b : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ E)),
      b 0 = 0 ∧ b 1 = 0 ∧ (∀ t, star (b t) = -b t) ∧
      (∀ t, (b t).map (unitizationAug E) = 0) ∧
      (∀ t, (b t).map (unitizationMap d.π) = a t) := by
  have hentry : ∀ i j : Fin n, ∃ bij : C(unitInterval, E),
      bij 0 = 0 ∧ bij 1 = 0 ∧ ∀ t, d.π (bij t) = (a t i j).snd := fun i j => by
    let aij : C(unitInterval, Q) :=
      ⟨fun t => (a t i j).snd,
        Unitization.continuous_snd.comp
          ((continuous_apply j).comp ((continuous_apply i).comp a.continuous))⟩
    exact d.hpath_lift aij (by simp [aij, ha0]) (by simp [aij, ha1])
  choose bij hb0 hb1 hbπ using hentry
  let b₀ : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ E)) :=
    ⟨fun t i j => (bij i j t : Unitization ℂ E),
      continuous_pi fun i => continuous_pi fun j =>
        Unitization.continuous_inr.comp (bij i j).continuous⟩
  let b : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ E)) :=
    ⟨fun t => ((2 : ℂ)⁻¹) • (b₀ t - star (b₀ t)),
      (b₀.continuous.sub (continuous_star.comp b₀.continuous)).const_smul ((2 : ℂ)⁻¹)⟩
  have hb₀_map : ∀ t, (b₀ t).map (unitizationMap d.π) = a t := fun t => Matrix.ext fun i j => by
    have hfst : (a t i j).fst = 0 := congrFun (congrFun (ha_aug t) i) j
    refine Unitization.ext ?_ ?_
    · exact (unitizationMap_fst d.π (b₀ t i j)).trans ((Unitization.fst_inr ℂ _).trans hfst.symm)
    · exact (unitizationMap_snd d.π (b₀ t i j)).trans ((congrArg d.π (Unitization.snd_inr ℂ _)).trans (hbπ i j t))
  refine ⟨b, ?_, ?_, ?_, ?_, ?_⟩
  · have : b₀ 0 = 0 := Matrix.ext fun i j => by change (((bij i j) 0 : E) : Unitization ℂ E) = 0; simp [hb0]
    simp [b, this]
  · have : b₀ 1 = 0 := Matrix.ext fun i j => by change (((bij i j) 1 : E) : Unitization ℂ E) = 0; simp [hb1]
    simp [b, this]
  · intro t; dsimp only [b, ContinuousMap.coe_mk]; rw [star_smul, Complex.star_def, map_inv₀, map_ofNat, star_sub, star_star, ← smul_neg, neg_sub]
  · intro t; refine Matrix.ext fun i j => ?_
    change (unitizationAug E) (((2 : ℂ)⁻¹) • (b₀ t i j - star (b₀ t j i))) = 0
    have hf0 : ∀ p q, (unitizationAug E) (b₀ t p q) = 0 := fun p q => Unitization.fst_inr ℂ ((bij p q) t)
    rw [map_smul, map_sub, map_star, hf0, hf0, star_zero, sub_zero, smul_zero]
  · intro t
    have hst : (star (b₀ t)).map (unitizationMap d.π) = star (a t) := by
      rw [← hb₀_map t]; exact Matrix.ext fun i j => map_star (unitizationMap d.π) (b₀ t j i)
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun (hb₀_map t) i) j
    have h2 := congrFun (congrFun hst i) j
    have h3 := congrFun (congrFun (ha_skew t) i) j
    change (unitizationMap d.π) (((2 : ℂ)⁻¹) • (b₀ t i j - (star (b₀ t)) i j)) = a t i j
    rw [map_smul, map_sub]
    change ((2 : ℂ)⁻¹) • (((b₀ t).map (unitizationMap d.π)) i j - ((star (b₀ t)).map (unitizationMap d.π)) i j) = a t i j
    rw [h1, h2, h3, Matrix.neg_apply, sub_neg_eq_add, ← two_smul ℂ (a t i j), smul_smul,
      inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]

private lemma ec_preimage_matrix {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (Unitization ℂ E)}
    {S : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.map (unitizationMap d.π) = S.map (scalarStarHom (Unitization ℂ Q))) :
    ∃ L : Matrix (Fin n) (Fin n) (Unitization ℂ J),
      L.map (unitizationMap d.ι) = M ∧ L.map (unitizationAug J) = S := by
  have hentry : ∀ i j : Fin n, ∃ l : Unitization ℂ J,
      unitizationMap d.ι l = M i j ∧ l.fst = S i j := fun i j => by
    have hij := congrFun (congrFun hM i) j
    have hfst : (M i j).fst = S i j := by
      have := congrArg (fun z => z.fst) hij
      simpa [unitizationMap_fst, unitization_algMap_fst, scalarStarHom_apply] using this
    have hsnd : d.π (M i j).snd = 0 := by
      have := congrArg (fun z => z.snd) hij
      simpa [unitizationMap_snd, unitization_algMap_snd, scalarStarHom_apply] using this
    obtain ⟨j₀, hj₀⟩ := (d.hexact _).mp hsnd
    refine ⟨algebraMap ℂ _ (S i j) + (j₀ : Unitization ℂ J), ?_, ?_⟩
    · apply Unitization.ext
      · simp [unitizationMap_fst, unitization_algMap_fst,
          hfst]
      · simp [unitizationMap_snd, unitization_algMap_snd,
          hj₀]
    · simp [unitization_algMap_fst]
  choose L hL1 hL2 using hentry
  exact ⟨L, Matrix.ext hL1, Matrix.ext hL2⟩

private lemma ec_preimage_matrix_path {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) {n : ℕ}
    (M : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ E)))
    (S : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ t, (M t).map (unitizationMap d.π) = S.map (scalarStarHom (Unitization ℂ Q))) :
    ∃ L : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ J)),
      ∀ t, (L t).map (unitizationMap d.ι) = M t := by
  have hex : ∀ t, ∃ Lt : Matrix (Fin n) (Fin n) (Unitization ℂ J),
      Lt.map (unitizationMap d.ι) = M t := fun t =>
    let ⟨Lt, hLt, _⟩ := ec_preimage_matrix d (hM t); ⟨Lt, hLt⟩
  choose L hL using hex
  refine ⟨⟨L, continuous_pi fun i => continuous_pi fun j => ?_⟩, hL⟩
  have hMi : Continuous (fun t => M t i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp M.continuous)
  have hfst_c : Continuous (fun t => (L t i j).fst) := by
    have : (fun t => (L t i j).fst) = fun t => (M t i j).fst := funext fun t => by
      have h := congrArg (fun z => z.fst) (congrFun (congrFun (hL t) i) j)
      simpa [unitizationMap_fst] using h
    rw [this]; exact Unitization.continuous_fst.comp hMi
  have hsnd_c : Continuous (fun t => (L t i j).snd) := by
    rw [d.hι_isom.isUniformInducing.isInducing.continuous_iff]
    have : (d.ι ∘ fun t => (L t i j).snd) = fun t => (M t i j).snd := funext fun t => by
      change d.ι (L t i j).snd = (M t i j).snd
      exact (unitizationMap_snd d.ι (L t i j)).symm.trans
        (congrArg (fun z : Unitization ℂ E => z.snd) (congrFun (congrFun (hL t) i) j))
    rw [this]; exact Unitization.continuous_snd.comp hMi
  have hdecomp : (fun t => L t i j) =
      fun t => algebraMap ℂ _ (L t i j).fst + ((L t i j).snd : Unitization ℂ J) :=
    funext fun t => unitization_eq_inl_add_inr (L t i j)
  rw [hdecomp]
  exact ((continuous_algebraMap ℂ _).comp hfst_c).add (Unitization.continuous_inr.comp hsnd_c)

private lemma list_prod_exp_props {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) {n : ℕ} :
    ∀ (bs : List (Matrix (Fin n) (Fin n) (Unitization ℂ E))),
      (∀ b ∈ bs, star b = -b ∧ b.map (unitizationAug E) = 0) →
      ∃ W : UnitaryMat (Unitization ℂ E) n,
        Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ E) n) W ∧
        W.1 = (bs.map NormedSpace.exp).prod ∧
        W.1.map (unitizationMap d.π) =
          (bs.map (fun b => NormedSpace.exp (b.map (unitizationMap d.π)))).prod
  | [], _ => ⟨⟨1, by simp⟩, Joined.refl _, rfl,
      Matrix.map_one (unitizationMap d.π) (map_zero _) (map_one _)⟩
  | b :: bs, hbs => by
      obtain ⟨hb_sk, _⟩ := hbs b List.mem_cons_self
      obtain ⟨W', hJ', hW', hmap'⟩ :=
        list_prod_exp_props d bs (fun x hx => hbs x (List.mem_cons_of_mem b hx))
      let eb : UnitaryMat (Unitization ℂ E) n := ⟨NormedSpace.exp b, exp_skew_unitary hb_sk⟩
      have hJ_eb : Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ E) n) eb := ⟨{
        toFun := fun t => ⟨NormedSpace.exp ((t.1 : ℂ) • b), exp_skew_unitary (by
          simp [star_smul, hb_sk, smul_neg])⟩
        continuous_toFun := Continuous.subtype_mk
          (continuous_exp_banach.comp
            ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const)) _
        source' := Subtype.ext (by simp [NormedSpace.exp_zero])
        target' := Subtype.ext (by simp [eb]) }⟩
      obtain ⟨γ₁⟩ := hJ_eb
      obtain ⟨γ₂⟩ := hJ'
      refine ⟨k1MulU eb W', ⟨{
        toFun := fun t => k1MulU (γ₁.toContinuousMap t) (γ₂.toContinuousMap t)
        continuous_toFun := Continuous.subtype_mk
          ((continuous_subtype_val.comp γ₁.continuous).mul
            (continuous_subtype_val.comp γ₂.continuous)) _
        source' := Subtype.ext (by simp [k1MulU])
        target' := Subtype.ext (by simp [k1MulU]) }⟩,
        by simp [k1MulU, eb, hW'], ?_⟩
      have hmul : (eb.1 * W'.1).map (unitizationMap d.π) =
          eb.1.map (unitizationMap d.π) * W'.1.map (unitizationMap d.π) :=
        Matrix.ext fun i j => RingHom.map_matrix_mul _ _ i j (unitizationMap d.π).toRingHom
      simp only [k1MulU, hmul, eb, map_exp_matrix (unitizationMap d.π)
        (continuous_unitizationMap d.hπ_cont), hmap', List.map_cons, List.prod_cons]

private lemma list_prod_exp_path {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) {n : ℕ} :
    ∀ (bs : List C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ E))),
      (∀ b ∈ bs, b 0 = 0 ∧ b 1 = 0 ∧ ∀ t, star (b t) = -b t) →
      ∃ δ : C(unitInterval, UnitaryMat (Unitization ℂ E) n),
        (δ 0).1 = 1 ∧ (δ 1).1 = 1 ∧
        ∀ t, ((δ t).1).map (unitizationMap d.π) =
          (bs.map (fun b => NormedSpace.exp ((b t).map (unitizationMap d.π)))).prod
  | [], _ => ⟨⟨fun _ => ⟨1, by simp⟩, continuous_const⟩, rfl, rfl,
      fun _ => Matrix.map_one (unitizationMap d.π) (map_zero _) (map_one _)⟩
  | b :: bs, hbs => by
      obtain ⟨hb0, hb1, hbsk⟩ := hbs b List.mem_cons_self
      obtain ⟨δ', hδ0, hδ1, hmap'⟩ :=
        list_prod_exp_path d bs (fun x hx => hbs x (List.mem_cons_of_mem b hx))
      let eb : C(unitInterval, UnitaryMat (Unitization ℂ E) n) :=
        ⟨fun t => ⟨NormedSpace.exp (b t), exp_skew_unitary (hbsk t)⟩,
          Continuous.subtype_mk (continuous_exp_banach.comp b.continuous) _⟩
      refine ⟨⟨fun t => k1MulU (eb t) (δ' t),
        Continuous.subtype_mk
          ((continuous_subtype_val.comp eb.continuous).mul
            (continuous_subtype_val.comp δ'.continuous)) _⟩,
        by change NormedSpace.exp (b 0) * (δ' 0).1 = 1; rw [hb0, NormedSpace.exp_zero, one_mul, hδ0],
        by change NormedSpace.exp (b 1) * (δ' 1).1 = 1; rw [hb1, NormedSpace.exp_zero, one_mul, hδ1],
        fun t => ?_⟩
      have hmul : ((eb t).1 * (δ' t).1).map (unitizationMap d.π) =
          (eb t).1.map (unitizationMap d.π) * (δ' t).1.map (unitizationMap d.π) :=
        Matrix.ext fun i j => RingHom.map_matrix_mul _ _ i j (unitizationMap d.π).toRingHom
      change ((eb t).1 * (δ' t).1).map (unitizationMap d.π) = _
      rw [hmul, hmap' t, List.map_cons, List.prod_cons]
      exact congrArg (· * _) (map_exp_matrix (unitizationMap d.π) (continuous_unitizationMap d.hπ_cont) (b t))

private lemma step_pt_dist {N : ℕ} (hN_pos : 0 < N) {ε : ℝ} (hε : 0 < ε) (hN : 1 / ε < N)
    (k : ℕ) :
    let pt : ℕ → unitInterval := fun j =>
      ⟨min ((j : ℝ) / N) 1, ⟨by positivity, min_le_right _ _⟩⟩
    dist (pt k) (pt (k + 1)) < ε := by
  intro pt
  rw [dist_comm]
  change |min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1| < ε
  have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
  have hdiff : min (((k + 1 : ℕ) : ℝ) / N) 1 - min ((k : ℝ) / N) 1 ≤ 1 / N := by
    push_cast
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    have hstep : ((k : ℝ) + 1) / N - (k : ℝ) / N = 1 / N := by rw [add_div, add_sub_cancel_left]
    have h1N : 0 ≤ (1 : ℝ) / N := by positivity
    cases le_total (((k : ℝ) + 1) / N) 1 with
    | inl h1 => rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
    | inr h1 =>
        rw [min_eq_right h1]
        cases le_total ((k : ℝ) / N) 1 with
        | inl h2 => rw [min_eq_left h2]; linarith
        | inr h2 => rw [min_eq_right h2, sub_self]; exact h1N
  rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right 1 hle))]
  refine lt_of_le_of_lt hdiff ?_
  rwa [one_div_lt (by exact_mod_cast hN_pos) hε]

private lemma ec_k1_injective {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) :
    Function.Injective (k1Map d.ι d.hι_isom.continuous) := by
  have hΦu_cont := ec_joint_cont_unitization d
  have hι_inj := unitizationMap_injective d.hι_isom.injective
  have haug_comp : ∀ {D₁ D₂ : Type u} [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
      (φ : D₁ →⋆ₙₐ[ℂ] D₂) {n : ℕ} (A : Matrix (Fin n) (Fin n) (Unitization ℂ D₁)),
      (A.map (unitizationMap φ)).map (unitizationAug D₂) = A.map (unitizationAug D₁) :=
    fun {_ _ _ _} φ {_} A => Matrix.ext fun i j => unitizationMap_fst φ (A i j)
  · -- Injectivity of k1Map d.ι
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, w, hw_aug, hwz⟩ := k1_surj_norm z
    have hz_eq : z = (k1ToQuot J).symm (Quotient.mk (k1Setoid _) ⟨n, w⟩) := by
      rw [← hwz, AddEquiv.symm_apply_apply]
    have himg0 : Quotient.mk (k1Setoid (Unitization ℂ E))
        (unitarySigmaMap (unitizationMap d.ι) ⟨n, w⟩) = 0 := by
      exact (k1ToQuot_map d.ι d.hι_isom.continuous ⟨n, w⟩).symm.trans (by rw [← hz_eq, hz, map_zero])
    obtain ⟨N, hnN, ⟨γ⟩⟩ := (k1_zero_iff _).mp himg0
    let wN : UnitaryMat (Unitization ℂ J) N := stabilizeU hnN w
    have hwN_aug : wN.1.map (unitizationAug J) = 1 := by
      ext i j; simp only [wN, stabilizeU, stabilizeMat, Matrix.map_apply, Matrix.one_apply]
      by_cases hi : i.1 < n
      · by_cases hj : j.1 < n
        · simp only [hi, hj, ↓reduceDIte]
          simpa [Matrix.map_apply, Matrix.one_apply, Fin.ext_iff] using
            congrFun (congrFun hw_aug ⟨i.1, hi⟩) ⟨j.1, hj⟩
        · have hne : i ≠ j := fun h => hj (h ▸ hi)
          simp [hi, hj, hne]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hi, hij]
    have hγ1 : γ 1 = (unitarySigmaMap (unitizationMap d.ι) ⟨N, wN⟩).2 := by
      refine Subtype.ext ((congrArg Subtype.val γ.target).trans (Matrix.ext fun i j => ?_))
      simp only [wN, stabilizeU, stabilizeMat, unitarySigmaMap, Matrix.map_apply]
      by_cases hi : i.1 < n
      · by_cases hj : j.1 < n <;> simp [hi, hj]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hi, hij]
    -- Normalize scalar part of γ
    let ηE : ℂ →⋆ₐ[ℂ] Unitization ℂ E := scalarStarHom (Unitization ℂ E)
    let γ₀ : C(unitInterval, UnitaryMat (Unitization ℂ E) N) :=
      ⟨fun t =>
        let σ := (γ t).1.map (unitizationAug E)
        have hσu : star σ * σ = 1 ∧ σ * star σ = 1 :=
          (unitarySigmaMap (unitizationAug E) ⟨N, γ t⟩).2.2
        let σs : UnitaryMat ℂ N :=
          ⟨star σ, by rw [star_star]; exact hσu.2, by rw [star_star]; exact hσu.1⟩
        k1MulU (γ t) (unitarySigmaMap ηE ⟨N, σs⟩).2,
       Continuous.subtype_mk
        ((continuous_subtype_val.comp γ.continuous).mul
          ((continuous_map_matrix (continuous_algebraMap ℂ _) N).comp
            (continuous_star.comp
              ((continuous_map_matrix Unitization.continuous_fst N).comp
                (continuous_subtype_val.comp γ.continuous))))) _⟩
    have hγ₀_aug : ∀ t, (γ₀ t).1.map (unitizationAug E) = 1 := fun t => by
      change ((γ t).1 * ((star ((γ t).1.map (unitizationAug E))).map ηE)).map (unitizationAug E) = 1
      rw [matrix_map_mul]
      have : ((star ((γ t).1.map (unitizationAug E))).map ηE).map (unitizationAug E) =
          star ((γ t).1.map (unitizationAug E)) := by
        ext i j; simp [ηE, unitizationAug_scalar]
      rw [this]; exact (unitarySigmaMap (unitizationAug E) ⟨N, γ t⟩).2.2.2
    have hγ₀_0 : (γ₀ 0).1 = 1 := by
      change (γ 0).1 * (star ((γ 0).1.map (unitizationAug E))).map ηE = 1
      have h0 : (γ 0).1 = 1 := congrArg Subtype.val γ.source
      simp [Matrix.map_one _ (map_zero _) (map_one _)]
    have hγ₀_1 : (γ₀ 1).1 = wN.1.map (unitizationMap d.ι) := by
      change (γ 1).1 * (star ((γ 1).1.map (unitizationAug E))).map ηE = _
      have h1 : (γ 1).1 = wN.1.map (unitizationMap d.ι) := congrArg Subtype.val hγ1
      rw [h1, haug_comp, hwN_aug, star_one, Matrix.map_one ηE (map_zero _) (map_one _), mul_one]
    -- Define square homotopy v : I × I → UnitaryMat (Unitization ℂ Q) N
    let v : C(unitInterval × unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ Q)) :=
      ⟨fun st => ((γ₀ st.2).1.map (unitizationMap d.π)).map (unitizationMap (d.Φ st.1)),
        continuous_pi fun i => continuous_pi fun j =>
          hΦu_cont.comp (continuous_fst.prodMk
            ((continuous_unitizationMap d.hπ_cont).comp
              ((continuous_apply j).comp ((continuous_apply i).comp
                ((continuous_subtype_val : Continuous
                  (Subtype.val : UnitaryMat (Unitization ℂ E) N →
                    Matrix (Fin N) (Fin N) (Unitization ℂ E))).comp
                  (γ₀.continuous.comp continuous_snd))))))⟩
    have hv_unit : ∀ st, star (v st) * v st = 1 ∧ v st * star (v st) = 1 := fun st =>
      (unitarySigmaMap (unitizationMap (d.Φ st.1))
        (unitarySigmaMap (unitizationMap d.π) ⟨N, γ₀ st.2⟩)).2.2
    have hv_aug : ∀ st, (v st).map (unitizationAug Q) = 1 := fun st => by
      change (((γ₀ st.2).1.map (unitizationMap d.π)).map
        (unitizationMap (d.Φ st.1))).map (unitizationAug Q) = 1
      rw [haug_comp, haug_comp, hγ₀_aug]
    have hv_t0 : ∀ s, v (s, 0) = 1 := fun s => by
      change ((γ₀ 0).1.map _).map _ = 1
      simp [hγ₀_0, Matrix.map_one _ (map_zero _) (map_one _)]
    have hv_t1 : ∀ s, v (s, 1) = 1 := fun s => by
      have hπ1 : (γ₀ 1).1.map (unitizationMap d.π) = 1 := by
        rw [hγ₀_1]
        refine Matrix.ext fun i j => ?_
        have hπi : d.π (d.ι (wN.1 i j).snd) = 0 := (d.hexact _).mpr ⟨_, rfl⟩
        have hfst : (wN.1 i j).fst = (if i = j then (1 : ℂ) else 0) :=
          congrFun (congrFun hwN_aug i) j
        exact Unitization.ext
          (by simp [unitizationMap_fst, hfst, Matrix.one_apply,
                apply_ite (fun z : Unitization ℂ Q => z.fst)])
          (by simp [unitizationMap_snd, hπi, Matrix.one_apply,
                apply_ite (fun z : Unitization ℂ Q => z.snd)])
      change ((γ₀ 1).1.map _).map _ = 1
      rw [hπ1, Matrix.map_one _ (map_zero _) (map_one _)]
    have hv_s0 : ∀ t, v (0, t) = (γ₀ t).1.map (unitizationMap d.π) := fun t =>
      Matrix.ext fun i j => Unitization.ext (by simp [v, unitizationMap_fst])
        (by simp [v, unitizationMap_snd, d.hΦ0])
    have hv_s1 : ∀ t, v (1, t) = 1 := fun t =>
      Matrix.ext fun i j => Unitization.ext
        (by have hfst : ((γ₀ t).1 i j).fst = (if i = j then (1 : ℂ) else 0) :=
              congrFun (congrFun (hγ₀_aug t) i) j
            simp [v, unitizationMap_fst, hfst, Matrix.one_apply,
              apply_ite (fun z : Unitization ℂ Q => z.fst)])
        (by simp [v, unitizationMap_snd, d.hΦ1, Matrix.one_apply,
              apply_ite (fun z : Unitization ℂ Q => z.snd)])
    -- Uniform continuity of v and star ∘ v on I × I
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ st, ‖v st‖ ≤ M ∧ ‖star (v st)‖ ≤ M := by
      obtain ⟨M₁, hM₁⟩ := (isCompact_range v.continuous).isBounded.exists_norm_le
      obtain ⟨M₂, hM₂⟩ :=
        (isCompact_range (continuous_star.comp v.continuous)).isBounded.exists_norm_le
      exact ⟨max 1 (max M₁ M₂), fun st =>
        ⟨(hM₁ _ (Set.mem_range_self st)).trans ((le_max_left _ _).trans (le_max_right _ _)),
         (hM₂ _ (Set.mem_range_self st)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
    let M' : ℝ := max 1 M
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    have huc1 := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous v.continuous) (1 / (5 * M')) (by positivity)
    have huc2 := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_star.comp v.continuous))
      (1 / (5 * M')) (by positivity)
    obtain ⟨ε₁, hε₁, hc₁⟩ := huc1
    obtain ⟨ε₂, hε₂, hc₂⟩ := huc2
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hK_pos : 0 < K := by
      have : (0 : ℝ) < K := lt_trans (one_div_pos.mpr hε) hK; exact_mod_cast this
    let pt : ℕ → unitInterval := fun k =>
      ⟨min ((k : ℝ) / K) 1, ⟨by positivity, min_le_right _ _⟩⟩
    have hstep_lift : ∀ k : ℕ,
        ∃ b : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ E)),
          b 0 = 0 ∧ b 1 = 0 ∧ (∀ t, star (b t) = -b t) ∧
          (∀ t, NormedSpace.exp ((b t).map (unitizationMap d.π)) =
            v (pt k, t) * star (v (pt (k + 1), t))) := fun k => by
      let uk : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ Q)) :=
        ⟨fun t => v (pt k, t) * star (v (pt (k + 1), t)),
          (v.continuous.comp (continuous_const.prodMk continuous_id)).mul
            (continuous_star.comp (v.continuous.comp (continuous_const.prodMk continuous_id)))⟩
      have hd_pt : ∀ t : unitInterval, dist (pt k, t) (pt (k + 1), t) < ε := fun t => by
        simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact step_pt_dist hK_pos hε hK k
      have hn1 : ∀ t, ‖1 - uk t‖ ≤ 1 / 5 := fun t => by
        have hsub : 1 - uk t = (v (pt (k + 1), t) - v (pt k, t)) * star (v (pt (k + 1), t)) := by
          simp [uk, sub_mul, (hv_unit (pt (k + 1), t)).2]
        rw [hsub]
        have hd : ‖v (pt (k + 1), t) - v (pt k, t)‖ ≤ 1 / (5 * M') := by
          rw [← dist_eq_norm, dist_comm]
          exact (hc₁ ((hd_pt t).trans_le (min_le_left _ _))).le
        calc ‖(v (pt (k + 1), t) - v (pt k, t)) * star (v (pt (k + 1), t))‖
            ≤ (1 / (5 * M')) * M' := (norm_mul_le _ _).trans (mul_le_mul hd
                ((hM _).2.trans (le_max_right 1 M)) (norm_nonneg _) (by positivity))
          _ = 1 / 5 := by field_simp [hM'_pos.ne']
      have hn2 : ∀ t, ‖1 - star (uk t)‖ ≤ 1 / 5 := fun t => by
        have hsub : 1 - star (uk t) = v (pt (k + 1), t) *
            (star (v (pt (k + 1), t)) - star (v (pt k, t))) := by
          simp [uk, star_mul, mul_sub, (hv_unit (pt (k + 1), t)).2]
        rw [hsub]
        have hd : ‖star (v (pt (k + 1), t)) - star (v (pt k, t))‖ ≤ 1 / (5 * M') := by
          rw [← dist_eq_norm, dist_comm]
          exact (hc₂ ((hd_pt t).trans_le (min_le_right _ _))).le
        calc ‖v (pt (k + 1), t) * (star (v (pt (k + 1), t)) - star (v (pt k, t)))‖
            ≤ M' * (1 / (5 * M')) := (norm_mul_le _ _).trans (mul_le_mul
                ((hM _).1.trans (le_max_right 1 M)) hd (norm_nonneg _) (by positivity))
          _ = 1 / 5 := by field_simp [hM'_pos.ne']
      have huk_u : ∀ t, star (uk t) * uk t = 1 ∧ uk t * star (uk t) = 1 := fun t => by
        have h1 := hv_unit (pt k, t); have h2 := hv_unit (pt (k + 1), t)
        refine ⟨?_, ?_⟩ <;> simp only [uk, ContinuousMap.coe_mk, star_mul, star_star, mul_assoc]
        · rw [← mul_assoc (star (v (pt k, t))), h1.1, one_mul, h2.2]
        · rw [← mul_assoc (star (v (pt (k + 1), t))), h2.1, one_mul, h1.2]
      let ak : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ Q)) :=
        ⟨fun t => banachLog (uk t),
          continuous_banachLog_comp uk.continuous (fun t => (hn1 t).trans (by norm_num))⟩
      have hak_aug : ∀ t, (ak t).map (unitizationAug Q) = 0 := fun t => by
        change (banachLog (uk t)).map (unitizationAug Q) = 0
        rw [map_banachLog_matrix (unitizationAug Q) Unitization.continuous_fst
          (lt_of_le_of_lt (hn1 t) (by norm_num))]
        have : (uk t).map (unitizationAug Q) = 1 := by
          simp [uk, matrix_map_star, hv_aug]
        rw [this, banachLog_one]
      obtain ⟨bk, hb0, hb1, hbsk, _, hbmap⟩ := ec_lift_skew_path d ak
        (fun t => star_banachLog_eq_neg (huk_u t).1 (huk_u t).2 (hn1 t) (hn2 t))
        hak_aug
        (by simp [ak, uk, hv_t0, banachLog_one])
        (by simp [ak, uk, hv_t1, banachLog_one])
      exact ⟨bk, hb0, hb1, hbsk, fun t => by
        rw [hbmap t]; exact exp_banachLog ((hn1 t).trans (by norm_num))⟩
    choose bk hbk0 hbk1 hbksk hbkexp using hstep_lift
    let bs := (List.range K).map bk
    obtain ⟨δ, hδ0, hδ1, hδmap⟩ := list_prod_exp_path d bs (by
      intro b hb; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨hbk0 k, hbk1 k, hbksk k⟩)
    have htele : ∀ (m : ℕ) (t : unitInterval),
        ((List.range m).map (fun k => v (pt k, t) * star (v (pt (k + 1), t)))).prod *
          v (pt m, t) = v (pt 0, t) := by
      intro m t; induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, mul_assoc, mul_assoc (v (pt m, t)),
            (hv_unit (pt (m + 1), t)).1, mul_one, ih]
    have hδ_eq : ∀ t, ((δ t).1).map (unitizationMap d.π) = (γ₀ t).1.map (unitizationMap d.π) := by
      intro t
      rw [hδmap t, List.map_map]
      have hfn : ((fun b : C(unitInterval, _) =>
          NormedSpace.exp ((b t).map (unitizationMap d.π))) ∘ bk) =
          fun k => v (pt k, t) * star (v (pt (k + 1), t)) := funext fun k => hbkexp k t
      rw [hfn]
      have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt])
      have hptK : pt K = 1 := Subtype.ext (by
        simp [pt, div_self (show (K : ℝ) ≠ 0 by exact_mod_cast hK_pos.ne')])
      have ht := htele K t
      rw [hptK, hv_s1 t, mul_one, hpt0, hv_s0 t] at ht
      exact ht
    let gE : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ E)) :=
      ⟨fun t => star (δ t).1 * (γ₀ t).1,
        (continuous_star.comp (continuous_subtype_val.comp δ.continuous)).mul
          (continuous_subtype_val.comp γ₀.continuous)⟩
    obtain ⟨L, hL⟩ := ec_preimage_matrix_path d gE 1 (fun t => by
      change (star (δ t).1 * (γ₀ t).1).map (unitizationMap d.π) = _
      have hγu : star ((γ₀ t).1.map (unitizationMap d.π)) *
          ((γ₀ t).1.map (unitizationMap d.π)) = 1 :=
        (unitarySigmaMap (unitizationMap d.π) ⟨N, γ₀ t⟩).2.2.1
      rw [matrix_map_mul, matrix_map_star, hδ_eq t, hγu,
        Matrix.map_one _ (map_zero _) (map_one _)])
    have hL_unit : ∀ t, star (L t) * L t = 1 ∧ L t * star (L t) = 1 := fun t => by
      have hg_u : star (gE t) * gE t = 1 ∧ gE t * star (gE t) = 1 := by
        have h1 := (δ t).2; have h2 := (γ₀ t).2
        refine ⟨?_, ?_⟩ <;> simp only [gE, ContinuousMap.coe_mk, star_mul, star_star, mul_assoc]
        · rw [← mul_assoc (δ t).1, h1.2, one_mul, h2.1]
        · rw [← mul_assoc (γ₀ t).1, h2.2, one_mul, h1.1]
      have hinjM : Function.Injective
          (fun X : Matrix (Fin N) (Fin N) (Unitization ℂ J) => X.map (unitizationMap d.ι)) :=
        fun _ _ h => Matrix.ext fun i j => hι_inj (congrFun (congrFun h i) j)
      exact ⟨hinjM (by dsimp only; rw [matrix_map_mul (unitizationMap d.ι), matrix_map_star, hL t, hg_u.1,
              Matrix.map_one _ (map_zero _) (map_one _)]),
             hinjM (by dsimp only; rw [matrix_map_mul (unitizationMap d.ι), matrix_map_star, hL t, hg_u.2,
              Matrix.map_one _ (map_zero _) (map_one _)])⟩
    have hinjM : Function.Injective
        (fun X : Matrix (Fin N) (Fin N) (Unitization ℂ J) => X.map (unitizationMap d.ι)) :=
      fun _ _ h => Matrix.ext fun i j => hι_inj (congrFun (congrFun h i) j)
    have hJ_w : Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ J) N) wN := ⟨{
      toFun := fun t => ⟨L t, hL_unit t⟩
      continuous_toFun := Continuous.subtype_mk L.continuous _
      source' := Subtype.ext (hinjM (by
        dsimp only; rw [hL 0, Matrix.map_one _ (map_zero _) (map_one _)]; simp [gE, hδ0, hγ₀_0]))
      target' := Subtype.ext (hinjM (by dsimp only; rw [hL 1]; simp [gE, hδ1, hγ₀_1])) }⟩
    have hw0 : Quotient.mk (k1Setoid (Unitization ℂ J)) ⟨n, w⟩ = 0 :=
      (k1_zero_iff w).mpr ⟨N, hnN, hJ_w⟩
    rw [hz_eq, hw0, map_zero]

private lemma ec_k1_bijective {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) :
    Function.Bijective (k1Map d.ι d.hι_isom.continuous) := by
  refine ⟨ec_k1_injective d, ?_⟩
  have hΦu_cont : Continuous
      (fun p : unitInterval × Unitization ℂ Q => unitizationMap (d.Φ p.1) p.2) := by
    have hfst : Continuous (fun p : unitInterval × Unitization ℂ Q => p.2.fst) :=
      Unitization.continuous_fst.comp continuous_snd
    have hsnd : Continuous (fun p : unitInterval × Unitization ℂ Q => d.Φ p.1 p.2.snd) :=
      d.hΦ_cont.comp (continuous_fst.prodMk (Unitization.continuous_snd.comp continuous_snd))
    have heq : (fun p : unitInterval × Unitization ℂ Q => unitizationMap (d.Φ p.1) p.2) =
        fun p => algebraMap ℂ (Unitization ℂ Q) p.2.fst + Unitization.inr (d.Φ p.1 p.2.snd) :=
      funext fun p => Unitization.ext
        (by simp [unitizationMap_fst, unitization_algMap_fst])
        (by simp [unitizationMap_snd, unitization_algMap_snd])
    rw [heq]
    exact ((continuous_algebraMap ℂ _).comp hfst).add (Unitization.continuous_inr.comp hsnd)
  have hι_inj : Function.Injective (unitizationMap d.ι) := fun x y h =>
    Unitization.ext
      (by simpa only [unitizationMap_fst] using congrArg (fun z : Unitization ℂ E => z.fst) h)
      (d.hι_isom.injective
        (by simpa only [unitizationMap_snd] using congrArg (fun z : Unitization ℂ E => z.snd) h))
  have haug_comp : ∀ {D₁ D₂ : Type u} [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
      (φ : D₁ →⋆ₙₐ[ℂ] D₂) {n : ℕ} (A : Matrix (Fin n) (Fin n) (Unitization ℂ D₁)),
      (A.map (unitizationMap φ)).map (unitizationAug D₂) = A.map (unitizationAug D₁) :=
    fun {_ _ _ _} φ {_} A => Matrix.ext fun i j => unitizationMap_fst φ (A i j)
  · -- Surjectivity of k1Map d.ι
    intro y
    obtain ⟨n, u, hu_aug, huy⟩ := k1_surj_norm y
    let v : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ Q)) :=
      ⟨fun s => (u.1.map (unitizationMap d.π)).map (unitizationMap (d.Φ s)),
        continuous_pi fun i => continuous_pi fun j =>
          hΦu_cont.comp (continuous_id.prodMk continuous_const)⟩
    have hv_unit : ∀ s, star (v s) * v s = 1 ∧ v s * star (v s) = 1 := fun s =>
      (unitarySigmaMap (unitizationMap (d.Φ s))
        (unitarySigmaMap (unitizationMap d.π) ⟨n, u⟩)).2.2
    have hv_aug : ∀ s, (v s).map (unitizationAug Q) = 1 := fun s => by
      change (((u.1.map (unitizationMap d.π)).map (unitizationMap (d.Φ s))).map (unitizationAug Q)) = 1
      rw [haug_comp, haug_comp, hu_aug]
    obtain ⟨M₁, hM₁⟩ := (isCompact_range v.continuous).isBounded.exists_norm_le
    obtain ⟨M₂, hM₂⟩ :=
      (isCompact_range (continuous_star.comp v.continuous)).isBounded.exists_norm_le
    let M : ℝ := max 1 (max M₁ M₂)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨ε₁, hε₁, hc₁⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous v.continuous) (1 / (5 * M)) (by positivity)
    obtain ⟨ε₂, hε₂, hc₂⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_star.comp v.continuous))
      (1 / (5 * M)) (by positivity)
    let ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    have hK_pos : 0 < K := by
      have : (0 : ℝ) < K := lt_trans (one_div_pos.mpr hε) hK; exact_mod_cast this
    let pt : ℕ → unitInterval := fun k =>
      ⟨min ((k : ℝ) / K) 1, ⟨by positivity, min_le_right _ _⟩⟩
    have hstep : ∀ k : ℕ, ∃ b : Matrix (Fin n) (Fin n) (Unitization ℂ E),
        (star b = -b ∧ b.map (unitizationAug E) = 0) ∧
        NormedSpace.exp (b.map (unitizationMap d.π)) = v (pt k) * star (v (pt (k + 1))) := by
      intro k
      let uk := v (pt k) * star (v (pt (k + 1)))
      have hd : dist (pt k) (pt (k + 1)) < ε := step_pt_dist hK_pos hε hK k
      have hn1 : ‖1 - uk‖ ≤ 1 / 5 := by
        have : 1 - uk = (v (pt (k + 1)) - v (pt k)) * star (v (pt (k + 1))) := by
          simp [uk, sub_mul, (hv_unit _).2]
        rw [this]
        have h1 : ‖v (pt (k + 1)) - v (pt k)‖ ≤ 1 / (5 * M) := by
          rw [← dist_eq_norm, dist_comm]; exact (hc₁ (hd.trans_le (min_le_left _ _))).le
        calc ‖(v (pt (k + 1)) - v (pt k)) * star (v (pt (k + 1)))‖
            ≤ (1 / (5 * M)) * M := (norm_mul_le _ _).trans (mul_le_mul h1
                ((hM₂ _ (Set.mem_range_self _)).trans ((le_max_right _ _).trans (le_max_right _ _)))
                (norm_nonneg _) (by positivity))
          _ = 1 / 5 := by field_simp [hM_pos.ne']
      have hn2 : ‖1 - star uk‖ ≤ 1 / 5 := by
        have : 1 - star uk = v (pt (k + 1)) * (star (v (pt (k + 1))) - star (v (pt k))) := by
          simp [uk, star_mul, mul_sub, (hv_unit _).2]
        rw [this]
        have h1 : ‖star (v (pt (k + 1))) - star (v (pt k))‖ ≤ 1 / (5 * M) := by
          rw [← dist_eq_norm, dist_comm]; exact (hc₂ (hd.trans_le (min_le_right _ _))).le
        calc ‖v (pt (k + 1)) * (star (v (pt (k + 1))) - star (v (pt k)))‖
            ≤ M * (1 / (5 * M)) := (norm_mul_le _ _).trans (mul_le_mul
                ((hM₁ _ (Set.mem_range_self _)).trans ((le_max_left _ _).trans (le_max_right _ _)))
                h1 (norm_nonneg _) (by positivity))
          _ = 1 / 5 := by field_simp [hM_pos.ne']
      have huku : star uk * uk = 1 ∧ uk * star uk = 1 := by
        have h1 := hv_unit (pt k); have h2 := hv_unit (pt (k + 1))
        refine ⟨?_, ?_⟩ <;> simp only [uk, star_mul, star_star, mul_assoc]
        · rw [← mul_assoc (star (v (pt k))), h1.1, one_mul, h2.2]
        · rw [← mul_assoc (star (v (pt (k + 1)))), h2.1, one_mul, h1.2]
      have hlog_aug : (banachLog uk).map (unitizationAug Q) = 0 := by
        rw [map_banachLog_matrix (u := uk) (unitizationAug Q) Unitization.continuous_fst
          (lt_of_le_of_lt hn1 (by norm_num))]
        have huk1 : uk.map (unitizationAug Q) = 1 := by
          change (v (pt k) * star (v (pt (k + 1)))).map (unitizationAug Q) = 1
          rw [matrix_map_mul, matrix_map_star, hv_aug, hv_aug, star_one, mul_one]
        rw [huk1, banachLog_one]
      obtain ⟨b, hbsk, hbaug, hbmap⟩ := ec_lift_skew d
        (star_banachLog_eq_neg huku.1 huku.2 hn1 hn2) hlog_aug
      have hexp : NormedSpace.exp (banachLog uk) = uk :=
        exp_banachLog (hn1.trans (by norm_num))
      exact ⟨b, ⟨hbsk, hbaug⟩, (congrArg NormedSpace.exp hbmap).trans hexp⟩
    choose bk hbk hbkexp using hstep
    obtain ⟨W, hJW, _, hWmap⟩ := list_prod_exp_props d ((List.range K).map bk) (by
      intro b hb; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact hbk k)
    have htele : ∀ m : ℕ,
        ((List.range m).map (fun k => v (pt k) * star (v (pt (k + 1))))).prod * v (pt m) =
          v (pt 0) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton, mul_assoc, mul_assoc (v (pt m)), (hv_unit _).1, mul_one, ih]
    have hW_eq : W.1.map (unitizationMap d.π) = u.1.map (unitizationMap d.π) := by
      rw [hWmap, List.map_map]
      have hfn : ((fun b : Matrix (Fin n) (Fin n) _ =>
          NormedSpace.exp (b.map (unitizationMap d.π))) ∘ bk) =
          fun k => v (pt k) * star (v (pt (k + 1))) := funext hbkexp
      rw [hfn]
      have ht := htele K
      have hpt0 : v (pt 0) = u.1.map (unitizationMap d.π) := by
        have : pt 0 = 0 := Subtype.ext (by simp [pt])
        rw [this]; refine Matrix.ext fun i j => Unitization.ext (unitizationMap_fst _ _) ((unitizationMap_snd _ _).trans (by simp [d.hΦ0]))
      have hptK : v (pt K) = 1 := by
        have : pt K = 1 := Subtype.ext (by
          simp [pt, div_self (show (K : ℝ) ≠ 0 by exact_mod_cast hK_pos.ne')])
        rw [this]; refine Matrix.ext fun i j => ?_
        have hf : (u.1 i j).fst = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
          congrFun (congrFun hu_aug i) j
        refine Unitization.ext ?_ ?_
        · change ((u.1.map (unitizationMap d.π)).map (unitizationMap (d.Φ 1)) i j).fst = _
          simp only [Matrix.map_apply, unitizationMap_fst, hf, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij]
        · change ((u.1.map (unitizationMap d.π)).map (unitizationMap (d.Φ 1)) i j).snd = _
          simp only [Matrix.map_apply, unitizationMap_snd, d.hΦ1, Matrix.one_apply]
          by_cases hij : i = j <;> simp [hij]
      rwa [hptK, mul_one, hpt0] at ht
    let u' : UnitaryMat (Unitization ℂ E) n :=
      k1MulU (unitaryStar W) u
    obtain ⟨L, hL, _⟩ := ec_preimage_matrix d (M := u'.1) (S := 1) (by
      change (star W.1 * u.1).map (unitizationMap d.π) = _
      rw [matrix_map_mul (unitizationMap d.π), matrix_map_star (unitizationMap d.π), hW_eq, Matrix.map_one _ (map_zero _) (map_one _)]
      exact (unitarySigmaMap (unitizationMap d.π) ⟨n, u⟩).2.2.1)
    have hinjM : Function.Injective
        (fun X : Matrix (Fin n) (Fin n) (Unitization ℂ J) => X.map (unitizationMap d.ι)) :=
      fun _ _ h => Matrix.ext fun i j => hι_inj (congrFun (congrFun h i) j)
    have hLu : star L * L = 1 ∧ L * star L = 1 :=
      ⟨hinjM (by dsimp only; rw [matrix_map_mul (unitizationMap d.ι), matrix_map_star (unitizationMap d.ι), hL, u'.2.1, Matrix.map_one _ (map_zero _) (map_one _)]),
       hinjM (by dsimp only; rw [matrix_map_mul (unitizationMap d.ι), matrix_map_star (unitizationMap d.ι), hL, u'.2.2, Matrix.map_one _ (map_zero _) (map_one _)])⟩
    refine ⟨(k1ToQuot J).symm (Quotient.mk (k1Setoid _) ⟨n, ⟨L, hLu⟩⟩), (k1ToQuot E).injective ?_⟩
    refine (k1ToQuot_map d.ι d.hι_isom.continuous ⟨n, ⟨L, hLu⟩⟩).trans ?_; rw [huy]
    apply Quotient.sound
    obtain ⟨γ⟩ := hJW
    let rev : C(unitInterval, unitInterval) :=
      ⟨fun t => ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩,
       Continuous.subtype_mk (continuous_const.sub continuous_subtype_val)
         fun t => ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
    have hsu : ∀ t : unitInterval,
        star (star (γ (rev t)).1) * star (γ (rev t)).1 = 1 ∧
          star (γ (rev t)).1 * star (star (γ (rev t)).1) = 1 :=
      fun t => ⟨by rw [star_star]; exact (γ (rev t)).2.2,
                by rw [star_star]; exact (γ (rev t)).2.1⟩
    let pathU : C(unitInterval, UnitaryMat (Unitization ℂ E) n) :=
      ⟨fun t => k1MulU ⟨star (γ (rev t)).1, hsu t⟩ u,
       Continuous.subtype_mk
         ((continuous_star.comp (continuous_subtype_val.comp
           (γ.continuous.comp rev.continuous))).mul continuous_const)
         fun t => (k1MulU ⟨star (γ (rev t)).1, hsu t⟩ u).2⟩
    refine (k1Equiv_iff _ _).mpr ⟨n, le_rfl, le_rfl, ⟨{
      toFun := fun t => stabilizeU le_rfl (pathU t)
      continuous_toFun := (continuous_stabilizeU le_rfl).comp pathU.continuous
      source' := Subtype.ext (by
        have hr0 : rev 0 = 1 := Subtype.ext (sub_zero 1)
        have hgt : (γ (rev 0)).1 = W.1 := by rw [hr0]; exact congrArg Subtype.val γ.target
        change stabilizeMat (star (γ (rev 0)).1 * u.1) =
          stabilizeMat (L.map (unitizationMap d.ι))
        rw [hgt, hL]; rfl)
      target' := Subtype.ext (by
        have hr1 : rev 1 = 0 := Subtype.ext (sub_self 1)
        have hgs : (γ (rev 1)).1 = 1 := by rw [hr1]; exact congrArg Subtype.val γ.source
        change stabilizeMat (star (γ (rev 1)).1 * u.1) = stabilizeMat u.1
        rw [hgs, star_one, one_mul]) }⟩⟩

private lemma k0Map_k0Diff {D₁ D₂ : Type u} [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂]
    (φ : D₁ →⋆ₙₐ[ℂ] D₂) {n : ℕ}
    (p : {q : Matrix (Fin n) (Fin n) (Unitization ℂ D₁) // IsStarProjection q})
    (S : {q : Matrix (Fin n) (Fin n) ℂ // IsStarProjection q})
    (hpS : p.1.map (unitizationAug D₁) = S.1) :
    k0Map φ (k0Diff p S hpS) =
      k0Diff (projSigmaMap (unitizationMap φ) ⟨n, p⟩).2 S
        (by ext i j; exact (unitizationMap_fst φ (p.1 i j)).trans (congrFun (congrFun hpS i) j)) := by
  apply Subtype.ext
  change k0UnitalMap (unitizationMap φ)
    (k0Cls ⟨n, p⟩ - k0Cls (projSigmaMap (scalarStarHom _) ⟨n, S⟩)) = _
  rw [map_sub]
  congr 1
  change k0Cls (projSigmaMap (unitizationMap φ) (projSigmaMap (scalarStarHom _) ⟨n, S⟩)) =
    k0Cls (projSigmaMap (scalarStarHom _) ⟨n, S⟩)
  congr 1
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => ?_)))
  exact AlgHomClass.commutes (unitizationMap φ) (S.1 i j)

private lemma ec_k0_injective {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) :
    Function.Injective (k0Map d.ι) := by
  have hΦu_cont := ec_joint_cont_unitization d
  have hι_inj := unitizationMap_injective d.hι_isom.injective
  have hinjM : ∀ {n : ℕ}, Function.Injective
      (fun X : Matrix (Fin n) (Fin n) (Unitization ℂ J) => X.map (unitizationMap d.ι)) :=
    fun {_} _ _ h => Matrix.ext fun i j => hι_inj (congrFun (congrFun h i) j)
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, p, S, hpS, rfl⟩ := k0_standard_rep z
  rw [k0Map_k0Diff] at hz
  obtain ⟨r, U, hU_aug, hU_conj⟩ := k0Diff_eq_zero_imp_unitary _ S _ hz
  let M := (n + r) + (n + r)
  let N := M + M
  let pM : {q : Matrix (Fin M) (Fin M) (Unitization ℂ J) // IsStarProjection q} :=
    ⟨blockDiag (blockDiag p.1 (1 : Matrix (Fin r) (Fin r) _)) 0,
      isStarProj_blockDiag (isStarProj_blockDiag p.2 (isStarProj_one _ _)) (isStarProj_zero _ _)⟩
  let SM : {q : Matrix (Fin M) (Fin M) ℂ // IsStarProjection q} :=
    ⟨blockDiag (blockDiag S.1 (1 : Matrix (Fin r) (Fin r) ℂ)) 0,
      isStarProj_blockDiag (isStarProj_blockDiag S.2 (isStarProj_one _ _)) (isStarProj_zero _ _)⟩
  let pN : {q : Matrix (Fin N) (Fin N) (Unitization ℂ J) // IsStarProjection q} :=
    ⟨blockDiag pM.1 0, isStarProj_blockDiag pM.2 (isStarProj_zero _ _)⟩
  let SN : {q : Matrix (Fin N) (Fin N) ℂ // IsStarProjection q} :=
    ⟨blockDiag SM.1 0, isStarProj_blockDiag SM.2 (isStarProj_zero _ _)⟩
  have hpN_aug : pN.1.map (unitizationAug J) = SN.1 := by
    simp [pN, SN, pM, SM, blockDiag_map (unitizationAug J), hpS,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
  obtain ⟨γ, hγ0, hγ1, hγ_eq⟩ := whitehead_path U
  have hγ_aug : ∀ t, (γ t).1.map (unitizationAug E) = 1 := fun t => by
    have hrot_map : (blockRot (Unitization ℂ E) M (t.1 * (Real.pi / 2))).1.map
        (unitizationAug E) = (blockRot ℂ M (t.1 * (Real.pi / 2))).1 := by
      refine Matrix.ext fun i j => ?_
      by_cases hi : i.1 < M <;> by_cases hj : j.1 < M <;>
        simp [blockRot, fromB2, hi, hj, Matrix.one_apply, apply_ite (unitizationAug E)]
    rw [hγ_eq t, matrix_map_mul, matrix_map_mul, matrix_map_mul, matrix_map_star, hrot_map,
      blockDiag_map (unitizationAug E), blockDiag_map (unitizationAug E),
      matrix_map_star, hU_aug, star_one, Matrix.map_one _ (map_zero _) (map_one _),
      blockDiag_one, one_mul, mul_one, (blockRot ℂ M _).2.2]
  let pNE : Matrix (Fin N) (Fin N) (Unitization ℂ E) := pN.1.map (unitizationMap d.ι)
  let P : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ E)) :=
    ⟨fun t => (γ t).1 * pNE * star (γ t).1,
      ((continuous_subtype_val.comp γ.continuous).mul continuous_const).mul
        (continuous_star.comp (continuous_subtype_val.comp γ.continuous))⟩
  have hP_proj : ∀ t, IsStarProjection (P t) := fun t => by
    have hpE : IsStarProjection pNE := (projSigmaMap (unitizationMap d.ι) ⟨N, pN⟩).2.2
    exact ⟨by change (γ t).1 * pNE * star (γ t).1 * ((γ t).1 * pNE * star (γ t).1) =
                (γ t).1 * pNE * star (γ t).1
              simp only [mul_assoc]
              rw [← mul_assoc (star (γ t).1) (γ t).1, (γ t).2.1, one_mul,
                ← mul_assoc pNE pNE, hpE.isIdempotentElem.eq],
           by change star ((γ t).1 * pNE * star (γ t).1) = (γ t).1 * pNE * star (γ t).1
              simp only [star_mul, star_star, hpE.isSelfAdjoint.star_eq, mul_assoc]⟩
  have hP0 : P 0 = pNE := by simp [P, hγ0]
  have hP1 : P 1 = SN.1.map (scalarStarHom (Unitization ℂ E)) := by
    have hpNE_bd : pNE = blockDiag
        (blockDiag (blockDiag (p.1.map (unitizationMap d.ι)) 1) 0) 0 := by
      simp [pNE, pN, pM, blockDiag_map (unitizationMap d.ι),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
    have hUc : U.1 * blockDiag (blockDiag (p.1.map (unitizationMap d.ι))
        (1 : Matrix (Fin r) (Fin r) _)) 0 * star U.1 =
        SM.1.map (scalarStarHom (Unitization ℂ E)) := hU_conj
    change (γ 1).1 * pNE * star (γ 1).1 = _
    rw [hγ1, hpNE_bd, blockDiag_star, blockDiag_mul, blockDiag_mul, mul_zero, zero_mul, hUc]
    simp [SN, blockDiag_map (scalarStarHom (Unitization ℂ E)), Matrix.map_zero _ (map_zero _)]
  have hSN_Q : pNE.map (unitizationMap d.π) = SN.1.map (scalarStarHom (Unitization ℂ Q)) :=
    Matrix.ext fun i j => by
    have hπi : d.π (d.ι (pN.1 i j).snd) = 0 := (d.hexact _).mpr ⟨_, rfl⟩
    have hf : (pN.1 i j).fst = SN.1 i j := congrFun (congrFun hpN_aug i) j
    apply Unitization.ext
    · simp [pNE, unitizationMap_fst, hf, unitization_algMap_fst, scalarStarHom_apply]
    · simp [pNE, unitizationMap_snd, hπi, unitization_algMap_snd, scalarStarHom_apply]
  let Qsq : C(unitInterval × unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ Q)) :=
    ⟨fun st => ((P st.2).map (unitizationMap d.π)).map (unitizationMap (d.Φ st.1)),
      continuous_pi fun i => continuous_pi fun j =>
        hΦu_cont.comp (continuous_fst.prodMk
          ((continuous_unitizationMap d.hπ_cont).comp
            ((continuous_apply j).comp ((continuous_apply i).comp
              (P.continuous.comp continuous_snd)))))⟩
  have hQ_proj : ∀ st, IsStarProjection (Qsq st) := fun st =>
    (projSigmaMap (unitizationMap (d.Φ st.1))
      (projSigmaMap (unitizationMap d.π) ⟨N, ⟨P st.2, hP_proj st.2⟩⟩)).2.2
  let SQ : Matrix (Fin N) (Fin N) (Unitization ℂ Q) :=
    SN.1.map (scalarStarHom (Unitization ℂ Q))
  have hQ_aug : ∀ st, (Qsq st).map (unitizationAug Q) = SN.1 := fun st => by
    have hPaug : (P st.2).map (unitizationAug E) = SN.1 := by
      change ((γ st.2).1 * pNE * star (γ st.2).1).map (unitizationAug E) = SN.1
      have hpNE_aug : pNE.map (unitizationAug E) = SN.1 := Matrix.ext fun i j =>
        (unitizationMap_fst d.ι (pN.1 i j)).trans (congrFun (congrFun hpN_aug i) j)
      rw [matrix_map_mul (unitizationAug E), matrix_map_mul (unitizationAug E),
        matrix_map_star (unitizationAug E), hγ_aug, hpNE_aug, star_one, one_mul, mul_one]
    exact Matrix.ext fun i j => (unitizationMap_fst (d.Φ st.1) _).trans
      ((unitizationMap_fst d.π _).trans (congrFun (congrFun hPaug i) j))
  have hQ_t0 : ∀ s, Qsq (s, 0) = SQ := fun s => by
    change ((P 0).map _).map _ = SQ; rw [hP0, hSN_Q]
    exact Matrix.ext fun i j => AlgHomClass.commutes (unitizationMap (d.Φ s)) (SN.1 i j)
  have hQ_t1 : ∀ s, Qsq (s, 1) = SQ := fun s => by
    change ((P 1).map _).map _ = SQ; rw [hP1]
    exact Matrix.ext fun i j =>
      (congrArg (unitizationMap (d.Φ s)) (AlgHomClass.commutes (unitizationMap d.π) (SN.1 i j))).trans
        (AlgHomClass.commutes (unitizationMap (d.Φ s)) (SN.1 i j))
  have hQ_s0 : ∀ t, Qsq (0, t) = (P t).map (unitizationMap d.π) := fun t =>
    Matrix.ext fun i j => Unitization.ext (unitizationMap_fst _ _)
      ((unitizationMap_snd _ _).trans (by simp [d.hΦ0]))
  have hQ_s1 : ∀ t, Qsq (1, t) = SQ := fun t => Matrix.ext fun i j => by
    have hf : (Qsq (1, t) i j).fst = SN.1 i j := congrFun (congrFun (hQ_aug (1, t)) i) j
    apply Unitization.ext
    · simp [hf, SQ, unitization_algMap_fst, scalarStarHom_apply]
    · simp [Qsq, SQ, unitizationMap_snd, d.hΦ1, unitization_algMap_snd, scalarStarHom_apply]
  obtain ⟨M₀, hM₀⟩ := (isCompact_range Qsq.continuous).isBounded.exists_norm_le
  let B : ℝ := max 0 M₀
  have hB : 0 ≤ B := le_max_left _ _
  let δ₀ : ℝ := min (1 / 4) (1 / (20 * (1 + 2 * B)))
  obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous Qsq.continuous) δ₀
    (lt_min (by norm_num) (by positivity))
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (one_div_pos.mpr hε) hK; exact_mod_cast this
  let pt : ℕ → unitInterval := fun k =>
    ⟨min ((k : ℝ) / K) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have hstep : ∀ k : ℕ,
      ∃ b : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ E)),
        b 0 = 0 ∧ b 1 = 0 ∧ (∀ t, star (b t) = -b t) ∧
        (∀ t, let u := NormedSpace.exp ((b t).map (unitizationMap d.π))
          u * Qsq (pt (k + 1), t) * star u = Qsq (pt k, t)) := fun k => by
    have hdiff : ∀ t, ‖Qsq (pt k, t) - Qsq (pt (k + 1), t)‖ ≤ δ₀ := fun t => by
      rw [← dist_eq_norm]
      refine (hclose ?_).le
      simp only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact step_pt_dist hK_pos hε hK k
    have hprops : ∀ t, _ := fun t =>
      nagyTrans_props (hQ_proj (pt k, t)) (hQ_proj (pt (k + 1), t)) hB
        ((hM₀ _ (Set.mem_range_self _)).trans (le_max_right 0 M₀)) (hdiff t)
    let uk : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ Q)) :=
      ⟨fun t => nagyTrans (Qsq (pt k, t)) (Qsq (pt (k + 1), t)),
        continuous_nagyTrans_comp
          (Qsq.continuous.comp (continuous_const.prodMk continuous_id))
          (Qsq.continuous.comp (continuous_const.prodMk continuous_id))
          (fun t => (hdiff t).trans (min_le_left _ _))⟩
    let ak : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ Q)) :=
      ⟨fun t => banachLog (uk t),
        continuous_banachLog_comp uk.continuous
          (fun t => (hprops t).2.2.2.1.trans (by norm_num))⟩
    have hSQ_idem : SQ * SQ = SQ := (projSigmaMap (scalarStarHom _) ⟨N, SN⟩).2.2.isIdempotentElem.eq
    have hak_aug : ∀ t, (ak t).map (unitizationAug Q) = 0 := fun t => by
      change (banachLog (uk t)).map (unitizationAug Q) = 0
      rw [map_banachLog_matrix (u := uk t) (unitizationAug Q) Unitization.continuous_fst
        (lt_of_le_of_lt (hprops t).2.2.2.1 (by norm_num))]
      have huk_aug : (uk t).map (unitizationAug Q) = 1 := by
        change (nagyTrans (Qsq (pt k, t)) (Qsq (pt (k + 1), t))).map (unitizationAug Q) = 1
        rw [map_nagyTrans_matrix (unitizationAug Q) Unitization.continuous_fst
          ((hdiff t).trans (min_le_left _ _)), hQ_aug, hQ_aug,
          nagyTrans_self SN.2.isIdempotentElem.eq]
      rw [huk_aug, banachLog_one]
    obtain ⟨bk, hb0, hb1, hbsk, _, hbmap⟩ := ec_lift_skew_path d ak
      (fun t => star_banachLog_eq_neg (hprops t).1 (hprops t).2.1
        (hprops t).2.2.2.1 (hprops t).2.2.2.2)
      hak_aug
      (by change banachLog (nagyTrans (Qsq (pt k, 0)) (Qsq (pt (k + 1), 0))) = 0
          rw [hQ_t0, hQ_t0, nagyTrans_self hSQ_idem, banachLog_one])
      (by change banachLog (nagyTrans (Qsq (pt k, 1)) (Qsq (pt (k + 1), 1))) = 0
          rw [hQ_t1, hQ_t1, nagyTrans_self hSQ_idem, banachLog_one])
    exact ⟨bk, hb0, hb1, hbsk, fun t => by
      dsimp only
      have hexp : NormedSpace.exp (banachLog (uk t)) = uk t :=
        exp_banachLog ((hprops t).2.2.2.1.trans (by norm_num))
      rw [hbmap t, show ak t = banachLog (uk t) from rfl, hexp]
      exact (hprops t).2.2.1⟩
  choose bk hbk0 hbk1 hbksk hbkconj using hstep
  obtain ⟨δ, hδ0, hδ1, hδmap⟩ := list_prod_exp_path d ((List.range K).map bk) (by
    intro b hb; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨hbk0 k, hbk1 k, hbksk k⟩)
  have hchain : ∀ (m : ℕ) (t : unitInterval),
      let u := (((List.range m).map bk).map
        (fun b => NormedSpace.exp ((b t).map (unitizationMap d.π)))).prod
      u * Qsq (pt m, t) * star u = Qsq (pt 0, t) := by
    intro m t; induction m with
    | zero => simp
    | succ m ih =>
        dsimp only at ih ⊢
        rw [List.range_succ, List.map_append, List.map_append, List.prod_append,
          List.map_singleton, List.map_singleton, List.prod_singleton, star_mul]
        set um := (((List.range m).map bk).map
          (fun b => NormedSpace.exp ((b t).map (unitizationMap d.π)))).prod
        set uk := NormedSpace.exp ((bk m t).map (unitizationMap d.π))
        calc um * uk * Qsq (pt (m + 1), t) * (star uk * star um)
            = um * (uk * Qsq (pt (m + 1), t) * star uk) * star um := by simp only [mul_assoc]
          _ = um * Qsq (pt m, t) * star um := by rw [hbkconj m t]
          _ = Qsq (pt 0, t) := ih
  have hδ_conj : ∀ t, (δ t).1.map (unitizationMap d.π) * SQ *
      star ((δ t).1.map (unitizationMap d.π)) = (P t).map (unitizationMap d.π) := fun t => by
    have hc := hchain K t
    have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt])
    have hptK : pt K = 1 := Subtype.ext (by
      simp [pt, div_self (show (K : ℝ) ≠ 0 by exact_mod_cast hK_pos.ne')])
    rw [← hδmap t, hptK, hQ_s1 t, hpt0, hQ_s0 t] at hc
    exact hc
  let P' : C(unitInterval, Matrix (Fin N) (Fin N) (Unitization ℂ E)) :=
    ⟨fun t => star (δ t).1 * P t * (δ t).1,
      ((continuous_star.comp (continuous_subtype_val.comp δ.continuous)).mul P.continuous).mul
        (continuous_subtype_val.comp δ.continuous)⟩
  obtain ⟨R, hR⟩ := ec_preimage_matrix_path d P' SN.1 (fun t => by
    have hu := (unitarySigmaMap (unitizationMap d.π) ⟨N, δ t⟩).2.2
    change (star (δ t).1 * P t * (δ t).1).map (unitizationMap d.π) = SQ
    rw [matrix_map_mul (unitizationMap d.π), matrix_map_mul (unitizationMap d.π), matrix_map_star (unitizationMap d.π), ← hδ_conj t]
    set v := (δ t).1.map (unitizationMap d.π)
    have hv1 : star v * v = 1 := hu.1
    calc star v * (v * SQ * star v) * v
        = (star v * v) * SQ * (star v * v) := by simp only [mul_assoc]
      _ = SQ := by rw [hv1, one_mul, mul_one])
  have hR_proj : ∀ t, IsStarProjection (R t) := fun t => by
    have hP'p : IsStarProjection (P' t) :=
      ⟨by change P' t * P' t = P' t; simp only [P', ContinuousMap.coe_mk, mul_assoc]
          rw [← mul_assoc (δ t).1, (δ t).2.2, one_mul, ← mul_assoc (P t), (hP_proj t).isIdempotentElem.eq],
       by change star (P' t) = P' t; simp [P', star_mul, mul_assoc, (hP_proj t).isSelfAdjoint.star_eq]⟩
    exact ⟨hinjM (by dsimp only; rw [matrix_map_mul (unitizationMap d.ι), hR t, hP'p.isIdempotentElem.eq]),
           hinjM (by dsimp only; rw [matrix_map_star (unitizationMap d.ι), hR t, hP'p.isSelfAdjoint.star_eq])⟩
  have hR0 : R 0 = pN.1 := hinjM (by dsimp only; rw [hR 0]; simp [P', hδ0, hP0, pNE])
  have hR1 : R 1 = SN.1.map (scalarStarHom (Unitization ℂ J)) := hinjM (by
    dsimp only; rw [hR 1]; simp only [P', ContinuousMap.coe_mk, hδ1, hP1, star_one, one_mul, mul_one]
    exact Matrix.ext fun i j => (AlgHomClass.commutes (unitizationMap d.ι) (SN.1 i j)).symm)
  have hmv := mvNEquiv_of_proj_path R hR_proj
  have he0 : (⟨N, ⟨R 0, hR_proj 0⟩⟩ : ProjSigma _) = ⟨N, pN⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hR0))
  have he1 : (⟨N, ⟨R 1, hR_proj 1⟩⟩ : ProjSigma _) =
      projSigmaMap (scalarStarHom (Unitization ℂ J)) ⟨N, SN⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hR1))
  rw [he0, he1] at hmv
  have hclsN : k0Cls ⟨N, pN⟩ = k0Cls (projSigmaMap (scalarStarHom _) ⟨N, SN⟩) :=
    k0Cls_of_mvN hmv
  have hpN_cls : k0Cls ⟨N, pN⟩ =
      k0Cls ⟨n, p⟩ + k0Cls ⟨r, ⟨1, isStarProj_one _ _⟩⟩ := by
    let z1 : ProjSigma (Unitization ℂ J) := ⟨r, ⟨1, isStarProj_one _ r⟩⟩
    let z2 : ProjSigma (Unitization ℂ J) := ⟨n + r, ⟨0, isStarProj_zero _ (n + r)⟩⟩
    let z3 : ProjSigma (Unitization ℂ J) := ⟨M, ⟨0, isStarProj_zero _ M⟩⟩
    refine (k0Cls_addU (projAdd (projAdd ⟨n, p⟩ z1) z2) z3).trans ?_
    rw [k0Cls_addU (projAdd ⟨n, p⟩ z1) z2, k0Cls_addU ⟨n, p⟩ z1,
      k0Cls_zeroU (n + r), k0Cls_zeroU M, add_zero, add_zero]
  have hSN_cls : k0Cls (projSigmaMap (scalarStarHom (Unitization ℂ J)) ⟨N, SN⟩) =
      k0Cls (projSigmaMap (scalarStarHom (Unitization ℂ J)) ⟨n, S⟩) +
        k0Cls ⟨r, ⟨1, isStarProj_one _ _⟩⟩ := by
    have : projSigmaMap (scalarStarHom (Unitization ℂ J)) ⟨N, SN⟩ =
        projAdd (projAdd (projAdd (projSigmaMap (scalarStarHom _) ⟨n, S⟩)
          ⟨r, ⟨1, isStarProj_one _ _⟩⟩)
          ⟨n + r, ⟨0, isStarProj_zero _ _⟩⟩) ⟨M, ⟨0, isStarProj_zero _ _⟩⟩ := by
      refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      simp [projSigmaMap, projAdd, SN, SM,
        blockDiag_map (scalarStarHom (Unitization ℂ J)),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
    let sP := projSigmaMap (scalarStarHom (Unitization ℂ J)) ⟨n, S⟩
    let oP : ProjSigma (Unitization ℂ J) := ⟨r, ⟨1, isStarProj_one _ _⟩⟩
    let z1 : ProjSigma (Unitization ℂ J) := ⟨n + r, ⟨0, isStarProj_zero _ _⟩⟩
    let z2 : ProjSigma (Unitization ℂ J) := ⟨M, ⟨0, isStarProj_zero _ _⟩⟩
    rw [this, k0Cls_add (projAdd (projAdd sP oP) z1) z2, k0Cls_add (projAdd sP oP) z1,
      k0Cls_add sP oP, k0Cls_zero, k0Cls_zero, add_zero, add_zero]
  rw [hpN_cls, hSN_cls] at hclsN
  exact Subtype.ext (sub_eq_zero.mpr (add_right_cancel hclsN))
private lemma ec_k0_surjective {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) :
    Function.Surjective (k0Map d.ι) := by
  have hΦu_cont := ec_joint_cont_unitization d
  have hι_inj := unitizationMap_injective d.hι_isom.injective
  have hinjM : ∀ {n : ℕ}, Function.Injective
      (fun X : Matrix (Fin n) (Fin n) (Unitization ℂ J) => X.map (unitizationMap d.ι)) :=
    fun {_} _ _ h => Matrix.ext fun i j => hι_inj (congrFun (congrFun h i) j)
  intro y
  obtain ⟨n, p, S, hpS, rfl⟩ := k0_standard_rep y
  let q : C(unitInterval, Matrix (Fin n) (Fin n) (Unitization ℂ Q)) :=
    ⟨fun s => (p.1.map (unitizationMap d.π)).map (unitizationMap (d.Φ s)),
      continuous_pi fun i => continuous_pi fun j =>
        hΦu_cont.comp (continuous_id.prodMk continuous_const)⟩
  have hq_proj : ∀ s, IsStarProjection (q s) := fun s =>
    (projSigmaMap (unitizationMap (d.Φ s))
      (projSigmaMap (unitizationMap d.π) ⟨n, p⟩)).2.2
  have hq_aug : ∀ s, (q s).map (unitizationAug Q) = S.1 := fun s => Matrix.ext fun i j =>
    (unitizationMap_fst (d.Φ s) _).trans ((unitizationMap_fst d.π _).trans (congrFun (congrFun hpS i) j))
  obtain ⟨M₀, hM₀⟩ := (isCompact_range q.continuous).isBounded.exists_norm_le
  let B : ℝ := max 0 M₀
  have hB : 0 ≤ B := le_max_left _ _
  let δ₀ : ℝ := min (1 / 4) (1 / (20 * (1 + 2 * B)))
  obtain ⟨ε, hε, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous q.continuous) δ₀
    (lt_min (by norm_num) (by positivity))
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK_pos : 0 < K := by
    have : (0 : ℝ) < K := lt_trans (one_div_pos.mpr hε) hK; exact_mod_cast this
  let pt : ℕ → unitInterval := fun k =>
    ⟨min ((k : ℝ) / K) 1, ⟨by positivity, min_le_right _ _⟩⟩
  have hstep : ∀ k : ℕ, ∃ b : Matrix (Fin n) (Fin n) (Unitization ℂ E),
      (star b = -b ∧ b.map (unitizationAug E) = 0) ∧
      let u := NormedSpace.exp (b.map (unitizationMap d.π))
      u * q (pt (k + 1)) * star u = q (pt k) := fun k => by
    have hd : ‖q (pt k) - q (pt (k + 1))‖ ≤ δ₀ := by
      rw [← dist_eq_norm]; exact (hclose (step_pt_dist hK_pos hε hK k)).le
    obtain ⟨hu1, hu2, hconj, hn1, hn2⟩ :=
      nagyTrans_props (hq_proj (pt k)) (hq_proj (pt (k + 1))) hB
        ((hM₀ _ (Set.mem_range_self _)).trans (le_max_right 0 M₀)) hd
    let uk := nagyTrans (q (pt k)) (q (pt (k + 1)))
    have hlog_aug : (banachLog uk).map (unitizationAug Q) = 0 := by
      rw [map_banachLog_matrix (unitizationAug Q) Unitization.continuous_fst
        (lt_of_le_of_lt hn1 (by norm_num))]
      have : uk.map (unitizationAug Q) = 1 := by
        simp [uk, map_nagyTrans_matrix (unitizationAug Q) Unitization.continuous_fst
          (hd.trans (min_le_left _ _)), hq_aug, nagyTrans_self S.2.isIdempotentElem.eq]
      rw [this, banachLog_one]
    obtain ⟨b, hbsk, hbaug, hbmap⟩ := ec_lift_skew d
      (star_banachLog_eq_neg hu1 hu2 hn1 hn2) hlog_aug
    exact ⟨b, ⟨hbsk, hbaug⟩, by
      have hexp : NormedSpace.exp (banachLog uk) = uk :=
        exp_banachLog (hn1.trans (by norm_num))
      dsimp only; rw [hbmap, hexp]; exact hconj⟩
  choose bk hbk hbkconj using hstep
  obtain ⟨W, _, _, hWmap⟩ := list_prod_exp_props d ((List.range K).map bk) (by
    intro b hb; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hb; exact hbk k)
  have hchain : ∀ m : ℕ,
      let u := (((List.range m).map bk).map
        (fun b => NormedSpace.exp (b.map (unitizationMap d.π)))).prod
      u * q (pt m) * star u = q (pt 0) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
        dsimp only at ih ⊢
        rw [List.range_succ, List.map_append, List.map_append, List.prod_append,
          List.map_singleton, List.map_singleton, List.prod_singleton, star_mul]
        set um := (((List.range m).map bk).map
          (fun b => NormedSpace.exp (b.map (unitizationMap d.π)))).prod
        set uk := NormedSpace.exp ((bk m).map (unitizationMap d.π))
        calc um * uk * q (pt (m + 1)) * (star uk * star um)
            = um * (uk * q (pt (m + 1)) * star uk) * star um := by simp only [mul_assoc]
          _ = um * q (pt m) * star um := by rw [hbkconj m]
          _ = q (pt 0) := ih
  let SQ : Matrix (Fin n) (Fin n) (Unitization ℂ Q) :=
    S.1.map (scalarStarHom (Unitization ℂ Q))
  have hW_conj : W.1.map (unitizationMap d.π) * SQ *
      star (W.1.map (unitizationMap d.π)) = p.1.map (unitizationMap d.π) := by
    have hc := hchain K
    have hq0 : q (pt 0) = p.1.map (unitizationMap d.π) := by
      have : pt 0 = 0 := Subtype.ext (by simp [pt])
      rw [this]; ext i j <;> simp [q, unitizationMap_fst, unitizationMap_snd, d.hΦ0]
    have hqK : q (pt K) = SQ := by
      have : pt K = 1 := Subtype.ext (by
        simp [pt, div_self (show (K : ℝ) ≠ 0 by exact_mod_cast hK_pos.ne')])
      rw [this]; refine Matrix.ext fun i j => ?_
      have hf : (p.1 i j).fst = S.1 i j := congrFun (congrFun hpS i) j
      refine Unitization.ext ?_ ?_
      · exact (unitizationMap_fst (d.Φ 1) _).trans ((unitizationMap_fst d.π _).trans
          (hf.trans (unitization_algMap_fst (S.1 i j)).symm))
      · exact (unitizationMap_snd (d.Φ 1) _).trans ((by simp [d.hΦ1] : d.Φ 1 _ = 0).trans
          (unitization_algMap_snd (S.1 i j)).symm)
    rwa [← hWmap, hqK, hq0] at hc
  let p' : {x : Matrix (Fin n) (Fin n) (Unitization ℂ E) // IsStarProjection x} :=
    ⟨star W.1 * p.1 * W.1,
      ⟨by change (star W.1 * p.1 * W.1) * (star W.1 * p.1 * W.1) = _; simp only [mul_assoc]
          rw [← mul_assoc W.1, W.2.2, one_mul, ← mul_assoc p.1, p.2.isIdempotentElem.eq],
       by change star (star W.1 * p.1 * W.1) = _; simp [star_mul, mul_assoc, p.2.isSelfAdjoint.star_eq]⟩⟩
  obtain ⟨r, hr_map, hr_aug⟩ := ec_preimage_matrix d (M := p'.1) (S := S.1) (by
    have hu := (unitarySigmaMap (unitizationMap d.π) ⟨n, W⟩).2.2
    change (star W.1 * p.1 * W.1).map (unitizationMap d.π) = SQ
    rw [matrix_map_mul (unitizationMap d.π), matrix_map_mul (unitizationMap d.π), matrix_map_star (unitizationMap d.π), ← hW_conj]
    set v := W.1.map (unitizationMap d.π)
    have hv1 : star v * v = 1 := hu.1
    calc star v * (v * SQ * star v) * v
        = (star v * v) * SQ * (star v * v) := by simp only [mul_assoc]
      _ = SQ := by rw [hv1, one_mul, mul_one])
  have hr_proj : IsStarProjection r :=
    ⟨hinjM (by dsimp only; rw [matrix_map_mul (unitizationMap d.ι), hr_map, p'.2.isIdempotentElem.eq]),
     hinjM (by dsimp only; rw [matrix_map_star (unitizationMap d.ι), hr_map, p'.2.isSelfAdjoint.star_eq])⟩
  refine ⟨k0Diff ⟨r, hr_proj⟩ S hr_aug, ?_⟩
  rw [k0Map_k0Diff]
  apply Subtype.ext
  change k0Cls (projSigmaMap (unitizationMap d.ι) ⟨n, ⟨r, hr_proj⟩⟩) - _ = k0Cls ⟨n, p⟩ - _
  congr 1
  have heq : projSigmaMap (unitizationMap d.ι) ⟨n, ⟨r, hr_proj⟩⟩ = ⟨n, p'⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext hr_map))
  rw [heq]; symm
  refine k0Cls_of_mvN ⟨star W.1 * p.1, ?_, ?_⟩
  · change star (star W.1 * p.1) * (star W.1 * p.1) = p.1
    rw [star_mul, star_star, p.2.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc W.1, W.2.2,
      one_mul, p.2.isIdempotentElem.eq]
  · change (star W.1 * p.1) * star (star W.1 * p.1) = star W.1 * p.1 * W.1
    rw [star_mul, star_star, p.2.isSelfAdjoint.star_eq, ← mul_assoc, mul_assoc (star W.1),
      p.2.isIdempotentElem.eq]

-- Direct product isomorphisms K0(J₁ × J₂) ≅ K0(J₁) × K0(J₂) and K1(J₁ × J₂) ≅ K1(J₁) × K1(J₂)
private lemma ec_k0_bijective {J E Q : Type u}
    [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    (d : ExactContractibleData J E Q) :
    Function.Bijective (k0Map d.ι) :=
  ⟨ec_k0_injective d, ec_k0_surjective d⟩

noncomputable local instance instNUCSAProdMat (J₁ J₂ : Type u)
    [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂] :
    NonUnitalCStarAlgebra (J₁ × J₂) := instNonUnitalCStarAlgebraProd

private def prodFstHom (J₁ J₂ : Type u) [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂] :
    J₁ × J₂ →⋆ₙₐ[ℂ] J₁ where
  toFun x := x.1
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

private def prodSndHom (J₁ J₂ : Type u) [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂] :
    J₁ × J₂ →⋆ₙₐ[ℂ] J₂ where
  toFun x := x.2
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

private noncomputable def glueUnit {J₁ J₂ : Type u}
    [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂]
    (a : Unitization ℂ J₁) (b : Unitization ℂ J₂) : Unitization ℂ (J₁ × J₂) :=
  algebraMap ℂ _ a.fst + ((a.snd, b.snd) : Unitization ℂ (J₁ × J₂))

private lemma glueUnit_maps {J₁ J₂ : Type u}
    [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂]
    {a : Unitization ℂ J₁} {b : Unitization ℂ J₂} (h : a.fst = b.fst) :
    unitizationMap (prodFstHom J₁ J₂) (glueUnit a b) = a ∧
      unitizationMap (prodSndHom J₁ J₂) (glueUnit a b) = b ∧
      (glueUnit a b).fst = a.fst := by
  refine ⟨?_, ?_, ?_⟩
  · apply Unitization.ext <;> simp [glueUnit, prodFstHom, unitizationMap_fst,
      unitizationMap_snd, unitization_algMap_fst,
      unitization_algMap_snd]
  · apply Unitization.ext <;> simp [glueUnit, prodSndHom, unitizationMap_fst,
      unitizationMap_snd, unitization_algMap_fst,
      unitization_algMap_snd, h]
  · simp [glueUnit, unitization_algMap_fst]

private lemma unitization_prod_ext {J₁ J₂ : Type u}
    [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂]
    {x y : Unitization ℂ (J₁ × J₂)}
    (h1 : unitizationMap (prodFstHom J₁ J₂) x = unitizationMap (prodFstHom J₁ J₂) y)
    (h2 : unitizationMap (prodSndHom J₁ J₂) x = unitizationMap (prodSndHom J₁ J₂) y) :
    x = y := by
  exact Unitization.ext
    (by simpa [unitizationMap_fst] using congrArg (fun z => z.fst) h1)
    (Prod.ext
      (by simpa [unitizationMap_snd, prodFstHom] using congrArg (fun z => z.snd) h1)
      (by simpa [unitizationMap_snd, prodSndHom] using congrArg (fun z => z.snd) h2))

private lemma prod_k1_bijective (J₁ J₂ : Type u)
    [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂] :
    Function.Bijective (AddMonoidHom.prod
      (k1Map (prodFstHom J₁ J₂) continuous_fst)
      (k1Map (prodSndHom J₁ J₂) continuous_snd)) := by
  let p₁ := prodFstHom J₁ J₂
  let p₂ := prodSndHom J₁ J₂
  have hmat_ext : ∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Unitization ℂ (J₁ × J₂))},
      A.map (unitizationMap p₁) = B.map (unitizationMap p₁) →
      A.map (unitizationMap p₂) = B.map (unitizationMap p₂) → A = B := fun h1 h2 =>
    Matrix.ext fun i j =>
      unitization_prod_ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have hglue_unit : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) (Unitization ℂ J₁)}
      {B : Matrix (Fin n) (Fin n) (Unitization ℂ J₂)},
      (star A * A = 1 ∧ A * star A = 1) → (star B * B = 1 ∧ B * star B = 1) →
      A.map (unitizationAug J₁) = B.map (unitizationAug J₂) →
      let C : Matrix (Fin n) (Fin n) (Unitization ℂ (J₁ × J₂)) :=
        fun i j => glueUnit (A i j) (B i j)
      (star C * C = 1 ∧ C * star C = 1) ∧
        C.map (unitizationMap p₁) = A ∧ C.map (unitizationMap p₂) = B := by
    intro n A B hA hB hAB C
    have hC1 : C.map (unitizationMap p₁) = A :=
      Matrix.ext fun i j => (glueUnit_maps (congrFun (congrFun hAB i) j)).1
    have hC2 : C.map (unitizationMap p₂) = B :=
      Matrix.ext fun i j => (glueUnit_maps (congrFun (congrFun hAB i) j)).2.1
    have hm : ∀ {D : Type u} [NonUnitalCStarAlgebra D] (ψ : Unitization ℂ (J₁ × J₂) →⋆ₐ[ℂ] Unitization ℂ D) (X Y : Matrix (Fin n) (Fin n) _),
        (X * Y).map ψ = X.map ψ * Y.map ψ := fun ψ X Y =>
      Matrix.ext fun i j => RingHom.map_matrix_mul X Y i j ψ.toRingHom
    have hs : ∀ {D : Type u} [NonUnitalCStarAlgebra D] (ψ : Unitization ℂ (J₁ × J₂) →⋆ₐ[ℂ] Unitization ℂ D) (X : Matrix (Fin n) (Fin n) _),
        (star X).map ψ = star (X.map ψ) := fun ψ X =>
      Matrix.ext fun i j => map_star ψ (X j i)
    refine ⟨⟨hmat_ext (by rw [hm, hs, hC1, hA.1, Matrix.map_one _ (map_zero _) (map_one _)])
                      (by rw [hm, hs, hC2, hB.1, Matrix.map_one _ (map_zero _) (map_one _)]),
             hmat_ext (by rw [hm, hs, hC1, hA.2, Matrix.map_one _ (map_zero _) (map_one _)])
                      (by rw [hm, hs, hC2, hB.2, Matrix.map_one _ (map_zero _) (map_one _)])⟩,
            hC1, hC2⟩
  have hstab_aug' : ∀ {D : Type u} [NonUnitalCStarAlgebra D] {m N : ℕ} (h : m ≤ N)
      {u : UnitaryMat (Unitization ℂ D) m},
      u.1.map (unitizationAug D) = 1 → (stabilizeU h u).1.map (unitizationAug D) = 1 := by
    intro D _ m N h u hu; ext i j
    simp only [stabilizeU, stabilizeMat, Matrix.map_apply, Matrix.one_apply]
    by_cases hi : i.1 < m
    · by_cases hj : j.1 < m
      · have h' := congrFun (congrFun hu ⟨i.1, hi⟩) ⟨j.1, hj⟩
        simp only [hi, hj, ↓reduceDIte]
        simpa [Matrix.map_apply, Matrix.one_apply, Fin.ext_iff] using h'
      · simp [hi, hj, show i ≠ j from fun e => hj (e ▸ hi)]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hij]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    have hz1 : k1Map p₁ continuous_fst z = 0 := congrArg Prod.fst hz
    have hz2 : k1Map p₂ continuous_snd z = 0 := congrArg Prod.snd hz
    obtain ⟨n, u, hu_aug, huz⟩ := k1_surj_norm z
    have hzeq : z = (k1ToQuot _).symm (Quotient.mk (k1Setoid _) ⟨n, u⟩) := by
      rw [← huz, AddEquiv.symm_apply_apply]
    let _ := instAddCommGroupK1Quot (Unitization ℂ J₁)
    let _ := instAddCommGroupK1Quot (Unitization ℂ J₂)
    have h01 : Quotient.mk (k1Setoid (Unitization ℂ J₁)) (unitarySigmaMap (unitizationMap p₁) ⟨n, u⟩) = 0 :=
      (k1ToQuot_map (D₁ := J₁ × J₂) p₁ continuous_fst ⟨n, u⟩).symm.trans
        (by rw [← hzeq, hz1, map_zero])
    have h02 : Quotient.mk (k1Setoid (Unitization ℂ J₂)) (unitarySigmaMap (unitizationMap p₂) ⟨n, u⟩) = 0 :=
      (k1ToQuot_map (D₁ := J₁ × J₂) p₂ continuous_snd ⟨n, u⟩).symm.trans
        (by rw [← hzeq, hz2, map_zero])
    obtain ⟨N₁, hN₁, hj₁⟩ := (k1_zero_iff _).mp h01
    obtain ⟨N₂, hN₂, hj₂⟩ := (k1_zero_iff _).mp h02
    let N := max N₁ N₂
    have hnN : n ≤ N := hN₁.trans (le_max_left _ _)
    obtain ⟨γ₁⟩ : Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ J₁) N)
        (unitarySigmaMap (unitizationMap p₁) ⟨N, stabilizeU hnN u⟩).2 := by
      have j := hj₁.map (continuous_stabilizeU (le_max_left N₁ N₂))
      have e0 : stabilizeU (le_max_left N₁ N₂) (⟨1, ⟨by simp, by simp⟩⟩ : UnitaryMat (Unitization ℂ J₁) N₁) = ⟨1, ⟨by simp, by simp⟩⟩ :=
        Subtype.ext (stabilizeMat_one N₁ N)
      have e1 : stabilizeU (le_max_left N₁ N₂)
          (stabilizeU hN₁ (unitarySigmaMap (unitizationMap p₁) ⟨n, u⟩).2) =
          (unitarySigmaMap (unitizationMap p₁) ⟨N, stabilizeU hnN u⟩).2 := by
        refine Subtype.ext ((stabilizeMat_trans (n := N) hN₁
          ((unitarySigmaMap (unitizationMap p₁) ⟨n, u⟩).2.1)).trans (Matrix.ext fun i j => ?_))
        simp only [stabilizeU, stabilizeMat, unitarySigmaMap, Matrix.map_apply]
        by_cases hi : i.1 < n
        · by_cases hj : j.1 < n <;> simp [hi, hj]
        · by_cases hij : i = j
          · subst hij; simp [hi]
          · simp [hi, hij]
      exact e0 ▸ e1 ▸ j
    obtain ⟨γ₂⟩ : Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ J₂) N)
        (unitarySigmaMap (unitizationMap p₂) ⟨N, stabilizeU hnN u⟩).2 := by
      have j := hj₂.map (continuous_stabilizeU (le_max_right N₁ N₂))
      have e0 : stabilizeU (le_max_right N₁ N₂) (⟨1, ⟨by simp, by simp⟩⟩ : UnitaryMat (Unitization ℂ J₂) N₂) = ⟨1, ⟨by simp, by simp⟩⟩ :=
        Subtype.ext (stabilizeMat_one N₂ N)
      have e1 : stabilizeU (le_max_right N₁ N₂)
          (stabilizeU hN₂ (unitarySigmaMap (unitizationMap p₂) ⟨n, u⟩).2) =
          (unitarySigmaMap (unitizationMap p₂) ⟨N, stabilizeU hnN u⟩).2 := by
        refine Subtype.ext ((stabilizeMat_trans (n := N) hN₂
          ((unitarySigmaMap (unitizationMap p₂) ⟨n, u⟩).2.1)).trans (Matrix.ext fun i j => ?_))
        simp only [stabilizeU, stabilizeMat, unitarySigmaMap, Matrix.map_apply]
        by_cases hi : i.1 < n
        · by_cases hj : j.1 < n <;> simp [hi, hj]
        · by_cases hij : i = j
          · subst hij; simp [hi]
          · simp [hi, hij]
      exact e0 ▸ e1 ▸ j
    -- Normalize γ₁ and γ₂ to have scalar part 1
    let normPath : ∀ {D : Type u} [NonUnitalCStarAlgebra D]
        (g : C(unitInterval, UnitaryMat (Unitization ℂ D) N)),
        C(unitInterval, UnitaryMat (Unitization ℂ D) N) := fun {D} _ g =>
      ⟨fun t => k1MulU (g t) (unitarySigmaMap (scalarStarHom _)
        ⟨N, ⟨star ((g t).1.map (unitizationAug D)),
          by rw [star_star]; exact (unitarySigmaMap (unitizationAug D) ⟨N, g t⟩).2.2.2,
          by rw [star_star]; exact (unitarySigmaMap (unitizationAug D) ⟨N, g t⟩).2.2.1⟩⟩).2,
       Continuous.subtype_mk
        ((continuous_subtype_val.comp g.continuous).mul
          ((continuous_map_matrix (continuous_algebraMap ℂ _) N).comp
            (continuous_star.comp ((continuous_map_matrix Unitization.continuous_fst N).comp
              (continuous_subtype_val.comp g.continuous))))) _⟩
    let g₁ := normPath γ₁.toContinuousMap
    let g₂ := normPath γ₂.toContinuousMap
    have hg_aug : ∀ t, (g₁ t).1.map (unitizationAug J₁) = (g₂ t).1.map (unitizationAug J₂) := by
      intro t
      have h1 : (g₁ t).1.map (unitizationAug J₁) = 1 := by
        change ((γ₁.toContinuousMap t).1 * _).map (unitizationAug J₁) = 1
        rw [matrix_map_mul]
        have hsc1 : ((star ((γ₁.toContinuousMap t).1.map (unitizationAug J₁))).map
            (scalarStarHom (Unitization ℂ J₁))).map (unitizationAug J₁) =
            star ((γ₁.toContinuousMap t).1.map (unitizationAug J₁)) := by
          ext i j; simp [unitizationAug_scalar]
        exact (congrArg ((γ₁.toContinuousMap t).1.map (unitizationAug J₁) * ·) hsc1).trans
          (unitarySigmaMap (unitizationAug J₁) ⟨N, γ₁.toContinuousMap t⟩).2.2.2
      have h2 : (g₂ t).1.map (unitizationAug J₂) = 1 := by
        change ((γ₂.toContinuousMap t).1 * _).map (unitizationAug J₂) = 1
        rw [matrix_map_mul]
        have hsc2 : ((star ((γ₂.toContinuousMap t).1.map (unitizationAug J₂))).map
            (scalarStarHom (Unitization ℂ J₂))).map (unitizationAug J₂) =
            star ((γ₂.toContinuousMap t).1.map (unitizationAug J₂)) := by
          ext i j; simp [unitizationAug_scalar]
        exact (congrArg ((γ₂.toContinuousMap t).1.map (unitizationAug J₂) * ·) hsc2).trans
          (unitarySigmaMap (unitizationAug J₂) ⟨N, γ₂.toContinuousMap t⟩).2.2.2
      rw [h1, h2]
    have huN_aug := hstab_aug' hnN hu_aug
    have hJ : Joined (⟨1, by simp⟩ : UnitaryMat (Unitization ℂ (J₁ × J₂)) N)
        (stabilizeU hnN u) := ⟨{
      toFun := fun t => ⟨fun i j => glueUnit ((g₁ t).1 i j) ((g₂ t).1 i j),
        (hglue_unit (g₁ t).2 (g₂ t).2 (hg_aug t)).1⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
        have c1 := (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_subtype_val : Continuous
            (Subtype.val : UnitaryMat (Unitization ℂ J₁) N →
              Matrix (Fin N) (Fin N) (Unitization ℂ J₁))).comp g₁.continuous))
        have c2 := (continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_subtype_val : Continuous
            (Subtype.val : UnitaryMat (Unitization ℂ J₂) N →
              Matrix (Fin N) (Fin N) (Unitization ℂ J₂))).comp g₂.continuous))
        exact ((continuous_algebraMap ℂ _).comp (Unitization.continuous_fst.comp c1)).add
          (Unitization.continuous_inr.comp
            ((Unitization.continuous_snd.comp c1).prodMk
              (Unitization.continuous_snd.comp c2)))) _
      source' := Subtype.ext (hmat_ext
        (by rw [(hglue_unit (g₁ 0).2 (g₂ 0).2 (hg_aug 0)).2.1,
              Matrix.map_one (unitizationMap p₁) (map_zero _) (map_one _)]
            change (γ₁.toContinuousMap 0).1 *
              (star ((γ₁.toContinuousMap 0).1.map (unitizationAug J₁))).map
                (scalarStarHom (Unitization ℂ J₁)) = 1
            have h0 : (γ₁.toContinuousMap 0).1 = 1 := congrArg Subtype.val γ₁.source
            rw [h0, Matrix.map_one (unitizationAug J₁) (map_zero _) (map_one _), star_one,
              Matrix.map_one (scalarStarHom (Unitization ℂ J₁)) (map_zero _) (map_one _), mul_one])
        (by rw [(hglue_unit (g₁ 0).2 (g₂ 0).2 (hg_aug 0)).2.2,
              Matrix.map_one (unitizationMap p₂) (map_zero _) (map_one _)]
            change (γ₂.toContinuousMap 0).1 *
              (star ((γ₂.toContinuousMap 0).1.map (unitizationAug J₂))).map
                (scalarStarHom (Unitization ℂ J₂)) = 1
            have h0 : (γ₂.toContinuousMap 0).1 = 1 := congrArg Subtype.val γ₂.source
            rw [h0, Matrix.map_one (unitizationAug J₂) (map_zero _) (map_one _), star_one,
              Matrix.map_one (scalarStarHom (Unitization ℂ J₂)) (map_zero _) (map_one _),
              mul_one]))
      target' := Subtype.ext (hmat_ext
        (by rw [(hglue_unit (g₁ 1).2 (g₂ 1).2 (hg_aug 1)).2.1]
            have h1 : (γ₁.toContinuousMap 1).1 = (stabilizeU hnN u).1.map (unitizationMap p₁) :=
              congrArg Subtype.val γ₁.target
            have ha : ((stabilizeU hnN u).1.map (unitizationMap p₁)).map (unitizationAug J₁) = 1 :=
              (Matrix.ext fun i j => unitizationMap_fst p₁ _).trans huN_aug
            have hsc : (star ((γ₁.toContinuousMap 1).1.map (unitizationAug J₁))).map
                (scalarStarHom (Unitization ℂ J₁)) = 1 := by
              rw [h1, ha, star_one,
                Matrix.map_one (scalarStarHom (Unitization ℂ J₁)) (map_zero _) (map_one _)]
            exact (congrArg₂ (· * ·) h1 hsc).trans (mul_one _))
        (by rw [(hglue_unit (g₁ 1).2 (g₂ 1).2 (hg_aug 1)).2.2]
            have h1 : (γ₂.toContinuousMap 1).1 = (stabilizeU hnN u).1.map (unitizationMap p₂) :=
              congrArg Subtype.val γ₂.target
            have ha : ((stabilizeU hnN u).1.map (unitizationMap p₂)).map (unitizationAug J₂) = 1 :=
              (Matrix.ext fun i j => unitizationMap_fst p₂ _).trans huN_aug
            have hsc : (star ((γ₂.toContinuousMap 1).1.map (unitizationAug J₂))).map
                (scalarStarHom (Unitization ℂ J₂)) = 1 := by
              rw [h1, ha, star_one,
                Matrix.map_one (scalarStarHom (Unitization ℂ J₂)) (map_zero _) (map_one _)]
            exact (congrArg₂ (· * ·) h1 hsc).trans (mul_one _))) }⟩
    rw [hzeq, (k1_zero_iff u).mpr ⟨N, hnN, hJ⟩, map_zero]
  · rintro ⟨y₁, y₂⟩
    obtain ⟨n₁, u₁, hu₁, hy₁⟩ := k1_surj_norm y₁
    obtain ⟨n₂, u₂, hu₂, hy₂⟩ := k1_surj_norm y₂
    let N := max n₁ n₂
    let v₁ := stabilizeU (le_max_left n₁ n₂) u₁
    let v₂ := stabilizeU (le_max_right n₁ n₂) u₂
    have hv : v₁.1.map (unitizationAug J₁) = v₂.1.map (unitizationAug J₂) := by
      rw [hstab_aug' _ hu₁, hstab_aug' _ hu₂]
    obtain ⟨hCu, hC1, hC2⟩ := hglue_unit v₁.2 v₂.2 hv
    let C : UnitaryMat (Unitization ℂ (J₁ × J₂)) N :=
      ⟨fun i j => glueUnit (v₁.1 i j) (v₂.1 i j), hCu⟩
    refine ⟨(k1ToQuot _).symm (Quotient.mk (k1Setoid _) ⟨N, C⟩), Prod.ext ?_ ?_⟩
    · apply (k1ToQuot J₁).injective
      refine (k1ToQuot_map (D₁ := J₁ × J₂) p₁ continuous_fst ⟨N, C⟩).trans ?_; rw [hy₁]
      apply Quotient.sound
      exact (k1Equiv_iff _ _).mpr ⟨N, le_rfl, le_max_left n₁ n₂, by
        have : stabilizeU le_rfl (unitarySigmaMap (unitizationMap p₁) ⟨N, C⟩).2 = v₁ :=
          Subtype.ext ((stabilizeMat_self _).trans hC1)
        exact this.symm ▸ Joined.refl _⟩
    · apply (k1ToQuot J₂).injective
      refine (k1ToQuot_map (D₁ := J₁ × J₂) p₂ continuous_snd ⟨N, C⟩).trans ?_; rw [hy₂]
      apply Quotient.sound
      exact (k1Equiv_iff _ _).mpr ⟨N, le_rfl, le_max_right n₁ n₂, by
        have : stabilizeU le_rfl (unitarySigmaMap (unitizationMap p₂) ⟨N, C⟩).2 = v₂ :=
          Subtype.ext ((stabilizeMat_self _).trans hC2)
        exact this.symm ▸ Joined.refl _⟩

private lemma prod_k0_bijective (J₁ J₂ : Type u)
    [NonUnitalCStarAlgebra J₁] [NonUnitalCStarAlgebra J₂] :
    Function.Bijective (AddMonoidHom.prod (k0Map (prodFstHom J₁ J₂))
      (k0Map (prodSndHom J₁ J₂))) := by
  let p₁ := prodFstHom J₁ J₂
  let p₂ := prodSndHom J₁ J₂
  have hmat_ext : ∀ {n : ℕ} {A B : Matrix (Fin n) (Fin n) (Unitization ℂ (J₁ × J₂))},
      A.map (unitizationMap p₁) = B.map (unitizationMap p₁) →
      A.map (unitizationMap p₂) = B.map (unitizationMap p₂) → A = B := fun h1 h2 =>
    Matrix.ext fun i j =>
      unitization_prod_ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)
  have hm : ∀ {D : Type u} [NonUnitalCStarAlgebra D]
      (ψ : Unitization ℂ (J₁ × J₂) →⋆ₐ[ℂ] Unitization ℂ D) {n : ℕ}
      (X Y : Matrix (Fin n) (Fin n) (Unitization ℂ (J₁ × J₂))),
      (X * Y).map ψ = X.map ψ * Y.map ψ := by
    intro _ _ ψ _ X Y
    exact Matrix.ext fun i j => RingHom.map_matrix_mul X Y i j ψ.toRingHom
  have hs : ∀ {D : Type u} [NonUnitalCStarAlgebra D]
      (ψ : Unitization ℂ (J₁ × J₂) →⋆ₐ[ℂ] Unitization ℂ D) {n : ℕ}
      (X : Matrix (Fin n) (Fin n) (Unitization ℂ (J₁ × J₂))),
      (star X).map ψ = star (X.map ψ) := by
    intro _ _ ψ _ X
    exact Matrix.ext fun i j => map_star ψ (X j i)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, p, S, hpS, rfl⟩ := k0_standard_rep z
    have hz1 : k0Map p₁ (k0Diff p S hpS) = 0 := congrArg Prod.fst hz
    have hz2 : k0Map p₂ (k0Diff p S hpS) = 0 := congrArg Prod.snd hz
    rw [k0Map_k0Diff] at hz1 hz2
    obtain ⟨r₁, U₁, hU₁_aug, hU₁_conj⟩ := k0Diff_eq_zero_imp_unitary _ S _ hz1
    obtain ⟨r₂, U₂, hU₂_aug, hU₂_conj⟩ := k0Diff_eq_zero_imp_unitary _ S _ hz2
    -- Stabilize to common R = max r₁ r₂ by padding the two blocks by (R - r_i)!
    let R := max r₁ r₂
    have hpad : ∀ {D : Type u} [NonUnitalCStarAlgebra D] {r : ℕ} (hr : r ≤ R)
        {q : Matrix (Fin n) (Fin n) (Unitization ℂ D)}
        (U : UnitaryMat (Unitization ℂ D) ((n + r) + (n + r))),
        U.1.map (unitizationAug D) = 1 →
        U.1 * blockDiag (blockDiag q (1 : Matrix (Fin r) (Fin r) _)) 0 * star U.1 =
          (blockDiag (blockDiag S.1 (1 : Matrix (Fin r) (Fin r) ℂ)) 0).map (scalarStarHom _) →
        ∃ V : UnitaryMat (Unitization ℂ D) ((n + R) + (n + R)),
          V.1.map (unitizationAug D) = 1 ∧
          V.1 * blockDiag (blockDiag q (1 : Matrix (Fin R) (Fin R) _)) 0 * star V.1 =
            (blockDiag (blockDiag S.1 (1 : Matrix (Fin R) (Fin R) ℂ)) 0).map (scalarStarHom _) := by
      intro D _ r hr q U hUa hUc
      let k := R - r
      have hkR : R = r + k := (Nat.add_sub_of_le hr).symm
      have hRk : r + k = R := Nat.add_sub_of_le hr
      let perm : Fin ((n + R) + (n + R)) ≃ Fin (((n + r) + (n + r)) + (k + k)) :=
        { toFun := fun i =>
            have hi2 : i.1 < (n + (r + k)) + (n + (r + k)) := by simpa only [hRk] using i.2
            if h1 : i.1 < n + r then ⟨i.1, by omega⟩
            else if h2 : i.1 < n + R then ⟨((n + r) + (n + r)) + (i.1 - (n + r)), by omega⟩
            else if h3 : i.1 < (n + R) + (n + r) then ⟨(n + r) + (i.1 - (n + R)), by omega⟩
            else ⟨((n + r) + (n + r)) + k + (i.1 - ((n + R) + (n + r))), by omega⟩
          invFun := fun j =>
            have hj2 : j.1 < ((n + r) + (n + r)) + (k + k) := j.2
            if h1 : j.1 < n + r then ⟨j.1, by change j.1 < (n + R) + (n + R); omega⟩
            else if h2 : j.1 < (n + r) + (n + r) then
              ⟨(n + R) + (j.1 - (n + r)), by change _ < (n + R) + (n + R); omega⟩
            else if h3 : j.1 < ((n + r) + (n + r)) + k then
              ⟨(n + r) + (j.1 - ((n + r) + (n + r))), by change _ < (n + R) + (n + R); omega⟩
            else ⟨(n + R) + (n + r) + (j.1 - (((n + r) + (n + r)) + k)),
              by change _ < (n + R) + (n + R); omega⟩
          left_inv := fun i => by
            have hi2 : i.1 < (n + (r + k)) + (n + (r + k)) := by simpa only [hRk] using i.2
            apply Fin.ext
            by_cases h1 : i.1 < n + r
            · dsimp only; rw [dif_pos h1]; dsimp only; rw [dif_pos h1]
            · by_cases h2 : i.1 < n + R
              · dsimp only; rw [dif_neg h1, dif_pos h2]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; dsimp only; omega
              · by_cases h3 : i.1 < (n + R) + (n + r)
                · dsimp only; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only
                  rw [dif_neg (by omega), dif_pos (by omega)]; dsimp only; omega
                · dsimp only; rw [dif_neg h1, dif_neg h2, dif_neg h3]; dsimp only
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; dsimp only; omega
          right_inv := fun j => by
            have hj2 : j.1 < ((n + r) + (n + r)) + (k + k) := j.2
            apply Fin.ext
            by_cases h1 : j.1 < n + r
            · dsimp only; rw [dif_pos h1]; dsimp only; rw [dif_pos h1]
            · by_cases h2 : j.1 < (n + r) + (n + r)
              · dsimp only; rw [dif_neg h1, dif_pos h2]; dsimp only
                rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]; dsimp only; omega
              · by_cases h3 : j.1 < ((n + r) + (n + r)) + k
                · dsimp only; rw [dif_neg h1, dif_neg h2, dif_pos h3]; dsimp only
                  rw [dif_neg (by omega), dif_pos (by omega)]; dsimp only; omega
                · dsimp only; rw [dif_neg h1, dif_neg h2, dif_neg h3]; dsimp only
                  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]; dsimp only; omega }
      have hre_mul : ∀ X Y : Matrix (Fin (((n + r) + (n + r)) + (k + k)))
          (Fin (((n + r) + (n + r)) + (k + k))) (Unitization ℂ D),
          X.submatrix perm perm * Y.submatrix perm perm = (X * Y).submatrix perm perm :=
        fun X Y => Matrix.ext fun i j => perm.sum_comp (fun l => X (perm i) l * Y l (perm j))
      have hre_star : ∀ X : Matrix (Fin (((n + r) + (n + r)) + (k + k)))
          (Fin (((n + r) + (n + r)) + (k + k))) (Unitization ℂ D),
          star (X.submatrix perm perm) = (star X).submatrix perm perm := fun _ => rfl
      let T := Unitization ℂ D
      have hre_one_u :
          (1 : Matrix (Fin (((n + r) + (n + r)) + (k + k)))
            (Fin (((n + r) + (n + r)) + (k + k))) T).submatrix perm perm = 1 :=
        Matrix.ext fun i j => by
          simp [Matrix.submatrix_apply, Matrix.one_apply, perm.injective.eq_iff]
      have hre_one_c :
          (1 : Matrix (Fin (((n + r) + (n + r)) + (k + k)))
            (Fin (((n + r) + (n + r)) + (k + k))) ℂ).submatrix perm perm = 1 :=
        Matrix.ext fun i j => by
          simp [Matrix.submatrix_apply, Matrix.one_apply, perm.injective.eq_iff]
      have hre_bd : ∀ (X : Matrix (Fin n) (Fin n) T),
          (blockDiag (blockDiag (blockDiag X (1 : Matrix (Fin r) (Fin r) T))
              (0 : Matrix (Fin (n + r)) (Fin (n + r)) T))
            (blockDiag (1 : Matrix (Fin k) (Fin k) T)
              (0 : Matrix (Fin k) (Fin k) T))).submatrix perm perm =
          blockDiag (blockDiag X (1 : Matrix (Fin R) (Fin R) T))
            (0 : Matrix (Fin (n + R)) (Fin (n + R)) T) := by
        intro X
        let A : Matrix _ _ T :=
          blockDiag (blockDiag (blockDiag X (1 : Matrix (Fin r) (Fin r) T))
              (0 : Matrix (Fin (n + r)) (Fin (n + r)) T))
            (blockDiag (1 : Matrix (Fin k) (Fin k) T) (0 : Matrix (Fin k) (Fin k) T))
        have hzero_row : ∀ a b : Fin ((n + R) + (n + R)), ¬ a.1 < n + R → A (perm a) (perm b) = 0 := by
          intro a b ha
          have ha2 : a.1 < (n + (r + k)) + (n + (r + k)) := by simpa only [hRk] using a.2
          by_cases ha3 : a.1 < (n + R) + (n + r)
          · have hp : (perm a).1 = (n + r) + (a.1 - (n + R)) := by
              simp only [perm, Equiv.coe_fn_mk]
              rw [dif_neg (by omega), dif_neg ha, dif_pos ha3]
            have hlt1 : (perm a).1 < (n + r) + (n + r) := by omega
            have hlt2 : ¬ (perm a).1 < n + r := by omega
            by_cases hb : (perm b).1 < (n + r) + (n + r)
            · by_cases hb2 : (perm b).1 < n + r <;> simp [A, blockDiag, hlt1, hlt2, hb, hb2]
            · simp [A, blockDiag, hlt1, hb]
          · have hp : (perm a).1 = ((n + r) + (n + r)) + k + (a.1 - ((n + R) + (n + r))) := by
              simp only [perm, Equiv.coe_fn_mk]
              rw [dif_neg (by omega), dif_neg ha, dif_neg ha3]
            have hlt1 : ¬ (perm a).1 < (n + r) + (n + r) := by omega
            have hlt2 : ¬ (perm a).1 - ((n + r) + (n + r)) < k := by omega
            by_cases hb : (perm b).1 < (n + r) + (n + r)
            · simp [A, blockDiag, hlt1, hb]
            · by_cases hb2 : (perm b).1 - ((n + r) + (n + r)) < k <;>
                simp [A, blockDiag, hlt1, hlt2, hb, hb2]
        have hzero_col : ∀ a b : Fin ((n + R) + (n + R)), ¬ b.1 < n + R → A (perm a) (perm b) = 0 := by
          intro a b hb
          have hb2 : b.1 < (n + (r + k)) + (n + (r + k)) := by simpa only [hRk] using b.2
          by_cases hb3 : b.1 < (n + R) + (n + r)
          · have hp : (perm b).1 = (n + r) + (b.1 - (n + R)) := by
              simp only [perm, Equiv.coe_fn_mk]
              rw [dif_neg (by omega), dif_neg hb, dif_pos hb3]
            have hlt1 : (perm b).1 < (n + r) + (n + r) := by omega
            have hlt2 : ¬ (perm b).1 < n + r := by omega
            by_cases ha : (perm a).1 < (n + r) + (n + r)
            · by_cases ha2 : (perm a).1 < n + r <;> simp [A, blockDiag, ha, ha2, hlt1, hlt2]
            · simp [A, blockDiag, ha, hlt1]
          · have hp : (perm b).1 = ((n + r) + (n + r)) + k + (b.1 - ((n + R) + (n + r))) := by
              simp only [perm, Equiv.coe_fn_mk]
              rw [dif_neg (by omega), dif_neg hb, dif_neg hb3]
            have hlt1 : ¬ (perm b).1 < (n + r) + (n + r) := by omega
            have hlt2 : ¬ (perm b).1 - ((n + r) + (n + r)) < k := by omega
            by_cases ha : (perm a).1 < (n + r) + (n + r)
            · simp [A, blockDiag, ha, hlt1]
            · by_cases ha2 : (perm a).1 - ((n + r) + (n + r)) < k <;>
                simp [A, blockDiag, ha, ha2, hlt1, hlt2]
        refine Matrix.ext fun i j => ?_
        change A (perm i) (perm j) = blockDiag (blockDiag X (1 : Matrix (Fin R) (Fin R) T)) 0 i j
        by_cases hiR : i.1 < n + R
        · by_cases hjR : j.1 < n + R
          · have hp1 : ∀ a : Fin ((n + R) + (n + R)), a.1 < n + r → (perm a).1 = a.1 := fun a h => by
              simp only [perm, Equiv.coe_fn_mk, dif_pos h]
            have hp2 : ∀ a : Fin ((n + R) + (n + R)), ¬ a.1 < n + r → a.1 < n + R →
                (perm a).1 = ((n + r) + (n + r)) + (a.1 - (n + r)) := fun a h1 h2 => by
              simp only [perm, Equiv.coe_fn_mk, dif_neg h1, dif_pos h2]
            by_cases h1 : i.1 < n + r <;> by_cases j1 : j.1 < n + r
            · have hi := hp1 i h1; have hj := hp1 j j1
              have hi' : (perm i).1 < (n + r) + (n + r) := by omega
              have hj' : (perm j).1 < (n + r) + (n + r) := by omega
              have hi'' : (perm i).1 < n + r := by omega
              have hj'' : (perm j).1 < n + r := by omega
              change A (perm i) (perm j) = _
              dsimp only [A, blockDiag]
              rw [dif_pos hi', dif_pos hj', dif_pos hi'', dif_pos hj'', dif_pos hiR, dif_pos hjR]
              by_cases hi0 : i.1 < n <;> by_cases hj0 : j.1 < n
              · have hi0' : (perm i).1 < n := by omega
                have hj0' : (perm j).1 < n := by omega
                rw [dif_pos hi0', dif_pos hj0', dif_pos hi0, dif_pos hj0]
                congr 1 <;> exact Fin.ext (by assumption)
              · have hi0' : (perm i).1 < n := by omega
                have hj0' : ¬ (perm j).1 < n := by omega
                rw [dif_pos hi0', dif_neg hj0', dif_pos hi0, dif_neg hj0]
              · have hi0' : ¬ (perm i).1 < n := by omega
                have hj0' : (perm j).1 < n := by omega
                rw [dif_neg hi0', dif_pos hj0', dif_neg hi0, dif_pos hj0]
              · have hi0' : ¬ (perm i).1 < n := by omega
                have hj0' : ¬ (perm j).1 < n := by omega
                have heq : (perm i).1 - n = (perm j).1 - n ↔ i.1 - n = j.1 - n := by omega
                rw [dif_neg hi0', dif_neg hj0', dif_neg hi0, dif_neg hj0]
                simp only [Matrix.one_apply, Fin.ext_iff, heq]
            · have hi := hp1 i h1; have hj := hp2 j j1 hjR
              have hi' : (perm i).1 < (n + r) + (n + r) := by omega
              have hj' : ¬ (perm j).1 < (n + r) + (n + r) := by omega
              have hj0 : ¬ j.1 < n := by omega
              simp only [A, blockDiag, hiR, hjR, hi', hj', hj0, ↓reduceDIte]
              by_cases hi0 : i.1 < n
              · simp only [hi0, ↓reduceDIte]
              · have hne : i.1 - n ≠ j.1 - n := by omega
                simp only [hi0, ↓reduceDIte, Matrix.one_apply, Fin.ext_iff, hne, ↓reduceIte]
            · have hi := hp2 i h1 hiR; have hj := hp1 j j1
              have hi' : ¬ (perm i).1 < (n + r) + (n + r) := by omega
              have hj' : (perm j).1 < (n + r) + (n + r) := by omega
              have hi0 : ¬ i.1 < n := by omega
              simp only [A, blockDiag, hiR, hjR, hi', hj', hi0, ↓reduceDIte]
              by_cases hj0 : j.1 < n
              · simp only [hj0, ↓reduceDIte]
              · have hne : i.1 - n ≠ j.1 - n := by omega
                simp only [hj0, ↓reduceDIte, Matrix.one_apply, Fin.ext_iff, hne, ↓reduceIte]
            · have hi := hp2 i h1 hiR; have hj := hp2 j j1 hjR
              have hi' : ¬ (perm i).1 < (n + r) + (n + r) := by omega
              have hj' : ¬ (perm j).1 < (n + r) + (n + r) := by omega
              have hik : (perm i).1 - ((n + r) + (n + r)) < k := by omega
              have hjk : (perm j).1 - ((n + r) + (n + r)) < k := by omega
              have hi0 : ¬ i.1 < n := by omega
              have hj0 : ¬ j.1 < n := by omega
              have heq : ((perm i).1 - ((n + r) + (n + r)) = (perm j).1 - ((n + r) + (n + r))) ↔
                  (i.1 - n = j.1 - n) := by omega
              simp only [A, blockDiag, hiR, hjR, hi', hj', hik, hjk, hi0, hj0, ↓reduceDIte,
                Matrix.one_apply, Fin.ext_iff, heq]
          · rw [hzero_col i j hjR]; simp [blockDiag, hiR, hjR]
        · rw [hzero_row i j hiR]; simp [blockDiag, hiR]
      let W0 : UnitaryMat (Unitization ℂ D) (((n + r) + (n + r)) + (k + k)) :=
        ⟨blockDiag U.1 1, unitary_blockDiag U ⟨1, by simp⟩⟩
      let W : UnitaryMat (Unitization ℂ D) ((n + R) + (n + R)) :=
        ⟨W0.1.submatrix perm perm,
          by rw [hre_star, hre_mul, W0.2.1, hre_one_u],
          by rw [hre_star, hre_mul, W0.2.2, hre_one_u]⟩
      refine ⟨W, ?_, ?_⟩
      · have hW0a : W0.1.map (unitizationAug D) = 1 := by
          simp [W0, blockDiag_map (unitizationAug D), hUa,
            Matrix.map_one _ (map_zero _) (map_one _), blockDiag_one]
        change (W0.1.map (unitizationAug D)).submatrix perm perm = 1
        rw [hW0a, hre_one_c]
      · change W0.1.submatrix perm perm * _ * star (W0.1.submatrix perm perm) = _
        rw [← hre_bd q, hre_star, hre_mul, hre_mul]
        simp only [W0, blockDiag_star, blockDiag_mul, star_one, one_mul, mul_one, hUc]
        let ηD := scalarStarHom (Unitization ℂ D)
        have hSbd := hre_bd (S.1.map ηD)
        have hlhs : blockDiag (blockDiag (S.1.map ηD) (1 : Matrix (Fin r) (Fin r) T))
            (0 : Matrix (Fin (n + r)) (Fin (n + r)) T) =
            (blockDiag (blockDiag S.1 (1 : Matrix (Fin r) (Fin r) ℂ))
              (0 : Matrix (Fin (n + r)) (Fin (n + r)) ℂ)).map ηD := by
          rw [blockDiag_map ηD, blockDiag_map ηD,
            Matrix.map_one ηD (map_zero _) (map_one _),
            Matrix.map_zero ηD (map_zero _)]
        have hrhs : blockDiag (blockDiag (S.1.map ηD) (1 : Matrix (Fin R) (Fin R) T))
            (0 : Matrix (Fin (n + R)) (Fin (n + R)) T) =
            (blockDiag (blockDiag S.1 (1 : Matrix (Fin R) (Fin R) ℂ))
              (0 : Matrix (Fin (n + R)) (Fin (n + R)) ℂ)).map ηD := by
          rw [blockDiag_map ηD, blockDiag_map ηD,
            Matrix.map_one ηD (map_zero _) (map_one _),
            Matrix.map_zero ηD (map_zero _)]
        rw [hlhs, hrhs] at hSbd
        exact hSbd
    obtain ⟨V₁, hV₁a, hV₁c⟩ := hpad (le_max_left r₁ r₂) U₁ hU₁_aug hU₁_conj
    obtain ⟨V₂, hV₂a, hV₂c⟩ := hpad (le_max_right r₁ r₂) U₂ hU₂_aug hU₂_conj
    let M := (n + R) + (n + R)
    let Vmat : Matrix (Fin M) (Fin M) (Unitization ℂ (J₁ × J₂)) :=
      fun i j => glueUnit (V₁.1 i j) (V₂.1 i j)
    have hV1 : Vmat.map (unitizationMap p₁) = V₁.1 :=
      Matrix.ext fun i j => (glueUnit_maps (by
        change (V₁.1.map (unitizationAug J₁)) i j = (V₂.1.map (unitizationAug J₂)) i j
        rw [hV₁a, hV₂a])).1
    have hV2 : Vmat.map (unitizationMap p₂) = V₂.1 :=
      Matrix.ext fun i j => (glueUnit_maps (by
        change (V₁.1.map (unitizationAug J₁)) i j = (V₂.1.map (unitizationAug J₂)) i j
        rw [hV₁a, hV₂a])).2.1
    let V : UnitaryMat (Unitization ℂ (J₁ × J₂)) M :=
      ⟨Vmat,
        hmat_ext (by rw [hm, hs, hV1, V₁.2.1, Matrix.map_one _ (map_zero _) (map_one _)])
                 (by rw [hm, hs, hV2, V₂.2.1, Matrix.map_one _ (map_zero _) (map_one _)]),
        hmat_ext (by rw [hm, hs, hV1, V₁.2.2, Matrix.map_one _ (map_zero _) (map_one _)])
                 (by rw [hm, hs, hV2, V₂.2.2, Matrix.map_one _ (map_zero _) (map_one _)])⟩
    let PM : {q : Matrix (Fin M) (Fin M) (Unitization ℂ (J₁ × J₂)) // IsStarProjection q} :=
      ⟨blockDiag (blockDiag p.1 (1 : Matrix (Fin R) (Fin R) _)) 0,
        isStarProj_blockDiag (isStarProj_blockDiag p.2 (isStarProj_one _ _)) (isStarProj_zero _ _)⟩
    let SM : Matrix (Fin M) (Fin M) (Unitization ℂ (J₁ × J₂)) :=
      (blockDiag (blockDiag S.1 (1 : Matrix (Fin R) (Fin R) ℂ)) 0).map (scalarStarHom _)
    have hVconj : V.1 * PM.1 * star V.1 = SM := hmat_ext
      (by rw [hm, hm, hs, hV1]
          have hPM1 : PM.1.map (unitizationMap p₁) =
              blockDiag (blockDiag (p.1.map (unitizationMap p₁)) (1 : Matrix (Fin R) (Fin R) _)) 0 := by
            simp only [PM, blockDiag_map (unitizationMap p₁),
              Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
          have hSM1 : SM.map (unitizationMap p₁) =
              (blockDiag (blockDiag S.1 (1 : Matrix (Fin R) (Fin R) ℂ)) 0).map (scalarStarHom _) :=
            Matrix.ext fun i j => AlgHomClass.commutes (unitizationMap p₁) _
          rw [hPM1, hSM1]; exact hV₁c)
      (by rw [hm, hm, hs, hV2]
          have hPM2 : PM.1.map (unitizationMap p₂) =
              blockDiag (blockDiag (p.1.map (unitizationMap p₂)) (1 : Matrix (Fin R) (Fin R) _)) 0 := by
            simp only [PM, blockDiag_map (unitizationMap p₂),
              Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
          have hSM2 : SM.map (unitizationMap p₂) =
              (blockDiag (blockDiag S.1 (1 : Matrix (Fin R) (Fin R) ℂ)) 0).map (scalarStarHom _) :=
            Matrix.ext fun i j => AlgHomClass.commutes (unitizationMap p₂) _
          rw [hPM2, hSM2]; exact hV₂c)
    have hmv := k0Cls_unitary_conj V PM
    have hSM_proj : IsStarProjection SM :=
      (projSigmaMap (scalarStarHom _) ⟨M, ⟨_, isStarProj_blockDiag
        (isStarProj_blockDiag S.2 (isStarProj_one _ _)) (isStarProj_zero _ _)⟩⟩).2.2
    have hcls : k0Cls ⟨M, PM⟩ = k0Cls ⟨M, ⟨SM, hSM_proj⟩⟩ := by
      refine (k0Cls_of_mvN hmv).trans ?_
      congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hVconj))
    have hPM_c : k0Cls ⟨M, PM⟩ = k0Cls ⟨n, p⟩ + k0Cls ⟨R, ⟨1, isStarProj_one _ R⟩⟩ := by
      let oP : ProjSigma (Unitization ℂ (J₁ × J₂)) := ⟨R, ⟨1, isStarProj_one _ R⟩⟩
      let zP : ProjSigma (Unitization ℂ (J₁ × J₂)) := ⟨n + R, ⟨0, isStarProj_zero _ (n + R)⟩⟩
      refine (k0Cls_add (projAdd ⟨n, p⟩ oP) zP).trans ?_
      rw [k0Cls_add ⟨n, p⟩ oP, k0Cls_zeroU (n + R), add_zero]
    have hSM_c : k0Cls ⟨M, ⟨SM, hSM_proj⟩⟩ =
        k0Cls (projSigmaMap (scalarStarHom _) ⟨n, S⟩) + k0Cls ⟨R, ⟨1, isStarProj_one _ _⟩⟩ := by
      have : (⟨M, ⟨SM, hSM_proj⟩⟩ : ProjSigma _) =
          projAdd (projAdd (projSigmaMap (scalarStarHom _) ⟨n, S⟩)
            ⟨R, ⟨1, isStarProj_one _ _⟩⟩) ⟨n + R, ⟨0, isStarProj_zero _ _⟩⟩ := by
        refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
        simp only [SM, projSigmaMap, projAdd,
          blockDiag_map (scalarStarHom (Unitization ℂ (J₁ × J₂))),
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _)]
      let sP := projSigmaMap (scalarStarHom (Unitization ℂ (J₁ × J₂))) ⟨n, S⟩
      let oP : ProjSigma (Unitization ℂ (J₁ × J₂)) := ⟨R, ⟨1, isStarProj_one _ _⟩⟩
      let zP : ProjSigma (Unitization ℂ (J₁ × J₂)) := ⟨n + R, ⟨0, isStarProj_zero _ _⟩⟩
      rw [this, k0Cls_add (projAdd sP oP) zP, k0Cls_add sP oP, k0Cls_zero, add_zero]
    rw [hPM_c, hSM_c] at hcls
    exact Subtype.ext (sub_eq_zero.mpr (add_right_cancel hcls))
  · rintro ⟨y₁, y₂⟩
    obtain ⟨n₁, q₁, S₁, hq₁, rfl⟩ := k0_standard_rep y₁
    obtain ⟨n₂, q₂, S₂, hq₂, rfl⟩ := k0_standard_rep y₂
    let N := n₁ + n₂
    let S : {q : Matrix (Fin N) (Fin N) ℂ // IsStarProjection q} :=
      ⟨blockDiag S₁.1 S₂.1, isStarProj_blockDiag S₁.2 S₂.2⟩
    let Q₁ : Matrix (Fin N) (Fin N) (Unitization ℂ J₁) :=
      blockDiag q₁.1 (S₂.1.map (scalarStarHom _))
    let Q₂ : Matrix (Fin N) (Fin N) (Unitization ℂ J₂) :=
      blockDiag (S₁.1.map (scalarStarHom _)) q₂.1
    have hQ₁p : IsStarProjection Q₁ :=
      isStarProj_blockDiag q₁.2 (projSigmaMap (scalarStarHom _) ⟨n₂, S₂⟩).2.2
    have hQ₂p : IsStarProjection Q₂ :=
      isStarProj_blockDiag (projSigmaMap (scalarStarHom _) ⟨n₁, S₁⟩).2.2 q₂.2
    have hQ₁a : Q₁.map (unitizationAug J₁) = S.1 := by
      dsimp only [Q₁, S]; rw [blockDiag_map (unitizationAug J₁), hq₁]
      exact congrArg (blockDiag S₁.1) (Matrix.ext fun i j => unitizationAug_scalar (D := J₁) (S₂.1 i j))
    have hQ₂a : Q₂.map (unitizationAug J₂) = S.1 := by
      dsimp only [Q₂, S]; rw [blockDiag_map (unitizationAug J₂), hq₂]
      exact congrArg (fun X => blockDiag X S₂.1) (Matrix.ext fun i j => unitizationAug_scalar (D := J₂) (S₁.1 i j))
    let Q : Matrix (Fin N) (Fin N) (Unitization ℂ (J₁ × J₂)) :=
      fun i j => glueUnit (Q₁ i j) (Q₂ i j)
    have hQm1 : Q.map (unitizationMap p₁) = Q₁ :=
      Matrix.ext fun i j => (glueUnit_maps (by
        change (Q₁.map (unitizationAug J₁)) i j = (Q₂.map (unitizationAug J₂)) i j
        rw [hQ₁a, hQ₂a])).1
    have hQm2 : Q.map (unitizationMap p₂) = Q₂ :=
      Matrix.ext fun i j => (glueUnit_maps (by
        change (Q₁.map (unitizationAug J₁)) i j = (Q₂.map (unitizationAug J₂)) i j
        rw [hQ₁a, hQ₂a])).2.1
    have hQa : Q.map (unitizationAug (J₁ × J₂)) = S.1 :=
      (Matrix.ext fun i j => (glueUnit_maps (by
        change (Q₁.map (unitizationAug J₁)) i j = (Q₂.map (unitizationAug J₂)) i j
        rw [hQ₁a, hQ₂a])).2.2).trans hQ₁a
    have hQp : IsStarProjection Q :=
      ⟨hmat_ext (by rw [hm, hQm1, hQ₁p.isIdempotentElem.eq])
                (by rw [hm, hQm2, hQ₂p.isIdempotentElem.eq]),
       hmat_ext (by rw [hs, hQm1, hQ₁p.isSelfAdjoint.star_eq])
                (by rw [hs, hQm2, hQ₂p.isSelfAdjoint.star_eq])⟩
    refine ⟨k0Diff ⟨Q, hQp⟩ S hQa, Prod.ext ?_ ?_⟩
    · simp only [AddMonoidHom.prod_apply, k0Map_k0Diff]
      apply Subtype.ext
      have h1 : projSigmaMap (unitizationMap p₁) ⟨N, ⟨Q, hQp⟩⟩ =
          projAdd ⟨n₁, q₁⟩ (projSigmaMap (scalarStarHom _) ⟨n₂, S₂⟩) :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext hQm1))
      have h2 : projSigmaMap (scalarStarHom (Unitization ℂ J₁)) ⟨N, S⟩ =
          projAdd (projSigmaMap (scalarStarHom _) ⟨n₁, S₁⟩)
            (projSigmaMap (scalarStarHom _) ⟨n₂, S₂⟩) :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext
          (blockDiag_map (scalarStarHom (Unitization ℂ J₁)) S₁.1 S₂.1)))
      change k0Cls (projSigmaMap (unitizationMap p₁) ⟨N, ⟨Q, hQp⟩⟩) -
        k0Cls (projSigmaMap (scalarStarHom _) ⟨N, S⟩) = k0Cls ⟨n₁, q₁⟩ - k0Cls _
      rw [h1, h2, k0Cls_add ⟨n₁, q₁⟩ (projSigmaMap (scalarStarHom (Unitization ℂ J₁)) ⟨n₂, S₂⟩),
        k0Cls_add (projSigmaMap (scalarStarHom (Unitization ℂ J₁)) ⟨n₁, S₁⟩)
          (projSigmaMap (scalarStarHom (Unitization ℂ J₁)) ⟨n₂, S₂⟩)]; abel
    · simp only [AddMonoidHom.prod_apply, k0Map_k0Diff]
      apply Subtype.ext
      have h1 : projSigmaMap (unitizationMap p₂) ⟨N, ⟨Q, hQp⟩⟩ =
          projAdd (projSigmaMap (scalarStarHom _) ⟨n₁, S₁⟩) ⟨n₂, q₂⟩ :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext hQm2))
      have h2 : projSigmaMap (scalarStarHom (Unitization ℂ J₂)) ⟨N, S⟩ =
          projAdd (projSigmaMap (scalarStarHom _) ⟨n₁, S₁⟩)
            (projSigmaMap (scalarStarHom _) ⟨n₂, S₂⟩) :=
        Sigma.ext rfl (heq_of_eq (Subtype.ext
          (blockDiag_map (scalarStarHom (Unitization ℂ J₂)) S₁.1 S₂.1)))
      change k0Cls (projSigmaMap (unitizationMap p₂) ⟨N, ⟨Q, hQp⟩⟩) -
        k0Cls (projSigmaMap (scalarStarHom _) ⟨N, S⟩) = k0Cls ⟨n₂, q₂⟩ - k0Cls _
      rw [h1, h2, k0Cls_add (projSigmaMap (scalarStarHom (Unitization ℂ J₂)) ⟨n₁, S₁⟩) ⟨n₂, q₂⟩,
        k0Cls_add (projSigmaMap (scalarStarHom (Unitization ℂ J₂)) ⟨n₁, S₁⟩)
          (projSigmaMap (scalarStarHom (Unitization ℂ J₂)) ⟨n₂, S₂⟩)]; abel

open OMA.S_mo_98078

end MatrixProofs

private lemma bartle_graves_lift {Z : Type u} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (hL : Function.Surjective L) (h : C(Z, F)) :
    ∃ g : C(Z, E), ∀ z : Z, L (g z) = h z := by
  obtain ⟨C, hC_pos, hpre⟩ := L.exists_preimage_norm_le hL
  have happrox : ∀ r : C(Z, F), ∃ g₀ : C(Z, E),
      ‖g₀‖ ≤ C * ‖r‖ ∧ ‖r - ⟨fun z => L (g₀ z), L.continuous.comp g₀.continuous⟩‖ ≤ (1 / 2) * ‖r‖ := by
    intro r
    by_cases hr0 : ‖r‖ = 0
    · refine ⟨0, by simp [hr0], ?_⟩
      have h0 : (⟨fun z => L ((0 : C(Z, E)) z), L.continuous.comp (0 : C(Z, E)).continuous⟩ : C(Z, F)) = 0 := by ext; simp
      rw [h0, sub_zero, hr0, mul_zero]
    · have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (Ne.symm hr0)
      let ε : ℝ := (1 / 2) * ‖r‖
      have hε : 0 < ε := by positivity
      let U : Z → Set Z := fun z₀ => {z | ‖r z - r z₀‖ < ε}
      have hU_open : ∀ z₀, IsOpen (U z₀) := fun z₀ =>
        isOpen_lt (r.continuous.sub continuous_const).norm continuous_const
      have hU_cov : (Set.univ : Set Z) ⊆ ⋃ z₀, U z₀ := fun z _ =>
        Set.mem_iUnion.mpr ⟨z, by simp [U, hε]⟩
      obtain ⟨ρ, hρ_sub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU_open hU_cov
      choose e he_eq he_norm using fun z₀ : Z => hpre (r z₀)
      let gfn : Z → E := fun z => ∑ᶠ z₀, ((ρ z₀ z : ℝ) : ℂ) • e z₀
      have hg_cont : Continuous gfn := by
        rw [continuous_iff_continuousAt]
        intro z
        obtain ⟨I, hI⟩ := ρ.exists_finset_nhds z
        have heq : gfn =ᶠ[nhds z] fun w => ∑ z₀ ∈ I, ((ρ z₀ w : ℝ) : ℂ) • e z₀ := by
          filter_upwards [hI] with w ⟨_, hsupp⟩
          have hsub : (Function.support fun z₀ => ((ρ z₀ w : ℝ) : ℂ) • e z₀) ⊆ ↑I := fun z₀ hz₀ =>
            hsupp (fun h0 => hz₀ (by simp [h0]))
          exact finsum_eq_sum_of_support_subset _ hsub
        exact ContinuousAt.congr
          (continuous_finsetSum I fun z₀ _ =>
            (Complex.continuous_ofReal.comp (ρ z₀).continuous).smul continuous_const).continuousAt
          heq.symm
      refine ⟨⟨gfn, hg_cont⟩, ?_, ?_⟩
      · refine (ContinuousMap.norm_le _ (mul_nonneg hC_pos.le (norm_nonneg r))).mpr fun z => ?_
        obtain ⟨I, hI⟩ := ρ.exists_finset_nhds z
        obtain ⟨hsum1, hsupp⟩ := hI.self_of_nhds
        have hsub : (Function.support fun z₀ => ((ρ z₀ z : ℝ) : ℂ) • e z₀) ⊆ ↑I := fun z₀ hz₀ =>
          hsupp (fun h0 => hz₀ (by simp [h0]))
        change ‖gfn z‖ ≤ C * ‖r‖
        rw [show gfn z = _ from finsum_eq_sum_of_support_subset _ hsub]
        calc ‖∑ z₀ ∈ I, ((ρ z₀ z : ℝ) : ℂ) • e z₀‖
            ≤ ∑ z₀ ∈ I, ‖((ρ z₀ z : ℝ) : ℂ) • e z₀‖ := norm_sum_le _ _
          _ ≤ ∑ z₀ ∈ I, ρ z₀ z * (C * ‖r‖) := Finset.sum_le_sum fun z₀ _ => by
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg z₀ z)]
              exact mul_le_mul_of_nonneg_left
                ((he_norm z₀).trans (mul_le_mul_of_nonneg_left (r.norm_coe_le_norm z₀) hC_pos.le))
                (ρ.nonneg z₀ z)
          _ = C * ‖r‖ := by rw [← Finset.sum_mul, hsum1, one_mul]
      · refine (ContinuousMap.norm_le _ hε.le).mpr fun z => ?_
        obtain ⟨I, hI⟩ := ρ.exists_finset_nhds z
        obtain ⟨hsum1, hsupp⟩ := hI.self_of_nhds
        have hsub : (Function.support fun z₀ => ((ρ z₀ z : ℝ) : ℂ) • e z₀) ⊆ ↑I := fun z₀ hz₀ =>
          hsupp (fun h0 => hz₀ (by simp [h0]))
        have hgz : L (gfn z) = ∑ z₀ ∈ I, ((ρ z₀ z : ℝ) : ℂ) • r z₀ := by
          rw [show gfn z = _ from finsum_eq_sum_of_support_subset _ hsub, map_sum]
          exact Finset.sum_congr rfl fun z₀ _ => by rw [map_smul, he_eq z₀]
        have hrz : r z = ∑ z₀ ∈ I, ((ρ z₀ z : ℝ) : ℂ) • r z := by
          rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum1, Complex.ofReal_one, one_smul]
        change ‖r z - L (gfn z)‖ ≤ ε
        rw [hgz]
        conv_lhs => rw [hrz]
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ z₀ ∈ I, (((ρ z₀ z : ℝ) : ℂ) • r z - ((ρ z₀ z : ℝ) : ℂ) • r z₀)‖
            ≤ ∑ z₀ ∈ I, ρ z₀ z * ε := (norm_sum_le _ _).trans (Finset.sum_le_sum fun z₀ _ => by
              rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (ρ.nonneg z₀ z)]
              by_cases h0 : ρ z₀ z = 0
              · simp [h0]
              · have hzU : z ∈ U z₀ :=
                  hρ_sub z₀ (subset_tsupport _ (Function.mem_support.mpr h0))
                exact mul_le_mul_of_nonneg_left (le_of_lt hzU) (ρ.nonneg z₀ z))
          _ = ε := by rw [← Finset.sum_mul, hsum1, one_mul]
  choose step hstep_g hstep_r using happrox
  let rem : ℕ → C(Z, F) := fun k =>
    Nat.rec h (fun _ rk => rk - ⟨fun z => L (step rk z), L.continuous.comp (step rk).continuous⟩) k
  have hrem_norm : ∀ k : ℕ, ‖rem k‖ ≤ (1 / 2 : ℝ) ^ k * ‖h‖ := by
    intro k; induction k with
    | zero => simp [rem]
    | succ k ih =>
        calc ‖rem (k + 1)‖ ≤ (1 / 2) * ‖rem k‖ := hstep_r (rem k)
          _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖h‖) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = (1 / 2 : ℝ) ^ (k + 1) * ‖h‖ := by ring
  have hsum : Summable (fun k : ℕ => step (rem k)) :=
    Summable.of_norm_bounded
      (((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right
        ‖h‖).mul_left C)
      fun k => (hstep_g (rem k)).trans (mul_le_mul_of_nonneg_left (hrem_norm k) hC_pos.le)
  refine ⟨∑' k : ℕ, step (rem k), fun z => ?_⟩
  have heval : HasSum (fun k : ℕ => L (step (rem k) z)) (L ((∑' k : ℕ, step (rem k)) z)) := by
    have hev : Continuous (fun f : C(Z, E) => L (f z)) :=
      L.continuous.comp (continuous_eval_const z)
    exact ((hev.tendsto _).comp hsum.hasSum).congr fun s => by
      simp [ContinuousMap.coe_sum, map_sum]
  have hpartial : ∀ m : ℕ, (∑ k ∈ Finset.range m, L (step (rem k) z)) = h z - rem m z := by
    intro m; induction m with
    | zero => simp [rem]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        change h z - rem m z + L (step (rem m) z) = h z - (rem m z - L (step (rem m) z))
        abel
  have hrem_tend : Filter.Tendsto (fun m : ℕ => h z - rem m z) Filter.atTop (nhds (h z)) := by
    have h0 : Filter.Tendsto (fun m : ℕ => rem m z) Filter.atTop (nhds 0) :=
      squeeze_zero_norm
        (fun m => ((rem m).norm_coe_le_norm z).trans (hrem_norm m))
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const ‖h‖)
    simpa using tendsto_const_nhds.sub h0
  have htend2 : Filter.Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, L (step (rem k) z))
      Filter.atTop (nhds (h z)) := by simpa only [hpartial] using hrem_tend
  exact tendsto_nhds_unique heval.tendsto_sum_nat htend2

private lemma cone_contract_data (X Y : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    ∃ (Φ : unitInterval → (ConeAlg X Y →⋆ₙₐ[ℂ] ConeAlg X Y)),
      Continuous (fun p : unitInterval × ConeAlg X Y => Φ p.1 p.2) ∧
      (∀ q, Φ 0 q = q) ∧ (∀ q, Φ 1 q = 0) := by
  let aff : unitInterval → unitInterval → unitInterval := fun s t =>
    ⟨s.1 + (1 - s.1) * t.1,
      ⟨add_nonneg s.2.1 (mul_nonneg (sub_nonneg.mpr s.2.2) t.2.1),
       by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
  have haff_cont : Continuous (fun p : unitInterval × unitInterval => aff p.1 p.2) :=
    Continuous.subtype_mk
      ((continuous_subtype_val.comp continuous_fst).add
        (((continuous_const : Continuous fun _ => (1 : ℝ)).sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp continuous_snd))) _
  let Φ : unitInterval → (ConeAlg X Y →⋆ₙₐ[ℂ] ConeAlg X Y) := fun s =>
    { toFun := fun f =>
        ⟨⟨fun t => f.1 (aff s t),
          f.1.continuous.comp (haff_cont.comp (continuous_const.prodMk continuous_id))⟩,
         by
           have h1 : aff s 1 = 1 := Subtype.ext (by simp [aff])
           change f.1 (aff s 1) = 0; rw [h1]; exact f.2⟩
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }
  refine ⟨Φ, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk
      (ContinuousMap.continuous_of_continuous_uncurry
        (fun p : unitInterval × ConeAlg X Y => (Φ p.1 p.2).1) ?_) _
    exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (haff_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  · intro q; apply Subtype.ext; apply ContinuousMap.ext; intro t
    have ht : aff 0 t = t := Subtype.ext (by simp [aff])
    change q.1 (aff 0 t) = q.1 t; rw [ht]
  · intro q; apply Subtype.ext; apply ContinuousMap.ext; intro t
    have ht : aff 1 t = 1 := Subtype.ext (by simp [aff])
    change q.1 (aff 1 t) = 0; rw [ht]; exact q.2

private lemma lift_path_gen {S T D : Type u}
    [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    (L : D →L[ℂ] C(T, ℂ)) (hL_surj : Function.Surjective L)
    (h : C(unitInterval × S, C(T, ℂ)))
    (hh0 : ∀ x, h (0, x) = 0) (hh1 : ∀ x, h (1, x) = 0) :
    ∃ F : C(unitInterval, C(S, D)),
      F 0 = 0 ∧ F 1 = 0 ∧ ∀ t x y, L (F t x) y = h (t, x) y := by
  obtain ⟨g, hg⟩ := bartle_graves_lift L hL_surj h
  let g' : C(unitInterval × S, D) :=
    ⟨fun tx => g tx - ((1 - tx.1.1 : ℝ) : ℂ) • g (0, tx.2) - (tx.1.1 : ℂ) • g (1, tx.2), by
      have hc1 : Continuous (fun p : unitInterval × S => ((1 - p.1.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_const : Continuous fun _ : unitInterval × S => (1 : ℝ)).sub
            (continuous_subtype_val.comp continuous_fst))
      have hc2 : Continuous (fun p : unitInterval × S => (p.1.1 : ℂ)) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have hg0c : Continuous (fun p : unitInterval × S => g (0, p.2)) :=
        g.continuous.comp ((continuous_const : Continuous fun _ : unitInterval × S =>
          (0 : unitInterval)).prodMk continuous_snd)
      have hg1c : Continuous (fun p : unitInterval × S => g (1, p.2)) :=
        g.continuous.comp ((continuous_const : Continuous fun _ : unitInterval × S =>
          (1 : unitInterval)).prodMk continuous_snd)
      exact (g.continuous.sub (hc1.smul hg0c)).sub (hc2.smul hg1c)⟩
  refine ⟨⟨fun t => ⟨fun x => g' (t, x),
      g'.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _ g'.continuous⟩,
    by ext x; simp [g'],
    by ext x; simp [g'],
    fun t x y => ?_⟩
  have hg0 : L (g (0, x)) = 0 := (hg (0, x)).trans (hh0 x)
  have hg1 : L (g (1, x)) = 0 := (hg (1, x)).trans (hh1 x)
  change L (g' (t, x)) y = h (t, x) y
  simp [g', map_sub, map_smul, hg0, hg1, hg]

private lemma lift_qY_path {X Y H₂ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)} [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) (hpY_surj : Function.Surjective pY)
    (a : C(unitInterval, ConeAlg X Y)) (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    ∃ F : C(unitInterval, C(X, B)),
      F 0 = 0 ∧ F 1 = 0 ∧ ∀ t, pointwiseQuotY X Y hpY (F t) = (a t).1 0 := by
  let L : B →L[ℂ] C(Y, ℂ) :=
    { toFun := pY, map_add' := map_add pY, map_smul' := map_smul pY, cont := hpY }
  have hh_unc : Continuous (fun p : (unitInterval × X) × Y => ((a p.1.1).1 0) (p.1.2, p.2)) :=
    continuous_eval.comp
      (((continuous_eval_const (0 : unitInterval)).comp
        (continuous_subtype_val.comp (a.continuous.comp
          (continuous_fst.comp continuous_fst)))).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  let h : C(unitInterval × X, C(Y, ℂ)) := ContinuousMap.curry ⟨_, hh_unc⟩
  obtain ⟨F, hF0, hF1, hFq⟩ := lift_path_gen L hpY_surj h
    (fun x => by ext y; simp [h, ha0]) (fun x => by ext y; simp [h, ha1])
  exact ⟨F, hF0, hF1, fun t => ContinuousMap.ext fun ⟨x, y⟩ => hFq t x y⟩

private lemma lift_qX_path {X Y H₁ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)} [IsClosed (A : Set (H₁ →L[ℂ] H₁))]
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX) (hpX_surj : Function.Surjective pX)
    (a : C(unitInterval, ConeAlg X Y)) (ha0 : a 0 = 0) (ha1 : a 1 = 0) :
    ∃ G : C(unitInterval, C(Y, A)),
      G 0 = 0 ∧ G 1 = 0 ∧ ∀ t, pointwiseQuotX X Y hpX (G t) = (a t).1 0 := by
  let L : A →L[ℂ] C(X, ℂ) :=
    { toFun := pX, map_add' := map_add pX, map_smul' := map_smul pX, cont := hpX }
  have hh_unc : Continuous (fun p : (unitInterval × Y) × X => ((a p.1.1).1 0) (p.2, p.1.2)) :=
    continuous_eval.comp
      (((continuous_eval_const (0 : unitInterval)).comp
        (continuous_subtype_val.comp (a.continuous.comp
          (continuous_fst.comp continuous_fst)))).prodMk
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  let h : C(unitInterval × Y, C(X, ℂ)) := ContinuousMap.curry ⟨_, hh_unc⟩
  obtain ⟨G, hG0, hG1, hGq⟩ := lift_path_gen L hpX_surj h
    (fun y => by ext x; simp [h, ha0]) (fun y => by ext x; simp [h, ha1])
  exact ⟨G, hG0, hG1, fun t => ContinuousMap.ext fun ⟨x, y⟩ => hGq t y x⟩

private lemma k0Map_comp {D₁ D₂ D₃ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂] [NonUnitalCStarAlgebra D₃]
    (ψ : D₂ →⋆ₙₐ[ℂ] D₃) (φ : D₁ →⋆ₙₐ[ℂ] D₂) :
    (k0Map ψ).comp (k0Map φ) = k0Map (ψ.comp φ) := by
  ext x
  apply Subtype.ext
  refine @QuotientAddGroup.induction_on _ _ _
    (fun q => k0UnitalMap (unitizationMap ψ) (k0UnitalMap (unitizationMap φ) q) =
      k0UnitalMap (unitizationMap (ψ.comp φ)) q) x.1 fun a => ?_
  let lhs := ((k0UnitalMap (unitizationMap ψ)).comp (k0UnitalMap (unitizationMap φ))).comp
    (QuotientAddGroup.mk' _)
  let rhs := (k0UnitalMap (unitizationMap (ψ.comp φ))).comp (QuotientAddGroup.mk' _)
  have heq : lhs = rhs := FreeAbelianGroup.lift.symm.injective (funext fun p => by
    change k0Cls (projSigmaMap (unitizationMap ψ) (projSigmaMap (unitizationMap φ) p)) =
      k0Cls (projSigmaMap (unitizationMap (ψ.comp φ)) p)
    congr 1; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => ?_)))
    change unitizationMap ψ (unitizationMap φ (p.2.1 i j)) = unitizationMap (ψ.comp φ) (p.2.1 i j)
    apply Unitization.ext <;> simp [unitizationMap_fst, unitizationMap_snd])
  exact DFunLike.congr_fun heq a

private lemma k1Map_comp {D₁ D₂ D₃ : Type u}
    [NonUnitalCStarAlgebra D₁] [NonUnitalCStarAlgebra D₂] [NonUnitalCStarAlgebra D₃]
    (ψ : D₂ →⋆ₙₐ[ℂ] D₃) (hψ : Continuous ψ) (φ : D₁ →⋆ₙₐ[ℂ] D₂) (hφ : Continuous φ) :
    (k1Map ψ hψ).comp (k1Map φ hφ) = k1Map (ψ.comp φ) (hψ.comp hφ) := by
  ext x
  refine QuotientAddGroup.induction_on x fun a => ?_
  let lhs := ((k1Map ψ hψ).comp (k1Map φ hφ)).comp (QuotientAddGroup.mk' _)
  let rhs := (k1Map (ψ.comp φ) (hψ.comp hφ)).comp (QuotientAddGroup.mk' _)
  have heq : lhs = rhs := FreeAbelianGroup.lift.symm.injective (funext fun p => by
    change (QuotientAddGroup.mk (FreeAbelianGroup.of
      (unitarySigmaMap (unitizationMap ψ) (unitarySigmaMap (unitizationMap φ) p))) : K1 D₃) =
      QuotientAddGroup.mk (FreeAbelianGroup.of (unitarySigmaMap (unitizationMap (ψ.comp φ)) p))
    congr 2; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => ?_)))
    change unitizationMap ψ (unitizationMap φ (p.2.1 i j)) = unitizationMap (ψ.comp φ) (p.2.1 i j)
    apply Unitization.ext <;> simp [unitizationMap_fst, unitizationMap_snd])
  exact DFunLike.congr_fun heq a

local instance instIsClosedCone (X Y : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    IsClosed (ConeAlg X Y : Set C(unitInterval, C(X × Y, ℂ))) :=
  isClosed_eq (continuous_eval_const (1 : unitInterval))
    (continuous_const : Continuous fun _ => (0 : C(X × Y, ℂ)))

private def kerSubalg {E F : Type u} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra F]
    (q : E →⋆ₙₐ[ℂ] F) : NonUnitalStarSubalgebra ℂ E where
  carrier := {x | q x = 0}
  mul_mem' := fun {u v} hu hv => (map_mul q u v).trans (by rw [hu, hv, zero_mul])
  add_mem' := fun {u v} hu hv => (map_add q u v).trans (by rw [hu, hv, add_zero])
  zero_mem' := map_zero q
  smul_mem' := fun c {u} hu => (map_smul q c u).trans (by rw [hu, smul_zero])
  star_mem' := fun {u} hu => (map_star q u).trans (by rw [hu, star_zero])

private lemma cont_pointwiseQuotX {X Y H₁ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)} [IsClosed (A : Set (H₁ →L[ℂ] H₁))]
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX_cont : Continuous pX) :
    Continuous (pointwiseQuotX X Y hpX_cont) :=
  ContinuousMap.continuous_of_continuous_uncurry (fun G => pointwiseQuotX X Y hpX_cont G)
    (continuous_eval.comp ((hpX_cont.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).prodMk
      (continuous_fst.comp continuous_snd)))

private lemma cont_pointwiseQuotY {X Y H₂ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)} [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY_cont : Continuous pY) :
    Continuous (pointwiseQuotY X Y hpY_cont) :=
  ContinuousMap.continuous_of_continuous_uncurry (fun F => pointwiseQuotY X Y hpY_cont F)
    (continuous_eval.comp ((hpY_cont.comp (continuous_eval.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
      (continuous_snd.comp continuous_snd)))

private noncomputable def coneOfQuot {E X Y : Type u} [NonUnitalCStarAlgebra E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (q : E →⋆ₙₐ[ℂ] C(X × Y, ℂ)) :
    NonUnitalStarSubalgebra ℂ (E × C(unitInterval, C(X × Y, ℂ))) where
  carrier := {zf | zf.2 ∈ ConeAlg X Y ∧ zf.2 0 = q zf.1}
  mul_mem' {u v} hu hv :=
    ⟨(ConeAlg X Y).mul_mem hu.1 hv.1, (congrArg₂ (· * ·) hu.2 hv.2).trans (map_mul q u.1 v.1).symm⟩
  add_mem' {u v} hu hv :=
    ⟨(ConeAlg X Y).add_mem hu.1 hv.1, (congrArg₂ (· + ·) hu.2 hv.2).trans (map_add q u.1 v.1).symm⟩
  zero_mem' := ⟨(ConeAlg X Y).zero_mem, (map_zero q).symm⟩
  smul_mem' c {u} hu :=
    ⟨(ConeAlg X Y).smul_mem c hu.1, (congrArg (c • ·) hu.2).trans (map_smul q c u.1).symm⟩
  star_mem' {u} hu :=
    ⟨(ConeAlg X Y).star_mem' hu.1, (congrArg star hu.2).trans (map_star q u.1).symm⟩

private noncomputable def kerToConeHom {E X Y : Type u} [NonUnitalCStarAlgebra E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (q : E →⋆ₙₐ[ℂ] C(X × Y, ℂ)) :
    kerSubalg q →⋆ₙₐ[ℂ] coneOfQuot q where
  toFun z := ⟨(z.1, 0), rfl, z.2.symm⟩
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_zero _).symm)
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero _).symm)
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (zero_mul _).symm)
  map_star' _ := Subtype.ext (Prod.ext rfl (star_zero _).symm)

private lemma kerToConeHom_isom {E X Y : Type u} [NonUnitalCStarAlgebra E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (q : E →⋆ₙₐ[ℂ] C(X × Y, ℂ)) : Isometry (kerToConeHom q) :=
  Isometry.of_dist_eq fun z₁ z₂ => by
    have hd : dist (kerToConeHom q z₁) (kerToConeHom q z₂) =
        dist (kerToConeHom q z₁).1 (kerToConeHom q z₂).1 := rfl
    rw [hd, Prod.dist_eq]
    change max (dist z₁.1 z₂.1) (dist (0 : C(unitInterval, C(X × Y, ℂ))) 0) = dist z₁.1 z₂.1
    rw [dist_self, max_eq_left dist_nonneg]

private def subProjSndHom {A B : Type u}
    [NonUnitalNonAssocSemiring A] [Star A] [Module ℂ A]
    [NonUnitalNonAssocSemiring B] [Star B] [Module ℂ B]
    (S : NonUnitalStarSubalgebra ℂ (A × B))
    (T : NonUnitalStarSubalgebra ℂ B)
    (h : ∀ z : A × B, z ∈ S → z.2 ∈ T) :
    S →⋆ₙₐ[ℂ] T where
  toFun z := ⟨z.1.2, h z.1 z.2⟩
  map_smul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_star' _ := Subtype.ext rfl

private lemma kerToCone_k_bij {E X Y : Type u} [NonUnitalCStarAlgebra E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (q : E →⋆ₙₐ[ℂ] C(X × Y, ℂ))
    [IsClosed (kerSubalg q : Set E)]
    [IsClosed (coneOfQuot q : Set (E × C(unitInterval, C(X × Y, ℂ))))]
    (hsingle : ∀ c : ConeAlg X Y, ∃ z : E, q z = c.1 0)
    (hpath : ∀ a : C(unitInterval, ConeAlg X Y), a 0 = 0 → a 1 = 0 →
      ∃ z : C(unitInterval, E), z 0 = 0 ∧ z 1 = 0 ∧ ∀ t, q (z t) = (a t).1 0) :
    let _ : NonUnitalCStarAlgebra (E × C(unitInterval, C(X × Y, ℂ))) :=
      instNonUnitalCStarAlgebraProd
    Function.Bijective (k0Map (kerToConeHom q)) ∧
      Function.Bijective
        (k1Map (D₁ := kerSubalg q) (D₂ := coneOfQuot q)
          (kerToConeHom q) (kerToConeHom_isom q).continuous) := by
  let _ : NonUnitalCStarAlgebra (E × C(unitInterval, C(X × Y, ℂ))) :=
    instNonUnitalCStarAlgebraProd
  obtain ⟨Φ, hΦ_cont, hΦ0, hΦ1⟩ := cone_contract_data X Y
  let d : ExactContractibleData (kerSubalg q) (coneOfQuot q) (ConeAlg X Y) :=
    { ι := kerToConeHom q
      π := subProjSndHom (A := E) (B := C(unitInterval, C(X × Y, ℂ))) (coneOfQuot q) (ConeAlg X Y) (fun _ hz => hz.1)
      hι_isom := kerToConeHom_isom q
      hπ_cont := Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun z => z.2.1
      hπ_surj := fun c => let ⟨z, hz⟩ := hsingle c; ⟨⟨(z, c.1), c.2, hz.symm⟩, Subtype.ext rfl⟩
      hexact := fun e =>
        ⟨fun he => by
           have he2 : e.1.2 = 0 := congrArg (fun c : ConeAlg X Y => c.1) he
           refine ⟨⟨e.1.1, by have := e.2.2.symm; rwa [he2] at this⟩, Subtype.ext (Prod.ext rfl ?_)⟩
           exact he2.symm,
         fun ⟨_, hz⟩ => by rw [← hz]; exact Subtype.ext rfl⟩
      hpath_lift := fun a ha0 ha1 => by
        obtain ⟨z, hz0, hz1, hzq⟩ := hpath a ha0 ha1
        exact ⟨⟨fun t => ⟨(z t, (a t).1), (a t).2, (hzq t).symm⟩,
          Continuous.subtype_mk (z.continuous.prodMk (continuous_subtype_val.comp a.continuous)) _⟩,
          Subtype.ext (Prod.ext hz0 (congrArg Subtype.val ha0)),
          Subtype.ext (Prod.ext hz1 (congrArg Subtype.val ha1)), fun _ => Subtype.ext rfl⟩
      Φ := Φ, hΦ_cont := hΦ_cont, hΦ0 := hΦ0, hΦ1 := hΦ1 }
  exact ⟨ec_k0_bijective d, ec_k1_bijective d⟩

private noncomputable def specialConeGen {E₁ E₂ X Y : Type u}
    [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra E₂]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (q₁ : E₁ →⋆ₙₐ[ℂ] C(X × Y, ℂ)) (q₂ : E₂ →⋆ₙₐ[ℂ] C(X × Y, ℂ)) :
    NonUnitalStarSubalgebra ℂ ((E₂ × E₁) × C(unitInterval, C(X × Y, ℂ))) where
  carrier := {sf | q₂ sf.1.1 = q₁ sf.1.2 ∧ sf.2 ∈ ConeAlg X Y ∧
    sf.2 0 = q₂ sf.1.1 ∧ sf.2 0 = q₁ sf.1.2}
  mul_mem' {_ _} hu hv :=
    ⟨(map_mul q₂ _ _).trans ((congrArg₂ (· * ·) hu.1 hv.1).trans (map_mul q₁ _ _).symm),
     (ConeAlg X Y).mul_mem hu.2.1 hv.2.1,
     (congrArg₂ (· * ·) hu.2.2.1 hv.2.2.1).trans (map_mul q₂ _ _).symm,
     (congrArg₂ (· * ·) hu.2.2.2 hv.2.2.2).trans (map_mul q₁ _ _).symm⟩
  add_mem' {_ _} hu hv :=
    ⟨(map_add q₂ _ _).trans ((congrArg₂ (· + ·) hu.1 hv.1).trans (map_add q₁ _ _).symm),
     (ConeAlg X Y).add_mem hu.2.1 hv.2.1,
     (congrArg₂ (· + ·) hu.2.2.1 hv.2.2.1).trans (map_add q₂ _ _).symm,
     (congrArg₂ (· + ·) hu.2.2.2 hv.2.2.2).trans (map_add q₁ _ _).symm⟩
  zero_mem' := ⟨(map_zero q₂).trans (map_zero q₁).symm, (ConeAlg X Y).zero_mem,
    (map_zero q₂).symm, (map_zero q₁).symm⟩
  smul_mem' c {_} hu :=
    ⟨(map_smul q₂ _ _).trans ((congrArg (c • ·) hu.1).trans (map_smul q₁ _ _).symm),
     (ConeAlg X Y).smul_mem c hu.2.1,
     (congrArg (c • ·) hu.2.2.1).trans (map_smul q₂ _ _).symm,
     (congrArg (c • ·) hu.2.2.2).trans (map_smul q₁ _ _).symm⟩
  star_mem' {_} hu :=
    ⟨(map_star q₂ _).trans ((congrArg star hu.1).trans (map_star q₁ _).symm),
     (ConeAlg X Y).star_mem' hu.2.1,
     (congrArg star hu.2.2.1).trans (map_star q₂ _).symm,
     (congrArg star hu.2.2.2).trans (map_star q₁ _).symm⟩

private lemma k1Map_congr {U V : Type u} [NonUnitalCStarAlgebra U] [NonUnitalCStarAlgebra V]
    {φ ψ : U →⋆ₙₐ[ℂ] V} (h : φ = ψ) (hφ : Continuous φ) (hψ : Continuous ψ) :
    k1Map φ hφ = k1Map ψ hψ := by
  subst h; rfl

private lemma k0Map_id (W : Type u) [NonUnitalCStarAlgebra W] :
    k0Map (NonUnitalStarAlgHom.id ℂ W) = AddMonoidHom.id (K0 W) := by
  have he : (k0UnitalMap (unitizationMap (NonUnitalStarAlgHom.id ℂ W))).comp
      (QuotientAddGroup.mk' _) = QuotientAddGroup.mk' _ :=
    FreeAbelianGroup.lift.symm.injective (funext fun p => by
      change QuotientAddGroup.mk (FreeAbelianGroup.of (projSigmaMap _ p)) =
        QuotientAddGroup.mk (FreeAbelianGroup.of p)
      congr 2; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => ?_)))
      exact Unitization.ext (unitizationMap_fst _ _) (unitizationMap_snd _ _))
  refine AddMonoidHom.ext fun x => Subtype.ext ?_
  change k0UnitalMap (unitizationMap (NonUnitalStarAlgHom.id ℂ W)) x.1 = x.1
  exact QuotientAddGroup.induction_on x.1 (fun a => DFunLike.congr_fun he a)

private lemma k1Map_id (W : Type u) [NonUnitalCStarAlgebra W]
    (hc : Continuous (NonUnitalStarAlgHom.id ℂ W)) :
    k1Map (NonUnitalStarAlgHom.id ℂ W) hc = AddMonoidHom.id (K1 W) := by
  have he : (k1Map (NonUnitalStarAlgHom.id ℂ W) hc).comp (QuotientAddGroup.mk' _) =
      QuotientAddGroup.mk' _ :=
    FreeAbelianGroup.lift.symm.injective (funext fun p => by
      change QuotientAddGroup.mk (FreeAbelianGroup.of (unitarySigmaMap _ p)) =
        QuotientAddGroup.mk (FreeAbelianGroup.of p)
      congr 2; refine Sigma.ext rfl (heq_of_eq (Subtype.ext (Matrix.ext fun i j => ?_)))
      exact Unitization.ext (unitizationMap_fst _ _) (unitizationMap_snd _ _))
  ext q
  exact QuotientAddGroup.induction_on q (fun a => DFunLike.congr_fun he a)

private noncomputable def invStarAlgHom {U V : Type u}
    [NonUnitalNonAssocSemiring U] [Star U] [Module ℂ U]
    [NonUnitalNonAssocSemiring V] [Star V] [Module ℂ V]
    (f : U →⋆ₙₐ[ℂ] V) (hfb : Function.Bijective f) : V →⋆ₙₐ[ℂ] U :=
  let fe := Equiv.ofBijective f hfb
  { toFun := fe.symm
    map_smul' := fun c a => hfb.1 (by
      have h1 : f (fe.symm (c • a)) = c • a := fe.apply_symm_apply (c • a)
      have h2 : f (c • fe.symm a) = c • a :=
        (map_smul f c (fe.symm a)).trans (congrArg (c • ·) (fe.apply_symm_apply a))
      exact h1.trans h2.symm)
    map_zero' := hfb.1 ((fe.apply_symm_apply 0).trans (map_zero f).symm)
    map_add' := fun a b => hfb.1 (by
      have h1 : f (fe.symm (a + b)) = a + b := fe.apply_symm_apply (a + b)
      have h2 : f (fe.symm a + fe.symm b) = a + b :=
        (map_add f _ _).trans (congrArg₂ (· + ·) (fe.apply_symm_apply a) (fe.apply_symm_apply b))
      exact h1.trans h2.symm)
    map_mul' := fun a b => hfb.1 (by
      have h1 : f (fe.symm (a * b)) = a * b := fe.apply_symm_apply (a * b)
      have h2 : f (fe.symm a * fe.symm b) = a * b :=
        (map_mul f _ _).trans (congrArg₂ (· * ·) (fe.apply_symm_apply a) (fe.apply_symm_apply b))
      exact h1.trans h2.symm)
    map_star' := fun a => hfb.1 (by
      have h1 : f (fe.symm (star a)) = star a := fe.apply_symm_apply (star a)
      have h2 : f (star (fe.symm a)) = star a :=
        (map_star f _).trans (congrArg star (fe.apply_symm_apply a))
      exact h1.trans h2.symm) }

private lemma invStarAlgHom_isom {U V : Type u}
    [PseudoMetricSpace U] [NonUnitalNonAssocSemiring U] [Star U] [Module ℂ U]
    [PseudoMetricSpace V] [NonUnitalNonAssocSemiring V] [Star V] [Module ℂ V]
    (f : U →⋆ₙₐ[ℂ] V) (hfb : Function.Bijective f) (hfi : Isometry f) :
    Isometry (invStarAlgHom f hfb) :=
  Isometry.of_dist_eq fun a b => by
    let fe := Equiv.ofBijective f hfb
    have h := hfi.dist_eq (fe.symm a) (fe.symm b)
    have ha : f (fe.symm a) = a := fe.apply_symm_apply a
    have hb : f (fe.symm b) = b := fe.apply_symm_apply b
    rw [ha, hb] at h
    exact h.symm

private lemma k_bij_of_isom_bij {U V : Type u}
    [NonUnitalCStarAlgebra U] [NonUnitalCStarAlgebra V]
    (f : U →⋆ₙₐ[ℂ] V) (hfb : Function.Bijective f) (hfi : Isometry f) :
    Function.Bijective (k0Map f) ∧ Function.Bijective (k1Map f hfi.continuous) := by
  let g := invStarAlgHom f hfb
  have hgc : Continuous g := (invStarAlgHom_isom f hfb hfi).continuous
  have hgf : g.comp f = NonUnitalStarAlgHom.id ℂ U :=
    NonUnitalStarAlgHom.ext fun x => (Equiv.ofBijective f hfb).symm_apply_apply x
  have hfg : f.comp g = NonUnitalStarAlgHom.id ℂ V :=
    NonUnitalStarAlgHom.ext fun y => (Equiv.ofBijective f hfb).apply_symm_apply y
  have h0_gf : (k0Map g).comp (k0Map f) = AddMonoidHom.id (K0 U) := by
    rw [k0Map_comp, hgf, k0Map_id]
  have h0_fg : (k0Map f).comp (k0Map g) = AddMonoidHom.id (K0 V) := by
    rw [k0Map_comp, hfg, k0Map_id]
  have h1_gf : (k1Map g hgc).comp (k1Map f hfi.continuous) = AddMonoidHom.id (K1 U) :=
    (k1Map_comp g hgc f hfi.continuous).trans
      ((k1Map_congr hgf (hgc.comp hfi.continuous) continuous_id).trans (k1Map_id U continuous_id))
  have h1_fg : (k1Map f hfi.continuous).comp (k1Map g hgc) = AddMonoidHom.id (K1 V) :=
    (k1Map_comp f hfi.continuous g hgc).trans
      ((k1Map_congr hfg (hfi.continuous.comp hgc) continuous_id).trans (k1Map_id V continuous_id))
  exact ⟨⟨fun a b h => (DFunLike.congr_fun h0_gf a).symm.trans
            ((congrArg (k0Map g) h).trans (DFunLike.congr_fun h0_gf b)),
          fun b => ⟨k0Map g b, DFunLike.congr_fun h0_fg b⟩⟩,
         ⟨fun a b h => (DFunLike.congr_fun h1_gf a).symm.trans
            ((congrArg (k1Map g hgc) h).trans (DFunLike.congr_fun h1_gf b)),
          fun b => ⟨k1Map g hgc b, DFunLike.congr_fun h1_fg b⟩⟩⟩

private lemma kappaGen_k_bij {E₁ E₂ X Y : Type u}
    [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra E₂]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (q₁ : E₁ →⋆ₙₐ[ℂ] C(X × Y, ℂ)) (hq₁ : Continuous q₁)
    (q₂ : E₂ →⋆ₙₐ[ℂ] C(X × Y, ℂ)) (hq₂ : Continuous q₂)
    (hs₁ : ∀ c : ConeAlg X Y, ∃ z : E₁, q₁ z = c.1 0)
    (hs₂ : ∀ c : ConeAlg X Y, ∃ z : E₂, q₂ z = c.1 0)
    (hp₁ : ∀ a : C(unitInterval, ConeAlg X Y), a 0 = 0 → a 1 = 0 →
      ∃ z : C(unitInterval, E₁), z 0 = 0 ∧ z 1 = 0 ∧ ∀ t, q₁ (z t) = (a t).1 0)
    (hp₂ : ∀ a : C(unitInterval, ConeAlg X Y), a 0 = 0 → a 1 = 0 →
      ∃ z : C(unitInterval, E₂), z 0 = 0 ∧ z 1 = 0 ∧ ∀ t, q₂ (z t) = (a t).1 0)
    (SC : Type u) [NonUnitalCStarAlgebra SC]
    (CX : Type u) [NonUnitalCStarAlgebra CX]
    (CY : Type u) [NonUnitalCStarAlgebra CY]
    (kX : SC →⋆ₙₐ[ℂ] CX) (hkX : Continuous kX)
    (kY : SC →⋆ₙₐ[ℂ] CY) (hkY : Continuous kY)
    (eS : specialConeGen q₁ q₂ →⋆ₙₐ[ℂ] SC) (heS_bij : Function.Bijective eS)
    (heS_isom : Isometry eS)
    (eX : coneOfQuot q₁ →⋆ₙₐ[ℂ] CX) (heX_bij : Function.Bijective eX) (heX_isom : Isometry eX)
    (eY : coneOfQuot q₂ →⋆ₙₐ[ℂ] CY) (heY_bij : Function.Bijective eY) (heY_isom : Isometry eY)
    (hcX : ∀ z, kX (eS z) = eX ⟨(z.1.1.2, z.1.2), z.2.2.1, z.2.2.2.2⟩)
    (hcY : ∀ z, kY (eS z) = eY ⟨(z.1.1.1, z.1.2), z.2.2.1, z.2.2.2.1⟩) :
    Function.Bijective (AddMonoidHom.prod (k0Map kX) (k0Map kY)) ∧
      Function.Bijective (AddMonoidHom.prod (k1Map kX hkX) (k1Map kY hkY)) := by
  have : IsClosed (kerSubalg q₁ : Set E₁) := isClosed_eq hq₁ continuous_const
  have : IsClosed (kerSubalg q₂ : Set E₂) := isClosed_eq hq₂ continuous_const
  have : IsClosed (coneOfQuot q₁ : Set (E₁ × C(unitInterval, C(X × Y, ℂ)))) :=
    IsClosed.inter
      (isClosed_eq ((continuous_eval_const (1 : unitInterval)).comp continuous_snd)
        continuous_const)
      (isClosed_eq ((continuous_eval_const (0 : unitInterval)).comp continuous_snd)
        (hq₁.comp continuous_fst))
  have : IsClosed (coneOfQuot q₂ : Set (E₂ × C(unitInterval, C(X × Y, ℂ)))) :=
    IsClosed.inter
      (isClosed_eq ((continuous_eval_const (1 : unitInterval)).comp continuous_snd)
        continuous_const)
      (isClosed_eq ((continuous_eval_const (0 : unitInterval)).comp continuous_snd)
        (hq₂.comp continuous_fst))
  let _ : NonUnitalCStarAlgebra (kerSubalg q₁ × kerSubalg q₂) := instNonUnitalCStarAlgebraProd
  let _ : NonUnitalCStarAlgebra (E₁ × C(unitInterval, C(X × Y, ℂ))) := instNonUnitalCStarAlgebraProd
  let _ : NonUnitalCStarAlgebra (E₂ × C(unitInterval, C(X × Y, ℂ))) := instNonUnitalCStarAlgebraProd
  let _ : NonUnitalCStarAlgebra (E₂ × E₁) := instNonUnitalCStarAlgebraProd
  let _ : NonUnitalCStarAlgebra ((E₂ × E₁) × C(unitInterval, C(X × Y, ℂ))) :=
    instNonUnitalCStarAlgebraProd
  let ι0 : kerSubalg q₁ × kerSubalg q₂ →⋆ₙₐ[ℂ] specialConeGen q₁ q₂ :=
    { toFun := fun u => ⟨((u.2.1, u.1.1), 0), u.2.2.trans u.1.2.symm, rfl,
        u.2.2.symm, u.1.2.symm⟩
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (smul_zero _).symm)
      map_zero' := rfl
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero _).symm)
      map_mul' := fun _ _ => Subtype.ext (Prod.ext rfl (zero_mul _).symm)
      map_star' := fun _ => Subtype.ext (Prod.ext rfl (star_zero _).symm) }
  let ιS : kerSubalg q₁ × kerSubalg q₂ →⋆ₙₐ[ℂ] SC := eS.comp ι0
  have hιS_isom : Isometry ιS := heS_isom.comp (Isometry.of_dist_eq fun u v => by
    change dist ((u.2.1, u.1.1), (0 : C(unitInterval, C(X × Y, ℂ))))
      ((v.2.1, v.1.1), (0 : C(unitInterval, C(X × Y, ℂ)))) = dist u v
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq, max_comm, Prod.dist_eq]
    rfl)
  have hS : Function.Bijective (k0Map ιS) ∧
      Function.Bijective (k1Map ιS hιS_isom.continuous) := by
    obtain ⟨Φ, hΦ_cont, hΦ0, hΦ1⟩ := cone_contract_data X Y
    let eS_inv := invStarAlgHom eS heS_bij
    have heS_inv_c : Continuous eS_inv := (invStarAlgHom_isom eS heS_bij heS_isom).continuous
    have heS_left : ∀ w, eS_inv (eS w) = w := (Equiv.ofBijective eS heS_bij).symm_apply_apply
    have heS_right : ∀ a, eS (eS_inv a) = a := (Equiv.ofBijective eS heS_bij).apply_symm_apply
    let π0 := subProjSndHom (A := E₂ × E₁) (B := C(unitInterval, C(X × Y, ℂ))) (specialConeGen q₁ q₂) (ConeAlg X Y) (fun _ hz => hz.2.1)
    have hπ0_c : Continuous π0 :=
      Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) fun z => z.2.2.1
    let d : ExactContractibleData (kerSubalg q₁ × kerSubalg q₂) SC (ConeAlg X Y) :=
      { ι := ιS
        π := π0.comp eS_inv
        hι_isom := hιS_isom
        hπ_cont := hπ0_c.comp heS_inv_c
        hπ_surj := fun c =>
          let ⟨z₂, hz₂⟩ := hs₂ c; let ⟨z₁, hz₁⟩ := hs₁ c
          let w : specialConeGen q₁ q₂ :=
            ⟨((z₂, z₁), c.1), hz₂.trans hz₁.symm, c.2, hz₂.symm, hz₁.symm⟩
          ⟨eS w, (congrArg π0 (heS_left w)).trans (Subtype.ext rfl)⟩
        hexact := fun a =>
          ⟨fun ha => by
             let w := eS_inv a
             have hw2 : w.1.2 = 0 := congrArg (fun c : ConeAlg X Y => c.1) ha
             let u : kerSubalg q₁ × kerSubalg q₂ :=
               (⟨w.1.1.2, by have := w.2.2.2.2.symm; rwa [hw2] at this⟩,
                ⟨w.1.1.1, by have := w.2.2.2.1.symm; rwa [hw2] at this⟩)
             have hiu : ι0 u = w := Subtype.ext (Prod.ext rfl hw2.symm)
             exact ⟨u, (congrArg eS hiu).trans (heS_right a)⟩,
           fun ⟨u, hu⟩ => by
             rw [← hu]
             exact (congrArg π0 (heS_left (ι0 u))).trans (Subtype.ext rfl)⟩
        hpath_lift := fun a ha0 ha1 => by
          obtain ⟨z₂, hz₂0, hz₂1, hzq₂⟩ := hp₂ a ha0 ha1
          obtain ⟨z₁, hz₁0, hz₁1, hzq₁⟩ := hp₁ a ha0 ha1
          let w : C(unitInterval, specialConeGen q₁ q₂) :=
            ⟨fun t => ⟨((z₂ t, z₁ t), (a t).1), (hzq₂ t).trans (hzq₁ t).symm, (a t).2,
              (hzq₂ t).symm, (hzq₁ t).symm⟩,
             Continuous.subtype_mk ((z₂.continuous.prodMk z₁.continuous).prodMk
               (continuous_subtype_val.comp a.continuous)) _⟩
          have hw0 : w 0 = 0 :=
            Subtype.ext (Prod.ext (Prod.ext hz₂0 hz₁0) (congrArg Subtype.val ha0))
          have hw1 : w 1 = 0 :=
            Subtype.ext (Prod.ext (Prod.ext hz₂1 hz₁1) (congrArg Subtype.val ha1))
          exact ⟨⟨fun t => eS (w t), heS_isom.continuous.comp w.continuous⟩,
            (congrArg eS hw0).trans (map_zero eS),
            (congrArg eS hw1).trans (map_zero eS),
            fun t => (congrArg π0 (heS_left (w t))).trans (Subtype.ext rfl)⟩
        Φ := Φ, hΦ_cont := hΦ_cont, hΦ0 := hΦ0, hΦ1 := hΦ1 }
    exact ⟨ec_k0_bijective d, ec_k1_bijective d⟩
  obtain ⟨hX0, hX1⟩ := kerToCone_k_bij q₁ hs₁ hp₁
  obtain ⟨hY0, hY1⟩ := kerToCone_k_bij q₂ hs₂ hp₂
  obtain ⟨heX0, heX1⟩ := k_bij_of_isom_bij eX heX_bij heX_isom
  obtain ⟨heY0, heY1⟩ := k_bij_of_isom_bij eY heY_bij heY_isom
  let ιX := eX.comp (kerToConeHom q₁)
  let ιY := eY.comp (kerToConeHom q₂)
  have hιXc : Continuous ιX := heX_isom.continuous.comp (kerToConeHom_isom q₁).continuous
  have hιYc : Continuous ιY := heY_isom.continuous.comp (kerToConeHom_isom q₂).continuous
  have hιX0 : Function.Bijective (k0Map ιX) := by rw [← k0Map_comp]; exact heX0.comp hX0
  have hιY0 : Function.Bijective (k0Map ιY) := by rw [← k0Map_comp]; exact heY0.comp hY0
  have hιX1 : Function.Bijective (k1Map ιX hιXc) := by
    have heq := k1Map_comp eX heX_isom.continuous
      (kerToConeHom q₁) (kerToConeHom_isom q₁).continuous
    exact heq ▸ (heX1.comp hX1)
  have hιY1 : Function.Bijective (k1Map ιY hιYc) := by
    have heq := k1Map_comp eY heY_isom.continuous
      (kerToConeHom q₂) (kerToConeHom_isom q₂).continuous
    exact heq ▸ (heY1.comp hY1)
  let p₁ := prodFstHom (kerSubalg q₁) (kerSubalg q₂)
  let p₂ := prodSndHom (kerSubalg q₁) (kerSubalg q₂)
  have hcommX : kX.comp ιS = ιX.comp p₁ := NonUnitalStarAlgHom.ext fun u => hcX (ι0 u)
  have hcommY : kY.comp ιS = ιY.comp p₂ := NonUnitalStarAlgHom.ext fun u => hcY (ι0 u)
  constructor
  · have hsq : (AddMonoidHom.prod (k0Map kX) (k0Map kY)) ∘ (k0Map ιS) =
        (Prod.map (k0Map ιX) (k0Map ιY)) ∘ (AddMonoidHom.prod (k0Map p₁) (k0Map p₂)) := by
      funext z; refine Prod.ext ?_ ?_
      · change ((k0Map kX).comp (k0Map ιS)) z = ((k0Map ιX).comp (k0Map p₁)) z
        rw [k0Map_comp, k0Map_comp, hcommX]
      · change ((k0Map kY).comp (k0Map ιS)) z = ((k0Map ιY).comp (k0Map p₂)) z
        rw [k0Map_comp, k0Map_comp, hcommY]
    have hrhs : Function.Bijective ((AddMonoidHom.prod (k0Map kX) (k0Map kY)) ∘ (k0Map ιS)) := by
      rw [hsq]; exact (hιX0.prodMap hιY0).comp (prod_k0_bijective _ _)
    exact ⟨fun a b hab => by
        obtain ⟨za, rfl⟩ := hS.1.2 a; obtain ⟨zb, rfl⟩ := hS.1.2 b
        exact congrArg (k0Map ιS) (hrhs.1 hab),
      fun y => let ⟨z, hz⟩ := hrhs.2 y; ⟨k0Map ιS z, hz⟩⟩
  · have hsq : (AddMonoidHom.prod (k1Map kX hkX) (k1Map kY hkY)) ∘
        (k1Map ιS hιS_isom.continuous) =
        (Prod.map (k1Map ιX hιXc) (k1Map ιY hιYc)) ∘
          (AddMonoidHom.prod (k1Map p₁ continuous_fst) (k1Map p₂ continuous_snd)) := by
      funext z; refine Prod.ext ?_ ?_
      · have h1 := DFunLike.congr_fun (k1Map_comp kX hkX ιS hιS_isom.continuous) z
        have h2 := DFunLike.congr_fun
          (k1Map_congr hcommX (hkX.comp hιS_isom.continuous) (hιXc.comp continuous_fst)) z
        have h3 := DFunLike.congr_fun (k1Map_comp ιX hιXc p₁ continuous_fst) z
        exact h1.trans (h2.trans h3.symm)
      · have h1 := DFunLike.congr_fun (k1Map_comp kY hkY ιS hιS_isom.continuous) z
        have h2 := DFunLike.congr_fun
          (k1Map_congr hcommY (hkY.comp hιS_isom.continuous) (hιYc.comp continuous_snd)) z
        have h3 := DFunLike.congr_fun (k1Map_comp ιY hιYc p₂ continuous_snd) z
        exact h1.trans (h2.trans h3.symm)
    have hrhs : Function.Bijective
        ((AddMonoidHom.prod (k1Map kX hkX) (k1Map kY hkY)) ∘
          (k1Map ιS hιS_isom.continuous)) := by
      rw [hsq]; exact (hιX1.prodMap hιY1).comp (prod_k1_bijective _ _)
    constructor
    · intro a b hab
      obtain ⟨za, hza⟩ := hS.2.2 a
      obtain ⟨zb, hzb⟩ := hS.2.2 b
      have hzab : za = zb := hrhs.1 (by dsimp only [Function.comp_apply]; rw [hza, hzb]; exact hab)
      rw [← hza, ← hzb, hzab]
    · intro y
      obtain ⟨z, hz⟩ := hrhs.2 y
      exact ⟨k1Map ιS hιS_isom.continuous z, hz⟩

private lemma liftX_single {X Y H₁ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)} [IsClosed (A : Set (H₁ →L[ℂ] H₁))]
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX_cont : Continuous pX) (hpX_surj : Function.Surjective pX)
    (q : ConeAlg X Y) : ∃ G : C(Y, A), pointwiseQuotX X Y hpX_cont G = q.1 0 := by
  let L : A →L[ℂ] C(X, ℂ) := { toFun := pX, map_add' := map_add pX, map_smul' := map_smul pX, cont := hpX_cont }
  let h : C(Y, C(X, ℂ)) :=
    ⟨fun y => ⟨fun x => (q.1 0) (x, y), (q.1 0).continuous.comp (continuous_id.prodMk continuous_const)⟩,
     ContinuousMap.continuous_of_continuous_uncurry _ ((q.1 0).continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  obtain ⟨G, hG⟩ := bartle_graves_lift L hpX_surj h
  exact ⟨G, ContinuousMap.ext fun ⟨x, y⟩ => congrArg (fun f : C(X, ℂ) => f x) (hG y)⟩

private lemma liftY_single {X Y H₂ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)} [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY_cont : Continuous pY) (hpY_surj : Function.Surjective pY)
    (q : ConeAlg X Y) : ∃ F : C(X, B), pointwiseQuotY X Y hpY_cont F = q.1 0 := by
  let L : B →L[ℂ] C(Y, ℂ) := { toFun := pY, map_add' := map_add pY, map_smul' := map_smul pY, cont := hpY_cont }
  let h : C(X, C(Y, ℂ)) :=
    ⟨fun x => ⟨fun y => (q.1 0) (x, y), (q.1 0).continuous.comp (continuous_const.prodMk continuous_id)⟩,
     ContinuousMap.continuous_of_continuous_uncurry _ (q.1 0).continuous⟩
  obtain ⟨F, hF⟩ := bartle_graves_lift L hpY_surj h
  exact ⟨F, ContinuousMap.ext fun ⟨x, y⟩ => congrArg (fun f : C(Y, ℂ) => f y) (hF x)⟩

private structure QuotPack (E X Y : Type u) [NonUnitalCStarAlgebra E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (q : E → C(X × Y, ℂ)) : Prop where
  cont : Continuous q
  h0 : q 0 = 0
  hadd : ∀ a b, q (a + b) = q a + q b
  hmul : ∀ a b, q (a * b) = q a * q b
  hsmul : ∀ (c : ℂ) a, q (c • a) = c • q a
  hstar : ∀ a, q (star a) = star (q a)
  hsingle : ∀ c : ConeAlg X Y, ∃ z : E, q z = c.1 0
  hpath : ∀ a : C(unitInterval, ConeAlg X Y), a 0 = 0 → a 1 = 0 →
    ∃ z : C(unitInterval, E), z 0 = 0 ∧ z 1 = 0 ∧ ∀ t, q (z t) = (a t).1 0

private structure ConePack (E X Y C : Type u) [NonUnitalCStarAlgebra E]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NonUnitalCStarAlgebra C] (q : E → C(X × Y, ℂ))
    (el : C → E) (fn : C → C(unitInterval, C(X × Y, ℂ))) : Prop where
  mkC : ∀ a f, f ∈ ConeAlg X Y → f 0 = q a → ∃ x : C, el x = a ∧ fn x = f
  prop : ∀ x, fn x ∈ ConeAlg X Y ∧ fn x 0 = q (el x)
  ext : ∀ x y, el x = el y → fn x = fn y → x = y
  h0 : el 0 = 0 ∧ fn 0 = 0
  hadd : ∀ x y, el (x + y) = el x + el y ∧ fn (x + y) = fn x + fn y
  hmul : ∀ x y, el (x * y) = el x * el y ∧ fn (x * y) = fn x * fn y
  hsmul : ∀ (c : ℂ) x, el (c • x) = c • el x ∧ fn (c • x) = c • fn x
  hstar : ∀ x, el (star x) = star (el x) ∧ fn (star x) = star (fn x)
  hdist : ∀ x y, dist x y = max (dist (el x) (el y)) (dist (fn x) (fn y))

private structure SpecPack (E₁ E₂ X Y SC : Type u)
    [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra E₂]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NonUnitalCStarAlgebra SC] (q₁ : E₁ → C(X × Y, ℂ)) (q₂ : E₂ → C(X × Y, ℂ))
    (fst : SC → E₂) (snd : SC → E₁) (fn : SC → C(unitInterval, C(X × Y, ℂ))) : Prop where
  mkS : ∀ b a f, q₂ b = q₁ a → f ∈ ConeAlg X Y → f 0 = q₂ b → f 0 = q₁ a →
    ∃ s : SC, fst s = b ∧ snd s = a ∧ fn s = f
  prop : ∀ s, q₂ (fst s) = q₁ (snd s) ∧ fn s ∈ ConeAlg X Y ∧
    fn s 0 = q₂ (fst s) ∧ fn s 0 = q₁ (snd s)
  ext : ∀ s t, fst s = fst t → snd s = snd t → fn s = fn t → s = t
  h0 : fst 0 = 0 ∧ snd 0 = 0 ∧ fn 0 = 0
  hadd : ∀ s t, fst (s + t) = fst s + fst t ∧ snd (s + t) = snd s + snd t ∧
    fn (s + t) = fn s + fn t
  hmul : ∀ s t, fst (s * t) = fst s * fst t ∧ snd (s * t) = snd s * snd t ∧
    fn (s * t) = fn s * fn t
  hsmul : ∀ (c : ℂ) s, fst (c • s) = c • fst s ∧ snd (c • s) = c • snd s ∧
    fn (c • s) = c • fn s
  hstar : ∀ s, fst (star s) = star (fst s) ∧ snd (star s) = star (snd s) ∧
    fn (star s) = star (fn s)
  hdist : ∀ s t, dist s t =
    max (max (dist (fst s) (fst t)) (dist (snd s) (snd t))) (dist (fn s) (fn t))

private lemma kappaPack_k_bij {E₁ E₂ X Y SC CX CY : Type u}
    [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra E₂]
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NonUnitalCStarAlgebra SC] [NonUnitalCStarAlgebra CX] [NonUnitalCStarAlgebra CY]
    {q₁ : E₁ → C(X × Y, ℂ)} (pq₁ : QuotPack E₁ X Y q₁)
    {q₂ : E₂ → C(X × Y, ℂ)} (pq₂ : QuotPack E₂ X Y q₂)
    {fstS : SC → E₂} {sndS : SC → E₁} {fnS : SC → C(unitInterval, C(X × Y, ℂ))}
    (pS : SpecPack E₁ E₂ X Y SC q₁ q₂ fstS sndS fnS)
    {elX : CX → E₁} {fnX : CX → C(unitInterval, C(X × Y, ℂ))}
    (pX : ConePack E₁ X Y CX q₁ elX fnX)
    {elY : CY → E₂} {fnY : CY → C(unitInterval, C(X × Y, ℂ))}
    (pY : ConePack E₂ X Y CY q₂ elY fnY)
    (kX : SC →⋆ₙₐ[ℂ] CX) (hkX : Continuous kX)
    (kY : SC →⋆ₙₐ[ℂ] CY) (hkY : Continuous kY)
    (hcX : ∀ s, elX (kX s) = sndS s ∧ fnX (kX s) = fnS s)
    (hcY : ∀ s, elY (kY s) = fstS s ∧ fnY (kY s) = fnS s) :
    Function.Bijective (AddMonoidHom.prod (k0Map kX) (k0Map kY)) ∧
      Function.Bijective (AddMonoidHom.prod (k1Map kX hkX) (k1Map kY hkY)) := by
  let qh₁ : E₁ →⋆ₙₐ[ℂ] C(X × Y, ℂ) :=
    { toFun := q₁, map_zero' := pq₁.h0, map_add' := pq₁.hadd,
      map_mul' := pq₁.hmul, map_smul' := pq₁.hsmul, map_star' := pq₁.hstar }
  let qh₂ : E₂ →⋆ₙₐ[ℂ] C(X × Y, ℂ) :=
    { toFun := q₂, map_zero' := pq₂.h0, map_add' := pq₂.hadd,
      map_mul' := pq₂.hmul, map_smul' := pq₂.hsmul, map_star' := pq₂.hstar }
  have mkConeIso : ∀ {E C : Type u} [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra C]
      (qh : E →⋆ₙₐ[ℂ] C(X × Y, ℂ)) {el : C → E} {fn : C → C(unitInterval, C(X × Y, ℂ))}
      (pc : ConePack E X Y C (fun z => qh z) el fn),
      ∃ e : coneOfQuot qh →⋆ₙₐ[ℂ] C, Function.Bijective e ∧ Isometry e ∧
        ∀ z : coneOfQuot qh, el (e z) = z.1.1 ∧ fn (e z) = z.1.2 := by
    intro E C _ _ qh el fn pc
    let f : coneOfQuot qh → C := fun z => (pc.mkC z.1.1 z.1.2 z.2.1 z.2.2).choose
    have hf : ∀ z : coneOfQuot qh, el (f z) = z.1.1 ∧ fn (f z) = z.1.2 :=
      fun z => (pc.mkC z.1.1 z.1.2 z.2.1 z.2.2).choose_spec
    refine ⟨{ toFun := f
              map_smul' := fun c z => pc.ext _ _
                ((hf _).1.trans ((congrArg (c • ·) (hf z).1.symm).trans (pc.hsmul c _).1.symm))
                ((hf _).2.trans ((congrArg (c • ·) (hf z).2.symm).trans (pc.hsmul c _).2.symm))
              map_zero' := pc.ext _ _ ((hf 0).1.trans pc.h0.1.symm) ((hf 0).2.trans pc.h0.2.symm)
              map_add' := fun a b => pc.ext _ _
                ((hf _).1.trans ((congrArg₂ (· + ·) (hf a).1.symm (hf b).1.symm).trans
                  (pc.hadd _ _).1.symm))
                ((hf _).2.trans ((congrArg₂ (· + ·) (hf a).2.symm (hf b).2.symm).trans
                  (pc.hadd _ _).2.symm))
              map_mul' := fun a b => pc.ext _ _
                ((hf _).1.trans ((congrArg₂ (· * ·) (hf a).1.symm (hf b).1.symm).trans
                  (pc.hmul _ _).1.symm))
                ((hf _).2.trans ((congrArg₂ (· * ·) (hf a).2.symm (hf b).2.symm).trans
                  (pc.hmul _ _).2.symm))
              map_star' := fun a => pc.ext _ _
                ((hf _).1.trans ((congrArg star (hf a).1.symm).trans (pc.hstar _).1.symm))
                ((hf _).2.trans ((congrArg star (hf a).2.symm).trans (pc.hstar _).2.symm)) },
      ⟨fun a b h => Subtype.ext (Prod.ext
        ((hf a).1.symm.trans ((congrArg el h).trans (hf b).1))
        ((hf a).2.symm.trans ((congrArg fn h).trans (hf b).2))),
       fun x => ⟨⟨(el x, fn x), (pc.prop x).1, (pc.prop x).2⟩,
        pc.ext _ _ (hf _).1 (hf _).2⟩⟩,
      Isometry.of_dist_eq fun a b => by
        change dist (f a) (f b) = max (dist a.1.1 b.1.1) (dist a.1.2 b.1.2)
        rw [pc.hdist, (hf a).1, (hf b).1, (hf a).2, (hf b).2],
      hf⟩
  obtain ⟨eX, heXb, heXi, heXv⟩ := mkConeIso qh₁ pX
  obtain ⟨eY, heYb, heYi, heYv⟩ := mkConeIso qh₂ pY
  let fS : specialConeGen qh₁ qh₂ → SC := fun z =>
    (pS.mkS z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).choose
  have hfS : ∀ z : specialConeGen qh₁ qh₂,
      fstS (fS z) = z.1.1.1 ∧ sndS (fS z) = z.1.1.2 ∧ fnS (fS z) = z.1.2 :=
    fun z => (pS.mkS z.1.1.1 z.1.1.2 z.1.2 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2).choose_spec
  let eS : specialConeGen qh₁ qh₂ →⋆ₙₐ[ℂ] SC :=
    { toFun := fS
      map_smul' := fun c z => pS.ext _ _
        ((hfS _).1.trans ((congrArg (c • ·) (hfS z).1.symm).trans (pS.hsmul c _).1.symm))
        ((hfS _).2.1.trans ((congrArg (c • ·) (hfS z).2.1.symm).trans (pS.hsmul c _).2.1.symm))
        ((hfS _).2.2.trans ((congrArg (c • ·) (hfS z).2.2.symm).trans (pS.hsmul c _).2.2.symm))
      map_zero' := pS.ext _ _ ((hfS 0).1.trans pS.h0.1.symm)
        ((hfS 0).2.1.trans pS.h0.2.1.symm) ((hfS 0).2.2.trans pS.h0.2.2.symm)
      map_add' := fun a b => pS.ext _ _
        ((hfS _).1.trans ((congrArg₂ (· + ·) (hfS a).1.symm (hfS b).1.symm).trans
          (pS.hadd _ _).1.symm))
        ((hfS _).2.1.trans ((congrArg₂ (· + ·) (hfS a).2.1.symm (hfS b).2.1.symm).trans
          (pS.hadd _ _).2.1.symm))
        ((hfS _).2.2.trans ((congrArg₂ (· + ·) (hfS a).2.2.symm (hfS b).2.2.symm).trans
          (pS.hadd _ _).2.2.symm))
      map_mul' := fun a b => pS.ext _ _
        ((hfS _).1.trans ((congrArg₂ (· * ·) (hfS a).1.symm (hfS b).1.symm).trans
          (pS.hmul _ _).1.symm))
        ((hfS _).2.1.trans ((congrArg₂ (· * ·) (hfS a).2.1.symm (hfS b).2.1.symm).trans
          (pS.hmul _ _).2.1.symm))
        ((hfS _).2.2.trans ((congrArg₂ (· * ·) (hfS a).2.2.symm (hfS b).2.2.symm).trans
          (pS.hmul _ _).2.2.symm))
      map_star' := fun a => pS.ext _ _
        ((hfS _).1.trans ((congrArg star (hfS a).1.symm).trans (pS.hstar _).1.symm))
        ((hfS _).2.1.trans ((congrArg star (hfS a).2.1.symm).trans (pS.hstar _).2.1.symm))
        ((hfS _).2.2.trans ((congrArg star (hfS a).2.2.symm).trans (pS.hstar _).2.2.symm)) }
  have heSb : Function.Bijective eS :=
    ⟨fun a b h => Subtype.ext (Prod.ext (Prod.ext
      ((hfS a).1.symm.trans ((congrArg fstS h).trans (hfS b).1))
      ((hfS a).2.1.symm.trans ((congrArg sndS h).trans (hfS b).2.1)))
      ((hfS a).2.2.symm.trans ((congrArg fnS h).trans (hfS b).2.2))),
     fun s =>
      let hs := pS.prop s
      ⟨⟨((fstS s, sndS s), fnS s), hs.1, hs.2.1, hs.2.2.1, hs.2.2.2⟩,
       pS.ext _ _ (hfS _).1 (hfS _).2.1 (hfS _).2.2⟩⟩
  have heSi : Isometry eS := Isometry.of_dist_eq fun a b => by
    change dist (fS a) (fS b) =
      max (max (dist a.1.1.1 b.1.1.1) (dist a.1.1.2 b.1.1.2)) (dist a.1.2 b.1.2)
    rw [pS.hdist, (hfS a).1, (hfS b).1, (hfS a).2.1, (hfS b).2.1, (hfS a).2.2, (hfS b).2.2]
  exact kappaGen_k_bij qh₁ pq₁.cont qh₂ pq₂.cont pq₁.hsingle pq₂.hsingle pq₁.hpath pq₂.hpath
    SC CX CY kX hkX kY hkY eS heSb heSi eX heXb heXi eY heYb heYi
    (fun z =>
      let zX : coneOfQuot qh₁ := ⟨(z.1.1.2, z.1.2), z.2.2.1, z.2.2.2.2⟩
      pX.ext _ _
        ((hcX (eS z)).1.trans ((hfS z).2.1.trans (heXv zX).1.symm))
        ((hcX (eS z)).2.trans ((hfS z).2.2.trans (heXv zX).2.symm)))
    (fun z =>
      let zY : coneOfQuot qh₂ := ⟨(z.1.1.1, z.1.2), z.2.2.1, z.2.2.2.1⟩
      pY.ext _ _
        ((hcY (eS z)).1.trans ((hfS z).1.trans (heYv zY).1.symm))
        ((hcY (eS z)).2.trans ((hfS z).2.2.trans (heYv zY).2.symm)))

private lemma mkQuotPackX {X Y H₁ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)} [IsClosed (A : Set (H₁ →L[ℂ] H₁))]
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX) (hpX_surj : Function.Surjective pX) :
    QuotPack C(Y, A) X Y (fun G => pointwiseQuotX X Y hpX G) :=
  { cont := cont_pointwiseQuotX hpX
    h0 := map_zero (pointwiseQuotX X Y hpX)
    hadd := map_add (pointwiseQuotX X Y hpX)
    hmul := map_mul (pointwiseQuotX X Y hpX)
    hsmul := map_smul (pointwiseQuotX X Y hpX)
    hstar := map_star (pointwiseQuotX X Y hpX)
    hsingle := liftX_single hpX hpX_surj
    hpath := lift_qX_path hpX hpX_surj }

private lemma mkQuotPackY {X Y H₂ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)} [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) (hpY_surj : Function.Surjective pY) :
    QuotPack C(X, B) X Y (fun F => pointwiseQuotY X Y hpY F) :=
  { cont := cont_pointwiseQuotY hpY
    h0 := map_zero (pointwiseQuotY X Y hpY)
    hadd := map_add (pointwiseQuotY X Y hpY)
    hmul := map_mul (pointwiseQuotY X Y hpY)
    hsmul := map_smul (pointwiseQuotY X Y hpY)
    hstar := map_star (pointwiseQuotY X Y hpY)
    hsingle := liftY_single hpY hpY_surj
    hpath := lift_qY_path hpY hpY_surj }

private lemma mkConePackX {X Y H₁ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)} [IsClosed (A : Set (H₁ →L[ℂ] H₁))]
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX) :
    ConePack C(Y, A) X Y (MappingConeX X Y hpX) (fun G => pointwiseQuotX X Y hpX G)
      (fun x => x.1.1) (fun x => x.1.2) :=
  { mkC := fun a f h1 h2 => ⟨⟨(a, f), h1, h2⟩, rfl, rfl⟩
    prop := fun x => x.2
    ext := fun _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)
    h0 := ⟨rfl, rfl⟩
    hadd := fun _ _ => ⟨rfl, rfl⟩
    hmul := fun _ _ => ⟨rfl, rfl⟩
    hsmul := fun _ _ => ⟨rfl, rfl⟩
    hstar := fun _ => ⟨rfl, rfl⟩
    hdist := fun _ _ => rfl }

private lemma mkConePackY {X Y H₂ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)} [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) :
    ConePack C(X, B) X Y (MappingConeY X Y hpY) (fun F => pointwiseQuotY X Y hpY F)
      (fun x => x.1.1) (fun x => x.1.2) :=
  { mkC := fun b f h1 h2 => ⟨⟨(b, f), h1, h2⟩, rfl, rfl⟩
    prop := fun x => x.2
    ext := fun _ _ h1 h2 => Subtype.ext (Prod.ext h1 h2)
    h0 := ⟨rfl, rfl⟩
    hadd := fun _ _ => ⟨rfl, rfl⟩
    hmul := fun _ _ => ⟨rfl, rfl⟩
    hsmul := fun _ _ => ⟨rfl, rfl⟩
    hstar := fun _ => ⟨rfl, rfl⟩
    hdist := fun _ _ => rfl }

private lemma mkSpecPack {X Y H₁ H₂ : Type u}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂)}
    [IsClosed (A : Set (H₁ →L[ℂ] H₁))] [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    {pX : A →⋆ₙₐ[ℂ] C(X, ℂ)} (hpX : Continuous pX)
    {pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)} (hpY : Continuous pY) :
    SpecPack C(Y, A) C(X, B) X Y (SpecialCone X Y hpX hpY)
      (fun G => pointwiseQuotX X Y hpX G) (fun F => pointwiseQuotY X Y hpY F)
      (fun s => s.1.1.1) (fun s => s.1.1.2) (fun s => s.1.2) :=
  { mkS := fun b a f h1 h2 h3 h4 => ⟨⟨((b, a), f), h1, h2, h3, h4⟩, rfl, rfl, rfl⟩
    prop := fun s => ⟨s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2⟩
    ext := fun _ _ h1 h2 h3 => Subtype.ext (Prod.ext (Prod.ext h1 h2) h3)
    h0 := ⟨rfl, rfl, rfl⟩
    hadd := fun _ _ => ⟨rfl, rfl, rfl⟩
    hmul := fun _ _ => ⟨rfl, rfl, rfl⟩
    hsmul := fun _ _ => ⟨rfl, rfl, rfl⟩
    hstar := fun _ => ⟨rfl, rfl, rfl⟩
    hdist := fun _ _ => rfl }

lemma mainProof :
    ∀ (X Y H₁ H₂ : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A : NonUnitalStarSubalgebra ℂ (H₁ →L[ℂ] H₁))
    (B : NonUnitalStarSubalgebra ℂ (H₂ →L[ℂ] H₂))
    [IsClosed (A : Set (H₁ →L[ℂ] H₁))] [IsClosed (B : Set (H₂ →L[ℂ] H₂))]
    (_ : ∀ T : H₁ →L[ℂ] H₁, IsCompactOperator T → T ∈ A)
    (_ : ∀ T : H₂ →L[ℂ] H₂, IsCompactOperator T → T ∈ B)
    (pX : A →⋆ₙₐ[ℂ] C(X, ℂ)) (hpX_cont : Continuous pX) (_ : Function.Surjective pX)
    (_ : ∀ a : A, pX a = 0 ↔ IsCompactOperator (a : H₁ →L[ℂ] H₁))
    (pY : B →⋆ₙₐ[ℂ] C(Y, ℂ)) (hpY_cont : Continuous pY) (_ : Function.Surjective pY)
    (_ : ∀ b : B, pY b = 0 ↔ IsCompactOperator (b : H₂ →L[ℂ] H₂)),
    Function.Bijective (kappaK0 X Y hpX_cont hpY_cont) ∧
      Function.Bijective (kappaK1 X Y hpX_cont hpY_cont) :=
  fun X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpX hpX_s _ _ hpY hpY_s _ =>
    kappaPack_k_bij (mkQuotPackX hpX hpX_s) (mkQuotPackY hpY hpY_s)
      (mkSpecPack hpX hpY) (mkConePackX hpX) (mkConePackY hpY)
      (kappaX X Y hpX hpY)
      (Continuous.subtype_mk
        ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) fun z => ⟨z.2.2.1, z.2.2.2.2⟩)
      (kappaY X Y hpX hpY)
      (Continuous.subtype_mk
        ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)) fun z => ⟨z.2.2.1, z.2.2.2.1⟩)
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)

end MO98078Proof

theorem OMA.solution : type_of% @OMA.S_mo_98078.main := by
  exact MO98078Proof.mainProof
