import OMAStatements.S_arxiv_2004_04407

namespace OMA.P_arxiv_2004_04407

open OMA.S_arxiv_2004_04407

variable {n : ℕ}

/-- The l1 distance of two integer vectors. -/
def l1 (v u : Fin n → ℤ) : ℝ := ∑ i, |(v i : ℝ) - (u i : ℝ)|

lemma pair_add (v a b : Fin n → ℤ) : pair v (a + b) = pair v a + pair v b := by
  unfold pair
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

lemma pair_smul (v a : Fin n → ℤ) (k : ℤ) : pair v (k • a) = k * pair v a := by
  unfold pair
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring

lemma pair_single (v : Fin n → ℤ) (i : Fin n) : pair v (Pi.single i 1) = v i := by
  unfold pair
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

lemma pairR_cast (v a : Fin n → ℤ) : pairR v (fun i => ((a i : ℤ) : ℝ)) = ((pair v a : ℤ) : ℝ) := by
  unfold pair pairR
  push_cast
  rfl

lemma pair_congr {v w : Fin n → ℤ} (h : ∀ i, v i ≡ w i [ZMOD 2]) (c : Fin n → ℤ) : pair v c ≡ pair w c [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  have e : pair w c - pair v c = ∑ i, (w i - v i) * c i := by
    unfold pair
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_right (Int.modEq_iff_dvd.mp (h i)) _

lemma le_dualNorm (V : Finset (Fin n → ℤ)) (hV : V.Nonempty) {v : Fin n → ℤ} (hv : v ∈ V) (a : Fin n → ℤ) :
    pair v a ≤ dualNorm V hV a :=
  Finset.le_sup' (fun v => pair v a) hv

lemma dualNorm_eq (V : Finset (Fin n → ℤ)) (hV : V.Nonempty) {v : Fin n → ℤ} (hv : v ∈ V) (c : Fin n → ℤ)
    (hc : ∀ u ∈ V, pair u c ≤ pair v c) : dualNorm V hV c = pair v c :=
  le_antisymm (Finset.sup'_le hV _ hc) (le_dualNorm V hV hv c)

/-- Rounding K x to integers changes the gap of two pairings by at most the l1 distance. -/
lemma round_est (v u : Fin n → ℤ) (x : Fin n → ℝ) (K : ℝ) :
    K * (pairR v x - pairR u x) - l1 v u ≤
      ((pair v (fun i => ⌊K * x i⌋) - pair u (fun i => ⌊K * x i⌋) : ℤ) : ℝ) := by
  have e1 : ((pair v (fun i => ⌊K * x i⌋) - pair u (fun i => ⌊K * x i⌋) : ℤ) : ℝ) =
      ∑ i, ((v i : ℝ) - (u i : ℝ)) * (⌊K * x i⌋ : ℝ) := by
    unfold pair
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : K * (pairR v x - pairR u x) - l1 v u =
      ∑ i, (((v i : ℝ) - (u i : ℝ)) * (K * x i) - |(v i : ℝ) - (u i : ℝ)|) := by
    unfold pairR l1
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  refine Finset.sum_le_sum fun i _ => ?_
  have hf1 := Int.floor_le (K * x i)
  have hf2 := Int.lt_floor_add_one (K * x i)
  have h := mul_le_mul (le_abs_self ((v i : ℝ) - (u i : ℝ))) (show K * x i - (⌊K * x i⌋ : ℝ) ≤ 1 by linarith)
    (by linarith) (abs_nonneg _)
  nlinarith [h]

/-- The open normal cone of a vertex contains an integer vector. -/
lemma exists_int_point {V : Finset (Fin n → ℤ)} {v : Fin n → ℤ} (hv : IsVertex V v) :
    ∃ a : Fin n → ℤ, ∀ u ∈ V, u ≠ v → pair u a < pair v a := by
  obtain ⟨-, x, hx⟩ := hv
  obtain ⟨K, hK⟩ := exists_nat_gt (∑ w ∈ V.erase v, (l1 v w + 1) / (pairR v x - pairR w x))
  refine ⟨fun i => ⌊(K : ℝ) * x i⌋, fun u hu huv => ?_⟩
  have hgu : 0 < pairR v x - pairR u x := sub_pos.mpr (hx u hu huv)
  have h1 : (l1 v u + 1) / (pairR v x - pairR u x) ≤ ∑ w ∈ V.erase v, (l1 v w + 1) / (pairR v x - pairR w x) := by
    refine Finset.single_le_sum (f := fun w => (l1 v w + 1) / (pairR v x - pairR w x)) (fun w hw => ?_)
      (Finset.mem_erase.mpr ⟨huv, hu⟩)
    have hw' := Finset.mem_erase.mp hw
    have h3 : 0 < pairR v x - pairR w x := sub_pos.mpr (hx w hw'.2 hw'.1)
    have h4 : 0 ≤ l1 v w := Finset.sum_nonneg fun i _ => abs_nonneg _
    exact div_nonneg (by linarith) h3.le
  have h2 : l1 v u + 1 < (K : ℝ) * (pairR v x - pairR u x) := by
    have h := h1.trans_lt hK
    rwa [div_lt_iff₀ hgu] at h
  have h5 := round_est v u x (K : ℝ)
  have h6 : (0 : ℝ) < ((pair v (fun i => ⌊(K : ℝ) * x i⌋) - pair u (fun i => ⌊(K : ℝ) * x i⌋) : ℤ) : ℝ) := by
    linarith
  exact sub_pos.mp (Int.cast_pos.mp h6)

/-- If the norm is additive mod 2, then it agrees mod 2 with the pairing with any vertex. -/
lemma modEq_of_additive {V : Finset (Fin n → ℤ)} (hV : V.Nonempty) {v : Fin n → ℤ} (hv : IsVertex V v)
    (h : ∀ a b, dualNorm V hV (a + b) ≡ dualNorm V hV a + dualNorm V hV b [ZMOD 2]) (b : Fin n → ℤ) :
    dualNorm V hV b ≡ pair v b [ZMOD 2] := by
  obtain ⟨a, ha⟩ := exists_int_point hv
  have hk0 : 0 ≤ ∑ u ∈ V, |pair u b - pair v b| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have c1 : ∀ u ∈ V, pair u ((∑ u ∈ V, |pair u b - pair v b|) • a + b) ≤
      pair v ((∑ u ∈ V, |pair u b - pair v b|) • a + b) := by
    intro u hu
    rw [pair_add, pair_add, pair_smul, pair_smul]
    by_cases huv : u = v
    · rw [huv]
    · have h1 : pair u a + 1 ≤ pair v a := ha u hu huv
      have h2 : |pair u b - pair v b| ≤ ∑ u ∈ V, |pair u b - pair v b| :=
        Finset.single_le_sum (f := fun u => |pair u b - pair v b|) (fun _ _ => abs_nonneg _) hu
      have h3 := le_abs_self (pair u b - pair v b)
      have h4 := mul_nonneg hk0 (show (0 : ℤ) ≤ pair v a - pair u a - 1 by linarith)
      nlinarith [h4]
  have c2 : ∀ u ∈ V, pair u ((∑ u ∈ V, |pair u b - pair v b|) • a) ≤
      pair v ((∑ u ∈ V, |pair u b - pair v b|) • a) := by
    intro u hu
    rw [pair_smul, pair_smul]
    by_cases huv : u = v
    · rw [huv]
    · exact mul_le_mul_of_nonneg_left (ha u hu huv).le hk0
  have hadd := h ((∑ u ∈ V, |pair u b - pair v b|) • a) b
  rw [dualNorm_eq V hV hv.1 _ c1, dualNorm_eq V hV hv.1 _ c2, pair_add] at hadd
  exact (Int.ModEq.add_left_cancel' _ hadd).symm

lemma sq_dist (u v : Fin n → ℤ) : pair u u - 2 * pair u v + pair v v = ∑ i, (u i - v i) ^ 2 := by
  unfold pair
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sq_dist_pos {u v : Fin n → ℤ} (h : u ≠ v) : 0 < ∑ i, (u i - v i) ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : (u i - v i) ^ 2 ≤ ∑ i, (u i - v i) ^ 2 :=
    Finset.single_le_sum (f := fun i => (u i - v i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : 0 < (u i - v i) ^ 2 := by positivity
  exact lt_of_lt_of_le h2 h1

/-- The norm of an integer vector is attained at a vertex. -/
lemma exists_vertex (V : Finset (Fin n → ℤ)) (hV : V.Nonempty) (a : Fin n → ℤ) :
    ∃ v, IsVertex V v ∧ dualNorm V hV a = pair v a := by
  obtain ⟨v0, hv0, hv0a⟩ := Finset.exists_mem_eq_sup' hV (fun v => pair v a)
  have hF : (V.filter (fun u => pair u a = dualNorm V hV a)).Nonempty :=
    ⟨v0, Finset.mem_filter.mpr ⟨hv0, hv0a.symm⟩⟩
  obtain ⟨v, hvF, hmax⟩ := Finset.exists_max_image _ (fun u => pair u u) hF
  obtain ⟨hvV, hva⟩ := Finset.mem_filter.mp hvF
  refine ⟨v, ⟨hvV, fun i => ((((1 + ∑ u ∈ V, |pair u v - pair v v|) • a + v) i : ℤ) : ℝ), fun u hu huv => ?_⟩, hva.symm⟩
  rw [pairR_cast u ((1 + ∑ u ∈ V, |pair u v - pair v v|) • a + v),
    pairR_cast v ((1 + ∑ u ∈ V, |pair u v - pair v v|) • a + v)]
  apply Int.cast_lt.mpr
  rw [pair_add, pair_add, pair_smul, pair_smul]
  have hM : 0 ≤ ∑ u ∈ V, |pair u v - pair v v| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : |pair u v - pair v v| ≤ ∑ u ∈ V, |pair u v - pair v v| :=
    Finset.single_le_sum (f := fun u => |pair u v - pair v v|) (fun _ _ => abs_nonneg _) hu
  have h3 := le_abs_self (pair u v - pair v v)
  by_cases huF : pair u a = dualNorm V hV a
  · have h4 : pair u u ≤ pair v v := hmax u (Finset.mem_filter.mpr ⟨hu, huF⟩)
    have h5 := sq_dist_pos huv
    rw [← sq_dist] at h5
    rw [huF, hva]
    linarith
  · have h4 : pair u a + 1 ≤ pair v a := by
      have h5 := le_dualNorm V hV hu a
      rw [hva]
      exact lt_of_le_of_ne h5 huF
    have h6 := mul_nonneg (show (0 : ℤ) ≤ 1 + ∑ u ∈ V, |pair u v - pair v v| by linarith)
      (show (0 : ℤ) ≤ pair v a - pair u a - 1 by linarith)
    nlinarith [h6]

theorem OMA_main : type_of% @OMA.S_arxiv_2004_04407.main := by
  intro n V hV
  have key : (∀ v w, IsVertex V v → IsVertex V w → ∀ i, v i ≡ w i [ZMOD 2]) →
      ∀ v, IsVertex V v → ∀ a, dualNorm V hV a ≡ pair v a [ZMOD 2] := by
    intro h v hv a
    obtain ⟨w, hw, hwa⟩ := exists_vertex V hV a
    rw [hwa]
    exact pair_congr (h w v hw hv) a
  refine ⟨⟨fun h a b => ?_, fun h v w hv hw i => ?_⟩, key, exists_vertex V hV⟩
  · obtain ⟨v, hv, -⟩ := exists_vertex V hV 0
    have h1 := key h v hv (a + b)
    have h2 := key h v hv a
    have h3 := key h v hv b
    rw [pair_add] at h1
    exact h1.trans (h2.add h3).symm
  · have h1 := modEq_of_additive hV hv h (Pi.single i 1)
    have h2 := modEq_of_additive hV hw h (Pi.single i 1)
    rw [pair_single] at h1 h2
    exact h1.symm.trans h2

end OMA.P_arxiv_2004_04407

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_04407.main := OMA.P_arxiv_2004_04407.OMA_main
