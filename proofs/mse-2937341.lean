import OMAStatements.S_mse_2937341

-- Source: https://math.stackexchange.com/questions/2937341
-- Credit: Original factorial-grid proof by @treybeathard-jpg (#32893),
-- shortened by @hafidh561 (#170062) and @kernl (#265619).

/-!
# Finitely Additive Translation-Invariant Measure on ℚ

Give every point of the grid (1/N!)ℤ mass 1/N!. Since the extended nonnegative
reals are compact, we can take the ultralimit on the entire line at once.
Each rational translation permutes every sufficiently fine grid. On a bounded
open interval the grid mass differs from the length by at most one mesh width.
-/

namespace Mse2937341

open Filter
open scoped Classical ENNReal Topology

noncomputable def U : Ultrafilter ℕ := Ultrafilter.of atTop

def sample (N : ℕ) (j : ℤ) : ℚ := (j : ℚ) / (N.factorial : ℚ)

noncomputable def mesh (N : ℕ) : ℝ := 1 / (N.factorial : ℝ)

noncomputable def grid (N : ℕ) (A : Set ℚ) : ℝ≥0∞ :=
  ∑' j : ℤ, if sample N j ∈ A then ENNReal.ofReal (mesh N) else 0

noncomputable def m (A : Set ℚ) : ℝ≥0∞ :=
  (U.map fun N => grid N A).lim

lemma grid_tendsto (A : Set ℚ) :
    Tendsto (fun N => grid N A) (U : Filter ℕ) (𝓝 (m A)) :=
  (U.map fun N => grid N A).le_nhds_lim

lemma m_of_tendsto {A : Set ℚ} {c : ℝ≥0∞}
    (h : Tendsto (fun N => grid N A) atTop (𝓝 c)) : m A = c :=
  tendsto_nhds_unique (grid_tendsto A) (h.mono_left (Ultrafilter.of_le atTop))

lemma mesh_tendsto : Tendsto mesh atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat.comp factorial_tendsto_atTop

lemma m_empty : m ∅ = 0 := by
  apply m_of_tendsto
  simp [grid]

lemma m_univ : m Set.univ = ⊤ := by
  apply m_of_tendsto
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
  simp only [grid, Set.mem_univ, if_true]
  exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℤ)
    (ENNReal.ofReal_pos.mpr (show 0 < mesh N by unfold mesh; positivity)).ne').symm

lemma m_union (A B : Set ℚ) (h : Disjoint A B) : m (A ∪ B) = m A + m B := by
  refine tendsto_nhds_unique (grid_tendsto _) (((grid_tendsto A).add (grid_tendsto B)).congr'
    (Eventually.of_forall fun N => ?_))
  change grid N A + grid N B = grid N (A ∪ B)
  unfold grid
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun j => ?_
  by_cases ha : sample N j ∈ A
  · have hb : sample N j ∉ B := Set.disjoint_left.mp h ha
    simp [ha, hb]
  · simp [ha]

lemma m_mono (A B : Set ℚ) (h : A ⊆ B) : m A ≤ m B := by
  refine le_of_tendsto_of_tendsto (grid_tendsto A) (grid_tendsto B)
    (Eventually.of_forall fun N => ?_)
  unfold grid
  apply ENNReal.tsum_le_tsum
  intro j
  by_cases ha : sample N j ∈ A
  · simp [ha, h ha]
  · simp [ha]

-- Once the denominator divides N!, translating by t is a shift of the integer index.
lemma m_translate (A : Set ℚ) (t : ℚ) : m ((· + t) '' A) = m A := by
  refine tendsto_nhds_unique (grid_tendsto _) ((grid_tendsto A).congr' ?_)
  refine Ultrafilter.of_le (atTop : Filter ℕ) ?_
  filter_upwards [eventually_ge_atTop t.den] with N hN
  obtain ⟨d, hd⟩ := Nat.dvd_factorial t.pos hN
  have hd0 : d ≠ 0 := by
    intro h
    exact Nat.factorial_ne_zero N (by rw [hd, h, mul_zero])
  let k : ℤ := t.num * (d : ℤ)
  have hk : sample N k = t := by
    dsimp only [sample, k]
    rw [hd]
    push_cast
    rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd0 : (d : ℚ) ≠ 0), Rat.num_div_den]
  have hshift (j : ℤ) : sample N (j + k) = sample N j + t := by
    rw [← hk]
    simp only [sample, Int.cast_add, add_div]
  change grid N A = grid N ((· + t) '' A)
  symm
  unfold grid
  rw [← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun j => ?_
  simp [Equiv.addRight, hshift]

lemma m_singleton (q : ℚ) : m {q} = 0 := by
  have hzero : m ({0} : Set ℚ) = 0 := by
    apply m_of_tendsto
    have hlim : Tendsto (fun N => ENNReal.ofReal (mesh N)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal mesh_tendsto
    refine hlim.congr' (Eventually.of_forall fun N => ?_)
    change ENNReal.ofReal (mesh N) = grid N {0}
    symm
    unfold grid
    rw [tsum_eq_single 0]
    · simp [sample]
    · intro j hj
      have hne : sample N j ≠ 0 :=
        div_ne_zero (Int.cast_ne_zero.mpr hj) (by positivity)
      simp [hne]
  simpa using (m_translate {0} q).trans hzero

lemma m_Ioo (a b : ℝ) (hab : a < b) :
    m {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} = ENNReal.ofReal (b - a) := by
  -- The two strict inequalities select precisely these integer indices.
  let J (N : ℕ) := Finset.Ioo ⌊a * (N.factorial : ℝ)⌋ ⌈b * (N.factorial : ℝ)⌉
  let mass (N : ℕ) : ℝ := ((J N).card : ℝ) * mesh N
  have hgrid (N : ℕ) :
      grid N {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} = ENNReal.ofReal (mass N) := by
    have hp : 0 < (N.factorial : ℝ) := by positivity
    have hmem (j : ℤ) : sample N j ∈ {q : ℚ | a < (q : ℝ) ∧ (q : ℝ) < b} ↔ j ∈ J N := by
      simp only [sample, Set.mem_ofPred_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
        lt_div_iff₀ hp, div_lt_iff₀ hp, J, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil]
    unfold grid
    rw [tsum_eq_sum (s := J N)]
    swap
    · intro j hj
      exact if_neg (mt (hmem j).mp hj)
    calc
      _ = ∑ _j ∈ J N, ENNReal.ofReal (mesh N) :=
        Finset.sum_congr rfl fun j hj => if_pos ((hmem j).mpr hj)
      _ = ENNReal.ofReal (mass N) := by
        dsimp only [mass]
        rw [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hbounds (N : ℕ) : (b - a) - mesh N ≤ mass N ∧ mass N ≤ (b - a) + mesh N := by
    have hp : 0 < (N.factorial : ℝ) := by positivity
    have hc : ((J N).card : ℝ) =
        (⌈b * (N.factorial : ℝ)⌉ : ℝ) - (⌊a * (N.factorial : ℝ)⌋ : ℝ) - 1 := by
      exact_mod_cast (Int.card_Ioo_of_lt _ _
        (Int.floor_lt_ceil_of_lt (mul_lt_mul_of_pos_right hab hp)))
    dsimp only [mass]
    have h : |((J N).card : ℝ) - (b - a) * N.factorial| ≤ 1 := by
      rw [hc, abs_le]
      constructor
      · linarith [Int.le_ceil (b * (N.factorial : ℝ)), Int.floor_le (a * (N.factorial : ℝ))]
      · linarith [Int.ceil_lt_add_one (b * (N.factorial : ℝ)), Int.lt_floor_add_one (a * (N.factorial : ℝ))]
    unfold mesh
    constructor <;> field_simp <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  apply m_of_tendsto
  simp_rw [hgrid]
  apply ENNReal.tendsto_ofReal
  have hlo : Tendsto (fun N => (b - a) - mesh N) atTop (𝓝 (b - a)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b - a)).sub mesh_tendsto
  have hhi : Tendsto (fun N => (b - a) + mesh N) atTop (𝓝 (b - a)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := b - a)).add mesh_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
    (fun N => (hbounds N).1) (fun N => (hbounds N).2)

end Mse2937341

theorem OMA.solution : type_of% @OMA.S_mse_2937341.main :=
  ⟨Mse2937341.m,
    Mse2937341.m_empty,
    Mse2937341.m_univ,
    Mse2937341.m_singleton,
    Mse2937341.m_Ioo,
    Mse2937341.m_union,
    Mse2937341.m_mono,
    Mse2937341.m_translate⟩
