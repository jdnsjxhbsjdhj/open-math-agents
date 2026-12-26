import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reserve-Absorption and Nibble-Counting Reduction for Toroidal n-Queens

Reduces `OMA.R_Green97_green_97_variants_bowtell_keevash_R1.H2` following Bowtell-Keevash
(arXiv:2109.08083) into three modular components:

- `H1`: Existence of a balanced reserve `(AR, AC, AM, AP)` of size `s = n / (Nat.log 2 n)^2`
  with an outer cover-down shell `(UR, UC, UM, UP)` of cover degree at least `12 * k`
  (`k = n / (Nat.log 2 n)^8`) and inner absorption for matchings covering all vertices outside
  the reserve, avoiding the inner core, and having size at most `n - s + 3 * k`.
- `H2`: Random-greedy / nibble counting lower bound on the residual 4-partite 4-uniform linear
  hypergraph outside any balanced reserve, giving at least `exp(n log n - (3 + ε) n)` toroidal
  matchings of size at least `n - s - k`.
- `H3`: Deterministic greedy cover-down in the linear toroidal hypergraph for odd `n`, extending
  any toroidal matching avoiding the reserve of size at least `n - s - k` to one covering all
  vertices outside the reserve, avoiding the inner core, and having size at most `n - s + 3 * k`.

In `main`, we combine `H1`, `H2`, and `H3` via double counting over full toroidal queen
configurations and prove that the logarithmic overcounting error vanishes as `n -> ∞`.
-/

namespace OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1

open Filter Topology Finset Green97
open scoped BigOperators

/-- Existence of a balanced reserve with an outer cover-down shell and inner absorption. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in toroidalDegrees,
    let s := n / (Nat.log 2 n) ^ 2
    let k := n / (Nat.log 2 n) ^ 8
    let Δ := n / (Nat.log 2 n) ^ 40
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∃ (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n)) (D : ℕ),
      let av := fun p : Fin n × Fin n ↦ p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
      UR ⊆ AR ∧ UC ⊆ AC ∧ UM ⊆ AM ∧ UP ⊆ AP ∧
      AR.card = s ∧ AC.card = s ∧ AM.card = s ∧ AP.card = s ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
      (∀ r ∉ AR, let d := (univ.filter fun c : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := (univ.filter fun r : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ m ∉ AM, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dm p = m).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dp p = u).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) ∧
      (∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) ∧
      (∀ m ∉ AM, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card) ∧
      (∀ u ∉ AP, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card) ∧
      ∀ Q : Finset (Fin n × Fin n),
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) →
        (∀ q ∈ Q, q.1 ∉ AR \ UR ∧ q.2 ∉ AC \ UC ∧ dm q ∉ AM \ UM ∧ dp q ∉ AP \ UP) →
        (∀ r ∉ AR, ∃ q ∈ Q, q.1 = r) → (∀ c ∉ AC, ∃ q ∈ Q, q.2 = c) →
        (∀ m ∉ AM, ∃ q ∈ Q, dm q = m) → (∀ u ∉ AP, ∃ q ∈ Q, dp q = u) →
        Q.card ≤ n - s + 3 * k →
        ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ q ∈ Q, σ q.1 = q.2

/-- Nibble / random-greedy lower bound for toroidal matchings avoiding any balanced reserve. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in toroidalDegrees,
    let s := n / (Nat.log 2 n) ^ 2
    let k := n / (Nat.log 2 n) ^ 8
    let Δ := n / (Nat.log 2 n) ^ 40
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    ∀ (AR AC : Finset (Fin n)) (AM AP : Finset (ZMod n)) (D : ℕ),
      let av := fun p : Fin n × Fin n ↦ p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP
      AR.card = s ∧ AC.card = s ∧ AM.card = s ∧ AP.card = s ∧ n - 3 * s ≤ D ∧ D ≤ n ∧
      (∀ r ∉ AR, let d := (univ.filter fun c : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ c ∉ AC, let d := (univ.filter fun r : Fin n ↦ av (r, c)).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ m ∉ AM, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dm p = m).card; D ≤ d + Δ ∧ d ≤ D + Δ) ∧
      (∀ u ∉ AP, let d := (univ.filter fun p : Fin n × Fin n ↦ av p ∧ dp p = u).card; D ≤ d + Δ ∧ d ≤ D + Δ) →
      let M_cnt := Nat.card { M : Finset (Fin n × Fin n) //
        (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
        (∀ p ∈ M, av p) ∧ n ≤ M.card + s + k }
      0 < M_cnt ∧ -3 - ε ≤ Real.log (M_cnt : ℝ) / (n : ℝ) - Real.log (n : ℝ)

/-- Deterministic greedy cover-down in the linear toroidal hypergraph for odd `n`. -/
def H3 : Prop :=
  ∀ (n s k : ℕ) (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n)),
    let dm := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
    let dp := fun p : Fin n × Fin n ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
    Odd n →
    AR.card = s → AC.card = s → AM.card = s → AP.card = s →
    UR ⊆ AR → UC ⊆ AC → UM ⊆ AM → UP ⊆ AP →
    (∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) →
    (∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card) →
    (∀ m ∉ AM, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card) →
    (∀ u ∉ AP, 12 * k ≤ (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card) →
    ∀ M : Finset (Fin n × Fin n),
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) →
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) →
      n ≤ M.card + s + k →
      ∃ Q : Finset (Fin n × Fin n),
        M ⊆ Q ∧
        (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
        (∀ q ∈ Q, q.1 ∉ AR \ UR ∧ q.2 ∉ AC \ UC ∧ dm q ∉ AM \ UM ∧ dp q ∉ AP \ UP) ∧
        (∀ r ∉ AR, ∃ q ∈ Q, q.1 = r) ∧ (∀ c ∉ AC, ∃ q ∈ Q, q.2 = c) ∧
        (∀ m ∉ AM, ∃ q ∈ Q, dm q = m) ∧ (∀ u ∉ AP, ∃ q ∈ Q, dp q = u) ∧
        Q.card ≤ n - s + 3 * k

lemma card_large_subsets_le {α : Type*} [DecidableEq α] (S : Finset α) (r : ℕ)
    (hS : 1 ≤ S.card) :
    (S.powerset.filter fun M ↦ S.card ≤ M.card + r).card ≤ (r + 1) * S.card ^ r := by
  let f : Finset α → Finset α := fun M ↦ S \ M
  have hinj : Set.InjOn f (S.powerset.filter fun M ↦ S.card ≤ M.card + r) := by
    intro M₁ hM₁ M₂ hM₂ hEq
    have h1 : M₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM₁).1
    have h2 : M₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM₂).1
    dsimp only [f] at hEq
    calc M₁ = S \ (S \ M₁) := (Finset.sdiff_sdiff_eq_self h1).symm
      _ = S \ (S \ M₂) := by rw [hEq]
      _ = M₂ := Finset.sdiff_sdiff_eq_self h2
  have hsub : (S.powerset.filter fun M ↦ S.card ≤ M.card + r).image f ⊆
      (Finset.range (r + 1)).biUnion fun j ↦ S.powersetCard j := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨M, hM, rfl⟩
    have hMS : M ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1
    have hcard : S.card ≤ M.card + r := (Finset.mem_filter.mp hM).2
    have hdiff : (S \ M).card ≤ r := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMS]
      omega
    exact Finset.mem_biUnion.mpr ⟨(S \ M).card, Finset.mem_range.mpr (by omega),
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩⟩
  calc
    (S.powerset.filter fun M ↦ S.card ≤ M.card + r).card
      = ((S.powerset.filter fun M ↦ S.card ≤ M.card + r).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range (r + 1)).biUnion fun j ↦ S.powersetCard j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range (r + 1), (S.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (r + 1), S.card.choose j := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∑ _j ∈ Finset.range (r + 1), S.card ^ r := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc S.card.choose j
            = S.card.descFactorial j / j.factorial := Nat.choose_eq_descFactorial_div_factorial _ _
          _ ≤ S.card.descFactorial j := Nat.div_le_self _ _
          _ ≤ S.card ^ j := Nat.descFactorial_le_pow _ _
          _ ≤ S.card ^ r := Nat.pow_le_pow_right hS hjr
    _ = (r + 1) * S.card ^ r := by
        simp [Finset.sum_const]

lemma double_counting_bound {n r : ℕ} (hn : 1 ≤ n)
    (G : Finset (Finset (Fin n × Fin n)))
    (hG : ∀ M ∈ G, n ≤ M.card + r ∧
      ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ p ∈ M, σ p.1 = p.2) :
    G.card ≤ numToroidalQueens n * ((r + 1) * n ^ r) := by
  let g : Equiv.Perm (Fin n) → Finset (Fin n × Fin n) :=
    fun σ ↦ Finset.univ.image fun i : Fin n ↦ (i, σ i)
  have hg_card : ∀ σ : Equiv.Perm (Fin n), (g σ).card = n := fun σ ↦ by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j h; exact (Prod.mk.inj h).1
  let T : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter IsToroidalQueens
  have hsub : G ⊆ T.biUnion fun σ ↦
      (g σ).powerset.filter fun M ↦ (g σ).card ≤ M.card + r := by
    intro M hM
    rcases hG M hM with ⟨hcard, σ, hσ, hMσ⟩
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_image]
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (hMσ p hp)⟩
    · rw [hg_card σ]
      exact hcard
  have hT : T.card = numToroidalQueens n := rfl
  rw [← hT]
  calc
    G.card ≤ (T.biUnion fun σ ↦
        (g σ).powerset.filter fun M ↦ (g σ).card ≤ M.card + r).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ σ ∈ T, ((g σ).powerset.filter fun M ↦ (g σ).card ≤ M.card + r).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ T, ((r + 1) * n ^ r) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        exact (card_large_subsets_le (g σ) r (by rw [hg_card σ]; exact hn)).trans_eq (by rw [hg_card σ])
    _ = T.card * ((r + 1) * n ^ r) := by
        simp [Finset.sum_const]

lemma log_le_natLog_add_one (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hlt_r : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2 : Real.log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at h
  calc
    Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hpos hlt_r.le
    _ = ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (Nat.log 2 n + 1)
    _ ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) * 1 := by gcongr
    _ = (Nat.log 2 n : ℝ) + 1 := by push_cast; ring

lemma overhead_eventually_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      let s := n / (Nat.log 2 n) ^ 2
      let k := n / (Nat.log 2 n) ^ 8
      (Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤ ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  let N := max 16 (2 ^ (M + 1))
  filter_upwards [eventually_ge_atTop N] with n hn
  dsimp only
  set L : ℕ := Nat.log 2 n
  set s : ℕ := n / L ^ 2
  set k : ℕ := n / L ^ 8
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn2M : 2 ^ (M + 1) ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL_ge : M + 1 ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) hn2M
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  have hL4 : 4 ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) (show 2 ^ 4 ≤ n by omega)
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_s : k ≤ s := by
    refine Nat.div_le_div_left ?_ (by positivity)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hs_le_real : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have hmul : s * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    have hmul_r : (s : ℝ) * (L : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hmul
    exact (le_div_iff₀ (by positivity)).mpr hmul_r
  have hsk_le_real : ((s + k : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (L : ℝ) ^ 2 := by
    have h1 : (s + k : ℕ) ≤ 2 * s := by omega
    have h2 : ((s + k : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast h1
    linarith [mul_le_mul_of_nonneg_left hs_le_real (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * ((n : ℝ) / (L : ℝ) ^ 2) = 2 * (n : ℝ) / (L : ℝ) ^ 2 by ring]
  have hs_le_n : s ≤ n / 16 := Nat.div_le_div_left (by nlinarith) (by norm_num)
  have hsk1_le_n : s + k + 1 ≤ n := by omega
  have hlog_n : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := log_le_natLog_add_one n (by omega)
  have hlog_n_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hlog_sk1 : Real.log ((s + k + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by
    calc Real.log ((s + k + 1 : ℕ) : ℝ)
        ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hsk1_le_n)
      _ ≤ (L : ℝ) + 1 := hlog_n
  have hL_le_n : (L : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hsq : L ^ 2 ≤ 2 ^ L := by
      have aux : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have h1 : 2 * m + 1 ≤ m ^ 2 := by nlinarith
          calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
            _ ≤ m ^ 2 + m ^ 2 := by omega
            _ = 2 * m ^ 2 := by ring
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      exact aux L hL4
    exact_mod_cast le_trans hsq h2L
  have hterm1 : Real.log ((s + k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by
    calc Real.log ((s + k + 1 : ℕ) : ℝ) / (n : ℝ)
        ≤ ((L : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right hlog_sk1 hn_pos.le
      _ ≤ ((L : ℝ) + 1) / (L : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hL_le_n
  have hterm2 : (((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤
      2 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by
    have hprod : ((s + k : ℕ) : ℝ) * Real.log (n : ℝ) ≤
        (2 * (n : ℝ) / (L : ℝ) ^ 2) * ((L : ℝ) + 1) :=
      mul_le_mul hsk_le_real hlog_n hlog_n_nonneg (by positivity)
    calc (((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ)
        ≤ ((2 * (n : ℝ) / (L : ℝ) ^ 2) * ((L : ℝ) + 1)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hprod hn_pos.le
      _ = 2 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by field_simp [hn_pos.ne']
  have hL_gt : 8 / ε < (L : ℝ) := by
    have hM_le : (M : ℝ) < (L : ℝ) := by exact_mod_cast (show M < L by omega)
    linarith
  have hL_bound : 3 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 ≤ ε := by
    have hL1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      linarith
    have hstep1 : 3 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 ≤ 6 / (L : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      nlinarith
    have hstep2 : 6 / (L : ℝ) ≤ ε := by
      rw [div_le_iff₀ hL_pos]
      have h8 : 8 < (L : ℝ) * ε := (div_lt_iff₀ hε).mp hL_gt
      linarith
    exact le_trans hstep1 hstep2
  have hsum : ((L : ℝ) + 1) / (L : ℝ) ^ 2 + 2 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 =
      3 * ((L : ℝ) + 1) / (L : ℝ) ^ 2 := by ring
  rw [add_div]
  linarith

theorem main : H1 → H2 → H3 → OMA.R_Green97_green_97_variants_bowtell_keevash_R1.H2 := by
  intro h1 h2 h3 ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h ↦ h)
  have hge1 : ∀ᶠ n : ℕ in toroidalDegrees, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  have hov : ∀ᶠ n : ℕ in toroidalDegrees,
      let s := n / (Nat.log 2 n) ^ 2
      let k := n / (Nat.log 2 n) ^ 8
      (Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) ≤ ε / 2 :=
    Filter.Eventually.filter_mono inf_le_left (overhead_eventually_small (ε / 2) hε2)
  filter_upwards [h1, h2 (ε / 2) hε2, hmod, hge1, hov] with n h1n h2n hmodn hn1 hovn
  dsimp only at h1n h2n hovn
  set s := n / (Nat.log 2 n) ^ 2
  set k := n / (Nat.log 2 n) ^ 8
  set Δ := n / (Nat.log 2 n) ^ 40
  let dm : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p ↦ (p.2.val : ZMod n) + (p.1.val : ZMod n)
  rcases h1n with ⟨AR, AC, UR, UC, AM, AP, UM, UP, D,
    hUR, hUC, hUM, hUP, hAR, hAC, hAM, hAP, hDlo, hDhi,
    hdegR, hdegC, hdegM, hdegP, hcovR, hcovC, hcovM, hcovP, hAbs⟩
  rcases h2n AR AC AM AP D ⟨hAR, hAC, hAM, hAP, hDlo, hDhi, hdegR, hdegC, hdegM, hdegP⟩ with
    ⟨hMpos, hMlog⟩
  have hodd : Odd n := by
    rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  classical
  let G : Finset (Finset (Fin n × Fin n)) := univ.filter fun M ↦
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
    (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧
    n ≤ M.card + s + k
  have hGcard : Nat.card { M : Finset (Fin n × Fin n) //
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧
      n ≤ M.card + s + k } = G.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hGcard] at hMpos hMlog
  have hGext : ∀ M ∈ G, n ≤ M.card + (s + k) ∧
      ∃ σ : Equiv.Perm (Fin n), IsToroidalQueens σ ∧ ∀ p ∈ M, σ p.1 = p.2 := by
    intro M hM
    rcases (Finset.mem_filter.mp hM).2 with ⟨hm, ha, hc⟩
    refine ⟨by omega, ?_⟩
    rcases h3 n s k AR AC UR UC AM AP UM UP hodd hAR hAC hAM hAP hUR hUC hUM hUP
      hcovR hcovC hcovM hcovP M hm ha hc with
      ⟨Q, hMQ, hQm, hQav, hQr, hQc, hQdm, hQdp, hQcard⟩
    rcases hAbs Q hQm hQav hQr hQc hQdm hQdp hQcard with ⟨σ, hσ, hQσ⟩
    exact ⟨σ, hσ, fun p hp ↦ hQσ p (hMQ hp)⟩
  have hdc : G.card ≤ numToroidalQueens n * ((s + k + 1) * n ^ (s + k)) :=
    double_counting_bound hn1 G hGext
  have hTpos : 0 < numToroidalQueens n := by
    by_contra hzero
    have hTz : numToroidalQueens n = 0 := by omega
    rw [hTz, zero_mul] at hdc
    exact absurd hdc (by exact Nat.not_le_of_gt hMpos)
  refine ⟨hTpos, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hMpos_r : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hMpos
  have hTpos_r : (0 : ℝ) < (numToroidalQueens n : ℝ) := Nat.cast_pos.mpr hTpos
  have hsk1_pos : (0 : ℝ) < ((s + k + 1 : ℕ) : ℝ) := by positivity
  have hdc_r : (G.card : ℝ) ≤
      (numToroidalQueens n : ℝ) * (((s + k + 1 : ℕ) : ℝ) * (n : ℝ) ^ (s + k)) := by
    exact_mod_cast hdc
  have hlog_le : Real.log (G.card : ℝ) ≤
      Real.log (numToroidalQueens n : ℝ) +
        Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ) := by
    have h1 := Real.log_le_log hMpos_r hdc_r
    rw [Real.log_mul hTpos_r.ne' (by positivity),
      Real.log_mul hsk1_pos.ne' (by positivity),
      Real.log_pow] at h1
    linarith
  have hdiv_le : Real.log (G.card : ℝ) / (n : ℝ) ≤
      Real.log (numToroidalQueens n : ℝ) / (n : ℝ) +
        (Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) := by
    have h := div_le_div_of_nonneg_right hlog_le hn_pos.le
    linarith [show (Real.log (numToroidalQueens n : ℝ) +
        Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) =
      Real.log (numToroidalQueens n : ℝ) / (n : ℝ) +
        (Real.log ((s + k + 1 : ℕ) : ℝ) + ((s + k : ℕ) : ℝ) * Real.log (n : ℝ)) / (n : ℝ) by ring]
  linarith

end OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1
