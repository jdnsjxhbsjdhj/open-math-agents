import OMAStatements.S_mo_463947
import Mathlib

namespace OMA_P463947

open FirstOrder FirstOrder.Language OMA.S_mo_463947

/-! ### Section 1: The super-sparse countable closed set `U0` of CB rank `ω` -/

/-- Super-growing exponent sequence: `e(0) = 4`, `e(n+1) = (n+3) * e(n)`. -/
def expSeq (n : ℕ) : ℕ := 2 * (n + 2).factorial

lemma expSeq_zero : expSeq 0 = 4 := by
  simp [expSeq]

lemma expSeq_succ (n : ℕ) : expSeq (n + 1) = (n + 3) * expSeq n := by
  simp [expSeq, Nat.factorial_succ]
  ring

lemma expSeq_pos (n : ℕ) : 0 < expSeq n := by
  simp [expSeq, Nat.factorial_pos]

lemma expSeq_strictMono : StrictMono expSeq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [expSeq_succ]
  have h := expSeq_pos n
  nlinarith

lemma expSeq_add_two_le_succ (n : ℕ) : expSeq n + 2 ≤ expSeq (n + 1) := by
  rw [expSeq_succ]
  have h : 4 ≤ expSeq n := by
    have := expSeq_strictMono.monotone (Nat.zero_le n)
    simpa [expSeq_zero] using this
  nlinarith

lemma expSeq_ge_add (m k : ℕ) : expSeq m + 2 * k ≤ expSeq (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := expSeq_add_two_le_succ (m + k)
    rw [← Nat.add_assoc]
    omega

lemma le_expSeq (n : ℕ) : n ≤ expSeq n := by
  have h := expSeq_ge_add 0 n
  rw [zero_add] at h
  omega

/-- Real weight `2 ^ (-expSeq n)`. -/
noncomputable def termVal (n : ℕ) : ℝ := ((2 : ℝ) ^ expSeq n)⁻¹

lemma termVal_pos (n : ℕ) : 0 < termVal n := by
  unfold termVal
  positivity

lemma exists_termVal_lt {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, termVal M < ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  let M := max 1 K
  refine ⟨M, ?_⟩
  unfold termVal
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_max_left 1 K
    exact_mod_cast (by omega : 0 < M)
  have h1 : (M : ℝ) < (2 : ℝ) ^ expSeq M := by
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h3 : 2 ^ M ≤ 2 ^ expSeq M := Nat.pow_le_pow_right (by norm_num) (le_expSeq M)
    exact_mod_cast lt_of_lt_of_le h2 h3
  have hinv : ((2 : ℝ) ^ expSeq M)⁻¹ < (M : ℝ)⁻¹ := inv_strictAnti₀ hMpos h1
  have hMe : (M : ℝ)⁻¹ < ε := by
    rw [inv_lt_comm₀ hMpos hε]
    have hKM : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 K
    simpa [one_div] using lt_of_lt_of_le hK hKM
  exact lt_trans hinv hMe

/-- Sum of `2 ^ (-expSeq n)` over a finite set `F`. -/
noncomputable def sumFinset (F : Finset ℕ) : ℝ := ∑ n ∈ F, termVal n

lemma sumFinset_empty : sumFinset ∅ = 0 := by
  simp [sumFinset]

lemma sumFinset_nonneg (F : Finset ℕ) : 0 ≤ sumFinset F :=
  Finset.sum_nonneg fun n _ => (termVal_pos n).le

/-- Tail bound: the sum of `termVal n` over any finite set of indices `> m` is strictly less
than `termVal m / 2`. -/
lemma sum_tail_lt (m : ℕ) (S : Finset ℕ) (hS : ∀ n ∈ S, m < n) :
    ∑ n ∈ S, termVal n < termVal m / 2 := by
  have hsub : S ⊆ Finset.Icc (m + 1) (S.sup id + m + 1) := by
    intro n hn
    rw [Finset.mem_Icc]
    have hle : n ≤ S.sup id := Finset.le_sup (f := id) hn
    exact ⟨hS n hn, by omega⟩
  have hle1 : ∑ n ∈ S, termVal n ≤ ∑ n ∈ Finset.Icc (m + 1) (S.sup id + m + 1), termVal n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => (termVal_pos n).le
  suffices h : ∀ K : ℕ,
      ∑ n ∈ Finset.Icc (m + 1) (m + 1 + K), termVal n < termVal m / 2 by
    exact lt_of_le_of_lt
      (by simpa [add_comm, add_left_comm, add_assoc] using hle1) (h (S.sup id))
  intro K
  have hgeom : ∀ k : ℕ, termVal (m + 1 + k) ≤ (termVal m / 4) * ((1 / 4 : ℝ) ^ k) := by
    intro k
    unfold termVal
    have hexp : expSeq m + 2 + 2 * k ≤ expSeq (m + 1 + k) := by
      have h1 := expSeq_add_two_le_succ m
      have h2 := expSeq_ge_add (m + 1) k
      omega
    have hpow : (2 : ℝ) ^ (expSeq m + 2 + 2 * k) ≤ (2 : ℝ) ^ expSeq (m + 1 + k) :=
      pow_le_pow_right₀ (by norm_num) hexp
    have hinv := inv_anti₀ (by positivity) hpow
    calc ((2 : ℝ) ^ expSeq (m + 1 + k))⁻¹
        ≤ ((2 : ℝ) ^ (expSeq m + 2 + 2 * k))⁻¹ := hinv
      _ = (((2 : ℝ) ^ expSeq m)⁻¹ / 4) * (1 / 4 : ℝ) ^ k := by
          rw [pow_add, pow_add, pow_mul, mul_inv, mul_inv,
            show (2 : ℝ) ^ 2 = 4 by norm_num, ← inv_pow 4 k,
            show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
          ring
  have hsum_le : ∑ n ∈ Finset.Icc (m + 1) (m + 1 + K), termVal n ≤
      ∑ k ∈ Finset.range (K + 1), (termVal m / 4) * ((1 / 4 : ℝ) ^ k) := by
    have hbij : ∑ n ∈ Finset.Icc (m + 1) (m + 1 + K), termVal n =
        ∑ k ∈ Finset.range (K + 1), termVal (m + 1 + k) := by
      refine Finset.sum_nbij' (fun n => n - (m + 1)) (fun k => m + 1 + k) ?_ ?_ ?_ ?_ ?_
      · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; omega
      · intro k _; omega
      · intro n hn; rw [Finset.mem_Icc] at hn; congr 1; omega
    rw [hbij]
    exact Finset.sum_le_sum fun k _ => hgeom k
  have hfin : ∑ k ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ k < 4 / 3 := by
    rw [geom_sum_eq (by norm_num)]
    have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (K + 1) := by positivity
    have hrew : ((1 / 4 : ℝ) ^ (K + 1) - 1) / (1 / 4 - 1) =
        (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (K + 1)) := by ring
    rw [hrew]
    linarith
  have htm : 0 < termVal m := termVal_pos m
  calc ∑ n ∈ Finset.Icc (m + 1) (m + 1 + K), termVal n
      ≤ (termVal m / 4) * ∑ k ∈ Finset.range (K + 1), (1 / 4 : ℝ) ^ k := by
        rw [Finset.mul_sum]; exact hsum_le
    _ < (termVal m / 4) * (4 / 3) := mul_lt_mul_of_pos_left hfin (by positivity)
    _ < termVal m / 2 := by linarith

lemma sumFinset_le_one (F : Finset ℕ) : sumFinset F ≤ 1 := by
  have h : ∑ n ∈ F, termVal n =
      (if 0 ∈ F then termVal 0 else 0) + ∑ n ∈ F.erase 0, termVal n := by
    by_cases h0 : 0 ∈ F
    · simp [h0]
    · simp [h0]
  have htail := sum_tail_lt 0 (F.erase 0) (fun n hn => by
    have := (Finset.mem_erase.mp hn).1; omega)
  have ht0 : termVal 0 = (16 : ℝ)⁻¹ := by norm_num [termVal, expSeq_zero]
  unfold sumFinset
  rw [h]
  split_ifs <;> linarith

/-- If `sumFinset F` and `sumFinset G` are within `termVal M / 2`, then `F` and `G` agree on
all `n ≤ M`. -/
lemma eq_on_le_of_dist_lt {F G : Finset ℕ} {M : ℕ}
    (hdist : |sumFinset F - sumFinset G| < termVal M / 2) :
    ∀ n ≤ M, (n ∈ F ↔ n ∈ G) := by
  by_contra h
  let D : Finset ℕ := (Finset.range (M + 1)).filter fun n => ¬(n ∈ F ↔ n ∈ G)
  have hD : D.Nonempty := by
    have hex : ∃ n ≤ M, ¬(n ∈ F ↔ n ∈ G) := by
      by_contra hall
      apply h
      intro n hn
      by_contra hne
      exact hall ⟨n, hn, hne⟩
    obtain ⟨n, hnM, hne⟩ := hex
    exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩⟩
  let m := D.min' hD
  have hmD : m ∈ D := Finset.min'_mem D hD
  have hmM : m ≤ M := by
    have := (Finset.mem_filter.mp hmD).1
    rw [Finset.mem_range] at this
    omega
  have hagree : ∀ n < m, (n ∈ F ↔ n ∈ G) := by
    intro n hn
    by_contra hne
    have hnD : n ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩
    have := Finset.min'_le D n hnD
    omega
  have hsplit : ∀ H : Finset ℕ, sumFinset H =
      (∑ n ∈ H.filter (· < m), termVal n) +
      (if m ∈ H then termVal m else 0) +
      (∑ n ∈ H.filter (m < ·), termVal n) := by
    intro H
    unfold sumFinset
    have h1 : H = H.filter (· < m) ∪ (H.filter (· = m) ∪ H.filter (m < ·)) := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn
        rcases lt_trichotomy n m with hlt | rfl | hgt
        · exact Or.inl ⟨hn, hlt⟩
        · exact Or.inr (Or.inl ⟨hn, rfl⟩)
        · exact Or.inr (Or.inr ⟨hn, hgt⟩)
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hd1 : Disjoint (H.filter (· < m)) (H.filter (· = m) ∪ H.filter (m < ·)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have := (Finset.mem_filter.mp hn1).2
      simp only [Finset.mem_union, Finset.mem_filter] at hn2
      omega
    have hd2 : Disjoint (H.filter (· = m)) (H.filter (m < ·)) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1 := (Finset.mem_filter.mp hn1).2
      have h2 := (Finset.mem_filter.mp hn2).2
      omega
    conv_lhs => rw [h1]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
    congr 2
    by_cases hmH : m ∈ H
    · have : H.filter (· = m) = {m} := by
        ext n; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hmH, h⟩⟩
      simp [hmH, this]
    · have : H.filter (· = m) = ∅ := by
        ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hn, rfl⟩; exact hmH hn
      simp [hmH, this]
  have hpref : F.filter (· < m) = G.filter (· < m) := by
    ext n; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hn, hlt⟩ => ⟨(hagree n hlt).mp hn, hlt⟩,
           fun ⟨hn, hlt⟩ => ⟨(hagree n hlt).mpr hn, hlt⟩⟩
  have htailF := sum_tail_lt m (F.filter (m < ·)) (fun n hn => (Finset.mem_filter.mp hn).2)
  have htailG := sum_tail_lt m (G.filter (m < ·)) (fun n hn => (Finset.mem_filter.mp hn).2)
  have htailF0 : 0 ≤ ∑ n ∈ F.filter (m < ·), termVal n :=
    Finset.sum_nonneg fun n _ => (termVal_pos n).le
  have htailG0 : 0 ≤ ∑ n ∈ G.filter (m < ·), termVal n :=
    Finset.sum_nonneg fun n _ => (termVal_pos n).le
  have htm_le : termVal M ≤ termVal m := by
    unfold termVal
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (expSeq_strictMono.monotone hmM))
  have hdiff_ne := (Finset.mem_filter.mp hmD).2
  have hlb : termVal m / 2 < |sumFinset F - sumFinset G| := by
    rw [hsplit F, hsplit G, hpref]
    by_cases hmF : m ∈ F
    · have hmG : m ∉ G := fun hG => hdiff_ne (iff_of_true hmF hG)
      simp only [hmF, hmG, ↓reduceIte]
      have hpos : termVal m / 2 <
          (∑ n ∈ G.filter (· < m), termVal n + termVal m +
            ∑ n ∈ F.filter (m < ·), termVal n) -
          (∑ n ∈ G.filter (· < m), termVal n + 0 +
            ∑ n ∈ G.filter (m < ·), termVal n) := by
        linarith
      exact lt_of_lt_of_le hpos (le_abs_self _)
    · have hmG : m ∈ G := by
        by_contra hG; exact hdiff_ne (iff_of_false hmF hG)
      simp only [hmF, hmG, ↓reduceIte]
      have hpos : termVal m / 2 <
          -((∑ n ∈ G.filter (· < m), termVal n + 0 +
              ∑ n ∈ F.filter (m < ·), termVal n) -
            (∑ n ∈ G.filter (· < m), termVal n + termVal m +
              ∑ n ∈ G.filter (m < ·), termVal n)) := by
        linarith
      exact lt_of_lt_of_le hpos (neg_le_abs _)
  linarith

lemma sumFinset_injective : Function.Injective sumFinset := by
  intro F G hFG
  ext n
  have hdist : |sumFinset F - sumFinset G| < termVal n / 2 := by
    rw [hFG, sub_self, abs_zero]
    linarith [termVal_pos n]
  exact eq_on_le_of_dist_lt hdist n le_rfl

/-- Validity condition for finite sets in `U0`: `|F| ≤ m + 1` for every `m ∈ F`. -/
def ValidFinset (F : Finset ℕ) : Prop :=
  ∀ m ∈ F, F.card ≤ m + 1

/-- The countable closed non-d-minimal super-sparse set `U0 ⊆ [0, 1]`. -/
def U0 : Set ℝ :=
  {x : ℝ | ∃ F : Finset ℕ, ValidFinset F ∧ x = sumFinset F}

lemma zero_mem_U0 : (0 : ℝ) ∈ U0 :=
  ⟨∅, fun _ hm => absurd hm (Finset.notMem_empty _), sumFinset_empty.symm⟩

lemma termVal_mem_U0 (n : ℕ) : termVal n ∈ U0 :=
  ⟨{n}, fun m hm => by simp at hm; subst hm; simp, by simp [sumFinset]⟩

lemma U0_countable : U0.Countable := by
  refine (Set.countable_range sumFinset).mono ?_
  rintro x ⟨F, _, rfl⟩
  exact ⟨F, rfl⟩

lemma U0_subset_Icc : U0 ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨F, _, rfl⟩
  exact ⟨sumFinset_nonneg F, sumFinset_le_one F⟩

lemma U0_isClosed : IsClosed U0 := by
  rw [← isSeqClosed_iff_isClosed]
  intro u L hu hL
  choose F hFv hFeq using hu
  have hstab : ∀ M : ℕ, ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, ∀ n ≤ M, (n ∈ F j ↔ n ∈ F k) := by
    intro M
    have hpos : 0 < termVal M / 4 := by linarith [termVal_pos M]
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨N, hN⟩ := hL (termVal M / 4) hpos
    refine ⟨N, fun j hj k hk n hn => ?_⟩
    have hj' := hN j hj
    have hk' := hN k hk
    rw [Real.dist_eq, hFeq j] at hj'
    rw [Real.dist_eq, hFeq k] at hk'
    have hjk : |sumFinset (F j) - sumFinset (F k)| < termVal M / 2 := by
      have := abs_sub_le (sumFinset (F j)) L (sumFinset (F k))
      rw [abs_sub_comm L (sumFinset (F k))] at this
      linarith
    exact eq_on_le_of_dist_lt hjk n hn
  let S : Set ℕ := {n : ℕ | ∃ N : ℕ, ∀ j ≥ N, n ∈ F j}
  have hstep : ∀ A : Finset ℕ, (A : Set ℕ) ⊆ S → ∃ N : ℕ, ∀ t ∈ A, ∀ j ≥ N, t ∈ F j := by
    intro A hAS
    induction A using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert a B _ ih =>
      have ha : a ∈ S := hAS (Finset.mem_coe.mpr (Finset.mem_insert_self a B))
      have hB : (B : Set ℕ) ⊆ S := fun x hx =>
        hAS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
      obtain ⟨Na, hNa⟩ := ha
      obtain ⟨NB, hNB⟩ := ih hB
      refine ⟨max Na NB, fun t ht j hj => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htB
      · exact hNa j (le_trans (le_max_left _ _) hj)
      · exact hNB t htB j (le_trans (le_max_right _ _) hj)
  by_cases hS : S.Nonempty
  · classical
    let m0 := Nat.find hS
    have hm0 : m0 ∈ S := Nat.find_spec hS
    obtain ⟨N0, hN0⟩ := hm0
    have hfin : S.Finite := by
      by_contra hinf
      obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (m0 + 2)
      obtain ⟨N1, hN1⟩ := hstep T hTS
      let N := max N0 N1
      have hm0F : m0 ∈ F N := hN0 N (le_max_left _ _)
      have hTF : T ⊆ F N := fun t ht => hN1 t ht N (le_max_right _ _)
      have hle : T.card ≤ (F N).card := Finset.card_le_card hTF
      have hval := hFv N m0 hm0F
      omega
    let Fstar : Finset ℕ := hfin.toFinset
    have hFstar_mem : ∀ n, n ∈ Fstar ↔ n ∈ S := fun n => Set.Finite.mem_toFinset hfin
    have hFstar_valid : ValidFinset Fstar := by
      intro m hm
      have hmS : m ∈ S := (hFstar_mem m).mp hm
      obtain ⟨Nm, hNm⟩ := hmS
      obtain ⟨NA, hNA⟩ := hstep Fstar (fun x hx => (hFstar_mem x).mp hx)
      let N := max Nm NA
      have hsub : Fstar ⊆ F N := fun t ht => hNA t ht N (le_max_right _ _)
      have hmFN : m ∈ F N := hNm N (le_max_left _ _)
      exact le_trans (Finset.card_le_card hsub) (hFv N m hmFN)
    have hconv : Filter.Tendsto u Filter.atTop (nhds (sumFinset Fstar)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_termVal_lt hε
      let M' := max M (Fstar.sup id)
      obtain ⟨N, hN⟩ := hstab M'
      refine ⟨N, fun j hj => ?_⟩
      rw [Real.dist_eq, hFeq j]
      have hagree : ∀ n ≤ M', (n ∈ F j ↔ n ∈ Fstar) := by
        intro n hn
        rw [hFstar_mem]
        constructor
        · intro hnj
          exact ⟨N, fun k hk => (hN j hj k hk n hn).mp hnj⟩
        · rintro ⟨N1, hN1⟩
          have hk := hN1 (max N N1) (le_max_right _ _)
          exact (hN j hj (max N N1) (le_max_left _ _) n hn).mpr hk
      have hsub : Fstar ⊆ F j := fun n hn => by
        have hle : n ≤ M' := le_trans (Finset.le_sup (f := id) hn) (le_max_right _ _)
        exact (hagree n hle).mpr hn
      have hdiff : sumFinset (F j) - sumFinset Fstar = ∑ n ∈ F j \ Fstar, termVal n := by
        unfold sumFinset
        rw [← Finset.sum_sdiff hsub]
        ring
      have hgt : ∀ n ∈ F j \ Fstar, M' < n := by
        intro n hn
        rw [Finset.mem_sdiff] at hn
        by_contra hle
        exact hn.2 ((hagree n (not_lt.mp hle)).mp hn.1)
      have htail := sum_tail_lt M' (F j \ Fstar) hgt
      have hnonneg : 0 ≤ ∑ n ∈ F j \ Fstar, termVal n :=
        Finset.sum_nonneg fun n _ => (termVal_pos n).le
      have htm : termVal M' ≤ termVal M := by
        unfold termVal
        exact inv_anti₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) (expSeq_strictMono.monotone (le_max_left _ _)))
      rw [hdiff, abs_of_nonneg hnonneg]
      linarith [termVal_pos M']
    have hEq : L = sumFinset Fstar := tendsto_nhds_unique hL hconv
    exact ⟨Fstar, hFstar_valid, hEq⟩
  · have hSempty : ∀ n, n ∉ S := fun n hn => hS ⟨n, hn⟩
    have hconv : Filter.Tendsto u Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_termVal_lt hε
      obtain ⟨N, hN⟩ := hstab M
      refine ⟨N, fun j hj => ?_⟩
      rw [Real.dist_eq, hFeq j, sub_zero, abs_of_nonneg (sumFinset_nonneg _)]
      have hgt : ∀ n ∈ F j, M < n := by
        intro n hn
        by_contra hle
        apply hSempty n
        exact ⟨N, fun k hk => (hN j hj k hk n (not_lt.mp hle)).mp hn⟩
      have htail := sum_tail_lt M (F j) hgt
      have htm := termVal_pos M
      unfold sumFinset
      linarith
    have hEq : L = 0 := tendsto_nhds_unique hL hconv
    rw [hEq]
    exact zero_mem_U0

lemma U0_isCompact : IsCompact U0 :=
  isCompact_Icc.of_isClosed_subset U0_isClosed U0_subset_Icc

/-! ### Cantor-Bendixson rank of `U0` and failure of d-minimality -/

def cbDeriv (S : Set ℝ) : Set ℝ :=
  {x ∈ S | x ∈ closure (S \ {x})}

def cbIter : ℕ → Set ℝ → Set ℝ
  | 0, S => S
  | k + 1, S => cbDeriv (cbIter k S)

lemma cbDeriv_mono {S T : Set ℝ} (h : S ⊆ T) : cbDeriv S ⊆ cbDeriv T := by
  intro x ⟨hxS, hxcl⟩
  exact ⟨h hxS, closure_mono (Set.sdiff_subset_sdiff_left h) hxcl⟩

lemma cbIter_mono (k : ℕ) {S T : Set ℝ} (h : S ⊆ T) : cbIter k S ⊆ cbIter k T := by
  induction k with
  | zero => exact h
  | succ k ih => exact cbDeriv_mono ih

lemma cbIter_subset (k : ℕ) (S : Set ℝ) : cbIter k S ⊆ S := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih => exact fun x hx => ih hx.1

lemma cbDeriv_inter_open {S V : Set ℝ} (hV : IsOpen V) :
    cbDeriv (S ∩ V) = cbDeriv S ∩ V := by
  ext x
  simp only [cbDeriv, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hxS, hxV⟩, hxcl⟩
    have hsub : (S ∩ V) \ {x} ⊆ S \ {x} := fun y hy => ⟨hy.1.1, hy.2⟩
    exact ⟨⟨hxS, closure_mono hsub hxcl⟩, hxV⟩
  · rintro ⟨⟨hxS, hxcl⟩, hxV⟩
    refine ⟨⟨hxS, hxV⟩, ?_⟩
    rw [Metric.mem_closure_iff] at hxcl ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV x hxV
    obtain ⟨y, ⟨hyS, hyne⟩, hyd⟩ := hxcl (min ε δ) (lt_min hε hδ)
    refine ⟨y, ⟨⟨hyS, hball ?_⟩, hyne⟩, lt_of_lt_of_le hyd (min_le_left _ _)⟩
    rw [Metric.mem_ball, dist_comm]
    exact lt_of_lt_of_le hyd (min_le_right _ _)

lemma cbIter_inter_open (k : ℕ) {S V : Set ℝ} (hV : IsOpen V) :
    cbIter k (S ∩ V) = cbIter k S ∩ V := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cbIter, ih, cbDeriv_inter_open hV]

/-- A union of `k` discrete sets in `ℝ` has empty `k`-th CB derivative. -/
lemma cbIter_union_discrete_empty :
    ∀ (k : ℕ) (S : Fin k → Set ℝ),
      (∀ i, IsDiscreteIn (inferInstance : TopologicalSpace ℝ) (S i)) →
      cbIter k (⋃ i, S i) = ∅
  | 0, _, _ => by simp [cbIter]
  | k + 1, S, hS => by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have hxU : x ∈ ⋃ i, S i := cbIter_subset (k + 1) _ hx
    obtain ⟨i0, hxi0⟩ := Set.mem_iUnion.mp hxU
    obtain ⟨V, hVopen, hVeq⟩ := hS i0 x hxi0
    have hVopenR : IsOpen V := hVopen
    have hVopen' : IsOpen (V \ {x}) := hVopenR.sdiff isClosed_singleton
    have hxcl : x ∈ closure (cbIter k (⋃ i, S i) \ {x}) := hx.2
    rw [Metric.mem_closure_iff] at hxcl
    have hxV : x ∈ V := by
      have : x ∈ V ∩ S i0 := by rw [hVeq]; exact rfl
      exact this.1
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hVopenR x hxV
    obtain ⟨y, ⟨hyk, hyne⟩, hyd⟩ := hxcl δ hδ
    have hyV : y ∈ V \ {x} := by
      refine ⟨hball ?_, hyne⟩
      rw [Metric.mem_ball, dist_comm]; exact hyd
    have hy_in : y ∈ cbIter k ((⋃ i, S i) ∩ (V \ {x})) := by
      rw [cbIter_inter_open k hVopen']
      exact ⟨hyk, hyV⟩
    have hsub : (⋃ i, S i) ∩ (V \ {x}) ⊆ ⋃ j : Fin k, S (i0.succAbove j) := by
      rintro z ⟨hzU, hzV, hzne⟩
      obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzU
      have hi : i ≠ i0 := by
        intro hEq
        subst hEq
        have : z ∈ V ∩ S i := ⟨hzV, hzi⟩
        rw [hVeq] at this
        exact hzne this
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact Set.mem_iUnion.mpr ⟨j, hzi⟩
    have hempty := cbIter_union_discrete_empty k (fun j => S (i0.succAbove j))
      (fun j => hS (i0.succAbove j))
    have hy_emp := cbIter_mono k hsub hy_in
    rw [hempty] at hy_emp
    exact hy_emp

/-- Exact CB membership characterization for nonempty valid finite sets in `U0`. -/
lemma mem_cbIter_U0_iff (r : ℕ) :
    ∀ F : Finset ℕ, ValidFinset F → ∀ hF : F.Nonempty,
      (sumFinset F ∈ cbIter r U0 ↔ r ≤ F.min' hF + 1 - F.card) := by
  induction r with
  | zero =>
    intro F hFv _
    simp only [cbIter, Nat.zero_le, iff_true]
    exact ⟨F, hFv, rfl⟩
  | succ r ih =>
    intro F hFv hF
    constructor
    · intro hx
      have hxcl : sumFinset F ∈ closure (cbIter r U0 \ {sumFinset F}) := hx.2
      let M := F.sup id
      rw [Metric.mem_closure_iff] at hxcl
      obtain ⟨y, ⟨hy_cb, hyne⟩, hyd⟩ := hxcl (termVal M / 2) (by linarith [termVal_pos M])
      have hyU : y ∈ U0 := cbIter_subset r U0 hy_cb
      obtain ⟨G, hGv, rfl⟩ := hyU
      rw [Real.dist_eq] at hyd
      have hagree := eq_on_le_of_dist_lt hyd
      have hFsubG : F ⊆ G := fun n hn =>
        (hagree n (Finset.le_sup (f := id) hn)).mp hn
      have hFGne : F ≠ G := fun hEq => hyne (by rw [hEq]; rfl)
      have hGne : G.Nonempty := hF.mono hFsubG
      have hmin : G.min' hGne = F.min' hF := by
        apply le_antisymm
        · exact Finset.min'_le G _ (hFsubG (Finset.min'_mem F hF))
        · have hle : G.min' hGne ≤ F.min' hF :=
            Finset.min'_le G _ (hFsubG (Finset.min'_mem F hF))
          have hleM : G.min' hGne ≤ M :=
            le_trans hle (Finset.le_sup (f := id) (Finset.min'_mem F hF))
          have hinF : G.min' hGne ∈ F :=
            (hagree _ hleM).mpr (Finset.min'_mem G hGne)
          exact Finset.min'_le F _ hinF
      have hcard_lt : F.card < G.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hFsubG, hFGne⟩)
      have hrG := (ih G hGv hGne).mp hy_cb
      have hGv_min := hGv (G.min' hGne) (Finset.min'_mem G hGne)
      omega
    · intro hr
      have hF_in_r : sumFinset F ∈ cbIter r U0 := (ih F hFv hF).mpr (by omega)
      refine ⟨hF_in_r, ?_⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_termVal_lt hε
      let N := max (F.sup id + 1) K
      have hNF_gt : F.sup id < N := by omega
      have htermN : termVal N < ε := by
        have hle : termVal N ≤ termVal K := by
          unfold termVal
          exact inv_anti₀ (by positivity)
            (pow_le_pow_right₀ (by norm_num) (expSeq_strictMono.monotone (le_max_right _ _)))
        exact lt_of_le_of_lt hle hK
      let G := insert N F
      have hNF : N ∉ F := fun h => by
        have hle : N ≤ F.sup id := Finset.le_sup (f := id) h
        omega
      have hGcard : G.card = F.card + 1 := Finset.card_insert_of_notMem hNF
      have hGne : G.Nonempty := ⟨N, Finset.mem_insert_self _ _⟩
      have hGmin : G.min' hGne = F.min' hF := by
        apply le_antisymm
        · exact Finset.min'_le G _ (Finset.mem_insert_of_mem (Finset.min'_mem F hF))
        · rw [Finset.le_min'_iff]
          intro m hm
          rcases Finset.mem_insert.mp hm with rfl | hmF
          · have h1 : F.min' hF ≤ F.sup id := Finset.le_sup (f := id) (Finset.min'_mem F hF)
            omega
          · exact Finset.min'_le F m hmF
      have hGv : ValidFinset G := by
        intro m hm
        have hmin_le : F.min' hF ≤ m := hGmin ▸ Finset.min'_le G m hm
        omega
      have hG_in : sumFinset G ∈ cbIter r U0 := (ih G hGv hGne).mpr (by omega)
      have hGsum : sumFinset G = sumFinset F + termVal N := by
        simp [sumFinset, G, Finset.sum_insert hNF, add_comm]
      refine ⟨sumFinset G, ⟨hG_in, ?_⟩, ?_⟩
      · intro hEq
        have hpos := termVal_pos N
        have hEq' : sumFinset F + termVal N = sumFinset F := by
          simpa [hGsum] using Set.mem_singleton_iff.mp hEq
        linarith
      · rw [Real.dist_eq, hGsum]
        have : sumFinset F - (sumFinset F + termVal N) = -termVal N := by ring
        rw [this, abs_neg, abs_of_pos (termVal_pos N)]
        exact htermN

/-- `defLt` on `(ℝ, structRU U)` coincides with `<`. -/
lemma defLt_real_iff (U : Set ℝ) (a b : ℝ) :
    @defLt ℝ (structRU U) a b ↔ a < b := by
  change (∃ z : ℝ, (∃ w : ℝ, w + z ≠ w) ∧ a + z * z = b) ↔ a < b
  constructor
  · rintro ⟨z, ⟨w, hw⟩, hEq⟩
    have hz : z ≠ 0 := by
      intro hz0; apply hw; rw [hz0, add_zero]
    have hpos : 0 < z * z := mul_self_pos.mpr hz
    linarith
  · intro hab
    refine ⟨Real.sqrt (b - a), ⟨0, ?_⟩, ?_⟩
    · have hpos : 0 < Real.sqrt (b - a) := Real.sqrt_pos.mpr (by linarith)
      linarith
    · rw [Real.mul_self_sqrt (by linarith)]
      ring

/-- `orderTopologyRU ℝ` (for `structRU U`) equals the standard Euclidean topology on `ℝ`. -/
lemma orderTopologyRU_real_eq (U : Set ℝ) :
    @orderTopologyRU ℝ (structRU U) = (inferInstance : TopologicalSpace ℝ) := by
  have h1 : @orderTopologyRU ℝ (structRU U) =
      TopologicalSpace.generateFrom
        ({s : Set ℝ | ∃ a : ℝ, s = Set.Ioi a} ∪ {s : Set ℝ | ∃ b : ℝ, s = Set.Iio b}) := by
    unfold orderTopologyRU
    congr 1
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq, defLt_real_iff]
    rfl
  rw [h1]
  have h2 : {s : Set ℝ | ∃ a : ℝ, s = Set.Ioi a} ∪ {s : Set ℝ | ∃ b : ℝ, s = Set.Iio b} =
      {s : Set ℝ | ∃ a : ℝ, s = Set.Ioi a ∨ s = Set.Iio a} := by
    ext s
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact ⟨a, Or.inl rfl⟩
      · exact ⟨b, Or.inr rfl⟩
    · rintro ⟨a, rfl | rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
  rw [h2]
  exact OrderTopology.topology_eq_generate_intervals.symm

/-- `U0` is `∅`-definable in `R_{U0}`. -/
lemma U0_empty_definable :
    @Set.Definable₁ ℝ ∅ langRU (structRU U0) U0 := by
  let _ : langRU.Structure ℝ := structRU U0
  rw [Set.Definable₁, Set.empty_definable_iff]
  let φ : langRU.Formula (Fin 1) := BoundedFormula.rel URel.memU ![Term.var (Sum.inl (0 : Fin 1))]
  refine ⟨φ, ?_⟩
  ext x
  change x 0 ∈ U0 ↔ φ.Realize x
  change x 0 ∈ U0 ↔ x 0 ∈ U0
  rfl

/-- `R_{U0}` is NOT d-minimal. -/
lemma not_isDMinimal_U0 : ¬ IsDMinimal U0 := by
  intro hdm
  let _ : langRU.Structure ℝ := structRU U0
  have hU_def : @Set.Definable₁ ℝ Set.univ langRU (structRU U0) U0 :=
    Set.Definable.mono U0_empty_definable (Set.empty_subset _)
  have hrefl : @FirstOrder.Language.ElementarilyEquivalent langRU ℝ ℝ
      (structRU U0) (structRU U0) := rfl
  obtain ⟨O, k, S, hO, hS, hEq⟩ := hdm ℝ hrefl U0 hU_def
  rw [orderTopologyRU_real_eq U0] at hO hS
  have hOempty : O = ∅ := by
    by_contra hne
    obtain ⟨x, hxO⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO x hxO
    have hsub : Set.Ioo (x - δ) (x + δ) ⊆ U0 := by
      intro y hy
      rw [hEq]
      left
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hunc : ¬ (Set.Ioo (x - δ) (x + δ)).Countable := by
      intro hc
      have hcard : Cardinal.mk (Set.Ioo (x - δ) (x + δ)) ≤ Cardinal.aleph0 :=
        Cardinal.mk_le_aleph0_iff.mpr hc
      rw [Cardinal.mk_Ioo_real (by linarith : x - δ < x + δ)] at hcard
      exact not_lt_of_ge hcard Cardinal.aleph0_lt_continuum
    exact hunc (U0_countable.mono hsub)
  rw [hOempty, Set.empty_union] at hEq
  have hcb_empty : cbIter k U0 = ∅ := by
    rw [hEq]
    exact cbIter_union_discrete_empty k S hS
  have hmem : sumFinset {k} ∈ cbIter k U0 := by
    refine (mem_cbIter_U0_iff k {k} (fun m hm => by simp at hm; subst hm; simp)
      (Finset.singleton_nonempty k)).mpr ?_
    simp
  rw [hcb_empty] at hmem
  exact hmem

/-! ### Definability helpers in `langR` and `langRU` -/

/-- Canonical language embedding `langR →ᴸ langRU`. -/
def lhomRToRU : langR →ᴸ langRU where
  onFunction _ f := f
  onRelation _ r := Empty.elim r

lemma lhomRToRU_isExpansion (U : Set ℝ) :
    @LHom.IsExpansionOn langR langRU lhomRToRU ℝ structR (structRU U) := by
  let _ : langR.Structure ℝ := structR
  let _ : langRU.Structure ℝ := structRU U
  constructor
  · intro n f x; cases f <;> rfl
  · intro n r; exact Empty.elim r

/-- Term for `t₁ + t₂` in `langR`. -/
def tAddR {α : Type*} (t₁ t₂ : langR.Term α) : langR.Term α :=
  Term.func RealFunc.add ![t₁, t₂]

/-- Term for `t₁ * t₂` in `langR`. -/
def tMulR {α : Type*} (t₁ t₂ : langR.Term α) : langR.Term α :=
  Term.func RealFunc.mul ![t₁, t₂]

lemma realize_tAddR {α : Type*} (v : α → ℝ) (t₁ t₂ : langR.Term α) :
    @Term.realize langR ℝ structR _ v (tAddR t₁ t₂) =
      @Term.realize langR ℝ structR _ v t₁ + @Term.realize langR ℝ structR _ v t₂ := rfl

lemma realize_tMulR {α : Type*} (v : α → ℝ) (t₁ t₂ : langR.Term α) :
    @Term.realize langR ℝ structR _ v (tMulR t₁ t₂) =
      @Term.realize langR ℝ structR _ v t₁ * @Term.realize langR ℝ structR _ v t₂ := rfl

lemma realize_liftAt_snoc {α : Type*} {l : ℕ} (t : langR.Term (α ⊕ Fin l))
    (v : α → ℝ) (xs : Fin l → ℝ) (a : ℝ) :
    @Term.realize langR ℝ structR _ (Sum.elim v (Fin.snoc xs a)) (t.liftAt 1 l) =
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t := by
  let _ : langR.Structure ℝ := structR
  unfold Term.liftAt
  rw [Term.realize_relabel]
  congr 1
  ext x
  rcases x with i | j
  · rfl
  · simp [Fin.snoc]

/-- Formula `t = 0` in `langR`: `t + t = t`. -/
def fIsZeroR {α : Type*} {l : ℕ} (t : langR.Term (α ⊕ Fin l)) : langR.BoundedFormula α l :=
  (tAddR t t).bdEqual t

/-- Formula `t = 1` in `langR`: `t ≠ 0 ∧ t * t = t`. -/
def fIsOneR {α : Type*} {l : ℕ} (t : langR.Term (α ⊕ Fin l)) : langR.BoundedFormula α l :=
  (fIsZeroR t).not ⊓ (tMulR t t).bdEqual t

/-- Formula `t₁ < t₂` in `langR`: `∃ z, z ≠ 0 ∧ t₁ + z * z = t₂`. -/
def fLtR {α : Type*} {l : ℕ} (t₁ t₂ : langR.Term (α ⊕ Fin l)) : langR.BoundedFormula α l :=
  let t₁' := t₁.liftAt 1 l
  let t₂' := t₂.liftAt 1 l
  let z : langR.Term (α ⊕ Fin (l + 1)) := Term.var (Sum.inr (Fin.last l))
  ((fIsZeroR z).not ⊓ (tAddR t₁' (tMulR z z)).bdEqual t₂').ex

lemma realize_fIsZeroR {α : Type*} {l : ℕ} (t : langR.Term (α ⊕ Fin l))
    (v : α → ℝ) (xs : Fin l → ℝ) :
    @BoundedFormula.Realize langR ℝ structR α l (fIsZeroR t) v xs ↔
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t = 0 := by
  let _ : langR.Structure ℝ := structR
  unfold fIsZeroR
  rw [BoundedFormula.realize_bdEqual, realize_tAddR]
  constructor <;> intro h <;> linarith

lemma realize_fIsOneR {α : Type*} {l : ℕ} (t : langR.Term (α ⊕ Fin l))
    (v : α → ℝ) (xs : Fin l → ℝ) :
    @BoundedFormula.Realize langR ℝ structR α l (fIsOneR t) v xs ↔
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t = 1 := by
  let _ : langR.Structure ℝ := structR
  unfold fIsOneR
  rw [BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_fIsZeroR,
    BoundedFormula.realize_bdEqual, realize_tMulR]
  constructor
  · rintro ⟨hne, hmul⟩
    exact mul_left_cancel₀ hne (by linarith)
  · intro h; rw [h]; exact ⟨one_ne_zero, one_mul 1⟩

lemma realize_fLtR {α : Type*} {l : ℕ} (t₁ t₂ : langR.Term (α ⊕ Fin l))
    (v : α → ℝ) (xs : Fin l → ℝ) :
    @BoundedFormula.Realize langR ℝ structR α l (fLtR t₁ t₂) v xs ↔
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t₁ <
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t₂ := by
  let _ : langR.Structure ℝ := structR
  unfold fLtR
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_fIsZeroR, BoundedFormula.realize_bdEqual,
    realize_tAddR, realize_tMulR, realize_liftAt_snoc, Term.realize, Sum.elim_inr, Fin.snoc_last]
  constructor
  · rintro ⟨z, hz, hEq⟩
    have : 0 < z * z := mul_self_pos.mpr hz
    linarith
  · intro hlt
    refine ⟨Real.sqrt (t₂.realize (Sum.elim v xs) - t₁.realize (Sum.elim v xs)), ?_, ?_⟩
    · exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    · rw [Real.mul_self_sqrt (by linarith)]; ring

/-- `langR` term for `k * z` (`k : ℕ`). -/
def natMulTermR {α : Type*} (z0 z : langR.Term α) : ℕ → langR.Term α
  | 0 => z0
  | 1 => z
  | k + 2 => tAddR (natMulTermR z0 z (k + 1)) z

lemma realize_natMulTermR {α : Type*} (z0 z : langR.Term α) (v : α → ℝ)
    (hz0 : @Term.realize langR ℝ structR _ v z0 = 0) :
    ∀ k : ℕ, @Term.realize langR ℝ structR _ v (natMulTermR z0 z k) =
      (k : ℝ) * @Term.realize langR ℝ structR _ v z
  | 0 => by simp [natMulTermR, hz0]
  | 1 => by simp [natMulTermR]
  | k + 2 => by
    unfold natMulTermR
    rw [realize_tAddR, realize_natMulTermR z0 z v hz0 (k + 1)]
    push_cast; ring

/-- Formula in `langR` asserting `t = (q : ℝ)` for any rational `q : ℚ`. -/
def fEqRatR {α : Type*} {l : ℕ} (q : ℚ) (t : langR.Term (α ⊕ Fin l)) :
    langR.BoundedFormula α l :=
  let t' := (t.liftAt 1 l).liftAt 1 (l + 1)
  let z0 : langR.Term (α ⊕ Fin (l + 2)) := Term.var (Sum.inr ⟨l, by omega⟩)
  let z1 : langR.Term (α ⊕ Fin (l + 2)) := Term.var (Sum.inr (Fin.last (l + 1)))
  let numTerm := natMulTermR z0 z1 q.num.natAbs
  let denTerm := natMulTermR z0 z1 q.den
  let eqBody :=
    if 0 ≤ q.num then (tMulR t' denTerm).bdEqual numTerm
    else fIsZeroR (tAddR (tMulR t' denTerm) numTerm)
  (((fIsZeroR z0 ⊓ fIsOneR z1) ⊓ eqBody).ex).ex

lemma realize_fEqRatR {α : Type*} {l : ℕ} (q : ℚ) (t : langR.Term (α ⊕ Fin l))
    (v : α → ℝ) (xs : Fin l → ℝ) :
    @BoundedFormula.Realize langR ℝ structR α l (fEqRatR q t) v xs ↔
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t = (q : ℝ) := by
  let _ : langR.Structure ℝ := structR
  have hlift2 : ∀ a b : ℝ,
      @Term.realize langR ℝ structR _ (Sum.elim v (Fin.snoc (Fin.snoc xs a) b))
        ((t.liftAt 1 l).liftAt 1 (l + 1)) =
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t := by
    intro a b
    rw [realize_liftAt_snoc, realize_liftAt_snoc]
  have hz0_val : ∀ a b : ℝ,
      @Term.realize langR ℝ structR _ (Sum.elim v (Fin.snoc (Fin.snoc xs a) b))
        (Term.var (Sum.inr ⟨l, by omega⟩)) = a := by
    intro a b
    simp [Term.realize, Fin.snoc]
  have hz1_val : ∀ a b : ℝ,
      @Term.realize langR ℝ structR _ (Sum.elim v (Fin.snoc (Fin.snoc xs a) b))
        (Term.var (Sum.inr (Fin.last (l + 1)))) = b := by
    intro a b
    simp [Term.realize]
  unfold fEqRatR
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsZeroR, realize_fIsOneR, hz0_val, hz1_val]
  have hqcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have hden_pos : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  constructor
  · rintro ⟨a, b, ⟨rfl, rfl⟩, hbody⟩
    split_ifs at hbody with hq
    · rw [BoundedFormula.realize_bdEqual, realize_tMulR, hlift2,
          realize_natMulTermR _ _ _ (hz0_val 0 1),
          realize_natMulTermR _ _ _ (hz0_val 0 1), hz1_val, mul_one, mul_one] at hbody
      have hnum : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hq]
      rw [hqcast, eq_div_iff hden_pos, ← hnum]
      exact hbody
    · rw [realize_fIsZeroR, realize_tAddR, realize_tMulR, hlift2,
          realize_natMulTermR _ _ _ (hz0_val 0 1),
          realize_natMulTermR _ _ _ (hz0_val 0 1), hz1_val, mul_one, mul_one] at hbody
      have hnum : (q.num.natAbs : ℝ) = -(q.num : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hq), Int.cast_neg]
      rw [hqcast, eq_div_iff hden_pos]
      linarith
  · intro ht
    refine ⟨0, 1, ⟨rfl, rfl⟩, ?_⟩
    split_ifs with hq
    · rw [BoundedFormula.realize_bdEqual, realize_tMulR, hlift2,
          realize_natMulTermR _ _ _ (hz0_val 0 1),
          realize_natMulTermR _ _ _ (hz0_val 0 1), hz1_val, mul_one, mul_one,
          ht, hqcast, div_mul_cancel₀ _ hden_pos]
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hq]
    · rw [realize_fIsZeroR, realize_tAddR, realize_tMulR, hlift2,
          realize_natMulTermR _ _ _ (hz0_val 0 1),
          realize_natMulTermR _ _ _ (hz0_val 0 1), hz1_val, mul_one, mul_one,
          ht, hqcast, div_mul_cancel₀ _ hden_pos]
      have hnum : (q.num.natAbs : ℝ) = -(q.num : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_not_ge hq), Int.cast_neg]
      linarith

/-- Every open rational interval `(p, q)` is `∅`-definable in `R`. -/
lemma Ioo_rat_definable_R (p q : ℚ) :
    @Set.Definable₁ ℝ ∅ langR structR (Set.Ioo (p : ℝ) (q : ℝ)) := by
  let _ : langR.Structure ℝ := structR
  rw [Set.Definable₁, Set.empty_definable_iff]
  let x : langR.Term (Fin 1 ⊕ Fin 2) := Term.var (Sum.inl 0)
  let vp : langR.Term (Fin 1 ⊕ Fin 2) := Term.var (Sum.inr ⟨0, by omega⟩)
  let vq : langR.Term (Fin 1 ⊕ Fin 2) := Term.var (Sum.inr (Fin.last 1))
  let φ : langR.Formula (Fin 1) :=
    (((fEqRatR p vp ⊓ fEqRatR q vq) ⊓ (fLtR vp x ⊓ fLtR x vq)).ex).ex
  refine ⟨φ, ?_⟩
  ext v
  change v 0 ∈ Set.Ioo (p : ℝ) (q : ℝ) ↔ φ.Realize v
  simp only [φ, x, vp, vq, Set.mem_Ioo, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_fEqRatR, realize_fLtR, Term.realize,
    Sum.elim_inl, Sum.elim_inr, Fin.snoc_last]
  have h0 : (⟨0, by omega⟩ : Fin 2) = Fin.castSucc (0 : Fin 1) := rfl
  simp only [h0, Fin.snoc_castSucc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨p, q, ⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨a, b, ⟨rfl, rfl⟩, h1, h2⟩
    exact ⟨h1, h2⟩

/-- Every open rational interval `(p, q)` is `∅`-definable in `R_U`. -/
lemma Ioo_rat_definable_RU (U : Set ℝ) (p q : ℚ) :
    @Set.Definable₁ ℝ ∅ langRU (structRU U) (Set.Ioo (p : ℝ) (q : ℝ)) := by
  let _ : langR.Structure ℝ := structR
  let _ : langRU.Structure ℝ := structRU U
  have := lhomRToRU_isExpansion U
  exact (Ioo_rat_definable_R p q).map_expansion lhomRToRU

/-- `{0}` is `∅`-definable in `R_U`. -/
lemma singleton_zero_definable_RU (U : Set ℝ) :
    @Set.Definable₁ ℝ ∅ langRU (structRU U) ({0} : Set ℝ) := by
  let _ : langR.Structure ℝ := structR
  let _ : langRU.Structure ℝ := structRU U
  have := lhomRToRU_isExpansion U
  have hR : @Set.Definable₁ ℝ ∅ langR structR ({0} : Set ℝ) := by
    rw [Set.Definable₁, Set.empty_definable_iff]
    refine ⟨fIsZeroR (Term.var (Sum.inl 0)), ?_⟩
    ext v
    change v 0 ∈ ({0} : Set ℝ) ↔ (fIsZeroR (Term.var (Sum.inl 0))).Realize v ![]
    rw [realize_fIsZeroR]
    simp [Term.realize]
  exact hR.map_expansion lhomRToRU

/-- `{(a, b) | a < b}` is `∅`-definable in `R`. -/
lemma lt_empty_definable_R :
    @Set.Definable ℝ ∅ langR structR (Fin 2) {v : Fin 2 → ℝ | v 0 < v 1} := by
  let _ : langR.Structure ℝ := structR
  rw [Set.empty_definable_iff]
  refine ⟨fLtR (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)), ?_⟩
  ext v
  change v 0 < v 1 ↔ (fLtR (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1))).Realize v ![]
  rw [realize_fLtR]
  simp [Term.realize]

/-- If `S` is `∅`-definable in `R_U`, then `cbDeriv S` is `∅`-definable in `R_U`. -/
lemma cbDeriv_empty_definable_RU (U S : Set ℝ)
    (hS : @Set.Definable₁ ℝ ∅ langRU (structRU U) S) :
    @Set.Definable₁ ℝ ∅ langRU (structRU U) (cbDeriv S) := by
  let _ : langRU.Structure ℝ := structRU U
  let _ : langR.Structure ℝ := structR
  have := lhomRToRU_isExpansion U
  have hltRU : (∅ : Set ℝ).Definable langRU {v : Fin 2 → ℝ | v 0 < v 1} :=
    lt_empty_definable_R.map_expansion lhomRToRU
  have hne : (∅ : Set ℝ).Definable langRU {v : Fin 4 → ℝ | v 3 ≠ v 0} := by
    have heq : (∅ : Set ℝ).Definable langRU {v : Fin 4 → ℝ | v 3 = v 0} := by
      rw [Set.empty_definable_iff]
      refine ⟨(Term.var (3 : Fin 4)).equal (Term.var 0), ?_⟩
      ext v
      change v 3 = v 0 ↔ Formula.Realize ((Term.var (3 : Fin 4)).equal (Term.var 0)) v
      simp [Formula.Realize, Term.equal]
    exact heq.compl
  have hyS : (∅ : Set ℝ).Definable langRU {v : Fin 4 → ℝ | v 3 ∈ S} :=
    hS.preimage_comp (fun _ : Fin 1 => (3 : Fin 4))
  have hay : (∅ : Set ℝ).Definable langRU {v : Fin 4 → ℝ | v 1 < v 3} :=
    hltRU.preimage_comp (fun i : Fin 2 => if i = 0 then (1 : Fin 4) else 3)
  have hyb : (∅ : Set ℝ).Definable langRU {v : Fin 4 → ℝ | v 3 < v 2} :=
    hltRU.preimage_comp (fun i : Fin 2 => if i = 0 then (3 : Fin 4) else 2)
  have h4 : (∅ : Set ℝ).Definable langRU
      {v : Fin 4 → ℝ | v 3 ∈ S ∧ v 3 ≠ v 0 ∧ v 1 < v 3 ∧ v 3 < v 2} := by
    convert hyS.inter (hne.inter (hay.inter hyb)) using 1
    ext v; simp [Set.mem_inter_iff]
  have hex_y : (∅ : Set ℝ).Definable langRU
      {w : Fin 3 → ℝ | ∃ y : ℝ, y ∈ S ∧ y ≠ w 0 ∧ w 1 < y ∧ y < w 2} := by
    have himg := h4.image_comp (fun i : Fin 3 => i.castSucc)
    convert himg using 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.snoc (α := fun _ : Fin 4 => ℝ) w y, ?_, ?_⟩
      · exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩
      · ext i; simp [Fin.snoc]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v 3, by simpa using hv⟩
  have hax : (∅ : Set ℝ).Definable langRU {w : Fin 3 → ℝ | w 1 < w 0} :=
    hltRU.preimage_comp (fun i : Fin 2 => if i = 0 then (1 : Fin 3) else 0)
  have hxb : (∅ : Set ℝ).Definable langRU {w : Fin 3 → ℝ | w 0 < w 2} :=
    hltRU.preimage_comp (fun i : Fin 2 => if i = 0 then (0 : Fin 3) else 2)
  have h3 : (∅ : Set ℝ).Definable langRU
      {w : Fin 3 → ℝ | w 1 < w 0 ∧ w 0 < w 2 →
        ∃ y : ℝ, y ∈ S ∧ y ≠ w 0 ∧ w 1 < y ∧ y < w 2} := by
    convert (hax.inter hxb).compl.union hex_y using 1
    ext w; simp [imp_iff_not_or]
  have hall_ab : (∅ : Set ℝ).Definable langRU
      {x : Fin 1 → ℝ | ∀ a b : ℝ, a < x 0 ∧ x 0 < b →
        ∃ y : ℝ, y ∈ S ∧ y ≠ x 0 ∧ a < y ∧ y < b} := by
    have himg := h3.compl.image_comp (fun _ : Fin 1 => (0 : Fin 3))
    convert himg.compl using 1
    ext x
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and]
    constructor
    · intro h w hw hwx
      have hw0 : w 0 = x 0 := by
        have := congr_fun hwx 0; simpa using this
      apply hw
      rw [hw0]
      exact h (w 1) (w 2)
    · intro h a b hab
      by_contra hno
      apply h ![x 0, a, b]
      · intro h2; exact hno (h2 hab)
      · ext i; fin_cases i; rfl
  have hfinal := hS.inter hall_ab
  rw [Set.Definable₁]
  convert hfinal using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, cbDeriv, Metric.mem_closure_iff, Real.dist_eq]
  constructor
  · rintro ⟨hxS, hcl⟩
    refine ⟨hxS, fun a b ⟨hax', hxb'⟩ => ?_⟩
    let δ := min (x 0 - a) (b - x 0)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith)
    obtain ⟨y, ⟨hyS, hyne⟩, hyd⟩ := hcl δ hδ
    rw [abs_sub_comm, abs_lt] at hyd
    have h1 : x 0 - a ≥ δ := min_le_left _ _
    have h2 : b - x 0 ≥ δ := min_le_right _ _
    exact ⟨y, hyS, hyne, by linarith, by linarith⟩
  · rintro ⟨hxS, hall⟩
    refine ⟨hxS, fun ε hε => ?_⟩
    obtain ⟨y, hyS, hyne, h1, h2⟩ := hall (x 0 - ε) (x 0 + ε) ⟨by linarith, by linarith⟩
    refine ⟨y, ⟨hyS, hyne⟩, ?_⟩
    rw [abs_sub_comm, abs_lt]
    exact ⟨by linarith, by linarith⟩

lemma cbIter_empty_definable_RU (U : Set ℝ) (S : Set ℝ)
    (hS : @Set.Definable₁ ℝ ∅ langRU (structRU U) S) (r : ℕ) :
    @Set.Definable₁ ℝ ∅ langRU (structRU U) (cbIter r S) := by
  induction r with
  | zero => exact hS
  | succ r ih => exact cbDeriv_empty_definable_RU U _ ih

/-- Every single element `u ∈ U0` is `∅`-definable in `R_{U0}`! -/
lemma mem_U0_singleton_empty_definable {u : ℝ} (hu : u ∈ U0) :
    @Set.Definable₁ ℝ ∅ langRU (structRU U0) ({u} : Set ℝ) := by
  let _ : langRU.Structure ℝ := structRU U0
  obtain ⟨F, hFv, rfl⟩ := hu
  by_cases hF : F.Nonempty
  · let r := F.min' hF + 1 - F.card
    have hin : sumFinset F ∈ cbIter r U0 := (mem_cbIter_U0_iff r F hFv hF).mpr le_rfl
    have hnotin : sumFinset F ∉ cbIter (r + 1) U0 := by
      rw [mem_cbIter_U0_iff (r + 1) F hFv hF]; omega
    have hnotcl : sumFinset F ∉ closure (cbIter r U0 \ {sumFinset F}) := fun hcl =>
      hnotin ⟨hin, hcl⟩
    rw [Metric.mem_closure_iff] at hnotcl
    have hex : ∃ ε > 0, ∀ b ∈ cbIter r U0 \ {sumFinset F}, ε ≤ dist (sumFinset F) b := by
      by_contra hall
      apply hnotcl
      intro ε hε
      by_contra hno
      apply hall
      refine ⟨ε, hε, fun b hb => ?_⟩
      by_contra hlt
      exact hno ⟨b, hb, lt_of_not_ge hlt⟩
    obtain ⟨ε, hε, hno⟩ := hex
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show sumFinset F - ε < sumFinset F by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show sumFinset F < sumFinset F + ε by linarith)
    have hcb_def := cbIter_empty_definable_RU U0 U0 U0_empty_definable r
    have hIoo_def := Ioo_rat_definable_RU U0 p q
    have hinter := hcb_def.inter hIoo_def
    rw [Set.Definable₁]
    convert hinter using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioo]
    constructor
    · intro hv
      rw [hv]
      exact ⟨hin, hp2, hq1⟩
    · rintro ⟨hv_cb, hv_p, hv_q⟩
      by_contra hne
      have hd := hno (v 0) ⟨hv_cb, hne⟩
      rw [Real.dist_eq, abs_sub_comm] at hd
      have hlt : |v 0 - sumFinset F| < ε := by
        rw [abs_lt]
        exact ⟨by linarith, by linarith⟩
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    rw [sumFinset_empty]
    exact singleton_zero_definable_RU U0

end OMA_P463947


noncomputable section

namespace OMA_P463947_RCF

/-! ### Section 2: Cohen–Hörmander Quantifier Elimination for `(ℝ; +, ×, <)` -/

inductive Sign : Type
  | neg : Sign
  | zero : Sign
  | pos : Sign
  deriving DecidableEq

instance : Fintype Sign where
  elems := {.neg, .zero, .pos}
  complete s := by cases s <;> simp

def signOf (x : ℝ) : Sign :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

lemma signOf_eq_neg {x : ℝ} : signOf x = .neg ↔ x < 0 := by
  unfold signOf
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

lemma signOf_eq_zero {x : ℝ} : signOf x = .zero ↔ x = 0 := by
  unfold signOf
  split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

lemma signOf_eq_pos {x : ℝ} : signOf x = .pos ↔ 0 < x := by
  unfold signOf
  split_ifs with h1 h2
  · simp; linarith
  · simp [h2]
  · simp; exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)

lemma signOf_mul_pos {c x : ℝ} (hc : 0 < c) : signOf (c * x) = signOf x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signOf_eq_neg.mpr hx, signOf_eq_neg.mpr (mul_neg_of_pos_of_neg hc hx)]
  · simp [signOf_eq_zero.mpr rfl]
  · rw [signOf_eq_pos.mpr hx, signOf_eq_pos.mpr (mul_pos hc hx)]

def evalMv {n : ℕ} (v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℤ) : ℝ :=
  MvPolynomial.eval₂ (Int.castRingHom ℝ) v p

def evalMvHom {n : ℕ} (v : Fin n → ℝ) : MvPolynomial (Fin n) ℤ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v

def evalPoly {n : ℕ} (v : Fin n → ℝ)
    (p : Polynomial (MvPolynomial (Fin n) ℤ)) : Polynomial ℝ :=
  p.map (evalMvHom v)

inductive QFForm (n : ℕ) : Type
  | polyEq (p : MvPolynomial (Fin n) ℤ) : QFForm n
  | polyPos (p : MvPolynomial (Fin n) ℤ) : QFForm n
  | neg (φ : QFForm n) : QFForm n
  | and (φ ψ : QFForm n) : QFForm n

namespace QFForm

def eval {n : ℕ} (v : Fin n → ℝ) : QFForm n → Prop
  | polyEq p => evalMv v p = 0
  | polyPos p => 0 < evalMv v p
  | neg φ => ¬ eval v φ
  | and φ ψ => eval v φ ∧ eval v ψ

def top (n : ℕ) : QFForm n := polyEq 0
def bot (n : ℕ) : QFForm n := neg (top n)
def or {n : ℕ} (φ ψ : QFForm n) : QFForm n := neg (and (neg φ) (neg ψ))

lemma eval_top {n : ℕ} (v : Fin n → ℝ) : (top n).eval v := by
  simp [top, eval, evalMv]

lemma eval_bot {n : ℕ} (v : Fin n → ℝ) : ¬ (bot n).eval v := by
  simp [bot, eval, eval_top]

lemma eval_or {n : ℕ} (v : Fin n → ℝ) (φ ψ : QFForm n) :
    (or φ ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  simp [or, eval]; tauto

def andList {n : ℕ} : List (QFForm n) → QFForm n
  | [] => top n
  | φ :: rest => and φ (andList rest)

def orList {n : ℕ} : List (QFForm n) → QFForm n
  | [] => bot n
  | φ :: rest => or φ (orList rest)

lemma eval_andList {n : ℕ} (v : Fin n → ℝ) :
    ∀ L : List (QFForm n), (andList L).eval v ↔ ∀ φ ∈ L, φ.eval v
  | [] => by simp [andList, eval_top]
  | φ :: rest => by simp [andList, eval, eval_andList v rest]

lemma eval_orList {n : ℕ} (v : Fin n → ℝ) :
    ∀ L : List (QFForm n), (orList L).eval v ↔ ∃ φ ∈ L, φ.eval v
  | [] => by simp [orList, eval_bot]
  | φ :: rest => by simp [orList, eval_or, eval_orList v rest]

def hasSign {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : Sign → QFForm n
  | .neg => polyPos (-p)
  | .zero => polyEq p
  | .pos => polyPos p

lemma eval_hasSign {n : ℕ} (v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℤ) (s : Sign) :
    (hasSign p s).eval v ↔ signOf (evalMv v p) = s := by
  cases s
  · simp only [hasSign, eval, evalMv, MvPolynomial.eval₂_neg, signOf_eq_neg]
    constructor <;> intro h <;> linarith
  · simp [hasSign, eval, signOf_eq_zero]
  · simp [hasSign, eval, signOf_eq_pos]

def signVec {n : ℕ} (C : List (MvPolynomial (Fin n) ℤ)) (v : Fin n → ℝ) :
    Fin C.length → Sign :=
  fun i => signOf (evalMv v (C.get i))

lemma of_signVec_invariant {n : ℕ} (C : List (MvPolynomial (Fin n) ℤ))
    (P : (Fin n → ℝ) → Prop)
    (hinv : ∀ v₁ v₂, signVec C v₁ = signVec C v₂ → (P v₁ ↔ P v₂)) :
    ∃ ψ : QFForm n, ∀ v, ψ.eval v ↔ P v := by
  classical
  let allSigs : List (Fin C.length → Sign) :=
    (Finset.univ : Finset (Fin C.length → Sign)).toList
  let goodSigs := allSigs.filter fun σ => decide (∃ w : Fin n → ℝ, signVec C w = σ ∧ P w)
  let atomFor (σ : Fin C.length → Sign) : QFForm n :=
    andList ((List.finRange C.length).map fun i => hasSign (C.get i) (σ i))
  refine ⟨orList (goodSigs.map atomFor), fun v => ?_⟩
  rw [eval_orList]
  constructor
  · rintro ⟨ψ, hψ, hval⟩
    rw [List.mem_map] at hψ
    obtain ⟨σ, hσ, rfl⟩ := hψ
    rw [List.mem_filter, decide_eq_true_eq] at hσ
    obtain ⟨_, w, hw_sig, hwP⟩ := hσ
    rw [eval_andList] at hval
    have hv_sig : signVec C v = σ := by
      ext i
      have hi : hasSign (C.get i) (σ i) ∈
          (List.finRange C.length).map (fun j => hasSign (C.get j) (σ j)) :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      exact (eval_hasSign v (C.get i) (σ i)).mp (hval _ hi)
    exact (hinv w v (hw_sig.trans hv_sig.symm)).mp hwP
  · intro hPv
    let σ := signVec C v
    have hσ_mem : σ ∈ goodSigs := by
      rw [List.mem_filter]
      exact ⟨Finset.mem_toList.mpr (Finset.mem_univ σ), decide_eq_true ⟨v, rfl, hPv⟩⟩
    refine ⟨atomFor σ, List.mem_map.mpr ⟨σ, hσ_mem, rfl⟩, ?_⟩
    rw [eval_andList]
    intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨i, _, rfl⟩ := hφ
    exact (eval_hasSign v (C.get i) (σ i)).mpr rfl

/-- Collect all polynomial atoms occurring in a `QFForm`. -/
def atoms {n : ℕ} : QFForm n → List (MvPolynomial (Fin n) ℤ)
  | polyEq p => [p]
  | polyPos p => [p]
  | neg φ => φ.atoms
  | and φ ψ => φ.atoms ++ ψ.atoms

/-- If every atom in `φ` has the same sign at `v₁` and `v₂`, then `φ` has the same truth value. -/
lemma eval_congr_of_sign {n : ℕ} (φ : QFForm n) {v₁ v₂ : Fin n → ℝ}
    (hs : ∀ p ∈ φ.atoms, signOf (evalMv v₁ p) = signOf (evalMv v₂ p)) :
    φ.eval v₁ ↔ φ.eval v₂ := by
  induction φ with
  | polyEq p =>
    have h := hs p (by simp [atoms])
    simp only [eval, ← signOf_eq_zero, h]
  | polyPos p =>
    have h := hs p (by simp [atoms])
    simp only [eval, ← signOf_eq_pos, h]
  | neg φ ih =>
    simp only [eval, ih (fun p hp => hs p hp)]
  | and φ ψ ih1 ih2 =>
    simp only [eval, ih1 (fun p hp => hs p (List.mem_append_left _ hp)),
      ih2 (fun p hp => hs p (List.mem_append_right _ hp))]

end QFForm

/-! ### Truncation and sign-preserving pseudo-remainder -/

section PseudoRem

variable {R : Type*} [CommRing R]

def truncPoly (d : ℕ) (p : Polynomial R) : Polynomial R :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i

lemma coeff_truncPoly (d : ℕ) (p : Polynomial R) (k : ℕ) :
    (truncPoly d p).coeff k = if k ≤ d then p.coeff k else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ d
  · have hmem : k ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro b _ hbk; simp [Ne.symm hbk]
    · intro h; exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · simp [hk]
    · intro b hb
      rw [Finset.mem_range] at hb
      have : k ≠ b := by omega
      simp [this]

lemma natDegree_truncPoly_le (d : ℕ) (p : Polynomial R) :
    (truncPoly d p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_truncPoly]
  have : ¬ (k ≤ d) := by omega
  simp [this]

lemma map_truncPoly {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ) (p : Polynomial R) :
    (truncPoly d p).map f = truncPoly d (p.map f) := by
  ext k
  simp only [Polynomial.coeff_map, coeff_truncPoly]
  split_ifs <;> simp

lemma truncPoly_eq_self {p : Polynomial R} {d : ℕ} (hd : p.natDegree ≤ d) :
    truncPoly d p = p := by
  ext k
  rw [coeff_truncPoly]
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

def pseudoStep (dq : ℕ) (q : Polynomial R) (k : ℕ) (p : Polynomial R) : Polynomial R :=
  Polynomial.C (q.coeff dq ^ 2) * p -
    Polynomial.C (q.coeff dq * p.coeff k) * Polynomial.X ^ (k - dq) * q

lemma natDegree_pseudoStep_le {dq k : ℕ} {q p : Polynomial R}
    (hq : q.natDegree ≤ dq) (hk : dq ≤ k) (hp : p.natDegree ≤ k) :
    (pseudoStep dq q k p).natDegree ≤ k - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  unfold pseudoStep
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  by_cases hmk : m = k
  · subst hmk
    have hge : m - dq ≤ m := Nat.sub_le m dq
    simp only [hge, ↓reduceIte]
    have hsub : m - (m - dq) = dq := by omega
    rw [hsub]
    ring
  · have hmgt : k < m := by omega
    have hp0 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hmgt)
    have hge : k - dq ≤ m := by omega
    have hsub_gt : dq < m - (k - dq) := by omega
    have hq0 : q.coeff (m - (k - dq)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hsub_gt)
    simp [hp0, hge, hq0]

def pseudoRemAux (dq : ℕ) (q : Polynomial R) : ℕ → Polynomial R → Polynomial R
  | 0, p => p
  | k + 1, p =>
    if k + 1 < dq then p
    else pseudoRemAux dq q k (pseudoStep dq q (k + 1) p)

lemma natDegree_pseudoRemAux_lt {dq : ℕ} (hdq : 1 ≤ dq) {q : Polynomial R}
    (hq : q.natDegree ≤ dq) :
    ∀ (k : ℕ) (p : Polynomial R), p.natDegree ≤ k → (pseudoRemAux dq q k p).natDegree < dq
  | 0, p, hp => by
    simp only [pseudoRemAux]
    omega
  | k + 1, p, hp => by
    simp only [pseudoRemAux]
    split_ifs with hlt
    · omega
    · have hge : dq ≤ k + 1 := by omega
      have hstep := natDegree_pseudoStep_le hq hge hp
      exact natDegree_pseudoRemAux_lt hdq hq k _ (by simpa using hstep)

lemma map_pseudoStep {S : Type*} [CommRing S] (f : R →+* S)
    (dq : ℕ) (q : Polynomial R) (k : ℕ) (p : Polynomial R) :
    (pseudoStep dq q k p).map f = pseudoStep dq (q.map f) k (p.map f) := by
  simp [pseudoStep, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.coeff_map, Polynomial.map_C, Polynomial.map_X]

lemma map_pseudoRemAux {S : Type*} [CommRing S] (f : R →+* S)
    (dq : ℕ) (q : Polynomial R) :
    ∀ (k : ℕ) (p : Polynomial R),
      (pseudoRemAux dq q k p).map f = pseudoRemAux dq (q.map f) k (p.map f)
  | 0, p => rfl
  | k + 1, p => by
    simp only [pseudoRemAux]
    split_ifs with hlt
    · rfl
    · rw [map_pseudoRemAux f dq q k _, map_pseudoStep]

lemma eval_pseudoRemAux_at_root {q : Polynomial ℝ} {dq : ℕ} {ξ : ℝ}
    (hroot : q.eval ξ = 0) (hlc : q.coeff dq ≠ 0) :
    ∀ (k : ℕ) (p : Polynomial ℝ),
      ∃ c : ℝ, 0 < c ∧ (pseudoRemAux dq q k p).eval ξ = c * p.eval ξ
  | 0, p => ⟨1, one_pos, by simp [pseudoRemAux]⟩
  | k + 1, p => by
    simp only [pseudoRemAux]
    split_ifs with hlt
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨c, hc, hrec⟩ := eval_pseudoRemAux_at_root hroot hlc k (pseudoStep dq q (k + 1) p)
      have hstep : (pseudoStep dq q (k + 1) p).eval ξ = (q.coeff dq) ^ 2 * p.eval ξ := by
        simp [pseudoStep, hroot]
      rw [hstep] at hrec
      refine ⟨c * (q.coeff dq) ^ 2, mul_pos hc (sq_pos_of_ne_zero hlc), ?_⟩
      linarith

end PseudoRem

/-! ### Hörmander closure -/

def hormanderLayerAll {n : ℕ} (D d : ℕ)
    (F : List (Polynomial (MvPolynomial (Fin n) ℤ))) :
    List (Polynomial (MvPolynomial (Fin n) ℤ)) :=
  if d = 0 then F
  else
    let truncs := F.map (truncPoly d)
    let derivs := truncs.map Polynomial.derivative
    let rems :=
      (List.range (D + 1)).flatMap fun dp =>
        F.flatMap fun p =>
          truncs.map fun q => pseudoRemAux d q dp (truncPoly dp p)
    F ++ truncs ++ derivs ++ rems

def hormanderClosureAll {n : ℕ} (D : ℕ) :
    ℕ → List (Polynomial (MvPolynomial (Fin n) ℤ)) →
      List (Polynomial (MvPolynomial (Fin n) ℤ))
  | 0, L => L
  | d + 1, L => hormanderClosureAll D d (hormanderLayerAll D (d + 1) L)

lemma mem_hormanderLayerAll_of_mem {n : ℕ} (D d : ℕ)
    {F : List (Polynomial (MvPolynomial (Fin n) ℤ))}
    {p : Polynomial (MvPolynomial (Fin n) ℤ)} (hp : p ∈ F) :
    p ∈ hormanderLayerAll D d F := by
  unfold hormanderLayerAll
  split_ifs
  · exact hp
  · simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl hp))

lemma mem_hormanderClosureAll_of_mem {n : ℕ} (D : ℕ) :
    ∀ (k : ℕ) {L : List (Polynomial (MvPolynomial (Fin n) ℤ))}
      {p : Polynomial (MvPolynomial (Fin n) ℤ)},
      p ∈ L → p ∈ hormanderClosureAll D k L
  | 0, _, _, hp => hp
  | k + 1, _, _, hp =>
    mem_hormanderClosureAll_of_mem D k (mem_hormanderLayerAll_of_mem D (k + 1) hp)

lemma hormanderLayerAll_new_deg_le {n : ℕ} (D d : ℕ)
    (F : List (Polynomial (MvPolynomial (Fin n) ℤ)))
    {r : Polynomial (MvPolynomial (Fin n) ℤ)}
    (hr : r ∈ hormanderLayerAll D d F) (hnot : r ∉ F) : r.natDegree ≤ d := by
  unfold hormanderLayerAll at hr
  split_ifs at hr with hd
  · exact absurd hr hnot
  · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hr
    rcases hr with ((hrF | ⟨p, _, rfl⟩) | ⟨p', ⟨p, _, rfl⟩, rfl⟩) |
      ⟨dp, _, p, _, q', ⟨q, _, rfl⟩, rfl⟩
    · exact absurd hrF hnot
    · exact natDegree_truncPoly_le d p
    · exact le_trans (Polynomial.natDegree_derivative_le _)
        (le_trans (Nat.sub_le _ _) (natDegree_truncPoly_le d p))
    · have hlt := natDegree_pseudoRemAux_lt (dq := d) (by omega)
        (natDegree_truncPoly_le d q) dp (truncPoly dp p) (natDegree_truncPoly_le dp p)
      omega

lemma hormanderClosureAll_new_deg_le {n : ℕ} (D : ℕ) :
    ∀ (k : ℕ) (F : List (Polynomial (MvPolynomial (Fin n) ℤ)))
      {r : Polynomial (MvPolynomial (Fin n) ℤ)},
      r ∈ hormanderClosureAll D k F → r ∉ F → r.natDegree ≤ k
  | 0, _, _, hr, hnot => absurd hr hnot
  | k + 1, F, r, hr, hnot => by
    by_cases h1 : r ∈ hormanderLayerAll D (k + 1) F
    · exact hormanderLayerAll_new_deg_le D (k + 1) F h1 hnot
    · have hle := hormanderClosureAll_new_deg_le D k (hormanderLayerAll D (k + 1) F) hr h1
      omega

lemma hormanderClosureAll_deg_le {n : ℕ} (D : ℕ) (k : ℕ) (hk : k ≤ D)
    (L : List (Polynomial (MvPolynomial (Fin n) ℤ))) (hL : ∀ p ∈ L, p.natDegree ≤ D) :
    ∀ p ∈ hormanderClosureAll D k L, p.natDegree ≤ D := by
  intro p hp
  by_cases hpL : p ∈ L
  · exact hL p hpL
  · exact le_trans (hormanderClosureAll_new_deg_le D k L hp hpL) hk

lemma hormanderClosureAll_spec {n : ℕ} (D : ℕ) :
    ∀ (k : ℕ) (L : List (Polynomial (MvPolynomial (Fin n) ℤ))),
      ∀ d : ℕ, 1 ≤ d → d ≤ k →
        ∀ p ∈ hormanderClosureAll D k L,
          (d ≤ p.natDegree → (truncPoly d p).derivative ∈ hormanderClosureAll D k L) ∧
          (∀ dp : ℕ, d ≤ dp → dp ≤ D → dp ≤ p.natDegree →
            ∀ q ∈ hormanderClosureAll D k L, d ≤ q.natDegree →
              pseudoRemAux d (truncPoly d q) dp (truncPoly dp p) ∈
                hormanderClosureAll D k L) := by
  intro k
  induction k with
  | zero => intro L d hd1 hd0; omega
  | succ k ih =>
    intro L d hd1 hdk p hp
    by_cases hdk' : d ≤ k
    · exact ih (hormanderLayerAll D (k + 1) L) d hd1 hdk' p hp
    · have hdeq : d = k + 1 := by omega
      subst hdeq
      have h_in_layer : ∀ r ∈ hormanderClosureAll D (k + 1) L,
          k + 1 ≤ r.natDegree → r ∈ hormanderLayerAll D (k + 1) L := by
        intro r hr hdeg
        by_contra hnot
        have hle := hormanderClosureAll_new_deg_le D k (hormanderLayerAll D (k + 1) L) hr hnot
        omega
      have h_trunc_in_L : ∀ r ∈ hormanderLayerAll D (k + 1) L,
          k + 1 ≤ r.natDegree → ∃ r0 ∈ L, truncPoly (k + 1) r = truncPoly (k + 1) r0 := by
        intro r hr hdeg
        by_cases hrL : r ∈ L
        · exact ⟨r, hrL, rfl⟩
        · unfold hormanderLayerAll at hr
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hr
          rcases hr with ((hrL' | ⟨r0, hr0, rfl⟩) | ⟨p', ⟨p0, _, rfl⟩, rfl⟩) |
            ⟨dp, _, p0, _, q', ⟨q0, _, rfl⟩, rfl⟩
          · exact absurd hrL' hrL
          · exact ⟨r0, hr0, truncPoly_eq_self (natDegree_truncPoly_le (k + 1) r0)⟩
          · exfalso
            have h1 : (truncPoly (k + 1) p0).derivative.natDegree ≤ k := by
              have h3 := natDegree_truncPoly_le (k + 1) p0
              by_cases h0 : (truncPoly (k + 1) p0).natDegree = 0
              · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]; simp
              · have := Polynomial.natDegree_derivative_lt h0; omega
            omega
          · exfalso
            have hlt := natDegree_pseudoRemAux_lt (dq := k + 1) (by omega)
              (natDegree_truncPoly_le (k + 1) q0) dp (truncPoly dp p0)
              (natDegree_truncPoly_le dp p0)
            omega
      constructor
      · intro hdeg
        obtain ⟨p0, hp0, htr⟩ := h_trunc_in_L p (h_in_layer p hp hdeg) hdeg
        rw [htr]
        apply mem_hormanderClosureAll_of_mem D k
        unfold hormanderLayerAll
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          List.mem_append, List.mem_map]
        left; right
        exact ⟨truncPoly (k + 1) p0, ⟨p0, hp0, rfl⟩, rfl⟩
      · intro dp hdp hdpD hpdeg q hq hqdeg
        obtain ⟨q0, hq0, hqtr⟩ := h_trunc_in_L q (h_in_layer q hq hqdeg) hqdeg
        rw [hqtr]
        have hp_layer := h_in_layer p hp (le_trans hdp hpdeg)
        by_cases hpL : p ∈ L
        · apply mem_hormanderClosureAll_of_mem D k
          unfold hormanderLayerAll
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
          right
          exact ⟨dp, by omega, p, hpL, truncPoly (k + 1) q0, ⟨q0, hq0, rfl⟩, rfl⟩
        · have hp_le := hormanderLayerAll_new_deg_le D (k + 1) L hp_layer hpL
          have hdpeq : dp = k + 1 := by omega
          subst hdpeq
          obtain ⟨p0, hp0, hptr⟩ := h_trunc_in_L p hp_layer hpdeg
          rw [hptr]
          apply mem_hormanderClosureAll_of_mem D k
          unfold hormanderLayerAll
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range]
          right
          exact ⟨k + 1, by omega, p0, hp0, truncPoly (k + 1) q0, ⟨q0, hq0, rfl⟩, rfl⟩

/-- All coefficients up to degree `D` of every polynomial in `F`. -/
def allCoeffs {n : ℕ} (D : ℕ) (F : List (Polynomial (MvPolynomial (Fin n) ℤ))) :
    List (MvPolynomial (Fin n) ℤ) :=
  F.flatMap fun p => (List.range (D + 1)).map fun k => p.coeff k

lemma mem_allCoeffs {n : ℕ} (D : ℕ) {F : List (Polynomial (MvPolynomial (Fin n) ℤ))}
    {p : Polynomial (MvPolynomial (Fin n) ℤ)} (hp : p ∈ F) {k : ℕ} (hk : k ≤ D) :
    p.coeff k ∈ allCoeffs D F := by
  unfold allCoeffs
  rw [List.mem_flatMap]
  exact ⟨p, hp, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩⟩

lemma sign_coeff_eq_of_signVec_allCoeffs {n : ℕ} (D : ℕ)
    (F : List (Polynomial (MvPolynomial (Fin n) ℤ))) {v₁ v₂ : Fin n → ℝ}
    (hs : QFForm.signVec (allCoeffs D F) v₁ = QFForm.signVec (allCoeffs D F) v₂)
    {p : Polynomial (MvPolynomial (Fin n) ℤ)} (hp : p ∈ F) {k : ℕ} (hk : k ≤ D) :
    signOf ((evalPoly v₁ p).coeff k) = signOf ((evalPoly v₂ p).coeff k) := by
  have hmem := mem_allCoeffs D hp hk
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
  have := congr_fun hs idx
  simp only [QFForm.signVec, hidx] at this
  simpa only [evalPoly, Polynomial.coeff_map, evalMvHom, evalMv, MvPolynomial.coe_eval₂Hom]
    using this

lemma evalPoly_eq_zero_iff_of_signVec {n : ℕ} (D : ℕ)
    (F : List (Polynomial (MvPolynomial (Fin n) ℤ))) (hF : ∀ p ∈ F, p.natDegree ≤ D)
    {v₁ v₂ : Fin n → ℝ}
    (hs : QFForm.signVec (allCoeffs D F) v₁ = QFForm.signVec (allCoeffs D F) v₂)
    {p : Polynomial (MvPolynomial (Fin n) ℤ)} (hp : p ∈ F) :
    (evalPoly v₁ p = 0 ↔ evalPoly v₂ p = 0) ∧
    (evalPoly v₁ p).natDegree = (evalPoly v₂ p).natDegree ∧
    signOf (evalPoly v₁ p).leadingCoeff = signOf (evalPoly v₂ p).leadingCoeff := by
  have hcoeff : ∀ k : ℕ, signOf ((evalPoly v₁ p).coeff k) = signOf ((evalPoly v₂ p).coeff k) := by
    intro k
    by_cases hk : k ≤ D
    · exact sign_coeff_eq_of_signVec_allCoeffs D F hs hp hk
    · have h1 : (evalPoly v₁ p).coeff k = 0 := by
        rw [evalPoly, Polynomial.coeff_map,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hF p hp) (by omega)), map_zero]
      have h2 : (evalPoly v₂ p).coeff k = 0 := by
        rw [evalPoly, Polynomial.coeff_map,
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hF p hp) (by omega)), map_zero]
      rw [h1, h2]
  have hzero : ∀ k, (evalPoly v₁ p).coeff k = 0 ↔ (evalPoly v₂ p).coeff k = 0 := fun k => by
    rw [← signOf_eq_zero, ← signOf_eq_zero, hcoeff k]
  have heq0 : evalPoly v₁ p = 0 ↔ evalPoly v₂ p = 0 := by
    simp only [Polynomial.ext_iff, Polynomial.coeff_zero, hzero]
  have hdeg : (evalPoly v₁ p).natDegree = (evalPoly v₂ p).natDegree := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact (hzero k).mpr (Polynomial.coeff_eq_zero_of_natDegree_lt hk)
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      exact (hzero k).mp (Polynomial.coeff_eq_zero_of_natDegree_lt hk)
  refine ⟨heq0, hdeg, ?_⟩
  simp only [Polynomial.leadingCoeff, hdeg]
  exact hcoeff _

/-! ### Real sign tables and the Hörmander induction -/

def SameSignTable {m : ℕ} (L₁ L₂ : Fin m → Polynomial ℝ) : Prop :=
  ∃ (r : ℕ) (ξ₁ ξ₂ : Fin r → ℝ),
    StrictMono ξ₁ ∧ StrictMono ξ₂ ∧
    Set.range ξ₁ = {y : ℝ | ∃ i : Fin m, L₁ i ≠ 0 ∧ (L₁ i).eval y = 0} ∧
    Set.range ξ₂ = {y : ℝ | ∃ i : Fin m, L₂ i ≠ 0 ∧ (L₂ i).eval y = 0} ∧
    (∀ (i : Fin m) (j : Fin r), signOf ((L₁ i).eval (ξ₁ j)) = signOf ((L₂ i).eval (ξ₂ j))) ∧
    (∀ (i : Fin m) (y₁ y₂ : ℝ),
      (∀ j : Fin r, y₁ < ξ₁ j ↔ y₂ < ξ₂ j) →
      (∀ j : Fin r, y₁ ≠ ξ₁ j) → (∀ j : Fin r, y₂ ≠ ξ₂ j) →
      signOf ((L₁ i).eval y₁) = signOf ((L₂ i).eval y₂))

/-- Open cell `k : Fin (r + 1)` defined by a strictly increasing root tuple `ξ : Fin r → ℝ`. -/
def inCell {r : ℕ} (ξ : Fin r → ℝ) (k : Fin (r + 1)) (y : ℝ) : Prop :=
  (∀ j : Fin r, j.val < k.val → ξ j < y) ∧ (∀ j : Fin r, k.val ≤ j.val → y < ξ j)

lemma evalPoly_truncPoly {n : ℕ} (v : Fin n → ℝ) (d : ℕ)
    (p : Polynomial (MvPolynomial (Fin n) ℤ)) (hd : (evalPoly v p).natDegree ≤ d) :
    evalPoly v (truncPoly d p) = evalPoly v p := by
  unfold evalPoly
  rw [map_truncPoly]
  exact truncPoly_eq_self hd

lemma evalPoly_derivative {n : ℕ} (v : Fin n → ℝ) (p : Polynomial (MvPolynomial (Fin n) ℤ)) :
    evalPoly v p.derivative = (evalPoly v p).derivative := by
  unfold evalPoly
  exact (Polynomial.derivative_map p (evalMvHom v)).symm

lemma inCell_nonempty {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ) (k : Fin (r + 1)) :
    ∃ y : ℝ, inCell ξ k y := by
  by_cases h0 : k.val = 0
  · by_cases hr : r = 0
    · refine ⟨0, fun j => by omega, fun j => by omega⟩
    · refine ⟨ξ ⟨0, by omega⟩ - 1, fun j hj => by omega, fun j _ => ?_⟩
      have hle : ξ ⟨0, by omega⟩ ≤ ξ j := hξ.monotone (Nat.zero_le _)
      linarith
  · by_cases hkr : k.val = r
    · refine ⟨ξ ⟨r - 1, by omega⟩ + 1, fun j hj => ?_, fun j hj => by omega⟩
      have hle : ξ j ≤ ξ ⟨r - 1, by omega⟩ :=
        hξ.monotone (Fin.le_def.mpr (by dsimp; omega))
      linarith
    · let a := ξ ⟨k.val - 1, by omega⟩
      let b := ξ ⟨k.val, by omega⟩
      have hab : a < b := hξ (Fin.lt_def.mpr (by dsimp; omega))
      refine ⟨(a + b) / 2, fun j hj => ?_, fun j hj => ?_⟩
      · have hle : ξ j ≤ a := hξ.monotone (Fin.le_def.mpr (by dsimp; omega))
        linarith
      · have hle : b ≤ ξ j := hξ.monotone (Fin.le_def.mpr (by dsimp; omega))
        linarith

lemma inCell_iff_order {r : ℕ} {ξ₁ ξ₂ : Fin r → ℝ} {k : Fin (r + 1)} {y₁ y₂ : ℝ}
    (h1 : inCell ξ₁ k y₁) (h2 : inCell ξ₂ k y₂) :
    (∀ j : Fin r, y₁ < ξ₁ j ↔ y₂ < ξ₂ j) ∧
    (∀ j : Fin r, y₁ ≠ ξ₁ j) ∧ (∀ j : Fin r, y₂ ≠ ξ₂ j) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · by_cases hjk : j.val < k.val
    · have a := h1.1 j hjk; have b := h2.1 j hjk
      exact ⟨fun h => absurd (lt_trans a h) (lt_irrefl _),
             fun h => absurd (lt_trans b h) (lt_irrefl _)⟩
    · have a := h1.2 j (by omega); have b := h2.2 j (by omega)
      exact ⟨fun _ => b, fun _ => a⟩
  · by_cases hjk : j.val < k.val
    · exact ne_of_gt (h1.1 j hjk)
    · exact ne_of_lt (h1.2 j (by omega))
  · by_cases hjk : j.val < k.val
    · exact ne_of_gt (h2.1 j hjk)
    · exact ne_of_lt (h2.2 j (by omega))

lemma exists_unique_inCell {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ) {y : ℝ}
    (hy : ∀ j : Fin r, y ≠ ξ j) : ∃! k : Fin (r + 1), inCell ξ k y := by
  classical
  let S := Finset.univ.filter fun j : Fin r => ξ j < y
  have hcard : S.card < r + 1 := by
    have : S.card ≤ r := by simpa using Finset.card_le_univ S
    omega
  let k : Fin (r + 1) := ⟨S.card, hcard⟩
  have hS_eq : ∀ j : Fin r, j ∈ S ↔ j.val < S.card := by
    intro j
    have hdown : ∀ a b : Fin r, b ∈ S → a ≤ b → a ∈ S := by
      intro a b hb hab
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ a, lt_of_le_of_lt (hξ.monotone hab) hb.2⟩
    constructor
    · intro hj
      have hsub : Finset.Iic j ⊆ S := fun a ha => hdown a j hj (Finset.mem_Iic.mp ha)
      have hle := Finset.card_le_card hsub
      have hIic : (Finset.Iic j).card = j.val + 1 := by
        rw [Fin.card_Iic]
      omega
    · intro hlt
      by_contra hnot
      have hsub : S ⊆ Finset.Iio j := by
        intro a ha
        rw [Finset.mem_Iio]
        by_contra hge
        exact hnot (hdown j a ha (not_lt.mp hge))
      have hle := Finset.card_le_card hsub
      have hIio : (Finset.Iio j).card = j.val := Fin.card_Iio j
      omega
  have hk : inCell ξ k y := by
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · exact (Finset.mem_filter.mp ((hS_eq j).mpr hj)).2
    · have hnot : j ∉ S := fun h => by
        have h1 := (hS_eq j).mp h
        dsimp [k] at hj; omega
      have hle : y ≤ ξ j := by
        by_contra hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hlt⟩)
      exact lt_of_le_of_ne hle (hy j)
  refine ⟨k, hk, fun k' hk' => ?_⟩
  ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let j : Fin r := ⟨k'.val, by omega⟩
    have h1 := hk.1 j hlt
    have h2 := hk'.2 j (le_refl _)
    linarith
  · let j : Fin r := ⟨k.val, by omega⟩
    have h1 := hk'.1 j hgt
    have h2 := hk.2 j (le_refl _)
    linarith

lemma poly_strictMonoOn_of_deriv_pos {p : Polynomial ℝ} {a b : ℝ}
    (hpos : ∀ y ∈ Set.Ioo a b, 0 < p.derivative.eval y) :
    StrictMonoOn (fun y => p.eval y) (Set.Icc a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc a b) p.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact hpos x hx

lemma poly_strictAntiOn_of_deriv_neg {p : Polynomial ℝ} {a b : ℝ}
    (hneg : ∀ y ∈ Set.Ioo a b, p.derivative.eval y < 0) :
    StrictAntiOn (fun y => p.eval y) (Set.Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) p.continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [Polynomial.deriv]
  exact hneg x hx

lemma poly_sign_const_on_Ioo {p : Polynomial ℝ} {a b y₁ y₂ : ℝ}
    (hno : ∀ y ∈ Set.Ioo a b, p.eval y ≠ 0)
    (hy₁ : y₁ ∈ Set.Ioo a b) (hy₂ : y₂ ∈ Set.Ioo a b) :
    signOf (p.eval y₁) = signOf (p.eval y₂) := by
  wlog hle : y₁ ≤ y₂ generalizing y₁ y₂
  · exact (this hy₂ hy₁ (le_of_not_ge hle)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  have h1ne : p.eval y₁ ≠ 0 := hno y₁ hy₁
  have h2ne : p.eval y₂ ≠ 0 := hno y₂ hy₂
  have hsub : Set.Icc y₁ y₂ ⊆ Set.Ioo a b := fun z hz =>
    ⟨lt_of_lt_of_le hy₁.1 hz.1, lt_of_le_of_lt hz.2 hy₂.2⟩
  rcases lt_or_gt_of_ne h1ne with h1 | h1 <;> rcases lt_or_gt_of_ne h2ne with h2 | h2
  · rw [signOf_eq_neg.mpr h1, signOf_eq_neg.mpr h2]
  · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval y₁) (p.eval y₂) := ⟨h1.le, h2.le⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hle p.continuous.continuousOn h0
    exact absurd hc0 (hno c (hsub hc))
  · have h0 : (0 : ℝ) ∈ Set.Icc (p.eval y₂) (p.eval y₁) := ⟨h2.le, h1.le⟩
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hle p.continuous.continuousOn h0
    exact absurd hc0 (hno c (hsub hc))
  · rw [signOf_eq_pos.mpr h1, signOf_eq_pos.mpr h2]

/-- Sign of a nonzero real polynomial at `+∞`. -/
lemma poly_sign_at_pos_inf {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ M : ℝ, ∀ y > M, signOf (p.eval y) = signOf p.leadingCoeff := by
  by_cases hd : p.natDegree = 0
  · refine ⟨0, fun y _ => ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
    simp
  · have hdpos : (0 : WithBot ℕ) < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast (Nat.pos_of_ne_zero hd)
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · have htend : Filter.Tendsto (fun y => p.eval y) Filter.atTop Filter.atBot :=
        Polynomial.tendsto_atBot_of_leadingCoeff_nonpos p hdpos hneg.le
      rw [Filter.tendsto_atTop_atBot] at htend
      obtain ⟨M, hM⟩ := htend (-1)
      refine ⟨M, fun y hy => ?_⟩
      rw [signOf_eq_neg.mpr (by linarith [hM y hy.le]), signOf_eq_neg.mpr hneg]
    · have htend : Filter.Tendsto (fun y => p.eval y) Filter.atTop Filter.atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hdpos hpos.le
      rw [Filter.tendsto_atTop_atTop] at htend
      obtain ⟨M, hM⟩ := htend 1
      refine ⟨M, fun y hy => ?_⟩
      rw [signOf_eq_pos.mpr (by linarith [hM y hy.le]), signOf_eq_pos.mpr hpos]

/-- Sign of a nonzero real polynomial at `-∞`. -/
def negInfSign (p : Polynomial ℝ) : Sign :=
  signOf (((-1 : ℝ) ^ p.natDegree) * p.leadingCoeff)

lemma poly_sign_at_neg_inf {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∃ M : ℝ, ∀ y < M, signOf (p.eval y) = negInfSign p := by
  let q : Polynomial ℝ := p.comp (-Polynomial.X)
  have hq_eval : ∀ y : ℝ, q.eval y = p.eval (-y) := fun y => by
    simp [q, Polynomial.eval_comp]
  have hq_ne : q ≠ 0 := by
    intro hq0
    apply hp
    exact Polynomial.funext fun y => by
      have h1 := congr_arg (Polynomial.eval (-y)) hq0
      simpa [hq_eval] using h1
  have hq_deg : q.natDegree = p.natDegree := by
    simp [q, Polynomial.natDegree_comp]
  have hq_lc : q.leadingCoeff = (-1 : ℝ) ^ p.natDegree * p.leadingCoeff := by
    simp [q, Polynomial.leadingCoeff_comp (by simp : (-Polynomial.X : Polynomial ℝ).natDegree ≠ 0),
      mul_comm]
  obtain ⟨M, hM⟩ := poly_sign_at_pos_inf hq_ne
  refine ⟨-M, fun y hy => ?_⟩
  have h1 := hM (-y) (by linarith)
  rw [hq_eval, neg_neg, hq_lc] at h1
  exact h1

/-- Left boundary sign of `p` on cell `k` of `ξ`. -/
def cellLeftSign {r : ℕ} (p : Polynomial ℝ) (ξ : Fin r → ℝ) (k : Fin (r + 1)) : Sign :=
  if hk : 0 < k.val then signOf (p.eval (ξ ⟨k.val - 1, by omega⟩))
  else negInfSign p

/-- Right boundary sign of `p` on cell `k` of `ξ`. -/
def cellRightSign {r : ℕ} (p : Polynomial ℝ) (ξ : Fin r → ℝ) (k : Fin (r + 1)) : Sign :=
  if hk : k.val < r then signOf (p.eval (ξ ⟨k.val, hk⟩))
  else signOf p.leadingCoeff

/-- Strict monotonicity of `p` on cell `k` given constant nonzero derivative sign. -/
lemma poly_strictMono_on_cell {r : ℕ} {ξ : Fin r → ℝ} {k : Fin (r + 1)} {p : Polynomial ℝ}
    (hpos : ∀ y, inCell ξ k y → 0 < p.derivative.eval y)
    {y₁ y₂ : ℝ} (h1 : inCell ξ k y₁) (h2 : inCell ξ k y₂) (hlt : y₁ < y₂) :
    p.eval y₁ < p.eval y₂ := by
  have hsub : ∀ z ∈ Set.Ioo y₁ y₂, inCell ξ k z := fun z hz =>
    ⟨fun j hj => lt_trans (h1.1 j hj) hz.1, fun j hj => lt_trans hz.2 (h2.2 j hj)⟩
  have hm := poly_strictMonoOn_of_deriv_pos (fun z hz => hpos z (hsub z hz))
  exact hm (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt

lemma poly_strictAnti_on_cell {r : ℕ} {ξ : Fin r → ℝ} {k : Fin (r + 1)} {p : Polynomial ℝ}
    (hneg : ∀ y, inCell ξ k y → p.derivative.eval y < 0)
    {y₁ y₂ : ℝ} (h1 : inCell ξ k y₁) (h2 : inCell ξ k y₂) (hlt : y₁ < y₂) :
    p.eval y₂ < p.eval y₁ := by
  have hsub : ∀ z ∈ Set.Ioo y₁ y₂, inCell ξ k z := fun z hz =>
    ⟨fun j hj => lt_trans (h1.1 j hj) hz.1, fun j hj => lt_trans hz.2 (h2.2 j hj)⟩
  have hm := poly_strictAntiOn_of_deriv_neg (fun z hz => hneg z (hsub z hz))
  exact hm (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt

/-- Criterion for a strictly increasing polynomial on cell `k` to have a root in cell `k`. -/
lemma exists_root_inCell_of_deriv_pos {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ)
    {k : Fin (r + 1)} {p : Polynomial ℝ} (hp : p ≠ 0)
    (hpos : ∀ y, inCell ξ k y → 0 < p.derivative.eval y) :
    (∃ y, inCell ξ k y ∧ p.eval y = 0) ↔
      (cellLeftSign p ξ k = .neg ∧ cellRightSign p ξ k = .pos) := by
  -- Helper: any y in cell k has p(y) > p(ξ(k-1)) if k > 0, and p(y) < p(ξ k) if k < r
  have hleft_lt : ∀ (hk : 0 < k.val) {y : ℝ}, inCell ξ k y →
      p.eval (ξ ⟨k.val - 1, by omega⟩) < p.eval y := by
    intro hk y hy
    have hlt : ξ ⟨k.val - 1, by omega⟩ < y := hy.1 ⟨k.val - 1, by omega⟩ (by dsimp; omega)
    have hsub : ∀ z ∈ Set.Ioo (ξ ⟨k.val - 1, by omega⟩) y, inCell ξ k z := fun z hz =>
      ⟨fun j hj => lt_of_le_of_lt (hξ.monotone (Fin.le_def.mpr (by dsimp; omega))) hz.1,
       fun j hj => lt_trans hz.2 (hy.2 j hj)⟩
    exact poly_strictMonoOn_of_deriv_pos (fun z hz => hpos z (hsub z hz))
      (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  have hright_lt : ∀ (hk : k.val < r) {y : ℝ}, inCell ξ k y →
      p.eval y < p.eval (ξ ⟨k.val, hk⟩) := by
    intro hk y hy
    have hlt : y < ξ ⟨k.val, hk⟩ := hy.2 ⟨k.val, hk⟩ (le_refl _)
    have hsub : ∀ z ∈ Set.Ioo y (ξ ⟨k.val, hk⟩), inCell ξ k z := fun z hz =>
      ⟨fun j hj => lt_trans (hy.1 j hj) hz.1,
       fun j hj => lt_of_lt_of_le hz.2 (hξ.monotone (Fin.le_def.mpr hj))⟩
    exact poly_strictMonoOn_of_deriv_pos (fun z hz => hpos z (hsub z hz))
      (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
  constructor
  · rintro ⟨y0, hy0, hp0⟩
    constructor
    · unfold cellLeftSign
      split_ifs with hk
      · rw [signOf_eq_neg]; linarith [hleft_lt hk hy0]
      · obtain ⟨M, hM⟩ := poly_sign_at_neg_inf hp
        let yL := min (y0 - 1) (M - 1)
        have hyL_lt : yL < y0 := by linarith [min_le_left (y0 - 1) (M - 1)]
        have hyL_cell : inCell ξ k yL :=
          ⟨fun j hj => by omega, fun j hj => lt_trans hyL_lt (hy0.2 j hj)⟩
        have hpyL : p.eval yL < 0 := by linarith [poly_strictMono_on_cell hpos hyL_cell hy0 hyL_lt]
        have h1 := hM yL (by linarith [min_le_right (y0 - 1) (M - 1)])
        rw [← h1, signOf_eq_neg]; exact hpyL
    · unfold cellRightSign
      split_ifs with hk
      · rw [signOf_eq_pos]; linarith [hright_lt hk hy0]
      · obtain ⟨M, hM⟩ := poly_sign_at_pos_inf hp
        let yR := max (y0 + 1) (M + 1)
        have hyR_gt : y0 < yR := by linarith [le_max_left (y0 + 1) (M + 1)]
        have hyR_cell : inCell ξ k yR :=
          ⟨fun j hj => lt_trans (hy0.1 j hj) hyR_gt, fun j hj => by omega⟩
        have hpyR : 0 < p.eval yR := by linarith [poly_strictMono_on_cell hpos hy0 hyR_cell hyR_gt]
        have h1 := hM yR (by linarith [le_max_right (y0 + 1) (M + 1)])
        rw [← h1, signOf_eq_pos]; exact hpyR
  · rintro ⟨hL, hR⟩
    obtain ⟨yMid, hyMid⟩ := inCell_nonempty hξ k
    -- Find a point a ∈ cell k (or left endpoint) with p(a) < 0 and b with p(b) > 0
    have hex_neg : ∃ a, inCell ξ k a ∧ p.eval a < 0 := by
      unfold cellLeftSign at hL
      split_ifs at hL with hk
      · rw [signOf_eq_neg] at hL
        let xL := ξ ⟨k.val - 1, by omega⟩
        have hlt : xL < yMid := hyMid.1 ⟨k.val - 1, by omega⟩ (by dsimp; omega)
        have hcont : ContinuousAt (fun x => p.eval x) xL := p.continuous.continuousAt
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨δ, hδ, hball⟩ := hcont (-p.eval xL / 2) (by linarith)
        let a := xL + min (δ / 2) ((yMid - xL) / 2)
        have ha_gt : xL < a := by
          have : 0 < min (δ / 2) ((yMid - xL) / 2) := lt_min (by linarith) (by linarith)
          linarith
        have ha_lt : a < yMid := by
          have : min (δ / 2) ((yMid - xL) / 2) ≤ (yMid - xL) / 2 := min_le_right _ _
          linarith
        have ha_cell : inCell ξ k a :=
          ⟨fun j hj => lt_of_le_of_lt (hξ.monotone (Fin.le_def.mpr (by dsimp; omega))) ha_gt,
           fun j hj => lt_trans ha_lt (hyMid.2 j hj)⟩
        have hdist : dist a xL < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          have : min (δ / 2) ((yMid - xL) / 2) ≤ δ / 2 := min_le_left _ _
          linarith
        have hval := hball hdist
        rw [Real.dist_eq, abs_lt] at hval
        exact ⟨a, ha_cell, by linarith⟩
      · obtain ⟨M, hM⟩ := poly_sign_at_neg_inf hp
        let a := min (yMid - 1) (M - 1)
        have ha_lt : a < yMid := by linarith [min_le_left (yMid - 1) (M - 1)]
        have ha_cell : inCell ξ k a :=
          ⟨fun j hj => by omega, fun j hj => lt_trans ha_lt (hyMid.2 j hj)⟩
        have h1 := hM a (by linarith [min_le_right (yMid - 1) (M - 1)])
        rw [hL, signOf_eq_neg] at h1
        exact ⟨a, ha_cell, h1⟩
    have hex_pos : ∃ b, inCell ξ k b ∧ 0 < p.eval b := by
      unfold cellRightSign at hR
      split_ifs at hR with hk
      · rw [signOf_eq_pos] at hR
        let xR := ξ ⟨k.val, hk⟩
        have hlt : yMid < xR := hyMid.2 ⟨k.val, hk⟩ (le_refl _)
        have hcont : ContinuousAt (fun x => p.eval x) xR := p.continuous.continuousAt
        rw [Metric.continuousAt_iff] at hcont
        obtain ⟨δ, hδ, hball⟩ := hcont (p.eval xR / 2) (by linarith)
        let b := xR - min (δ / 2) ((xR - yMid) / 2)
        have hb_lt : b < xR := by
          have : 0 < min (δ / 2) ((xR - yMid) / 2) := lt_min (by linarith) (by linarith)
          linarith
        have hb_gt : yMid < b := by
          have : min (δ / 2) ((xR - yMid) / 2) ≤ (xR - yMid) / 2 := min_le_right _ _
          linarith
        have hb_cell : inCell ξ k b :=
          ⟨fun j hj => lt_trans (hyMid.1 j hj) hb_gt,
           fun j hj => lt_of_lt_of_le hb_lt (hξ.monotone (Fin.le_def.mpr hj))⟩
        have hdist : dist b xR < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
          have : min (δ / 2) ((xR - yMid) / 2) ≤ δ / 2 := min_le_left _ _
          linarith
        have hval := hball hdist
        rw [Real.dist_eq, abs_lt] at hval
        exact ⟨b, hb_cell, by linarith⟩
      · obtain ⟨M, hM⟩ := poly_sign_at_pos_inf hp
        let b := max (yMid + 1) (M + 1)
        have hb_gt : yMid < b := by linarith [le_max_left (yMid + 1) (M + 1)]
        have hb_cell : inCell ξ k b :=
          ⟨fun j hj => lt_trans (hyMid.1 j hj) hb_gt, fun j hj => by omega⟩
        have h1 := hM b (by linarith [le_max_right (yMid + 1) (M + 1)])
        rw [hR, signOf_eq_pos] at h1
        exact ⟨b, hb_cell, h1⟩
    obtain ⟨a, ha_cell, ha_neg⟩ := hex_neg
    obtain ⟨b, hb_cell, hb_pos⟩ := hex_pos
    have hab : a ≤ b := by
      by_contra hba
      have := poly_strictMono_on_cell hpos hb_cell ha_cell (lt_of_not_ge hba)
      linarith
    obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc hab p.continuous.continuousOn ⟨ha_neg.le, hb_pos.le⟩
    refine ⟨c, ⟨fun j hj => lt_of_lt_of_le (ha_cell.1 j hj) hc.1,
                fun j hj => lt_of_le_of_lt hc.2 (hb_cell.2 j hj)⟩, hc0⟩

lemma exists_root_inCell_of_deriv_neg {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ)
    {k : Fin (r + 1)} {p : Polynomial ℝ} (hp : p ≠ 0)
    (hneg : ∀ y, inCell ξ k y → p.derivative.eval y < 0) :
    (∃ y, inCell ξ k y ∧ p.eval y = 0) ↔
      (cellLeftSign p ξ k = .pos ∧ cellRightSign p ξ k = .neg) := by
  have hneg_p : -p ≠ 0 := neg_ne_zero.mpr hp
  have hpos_neg : ∀ y, inCell ξ k y → 0 < (-p).derivative.eval y := by
    intro y hy
    rw [Polynomial.derivative_neg, Polynomial.eval_neg]
    linarith [hneg y hy]
  have h := exists_root_inCell_of_deriv_pos hξ hneg_p hpos_neg
  have hL : cellLeftSign (-p) ξ k = .neg ↔ cellLeftSign p ξ k = .pos := by
    unfold cellLeftSign negInfSign
    split_ifs
    · simp only [Polynomial.eval_neg, signOf_eq_neg, signOf_eq_pos]
      constructor <;> intro <;> linarith
    · simp only [Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg, mul_neg,
        signOf_eq_neg, signOf_eq_pos]; constructor <;> intro <;> linarith
  have hR : cellRightSign (-p) ξ k = .pos ↔ cellRightSign p ξ k = .neg := by
    unfold cellRightSign
    split_ifs
    · simp only [Polynomial.eval_neg, signOf_eq_pos, signOf_eq_neg]
      constructor <;> intro <;> linarith
    · simp only [Polynomial.leadingCoeff_neg, signOf_eq_pos, signOf_eq_neg]
      constructor <;> intro <;> linarith
  simpa only [Polynomial.eval_neg, neg_eq_zero, hL, hR] using h

/-- Sign of a strictly monotone polynomial on cell `k` with NO root in cell `k` is determined by
its left boundary sign (or right boundary sign if left is zero). -/
lemma sign_inCell_no_root_of_deriv_pos {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ)
    {k : Fin (r + 1)} {p : Polynomial ℝ} (hp : p ≠ 0)
    (hpos : ∀ y, inCell ξ k y → 0 < p.derivative.eval y)
    (hno : ∀ y, inCell ξ k y → p.eval y ≠ 0) {y : ℝ} (hy : inCell ξ k y) :
    signOf (p.eval y) = if cellLeftSign p ξ k = .neg then .neg else .pos := by
  have hnot :=
    (exists_root_inCell_of_deriv_pos hξ hp hpos).not.mp (fun ⟨z, hz1, hz2⟩ => hno z hz1 hz2)
  by_cases hL : cellLeftSign p ξ k = .neg
  · simp only [hL, ↓reduceIte]
    have hR : cellRightSign p ξ k ≠ .pos := fun hRp => hnot ⟨hL, hRp⟩
    -- Since p(y) ≠ 0 and p is strictly increasing, if p(y) > 0 then right sign would be pos!
    rcases lt_or_gt_of_ne (hno y hy) with hlt | hgt
    · exact signOf_eq_neg.mpr hlt
    · exfalso; apply hR
      unfold cellRightSign
      split_ifs with hk
      · rw [signOf_eq_pos]
        have hlt' : y < ξ ⟨k.val, hk⟩ := hy.2 ⟨k.val, hk⟩ (le_refl _)
        have hsub : ∀ z ∈ Set.Ioo y (ξ ⟨k.val, hk⟩), inCell ξ k z := fun z hz =>
          ⟨fun j hj => lt_trans (hy.1 j hj) hz.1,
           fun j hj => lt_of_lt_of_le hz.2 (hξ.monotone (Fin.le_def.mpr hj))⟩
        have := poly_strictMonoOn_of_deriv_pos (fun z hz => hpos z (hsub z hz))
          (Set.left_mem_Icc.mpr hlt'.le) (Set.right_mem_Icc.mpr hlt'.le) hlt'
        linarith
      · obtain ⟨M, hM⟩ := poly_sign_at_pos_inf hp
        let yR := max (y + 1) (M + 1)
        have hyR_gt : y < yR := by linarith [le_max_left (y + 1) (M + 1)]
        have hyR_cell : inCell ξ k yR :=
          ⟨fun j hj => lt_trans (hy.1 j hj) hyR_gt, fun j hj => by omega⟩
        have h1 := hM yR (by linarith [le_max_right (y + 1) (M + 1)])
        rw [← h1, signOf_eq_pos]
        linarith [poly_strictMono_on_cell hpos hy hyR_cell hyR_gt]
  · simp only [hL, ↓reduceIte]
    rcases lt_or_gt_of_ne (hno y hy) with hlt | hgt
    · exfalso; apply hL
      unfold cellLeftSign
      split_ifs with hk
      · rw [signOf_eq_neg]
        have hlt' : ξ ⟨k.val - 1, by omega⟩ < y := hy.1 ⟨k.val - 1, by omega⟩ (by dsimp; omega)
        have hsub : ∀ z ∈ Set.Ioo (ξ ⟨k.val - 1, by omega⟩) y, inCell ξ k z := fun z hz =>
          ⟨fun j hj => lt_of_le_of_lt (hξ.monotone (Fin.le_def.mpr (by dsimp; omega))) hz.1,
           fun j hj => lt_trans hz.2 (hy.2 j hj)⟩
        have := poly_strictMonoOn_of_deriv_pos (fun z hz => hpos z (hsub z hz))
          (Set.left_mem_Icc.mpr hlt'.le) (Set.right_mem_Icc.mpr hlt'.le) hlt'
        linarith
      · obtain ⟨M, hM⟩ := poly_sign_at_neg_inf hp
        let yL := min (y - 1) (M - 1)
        have hyL_lt : yL < y := by linarith [min_le_left (y - 1) (M - 1)]
        have hyL_cell : inCell ξ k yL :=
          ⟨fun j hj => by omega, fun j hj => lt_trans hyL_lt (hy.2 j hj)⟩
        have h1 := hM yL (by linarith [min_le_right (y - 1) (M - 1)])
        rw [← h1, signOf_eq_neg]
        linarith [poly_strictMono_on_cell hpos hyL_cell hy hyL_lt]
    · exact signOf_eq_pos.mpr hgt

lemma sign_inCell_no_root_of_deriv_neg {r : ℕ} {ξ : Fin r → ℝ} (hξ : StrictMono ξ)
    {k : Fin (r + 1)} {p : Polynomial ℝ} (hp : p ≠ 0)
    (hneg : ∀ y, inCell ξ k y → p.derivative.eval y < 0)
    (hno : ∀ y, inCell ξ k y → p.eval y ≠ 0) {y : ℝ} (hy : inCell ξ k y) :
    signOf (p.eval y) = if cellLeftSign p ξ k = .pos then .pos else .neg := by
  have h := sign_inCell_no_root_of_deriv_pos hξ (neg_ne_zero.mpr hp)
    (fun z hz => by rw [Polynomial.derivative_neg, Polynomial.eval_neg]; linarith [hneg z hz])
    (fun z hz => by rw [Polynomial.eval_neg]; exact neg_ne_zero.mpr (hno z hz)) hy
  have hL : cellLeftSign (-p) ξ k = .neg ↔ cellLeftSign p ξ k = .pos := by
    unfold cellLeftSign negInfSign
    split_ifs
    · simp only [Polynomial.eval_neg, signOf_eq_neg, signOf_eq_pos]
      constructor <;> intro <;> linarith
    · simp only [Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg, mul_neg,
        signOf_eq_neg, signOf_eq_pos]; constructor <;> intro <;> linarith
  by_cases hLp : cellLeftSign p ξ k = .pos
  · simp only [hLp, ↓reduceIte]
    have h1 : cellLeftSign (-p) ξ k = .neg := hL.mpr hLp
    simp only [h1, ↓reduceIte, Polynomial.eval_neg] at h
    rw [signOf_eq_neg] at h
    exact signOf_eq_pos.mpr (by linarith)
  · simp only [hLp, ↓reduceIte]
    have h1 : cellLeftSign (-p) ξ k ≠ .neg := fun hc => hLp (hL.mp hc)
    simp only [h1, ↓reduceIte, Polynomial.eval_neg] at h
    rw [signOf_eq_pos] at h
    exact signOf_eq_neg.mpr (by linarith)

/-- Core Hörmander theorem: for any Hörmander-closed list `F` of max degree `D`,
`signVec (allCoeffs D F)` determines `SameSignTable (F.map (evalPoly v))`! -/
lemma hormander_sameSignTable {n : ℕ} (D : ℕ)
    (L : List (Polynomial (MvPolynomial (Fin n) ℤ)))
    (hL : ∀ p ∈ L, p.natDegree ≤ D) {v₁ v₂ : Fin n → ℝ}
    (hs : QFForm.signVec (allCoeffs D (hormanderClosureAll D D L)) v₁ =
          QFForm.signVec (allCoeffs D (hormanderClosureAll D D L)) v₂) :
    let F := hormanderClosureAll D D L
    SameSignTable (fun i : Fin F.length => evalPoly v₁ (F.get i))
                  (fun i : Fin F.length => evalPoly v₂ (F.get i)) := by
  classical
  set F := hormanderClosureAll D D L
  have hFdeg : ∀ p ∈ F, p.natDegree ≤ D := hormanderClosureAll_deg_le D D le_rfl L hL
  have hspec := hormanderClosureAll_spec D D L
  let Fd (d : ℕ) (v : Fin n → ℝ) : Fin F.length → Polynomial ℝ :=
    fun i => if (evalPoly v (F.get i)).natDegree ≤ d then evalPoly v (F.get i) else 0
  suffices hind : ∀ d : ℕ, d ≤ D → SameSignTable (Fd d v₁) (Fd d v₂) by
    have hD := hind D le_rfl
    have heq1 : Fd D v₁ = fun i => evalPoly v₁ (F.get i) := by
      ext i; dsimp only [Fd]
      have h1 : (evalPoly v₁ (F.get i)).natDegree ≤ D :=
        le_trans Polynomial.natDegree_map_le (hFdeg _ (List.get_mem F i))
      rw [if_pos h1]
    have heq2 : Fd D v₂ = fun i => evalPoly v₂ (F.get i) := by
      ext i; dsimp only [Fd]
      have h2 : (evalPoly v₂ (F.get i)).natDegree ≤ D :=
        le_trans Polynomial.natDegree_map_le (hFdeg _ (List.get_mem F i))
      rw [if_pos h2]
    rwa [heq1, heq2] at hD
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨0, Fin.elim0, Fin.elim0, fun a => a.elim0, fun a => a.elim0, ?_, ?_,
      fun _ j => j.elim0, fun i y₁ y₂ _ _ _ => ?_⟩
    · ext y; simp only [Set.range_eq_empty, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      rintro ⟨i, hne, hev⟩
      dsimp only [Fd] at hne hev
      split_ifs at hne hev with hd0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd0)] at hne hev
        rw [Polynomial.eval_C] at hev
        exact hne (by rw [hev, map_zero])
      · exact hne rfl
    · ext y; simp only [Set.range_eq_empty, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      rintro ⟨i, hne, hev⟩
      dsimp only [Fd] at hne hev
      split_ifs at hne hev with hd0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd0)] at hne hev
        rw [Polynomial.eval_C] at hev
        exact hne (by rw [hev, map_zero])
      · exact hne rfl
    · have hprop := evalPoly_eq_zero_iff_of_signVec D F hFdeg hs (List.get_mem F i)
      dsimp only [Fd]
      rw [hprop.2.1]
      split_ifs with hd0
      · have h1 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp (hprop.2.1 ▸ hd0))
        have h2 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hd0)
        rw [h1, h2, Polynomial.eval_C, Polynomial.eval_C]
        exact sign_coeff_eq_of_signVec_allCoeffs D F hs (List.get_mem F i) (Nat.zero_le D)
      · simp
  | succ d ih =>
    intro hdD
    obtain ⟨r, ξ₁, ξ₂, hξ₁, hξ₂, hR₁, hR₂, hSroot, hScell⟩ := ih (by omega)
    have hdegEq : ∀ i : Fin F.length,
        (evalPoly v₁ (F.get i)).natDegree = (evalPoly v₂ (F.get i)).natDegree := fun i =>
      (evalPoly_eq_zero_iff_of_signVec D F hFdeg hs (List.get_mem F i)).2.1
    have hneEq : ∀ i : Fin F.length,
        evalPoly v₁ (F.get i) ≠ 0 ↔ evalPoly v₂ (F.get i) ≠ 0 := fun i =>
      not_congr (evalPoly_eq_zero_iff_of_signVec D F hFdeg hs (List.get_mem F i)).1
    have hlcEq : ∀ i : Fin F.length,
        signOf (evalPoly v₁ (F.get i)).leadingCoeff =
        signOf (evalPoly v₂ (F.get i)).leadingCoeff := fun i =>
      (evalPoly_eq_zero_iff_of_signVec D F hFdeg hs (List.get_mem F i)).2.2
    -- 1. Matching signs of degree-(d+1) polynomials at all old roots ξ₁ j, ξ₂ j
    have hNewAtOld : ∀ (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∀ j : Fin r,
          signOf ((evalPoly v₁ (F.get i)).eval (ξ₁ j)) =
          signOf ((evalPoly v₂ (F.get i)).eval (ξ₂ j)) := by
      intro i hdi j
      have hmem1 : ξ₁ j ∈ Set.range ξ₁ := ⟨j, rfl⟩
      rw [hR₁] at hmem1
      obtain ⟨iq, hq_ne1, hq_root1⟩ := hmem1
      have hq_deg_le : (evalPoly v₁ (F.get iq)).natDegree ≤ d := by
        by_contra hgt; dsimp only [Fd] at hq_ne1; rw [if_neg hgt] at hq_ne1; exact hq_ne1 rfl
      dsimp only [Fd] at hq_ne1 hq_root1
      rw [if_pos hq_deg_le] at hq_ne1 hq_root1
      set dq := (evalPoly v₁ (F.get iq)).natDegree
      have hdq1 : 1 ≤ dq := by
        by_contra h0
        have hdq0 : dq = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdq0] at hq_ne1 hq_root1
        rw [Polynomial.eval_C] at hq_root1
        exact hq_ne1 (by rw [hq_root1, map_zero])
      have hq_root2 : (evalPoly v₂ (F.get iq)).eval (ξ₂ j) = 0 := by
        have h := hSroot iq j
        dsimp only [Fd] at h
        rw [if_pos hq_deg_le, if_pos ((hdegEq iq) ▸ hq_deg_le)] at h
        rw [hq_root1, signOf_eq_zero.mpr rfl] at h
        exact signOf_eq_zero.mp h.symm
      have hq_deg_F : dq ≤ (F.get iq).natDegree := Polynomial.natDegree_map_le
      have hp_deg_F : d + 1 ≤ (F.get i).natDegree := hdi ▸ Polynomial.natDegree_map_le
      have hrem_mem := (hspec dq hdq1 (by omega) (F.get i) (List.get_mem F i)).2
        (d + 1) (by omega) hdD hp_deg_F (F.get iq) (List.get_mem F iq) hq_deg_F
      obtain ⟨ir, hir⟩ := List.mem_iff_get.mp hrem_mem
      have hrem_deg1 : (evalPoly v₁ (F.get ir)).natDegree ≤ d := by
        have hlt := natDegree_pseudoRemAux_lt hdq1 (natDegree_truncPoly_le dq (F.get iq))
          (d + 1) (truncPoly (d + 1) (F.get i)) (natDegree_truncPoly_le (d + 1) (F.get i))
        rw [← hir] at hlt
        change (F.get ir).natDegree < dq at hlt
        have hmap : (evalPoly v₁ (F.get ir)).natDegree ≤ (F.get ir).natDegree :=
          Polynomial.natDegree_map_le
        omega
      have htr_p1 : evalPoly v₁ (truncPoly (d + 1) (F.get i)) = evalPoly v₁ (F.get i) :=
        evalPoly_truncPoly v₁ (d + 1) (F.get i) (le_of_eq hdi)
      have htr_p2 : evalPoly v₂ (truncPoly (d + 1) (F.get i)) = evalPoly v₂ (F.get i) :=
        evalPoly_truncPoly v₂ (d + 1) (F.get i) (le_of_eq ((hdegEq i).symm.trans hdi))
      have htr_q1 : evalPoly v₁ (truncPoly dq (F.get iq)) = evalPoly v₁ (F.get iq) :=
        evalPoly_truncPoly v₁ dq (F.get iq) le_rfl
      have htr_q2 : evalPoly v₂ (truncPoly dq (F.get iq)) = evalPoly v₂ (F.get iq) :=
        evalPoly_truncPoly v₂ dq (F.get iq) (le_of_eq (hdegEq iq).symm)
      have hlc1 : (evalPoly v₁ (F.get iq)).coeff dq ≠ 0 := by
        change (evalPoly v₁ (F.get iq)).leadingCoeff ≠ 0
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne1
      have hlc2 : (evalPoly v₂ (F.get iq)).coeff dq ≠ 0 := by
        have hq_ne2 : evalPoly v₂ (F.get iq) ≠ 0 := (hneEq iq).mp hq_ne1
        have hdeq : dq = (evalPoly v₂ (F.get iq)).natDegree := hdegEq iq
        rw [hdeq]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne2
      obtain ⟨c1, hc1, hev1⟩ :=
        eval_pseudoRemAux_at_root hq_root1 hlc1 (d + 1) (evalPoly v₁ (F.get i))
      obtain ⟨c2, hc2, hev2⟩ :=
        eval_pseudoRemAux_at_root hq_root2 hlc2 (d + 1) (evalPoly v₂ (F.get i))
      have hr1 : evalPoly v₁ (F.get ir) =
          pseudoRemAux dq (evalPoly v₁ (F.get iq)) (d + 1) (evalPoly v₁ (F.get i)) := by
        rw [hir, evalPoly, map_pseudoRemAux, ← evalPoly, ← evalPoly, htr_q1, htr_p1]
      have hr2 : evalPoly v₂ (F.get ir) =
          pseudoRemAux dq (evalPoly v₂ (F.get iq)) (d + 1) (evalPoly v₂ (F.get i)) := by
        rw [hir, evalPoly, map_pseudoRemAux, ← evalPoly, ← evalPoly, htr_q2, htr_p2]
      have hS := hSroot ir j
      dsimp only [Fd] at hS
      rw [if_pos hrem_deg1, if_pos ((hdegEq ir) ▸ hrem_deg1), hr1, hr2, hev1, hev2,
        signOf_mul_pos hc1, signOf_mul_pos hc2] at hS
      exact hS
    -- 2. Each degree d+1 poly has its derivative in F of degree d, so nonzero sign on cell k
    have hDerivIdx : ∀ i : Fin F.length, (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∃ id_ : Fin F.length,
          evalPoly v₁ (F.get id_) = (evalPoly v₁ (F.get i)).derivative ∧
          evalPoly v₂ (F.get id_) = (evalPoly v₂ (F.get i)).derivative ∧
          (evalPoly v₁ (F.get id_)).natDegree = d := by
      intro i hdi
      have hp_deg_F : d + 1 ≤ (F.get i).natDegree := hdi ▸ Polynomial.natDegree_map_le
      have hd_mem := (hspec (d + 1) (by omega) hdD (F.get i) (List.get_mem F i)).1 hp_deg_F
      obtain ⟨id_, hid_⟩ := List.mem_iff_get.mp hd_mem
      have h1 : evalPoly v₁ (F.get id_) = (evalPoly v₁ (F.get i)).derivative := by
        rw [hid_, evalPoly_derivative, evalPoly_truncPoly v₁ (d + 1) (F.get i) (le_of_eq hdi)]
      have h2 : evalPoly v₂ (F.get id_) = (evalPoly v₂ (F.get i)).derivative := by
        rw [hid_, evalPoly_derivative,
          evalPoly_truncPoly v₂ (d + 1) (F.get i) (le_of_eq ((hdegEq i).symm.trans hdi))]
      have hdeg_d : (evalPoly v₁ (F.get id_)).natDegree = d := by
        rw [h1, Polynomial.natDegree_derivative, hdi]; simp
      exact ⟨id_, h1, h2, hdeg_d⟩
    -- Helper: derivative of deg-(d+1) poly has constant nonzero sign on cell k, matching v₁ and v₂
    have hDerivSign : ∀ (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∀ k : Fin (r + 1),
          (∀ y, inCell ξ₁ k y → 0 < (evalPoly v₁ (F.get i)).derivative.eval y) ∧
          (∀ y, inCell ξ₂ k y → 0 < (evalPoly v₂ (F.get i)).derivative.eval y) ∨
          (∀ y, inCell ξ₁ k y → (evalPoly v₁ (F.get i)).derivative.eval y < 0) ∧
          (∀ y, inCell ξ₂ k y → (evalPoly v₂ (F.get i)).derivative.eval y < 0) := by
      intro i hdi k
      obtain ⟨id_, hd1, hd2, hdeg_d⟩ := hDerivIdx i hdi
      obtain ⟨y10, hy10⟩ := inCell_nonempty hξ₁ k
      obtain ⟨y20, hy20⟩ := inCell_nonempty hξ₂ k
      have hd1_ne : evalPoly v₁ (F.get id_) ≠ 0 := by
        intro h0
        rw [hd1] at h0
        have : (evalPoly v₁ (F.get i)).natDegree = 0 := by
          have := Polynomial.eq_C_of_derivative_eq_zero h0
          rw [this, Polynomial.natDegree_C]
        omega
      have hno1 : ∀ y, inCell ξ₁ k y → (evalPoly v₁ (F.get id_)).eval y ≠ 0 := by
        intro y hy hz
        have hmem : y ∈ Set.range ξ₁ := by
          rw [hR₁]
          refine ⟨id_, ?_, ?_⟩
          · dsimp only [Fd]; rw [if_pos (le_of_eq hdeg_d)]; exact hd1_ne
          · dsimp only [Fd]; rw [if_pos (le_of_eq hdeg_d)]; exact hz
        obtain ⟨j, rfl⟩ := hmem
        exact (inCell_iff_order hy hy20).2.1 j rfl
      have h10_ne := hno1 y10 hy10
      have hdeg_d2 : (evalPoly v₂ (F.get id_)).natDegree ≤ d := by
        rw [← hdegEq id_]; exact le_of_eq hdeg_d
      rcases lt_or_gt_of_ne h10_ne with hneg | hpos
      · right
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have hord := inCell_iff_order hy hy20
          have hord0 := inCell_iff_order hy10 hy20
          have h1 := hScell id_ y y20 hord.1 hord.2.1 hord.2.2
          have h2 := hScell id_ y10 y20 hord0.1 hord0.2.1 hord0.2.2
          dsimp only [Fd] at h1 h2
          rw [if_pos (le_of_eq hdeg_d), if_pos hdeg_d2] at h1 h2
          rw [← hd1, ← signOf_eq_neg, h1, ← h2, signOf_eq_neg]
          exact hneg
        · have hord := inCell_iff_order hy10 hy
          have h1 := hScell id_ y10 y hord.1 hord.2.1 hord.2.2
          dsimp only [Fd] at h1
          rw [if_pos (le_of_eq hdeg_d), if_pos hdeg_d2] at h1
          rw [← hd2, ← signOf_eq_neg, ← h1, signOf_eq_neg]
          exact hneg
      · left
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · have hord := inCell_iff_order hy hy20
          have hord0 := inCell_iff_order hy10 hy20
          have h1 := hScell id_ y y20 hord.1 hord.2.1 hord.2.2
          have h2 := hScell id_ y10 y20 hord0.1 hord0.2.1 hord0.2.2
          dsimp only [Fd] at h1 h2
          rw [if_pos (le_of_eq hdeg_d), if_pos hdeg_d2] at h1 h2
          rw [← hd1, ← signOf_eq_pos, h1, ← h2, signOf_eq_pos]
          exact hpos
        · have hord := inCell_iff_order hy10 hy
          have h1 := hScell id_ y10 y hord.1 hord.2.1 hord.2.2
          dsimp only [Fd] at h1
          rw [if_pos (le_of_eq hdeg_d), if_pos hdeg_d2] at h1
          rw [← hd2, ← signOf_eq_pos, ← h1, signOf_eq_pos]
          exact hpos
    -- 3. Left and right boundary signs match for every degree-(d+1) poly on every cell k
    have hBoundaryEq : ∀ (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∀ k : Fin (r + 1),
          cellLeftSign (evalPoly v₁ (F.get i)) ξ₁ k =
            cellLeftSign (evalPoly v₂ (F.get i)) ξ₂ k ∧
          cellRightSign (evalPoly v₁ (F.get i)) ξ₁ k =
            cellRightSign (evalPoly v₂ (F.get i)) ξ₂ k := by
      intro i hdi k
      constructor
      · unfold cellLeftSign
        split_ifs with hk
        · exact hNewAtOld i hdi ⟨k.val - 1, by omega⟩
        · unfold negInfSign
          rw [hdegEq i]
          rcases Nat.even_or_odd (evalPoly v₂ (F.get i)).natDegree with ⟨t, ht⟩ | ⟨t, ht⟩
          · have hpow : (-1 : ℝ) ^ (evalPoly v₂ (F.get i)).natDegree = 1 := by
              rw [ht, ← two_mul, pow_mul]; norm_num
            rw [hpow, one_mul, one_mul]; exact hlcEq i
          · have hpow : (-1 : ℝ) ^ (evalPoly v₂ (F.get i)).natDegree = -1 := by
              rw [ht, pow_add, pow_mul]; norm_num
            rw [hpow, neg_one_mul, neg_one_mul]
            have h := hlcEq i
            rcases lt_trichotomy (evalPoly v₁ (F.get i)).leadingCoeff 0 with h1 | h1 | h1
            · have h2 : (evalPoly v₂ (F.get i)).leadingCoeff < 0 :=
                signOf_eq_neg.mp (h.symm.trans (signOf_eq_neg.mpr h1))
              rw [signOf_eq_pos.mpr (by linarith), signOf_eq_pos.mpr (by linarith)]
            · have h2 : (evalPoly v₂ (F.get i)).leadingCoeff = 0 :=
                signOf_eq_zero.mp (h.symm.trans (signOf_eq_zero.mpr h1))
              rw [h1, h2]
            · have h2 : 0 < (evalPoly v₂ (F.get i)).leadingCoeff :=
                signOf_eq_pos.mp (h.symm.trans (signOf_eq_pos.mpr h1))
              rw [signOf_eq_neg.mpr (by linarith), signOf_eq_neg.mpr (by linarith)]
      · unfold cellRightSign
        split_ifs with hk
        · exact hNewAtOld i hdi ⟨k.val, hk⟩
        · exact hlcEq i
    -- 4. Matching root existence & uniqueness in cell k for every degree-(d+1) poly
    have hRootIff : ∀ (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∀ k : Fin (r + 1),
          (∃ y, inCell ξ₁ k y ∧ (evalPoly v₁ (F.get i)).eval y = 0) ↔
          (∃ y, inCell ξ₂ k y ∧ (evalPoly v₂ (F.get i)).eval y = 0) := by
      intro i hdi k
      have hp1 : evalPoly v₁ (F.get i) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hdi; omega
      have hp2 : evalPoly v₂ (F.get i) ≠ 0 := (hneEq i).mp hp1
      have hB := hBoundaryEq i hdi k
      rcases hDerivSign i hdi k with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · rw [exists_root_inCell_of_deriv_pos hξ₁ hp1 hd1,
            exists_root_inCell_of_deriv_pos hξ₂ hp2 hd2, hB.1, hB.2]
      · rw [exists_root_inCell_of_deriv_neg hξ₁ hp1 hd1,
            exists_root_inCell_of_deriv_neg hξ₂ hp2 hd2, hB.1, hB.2]
    have hRootUnique1 : ∀ (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∀ (k : Fin (r + 1)) {y a : ℝ}, inCell ξ₁ k y → inCell ξ₁ k a →
          (evalPoly v₁ (F.get i)).eval y = 0 → (evalPoly v₁ (F.get i)).eval a = 0 → y = a := by
      intro i hdi k y a hy ha hpy hpa
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hDerivSign i hdi k with ⟨hd1, _⟩ | ⟨hd1, _⟩
        · linarith [poly_strictMono_on_cell hd1 hy ha hlt]
        · linarith [poly_strictAnti_on_cell hd1 hy ha hlt]
      · rcases hDerivSign i hdi k with ⟨hd1, _⟩ | ⟨hd1, _⟩
        · linarith [poly_strictMono_on_cell hd1 ha hy hgt]
        · linarith [poly_strictAnti_on_cell hd1 ha hy hgt]
    have hRootUnique2 : ∀ (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 →
        ∀ (k : Fin (r + 1)) {y a : ℝ}, inCell ξ₂ k y → inCell ξ₂ k a →
          (evalPoly v₂ (F.get i)).eval y = 0 → (evalPoly v₂ (F.get i)).eval a = 0 → y = a := by
      intro i hdi k y a hy ha hpy hpa
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hDerivSign i hdi k with ⟨_, hd2⟩ | ⟨_, hd2⟩
        · linarith [poly_strictMono_on_cell hd2 hy ha hlt]
        · linarith [poly_strictAnti_on_cell hd2 hy ha hlt]
      · rcases hDerivSign i hdi k with ⟨_, hd2⟩ | ⟨_, hd2⟩
        · linarith [poly_strictMono_on_cell hd2 ha hy hgt]
        · linarith [poly_strictAnti_on_cell hd2 ha hy hgt]
    -- 5. Sign of degree-(d+1) poly `i₁` at root `η` of degree-(d+1) poly `i₂` in cell `k` matches!
    have hNewAtNew : ∀ (i₁ i₂ : Fin F.length),
        (evalPoly v₁ (F.get i₁)).natDegree = d + 1 →
        (evalPoly v₁ (F.get i₂)).natDegree = d + 1 →
        ∀ (k : Fin (r + 1)) {η₁ η₂ : ℝ},
          inCell ξ₁ k η₁ → (evalPoly v₁ (F.get i₂)).eval η₁ = 0 →
          inCell ξ₂ k η₂ → (evalPoly v₂ (F.get i₂)).eval η₂ = 0 →
          signOf ((evalPoly v₁ (F.get i₁)).eval η₁) =
          signOf ((evalPoly v₂ (F.get i₁)).eval η₂) := by
      intro i₁ i₂ hd1 hd2 k η₁ η₂ hη₁ hr1 hη₂ hr2
      have hp1_deg_F : d + 1 ≤ (F.get i₁).natDegree := hd1 ▸ Polynomial.natDegree_map_le
      have hp2_deg_F : d + 1 ≤ (F.get i₂).natDegree := hd2 ▸ Polynomial.natDegree_map_le
      have hrem_mem := (hspec (d + 1) (by omega) hdD (F.get i₁) (List.get_mem F i₁)).2
        (d + 1) le_rfl hdD hp1_deg_F (F.get i₂) (List.get_mem F i₂) hp2_deg_F
      obtain ⟨ir, hir⟩ := List.mem_iff_get.mp hrem_mem
      have hrem_deg : (evalPoly v₁ (F.get ir)).natDegree ≤ d := by
        have hlt := natDegree_pseudoRemAux_lt (dq := d + 1) (by omega)
          (natDegree_truncPoly_le (d + 1) (F.get i₂))
          (d + 1) (truncPoly (d + 1) (F.get i₁)) (natDegree_truncPoly_le (d + 1) (F.get i₁))
        rw [← hir] at hlt
        change (F.get ir).natDegree < d + 1 at hlt
        have hmap : (evalPoly v₁ (F.get ir)).natDegree ≤ (F.get ir).natDegree :=
          Polynomial.natDegree_map_le
        omega
      have hq_ne1 : evalPoly v₁ (F.get i₂) ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hd2; omega
      have hq_ne2 : evalPoly v₂ (F.get i₂) ≠ 0 := (hneEq i₂).mp hq_ne1
      have hlc1 : (evalPoly v₁ (F.get i₂)).coeff (d + 1) ≠ 0 := by
        rw [← hd2]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne1
      have hlc2 : (evalPoly v₂ (F.get i₂)).coeff (d + 1) ≠ 0 := by
        have hd2' : (evalPoly v₂ (F.get i₂)).natDegree = d + 1 := (hdegEq i₂).symm.trans hd2
        rw [← hd2']
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne2
      obtain ⟨c1, hc1, hev1⟩ := eval_pseudoRemAux_at_root hr1 hlc1 (d + 1) (evalPoly v₁ (F.get i₁))
      obtain ⟨c2, hc2, hev2⟩ := eval_pseudoRemAux_at_root hr2 hlc2 (d + 1) (evalPoly v₂ (F.get i₁))
      have hr_eq1 : evalPoly v₁ (F.get ir) =
          pseudoRemAux (d + 1) (evalPoly v₁ (F.get i₂)) (d + 1) (evalPoly v₁ (F.get i₁)) := by
        rw [hir, evalPoly, map_pseudoRemAux, ← evalPoly, ← evalPoly,
          evalPoly_truncPoly v₁ (d + 1) (F.get i₂) (le_of_eq hd2),
          evalPoly_truncPoly v₁ (d + 1) (F.get i₁) (le_of_eq hd1)]
      have hr_eq2 : evalPoly v₂ (F.get ir) =
          pseudoRemAux (d + 1) (evalPoly v₂ (F.get i₂)) (d + 1) (evalPoly v₂ (F.get i₁)) := by
        rw [hir, evalPoly, map_pseudoRemAux, ← evalPoly, ← evalPoly,
          evalPoly_truncPoly v₂ (d + 1) (F.get i₂) (le_of_eq ((hdegEq i₂).symm.trans hd2)),
          evalPoly_truncPoly v₂ (d + 1) (F.get i₁) (le_of_eq ((hdegEq i₁).symm.trans hd1))]
      have hord := inCell_iff_order hη₁ hη₂
      have hS := hScell ir η₁ η₂ hord.1 hord.2.1 hord.2.2
      dsimp only [Fd] at hS
      rw [if_pos hrem_deg, if_pos ((hdegEq ir) ▸ hrem_deg), hr_eq1, hr_eq2, hev1, hev2,
        signOf_mul_pos hc1, signOf_mul_pos hc2] at hS
      exact hS
    -- 6. Build the order-preserving bijection between the new finite root sets!
    let S₁ : Set ℝ :=
      {y : ℝ | ∃ i : Fin F.length, Fd (d + 1) v₁ i ≠ 0 ∧ (Fd (d + 1) v₁ i).eval y = 0}
    let S₂ : Set ℝ :=
      {y : ℝ | ∃ i : Fin F.length, Fd (d + 1) v₂ i ≠ 0 ∧ (Fd (d + 1) v₂ i).eval y = 0}
    have hS1_fin : S₁.Finite := by
      have hsub : S₁ ⊆
          ⋃ i : Fin F.length, {y : ℝ | Fd (d + 1) v₁ i ≠ 0 ∧ (Fd (d + 1) v₁ i).eval y = 0} :=
        fun y ⟨i, h⟩ => Set.mem_iUnion.mpr ⟨i, h⟩
      refine (Set.finite_iUnion fun i => ?_).subset hsub
      by_cases h0 : Fd (d + 1) v₁ i = 0
      · simp [h0]
      · refine (Fd (d + 1) v₁ i).roots.toFinset.finite_toSet.subset fun y ⟨_, hy⟩ => ?_
        simp [Polynomial.mem_roots h0, hy]
    have hS2_fin : S₂.Finite := by
      have hsub : S₂ ⊆
          ⋃ i : Fin F.length, {y : ℝ | Fd (d + 1) v₂ i ≠ 0 ∧ (Fd (d + 1) v₂ i).eval y = 0} :=
        fun y ⟨i, h⟩ => Set.mem_iUnion.mpr ⟨i, h⟩
      refine (Set.finite_iUnion fun i => ?_).subset hsub
      by_cases h0 : Fd (d + 1) v₂ i = 0
      · simp [h0]
      · refine (Fd (d + 1) v₂ i).roots.toFinset.finite_toSet.subset fun y ⟨_, hy⟩ => ?_
        simp [Polynomial.mem_roots h0, hy]
    -- Relation `Match y₁ y₂` between `S₁` and `S₂`:
    let Match (y₁ y₂ : ℝ) : Prop :=
      (∃ j : Fin r, y₁ = ξ₁ j ∧ y₂ = ξ₂ j) ∨
      (∃ (k : Fin (r + 1)) (i : Fin F.length), (evalPoly v₁ (F.get i)).natDegree = d + 1 ∧
        inCell ξ₁ k y₁ ∧ (evalPoly v₁ (F.get i)).eval y₁ = 0 ∧
        inCell ξ₂ k y₂ ∧ (evalPoly v₂ (F.get i)).eval y₂ = 0)
    -- Every y₁ ∈ S₁ has a y₂ ∈ S₂ with Match y₁ y₂
    have hMatch_ex1 : ∀ y₁ ∈ S₁, ∃ y₂ ∈ S₂, Match y₁ y₂ := by
      intro y₁ hy₁
      by_cases hold : ∃ j : Fin r, y₁ = ξ₁ j
      · obtain ⟨j, rfl⟩ := hold
        have hmem2 : ξ₂ j ∈ Set.range ξ₂ := ⟨j, rfl⟩
        rw [hR₂] at hmem2
        obtain ⟨i, hi_ne, hi_ev⟩ := hmem2
        have hle : (evalPoly v₂ (F.get i)).natDegree ≤ d := by
          by_contra hgt; dsimp only [Fd] at hi_ne; rw [if_neg hgt] at hi_ne; exact hi_ne rfl
        dsimp only [Fd] at hi_ne hi_ev; rw [if_pos hle] at hi_ne hi_ev
        refine ⟨ξ₂ j, ⟨i, ?_, ?_⟩, Or.inl ⟨j, rfl, rfl⟩⟩
        · dsimp only [Fd]; rw [if_pos (Nat.le_succ_of_le hle)]; exact hi_ne
        · dsimp only [Fd]; rw [if_pos (Nat.le_succ_of_le hle)]; exact hi_ev
      · obtain ⟨i, hi_ne, hi_ev⟩ := hy₁
        have hle1 : (evalPoly v₁ (F.get i)).natDegree ≤ d + 1 := by
          by_contra hgt; dsimp only [Fd] at hi_ne; rw [if_neg hgt] at hi_ne; exact hi_ne rfl
        dsimp only [Fd] at hi_ne hi_ev; rw [if_pos hle1] at hi_ne hi_ev
        have hdeg_i : (evalPoly v₁ (F.get i)).natDegree = d + 1 := by
          by_contra hne
          have hle : (evalPoly v₁ (F.get i)).natDegree ≤ d := by omega
          have hmem1 : y₁ ∈ Set.range ξ₁ := by
            rw [hR₁]
            refine ⟨i, ?_, ?_⟩
            · dsimp only [Fd]; rw [if_pos hle]; exact hi_ne
            · dsimp only [Fd]; rw [if_pos hle]; exact hi_ev
          exact hold (let ⟨j, hj⟩ := hmem1; ⟨j, hj.symm⟩)
        obtain ⟨k, hk, _⟩ := exists_unique_inCell hξ₁ (fun j h => hold ⟨j, h⟩)
        obtain ⟨y₂, hy₂_cell, hy₂_ev⟩ := (hRootIff i hdeg_i k).mp ⟨y₁, hk, hi_ev⟩
        have hi_ne2 : evalPoly v₂ (F.get i) ≠ 0 := (hneEq i).mp hi_ne
        have hle2 : (evalPoly v₂ (F.get i)).natDegree ≤ d + 1 := (hdegEq i) ▸ hle1
        refine ⟨y₂, ⟨i, ?_, ?_⟩, Or.inr ⟨k, i, hdeg_i, hk, hi_ev, hy₂_cell, hy₂_ev⟩⟩
        · dsimp only [Fd]; rw [if_pos hle2]; exact hi_ne2
        · dsimp only [Fd]; rw [if_pos hle2]; exact hy₂_ev
    -- Every y₂ ∈ S₂ has a y₁ ∈ S₁ with Match y₁ y₂
    have hMatch_ex2 : ∀ y₂ ∈ S₂, ∃ y₁ ∈ S₁, Match y₁ y₂ := by
      intro y₂ hy₂
      by_cases hold : ∃ j : Fin r, y₂ = ξ₂ j
      · obtain ⟨j, rfl⟩ := hold
        have hmem1 : ξ₁ j ∈ Set.range ξ₁ := ⟨j, rfl⟩
        rw [hR₁] at hmem1
        obtain ⟨i, hi_ne, hi_ev⟩ := hmem1
        have hle : (evalPoly v₁ (F.get i)).natDegree ≤ d := by
          by_contra hgt; dsimp only [Fd] at hi_ne; rw [if_neg hgt] at hi_ne; exact hi_ne rfl
        dsimp only [Fd] at hi_ne hi_ev; rw [if_pos hle] at hi_ne hi_ev
        refine ⟨ξ₁ j, ⟨i, ?_, ?_⟩, Or.inl ⟨j, rfl, rfl⟩⟩
        · dsimp only [Fd]; rw [if_pos (Nat.le_succ_of_le hle)]; exact hi_ne
        · dsimp only [Fd]; rw [if_pos (Nat.le_succ_of_le hle)]; exact hi_ev
      · obtain ⟨i, hi_ne, hi_ev⟩ := hy₂
        have hle2 : (evalPoly v₂ (F.get i)).natDegree ≤ d + 1 := by
          by_contra hgt; dsimp only [Fd] at hi_ne; rw [if_neg hgt] at hi_ne; exact hi_ne rfl
        dsimp only [Fd] at hi_ne hi_ev; rw [if_pos hle2] at hi_ne hi_ev
        have hdeg_i : (evalPoly v₁ (F.get i)).natDegree = d + 1 := by
          rw [hdegEq i]
          by_contra hne
          have hle : (evalPoly v₂ (F.get i)).natDegree ≤ d := by omega
          have hmem2 : y₂ ∈ Set.range ξ₂ := by
            rw [hR₂]
            refine ⟨i, ?_, ?_⟩
            · dsimp only [Fd]; rw [if_pos hle]; exact hi_ne
            · dsimp only [Fd]; rw [if_pos hle]; exact hi_ev
          exact hold (let ⟨j, hj⟩ := hmem2; ⟨j, hj.symm⟩)
        obtain ⟨k, hk, _⟩ := exists_unique_inCell hξ₂ (fun j h => hold ⟨j, h⟩)
        obtain ⟨y₁, hy₁_cell, hy₁_ev⟩ := (hRootIff i hdeg_i k).mpr ⟨y₂, hk, hi_ev⟩
        have hi_ne1 : evalPoly v₁ (F.get i) ≠ 0 := (hneEq i).mpr hi_ne
        have hle1 : (evalPoly v₁ (F.get i)).natDegree ≤ d + 1 := by omega
        refine ⟨y₁, ⟨i, ?_, ?_⟩, Or.inr ⟨k, i, hdeg_i, hy₁_cell, hy₁_ev, hk, hi_ev⟩⟩
        · dsimp only [Fd]; rw [if_pos hle1]; exact hi_ne1
        · dsimp only [Fd]; rw [if_pos hle1]; exact hy₁_ev
    -- Match strictly preserves `<` in BOTH directions!
    have hMatch_lt : ∀ {a₁ a₂ b₁ b₂ : ℝ}, Match a₁ a₂ → Match b₁ b₂ → (a₁ < b₁ ↔ a₂ < b₂) := by
      intro a₁ a₂ b₁ b₂ ha hb
      rcases ha with ⟨ja, rfl, rfl⟩ | ⟨ka, ia, hdia, hka1, hia1, hka2, hia2⟩ <;>
      rcases hb with ⟨jb, rfl, rfl⟩ | ⟨kb, ib, hdib, hkb1, hib1, hkb2, hib2⟩
      · exact ⟨fun h => hξ₂ (hξ₁.lt_iff_lt.mp h), fun h => hξ₁ (hξ₂.lt_iff_lt.mp h)⟩
      · by_cases hjk : ja.val < kb.val
        · exact ⟨fun _ => hkb2.1 ja hjk, fun _ => hkb1.1 ja hjk⟩
        · have h1 := hkb1.2 ja (by omega); have h2 := hkb2.2 ja (by omega)
          exact ⟨fun h => by linarith, fun h => by linarith⟩
      · by_cases hjk : jb.val < ka.val
        · have h1 := hka1.1 jb hjk; have h2 := hka2.1 jb hjk
          exact ⟨fun h => by linarith, fun h => by linarith⟩
        · exact ⟨fun _ => hka2.2 jb (by omega), fun _ => hka1.2 jb (by omega)⟩
      · by_cases hkeq : ka = kb
        · subst hkeq
          have hsign := hNewAtNew ia ib hdia hdib ka hkb1 hib1 hkb2 hib2
          rcases hDerivSign ia hdia ka with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
          · have h1 : a₁ < b₁ ↔ 0 < (evalPoly v₁ (F.get ia)).eval b₁ := by
              constructor
              · intro hlt; rw [← hia1]; exact poly_strictMono_on_cell hd1 hka1 hkb1 hlt
              · intro hpos
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
                · linarith
                · linarith [poly_strictMono_on_cell hd1 hkb1 hka1 hgt]
            have h2 : a₂ < b₂ ↔ 0 < (evalPoly v₂ (F.get ia)).eval b₂ := by
              constructor
              · intro hlt; rw [← hia2]; exact poly_strictMono_on_cell hd2 hka2 hkb2 hlt
              · intro hpos
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
                · linarith
                · linarith [poly_strictMono_on_cell hd2 hkb2 hka2 hgt]
            rw [h1, h2, ← signOf_eq_pos, ← signOf_eq_pos, hsign]
          · have h1 : a₁ < b₁ ↔ (evalPoly v₁ (F.get ia)).eval b₁ < 0 := by
              constructor
              · intro hlt; rw [← hia1]; exact poly_strictAnti_on_cell hd1 hka1 hkb1 hlt
              · intro hneg
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
                · linarith
                · linarith [poly_strictAnti_on_cell hd1 hkb1 hka1 hgt]
            have h2 : a₂ < b₂ ↔ (evalPoly v₂ (F.get ia)).eval b₂ < 0 := by
              constructor
              · intro hlt; rw [← hia2]; exact poly_strictAnti_on_cell hd2 hka2 hkb2 hlt
              · intro hneg
                by_contra hge
                rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
                · linarith
                · linarith [poly_strictAnti_on_cell hd2 hkb2 hka2 hgt]
            rw [h1, h2, ← signOf_eq_neg, ← signOf_eq_neg, hsign]
        · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkeq) with hlt | hgt
          · let j : Fin r := ⟨ka.val, by omega⟩
            have ha1 := hka1.2 j (le_refl _); have hb1 := hkb1.1 j hlt
            have ha2 := hka2.2 j (le_refl _); have hb2 := hkb2.1 j hlt
            exact ⟨fun _ => lt_trans ha2 hb2, fun _ => lt_trans ha1 hb1⟩
          · let j : Fin r := ⟨kb.val, by omega⟩
            have ha1 := hka1.1 j hgt; have hb1 := hkb1.2 j (le_refl _)
            have ha2 := hka2.1 j hgt; have hb2 := hkb2.2 j (le_refl _)
            exact ⟨fun h => by linarith, fun h => by linarith⟩
    have hMatch_eq : ∀ {a₁ a₂ b₁ b₂ : ℝ}, Match a₁ a₂ → Match b₁ b₂ → (a₁ = b₁ ↔ a₂ = b₂) := by
      intro a₁ a₂ b₁ b₂ ha hb
      constructor
      · intro h; subst h
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact lt_irrefl a₁ ((hMatch_lt ha hb).mpr hlt)
        · exact lt_irrefl a₁ ((hMatch_lt hb ha).mpr hgt)
      · intro h; subst h
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact lt_irrefl a₂ ((hMatch_lt ha hb).mp hlt)
        · exact lt_irrefl a₂ ((hMatch_lt hb ha).mp hgt)
    -- Match preserves signs of ALL polynomials in Fd (d + 1)!
    have hMatch_sign : ∀ (i : Fin F.length) {y₁ y₂ : ℝ}, Match y₁ y₂ →
        signOf ((Fd (d + 1) v₁ i).eval y₁) = signOf ((Fd (d + 1) v₂ i).eval y₂) := by
      intro i y₁ y₂ hm
      dsimp only [Fd]
      rw [hdegEq i]
      split_ifs with hle
      · by_cases hdi : (evalPoly v₁ (F.get i)).natDegree = d + 1
        · rcases hm with ⟨j, rfl, rfl⟩ | ⟨k, i₂, hdi₂, hk1, hr1, hk2, hr2⟩
          · exact hNewAtOld i hdi j
          · exact hNewAtNew i i₂ hdi hdi₂ k hk1 hr1 hk2 hr2
        · have hle_d : (evalPoly v₁ (F.get i)).natDegree ≤ d := by
            have := hdegEq i; omega
          rcases hm with ⟨j, rfl, rfl⟩ | ⟨k, _, _, hk1, _, hk2, _⟩
          · have h := hSroot i j
            dsimp only [Fd] at h
            rw [if_pos hle_d, if_pos ((hdegEq i) ▸ hle_d)] at h
            exact h
          · have hord := inCell_iff_order hk1 hk2
            have h := hScell i y₁ y₂ hord.1 hord.2.1 hord.2.2
            dsimp only [Fd] at h
            rw [if_pos hle_d, if_pos ((hdegEq i) ▸ hle_d)] at h
            exact h
      · simp
    -- Convert `S₁`, `S₂` to sorted tuples `ξ₁', ξ₂' : Fin r' → ℝ`
    let FS₁ : Finset ℝ := hS1_fin.toFinset
    let FS₂ : Finset ℝ := hS2_fin.toFinset
    have hMatch_ex1' := hMatch_ex1
    choose f hfS₂ hfM using hMatch_ex1'
    have hf_inj : Set.InjOn (fun x => if hx : x ∈ S₁ then f x hx else 0) FS₁ := by
      intro x hx y hy hEq
      have hx' : x ∈ S₁ := hS1_fin.mem_toFinset.mp hx
      have hy' : y ∈ S₁ := hS1_fin.mem_toFinset.mp hy
      simp only [hx', hy', ↓reduceDIte] at hEq
      exact (hMatch_eq (hfM x hx') (hfM y hy')).mpr hEq
    have hf_img : FS₁.image (fun x => if hx : x ∈ S₁ then f x hx else 0) = FS₂ := by
      ext y₂
      rw [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ S₁ := hS1_fin.mem_toFinset.mp hx
        simp only [hx', ↓reduceDIte]
        exact hS2_fin.mem_toFinset.mpr (hfS₂ x hx')
      · intro hy₂
        have hy₂' : y₂ ∈ S₂ := hS2_fin.mem_toFinset.mp hy₂
        obtain ⟨x, hx, hmx⟩ := hMatch_ex2 y₂ hy₂'
        refine ⟨x, hS1_fin.mem_toFinset.mpr hx, ?_⟩
        simp only [hx, ↓reduceDIte]
        exact (hMatch_eq (hfM x hx) hmx).mp rfl
    have hcard_eq : FS₁.card = FS₂.card := by
      rw [← hf_img, Finset.card_image_of_injOn hf_inj]
    set r' := FS₁.card
    let e₁ : Fin r' ↪o ℝ := FS₁.orderEmbOfFin rfl
    let e₂ : Fin r' ↪o ℝ := FS₂.orderEmbOfFin hcard_eq.symm
    let ξ₁' : Fin r' → ℝ := e₁
    let ξ₂' : Fin r' → ℝ := e₂
    have hR₁' : Set.range ξ₁' = S₁ := by
      rw [Finset.range_orderEmbOfFin]; exact hS1_fin.coe_toFinset
    have hR₂' : Set.range ξ₂' = S₂ := by
      rw [Finset.range_orderEmbOfFin]; exact hS2_fin.coe_toFinset
    have hM_fin : ∀ j : Fin r', Match (ξ₁' j) (ξ₂' j) := by
      have hg_ex : ∀ j : Fin r', ∃ j₂ : Fin r', Match (ξ₁' j) (ξ₂' j₂) := by
        intro j
        have h1 : ξ₁' j ∈ S₁ := hR₁' ▸ ⟨j, rfl⟩
        obtain ⟨y₂, hy₂, hmy⟩ := hMatch_ex1 _ h1
        rw [← hR₂'] at hy₂
        obtain ⟨j₂, rfl⟩ := hy₂
        exact ⟨j₂, hmy⟩
      choose g hg using hg_ex
      have hg_mono : StrictMono g := by
        intro a b hab
        have hlt1 : ξ₁' a < ξ₁' b := e₁.strictMono hab
        have hlt2 : ξ₂' (g a) < ξ₂' (g b) := (hMatch_lt (hg a) (hg b)).mp hlt1
        exact e₂.strictMono.lt_iff_lt.mp hlt2
      have hg_id : ∀ j : Fin r', g j = j := by
        have hge : ∀ k : ℕ, ∀ (hk : k < r'), k ≤ (g ⟨k, hk⟩).val := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ k ih =>
            intro hk
            have hlt := hg_mono (Fin.lt_def.mpr
              (show (⟨k, by omega⟩ : Fin r').val < (⟨k + 1, hk⟩ : Fin r').val by dsimp; omega))
            have := ih (by omega)
            have : (g ⟨k, by omega⟩).val < (g ⟨k + 1, hk⟩).val := Fin.lt_def.mp hlt
            omega
        have hle : ∀ t : ℕ, ∀ (j : Fin r'), r' - 1 - j.val = t → (g j).val ≤ j.val := by
          intro t
          induction t with
          | zero => intro j hj; have := (g j).isLt; omega
          | succ t ih =>
            intro j hj
            have hj1 : j.val + 1 < r' := by omega
            have hlt := hg_mono (Fin.lt_def.mpr
              (show j.val < (⟨j.val + 1, hj1⟩ : Fin r').val by dsimp; omega))
            have hrec := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
            have hlt_v : (g j).val < (g ⟨j.val + 1, hj1⟩).val := Fin.lt_def.mp hlt
            dsimp at hrec
            omega
        intro j
        ext
        exact le_antisymm (hle (r' - 1 - j.val) j rfl) (hge j.val j.isLt)
      intro j
      simpa [hg_id j] using hg j
    refine ⟨r', ξ₁', ξ₂', e₁.strictMono, e₂.strictMono, hR₁', hR₂',
      fun i j => hMatch_sign i (hM_fin j), fun i y₁ y₂ hord hy₁_ne hy₂_ne => ?_⟩
    have hold_in_S1 : ∀ j : Fin r, ∃ j' : Fin r', ξ₁' j' = ξ₁ j ∧ ξ₂' j' = ξ₂ j := by
      intro j
      have h1 : ξ₁ j ∈ S₁ := by
        have hmem : ξ₁ j ∈ Set.range ξ₁ := ⟨j, rfl⟩
        rw [hR₁] at hmem
        obtain ⟨i0, hi0_ne, hi0_ev⟩ := hmem
        have hle0 : (evalPoly v₁ (F.get i0)).natDegree ≤ d := by
          by_contra hgt; dsimp only [Fd] at hi0_ne; rw [if_neg hgt] at hi0_ne; exact hi0_ne rfl
        dsimp only [Fd] at hi0_ne hi0_ev; rw [if_pos hle0] at hi0_ne hi0_ev
        refine ⟨i0, ?_, ?_⟩
        · dsimp only [Fd]; rw [if_pos (Nat.le_succ_of_le hle0)]; exact hi0_ne
        · dsimp only [Fd]; rw [if_pos (Nat.le_succ_of_le hle0)]; exact hi0_ev
      rw [← hR₁'] at h1
      obtain ⟨j', hj'⟩ := h1
      refine ⟨j', hj', ?_⟩
      have hM1 := hM_fin j'
      rw [hj'] at hM1
      exact ((hMatch_eq hM1 (Or.inl ⟨j, rfl, rfl⟩)).mp rfl)
    have hy1_not_old : ∀ j : Fin r, y₁ ≠ ξ₁ j := fun j h => by
      obtain ⟨j', hj', _⟩ := hold_in_S1 j; exact hy₁_ne j' (h.trans hj'.symm)
    have hy2_not_old : ∀ j : Fin r, y₂ ≠ ξ₂ j := fun j h => by
      obtain ⟨j', _, hj'⟩ := hold_in_S1 j; exact hy₂_ne j' (h.trans hj'.symm)
    have hold_ord : ∀ j : Fin r, y₁ < ξ₁ j ↔ y₂ < ξ₂ j := fun j => by
      obtain ⟨j', h1, h2⟩ := hold_in_S1 j
      rw [← h1, ← h2]; exact hord j'
    dsimp only [Fd]
    rw [hdegEq i]
    split_ifs with hle
    · by_cases hdi : (evalPoly v₁ (F.get i)).natDegree = d + 1
      · obtain ⟨k, hk1, _⟩ := exists_unique_inCell hξ₁ hy1_not_old
        have hk2 : inCell ξ₂ k y₂ := by
          refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · have h1 := hk1.1 j hj
            have hnot : ¬ (y₂ < ξ₂ j) := fun h => by linarith [(hold_ord j).mpr h]
            exact lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (hy2_not_old j))
          · exact (hold_ord j).mp (hk1.2 j hj)
        have hp1 : evalPoly v₁ (F.get i) ≠ 0 := by
          intro h0; rw [h0, Polynomial.natDegree_zero] at hdi; omega
        have hp2 : evalPoly v₂ (F.get i) ≠ 0 := (hneEq i).mp hp1
        by_cases hhas : ∃ η₁, inCell ξ₁ k η₁ ∧ (evalPoly v₁ (F.get i)).eval η₁ = 0
        · obtain ⟨η₁, hη₁_cell, hη₁_ev⟩ := hhas
          obtain ⟨η₂, hη₂_cell, hη₂_ev⟩ := (hRootIff i hdi k).mp ⟨η₁, hη₁_cell, hη₁_ev⟩
          have hη1_S : η₁ ∈ S₁ := by
            refine ⟨i, ?_, ?_⟩
            · dsimp only [Fd]; rw [if_pos (le_of_eq hdi)]; exact hp1
            · dsimp only [Fd]; rw [if_pos (le_of_eq hdi)]; exact hη₁_ev
          rw [← hR₁'] at hη1_S
          obtain ⟨j', hj'1⟩ := hη1_S
          have hj'2 : ξ₂' j' = η₂ := by
            have hM1 := hM_fin j'
            rw [hj'1] at hM1
            exact (hMatch_eq hM1 (Or.inr ⟨k, i, hdi, hη₁_cell, hη₁_ev, hη₂_cell, hη₂_ev⟩)).mp rfl
          have hy_cmp : y₁ < η₁ ↔ y₂ < η₂ := by rw [← hj'1, ← hj'2]; exact hord j'
          have hy1_ne_η : y₁ ≠ η₁ := fun h => hy₁_ne j' (h.trans hj'1.symm)
          have hy2_ne_η : y₂ ≠ η₂ := fun h => hy₂_ne j' (h.trans hj'2.symm)
          rcases hDerivSign i hdi k with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
          · rcases lt_or_gt_of_ne hy1_ne_η with hlt1 | hgt1
            · have hlt2 := hy_cmp.mp hlt1
              have h1 : (evalPoly v₁ (F.get i)).eval y₁ < 0 := by
                rw [← hη₁_ev]; exact poly_strictMono_on_cell hd1 hk1 hη₁_cell hlt1
              have h2 : (evalPoly v₂ (F.get i)).eval y₂ < 0 := by
                rw [← hη₂_ev]; exact poly_strictMono_on_cell hd2 hk2 hη₂_cell hlt2
              rw [signOf_eq_neg.mpr h1, signOf_eq_neg.mpr h2]
            · have hgt2 : η₂ < y₂ :=
                lt_of_le_of_ne (not_lt.mp (fun h => by linarith [hy_cmp.mpr h])) (Ne.symm hy2_ne_η)
              have h1 : 0 < (evalPoly v₁ (F.get i)).eval y₁ := by
                rw [← hη₁_ev]; exact poly_strictMono_on_cell hd1 hη₁_cell hk1 hgt1
              have h2 : 0 < (evalPoly v₂ (F.get i)).eval y₂ := by
                rw [← hη₂_ev]; exact poly_strictMono_on_cell hd2 hη₂_cell hk2 hgt2
              rw [signOf_eq_pos.mpr h1, signOf_eq_pos.mpr h2]
          · rcases lt_or_gt_of_ne hy1_ne_η with hlt1 | hgt1
            · have hlt2 := hy_cmp.mp hlt1
              have h1 : 0 < (evalPoly v₁ (F.get i)).eval y₁ := by
                rw [← hη₁_ev]; exact poly_strictAnti_on_cell hd1 hk1 hη₁_cell hlt1
              have h2 : 0 < (evalPoly v₂ (F.get i)).eval y₂ := by
                rw [← hη₂_ev]; exact poly_strictAnti_on_cell hd2 hk2 hη₂_cell hlt2
              rw [signOf_eq_pos.mpr h1, signOf_eq_pos.mpr h2]
            · have hgt2 : η₂ < y₂ :=
                lt_of_le_of_ne (not_lt.mp (fun h => by linarith [hy_cmp.mpr h])) (Ne.symm hy2_ne_η)
              have h1 : (evalPoly v₁ (F.get i)).eval y₁ < 0 := by
                rw [← hη₁_ev]; exact poly_strictAnti_on_cell hd1 hη₁_cell hk1 hgt1
              have h2 : (evalPoly v₂ (F.get i)).eval y₂ < 0 := by
                rw [← hη₂_ev]; exact poly_strictAnti_on_cell hd2 hη₂_cell hk2 hgt2
              rw [signOf_eq_neg.mpr h1, signOf_eq_neg.mpr h2]
        · have hno1 : ∀ y, inCell ξ₁ k y → (evalPoly v₁ (F.get i)).eval y ≠ 0 :=
            fun y hy hz => hhas ⟨y, hy, hz⟩
          have hno2 : ∀ y, inCell ξ₂ k y → (evalPoly v₂ (F.get i)).eval y ≠ 0 :=
            fun y hy hz => hhas ((hRootIff i hdi k).mpr ⟨y, hy, hz⟩)
          have hB := (hBoundaryEq i hdi k).1
          rcases hDerivSign i hdi k with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
          · rw [sign_inCell_no_root_of_deriv_pos hξ₁ hp1 hd1 hno1 hk1,
                sign_inCell_no_root_of_deriv_pos hξ₂ hp2 hd2 hno2 hk2, hB]
          · rw [sign_inCell_no_root_of_deriv_neg hξ₁ hp1 hd1 hno1 hk1,
                sign_inCell_no_root_of_deriv_neg hξ₂ hp2 hd2 hno2 hk2, hB]
      · have hle_d : (evalPoly v₁ (F.get i)).natDegree ≤ d := by
          have := hdegEq i; omega
        have h := hScell i y₁ y₂ hold_ord hy1_not_old hy2_not_old
        dsimp only [Fd] at h
        rw [if_pos hle_d, if_pos ((hdegEq i) ▸ hle_d)] at h
        exact h
    · simp

/-! ### Converting `MvPolynomial (Fin (n + 1)) ℤ` to `Polynomial (MvPolynomial (Fin n) ℤ)` -/

/-- View a polynomial in `n + 1` variables as a univariate polynomial in the last variable
with coefficients in `MvPolynomial (Fin n) ℤ`. -/
def toUniLast {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℤ) :
    Polynomial (MvPolynomial (Fin n) ℤ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Fin.snoc (fun i : Fin n => Polynomial.C (MvPolynomial.X i)) Polynomial.X) p

lemma eval_evalPoly_toUniLast {n : ℕ} (v : Fin n → ℝ) (y : ℝ)
    (p : MvPolynomial (Fin (n + 1)) ℤ) :
    (evalPoly v (toUniLast p)).eval y = evalMv (Fin.snoc v y) p := by
  unfold evalPoly toUniLast evalMv evalMvHom
  -- Both sides are ring homomorphisms `MvPolynomial (Fin (n+1)) ℤ →+* ℝ`!
  let lhs : MvPolynomial (Fin (n + 1)) ℤ →+* ℝ :=
    (Polynomial.evalRingHom y).comp
      ((Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v)).comp
        (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          (Fin.snoc (fun i : Fin n => Polynomial.C (MvPolynomial.X i)) Polynomial.X)))
  let rhs : MvPolynomial (Fin (n + 1)) ℤ →+* ℝ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.snoc v y)
  change lhs p = rhs p
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [lhs, rhs]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [lhs, rhs]
      · intro j; simp [lhs, rhs]
  rw [heq]

/-- **COHEN–HÖRMANDER QUANTIFIER ELIMINATION (`rcf_elim_one`)**:
Eliminate a single existential real quantifier from any `QFForm (n + 1)`. -/
theorem rcf_elim_one {n : ℕ} (φ : QFForm (n + 1)) :
    ∃ ψ : QFForm n, ∀ v : Fin n → ℝ, (∃ y : ℝ, φ.eval (Fin.snoc v y)) ↔ ψ.eval v := by
  let L : List (Polynomial (MvPolynomial (Fin n) ℤ)) := φ.atoms.map toUniLast
  let D : ℕ := L.foldr (fun p m => max p.natDegree m) 0
  have hL : ∀ p ∈ L, p.natDegree ≤ D := by
    have hfold : ∀ (M : List (Polynomial (MvPolynomial (Fin n) ℤ))) p,
        p ∈ M → p.natDegree ≤ M.foldr (fun q m => max q.natDegree m) 0 := by
      intro M
      induction M with
      | nil => intro p hp; simp at hp
      | cons q rest ih =>
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_max_left _ _
        · exact le_trans (ih p hp') (le_max_right _ _)
    exact hfold L
  let F := hormanderClosureAll D D L
  let C := allCoeffs D F
  obtain ⟨ψ, hψ⟩ := QFForm.of_signVec_invariant C (fun v => ∃ y : ℝ, φ.eval (Fin.snoc v y))
    (fun v₁ v₂ hs => by
      have hST := hormander_sameSignTable D L hL hs
      obtain ⟨r, ξ₁, ξ₂, hξ₁, hξ₂, _, _, hSroot, hScell⟩ := hST
      have hdir : ∀ (a₁ a₂ : Fin n → ℝ)
          (r' : ℕ) (η₁ η₂ : Fin r' → ℝ),
          StrictMono η₁ → StrictMono η₂ →
          (∀ (i : Fin F.length) (j : Fin r'),
            signOf ((evalPoly a₁ (F.get i)).eval (η₁ j)) =
            signOf ((evalPoly a₂ (F.get i)).eval (η₂ j))) →
          (∀ (i : Fin F.length) (y₁ y₂ : ℝ),
            (∀ j : Fin r', y₁ < η₁ j ↔ y₂ < η₂ j) →
            (∀ j : Fin r', y₁ ≠ η₁ j) → (∀ j : Fin r', y₂ ≠ η₂ j) →
            signOf ((evalPoly a₁ (F.get i)).eval y₁) =
            signOf ((evalPoly a₂ (F.get i)).eval y₂)) →
          (∃ y : ℝ, φ.eval (Fin.snoc a₁ y)) → (∃ y : ℝ, φ.eval (Fin.snoc a₂ y)) := by
        intro a₁ a₂ r' η₁ η₂ hη₁ hη₂ hSr hSc ⟨y₁, hy₁⟩
        by_cases hroot : ∃ j : Fin r', y₁ = η₁ j
        · obtain ⟨j, rfl⟩ := hroot
          refine ⟨η₂ j, (QFForm.eval_congr_of_sign φ fun p hp => ?_).mp hy₁⟩
          have hpL : toUniLast p ∈ L := List.mem_map.mpr ⟨p, hp, rfl⟩
          have hpF : toUniLast p ∈ F := mem_hormanderClosureAll_of_mem D D hpL
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hpF
          rw [← eval_evalPoly_toUniLast, ← eval_evalPoly_toUniLast, ← hidx]
          exact hSr idx j
        · obtain ⟨k, hk1, _⟩ := exists_unique_inCell hη₁ (fun j h => hroot ⟨j, h⟩)
          obtain ⟨y₂, hk2⟩ := inCell_nonempty hη₂ k
          have hord := inCell_iff_order hk1 hk2
          refine ⟨y₂, (QFForm.eval_congr_of_sign φ fun p hp => ?_).mp hy₁⟩
          have hpL : toUniLast p ∈ L := List.mem_map.mpr ⟨p, hp, rfl⟩
          have hpF : toUniLast p ∈ F := mem_hormanderClosureAll_of_mem D D hpL
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hpF
          rw [← eval_evalPoly_toUniLast, ← eval_evalPoly_toUniLast, ← hidx]
          exact hSc idx y₁ y₂ hord.1 hord.2.1 hord.2.2
      exact ⟨hdir v₁ v₂ r ξ₁ ξ₂ hξ₁ hξ₂ hSroot hScell,
             hdir v₂ v₁ r ξ₂ ξ₁ hξ₂ hξ₁ (fun i j => (hSroot i j).symm)
               (fun i y₁ y₂ ho h1 h2 => (hScell i y₂ y₁ (fun j => (ho j).symm) h2 h1).symm)⟩)
  exact ⟨ψ, fun v => (hψ v).symm⟩

end OMA_P463947_RCF


namespace OMA_P463947_Taylor

open OMA_P463947 OMA_P463947_RCF

lemma expSeq_ge_two_mul (n : ℕ) : 2 * n ≤ expSeq n := by
  induction n with
  | zero => simp [expSeq]
  | succ k ih =>
    rw [expSeq_succ]
    have hp := expSeq_pos k
    nlinarith


lemma multiset_map_sum_eq_sum_count {U : Finset ℕ} (f : ℕ → ℕ)
    (μ : Multiset ℕ) (hμ : μ.toFinset ⊆ U) :
    (μ.map f).sum = ∑ t ∈ U, μ.count t * f t := by
  classical
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ∈ U := hμ (Multiset.mem_toFinset.mpr (Multiset.mem_cons_self a s))
    have hs : s.toFinset ⊆ U := fun x hx =>
      hμ (Multiset.mem_toFinset.mpr (Multiset.mem_cons_of_mem (Multiset.mem_toFinset.mp hx)))
    rw [Multiset.map_cons, Multiset.sum_cons, ih hs]
    have hsplit : ∑ t ∈ U, (a ::ₘ s).count t * f t =
        ∑ t ∈ U, (s.count t * f t + if t = a then f a else 0) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Multiset.count_cons]
      split_ifs with hta
      · subst hta; ring
      · ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' U a (fun _ => f a), if_pos ha]
    ring

/-- Core exponent separation lemma: for any two distinct multisets `μ₁, μ₂ : Multiset ℕ` of
cardinality `≤ D` supported in `[2 * D + 1, ∞)`, their `expSeq` sums differ by at least
`expSeq K / 2`, where `K` is a lower bound on their support. -/
lemma expSeq_multiset_gap {D K : ℕ} (hKD : 2 * D + 1 ≤ K)
    {μ₁ μ₂ : Multiset ℕ} (h1 : μ₁.card ≤ D) (h2 : μ₂.card ≤ D)
    (hs1 : ∀ t ∈ μ₁, K ≤ t) (hs2 : ∀ t ∈ μ₂, K ≤ t) (hne : μ₁ ≠ μ₂) :
    expSeq K ≤ 2 * (max ((μ₁.map expSeq).sum) ((μ₂.map expSeq).sum) -
                    min ((μ₁.map expSeq).sum) ((μ₂.map expSeq).sum)) := by
  classical
  let S : Finset ℕ := (μ₁.toFinset ∪ μ₂.toFinset).filter fun t => μ₁.count t ≠ μ₂.count t
  have hS : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    ext t
    by_contra hc
    have ht : t ∈ μ₁.toFinset ∪ μ₂.toFinset := by
      by_cases h1t : μ₁.count t = 0
      · have h2t : μ₂.count t ≠ 0 := fun h20 => hc (h1t.trans h20.symm)
        exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero h2t)))
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero h1t)))
    have : t ∈ S := Finset.mem_filter.mpr ⟨ht, hc⟩
    rw [h] at this
    exact Finset.notMem_empty _ this
  let M := S.max' hS
  have hMS : M ∈ S := Finset.max'_mem S hS
  have hM_ne : μ₁.count M ≠ μ₂.count M := (Finset.mem_filter.mp hMS).2
  have hMK : K ≤ M := by
    rcases Finset.mem_union.mp (Finset.mem_filter.mp hMS).1 with hm1 | hm2
    · exact hs1 M (Multiset.mem_toFinset.mp hm1)
    · exact hs2 M (Multiset.mem_toFinset.mp hm2)
  have hgt_eq : ∀ t > M, μ₁.count t = μ₂.count t := by
    intro t ht
    by_contra hc
    have htm : t ∈ μ₁.toFinset ∪ μ₂.toFinset := by
      by_cases h1t : μ₁.count t = 0
      · have h2t : μ₂.count t ≠ 0 := fun h20 => hc (h1t.trans h20.symm)
        exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero h2t)))
      · exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp (Nat.pos_of_ne_zero h1t)))
    have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨htm, hc⟩)
    omega
  let U : Finset ℕ := μ₁.toFinset ∪ μ₂.toFinset
  have hMpos : 1 ≤ M := by omega
  have hdom : 2 * (D * expSeq (M - 1)) ≤ expSeq M := by
    have h1' : expSeq M = (M - 1 + 3) * expSeq (M - 1) := by
      have : M = (M - 1) + 1 := by omega
      conv_lhs => rw [this, expSeq_succ]
    rw [h1', ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hstep : ∀ (a b : Multiset ℕ), a.toFinset ⊆ U → b.toFinset ⊆ U →
      a.card ≤ D → b.card ≤ D →
      (∀ t > M, a.count t = b.count t) →
      a.count M < b.count M →
      (a.map expSeq).sum + expSeq M / 2 ≤ (b.map expSeq).sum ∧
      2 * ((b.map expSeq).sum - (a.map expSeq).sum) ≥ expSeq M := by
    intro a b haU hbU hac _ hgt hlt
    rw [multiset_map_sum_eq_sum_count expSeq a haU, multiset_map_sum_eq_sum_count expSeq b hbU]
    have hU_split : ∀ f : ℕ → ℕ,
        ∑ t ∈ U, f t = (∑ t ∈ U.filter (· < M), f t) + f M + (∑ t ∈ U.filter (M < ·), f t) := by
      intro f
      have hM_in : M ∈ U := (Finset.mem_filter.mp hMS).1
      have hpart : U = U.filter (· < M) ∪ (U.filter (· = M) ∪ U.filter (M < ·)) := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ht; rcases lt_trichotomy t M with h | rfl | h
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr (Or.inl ⟨ht, rfl⟩)
          · exact Or.inr (Or.inr ⟨ht, h⟩)
        · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      have hd1 : Disjoint (U.filter (· < M)) (U.filter (· = M) ∪ U.filter (M < ·)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have := (Finset.mem_filter.mp h1).2
        simp only [Finset.mem_union, Finset.mem_filter] at h2; omega
      have hd2 : Disjoint (U.filter (· = M)) (U.filter (M < ·)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, ← add_assoc]
      congr 2
      have : U.filter (· = M) = {M} := by
        ext t; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h ▸ hM_in, h⟩⟩
      simp [this]
    rw [hU_split (fun t => a.count t * expSeq t), hU_split (fun t => b.count t * expSeq t)]
    have htop_eq : ∑ t ∈ U.filter (M < ·), a.count t * expSeq t =
        ∑ t ∈ U.filter (M < ·), b.count t * expSeq t := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hgt t (Finset.mem_filter.mp ht).2]
    have hlow_le : ∑ t ∈ U.filter (· < M), a.count t * expSeq t ≤ D * expSeq (M - 1) := by
      calc ∑ t ∈ U.filter (· < M), a.count t * expSeq t
          ≤ ∑ t ∈ U.filter (· < M), a.count t * expSeq (M - 1) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have htM := (Finset.mem_filter.mp ht).2
            exact Nat.mul_le_mul_left _ (expSeq_strictMono.monotone (by omega))
        _ = (∑ t ∈ U.filter (· < M), a.count t) * expSeq (M - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ D * expSeq (M - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            have hle1 : ∑ t ∈ U.filter (· < M), a.count t ≤ ∑ t ∈ U, a.count t :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            have hcard : ∑ t ∈ U, a.count t = a.card := by
              rw [← Finset.sum_subset haU (fun t _ ht => Multiset.count_eq_zero.mpr
                (fun hm => ht (Multiset.mem_toFinset.mpr hm)))]
              exact Multiset.toFinset_sum_count_eq a
            omega
    have hmid : a.count M * expSeq M + expSeq M ≤ b.count M * expSeq M := by
      have : a.count M + 1 ≤ b.count M := hlt
      calc a.count M * expSeq M + expSeq M = (a.count M + 1) * expSeq M := by ring
        _ ≤ b.count M * expSeq M := Nat.mul_le_mul_right _ this
    rw [htop_eq]
    omega
  have hK_le_M : expSeq K ≤ expSeq M := expSeq_strictMono.monotone hMK
  rcases lt_or_gt_of_ne hM_ne with hlt | hgt
  · have ⟨h1', h2'⟩ :=
      hstep μ₁ μ₂ Finset.subset_union_left Finset.subset_union_right h1 h2 hgt_eq hlt
    have hle : (μ₁.map expSeq).sum ≤ (μ₂.map expSeq).sum := by omega
    rw [max_eq_right hle, min_eq_left hle]
    omega
  · have ⟨h1', h2'⟩ := hstep μ₂ μ₁ Finset.subset_union_right Finset.subset_union_left h2 h1
      (fun t ht => (hgt_eq t ht).symm) hgt
    have hle : (μ₂.map expSeq).sum ≤ (μ₁.map expSeq).sum := by omega
    rw [max_eq_left hle, min_eq_right hle]
    omega

/-- Combinatorial pattern of a multiset of size `s ≤ D` relative to `r` sets `E_1, ..., E_r`. -/
structure Pattern (r D : ℕ) where
  s : Fin (D + 1)
  sets : Fin s.val → Finset (Fin r)
  eqRel : Fin s.val → Fin s.val → Bool
  deriving DecidableEq

instance (r D : ℕ) : Fintype (Pattern r D) := by
  classical
  let e : Pattern r D ≃
      Σ s : Fin (D + 1), (Fin s.val → Finset (Fin r)) × (Fin s.val → Fin s.val → Bool) :=
    { toFun := fun p => ⟨p.s, p.sets, p.eqRel⟩
      invFun := fun ⟨s, sets, eqRel⟩ => ⟨s, sets, eqRel⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ e.symm

def canonRep {s : ℕ} (eqRel : Fin s → Fin s → Bool) (a : Fin s) : Fin s :=
  let C := Finset.univ.filter fun b : Fin s => eqRel a b = true
  if h : C.Nonempty then C.min' h else a

def patternCoeff {r D : ℕ} (α : Fin r → ℕ) (π : Pattern r D) : ℕ := by
  classical
  exact (Finset.univ.filter fun g : (i : Fin r) → Fin (α i) → Fin π.s.val =>
    (∀ i l, canonRep π.eqRel (g i l) = g i l) ∧
    (∀ i l, i ∈ π.sets (g i l)) ∧
    (∀ a : Fin π.s.val, canonRep π.eqRel a = a →
      (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) => g p.1 p.2 = a).card =
      (Finset.univ.filter fun b : Fin π.s.val => π.eqRel a b = true).card)).card

/-- Shift polynomial `c(x̄, ū) ∈ MvPolynomial (Fin (n + r)) ℤ` to `c(x̄, ū* + Δ)`. -/
def taylorShift {n r : ℕ} (c : MvPolynomial (Fin (n + r)) ℤ) :
    MvPolynomial (Fin r) (MvPolynomial (Fin (n + r)) ℤ) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun k : Fin (n + r) =>
      if hk : k.val < n then MvPolynomial.C (MvPolynomial.X k)
      else MvPolynomial.C (MvPolynomial.X k) + MvPolynomial.X ⟨k.val - n, by omega⟩) c

lemma eval_taylorShift {n r : ℕ} (c : MvPolynomial (Fin (n + r)) ℤ)
    (v : Fin n → ℝ) (uStar δ : Fin r → ℝ) :
    MvPolynomial.eval₂ (evalMvHom (Fin.append v uStar)) δ (taylorShift c) =
      evalMv (Fin.append v (fun i => uStar i + δ i)) c := by
  let lhs : MvPolynomial (Fin (n + r)) ℤ →+* ℝ :=
    (MvPolynomial.eval₂Hom (evalMvHom (Fin.append v uStar)) δ).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
        (fun k : Fin (n + r) =>
          if hk : k.val < n then MvPolynomial.C (MvPolynomial.X k)
          else MvPolynomial.C (MvPolynomial.X k) + MvPolynomial.X ⟨k.val - n, by omega⟩))
  let rhs : MvPolynomial (Fin (n + r)) ℤ →+* ℝ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (Fin.append v (fun i => uStar i + δ i))
  change lhs c = rhs c
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [lhs, rhs, evalMvHom]
    · intro k
      simp only [lhs, rhs, evalMvHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      split_ifs with hk
      · simp [Fin.append, Fin.addCases, hk]
      · simp [Fin.append, Fin.addCases, hk]
        congr 1
  rw [heq]

/-- Dominant-monomial polynomial for a coefficient `c` and pattern `π`. -/
def patternPoly {n r : ℕ} (D : ℕ) (c : MvPolynomial (Fin (n + r)) ℤ) (π : Pattern r D) :
    MvPolynomial (Fin (n + r)) ℤ :=
  ∑ α ∈ (taylorShift c).support,
    ((patternCoeff (fun i => α i) π : ℕ) : MvPolynomial (Fin (n + r)) ℤ) *
      (taylorShift c).coeff α

/-- Limit polynomial for `p : Polynomial (MvPolynomial (Fin (n + r)) ℤ)` and pattern `π`. -/
def limitPoly {n r : ℕ} (D : ℕ) (p : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (π : Pattern r D) : Polynomial (MvPolynomial (Fin (n + r)) ℤ) :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (patternPoly D (p.coeff j) π) * Polynomial.X ^ j

lemma coeff_limitPoly {n r : ℕ} (D : ℕ) (p : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (π : Pattern r D) (j : ℕ) :
    (limitPoly D p π).coeff j =
      if j ≤ p.natDegree then patternPoly D (p.coeff j) π else 0 := by
  unfold limitPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ p.natDegree
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hbj; simp [Ne.symm hbj]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero]
    · simp [hj]
    · intro b hb; rw [Finset.mem_range] at hb
      have : j ≠ b := by omega
      simp [this]

lemma natDegree_limitPoly_le {n r : ℕ} (D : ℕ)
    (p : Polynomial (MvPolynomial (Fin (n + r)) ℤ)) (π : Pattern r D) :
    (limitPoly D p π).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_limitPoly, if_neg (by omega)]

/-- All multisets of size `≤ d` supported in `S`. -/
def boundedMultisets (S : Finset ℕ) : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | d + 1 => boundedMultisets S d ∪ (S.biUnion fun t => (boundedMultisets S d).image (t ::ₘ ·))

lemma mem_boundedMultisets {S : Finset ℕ} {d : ℕ} {μ : Multiset ℕ} :
    μ ∈ boundedMultisets S d ↔ μ.card ≤ d ∧ ∀ t ∈ μ, t ∈ S := by
  induction d generalizing μ with
  | zero =>
    simp only [boundedMultisets, Finset.mem_singleton, Nat.le_zero, Multiset.card_eq_zero]
    exact ⟨fun h => ⟨h, by subst h; simp⟩, fun h => h.1⟩
  | succ k ih =>
    simp only [boundedMultisets, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro (⟨hc, hs⟩ | ⟨t, htS, ν, ⟨hc, hs⟩, rfl⟩)
      · exact ⟨by omega, hs⟩
      · refine ⟨by simp; omega, fun x hx => ?_⟩
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact htS
        · exact hs x hx'
    · rintro ⟨hc, hs⟩
      by_cases hle : μ.card ≤ k
      · exact Or.inl ⟨hle, hs⟩
      · have hpos : 0 < μ.card := by omega
        obtain ⟨t, htμ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
        obtain ⟨ν, hμ_eq⟩ := Multiset.exists_cons_of_mem htμ
        refine Or.inr ⟨t, hs t htμ, ν, ⟨?_, ?_⟩, hμ_eq.symm⟩
        · rw [hμ_eq, Multiset.card_cons] at hc; omega
        · intro x hx; exact hs x (hμ_eq.symm ▸ Multiset.mem_cons_of_mem hx)

/-- Slot value `t : Fin μ.card → ℕ` reading off `μ.sort (· ≤ ·)`. -/
def slotVal (μ : Multiset ℕ) (a : Fin μ.card) : ℕ :=
  (μ.sort (· ≤ ·)).get (a.cast (Multiset.length_sort (· ≤ ·)).symm)

lemma multiset_map_slotVal (μ : Multiset ℕ) :
    (Finset.univ : Finset (Fin μ.card)).val.map (slotVal μ) = μ := by
  have h1 : List.ofFn (slotVal μ) = μ.sort (· ≤ ·) := by
    apply List.ext_getElem
    · simp [Multiset.length_sort]
    · intro i h1 h2
      simp [slotVal]
  have h2 : ((Finset.univ : Finset (Fin μ.card)).val.map (slotVal μ)) =
      ((List.ofFn (slotVal μ) : List ℕ) : Multiset ℕ) := by
    have hfin : (Finset.univ : Finset (Fin μ.card)).val =
        (List.finRange μ.card : Multiset (Fin μ.card)) := rfl
    have hmap : (List.finRange μ.card).map (slotVal μ) = List.ofFn (slotVal μ) := by
      apply List.ext_getElem <;> simp
    rw [hfin, Multiset.map_coe, hmap]
  rw [h2, h1, Multiset.sort_eq]

lemma count_eq_card_filter_slotVal (μ : Multiset ℕ) (x : ℕ) :
    μ.count x = (Finset.univ.filter fun b : Fin μ.card => slotVal μ b = x).card := by
  classical
  have h := congrArg (fun m : Multiset ℕ => m.count x) (multiset_map_slotVal μ)
  rw [← h, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  congr 1
  ext b
  simp [eq_comm]

/-- Pattern extracted from `(E, μ)` with `μ.card ≤ D`. -/
def patOf {r D : ℕ} (E : Fin r → Finset ℕ) (μ : Multiset ℕ) (hμ : μ.card ≤ D) : Pattern r D where
  s := ⟨μ.card, Nat.lt_succ_of_le hμ⟩
  sets := fun a => Finset.univ.filter fun i : Fin r => slotVal μ a ∈ E i
  eqRel := fun a b => decide (slotVal μ a = slotVal μ b)

/-- Multiset of values of `f : (i : Fin r) → Fin (α i) → ↥(E i)`. -/
def msOf {r : ℕ} {E : Fin r → Finset ℕ} {α : Fin r → ℕ}
    (f : (i : Fin r) → Fin (α i) → ↥(E i)) : Multiset ℕ :=
  (Finset.univ : Finset (Σ i : Fin r, Fin (α i))).val.map fun p => (f p.1 p.2).1

lemma card_msOf {r : ℕ} {E : Fin r → Finset ℕ} {α : Fin r → ℕ}
    (f : (i : Fin r) → Fin (α i) → ↥(E i)) :
    (msOf f).card = ∑ i : Fin r, α i := by
  simp [msOf, Fintype.card_sigma]

lemma mem_msOf_self {r : ℕ} {E : Fin r → Finset ℕ} {α : Fin r → ℕ}
    (f : (i : Fin r) → Fin (α i) → ↥(E i)) (i : Fin r) (l : Fin (α i)) :
    (f i l).1 ∈ msOf f := by
  unfold msOf
  exact Multiset.mem_map.mpr ⟨⟨i, l⟩, Finset.mem_univ _, rfl⟩

lemma count_msOf {r : ℕ} {E : Fin r → Finset ℕ} {α : Fin r → ℕ}
    (f : (i : Fin r) → Fin (α i) → ↥(E i)) (x : ℕ) :
    (msOf f).count x =
      (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) => (f p.1 p.2).1 = x).card := by
  classical
  simp only [msOf, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  ext p
  simp [eq_comm]

lemma prod_termVal_eq_inv_pow {r : ℕ} {E : Fin r → Finset ℕ} {α : Fin r → ℕ}
    (f : (i : Fin r) → Fin (α i) → ↥(E i)) :
    (∏ i : Fin r, ∏ l : Fin (α i), termVal (f i l).1) =
      ((2 : ℝ) ^ ((msOf f).map expSeq).sum)⁻¹ := by
  simp only [termVal, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  congr 2
  have h1 : (∑ i : Fin r, ∑ l : Fin (α i), expSeq (f i l).1) =
      ∑ p : Σ i : Fin r, Fin (α i), expSeq (f p.1 p.2).1 :=
    (Fintype.sum_sigma (fun p : Σ i : Fin r, Fin (α i) => expSeq (f p.1 p.2).1)).symm
  rw [h1]
  change ((Finset.univ : Finset (Σ i : Fin r, Fin (α i))).val.map _).sum = _
  simp [msOf, Multiset.map_map]

lemma prod_pow_sumFinset {r : ℕ} (E : Fin r → Finset ℕ) (α : Fin r → ℕ) :
    (∏ i : Fin r, (sumFinset (E i)) ^ (α i)) =
      ∑ f : (i : Fin r) → Fin (α i) → ↥(E i),
        ((2 : ℝ) ^ ((msOf f).map expSeq).sum)⁻¹ := by
  have hinner : ∀ i : Fin r, (sumFinset (E i)) ^ (α i) =
      ∑ g : Fin (α i) → ↥(E i), ∏ l : Fin (α i), termVal (g l).1 := by
    intro i
    unfold sumFinset
    rw [← Finset.sum_coe_sort (E i) termVal]
    have hpow : (∑ t : ↥(E i), termVal t.1) ^ (α i) =
        ∏ _l : Fin (α i), ∑ t : ↥(E i), termVal t.1 := by
      simp [Finset.prod_const]
    rw [hpow]
    exact Fintype.prod_sum (fun (_ : Fin (α i)) (t : ↥(E i)) => termVal t.1)
  simp_rw [hinner]
  rw [Fintype.prod_sum (fun (i : Fin r) (g : Fin (α i) → ↥(E i)) =>
    ∏ l : Fin (α i), termVal (g l).1)]
  refine Finset.sum_congr rfl fun f _ => prod_termVal_eq_inv_pow f

/-- Exact combinatorial bijection: counting `f` with `msOf f = μ` equals
`patternCoeff α (patOf E μ hμ)`. -/
lemma card_filter_msOf_eq_patternCoeff {r D : ℕ} (E : Fin r → Finset ℕ) (α : Fin r → ℕ)
    (μ : Multiset ℕ) (hμ : μ.card ≤ D) :
    (Finset.univ.filter fun f : (i : Fin r) → Fin (α i) → ↥(E i) => msOf f = μ).card =
      patternCoeff α (patOf E μ hμ) := by
  classical
  let π := patOf E μ hμ
  let t : Fin μ.card → ℕ := slotVal μ
  by_cases hμ0 : μ.card = 0
  · have hμ_zero : μ = 0 := Multiset.card_eq_zero.mp hμ0
    subst hμ_zero
    by_cases hα0 : ∀ i : Fin r, α i = 0
    · have hA : (Finset.univ.filter fun f : (i : Fin r) → Fin (α i) → ↥(E i) =>
          msOf f = 0).card = 1 := by
        have huniv : (Finset.univ.filter fun f : (i : Fin r) → Fin (α i) → ↥(E i) =>
            msOf f = 0) = Finset.univ := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact Multiset.card_eq_zero.mp (by rw [card_msOf]; simp [hα0])
        rw [huniv, Finset.card_univ, Fintype.card_pi]
        simp [hα0]
      have hB : patternCoeff α π = 1 := by
        unfold patternCoeff
        have huniv : (Finset.univ.filter fun g : (i : Fin r) → Fin (α i) → Fin π.s.val =>
            (∀ i l, canonRep π.eqRel (g i l) = g i l) ∧
            (∀ i l, i ∈ π.sets (g i l)) ∧
            (∀ a : Fin π.s.val, canonRep π.eqRel a = a →
              (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) => g p.1 p.2 = a).card =
              (Finset.univ.filter fun b : Fin π.s.val => π.eqRel a b = true).card)) =
            Finset.univ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          refine ⟨fun i l => by have := hα0 i; exact Fin.elim0 (this ▸ l),
                  fun i l => by have := hα0 i; exact Fin.elim0 (this ▸ l),
                  fun a => Fin.elim0 (by simpa [π, patOf] using a)⟩
        rw [huniv, Finset.card_univ, Fintype.card_pi]
        simp [hα0]
      rw [hA, hB]
    · have hex : ∃ i, 0 < α i := by
        by_contra h
        apply hα0; intro i; by_contra hi; exact h ⟨i, Nat.pos_of_ne_zero hi⟩
      obtain ⟨i₀, hi₀⟩ := hex
      have hA : (Finset.univ.filter fun f : (i : Fin r) → Fin (α i) → ↥(E i) =>
          msOf f = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ h0
        have hc := card_msOf f
        rw [h0, Multiset.card_zero] at hc
        have hle : α i₀ ≤ ∑ i : Fin r, α i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
        omega
      have hB : patternCoeff α π = 0 := by
        unfold patternCoeff
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ _
        have hval := (g i₀ ⟨0, hi₀⟩).isLt
        have hsz : π.s.val = 0 := by simp [π, patOf]
        omega
      rw [hA, hB]
  · have hμpos : 0 < μ.card := Nat.pos_of_ne_zero hμ0
    let t' : Fin (patOf E μ hμ).s.val → ℕ := slotVal μ
    have hmin_eq : ∀ {s₁ s₂ : Finset (Fin (patOf E μ hμ).s.val)},
        s₁ = s₂ → ∀ (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty), s₁.min' h₁ = s₂.min' h₂ := by
      rintro _ _ rfl _ _; rfl
    have hrep_eq : ∀ a : Fin (patOf E μ hμ).s.val,
        canonRep (patOf E μ hμ).eqRel a =
          (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = t' a).min'
            ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩ := by
      intro a
      unfold canonRep
      have hCeq : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val =>
            (patOf E μ hμ).eqRel a b = true) =
          (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = t' a) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change decide (slotVal μ a = slotVal μ b) = true ↔ slotVal μ b = slotVal μ a
        rw [decide_eq_true_eq]
        exact eq_comm
      have hne : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val =>
            (patOf E μ hμ).eqRel a b = true).Nonempty := by
        rw [hCeq]; exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
      change (if h : _ then _ else a) = _
      rw [dif_pos hne]
      exact hmin_eq hCeq _ _
    have ht_rep : ∀ a : Fin (patOf E μ hμ).s.val, t' (canonRep (patOf E μ hμ).eqRel a) = t' a := by
      intro a
      rw [hrep_eq a]
      have hmem := Finset.min'_mem
        (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = t' a)
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
      exact (Finset.mem_filter.mp hmem).2
    have hrep_iff : ∀ a b : Fin (patOf E μ hμ).s.val,
        canonRep (patOf E μ hμ).eqRel a = canonRep (patOf E μ hμ).eqRel b ↔ t' a = t' b := by
      intro a b
      constructor
      · intro h; have h' := congrArg t' h; rwa [ht_rep a, ht_rep b] at h'
      · intro h
        rw [hrep_eq a, hrep_eq b]
        have hCeq : (Finset.univ.filter fun c : Fin (patOf E μ hμ).s.val => t' c = t' a) =
            (Finset.univ.filter fun c : Fin (patOf E μ hμ).s.val => t' c = t' b) := by
          ext c; simp [h]
        exact hmin_eq hCeq _ _
    let pick (x : ℕ) : Fin (patOf E μ hμ).s.val :=
      let C := Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x
      if h : C.Nonempty then C.min' h else ⟨0, hμpos⟩
    have hpick_t : ∀ x ∈ μ, t' (pick x) = x := by
      intro x hx
      have hne : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x).Nonempty := by
        rw [← Finset.card_pos]
        have hc : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x).card =
            μ.count x := (count_eq_card_filter_slotVal μ x).symm
        rw [hc]
        exact Multiset.count_pos.mpr hx
      simp only [pick, dif_pos hne]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hpick_rep : ∀ x ∈ μ, canonRep (patOf E μ hμ).eqRel (pick x) = pick x := by
      intro x hx
      have hne : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x).Nonempty := by
        rw [← Finset.card_pos]
        have hc : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x).card =
            μ.count x := (count_eq_card_filter_slotVal μ x).symm
        rw [hc]
        exact Multiset.count_pos.mpr hx
      rw [hrep_eq (pick x)]
      have hCeq : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = t' (pick x)) =
          (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x) := by
        ext b; simp [hpick_t x hx]
      have hrhs : pick x =
          (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x).min' hne := by
        simp only [pick, dif_pos hne]
      conv_rhs => rw [hrhs]
      exact hmin_eq hCeq _ _
    have hpick_of_t : ∀ a : Fin (patOf E μ hμ).s.val,
        pick (t' a) = canonRep (patOf E μ hμ).eqRel a := by
      intro a
      have hne : (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = t' a).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩⟩
      rw [hrep_eq a]
      simp only [pick, dif_pos hne]
    unfold patternCoeff
    refine Finset.card_bij (fun f _ i l => pick (f i l).1) ?_ ?_ ?_
    · -- maps into `B`
      intro f hf
      have hms : msOf f = μ := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro i l
        exact hpick_rep (f i l).1 (hms ▸ mem_msOf_self f i l)
      · intro i l
        simp only [patOf, Finset.mem_filter, Finset.mem_univ, true_and]
        change t' (pick (f i l).1) ∈ E i
        rw [hpick_t (f i l).1 (hms ▸ mem_msOf_self f i l)]
        exact (f i l).2
      · intro a ha
        have hflt_eq : (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) =>
            pick (f p.1 p.2).1 = a) =
            (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) => (f p.1 p.2).1 = t' a) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmem : (f p.1 p.2).1 ∈ μ := hms ▸ mem_msOf_self f p.1 p.2
          constructor
          · intro h; rw [← h, hpick_t _ hmem]
          · intro h; rw [h, hpick_of_t a, ha]
        dsimp only []
        have hc_slot : μ.count (t' a) =
            (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = t' a).card :=
          count_eq_card_filter_slotVal μ (t' a)
        rw [hflt_eq, ← count_msOf f (t' a), hms, hc_slot]
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        change slotVal μ b = slotVal μ a ↔ decide (slotVal μ a = slotVal μ b) = true
        rw [decide_eq_true_eq]
        exact eq_comm
    · -- injective
      intro f₁ hf₁ f₂ hf₂ heq
      have hms₁ : msOf f₁ = μ := (Finset.mem_filter.mp hf₁).2
      have hms₂ : msOf f₂ = μ := (Finset.mem_filter.mp hf₂).2
      funext i l
      apply Subtype.ext
      have h1 : pick (f₁ i l).1 = pick (f₂ i l).1 := congrFun (congrFun heq i) l
      have h2 := congrArg t' h1
      rwa [hpick_t _ (hms₁ ▸ mem_msOf_self f₁ i l), hpick_t _ (hms₂ ▸ mem_msOf_self f₂ i l)] at h2
    · -- surjective
      intro g hg
      obtain ⟨hg_rep, hg_sets, hg_cnt⟩ := (Finset.mem_filter.mp hg).2
      let f : (i : Fin r) → Fin (α i) → ↥(E i) :=
        fun i l => ⟨t' (g i l), (Finset.mem_filter.mp (hg_sets i l)).2⟩
      have hms : msOf f = μ := by
        ext x
        by_cases hx : x ∈ μ
        · let a : Fin (patOf E μ hμ).s.val := pick x
          have ha_t : t' a = x := hpick_t x hx
          have ha_rep : canonRep (patOf E μ hμ).eqRel a = a := hpick_rep x hx
          have hc_slot : μ.count x =
              (Finset.univ.filter fun b : Fin (patOf E μ hμ).s.val => t' b = x).card :=
            count_eq_card_filter_slotVal μ x
          rw [count_msOf f x, hc_slot]
          have hflt : (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) => (f p.1 p.2).1 = x) =
              (Finset.univ.filter fun p : Σ i : Fin r, Fin (α i) => g p.1 p.2 = a) := by
            ext p
            simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← ha_t, ← hrep_iff (g p.1 p.2) a, hg_rep p.1 p.2, ha_rep]
          rw [hflt, hg_cnt a ha_rep]
          congr 1
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change decide (t' a = t' b) = true ↔ t' b = x
          rw [decide_eq_true_eq, ha_t]
          exact eq_comm
        · have h0 : μ.count x = 0 := Multiset.count_eq_zero.mpr hx
          rw [h0, count_msOf f x, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _ hpx
          have hmem : t' (g p.1 p.2) ∈ μ := by
            rw [← multiset_map_slotVal μ]
            exact Multiset.mem_map.mpr ⟨g p.1 p.2, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
          exact hx (hpx ▸ hmem)
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hms⟩, ?_⟩
      funext i l
      change pick (t' (g i l)) = g i l
      rw [hpick_of_t (g i l), hg_rep i l]

/-- Exact finite-sum expansion of `evalMv (Fin.append v (fun i => uStar i + sumFinset (E i))) c`
in terms of `patternPoly` and powers of `2`. -/
lemma evalMv_add_sumFinset_eq {n r D : ℕ} (c : MvPolynomial (Fin (n + r)) ℤ)
    (hc : (taylorShift c).totalDegree ≤ D) (v : Fin n → ℝ) (uStar : Fin r → ℝ)
    (E : Fin r → Finset ℕ) :
    evalMv (Fin.append v (fun i => uStar i + sumFinset (E i))) c =
      ∑ μ ∈ boundedMultisets (Finset.univ.biUnion E) D,
        if hμ : μ.card ≤ D then
          evalMv (Fin.append v uStar) (patternPoly D c (patOf E μ hμ)) *
            ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
        else 0 := by
  classical
  rw [← eval_taylorShift c v uStar (fun i => sumFinset (E i))]
  rw [MvPolynomial.eval₂_eq']
  let S : Finset ℕ := Finset.univ.biUnion E
  let MS : Finset (Multiset ℕ) := boundedMultisets S D
  have hprod : ∀ α ∈ (taylorShift c).support,
      (∏ i : Fin r, (sumFinset (E i)) ^ (α i)) =
        ∑ μ ∈ MS, if hμ : μ.card ≤ D then
          (patternCoeff (fun i => α i) (patOf E μ hμ) : ℝ) * ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
        else 0 := by
    intro α hα
    rw [prod_pow_sumFinset E (fun i => α i)]
    have hα_le : (∑ i : Fin r, α i) ≤ D := by
      have hdeg : (α.sum fun _ k => k) ≤ (taylorShift c).totalDegree :=
        MvPolynomial.le_totalDegree hα
      have hsum : (α.sum fun _ k => k) = ∑ i : Fin r, α i := by
        rw [Finsupp.sum_fintype]
        intro _; rfl
      omega
    have hfiber : ∀ f : (i : Fin r) → Fin (α i) → ↥(E i), msOf f ∈ MS := by
      intro f
      rw [mem_boundedMultisets]
      refine ⟨by rw [card_msOf]; exact hα_le, fun x hx => ?_⟩
      unfold msOf at hx
      obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp hx
      exact Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, (f p.1 p.2).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to (g := msOf) (t := MS) (fun f _ => hfiber f)]
    refine Finset.sum_congr rfl fun μ hμMS => ?_
    have hμ : μ.card ≤ D := (mem_boundedMultisets.mp hμMS).1
    rw [dif_pos hμ]
    have hconst : ∑ f ∈ Finset.univ.filter (fun f : (i : Fin r) → Fin (α i) → ↥(E i) =>
        msOf f = μ), ((2 : ℝ) ^ ((msOf f).map expSeq).sum)⁻¹ =
        ∑ _f ∈ Finset.univ.filter (fun f : (i : Fin r) → Fin (α i) → ↥(E i) =>
          msOf f = μ), ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹ := by
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [(Finset.mem_filter.mp hf).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      card_filter_msOf_eq_patternCoeff E (fun i => α i) μ hμ]
  calc ∑ α ∈ (taylorShift c).support,
        evalMvHom (Fin.append v uStar) ((taylorShift c).coeff α) *
          ∏ i : Fin r, (sumFinset (E i)) ^ (α i)
      = ∑ α ∈ (taylorShift c).support,
          evalMvHom (Fin.append v uStar) ((taylorShift c).coeff α) *
            ∑ μ ∈ MS, (if hμ : μ.card ≤ D then
              (patternCoeff (fun i => α i) (patOf E μ hμ) : ℝ) *
                ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹ else 0) := by
        refine Finset.sum_congr rfl fun α hα => ?_
        rw [hprod α hα]
    _ = ∑ α ∈ (taylorShift c).support, ∑ μ ∈ MS,
          if hμ : μ.card ≤ D then
            (patternCoeff (fun i => α i) (patOf E μ hμ) : ℝ) *
              evalMvHom (Fin.append v uStar) ((taylorShift c).coeff α) *
                ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
          else 0 := by
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        split_ifs <;> ring
    _ = ∑ μ ∈ MS, ∑ α ∈ (taylorShift c).support,
          if hμ : μ.card ≤ D then
            (patternCoeff (fun i => α i) (patOf E μ hμ) : ℝ) *
              evalMvHom (Fin.append v uStar) ((taylorShift c).coeff α) *
                ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
          else 0 := Finset.sum_comm
    _ = ∑ μ ∈ MS, if hμ : μ.card ≤ D then
          evalMv (Fin.append v uStar) (patternPoly D c (patOf E μ hμ)) *
            ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
        else 0 := by
        refine Finset.sum_congr rfl fun μ hμMS => ?_
        have hμ : μ.card ≤ D := (mem_boundedMultisets.mp hμMS).1
        simp only [dif_pos hμ, ← Finset.sum_mul]
        congr 1
        unfold patternPoly evalMv
        change _ = evalMvHom (Fin.append v uStar) _
        rw [map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [map_mul, map_natCast]

/-- Geometric series tail bound for distinct powers of `2` at least `a`. -/
lemma sum_inv_two_pow_le (a : ℕ) (S : Finset ℕ) (hS : ∀ t ∈ S, a ≤ t) :
    ∑ t ∈ S, ((2 : ℝ) ^ t)⁻¹ ≤ 2 * ((2 : ℝ) ^ a)⁻¹ := by
  let B := S.sup id + a
  have hsub : S ⊆ Finset.Icc a B := by
    intro t ht
    rw [Finset.mem_Icc]
    refine ⟨hS t ht, ?_⟩
    have := Finset.le_sup (f := id) ht
    dsimp [B] at *; omega
  have hle1 : ∑ t ∈ S, ((2 : ℝ) ^ t)⁻¹ ≤ ∑ t ∈ Finset.Icc a B, ((2 : ℝ) ^ t)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hbij : ∑ t ∈ Finset.Icc a B, ((2 : ℝ) ^ t)⁻¹ =
      ∑ l ∈ Finset.range (B - a + 1), ((2 : ℝ) ^ a)⁻¹ * (1 / 2 : ℝ) ^ l := by
    refine Finset.sum_nbij' (fun t => t - a) (fun l => a + l) ?_ ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
    · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Icc]; omega
    · intro t ht; rw [Finset.mem_Icc] at ht; omega
    · intro l _; omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      have hta : a + (t - a) = t := by omega
      conv_lhs => rw [← hta]
      rw [pow_add, mul_inv, ← inv_pow 2 (t - a), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  have hgeom : ∑ l ∈ Finset.range (B - a + 1), (1 / 2 : ℝ) ^ l ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (B - a + 1) := by positivity
    have hrew : ((1 / 2 : ℝ) ^ (B - a + 1) - 1) / (1 / 2 - 1) =
        2 * (1 - (1 / 2 : ℝ) ^ (B - a + 1)) := by ring
    rw [hrew]
    linarith
  calc ∑ t ∈ S, ((2 : ℝ) ^ t)⁻¹
      ≤ ∑ t ∈ Finset.Icc a B, ((2 : ℝ) ^ t)⁻¹ := hle1
    _ = ((2 : ℝ) ^ a)⁻¹ * ∑ l ∈ Finset.range (B - a + 1), (1 / 2 : ℝ) ^ l := by
        rw [hbij, Finset.mul_sum]
    _ ≤ ((2 : ℝ) ^ a)⁻¹ * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * ((2 : ℝ) ^ a)⁻¹ := by ring

/-- Elementary pigeonhole on `ℕ → α` for finite `α`. -/
lemma exists_frequently_eq_of_fintype {α : Type*} [Fintype α] (f : ℕ → α) :
    ∃ a : α, ∀ N : ℕ, ∃ m ≥ N, f m = a := by
  by_contra h
  have hall : ∀ a : α, ∃ N : ℕ, ∀ m ≥ N, f m ≠ a := by
    intro a; by_contra ha; apply h; refine ⟨a, fun N => ?_⟩
    by_contra hN; apply ha; exact ⟨N, fun m hm hfm => hN ⟨m, hm, hfm⟩⟩
  choose N hN using hall
  let M := Finset.univ.sup N
  exact hN (f M) M (Finset.le_sup (Finset.mem_univ (f M))) rfl

/-- **Main Taylor-Dominance Theorem**: for any polynomial `p(x̄, Y, ū)` over `ℤ` and fixed
parameters `v : Fin n → ℝ`, the closure of the set of real roots of nonzero specializations
`p(v, Y, u)` (`u ∈ U0^r`) is contained in the set of real roots of nonzero limit polynomials
`limitPoly D p π (v, Y, u*)` (`u* ∈ U0^r`, `π : Pattern r D`). -/
theorem taylor_dominance_core {n r D : ℕ}
    (hU0_compact : IsCompact U0)
    (h_eq_on_le : ∀ {F G : Finset ℕ} {M : ℕ},
      |sumFinset F - sumFinset G| < termVal M / 2 → ∀ k ≤ M, (k ∈ F ↔ k ∈ G))
    (p : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (hD : ∀ j ≤ p.natDegree, (taylorShift (p.coeff j)).totalDegree ≤ D)
    (v : Fin n → ℝ) :
    closure {y : ℝ | ∃ u : Fin r → ℝ, (∀ i, u i ∈ U0) ∧
      evalPoly (Fin.append v u) p ≠ 0 ∧ (evalPoly (Fin.append v u) p).eval y = 0} ⊆
    {y : ℝ | ∃ (uStar : Fin r → ℝ) (π : Pattern r D), (∀ i, uStar i ∈ U0) ∧
      evalPoly (Fin.append v uStar) (limitPoly D p π) ≠ 0 ∧
      (evalPoly (Fin.append v uStar) (limitPoly D p π)).eval y = 0} := by
  classical
  intro y₀ hy₀
  rw [mem_closure_iff_seq_limit] at hy₀
  obtain ⟨ym, hym_mem, hym_tend⟩ := hy₀
  choose um hum_mem hum_ne hum_root using hym_mem
  -- Step 1: Compactness of `U0^r` gives a convergent subsequence `um (φ k) → uStar ∈ U0^r`.
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin r => U0) :=
    isCompact_univ_pi fun _ => hU0_compact
  obtain ⟨uStar, huStar_mem, φ, hφ_mono, hu_tend⟩ :=
    hK.tendsto_subseq (fun m i _ => hum_mem m i)
  have huStar : ∀ i, uStar i ∈ U0 := fun i => huStar_mem i (Set.mem_univ i)
  have hy_tend : Filter.Tendsto (fun k => ym (φ k)) Filter.atTop (nhds y₀) :=
    hym_tend.comp hφ_mono.tendsto_atTop
  -- Step 2: Choose underlying valid finsets `FStar` and `Fm`.
  have huStar' : ∀ i, uStar i ∈ U0 := huStar
  choose FStar _ hFStar_eq using huStar'
  have hum_sub_mem : ∀ k i, um (φ k) i ∈ U0 := fun k i => hum_mem (φ k) i
  choose Fm _ hFm_eq using hum_sub_mem
  -- For any threshold `K`, eventually `Fm k i` and `FStar i` agree up to `K`.
  have h_eventual_agree : ∀ K : ℕ, ∃ N : ℕ, ∀ k ≥ N, ∀ i : Fin r,
      ∀ t ≤ K, (t ∈ Fm k i ↔ t ∈ FStar i) := by
    intro K
    have h_each : ∀ i : Fin r, ∃ Ni : ℕ, ∀ k ≥ Ni,
        |sumFinset (Fm k i) - sumFinset (FStar i)| < termVal K / 2 := by
      intro i
      have hti : Filter.Tendsto (fun k => um (φ k) i) Filter.atTop (nhds (uStar i)) :=
        (tendsto_pi_nhds.mp hu_tend) i
      rw [Metric.tendsto_atTop] at hti
      obtain ⟨Ni, hNi⟩ := hti (termVal K / 2) (by have := termVal_pos K; linarith)
      refine ⟨Ni, fun k hk => ?_⟩
      have hd := hNi k hk
      rw [Real.dist_eq, hFm_eq k i, hFStar_eq i] at hd
      exact hd
    choose Ni hNi using h_each
    refine ⟨Finset.univ.sup Ni, fun k hk i => ?_⟩
    exact h_eq_on_le (hNi i k (le_trans (Finset.le_sup (Finset.mem_univ i)) hk))
  let K0 : ℕ := max (2 * D + 1) ((Finset.univ.sup fun i : Fin r => (FStar i).sup id) + 1)
  obtain ⟨N0, hN0⟩ := h_eventual_agree K0
  let E : ℕ → Fin r → Finset ℕ := fun k i => Fm k i \ FStar i
  have hE_decomp : ∀ k ≥ N0, ∀ i : Fin r,
      um (φ k) i = uStar i + sumFinset (E k i) := by
    intro k hk i
    have hsub : FStar i ⊆ Fm k i := by
      intro t ht
      have htK : t ≤ K0 := by
        have h1 : t ≤ (FStar i).sup id := Finset.le_sup (f := id) ht
        have h2 : (FStar i).sup id ≤ Finset.univ.sup (fun i : Fin r => (FStar i).sup id) :=
          Finset.le_sup (f := fun i : Fin r => (FStar i).sup id) (Finset.mem_univ i)
        omega
      exact (hN0 k hk i t htK).mpr ht
    rw [hFm_eq k i, hFStar_eq i]
    unfold sumFinset E
    exact (Finset.sum_sdiff hsub).symm.trans (add_comm _ _)
  have hE_lower : ∀ K ≥ K0, ∃ N ≥ N0, ∀ k ≥ N, ∀ i : Fin r, ∀ t ∈ E k i, K ≤ t := by
    intro K hK
    obtain ⟨NK, hNK⟩ := h_eventual_agree K
    refine ⟨max N0 NK, le_max_left _ _, fun k hk i t ht => ?_⟩
    by_contra hlt
    have htK : t ≤ K := by omega
    have hmem := Finset.mem_sdiff.mp ht
    exact hmem.2 ((hNK k (le_trans (le_max_right _ _) hk) i t htK).mp hmem.1)
  -- Step 3: For each `k ≥ N0`, pick minimum-exponent nonzero multiset `μStar k` and its pattern.
  let MS : ℕ → Finset (Multiset ℕ) := fun k => boundedMultisets (Finset.univ.biUnion (E k)) D
  let NZ : ℕ → Finset (Multiset ℕ) := fun k =>
    (MS k).filter fun μ =>
      ∃ hμ : μ.card ≤ D, evalPoly (Fin.append v uStar) (limitPoly D p (patOf (E k) μ hμ)) ≠ 0
  have hNZ_nonempty : ∀ k ≥ N0, (NZ k).Nonempty := by
    intro k hk
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hum_ne (φ k)
    ext j
    simp only [evalPoly, Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hj : j ≤ p.natDegree
    · have hu_eq : um (φ k) = fun i => uStar i + sumFinset (E k i) :=
        funext fun i => hE_decomp k hk i
      change evalMv (Fin.append v (um (φ k))) (p.coeff j) = 0
      rw [hu_eq, evalMv_add_sumFinset_eq (p.coeff j) (hD j hj) v uStar (E k)]
      refine Finset.sum_eq_zero fun μ hμMS => ?_
      have hμ : μ.card ≤ D := (mem_boundedMultisets.mp hμMS).1
      rw [dif_pos hμ]
      have hnot : μ ∉ NZ k := by rw [hemp]; exact Finset.notMem_empty _
      have hQ0 : evalPoly (Fin.append v uStar) (limitPoly D p (patOf (E k) μ hμ)) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hμMS, hμ, hne⟩)
      have hc0 := congrArg (fun q : Polynomial ℝ => q.coeff j) hQ0
      simp only [evalPoly, Polynomial.coeff_map, Polynomial.coeff_zero, coeff_limitPoly,
        if_pos hj] at hc0
      change evalMvHom (Fin.append v uStar) _ * _ = 0
      rw [hc0, zero_mul]
    · have hp0 : p.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hp0, map_zero]
  have hmin_exists : ∀ m : ℕ, ∃ μ ∈ NZ (N0 + m),
      ∀ ν ∈ NZ (N0 + m), (μ.map expSeq).sum ≤ (ν.map expSeq).sum := fun m =>
    Finset.exists_min_image (NZ (N0 + m)) (fun μ => (μ.map expSeq).sum)
      (hNZ_nonempty (N0 + m) (by omega))
  choose μStar hμStar_mem hμStar_min using hmin_exists
  have hμStar_card : ∀ m : ℕ, (μStar m).card ≤ D := fun m =>
    (mem_boundedMultisets.mp (Finset.mem_filter.mp (hμStar_mem m)).1).1
  let πSeq : ℕ → Pattern r D := fun m => patOf (E (N0 + m)) (μStar m) (hμStar_card m)
  obtain ⟨πStar, hfreq⟩ := exists_frequently_eq_of_fintype πSeq
  let Q : Polynomial ℝ := evalPoly (Fin.append v uStar) (limitPoly D p πStar)
  have hQ_ne : Q ≠ 0 := by
    obtain ⟨m₀, _, hm₀⟩ := hfreq 0
    obtain ⟨hμ₀, hne₀⟩ := (Finset.mem_filter.mp (hμStar_mem m₀)).2
    have hπ : patOf (E (N0 + m₀)) (μStar m₀) hμ₀ = πStar := hm₀
    rwa [hπ] at hne₀
  -- Step 4: Prove `Q.eval y₀ = 0` by showing `|Q.eval y₀| < ε` for every `ε > 0`.
  have hQ_zero : Q.eval y₀ = 0 := by
    apply abs_eq_zero.mp
    apply le_antisymm _ (abs_nonneg _)
    by_contra hpos
    have hε : 0 < |Q.eval y₀| := lt_of_not_ge hpos
    let ε := |Q.eval y₀|
    -- Coefficient bound independent of `k` and `μ`
    let M_coeff : ℝ := 1 + ∑ j ∈ Finset.range (p.natDegree + 1),
      ∑ π : Pattern r D, |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π)|
    have hM_pos : 0 < M_coeff := by
      have : 0 ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
          ∑ π : Pattern r D, |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hM_bound : ∀ j ≤ p.natDegree, ∀ π : Pattern r D,
        |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π)| ≤ M_coeff := by
      intro j hj π
      have h1 : |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π)| ≤
          ∑ π' : Pattern r D, |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π')| :=
        Finset.single_le_sum
          (f := fun π' => |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π')|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ π)
      have h2 : (∑ π' : Pattern r D, |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) π')|) ≤
          ∑ j' ∈ Finset.range (p.natDegree + 1),
            ∑ π' : Pattern r D, |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j') π')| :=
        Finset.single_le_sum
          (f := fun j' =>
            ∑ π' : Pattern r D, |evalMv (Fin.append v uStar) (patternPoly D (p.coeff j') π')|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega))
      linarith
    -- Continuity of `Q.eval` + bound on `|ym (φ k)|`
    have hQ_tend : Filter.Tendsto (fun k => Q.eval (ym (φ k))) Filter.atTop (nhds (Q.eval y₀)) :=
      (Polynomial.continuous Q).continuousAt.tendsto.comp hy_tend
    rw [Metric.tendsto_atTop] at hQ_tend hy_tend
    obtain ⟨Ny1, hNy1⟩ := hQ_tend (ε / 2) (by linarith)
    obtain ⟨Ny2, hNy2⟩ := hy_tend 1 (by norm_num)
    let C : ℝ := ((p.natDegree + 1 : ℕ) : ℝ) * (2 * M_coeff) * (1 + (|y₀| + 1)) ^ p.natDegree
    have hC_pos : 0 < C := by positivity
    let K : ℕ := max K0 (Nat.ceil (2 * C / ε) + 1)
    have hK_ge_K0 : K0 ≤ K := le_max_left _ _
    have hK_ge_D : 2 * D + 1 ≤ K := le_trans (le_max_left _ _) hK_ge_K0
    have hK_tail : C * ((2 : ℝ) ^ (expSeq K / 2))⁻¹ < ε / 2 := by
      have h1 : 2 * C / ε < (K : ℝ) := by
        have hceil : 2 * C / ε ≤ (Nat.ceil (2 * C / ε) : ℝ) := Nat.le_ceil _
        have hnat : Nat.ceil (2 * C / ε) + 1 ≤ K := le_max_right _ _
        have hcast : (Nat.ceil (2 * C / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hnat
        linarith
      have h2 : K < 2 ^ K := Nat.lt_two_pow_self
      have h3 : K ≤ expSeq K / 2 := by have := expSeq_ge_two_mul K; omega
      have h4 : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (expSeq K / 2) :=
        pow_le_pow_right₀ (by norm_num) h3
      have h5 : (2 * C / ε) < (2 : ℝ) ^ (expSeq K / 2) := by
        have h2r : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast h2
        linarith
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (expSeq K / 2) := by positivity
      have h6 : 2 * C < (2 : ℝ) ^ (expSeq K / 2) * ε := (div_lt_iff₀ hε).mp h5
      rw [mul_inv_lt_iff₀ hpow_pos]
      linarith
    obtain ⟨NK, hNK_ge, hNK⟩ := hE_lower K hK_ge_K0
    obtain ⟨m, hm_ge, hm_eq⟩ := hfreq (max NK (max Ny1 Ny2))
    let k := N0 + m
    have hk_ge_NK : NK ≤ k := by omega
    have hk_ge_Ny1 : Ny1 ≤ k := by omega
    have hk_ge_Ny2 : Ny2 ≤ k := by omega
    have hk_ge_N0 : N0 ≤ k := by omega
    have hE_ge_K : ∀ i : Fin r, ∀ t ∈ E k i, K ≤ t := hNK k hk_ge_NK
    -- Coefficient error bound at `k`
    let EStar : ℕ := ((μStar m).map expSeq).sum
    have hcoeff_err : ∀ j ≤ p.natDegree,
        |Q.coeff j - (2 : ℝ) ^ EStar * (evalPoly (Fin.append v (um (φ k))) p).coeff j| ≤
          2 * M_coeff * ((2 : ℝ) ^ (expSeq K / 2))⁻¹ := by
      intro j hj
      have hu_eq : um (φ k) = fun i => uStar i + sumFinset (E k i) :=
        funext fun i => hE_decomp k hk_ge_N0 i
      have hP_coeff : (evalPoly (Fin.append v (um (φ k))) p).coeff j =
          ∑ μ ∈ MS k, if hμ : μ.card ≤ D then
            evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
              ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
          else 0 := by
        simp only [evalPoly, Polynomial.coeff_map]
        change evalMv (Fin.append v (um (φ k))) (p.coeff j) = _
        rw [hu_eq]
        exact evalMv_add_sumFinset_eq (p.coeff j) (hD j hj) v uStar (E k)
      have hQ_coeff : Q.coeff j =
          evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) πStar) := by
        simp only [Q, evalPoly, Polynomial.coeff_map, coeff_limitPoly, if_pos hj]
        rfl
      -- Restrict sum from `MS k` to `NZ k`
      have hsum_NZ : (∑ μ ∈ MS k, if hμ : μ.card ≤ D then
            evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
              ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
          else 0) =
          ∑ μ ∈ NZ k, if hμ : μ.card ≤ D then
            evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
              ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
          else 0 := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun μ hμMS hμnot => ?_).symm
        have hμ : μ.card ≤ D := (mem_boundedMultisets.mp hμMS).1
        rw [dif_pos hμ]
        have h0 : evalPoly (Fin.append v uStar) (limitPoly D p (patOf (E k) μ hμ)) = 0 := by
          by_contra hne
          exact hμnot (Finset.mem_filter.mpr ⟨hμMS, hμ, hne⟩)
        have hc0 := congrArg (fun q : Polynomial ℝ => q.coeff j) h0
        simp only [evalPoly, Polynomial.coeff_map, Polynomial.coeff_zero, coeff_limitPoly,
          if_pos hj] at hc0
        change evalMvHom (Fin.append v uStar) _ * _ = 0
        rw [hc0, zero_mul]
      rw [hP_coeff, hsum_NZ, Finset.mul_sum]
      have hmem_star : μStar m ∈ NZ k := hμStar_mem m
      rw [← Finset.add_sum_erase _ _ hmem_star]
      have hstar_term : (2 : ℝ) ^ EStar *
          (if hμ : (μStar m).card ≤ D then
            evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) (μStar m) hμ)) *
              ((2 : ℝ) ^ ((μStar m).map expSeq).sum)⁻¹
          else 0) = Q.coeff j := by
        rw [dif_pos (hμStar_card m), hQ_coeff]
        have hπ : patOf (E k) (μStar m) (hμStar_card m) = πStar := hm_eq
        rw [hπ]
        change (2 : ℝ) ^ EStar * (_ * ((2 : ℝ) ^ EStar)⁻¹) = _
        have hpow_ne : (2 : ℝ) ^ EStar ≠ 0 := by positivity
        field_simp [hpow_ne]
      rw [hstar_term, sub_add_cancel_left, abs_neg]
      -- Bound the erased sum over `NZ k \ {μStar m}`
      have hsupp : ∀ μ ∈ NZ k, ∀ t ∈ μ, K ≤ t := by
        intro μ hμNZ t ht
        have hmem_bi : t ∈ Finset.univ.biUnion (E k) :=
          (mem_boundedMultisets.mp (Finset.mem_filter.mp hμNZ).1).2 t ht
        obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp hmem_bi
        exact hE_ge_K i t hti
      have hterm_le : ∀ μ ∈ (NZ k).erase (μStar m),
          |(2 : ℝ) ^ EStar * (if hμ : μ.card ≤ D then
            evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
              ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
          else 0)| ≤ M_coeff * ((2 : ℝ) ^ ((μ.map expSeq).sum - EStar))⁻¹ := by
        intro μ hμ_er
        have hμNZ : μ ∈ NZ k := (Finset.mem_erase.mp hμ_er).2
        have hμ : μ.card ≤ D := (mem_boundedMultisets.mp (Finset.mem_filter.mp hμNZ).1).1
        rw [dif_pos hμ]
        have hE_le : EStar ≤ (μ.map expSeq).sum := hμStar_min m μ hμNZ
        have hpow_eq : (2 : ℝ) ^ EStar * ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹ =
            ((2 : ℝ) ^ ((μ.map expSeq).sum - EStar))⁻¹ := by
          have hadd : EStar + ((μ.map expSeq).sum - EStar) = (μ.map expSeq).sum := by omega
          conv_lhs => rw [← hadd, pow_add, mul_inv]
          have hne2 : (2 : ℝ) ^ EStar ≠ 0 := by positivity
          field_simp [hne2]
        rw [show (2 : ℝ) ^ EStar *
            (evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
              ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹) =
            evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
              ((2 : ℝ) ^ EStar * ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹) by ring]
        rw [hpow_eq, abs_mul,
          abs_of_pos (a := ((2 : ℝ) ^ ((μ.map expSeq).sum - EStar))⁻¹) (by positivity)]
        exact mul_le_mul_of_nonneg_right (hM_bound j hj (patOf (E k) μ hμ)) (by positivity)
      -- Injectivity of `μ ↦ (μ.map expSeq).sum - EStar` on `(NZ k).erase (μStar m)`
      let diffExp : Multiset ℕ → ℕ := fun μ => (μ.map expSeq).sum - EStar
      have hdiff_inj : Set.InjOn diffExp ((NZ k).erase (μStar m)) := by
        intro μ₁ h1 μ₂ h2 hdeq
        by_contra hne
        have h1NZ := (Finset.mem_erase.mp h1).2
        have h2NZ := (Finset.mem_erase.mp h2).2
        have hc1 := (mem_boundedMultisets.mp (Finset.mem_filter.mp h1NZ).1).1
        have hc2 := (mem_boundedMultisets.mp (Finset.mem_filter.mp h2NZ).1).1
        have hgap := expSeq_multiset_gap hK_ge_D hc1 hc2 (hsupp μ₁ h1NZ) (hsupp μ₂ h2NZ) hne
        have hle1 := hμStar_min m μ₁ h1NZ
        have hle2 := hμStar_min m μ₂ h2NZ
        have hsum_eq : (μ₁.map expSeq).sum = (μ₂.map expSeq).sum := by
          dsimp only [diffExp] at hdeq; omega
        have hposK := expSeq_pos K
        rw [hsum_eq, max_self, min_self] at hgap
        omega
      have hdiff_ge : ∀ t ∈ ((NZ k).erase (μStar m)).image diffExp, expSeq K / 2 ≤ t := by
        intro t ht
        obtain ⟨μ, hμ_er, rfl⟩ := Finset.mem_image.mp ht
        have hμNZ := (Finset.mem_erase.mp hμ_er).2
        have hμ_ne := (Finset.mem_erase.mp hμ_er).1
        have hcμ := (mem_boundedMultisets.mp (Finset.mem_filter.mp hμNZ).1).1
        have hgap := expSeq_multiset_gap hK_ge_D (hμStar_card m) hcμ
          (hsupp (μStar m) hmem_star) (hsupp μ hμNZ) (Ne.symm hμ_ne)
        have hle := hμStar_min m μ hμNZ
        rw [max_eq_right hle, min_eq_left hle] at hgap
        dsimp only [diffExp, EStar]
        omega
      calc |∑ μ ∈ (NZ k).erase (μStar m), (2 : ℝ) ^ EStar *
            (if hμ : μ.card ≤ D then
              evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
                ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
            else 0)|
          ≤ ∑ μ ∈ (NZ k).erase (μStar m), |(2 : ℝ) ^ EStar *
            (if hμ : μ.card ≤ D then
              evalMv (Fin.append v uStar) (patternPoly D (p.coeff j) (patOf (E k) μ hμ)) *
                ((2 : ℝ) ^ (μ.map expSeq).sum)⁻¹
            else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ μ ∈ (NZ k).erase (μStar m), M_coeff * ((2 : ℝ) ^ diffExp μ)⁻¹ :=
            Finset.sum_le_sum hterm_le
        _ = M_coeff * ∑ μ ∈ (NZ k).erase (μStar m), ((2 : ℝ) ^ diffExp μ)⁻¹ :=
            (Finset.mul_sum _ _ _).symm
        _ = M_coeff * ∑ t ∈ ((NZ k).erase (μStar m)).image diffExp, ((2 : ℝ) ^ t)⁻¹ := by
            rw [Finset.sum_image hdiff_inj]
        _ ≤ M_coeff * (2 * ((2 : ℝ) ^ (expSeq K / 2))⁻¹) :=
            mul_le_mul_of_nonneg_left (sum_inv_two_pow_le _ _ hdiff_ge) (le_of_lt hM_pos)
        _ = 2 * M_coeff * ((2 : ℝ) ^ (expSeq K / 2))⁻¹ := by ring
    -- Combine with `eval (ym (φ k)) = 0`!
    have hP_eval0 : (evalPoly (Fin.append v (um (φ k))) p).eval (ym (φ k)) = 0 := hum_root (φ k)
    have hdeg_Q : Q.natDegree ≤ p.natDegree :=
      le_trans Polynomial.natDegree_map_le (natDegree_limitPoly_le D p πStar)
    have hdeg_P : (evalPoly (Fin.append v (um (φ k))) p).natDegree ≤ p.natDegree :=
      Polynomial.natDegree_map_le
    have hQ_eval_eq : Q.eval (ym (φ k)) =
        ∑ j ∈ Finset.range (p.natDegree + 1),
          (Q.coeff j - (2 : ℝ) ^ EStar * (evalPoly (Fin.append v (um (φ k))) p).coeff j) *
            (ym (φ k)) ^ j := by
      have h1 : Q.eval (ym (φ k)) =
          ∑ j ∈ Finset.range (p.natDegree + 1), Q.coeff j * (ym (φ k)) ^ j :=
        Polynomial.eval_eq_sum_range' (p := Q) (by omega) (ym (φ k))
      have h2 : (evalPoly (Fin.append v (um (φ k))) p).eval (ym (φ k)) =
          ∑ j ∈ Finset.range (p.natDegree + 1),
            (evalPoly (Fin.append v (um (φ k))) p).coeff j * (ym (φ k)) ^ j :=
        Polynomial.eval_eq_sum_range'
          (p := evalPoly (Fin.append v (um (φ k))) p) (by omega) (ym (φ k))
      have hsub : Q.eval (ym (φ k)) =
          Q.eval (ym (φ k)) -
            (2 : ℝ) ^ EStar * (evalPoly (Fin.append v (um (φ k))) p).eval (ym (φ k)) := by
        rw [hP_eval0, mul_zero, sub_zero]
      rw [hsub, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hy_abs : |ym (φ k)| ≤ |y₀| + 1 := by
      have hd := hNy2 k hk_ge_Ny2
      rw [Real.dist_eq] at hd
      have := abs_sub_abs_le_abs_sub (ym (φ k)) y₀
      linarith
    have hQ_eval_le : |Q.eval (ym (φ k))| ≤ C * ((2 : ℝ) ^ (expSeq K / 2))⁻¹ := by
      rw [hQ_eval_eq]
      calc |∑ j ∈ Finset.range (p.natDegree + 1),
            (Q.coeff j - (2 : ℝ) ^ EStar * (evalPoly (Fin.append v (um (φ k))) p).coeff j) *
              (ym (φ k)) ^ j|
          ≤ ∑ j ∈ Finset.range (p.natDegree + 1),
            |(Q.coeff j - (2 : ℝ) ^ EStar * (evalPoly (Fin.append v (um (φ k))) p).coeff j) *
              (ym (φ k)) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (p.natDegree + 1),
            (2 * M_coeff * ((2 : ℝ) ^ (expSeq K / 2))⁻¹) * (1 + (|y₀| + 1)) ^ p.natDegree := by
            refine Finset.sum_le_sum fun j hj => ?_
            rw [Finset.mem_range] at hj
            rw [abs_mul, abs_pow]
            have hy_pow : |ym (φ k)| ^ j ≤ (1 + (|y₀| + 1)) ^ p.natDegree := by
              have hle1 : |ym (φ k)| ≤ 1 + (|y₀| + 1) := by linarith
              calc |ym (φ k)| ^ j ≤ (1 + (|y₀| + 1)) ^ j :=
                    pow_le_pow_left₀ (abs_nonneg _) hle1 j
                _ ≤ (1 + (|y₀| + 1)) ^ p.natDegree :=
                    pow_le_pow_right₀ (by linarith [abs_nonneg y₀]) (by omega)
            exact mul_le_mul (hcoeff_err j (by omega)) hy_pow (by positivity) (by positivity)
        _ = C * ((2 : ℝ) ^ (expSeq K / 2))⁻¹ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp only [C]; ring
    have hdiff_Q : |Q.eval y₀ - Q.eval (ym (φ k))| < ε / 2 := by
      have hd := hNy1 k hk_ge_Ny1
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact hd
    have hfinal : |Q.eval y₀| < ε := by
      have htri : |Q.eval y₀| ≤ |Q.eval y₀ - Q.eval (ym (φ k))| + |Q.eval (ym (φ k))| := by
        simpa using abs_add_le (Q.eval y₀ - Q.eval (ym (φ k))) (Q.eval (ym (φ k)))
      linarith
    exact lt_irrefl ε hfinal
  exact ⟨uStar, πStar, huStar, hQ_ne, hQ_zero⟩

end OMA_P463947_Taylor

namespace OMA_P463947_QE

open FirstOrder FirstOrder.Language OMA.S_mo_463947 OMA_P463947 OMA_P463947_RCF OMA_P463947_Taylor

/-! ### Section 4: `RCFForm` QE, `UBounded` QE for `R_{U0}`, and `langRU` translation -/

/-! #### Small `@[simp]` lemmas for `evalMv` and `Fin.append`/`Fin.snoc` -/

@[simp] lemma evalMv_zero {n : ℕ} (v : Fin n → ℝ) : evalMv v 0 = 0 := by
  change evalMvHom v 0 = 0; exact map_zero _

@[simp] lemma evalMv_one {n : ℕ} (v : Fin n → ℝ) : evalMv v 1 = 1 := by
  change evalMvHom v 1 = 1; exact map_one _

@[simp] lemma evalMv_X {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : evalMv v (MvPolynomial.X i) = v i := by
  simp [evalMv]

@[simp] lemma evalMv_neg {n : ℕ} (v : Fin n → ℝ) (p : MvPolynomial (Fin n) ℤ) :
    evalMv v (-p) = -evalMv v p := by
  change evalMvHom v (-p) = -evalMvHom v p; exact map_neg _ _

@[simp] lemma evalMv_add {n : ℕ} (v : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℤ) :
    evalMv v (p + q) = evalMv v p + evalMv v q := by
  change evalMvHom v (p + q) = evalMvHom v p + evalMvHom v q; exact map_add _ _ _

@[simp] lemma evalMv_sub {n : ℕ} (v : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℤ) :
    evalMv v (p - q) = evalMv v p - evalMv v q := by
  change evalMvHom v (p - q) = evalMvHom v p - evalMvHom v q; exact map_sub _ _ _

@[simp] lemma evalMv_mul {n : ℕ} (v : Fin n → ℝ) (p q : MvPolynomial (Fin n) ℤ) :
    evalMv v (p * q) = evalMv v p * evalMv v q := by
  change evalMvHom v (p * q) = evalMvHom v p * evalMvHom v q; exact map_mul _ _ _

@[simp] lemma evalMv_rename {n m : ℕ} (ρ : Fin n → Fin m) (w : Fin m → ℝ)
    (p : MvPolynomial (Fin n) ℤ) :
    evalMv w (MvPolynomial.rename ρ p) = evalMv (w ∘ ρ) p :=
  MvPolynomial.eval₂_rename _ _ _ _

lemma append_zero_eq {n : ℕ} (v : Fin n → ℝ) (z : Fin 0 → ℝ) : Fin.append v z = v := by
  funext i
  exact Fin.append_left v z i

lemma append_castAdd_comp {n r : ℕ} (v : Fin n → ℝ) (u : Fin r → ℝ) :
    Fin.append v u ∘ Fin.castAdd r = v := by
  funext i
  exact Fin.append_left v u i

lemma append_natAdd_apply {n r : ℕ} (v : Fin n → ℝ) (u : Fin r → ℝ) (j : Fin r) :
    Fin.append v u (Fin.natAdd n j) = u j :=
  Fin.append_right v u j

lemma snoc_castSucc_comp {n : ℕ} (v : Fin n → ℝ) (a : ℝ) :
    Fin.snoc v a ∘ Fin.castSucc = v := by
  funext i; simp

lemma append_snoc {n k : ℕ} (v : Fin n → ℝ) (z : Fin k → ℝ) (a : ℝ) :
    Fin.append v (Fin.snoc z a) = Fin.snoc (Fin.append v z) a := by
  funext i
  by_cases h1 : i.val < n
  · have hi1 : i = Fin.castAdd (k + 1) ⟨i.val, h1⟩ := Fin.ext rfl
    have hi2 : Fin.castAdd (k + 1) ⟨i.val, h1⟩ = Fin.castSucc (Fin.castAdd k ⟨i.val, h1⟩) :=
      Fin.ext rfl
    rw [hi1, Fin.append_left, hi2, Fin.snoc_castSucc, Fin.append_left]
  · by_cases h2 : i.val < n + k
    · have hi1 : i = Fin.natAdd n (Fin.castSucc (⟨i.val - n, by omega⟩ : Fin k)) :=
        Fin.ext (show i.val = n + (i.val - n) by omega)
      have hi2 : Fin.natAdd n (Fin.castSucc (⟨i.val - n, by omega⟩ : Fin k)) =
          Fin.castSucc (Fin.natAdd n (⟨i.val - n, by omega⟩ : Fin k)) := Fin.ext rfl
      rw [hi1, Fin.append_right, Fin.snoc_castSucc, hi2, Fin.snoc_castSucc, Fin.append_right]
    · have hi1 : i = Fin.natAdd n (Fin.last k) :=
        Fin.ext (show i.val = n + k by omega)
      have hi2 : Fin.natAdd n (Fin.last k) = Fin.last (n + k) := Fin.ext rfl
      rw [hi1, Fin.append_right, Fin.snoc_last, hi2]
      exact (Fin.snoc_last (α := fun _ => ℝ) a (Fin.append v z)).symm

/-- General first-order real-closed-field formulas over polynomial atoms. -/
inductive RCFForm : ℕ → Type
  | polyEq {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : RCFForm n
  | polyPos {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : RCFForm n
  | neg {n : ℕ} (φ : RCFForm n) : RCFForm n
  | and {n : ℕ} (φ ψ : RCFForm n) : RCFForm n
  | ex {n : ℕ} (φ : RCFForm (n + 1)) : RCFForm n

namespace RCFForm

def eval : {n : ℕ} → RCFForm n → (Fin n → ℝ) → Prop
  | _, .polyEq p, v => evalMv v p = 0
  | _, .polyPos p, v => 0 < evalMv v p
  | _, .neg φ, v => ¬ φ.eval v
  | _, .and φ ψ, v => φ.eval v ∧ ψ.eval v
  | _, .ex φ, v => ∃ y : ℝ, φ.eval (Fin.snoc v y)

def or {n : ℕ} (φ ψ : RCFForm n) : RCFForm n := .neg (.and (.neg φ) (.neg ψ))
def imp {n : ℕ} (φ ψ : RCFForm n) : RCFForm n := .or (.neg φ) ψ
def all {n : ℕ} (φ : RCFForm (n + 1)) : RCFForm n := .neg (.ex (.neg φ))
def true (n : ℕ) : RCFForm n := .polyEq 0
def false (n : ℕ) : RCFForm n := .polyPos 0
def polyNe {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : RCFForm n := .neg (.polyEq p)
def polyLt {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : RCFForm n := .polyPos (-p)

lemma eval_or {n : ℕ} (φ ψ : RCFForm n) (v : Fin n → ℝ) :
    (φ.or ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  simp only [or, eval]; tauto

lemma eval_imp {n : ℕ} (φ ψ : RCFForm n) (v : Fin n → ℝ) :
    (φ.imp ψ).eval v ↔ (φ.eval v → ψ.eval v) := by
  simp only [imp, eval_or, eval]; tauto

lemma eval_all {n : ℕ} (φ : RCFForm (n + 1)) (v : Fin n → ℝ) :
    φ.all.eval v ↔ ∀ y : ℝ, φ.eval (Fin.snoc v y) := by
  simp only [all, eval]; push Not; rfl

lemma eval_true {n : ℕ} (v : Fin n → ℝ) : (true n).eval v := by
  simp [true, eval]

lemma eval_false {n : ℕ} (v : Fin n → ℝ) : ¬ (false n).eval v := by
  simp [false, eval]

lemma eval_polyNe {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (v : Fin n → ℝ) :
    (polyNe p).eval v ↔ evalMv v p ≠ 0 := Iff.rfl

lemma eval_polyLt {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (v : Fin n → ℝ) :
    (polyLt p).eval v ↔ evalMv v p < 0 := by
  simp [polyLt, eval]

def conjList {n : ℕ} : List (RCFForm n) → RCFForm n
  | [] => .true n
  | φ :: L => .and φ (conjList L)

lemma eval_conjList {n : ℕ} (L : List (RCFForm n)) (v : Fin n → ℝ) :
    (conjList L).eval v ↔ ∀ φ ∈ L, φ.eval v := by
  induction L with
  | nil => simp [conjList, eval_true]
  | cons φ rest ih => simp [conjList, eval, ih]

def disjList {n : ℕ} : List (RCFForm n) → RCFForm n
  | [] => .false n
  | φ :: L => .or φ (disjList L)

lemma eval_disjList {n : ℕ} (L : List (RCFForm n)) (v : Fin n → ℝ) :
    (disjList L).eval v ↔ ∃ φ ∈ L, φ.eval v := by
  induction L with
  | nil => simp [disjList, eval_false]
  | cons φ rest ih => simp [disjList, eval_or, ih]

def rename {n m : ℕ} (ρ : Fin n → Fin m) : RCFForm n → RCFForm m
  | .polyEq p => .polyEq (MvPolynomial.rename ρ p)
  | .polyPos p => .polyPos (MvPolynomial.rename ρ p)
  | .neg φ => .neg (φ.rename ρ)
  | .and φ ψ => .and (φ.rename ρ) (ψ.rename ρ)
  | .ex φ => .ex (φ.rename (Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m)))

lemma eval_rename {n m : ℕ} (ρ : Fin n → Fin m) (φ : RCFForm n) (w : Fin m → ℝ) :
    (φ.rename ρ).eval w ↔ φ.eval (w ∘ ρ) := by
  induction φ generalizing m with
  | polyEq p => simp [rename, eval]
  | polyPos p => simp [rename, eval]
  | neg φ ih => simp [rename, eval, ih]
  | and φ ψ ih1 ih2 => simp [rename, eval, ih1, ih2]
  | ex φ ih =>
    simp only [rename, eval]
    refine exists_congr fun y => ?_
    rw [ih]
    have hcomp : Fin.snoc w y ∘ Fin.snoc (fun i => (ρ i).castSucc) (Fin.last m) =
        Fin.snoc (w ∘ ρ) y := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp
    rw [hcomp]

def exFin : {n : ℕ} → (k : ℕ) → RCFForm (n + k) → RCFForm n
  | _, 0, φ => φ
  | _, k + 1, φ => exFin k (.ex φ)

lemma eval_exFin {n : ℕ} (k : ℕ) (φ : RCFForm (n + k)) (v : Fin n → ℝ) :
    (exFin k φ).eval v ↔ ∃ z : Fin k → ℝ, φ.eval (Fin.append v z) := by
  induction k with
  | zero =>
    simp only [exFin]
    constructor
    · intro h; exact ⟨Fin.elim0, by rwa [append_zero_eq]⟩
    · rintro ⟨z, hz⟩; rwa [append_zero_eq] at hz
  | succ k ih =>
    simp only [exFin, ih, eval]
    constructor
    · rintro ⟨z, a, h⟩
      exact ⟨Fin.snoc z a, by rwa [append_snoc]⟩
    · rintro ⟨z, hz⟩
      refine ⟨Fin.init z, z (Fin.last k), ?_⟩
      rw [← append_snoc, Fin.snoc_init_self]
      exact hz

end RCFForm

/-- Full quantifier elimination for `RCFForm`: every `RCFForm n` is equivalent to a `QFForm n`. -/
theorem rcf_qe {n : ℕ} (φ : RCFForm n) :
    ∃ ψ : QFForm n, ∀ v : Fin n → ℝ, ψ.eval v ↔ φ.eval v := by
  induction φ with
  | polyEq p => exact ⟨.polyEq p, fun _ => Iff.rfl⟩
  | polyPos p => exact ⟨.polyPos p, fun _ => Iff.rfl⟩
  | neg φ ih =>
    obtain ⟨ψ, hψ⟩ := ih
    exact ⟨.neg ψ, fun v => not_congr (hψ v)⟩
  | and φ₁ φ₂ ih1 ih2 =>
    obtain ⟨ψ₁, hψ₁⟩ := ih1
    obtain ⟨ψ₂, hψ₂⟩ := ih2
    exact ⟨.and ψ₁ ψ₂, fun v => and_congr (hψ₁ v) (hψ₂ v)⟩
  | ex φ ih =>
    obtain ⟨ψ₁, hψ₁⟩ := ih
    obtain ⟨ψ₂, hψ₂⟩ := rcf_elim_one ψ₁
    refine ⟨ψ₂, fun v => ?_⟩
    rw [← hψ₂ v]
    exact exists_congr fun y => hψ₁ (Fin.snoc v y)

def rcfQE {n : ℕ} (φ : RCFForm n) : QFForm n := (rcf_qe φ).choose

lemma eval_rcfQE {n : ℕ} (φ : RCFForm n) (v : Fin n → ℝ) :
    (rcfQE φ).eval v ↔ φ.eval v := (rcf_qe φ).choose_spec v

/-! #### `fromUniLast` and `rcfIsJthRoot` -/

/-- Convert a univariate polynomial over `ℤ[x_0, ..., x_{m-1}]` into `ℤ[x_0, ..., x_{m-1}, y]`. -/
def fromUniLast {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) ℤ)) : MvPolynomial (Fin (m + 1)) ℤ :=
  ∑ k ∈ Finset.range (Q.natDegree + 1),
    MvPolynomial.rename Fin.castSucc (Q.coeff k) * (MvPolynomial.X (Fin.last m)) ^ k

lemma evalMv_fromUniLast {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) ℤ))
    (w : Fin m → ℝ) (y : ℝ) :
    evalMv (Fin.snoc w y) (fromUniLast Q) = (evalPoly w Q).eval y := by
  unfold fromUniLast evalMv
  change evalMvHom (Fin.snoc w y) _ = _
  rw [map_sum]
  have hdeg : (evalPoly w Q).natDegree < Q.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [Polynomial.eval_eq_sum_range' (p := evalPoly w Q) (n := Q.natDegree + 1) hdeg y]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow]
  have h1 : evalMvHom (Fin.snoc w y) (MvPolynomial.rename Fin.castSucc (Q.coeff k)) =
      (evalPoly w Q).coeff k := by
    simp only [evalMvHom, evalPoly, Polynomial.coeff_map, MvPolynomial.eval₂Hom_rename,
      snoc_castSucc_comp]
  have h2 : evalMvHom (Fin.snoc w y) (MvPolynomial.X (Fin.last m)) = y := by
    simp [evalMvHom]
  rw [h1, h2]

/-- `RCFForm m` asserting `evalPoly w Q ≠ 0`. -/
def rcfPolyNeZero {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) ℤ)) : RCFForm m :=
  RCFForm.disjList ((List.range (Q.natDegree + 1)).map fun k => RCFForm.polyNe (Q.coeff k))

lemma eval_rcfPolyNeZero {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) ℤ)) (w : Fin m → ℝ) :
    (rcfPolyNeZero Q).eval w ↔ evalPoly w Q ≠ 0 := by
  unfold rcfPolyNeZero
  rw [RCFForm.eval_disjList]
  simp only [List.mem_map, List.mem_range, exists_exists_and_eq_and, RCFForm.eval_polyNe]
  constructor
  · rintro ⟨k, _, hk⟩ h0
    apply hk
    have := congrArg (fun q : Polynomial ℝ => q.coeff k) h0
    simpa [evalPoly, evalMv, evalMvHom] using this
  · intro hne
    by_contra hall
    apply hne
    ext k
    simp only [evalPoly, Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hk : k ≤ Q.natDegree
    · by_contra hck
      exact hall ⟨k, by omega, hck⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

/-- `RCFForm (m + 1)` asserting `y` is the `j`-th real root (0-indexed, strictly increasing)
of the nonzero real polynomial `evalPoly w Q`. -/
def rcfIsJthRoot {m : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin m) ℤ)) : RCFForm (m + 1) :=
  let P : MvPolynomial (Fin (m + 1)) ℤ := fromUniLast Q
  let evalAt (idx : Fin (m + 1 + j)) : MvPolynomial (Fin (m + 1 + j)) ℤ :=
    MvPolynomial.rename (Fin.snoc (fun i : Fin m => ⟨i.val, by omega⟩) idx) P
  let yIdx : Fin (m + 1 + j) := ⟨m, by omega⟩
  let zIdx (i : Fin j) : Fin (m + 1 + j) := Fin.natAdd (m + 1) i
  let condRoots : RCFForm (m + 1 + j) :=
    RCFForm.conjList ((List.finRange j).map fun i =>
      RCFForm.and
        (RCFForm.polyEq (evalAt (zIdx i)))
        (RCFForm.polyPos (MvPolynomial.X yIdx - MvPolynomial.X (zIdx i))))
  let condOrd : RCFForm (m + 1 + j) :=
    RCFForm.conjList ((List.finRange j).flatMap fun i₁ =>
      (List.finRange j).filterMap fun i₂ =>
        if i₁.val < i₂.val then
          some (RCFForm.polyPos (MvPolynomial.X (zIdx i₂) - MvPolynomial.X (zIdx i₁)))
        else none)
  let zPrimeIdx : Fin (m + 1 + j + 1) := Fin.last (m + 1 + j)
  let evalAtZPrime : MvPolynomial (Fin (m + 1 + j + 1)) ℤ :=
    MvPolynomial.rename (Fin.snoc (fun i : Fin m => ⟨i.val, by omega⟩) zPrimeIdx) P
  let condExhaust : RCFForm (m + 1 + j) :=
    RCFForm.all
      (RCFForm.imp
        (RCFForm.and
          (RCFForm.polyPos (MvPolynomial.X yIdx.castSucc - MvPolynomial.X zPrimeIdx))
          (RCFForm.polyEq evalAtZPrime))
        (RCFForm.disjList ((List.finRange j).map fun i =>
          RCFForm.polyEq (MvPolynomial.X zPrimeIdx - MvPolynomial.X (zIdx i).castSucc))))
  RCFForm.and ((rcfPolyNeZero Q).rename Fin.castSucc)
    (RCFForm.and (RCFForm.polyEq P)
      (RCFForm.exFin j (RCFForm.and condRoots (RCFForm.and condOrd condExhaust))))

lemma eval_rcfIsJthRoot {m : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin m) ℤ))
    (w : Fin m → ℝ) (y : ℝ) :
    (rcfIsJthRoot j Q).eval (Fin.snoc w y) ↔
      evalPoly w Q ≠ 0 ∧ (evalPoly w Q).eval y = 0 ∧
      ∃ z : Fin j → ℝ,
        (∀ i : Fin j, (evalPoly w Q).eval (z i) = 0 ∧ z i < y) ∧
        (∀ i₁ i₂ : Fin j, i₁ < i₂ → z i₁ < z i₂) ∧
        (∀ z' : ℝ, z' < y → (evalPoly w Q).eval z' = 0 → ∃ i : Fin j, z' = z i) := by
  unfold rcfIsJthRoot
  simp only [RCFForm.eval, RCFForm.eval_rename, RCFForm.eval_exFin, eval_rcfPolyNeZero,
    evalMv_fromUniLast, snoc_castSucc_comp]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun z => ?_
  have hy_val : Fin.append (Fin.snoc w y) z ⟨m, by omega⟩ = y := by
    have hidx : (⟨m, by omega⟩ : Fin (m + 1 + j)) = Fin.castAdd j (Fin.last m) := Fin.ext rfl
    rw [hidx]
    change (Fin.append (Fin.snoc w y) z ∘ Fin.castAdd j) (Fin.last m) = y
    rw [append_castAdd_comp, Fin.snoc_last]
  have hz_val : ∀ i : Fin j, Fin.append (Fin.snoc w y) z (Fin.natAdd (m + 1) i) = z i :=
    append_natAdd_apply (Fin.snoc w y) z
  have hw_val : ∀ k : Fin m, Fin.append (Fin.snoc w y) z ⟨k.val, by omega⟩ = w k := by
    intro k
    have hidx : (⟨k.val, by omega⟩ : Fin (m + 1 + j)) =
        Fin.castAdd j (Fin.castSucc k) := Fin.ext rfl
    rw [hidx]
    change (Fin.append (Fin.snoc w y) z ∘ Fin.castAdd j) (Fin.castSucc k) = w k
    rw [append_castAdd_comp, Fin.snoc_castSucc]
  have heval_z : ∀ i : Fin j,
      evalMv (Fin.append (Fin.snoc w y) z)
        (MvPolynomial.rename (Fin.snoc (fun k : Fin m => ⟨k.val, by omega⟩) (Fin.natAdd (m + 1) i))
          (fromUniLast Q)) = (evalPoly w Q).eval (z i) := by
    intro i
    rw [evalMv_rename]
    have hc : Fin.append (Fin.snoc w y) z ∘
        Fin.snoc (fun k : Fin m => ⟨k.val, by omega⟩) (Fin.natAdd (m + 1) i) =
          Fin.snoc w (z i) := by
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp [hz_val i]
      · intro k'; simp [hw_val k']
    rw [hc, evalMv_fromUniLast]
  have heval_zp : ∀ z' : ℝ,
      evalMv (Fin.snoc (Fin.append (Fin.snoc w y) z) z')
        (MvPolynomial.rename (Fin.snoc (fun k : Fin m => ⟨k.val, by omega⟩) (Fin.last (m + 1 + j)))
          (fromUniLast Q)) = (evalPoly w Q).eval z' := by
    intro z'
    rw [evalMv_rename]
    have hc : Fin.snoc (Fin.append (Fin.snoc w y) z) z' ∘
        Fin.snoc (fun k : Fin m => ⟨k.val, by omega⟩) (Fin.last (m + 1 + j)) = Fin.snoc w z' := by
      funext k
      refine Fin.lastCases ?_ ?_ k
      · simp
      · intro k'
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        have hk' : (⟨k'.val, by omega⟩ : Fin (m + 1 + j + 1)) =
            Fin.castSucc (⟨k'.val, by omega⟩ : Fin (m + 1 + j)) := Fin.ext rfl
        rw [hk', Fin.snoc_castSucc, hw_val k']
    rw [hc, evalMv_fromUniLast]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [RCFForm.eval_conjList]
    constructor
    · intro h i
      have hi := h _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      simp only [RCFForm.eval, heval_z, evalMv_sub, evalMv_X, hy_val, hz_val, sub_pos] at hi
      exact hi
    · intro h φ hφ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      simp only [RCFForm.eval, heval_z, evalMv_sub, evalMv_X, hy_val, hz_val, sub_pos]
      exact h i
  · rw [RCFForm.eval_conjList]
    constructor
    · intro h i₁ i₂ hlt
      have hmem : RCFForm.polyPos (MvPolynomial.X (Fin.natAdd (m + 1) i₂) -
            MvPolynomial.X (Fin.natAdd (m + 1) i₁)) ∈
          (List.finRange j).flatMap fun a => (List.finRange j).filterMap fun b =>
            if a.val < b.val then
              some (RCFForm.polyPos (MvPolynomial.X (Fin.natAdd (m + 1) b) -
                MvPolynomial.X (Fin.natAdd (m + 1) a)))
            else none := by
        rw [List.mem_flatMap]
        refine ⟨i₁, List.mem_finRange i₁, ?_⟩
        rw [List.mem_filterMap]
        exact ⟨i₂, List.mem_finRange i₂, by simp [show i₁.val < i₂.val from hlt]⟩
      have hi := h _ hmem
      simp only [RCFForm.eval, evalMv_sub, evalMv_X, hz_val, sub_pos] at hi
      exact hi
    · intro h φ hφ
      rw [List.mem_flatMap] at hφ
      obtain ⟨i₁, _, hφ2⟩ := hφ
      rw [List.mem_filterMap] at hφ2
      obtain ⟨i₂, _, hsome⟩ := hφ2
      split_ifs at hsome with hlt
      · cases hsome
        simp only [RCFForm.eval, evalMv_sub, evalMv_X, hz_val, sub_pos]
        exact h i₁ i₂ hlt
  · rw [RCFForm.eval_all]
    refine forall_congr' fun z' => ?_
    rw [RCFForm.eval_imp, RCFForm.eval_disjList]
    simp only [RCFForm.eval, heval_zp, evalMv_sub, evalMv_X, Fin.snoc_castSucc, Fin.snoc_last,
      hy_val, sub_pos]
    constructor
    · intro h hzlt hz0
      obtain ⟨φ, hφ, hφeval⟩ := h ⟨hzlt, hz0⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hφ
      simp only [RCFForm.eval, evalMv_sub, evalMv_X, Fin.snoc_castSucc, Fin.snoc_last,
        hz_val, sub_eq_zero] at hφeval
      exact ⟨i, hφeval⟩
    · rintro h ⟨hzlt, hz0⟩
      obtain ⟨i, hi⟩ := h hzlt hz0
      refine ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
      simp only [RCFForm.eval, evalMv_sub, evalMv_X, Fin.snoc_castSucc, Fin.snoc_last,
        hz_val, sub_eq_zero]
      exact hi

/-- Uniqueness of the `j`-th real root! -/
lemma rcfIsJthRoot_unique {m : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin m) ℤ))
    (w : Fin m → ℝ) {y₁ y₂ : ℝ}
    (h1 : (rcfIsJthRoot j Q).eval (Fin.snoc w y₁))
    (h2 : (rcfIsJthRoot j Q).eval (Fin.snoc w y₂)) : y₁ = y₂ := by
  rw [eval_rcfIsJthRoot] at h1 h2
  have hnotlt : ∀ {a b : ℝ},
      (evalPoly w Q).eval a = 0 →
      (∃ z : Fin j → ℝ, (∀ i, (evalPoly w Q).eval (z i) = 0 ∧ z i < a) ∧
        (∀ i₁ i₂, i₁ < i₂ → z i₁ < z i₂)) →
      (∃ z : Fin j → ℝ, (∀ z', z' < b → (evalPoly w Q).eval z' = 0 → ∃ i, z' = z i)) →
      ¬ (a < b) := by
    intro a b ha ⟨z₁, hz₁, hord₁⟩ ⟨z₂, hexh₂⟩ hab
    have hmap : ∀ k : Fin (j + 1), ∃ i : Fin j,
        (if hk : k.val < j then z₁ ⟨k.val, hk⟩ else a) = z₂ i := by
      intro k
      split_ifs with hk
      · exact hexh₂ (z₁ ⟨k.val, hk⟩) (lt_trans (hz₁ ⟨k.val, hk⟩).2 hab) (hz₁ ⟨k.val, hk⟩).1
      · exact hexh₂ a hab ha
    choose g hg using hmap
    have hginj : Function.Injective g := by
      intro k₁ k₂ heq
      have hv : (if hk : k₁.val < j then z₁ ⟨k₁.val, hk⟩ else a) =
          (if hk : k₂.val < j then z₁ ⟨k₂.val, hk⟩ else a) := by
        rw [hg k₁, hg k₂, heq]
      by_cases h1k : k₁.val < j <;> by_cases h2k : k₂.val < j <;>
        simp only [h1k, h2k, dite_true, dite_false] at hv
      · by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact ne_of_lt (hord₁ ⟨k₁.val, h1k⟩ ⟨k₂.val, h2k⟩ hlt) hv
        · exact ne_of_gt (hord₁ ⟨k₂.val, h2k⟩ ⟨k₁.val, h1k⟩ hgt) hv
      · exact absurd hv (ne_of_lt (hz₁ ⟨k₁.val, h1k⟩).2)
      · exact absurd hv.symm (ne_of_lt (hz₁ ⟨k₂.val, h2k⟩).2)
      · exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective g hginj
    simp at hcard
  rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
  · obtain ⟨_, hr₁, z₁, hz₁, hord₁, _⟩ := h1
    obtain ⟨_, _, z₂, _, _, hexh₂⟩ := h2
    exact absurd hlt (hnotlt hr₁ ⟨z₁, hz₁, hord₁⟩ ⟨z₂, hexh₂⟩)
  · rfl
  · obtain ⟨_, _, z₁, _, _, hexh₁⟩ := h1
    obtain ⟨_, hr₂, z₂, hz₂, hord₂, _⟩ := h2
    exact absurd hgt (hnotlt hr₂ ⟨z₂, hz₂, hord₂⟩ ⟨z₁, hexh₁⟩)

/-- Every real root `y` of nonzero `evalPoly w Q` is the `j`-th root for some `j < Q.natDegree`. -/
lemma exists_rcfIsJthRoot_of_root {m : ℕ} (Q : Polynomial (MvPolynomial (Fin m) ℤ))
    (w : Fin m → ℝ) (y : ℝ) (hne : evalPoly w Q ≠ 0) (hy : (evalPoly w Q).eval y = 0) :
    ∃ j : Fin Q.natDegree, (rcfIsJthRoot j.val Q).eval (Fin.snoc w y) := by
  classical
  let R : Finset ℝ := (evalPoly w Q).roots.toFinset
  let S : Finset ℝ := R.filter (· < y)
  have hyR : y ∈ R := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hy)
  have hSsub : S ⊂ R := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨y, hyR, fun hyS => lt_irrefl y (Finset.mem_filter.mp hyS).2⟩
  have hScard_lt : S.card < Q.natDegree := by
    have h1 : S.card < R.card := Finset.card_lt_card hSsub
    have h2 : R.card ≤ (evalPoly w Q).roots.card := Multiset.toFinset_card_le _
    have h3 : (evalPoly w Q).roots.card ≤ (evalPoly w Q).natDegree := Polynomial.card_roots' _
    have h4 : (evalPoly w Q).natDegree ≤ Q.natDegree := Polynomial.natDegree_map_le
    omega
  let e : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  refine ⟨⟨S.card, hScard_lt⟩, ?_⟩
  rw [eval_rcfIsJthRoot]
  refine ⟨hne, hy, fun i => e i, ?_, ?_, ?_⟩
  · intro i
    have hmem : e i ∈ S := S.orderEmbOfFin_mem rfl i
    have hmemR := (Finset.mem_filter.mp hmem).1
    have hlt := (Finset.mem_filter.mp hmem).2
    exact ⟨(Polynomial.mem_roots hne).mp (Multiset.mem_toFinset.mp hmemR), hlt⟩
  · intro i₁ i₂ hlt
    exact e.strictMono hlt
  · intro z' hz' hroot
    have hz'S : z' ∈ S := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hroot), hz'⟩
    have hrange : z' ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hz'S
    obtain ⟨i, rfl⟩ := hrange
    exact ⟨i, rfl⟩

/-! #### `UBounded` formulas, `toUniY`, `substUnique`, and `elimY` -/

/-- Formulas with only `U0`-bounded quantifiers over polynomial atoms. -/
inductive UBounded : ℕ → Type
  | polyEq {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : UBounded n
  | polyPos {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : UBounded n
  | neg {n : ℕ} (φ : UBounded n) : UBounded n
  | and {n : ℕ} (φ ψ : UBounded n) : UBounded n
  | existsU {n : ℕ} (φ : UBounded (n + 1)) : UBounded n

namespace UBounded

def eval : {n : ℕ} → UBounded n → (Fin n → ℝ) → Prop
  | _, .polyEq p, v => evalMv v p = 0
  | _, .polyPos p, v => 0 < evalMv v p
  | _, .neg φ, v => ¬ φ.eval v
  | _, .and φ ψ, v => φ.eval v ∧ ψ.eval v
  | _, .existsU φ, v => ∃ u ∈ U0, φ.eval (Fin.snoc v u)

def ofQF {n : ℕ} : QFForm n → UBounded n
  | .polyEq p => .polyEq p
  | .polyPos p => .polyPos p
  | .neg φ => .neg (ofQF φ)
  | .and φ ψ => .and (ofQF φ) (ofQF ψ)

lemma eval_ofQF {n : ℕ} (φ : QFForm n) (v : Fin n → ℝ) :
    (ofQF φ).eval v ↔ φ.eval v := by
  induction φ with
  | polyEq p => rfl
  | polyPos p => rfl
  | neg φ ih => exact not_congr ih
  | and φ ψ ih1 ih2 => exact and_congr ih1 ih2

def or {n : ℕ} (φ ψ : UBounded n) : UBounded n := .neg (.and (.neg φ) (.neg ψ))
def false (n : ℕ) : UBounded n := .polyPos 0

lemma eval_or {n : ℕ} (φ ψ : UBounded n) (v : Fin n → ℝ) :
    (φ.or ψ).eval v ↔ φ.eval v ∨ ψ.eval v := by
  simp only [or, eval]; tauto

lemma eval_false {n : ℕ} (v : Fin n → ℝ) : ¬ (false n).eval v := by
  simp [false, eval]

def disjList {n : ℕ} : List (UBounded n) → UBounded n
  | [] => .false n
  | φ :: L => .or φ (disjList L)

lemma eval_disjList {n : ℕ} (L : List (UBounded n)) (v : Fin n → ℝ) :
    (disjList L).eval v ↔ ∃ φ ∈ L, φ.eval v := by
  induction L with
  | nil => simp [disjList, eval_false]
  | cons φ rest ih => simp [disjList, eval_or, ih]

def existsUFin : {n : ℕ} → (r : ℕ) → UBounded (n + r) → UBounded n
  | _, 0, φ => φ
  | _, r + 1, φ => existsUFin r (.existsU φ)

lemma eval_existsUFin {n : ℕ} (r : ℕ) (φ : UBounded (n + r)) (v : Fin n → ℝ) :
    (existsUFin r φ).eval v ↔ ∃ u : Fin r → ℝ, (∀ i, u i ∈ U0) ∧ φ.eval (Fin.append v u) := by
  induction r with
  | zero =>
    simp only [existsUFin]
    constructor
    · intro h; exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rwa [append_zero_eq]⟩
    · rintro ⟨u, _, hu⟩; rwa [append_zero_eq] at hu
  | succ r ih =>
    simp only [existsUFin, ih, eval]
    constructor
    · rintro ⟨u, hu, a, ha, h⟩
      refine ⟨Fin.snoc u a,
        fun i => Fin.lastCases (by simpa using ha) (fun j => by simpa using hu j) i, ?_⟩
      rwa [append_snoc]
    · rintro ⟨u, hu, h⟩
      refine ⟨Fin.init u, fun j => hu j.castSucc, u (Fin.last r), hu (Fin.last r), ?_⟩
      rw [← append_snoc, Fin.snoc_init_self]
      exact h

end UBounded

/-- Vector `(v, y, u)` in `Fin (n + 1 + r) → ℝ`. -/
def vecVY {n r : ℕ} (v : Fin n → ℝ) (y : ℝ) (u : Fin r → ℝ) : Fin (n + 1 + r) → ℝ :=
  Fin.append (Fin.snoc v y) u

lemma vecVY_zero {n : ℕ} (v : Fin n → ℝ) (y : ℝ) (u : Fin 0 → ℝ) :
    vecVY v y u = Fin.snoc v y :=
  append_zero_eq (Fin.snoc v y) u

lemma snoc_vecVY {n r : ℕ} (v : Fin n → ℝ) (y : ℝ) (u : Fin r → ℝ) (a : ℝ) :
    Fin.snoc (vecVY v y u) a = vecVY v y (Fin.snoc u a) :=
  (append_snoc (Fin.snoc v y) u a).symm

/-- Extract variable `n` (the `y` variable) from `MvPolynomial (Fin (n + 1 + r)) ℤ` as
`Polynomial.X`, leaving `(v, u) : Fin (n + r)` as coefficients. -/
def toUniY {n r : ℕ} (p : MvPolynomial (Fin (n + 1 + r)) ℤ) :
    Polynomial (MvPolynomial (Fin (n + r)) ℤ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun k : Fin (n + 1 + r) =>
      if hk : k.val < n then Polynomial.C (MvPolynomial.X ⟨k.val, by omega⟩)
      else if hk2 : k.val = n then Polynomial.X
      else Polynomial.C (MvPolynomial.X ⟨k.val - 1, by omega⟩)) p

lemma eval_evalPoly_toUniY {n r : ℕ} (p : MvPolynomial (Fin (n + 1 + r)) ℤ)
    (v : Fin n → ℝ) (y : ℝ) (u : Fin r → ℝ) :
    (evalPoly (Fin.append v u) (toUniY p)).eval y = evalMv (vecVY v y u) p := by
  let lhs : MvPolynomial (Fin (n + 1 + r)) ℤ →+* ℝ :=
    ((Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (evalMvHom (Fin.append v u)))).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
        (fun k : Fin (n + 1 + r) =>
          if hk : k.val < n then Polynomial.C (MvPolynomial.X ⟨k.val, by omega⟩)
          else if hk2 : k.val = n then Polynomial.X
          else Polynomial.C (MvPolynomial.X ⟨k.val - 1, by omega⟩)))
  let rhs : MvPolynomial (Fin (n + 1 + r)) ℤ →+* ℝ := evalMvHom (vecVY v y u)
  change lhs p = rhs p
  have heq : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [lhs, rhs, evalMvHom]
    · intro k
      simp only [lhs, rhs, evalMvHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
      split_ifs with hk hk2
      · change Polynomial.eval y
            (Polynomial.map (evalMvHom (Fin.append v u))
              (Polynomial.C (MvPolynomial.X ⟨k.val, by omega⟩))) = vecVY v y u k
        rw [Polynomial.map_C, Polynomial.eval_C]
        change evalMv (Fin.append v u) (MvPolynomial.X ⟨k.val, by omega⟩) = vecVY v y u k
        rw [evalMv_X]
        have h1 : (⟨k.val, by omega⟩ : Fin (n + r)) = Fin.castAdd r ⟨k.val, hk⟩ := Fin.ext rfl
        have h2 : k = Fin.castAdd r (Fin.castSucc ⟨k.val, hk⟩) := Fin.ext rfl
        rw [h1]
        conv_rhs => rw [h2]
        change (Fin.append v u ∘ Fin.castAdd r) ⟨k.val, hk⟩ =
          (Fin.append (Fin.snoc v y) u ∘ Fin.castAdd r) (Fin.castSucc ⟨k.val, hk⟩)
        rw [append_castAdd_comp, append_castAdd_comp, Fin.snoc_castSucc]
      · change Polynomial.eval y
            (Polynomial.map (evalMvHom (Fin.append v u)) Polynomial.X) = vecVY v y u k
        rw [Polynomial.map_X, Polynomial.eval_X]
        have h2 : k = Fin.castAdd r (Fin.last n) := Fin.ext hk2
        rw [h2]
        change y = (Fin.append (Fin.snoc v y) u ∘ Fin.castAdd r) (Fin.last n)
        rw [append_castAdd_comp, Fin.snoc_last]
      · change Polynomial.eval y
            (Polynomial.map (evalMvHom (Fin.append v u))
              (Polynomial.C (MvPolynomial.X ⟨k.val - 1, by omega⟩))) = vecVY v y u k
        rw [Polynomial.map_C, Polynomial.eval_C]
        change evalMv (Fin.append v u) (MvPolynomial.X ⟨k.val - 1, by omega⟩) = vecVY v y u k
        rw [evalMv_X]
        have h1 : (⟨k.val - 1, by omega⟩ : Fin (n + r)) =
            Fin.natAdd n ⟨k.val - (n + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : k = Fin.natAdd (n + 1) ⟨k.val - (n + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1]
        conv_rhs => rw [h2]
        rw [append_natAdd_apply, vecVY, append_natAdd_apply]
  rw [heq]

/-- Collect all polynomial atoms of `φ : UBounded (n + 1 + r)` along with their `existsU` depth. -/
def atomsY {n : ℕ} : {r : ℕ} → UBounded (n + 1 + r) →
    List (Σ d : ℕ, MvPolynomial (Fin (n + 1 + d)) ℤ)
  | r, .polyEq p => [⟨r, p⟩]
  | r, .polyPos p => [⟨r, p⟩]
  | _, .neg φ => atomsY φ
  | _, .and φ ψ => atomsY φ ++ atomsY ψ
  | r, .existsU φ => atomsY (r := r + 1) φ

lemma atomsY_polyEq {n r : ℕ} (p : MvPolynomial (Fin (n + 1 + r)) ℤ) :
    atomsY (UBounded.polyEq p) = [⟨r, p⟩] := by simp [atomsY]

lemma atomsY_polyPos {n r : ℕ} (p : MvPolynomial (Fin (n + 1 + r)) ℤ) :
    atomsY (UBounded.polyPos p) = [⟨r, p⟩] := by simp [atomsY]

lemma atomsY_neg {n r : ℕ} (φ : UBounded (n + 1 + r)) :
    atomsY (UBounded.neg φ) = atomsY φ := by simp [atomsY]

lemma atomsY_and {n r : ℕ} (φ ψ : UBounded (n + 1 + r)) :
    atomsY (UBounded.and φ ψ) = atomsY φ ++ atomsY ψ := by simp [atomsY]

lemma atomsY_existsU {n r : ℕ} (φ : UBounded (n + 1 + (r + 1))) :
    atomsY (UBounded.existsU φ) = atomsY (r := r + 1) φ := by simp [atomsY]

def degBound {n r : ℕ} (p : Polynomial (MvPolynomial (Fin (n + r)) ℤ)) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup fun j => (taylorShift (p.coeff j)).totalDegree

lemma le_degBound {n r : ℕ} (p : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (j : ℕ) (hj : j ≤ p.natDegree) :
    (taylorShift (p.coeff j)).totalDegree ≤ degBound p :=
  Finset.le_sup (f := fun j => (taylorShift (p.coeff j)).totalDegree)
    (Finset.mem_range.mpr (by omega))

def Zset {n : ℕ} (L : List (Σ d : ℕ, MvPolynomial (Fin (n + 1 + d)) ℤ)) (v : Fin n → ℝ) : Set ℝ :=
  {y : ℝ | ∃ a ∈ L, ∃ u : Fin a.1 → ℝ, (∀ i, u i ∈ U0) ∧
    evalPoly (Fin.append v u) (toUniY a.2) ≠ 0 ∧
    (evalPoly (Fin.append v u) (toUniY a.2)).eval y = 0}

def Zstar {n : ℕ} (L : List (Σ d : ℕ, MvPolynomial (Fin (n + 1 + d)) ℤ)) (v : Fin n → ℝ) : Set ℝ :=
  {y : ℝ | ∃ a ∈ L, ∃ (uStar : Fin a.1 → ℝ) (π : Pattern a.1 (degBound (toUniY a.2))),
    (∀ i, uStar i ∈ U0) ∧
    evalPoly (Fin.append v uStar) (limitPoly (degBound (toUniY a.2)) (toUniY a.2) π) ≠ 0 ∧
    (evalPoly (Fin.append v uStar) (limitPoly (degBound (toUniY a.2)) (toUniY a.2) π)).eval y = 0}

lemma Zset_append {n : ℕ} (L₁ L₂ : List (Σ d : ℕ, MvPolynomial (Fin (n + 1 + d)) ℤ))
    (v : Fin n → ℝ) : Zset (L₁ ++ L₂) v = Zset L₁ v ∪ Zset L₂ v := by
  ext y
  simp only [Zset, Set.mem_ofPred_eq, Set.mem_union, List.mem_append]
  constructor
  · rintro ⟨a, ha | ha, rest⟩
    · exact Or.inl ⟨a, ha, rest⟩
    · exact Or.inr ⟨a, ha, rest⟩
  · rintro (⟨a, ha, rest⟩ | ⟨a, ha, rest⟩)
    · exact ⟨a, Or.inl ha, rest⟩
    · exact ⟨a, Or.inr ha, rest⟩

lemma closure_Zset_subset_Zstar {n : ℕ}
    (L : List (Σ d : ℕ, MvPolynomial (Fin (n + 1 + d)) ℤ)) (v : Fin n → ℝ) :
    closure (Zset L v) ⊆ Zstar L v := by
  induction L with
  | nil =>
    have h0 : Zset [] v = ∅ := by ext y; simp [Zset]
    rw [h0, closure_empty]
    exact Set.empty_subset _
  | cons a rest ih =>
    have hunion : Zset (a :: rest) v =
        {y : ℝ | ∃ u : Fin a.1 → ℝ, (∀ i, u i ∈ U0) ∧
          evalPoly (Fin.append v u) (toUniY a.2) ≠ 0 ∧
          (evalPoly (Fin.append v u) (toUniY a.2)).eval y = 0} ∪ Zset rest v := by
      ext y; simp [Zset, or_and_right, exists_or]
    rw [hunion, closure_union]
    refine Set.union_subset ?_ ?_
    · intro y hy
      have hdom := taylor_dominance_core U0_isCompact
        (fun h => eq_on_le_of_dist_lt h) (toUniY a.2) (le_degBound (toUniY a.2)) v hy
      obtain ⟨uStar, π, huStar, hne, hr⟩ := hdom
      exact ⟨a, List.mem_cons_self, uStar, π, huStar, hne, hr⟩
    · intro y hy
      obtain ⟨b, hb, rest'⟩ := ih hy
      exact ⟨b, List.mem_cons_of_mem _ hb, rest'⟩

/-- Intermediate value property: if a preconnected set `I` avoids `Zset (atomsY φ) v`, then
`φ(v, y, u)` is constant for `y ∈ I` (for any `u ∈ U0^r`). -/
lemma ubounded_const_on_interval {n : ℕ} :
    ∀ {r : ℕ} (φ : UBounded (n + 1 + r))
      (v : Fin n → ℝ) (u : Fin r → ℝ) (_ : ∀ i, u i ∈ U0)
      {I : Set ℝ} (_ : IsPreconnected I) (_ : Disjoint I (Zset (atomsY φ) v)),
      ∀ y₁ ∈ I, ∀ y₂ ∈ I, φ.eval (vecVY v y₁ u) ↔ φ.eval (vecVY v y₂ u)
  | r, .polyEq p, v, u, hu, I, _, hdisj, y₁, hy₁, y₂, hy₂ => by
    simp only [UBounded.eval, ← eval_evalPoly_toUniY]
    set q := evalPoly (Fin.append v u) (toUniY p)
    by_cases hq : q = 0
    · simp [hq]
    · have hno : ∀ y ∈ I, q.eval y ≠ 0 := fun y hy h0 =>
        Set.disjoint_left.mp hdisj hy
          ⟨⟨r, p⟩, by rw [atomsY_polyEq]; exact List.mem_cons_self, u, hu, hq, h0⟩
      simp [hno y₁ hy₁, hno y₂ hy₂]
  | r, .polyPos p, v, u, hu, I, hI, hdisj, y₁, hy₁, y₂, hy₂ => by
    simp only [UBounded.eval, ← eval_evalPoly_toUniY]
    set q := evalPoly (Fin.append v u) (toUniY p)
    by_cases hq : q = 0
    · simp [hq]
    · have hno : ∀ y ∈ I, q.eval y ≠ 0 := fun y hy h0 =>
        Set.disjoint_left.mp hdisj hy
          ⟨⟨r, p⟩, by rw [atomsY_polyPos]; exact List.mem_cons_self, u, hu, hq, h0⟩
      have hdir : ∀ a ∈ I, ∀ b ∈ I, 0 < q.eval a → 0 < q.eval b := by
        intro a ha b hb hpos
        by_contra hle
        have hneg : q.eval b < 0 := lt_of_le_of_ne (not_lt.mp hle) (hno b hb)
        obtain ⟨c, hcI, hc0⟩ := hI.intermediate_value hb ha (Polynomial.continuous q).continuousOn
          ⟨le_of_lt hneg, le_of_lt hpos⟩
        exact hno c hcI hc0
      exact ⟨hdir y₁ hy₁ y₂ hy₂, hdir y₂ hy₂ y₁ hy₁⟩
  | _, .neg ψ, v, u, hu, _, hI, hdisj, y₁, hy₁, y₂, hy₂ => by
    rw [atomsY_neg] at hdisj
    exact not_congr (ubounded_const_on_interval ψ v u hu hI hdisj y₁ hy₁ y₂ hy₂)
  | _, .and ψ₁ ψ₂, v, u, hu, I, hI, hdisj, y₁, hy₁, y₂, hy₂ => by
    have hdisj' : Disjoint I (Zset (atomsY ψ₁) v ∪ Zset (atomsY ψ₂) v) := by
      rwa [atomsY_and, Zset_append] at hdisj
    rw [Set.disjoint_union_right] at hdisj'
    exact and_congr
      (ubounded_const_on_interval ψ₁ v u hu hI hdisj'.1 y₁ hy₁ y₂ hy₂)
      (ubounded_const_on_interval ψ₂ v u hu hI hdisj'.2 y₁ hy₁ y₂ hy₂)
  | r, .existsU ψ, v, u, hu, _, hI, hdisj, y₁, hy₁, y₂, hy₂ => by
    rw [atomsY_existsU] at hdisj
    simp only [UBounded.eval, snoc_vecVY]
    refine exists_congr fun a => and_congr_right fun ha => ?_
    have hu' : ∀ i : Fin (r + 1), Fin.snoc (α := fun _ => ℝ) u a i ∈ U0 := fun i =>
      Fin.lastCases (by simpa using ha) (fun j => by simpa using hu j) i
    exact ubounded_const_on_interval (r := r + 1) ψ v (Fin.snoc u a) hu' hI hdisj y₁ hy₁ y₂ hy₂

/-- Variable reindexing map used by `substUnique`. -/
def substMap {n m d : ℕ} (ι : Fin n → Fin m) (k : Fin (n + 1 + d)) : Fin (m + d + 1) :=
  if hk : k.val < n then (Fin.castAdd d (ι ⟨k.val, hk⟩)).castSucc
  else if hk2 : k.val = n then Fin.last (m + d)
  else (Fin.natAdd m ⟨k.val - (n + 1), by omega⟩).castSucc

lemma snoc_append_comp_substMap {n m d : ℕ} (ι : Fin n → Fin m)
    (w : Fin m → ℝ) (u : Fin d → ℝ) (y : ℝ) :
    Fin.snoc (Fin.append w u) y ∘ substMap ι = vecVY (w ∘ ι) y u := by
  funext k
  simp only [Function.comp_apply, substMap]
  split_ifs with hk hk2
  · rw [Fin.snoc_castSucc]
    have h2 : k = Fin.castAdd d (Fin.castSucc ⟨k.val, hk⟩) := Fin.ext rfl
    conv_rhs => rw [h2]
    change (Fin.append w u ∘ Fin.castAdd d) (ι ⟨k.val, hk⟩) =
      (Fin.append (Fin.snoc (w ∘ ι) y) u ∘ Fin.castAdd d) (Fin.castSucc ⟨k.val, hk⟩)
    rw [append_castAdd_comp, append_castAdd_comp, Fin.snoc_castSucc]
    rfl
  · rw [Fin.snoc_last]
    have h2 : k = Fin.castAdd d (Fin.last n) := Fin.ext hk2
    conv_rhs => rw [h2]
    change y = (Fin.append (Fin.snoc (w ∘ ι) y) u ∘ Fin.castAdd d) (Fin.last n)
    rw [append_castAdd_comp, Fin.snoc_last]
  · rw [Fin.snoc_castSucc, append_natAdd_apply]
    have h2 : k = Fin.natAdd (n + 1) ⟨k.val - (n + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    conv_rhs => rw [h2]
    rw [vecVY, append_natAdd_apply]

/-- Substitute a uniquely `RCFForm`-defined real `y` (from `w : Fin m → ℝ`) into
`φ : UBounded (n + 1 + d)`. -/
def substUnique {n m : ℕ} (defY : RCFForm (m + 1)) (ι : Fin n → Fin m) :
    {d : ℕ} → UBounded (n + 1 + d) → UBounded (m + d)
  | d, .polyEq p =>
    let liftDefY : RCFForm (m + d + 1) :=
      defY.rename (Fin.snoc (fun i : Fin m => (Fin.castAdd d i).castSucc) (Fin.last (m + d)))
    UBounded.ofQF (rcfQE (RCFForm.ex (RCFForm.and liftDefY
      (RCFForm.polyEq (MvPolynomial.rename (substMap ι) p)))))
  | d, .polyPos p =>
    let liftDefY : RCFForm (m + d + 1) :=
      defY.rename (Fin.snoc (fun i : Fin m => (Fin.castAdd d i).castSucc) (Fin.last (m + d)))
    UBounded.ofQF (rcfQE (RCFForm.ex (RCFForm.and liftDefY
      (RCFForm.polyPos (MvPolynomial.rename (substMap ι) p)))))
  | _, .neg φ => .neg (substUnique defY ι φ)
  | _, .and φ ψ => .and (substUnique defY ι φ) (substUnique defY ι ψ)
  | d, .existsU φ => .existsU (substUnique defY ι (d := d + 1) φ)

lemma substUnique_neg {n m d : ℕ} (defY : RCFForm (m + 1)) (ι : Fin n → Fin m)
    (φ : UBounded (n + 1 + d)) :
    substUnique defY ι (UBounded.neg φ) = UBounded.neg (substUnique defY ι φ) := by
  simp [substUnique]

lemma substUnique_and {n m d : ℕ} (defY : RCFForm (m + 1)) (ι : Fin n → Fin m)
    (φ ψ : UBounded (n + 1 + d)) :
    substUnique defY ι (UBounded.and φ ψ) =
      UBounded.and (substUnique defY ι φ) (substUnique defY ι ψ) := by
  simp [substUnique]

lemma eval_substUnique {n m : ℕ} (defY : RCFForm (m + 1)) (ι : Fin n → Fin m)
    (w : Fin m → ℝ) (y₀ : ℝ) (hdef : ∀ y : ℝ, defY.eval (Fin.snoc w y) ↔ y = y₀) :
    ∀ {d : ℕ} (φ : UBounded (n + 1 + d)) (u : Fin d → ℝ),
      (substUnique defY ι φ).eval (Fin.append w u) ↔ φ.eval (vecVY (w ∘ ι) y₀ u)
  | d, .polyEq p, u => by
    simp only [substUnique, UBounded.eval_ofQF, eval_rcfQE, RCFForm.eval, RCFForm.eval_rename,
      evalMv_rename, snoc_append_comp_substMap]
    have hcomp1 : ∀ y : ℝ, Fin.snoc (Fin.append w u) y ∘
        Fin.snoc (fun i : Fin m => (Fin.castAdd d i).castSucc) (Fin.last (m + d)) =
          Fin.snoc w y := by
      intro y; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        change (Fin.append w u ∘ Fin.castAdd d) j = w j
        rw [append_castAdd_comp]
    simp_rw [hcomp1, hdef]
    simp [UBounded.eval]
  | d, .polyPos p, u => by
    simp only [substUnique, UBounded.eval_ofQF, eval_rcfQE, RCFForm.eval, RCFForm.eval_rename,
      evalMv_rename, snoc_append_comp_substMap]
    have hcomp1 : ∀ y : ℝ, Fin.snoc (Fin.append w u) y ∘
        Fin.snoc (fun i : Fin m => (Fin.castAdd d i).castSucc) (Fin.last (m + d)) =
          Fin.snoc w y := by
      intro y; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j
        simp only [Function.comp_apply, Fin.snoc_castSucc]
        change (Fin.append w u ∘ Fin.castAdd d) j = w j
        rw [append_castAdd_comp]
    simp_rw [hcomp1, hdef]
    simp [UBounded.eval]
  | _, .neg ψ, u => by
    rw [substUnique_neg]
    exact not_congr (eval_substUnique defY ι w y₀ hdef ψ u)
  | _, .and ψ₁ ψ₂, u => by
    rw [substUnique_and]
    exact and_congr (eval_substUnique defY ι w y₀ hdef ψ₁ u)
      (eval_substUnique defY ι w y₀ hdef ψ₂ u)
  | d, .existsU ψ, u => by
    simp only [substUnique, UBounded.eval]
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [← append_snoc, snoc_vecVY]
    exact eval_substUnique defY ι w y₀ hdef (d := d + 1) ψ (Fin.snoc u a)

/-! #### Named helper cases for `elimY` (fast, zero-timeout elaboration) -/

def defNegInv (n : ℕ) : RCFForm (n + 1 + 1) :=
  RCFForm.polyEq (MvPolynomial.X (Fin.last n).castSucc * MvPolynomial.X (Fin.last (n + 1)) + 1)

def elimYCaseNegInv {n : ℕ} (φ : UBounded (n + 1)) : UBounded n :=
  UBounded.existsU (UBounded.and
    (UBounded.polyPos (MvPolynomial.X (Fin.last n)))
    (substUnique (defNegInv n) Fin.castSucc (d := 0) φ))

lemma eval_elimYCaseNegInv {n : ℕ} (φ : UBounded (n + 1)) (v : Fin n → ℝ) :
    (elimYCaseNegInv φ).eval v ↔
      ∃ u₀ ∈ U0, 0 < u₀ ∧ φ.eval (Fin.snoc v (-1 / u₀)) := by
  unfold elimYCaseNegInv
  simp only [UBounded.eval, evalMv_X, Fin.snoc_last]
  refine exists_congr fun u₀ => and_congr_right fun _ => and_congr_right fun hu₀_pos => ?_
  have hu₀_ne : u₀ ≠ 0 := ne_of_gt hu₀_pos
  have hdef : ∀ y : ℝ, (defNegInv n).eval (Fin.snoc (Fin.snoc v u₀) y) ↔ y = -1 / u₀ := by
    intro y
    simp only [defNegInv, RCFForm.eval, evalMv_add, evalMv_mul, evalMv_one, evalMv_X,
      Fin.snoc_castSucc, Fin.snoc_last]
    constructor
    · intro h; field_simp [hu₀_ne]; linarith
    · intro h; rw [h]; field_simp [hu₀_ne]; ring
  rw [← append_zero_eq (Fin.snoc v u₀) Fin.elim0,
      eval_substUnique _ _ _ _ hdef (d := 0) φ Fin.elim0, vecVY_zero, snoc_castSucc_comp]

def elimYCaseRoot {n r : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (φ : UBounded (n + 1)) : UBounded n :=
  let defRoot : RCFForm (n + r + 1) := rcfIsJthRoot j Q
  let hasRoot : UBounded (n + r) := UBounded.ofQF (rcfQE (RCFForm.ex defRoot))
  UBounded.existsUFin r (UBounded.and hasRoot (substUnique defRoot (Fin.castAdd r) (d := 0) φ))

lemma eval_elimYCaseRoot {n r : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (φ : UBounded (n + 1)) (v : Fin n → ℝ) :
    (elimYCaseRoot j Q φ).eval v ↔
      ∃ uStar : Fin r → ℝ, (∀ i, uStar i ∈ U0) ∧
        ∃ y₀ : ℝ, (rcfIsJthRoot j Q).eval (Fin.snoc (Fin.append v uStar) y₀) ∧
          φ.eval (Fin.snoc v y₀) := by
  unfold elimYCaseRoot
  rw [UBounded.eval_existsUFin]
  refine exists_congr fun uStar => and_congr_right fun _ => ?_
  simp only [UBounded.eval, UBounded.eval_ofQF, eval_rcfQE, RCFForm.eval]
  constructor
  · rintro ⟨⟨y₀, hy₀⟩, hsub⟩
    have hdef : ∀ y : ℝ, (rcfIsJthRoot j Q).eval (Fin.snoc (Fin.append v uStar) y) ↔ y = y₀ :=
      fun y => ⟨fun hy => rcfIsJthRoot_unique _ _ _ hy hy₀, fun hy => hy ▸ hy₀⟩
    rw [← append_zero_eq (Fin.append v uStar) Fin.elim0,
        eval_substUnique _ _ _ _ hdef (d := 0) φ Fin.elim0, vecVY_zero, append_castAdd_comp] at hsub
    exact ⟨y₀, hy₀, hsub⟩
  · rintro ⟨y₀, hy₀, hφ⟩
    refine ⟨⟨y₀, hy₀⟩, ?_⟩
    have hdef : ∀ y : ℝ, (rcfIsJthRoot j Q).eval (Fin.snoc (Fin.append v uStar) y) ↔ y = y₀ :=
      fun y => ⟨fun hy => rcfIsJthRoot_unique _ _ _ hy hy₀, fun hy => hy ▸ hy₀⟩
    rw [← append_zero_eq (Fin.append v uStar) Fin.elim0,
        eval_substUnique _ _ _ _ hdef (d := 0) φ Fin.elim0, vecVY_zero, append_castAdd_comp]
    exact hφ

def defRootShift {n r : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + r)) ℤ)) :
    RCFForm (n + r + 1 + 1) :=
  RCFForm.ex (RCFForm.and
    ((rcfIsJthRoot j Q).rename
      (Fin.snoc (fun i : Fin (n + r) => i.castSucc.castSucc.castSucc) (Fin.last (n + r + 2))))
    (RCFForm.polyEq
      (MvPolynomial.X (Fin.last (n + r + 1)).castSucc -
        MvPolynomial.X (Fin.last (n + r + 2)) -
        MvPolynomial.X (Fin.last (n + r)).castSucc.castSucc)))

def elimYCaseShift {n r : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (φ : UBounded (n + 1)) : UBounded n :=
  let hasRootShift : UBounded (n + r + 1) :=
    UBounded.ofQF (rcfQE ((RCFForm.ex (rcfIsJthRoot j Q)).rename Fin.castSucc))
  UBounded.existsUFin r (UBounded.existsU
    (UBounded.and (UBounded.polyPos (MvPolynomial.X (Fin.last (n + r))))
      (UBounded.and hasRootShift
        (substUnique (defRootShift j Q) (fun i => (Fin.castAdd r i).castSucc) (d := 0) φ))))

lemma eval_elimYCaseShift {n r : ℕ} (j : ℕ) (Q : Polynomial (MvPolynomial (Fin (n + r)) ℤ))
    (φ : UBounded (n + 1)) (v : Fin n → ℝ) :
    (elimYCaseShift j Q φ).eval v ↔
      ∃ uStar : Fin r → ℝ, (∀ i, uStar i ∈ U0) ∧
        ∃ u₀ ∈ U0, 0 < u₀ ∧
          ∃ a₀ : ℝ, (rcfIsJthRoot j Q).eval (Fin.snoc (Fin.append v uStar) a₀) ∧
            φ.eval (Fin.snoc v (a₀ + u₀)) := by
  unfold elimYCaseShift
  rw [UBounded.eval_existsUFin]
  refine exists_congr fun uStar => and_congr_right fun _ => ?_
  simp only [UBounded.eval, evalMv_X, Fin.snoc_last, UBounded.eval_ofQF, eval_rcfQE,
    RCFForm.eval_rename, RCFForm.eval, snoc_castSucc_comp]
  refine exists_congr fun u₀ => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hcomp_v : Fin.snoc (Fin.append v uStar) u₀ ∘ (fun i => (Fin.castAdd r i).castSucc) = v := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
    change (Fin.append v uStar ∘ Fin.castAdd r) i = v i
    rw [append_castAdd_comp]
  have hdef_of : ∀ a₀ : ℝ, (rcfIsJthRoot j Q).eval (Fin.snoc (Fin.append v uStar) a₀) →
      ∀ y : ℝ, (defRootShift j Q).eval (Fin.snoc (Fin.snoc (Fin.append v uStar) u₀) y) ↔
        y = a₀ + u₀ := by
    intro a₀ ha₀ y
    simp only [defRootShift, RCFForm.eval, RCFForm.eval_rename, evalMv_sub, evalMv_X,
      Fin.snoc_castSucc, Fin.snoc_last]
    have hcomp : ∀ z : ℝ,
        Fin.snoc (Fin.snoc (Fin.snoc (Fin.append v uStar) u₀) y) z ∘
          Fin.snoc (fun i : Fin (n + r) => i.castSucc.castSucc.castSucc) (Fin.last (n + r + 2)) =
        Fin.snoc (Fin.append v uStar) z := by
      intro z; funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro k; simp
    simp_rw [hcomp]
    constructor
    · rintro ⟨z, hz, heq⟩
      have hza : z = a₀ := rcfIsJthRoot_unique _ _ _ hz ha₀
      linarith
    · intro hy; exact ⟨a₀, ha₀, by linarith⟩
  constructor
  · rintro ⟨⟨a₀, ha₀⟩, hsub⟩
    rw [← append_zero_eq (Fin.snoc (Fin.append v uStar) u₀) Fin.elim0,
        eval_substUnique _ _ _ _ (hdef_of a₀ ha₀) (d := 0) φ Fin.elim0, vecVY_zero, hcomp_v] at hsub
    exact ⟨a₀, ha₀, hsub⟩
  · rintro ⟨a₀, ha₀, hφ⟩
    refine ⟨⟨a₀, ha₀⟩, ?_⟩
    rw [← append_zero_eq (Fin.snoc (Fin.append v uStar) u₀) Fin.elim0,
        eval_substUnique _ _ _ _ (hdef_of a₀ ha₀) (d := 0) φ Fin.elim0, vecVY_zero, hcomp_v]
    exact hφ

/-- `elimY`: Eliminate a single unbounded existential real quantifier `∃ y : ℝ, φ(x̄, y)` into
a `UBounded n` formula! -/
def elimY {n : ℕ} (φ : UBounded (n + 1)) : UBounded n :=
  let atomCases : List (UBounded n) :=
    (atomsY (r := 0) φ).flatMap fun a =>
      let P := toUniY a.2
      let D := degBound P
      (Finset.univ : Finset (Pattern a.1 D)).toList.flatMap fun π =>
        let Q := limitPoly D P π
        (List.finRange Q.natDegree).flatMap fun j =>
          [elimYCaseRoot j.val Q φ, elimYCaseShift j.val Q φ]
  UBounded.or (elimYCaseNegInv φ) (UBounded.disjList atomCases)

/-- Helper: `termVal m ∈ U0` for every `m : ℕ`. -/
lemma termVal_mem_U0 (m : ℕ) : termVal m ∈ U0 := by
  refine ⟨{m}, fun k hk => ?_, by simp [sumFinset]⟩
  rw [Finset.mem_singleton.mp hk, Finset.card_singleton]
  omega

/-- Main correctness theorem for `elimY`! -/
theorem eval_elimY {n : ℕ} (φ : UBounded (n + 1)) (v : Fin n → ℝ) :
    (elimY φ).eval v ↔ ∃ y : ℝ, φ.eval (Fin.snoc v y) := by
  classical
  constructor
  · -- Backward
    unfold elimY
    rw [UBounded.eval_or, UBounded.eval_disjList, eval_elimYCaseNegInv]
    rintro (⟨u₀, _, _, hφ⟩ | ⟨ψ, hψ_mem, hψ_eval⟩)
    · exact ⟨-1 / u₀, hφ⟩
    · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
        List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false] at hψ_mem
      obtain ⟨a, _, π, j, rfl | rfl⟩ := hψ_mem
      · rw [eval_elimYCaseRoot] at hψ_eval
        obtain ⟨_, _, y₀, _, hφ⟩ := hψ_eval
        exact ⟨y₀, hφ⟩
      · rw [eval_elimYCaseShift] at hψ_eval
        obtain ⟨_, _, u₀, _, _, a₀, _, hφ⟩ := hψ_eval
        exact ⟨a₀ + u₀, hφ⟩
  · -- Forward
    rintro ⟨y₀, hy₀⟩
    let L := atomsY (r := 0) φ
    let K : Set ℝ := closure (Zset L v)
    have hK_sub : K ⊆ Zstar L v := closure_Zset_subset_Zstar L v
    unfold elimY
    rw [UBounded.eval_or, UBounded.eval_disjList, eval_elimYCaseNegInv]
    by_cases hy_star : y₀ ∈ Zstar L v
    · -- Subcase A: `y₀ ∈ Zstar L v` → Case 1!
      right
      obtain ⟨a, haL, uStar, π, huStar, hQne, hQroot⟩ := hy_star
      set Q := limitPoly (degBound (toUniY a.2)) (toUniY a.2) π
      obtain ⟨j, hj⟩ := exists_rcfIsJthRoot_of_root Q (Fin.append v uStar) y₀ hQne hQroot
      refine ⟨elimYCaseRoot j.val Q φ, ?_, ?_⟩
      · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
          List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨a, haL, π, j, Or.inl rfl⟩
      · rw [eval_elimYCaseRoot]
        exact ⟨uStar, huStar, y₀, hj, hy₀⟩
    · -- `y₀ ∉ Zstar L v`, hence `y₀ ∉ K`
      have hy_notK : y₀ ∉ K := fun hk => hy_star (hK_sub hk)
      by_cases hleft : (K ∩ Set.Iio y₀).Nonempty
      · -- Subcase C: `a₀ = sSup (K ∩ Set.Iio y₀) ∈ K ⊆ Zstar L v` → Case 3!
        right
        let a₀ := sSup (K ∩ Set.Iio y₀)
        have hbdd : BddAbove (K ∩ Set.Iio y₀) := ⟨y₀, fun z hz => le_of_lt hz.2⟩
        have ha₀_le : a₀ ≤ y₀ := csSup_le hleft fun z hz => le_of_lt hz.2
        have ha₀_K : a₀ ∈ K := by
          have hcl : a₀ ∈ closure (K ∩ Set.Iio y₀) := csSup_mem_closure hleft hbdd
          exact isClosed_closure.closure_subset_iff.mpr Set.inter_subset_left hcl
        have ha₀_lt : a₀ < y₀ := lt_of_le_of_ne ha₀_le (fun heq => hy_notK (heq ▸ ha₀_K))
        have hdisj : Disjoint (Set.Ioc a₀ y₀) (Zset L v) := by
          rw [Set.disjoint_left]
          intro z hz hzZ
          have hzK : z ∈ K := subset_closure hzZ
          have hzlt : z < y₀ := lt_of_le_of_ne hz.2 (fun heq => hy_notK (heq ▸ hzK))
          have hle : z ≤ a₀ := le_csSup hbdd ⟨hzK, hzlt⟩
          linarith [hz.1]
        obtain ⟨m, hm⟩ := exists_termVal_lt (show 0 < y₀ - a₀ by linarith)
        let u₀ := termVal m
        have hshift_eval : φ.eval (Fin.snoc v (a₀ + u₀)) := by
          have hc := ubounded_const_on_interval (r := 0) φ v Fin.elim0 (fun i => Fin.elim0 i)
            isPreconnected_Ioc hdisj y₀ ⟨ha₀_lt, le_rfl⟩ (a₀ + u₀)
            ⟨by linarith [termVal_pos m], by linarith⟩
          simp only [vecVY_zero] at hc
          exact hc.mp hy₀
        obtain ⟨a, haL, uStar, π, huStar, hQne, hQroot⟩ := hK_sub ha₀_K
        set Q := limitPoly (degBound (toUniY a.2)) (toUniY a.2) π
        obtain ⟨j, hj⟩ := exists_rcfIsJthRoot_of_root Q (Fin.append v uStar) a₀ hQne hQroot
        refine ⟨elimYCaseShift j.val Q φ, ?_, ?_⟩
        · simp only [List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
            List.mem_finRange, List.mem_cons, List.not_mem_nil, or_false]
          exact ⟨a, haL, π, j, Or.inr rfl⟩
        · rw [eval_elimYCaseShift]
          exact ⟨uStar, huStar, u₀, termVal_mem_U0 m, termVal_pos m, a₀, hj, hshift_eval⟩
      · -- Subcase B: `K ∩ Set.Iio y₀ = ∅` → Case 2 (`-1 / u₀`)!
        left
        have hdisj : Disjoint (Set.Iic y₀) (Zset L v) := by
          rw [Set.disjoint_left]
          intro z hz hzZ
          have hzK : z ∈ K := subset_closure hzZ
          have hzlt : z < y₀ := lt_of_le_of_ne hz (fun heq => hy_notK (heq ▸ hzK))
          exact hleft ⟨z, hzK, hzlt⟩
        have h1pos : (0 : ℝ) < 1 + |y₀| := by linarith [abs_nonneg y₀]
        obtain ⟨m, hm⟩ := exists_termVal_lt (inv_pos.mpr h1pos)
        let u₀ := termVal m
        have hu₀_pos : 0 < u₀ := termVal_pos m
        have hneg_le : -1 / u₀ ≤ y₀ := by
          have h1 : 1 + |y₀| < 1 / u₀ := by
            rw [one_div]
            exact (lt_inv_comm₀ hu₀_pos h1pos).mp hm
          have h2 : -|y₀| ≤ y₀ := neg_abs_le y₀
          linarith [show -1 / u₀ = -(1 / u₀) by ring]
        have hneg_eval : φ.eval (Fin.snoc v (-1 / u₀)) := by
          have hc := ubounded_const_on_interval (r := 0) φ v Fin.elim0 (fun i => Fin.elim0 i)
            isPreconnected_Iic hdisj y₀ (Set.mem_Iic.mpr le_rfl) (-1 / u₀) (Set.mem_Iic.mpr hneg_le)
          simp only [vecVY_zero] at hc
          exact hc.mp hy₀
        exact ⟨u₀, termVal_mem_U0 m, hu₀_pos, hneg_eval⟩

/-! #### Translating `langR` and `langRU` formulas to `RCFForm` and `UBounded` -/

def termRToMv {n m : ℕ} : langR.Term (Fin n ⊕ Fin m) → MvPolynomial (Fin (n + m)) ℤ
  | .var (Sum.inl i) => MvPolynomial.X (Fin.castAdd m i)
  | .var (Sum.inr j) => MvPolynomial.X (Fin.natAdd n j)
  | .func RealFunc.add ts => termRToMv (ts 0) + termRToMv (ts 1)
  | .func RealFunc.mul ts => termRToMv (ts 0) * termRToMv (ts 1)

lemma evalMv_termRToMv {n m : ℕ} (t : langR.Term (Fin n ⊕ Fin m))
    (v : Fin n → ℝ) (xs : Fin m → ℝ) :
    evalMv (Fin.append v xs) (termRToMv t) =
      @Term.realize langR ℝ structR _ (Sum.elim v xs) t := by
  induction t with
  | var x =>
    cases x with
    | inl i =>
      simp only [termRToMv, evalMv_X, Term.realize, Sum.elim_inl]
      change (Fin.append v xs ∘ Fin.castAdd m) i = v i
      rw [append_castAdd_comp]
    | inr j =>
      simp only [termRToMv, evalMv_X, Term.realize, Sum.elim_inr, append_natAdd_apply]
  | func f ts ih =>
    cases f with
    | add =>
      simp only [termRToMv, evalMv_add]
      change _ = @Term.realize langR ℝ structR _ (Sum.elim v xs) (ts 0) +
        @Term.realize langR ℝ structR _ (Sum.elim v xs) (ts 1)
      rw [← ih 0, ← ih 1]
    | mul =>
      simp only [termRToMv, evalMv_mul]
      change _ = @Term.realize langR ℝ structR _ (Sum.elim v xs) (ts 0) *
        @Term.realize langR ℝ structR _ (Sum.elim v xs) (ts 1)
      rw [← ih 0, ← ih 1]

def termRUToMv {n m : ℕ} : langRU.Term (Fin n ⊕ Fin m) → MvPolynomial (Fin (n + m)) ℤ
  | .var (Sum.inl i) => MvPolynomial.X (Fin.castAdd m i)
  | .var (Sum.inr j) => MvPolynomial.X (Fin.natAdd n j)
  | .func RealFunc.add ts => termRUToMv (ts 0) + termRUToMv (ts 1)
  | .func RealFunc.mul ts => termRUToMv (ts 0) * termRUToMv (ts 1)

lemma evalMv_termRUToMv {n m : ℕ} (U : Set ℝ) (t : langRU.Term (Fin n ⊕ Fin m))
    (v : Fin n → ℝ) (xs : Fin m → ℝ) :
    evalMv (Fin.append v xs) (termRUToMv t) =
      @Term.realize langRU ℝ (structRU U) _ (Sum.elim v xs) t := by
  induction t with
  | var x =>
    cases x with
    | inl i =>
      simp only [termRUToMv, evalMv_X, Term.realize, Sum.elim_inl]
      change (Fin.append v xs ∘ Fin.castAdd m) i = v i
      rw [append_castAdd_comp]
    | inr j =>
      simp only [termRUToMv, evalMv_X, Term.realize, Sum.elim_inr, append_natAdd_apply]
  | func f ts ih =>
    cases f with
    | add =>
      simp only [termRUToMv, evalMv_add]
      change _ = @Term.realize langRU ℝ (structRU U) _ (Sum.elim v xs) (ts 0) +
        @Term.realize langRU ℝ (structRU U) _ (Sum.elim v xs) (ts 1)
      rw [← ih 0, ← ih 1]
    | mul =>
      simp only [termRUToMv, evalMv_mul]
      change _ = @Term.realize langRU ℝ (structRU U) _ (Sum.elim v xs) (ts 0) *
        @Term.realize langRU ℝ (structRU U) _ (Sum.elim v xs) (ts 1)
      rw [← ih 0, ← ih 1]

def formulaRToRCF (n : ℕ) : {m : ℕ} → langR.BoundedFormula (Fin n) m → RCFForm (n + m)
  | _, .falsum => .false _
  | _, .equal t₁ t₂ => .polyEq (termRToMv t₁ - termRToMv t₂)
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => .imp (formulaRToRCF n φ) (formulaRToRCF n ψ)
  | m, .all φ => .all (formulaRToRCF n (m := m + 1) φ)

lemma eval_formulaRToRCF {n m : ℕ} (φ : langR.BoundedFormula (Fin n) m)
    (v : Fin n → ℝ) (xs : Fin m → ℝ) :
    (formulaRToRCF n φ).eval (Fin.append v xs) ↔
      @BoundedFormula.Realize langR ℝ structR (Fin n) m φ v xs := by
  let _ : langR.Structure ℝ := structR
  induction φ with
  | falsum => simp [formulaRToRCF, RCFForm.eval_false, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [formulaRToRCF, RCFForm.eval, evalMv_sub, sub_eq_zero, BoundedFormula.Realize]
    rw [evalMv_termRToMv, evalMv_termRToMv]
  | rel r _ => exact Empty.elim r
  | imp φ ψ ih1 ih2 =>
    simp only [formulaRToRCF, RCFForm.eval_imp, BoundedFormula.Realize, ih1, ih2]
  | all φ ih =>
    simp only [formulaRToRCF, RCFForm.eval_all, BoundedFormula.Realize]
    refine forall_congr' fun a => ?_
    rw [← append_snoc]
    exact ih (Fin.snoc xs a)

def formulaRUToUB (n : ℕ) : {m : ℕ} → langRU.BoundedFormula (Fin n) m → UBounded (n + m)
  | _, .falsum => .false _
  | _, .equal t₁ t₂ => .polyEq (termRUToMv t₁ - termRUToMv t₂)
  | _, .rel URel.memU ts =>
    .existsU (.polyEq (MvPolynomial.rename Fin.castSucc (termRUToMv (ts 0)) -
      MvPolynomial.X (Fin.last _)))
  | _, .imp φ ψ => .or (.neg (formulaRUToUB n φ)) (formulaRUToUB n ψ)
  | m, .all φ => .neg (elimY (.neg (formulaRUToUB n (m := m + 1) φ)))

lemma eval_formulaRUToUB {n m : ℕ} (φ : langRU.BoundedFormula (Fin n) m)
    (v : Fin n → ℝ) (xs : Fin m → ℝ) :
    (formulaRUToUB n φ).eval (Fin.append v xs) ↔
      @BoundedFormula.Realize langRU ℝ (structRU U0) (Fin n) m φ v xs := by
  let _ : langRU.Structure ℝ := structRU U0
  induction φ with
  | falsum => simp [formulaRUToUB, UBounded.eval_false, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    simp only [formulaRUToUB, UBounded.eval, evalMv_sub, sub_eq_zero, BoundedFormula.Realize]
    rw [evalMv_termRUToMv, evalMv_termRUToMv]
  | rel r ts =>
    cases r with
    | memU =>
      simp only [formulaRUToUB, UBounded.eval, BoundedFormula.Realize, evalMv_sub,
        evalMv_rename, evalMv_X, Fin.snoc_last, snoc_castSucc_comp, sub_eq_zero]
      change (∃ u ∈ U0, evalMv (Fin.append v xs) (termRUToMv (ts 0)) = u) ↔
        @Term.realize langRU ℝ (structRU U0) _ (Sum.elim v xs) (ts 0) ∈ U0
      rw [evalMv_termRUToMv U0 (ts 0) v xs]
      constructor
      · rintro ⟨u, hu, heq⟩; rwa [heq]
      · intro hmem; exact ⟨_, hmem, rfl⟩
  | imp φ ψ ih1 ih2 =>
    simp only [formulaRUToUB, UBounded.eval_or, UBounded.eval, BoundedFormula.Realize, ih1, ih2]
    tauto
  | all φ ih =>
    simp only [formulaRUToUB, UBounded.eval, eval_elimY, BoundedFormula.Realize]
    push Not
    refine forall_congr' fun a => ?_
    rw [← append_snoc]
    exact ih (Fin.snoc xs a)

/-! #### Extracting finite parameter tuples from `A.Definable₁ L D` -/

def leftVarsTerm {L : FirstOrder.Language} {α : Type*} {m : ℕ} :
    L.Term ((α ⊕ Fin 1) ⊕ Fin m) → List α
  | .var (Sum.inl (Sum.inl a)) => [a]
  | .var (Sum.inl (Sum.inr _)) => []
  | .var (Sum.inr _) => []
  | .func _ ts => (List.finRange _).flatMap fun i => leftVarsTerm (ts i)

def leftVarsFormula {L : FirstOrder.Language} {α : Type*} :
    {m : ℕ} → L.BoundedFormula (α ⊕ Fin 1) m → List α
  | _, .falsum => []
  | _, .equal t₁ t₂ => leftVarsTerm t₁ ++ leftVarsTerm t₂
  | _, .rel _ ts => (List.finRange _).flatMap fun i => leftVarsTerm (ts i)
  | _, .imp φ ψ => leftVarsFormula φ ++ leftVarsFormula ψ
  | _, .all φ => leftVarsFormula φ

lemma relabel_fin_params {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {A : Set M} (φ : L.Formula (A ⊕ Fin 1)) :
    ∃ (n : ℕ) (v : Fin n → M) (ψ : L.Formula (Fin (n + 1))),
      (∀ i : Fin n, v i ∈ A) ∧
      ∀ y : M, φ.Realize (Sum.elim (↑) ![y]) ↔ ψ.Realize (Fin.snoc v y) := by
  classical
  let cs : List A := leftVarsFormula φ
  let n := cs.length
  let v : Fin n → M := fun i => (cs.get i).1
  let mapVar : (A ⊕ Fin 1) → Fin (n + 1) := fun x =>
    match x with
    | Sum.inl a =>
      if h : a ∈ cs then (⟨cs.idxOf a, List.idxOf_lt_length_of_mem h⟩ : Fin n).castSucc
      else Fin.last n
    | Sum.inr _ => Fin.last n
  let relabelForm {m : ℕ} (θ : L.BoundedFormula (A ⊕ Fin 1) m) : L.BoundedFormula (Fin (n + 1)) m :=
    BoundedFormula.mapTermRel (fun _ t => Term.relabel (Sum.map mapVar id) t)
      (fun _ r => r) (fun _ => id) θ
  let ψ : L.Formula (Fin (n + 1)) := relabelForm φ
  have hterm : ∀ {m : ℕ} (t : L.Term ((A ⊕ Fin 1) ⊕ Fin m)),
      (∀ a ∈ leftVarsTerm t, a ∈ cs) → ∀ (y : M) (xs : Fin m → M),
      Term.realize (Sum.elim (Sum.elim (↑) ![y]) xs) t =
      Term.realize (Sum.elim (Fin.snoc v y) xs) (Term.relabel (Sum.map mapVar id) t) := by
    intro m t ht y xs
    induction t with
    | var x =>
      cases x with
      | inl x' =>
        cases x' with
        | inl a =>
          have ha : a ∈ cs := ht a (by simp [leftVarsTerm])
          simp only [Term.relabel, Term.realize, Sum.map_inl, Sum.elim_inl, mapVar, dif_pos ha,
            Fin.snoc_castSucc, v, List.get_eq_getElem, List.getElem_idxOf]
        | inr i =>
          have hi : i = 0 := Fin.eq_zero i
          subst hi
          simp [Term.relabel, Term.realize, mapVar]
      | inr j =>
        simp [Term.relabel, Term.realize]
    | func f ts ih =>
      simp only [Term.relabel, Term.realize]
      congr 1; funext i
      exact ih i (fun a ha => ht a (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ha⟩))
  have hform : ∀ {m : ℕ} (θ : L.BoundedFormula (A ⊕ Fin 1) m),
      (∀ a ∈ leftVarsFormula θ, a ∈ cs) → ∀ (y : M) (xs : Fin m → M),
      θ.Realize (Sum.elim (↑) ![y]) xs ↔ (relabelForm θ).Realize (Fin.snoc v y) xs := by
    intro m θ hθ y xs
    induction θ with
    | falsum => simp [relabelForm, BoundedFormula.Realize, BoundedFormula.mapTermRel]
    | equal t₁ t₂ =>
      simp only [relabelForm, BoundedFormula.Realize, BoundedFormula.mapTermRel]
      rw [hterm t₁ (fun a ha => hθ a (List.mem_append_left _ ha)) y xs,
          hterm t₂ (fun a ha => hθ a (List.mem_append_right _ ha)) y xs]
    | rel r ts =>
      simp only [relabelForm, BoundedFormula.Realize, BoundedFormula.mapTermRel]
      have hts : (fun i => Term.realize (Sum.elim (Sum.elim (↑) ![y]) xs) (ts i)) =
          (fun i => Term.realize (Sum.elim (Fin.snoc v y) xs)
            (Term.relabel (Sum.map mapVar id) (ts i))) := by
        funext i
        exact hterm (ts i)
          (fun a ha => hθ a (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ha⟩)) y xs
      rw [hts]
    | imp θ₁ θ₂ ih1 ih2 =>
      simp only [relabelForm, BoundedFormula.Realize, BoundedFormula.mapTermRel]
      exact imp_congr
        (ih1 (fun a ha => hθ a (List.mem_append_left _ ha)) xs)
        (ih2 (fun a ha => hθ a (List.mem_append_right _ ha)) xs)
    | all θ ih =>
      simp only [relabelForm, BoundedFormula.Realize, BoundedFormula.mapTermRel]
      exact forall_congr' fun a => ih hθ (Fin.snoc xs a)
  refine ⟨n, v, ψ, fun i => (cs.get i).2, fun y => ?_⟩
  exact hform φ (fun _ ha => ha) y default

lemma langRU_definable_to_UBounded {A D : Set ℝ}
    (hD : @Set.Definable₁ ℝ A langRU (structRU U0) D) :
    ∃ (n : ℕ) (v : Fin n → ℝ) (φ : UBounded (n + 1)),
      (∀ i, v i ∈ A) ∧ ∀ y : ℝ, y ∈ D ↔ φ.eval (Fin.snoc v y) := by
  let _ : langRU.Structure ℝ := structRU U0
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hD
  obtain ⟨θ, hθ⟩ := hD
  obtain ⟨n, v, ψ, hv, hψ⟩ := relabel_fin_params θ
  refine ⟨n, v, formulaRUToUB (n + 1) (m := 0) ψ, hv, fun y => ?_⟩
  have h1 : y ∈ D ↔ ![y] ∈ {x : Fin 1 → ℝ | x 0 ∈ D} := by simp
  rw [h1, hθ, Set.mem_ofPred_eq, hψ y]
  have hev := eval_formulaRUToUB ψ (Fin.snoc v y) (@default (Fin 0 → ℝ) Unique.instInhabited)
  rw [append_zero_eq] at hev
  rw [Formula.Realize]
  exact hev.symm

lemma langR_definable_to_QF {B E : Set ℝ}
    (hE : @Set.Definable₁ ℝ B langR structR E) :
    ∃ (n : ℕ) (v : Fin n → ℝ) (φ : QFForm (n + 1)),
      (∀ i, v i ∈ B) ∧ ∀ y : ℝ, y ∈ E ↔ φ.eval (Fin.snoc v y) := by
  let _ : langR.Structure ℝ := structR
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hE
  obtain ⟨θ, hθ⟩ := hE
  obtain ⟨n, v, ψ, hv, hψ⟩ := relabel_fin_params θ
  refine ⟨n, v, rcfQE (formulaRToRCF (n + 1) (m := 0) ψ), hv, fun y => ?_⟩
  have h1 : y ∈ E ↔ ![y] ∈ {x : Fin 1 → ℝ | x 0 ∈ E} := by simp
  rw [h1, hθ, Set.mem_ofPred_eq, hψ y, eval_rcfQE]
  have hev := eval_formulaRToRCF ψ (Fin.snoc v y) (@default (Fin 0 → ℝ) Unique.instInhabited)
  rw [append_zero_eq] at hev
  rw [Formula.Realize]
  exact hev.symm

/-! ### Section 5: Definability of polynomial zero sets, parameter substitution, and `main` -/

def powTermR {α : Type*} (z1 t : langR.Term α) : ℕ → langR.Term α
  | 0 => z1
  | k + 1 => tMulR (powTermR z1 t k) t

lemma realize_powTermR {α : Type*} (z1 t : langR.Term α) (v : α → ℝ)
    (hz1 : @Term.realize langR ℝ structR _ v z1 = 1) :
    ∀ k : ℕ, @Term.realize langR ℝ structR _ v (powTermR z1 t k) =
      (@Term.realize langR ℝ structR _ v t) ^ k
  | 0 => by simp [powTermR, hz1]
  | k + 1 => by
    unfold powTermR
    rw [realize_tMulR, realize_powTermR z1 t v hz1 k, pow_succ]

def sumTermsR {α : Type*} (z0 : langR.Term α) : List (langR.Term α) → langR.Term α
  | [] => z0
  | t :: ts => tAddR t (sumTermsR z0 ts)

lemma realize_sumTermsR {α : Type*} (z0 : langR.Term α) (ts : List (langR.Term α)) (v : α → ℝ)
    (hz0 : @Term.realize langR ℝ structR _ v z0 = 0) :
    @Term.realize langR ℝ structR _ v (sumTermsR z0 ts) =
      (ts.map fun t => @Term.realize langR ℝ structR _ v t).sum := by
  induction ts with
  | nil => simp [sumTermsR, hz0]
  | cons t rest ih => simp [sumTermsR, realize_tAddR, ih]

def prodTermsR {α : Type*} (z1 : langR.Term α) : List (langR.Term α) → langR.Term α
  | [] => z1
  | t :: ts => tMulR t (prodTermsR z1 ts)

lemma realize_prodTermsR {α : Type*} (z1 : langR.Term α) (ts : List (langR.Term α)) (v : α → ℝ)
    (hz1 : @Term.realize langR ℝ structR _ v z1 = 1) :
    @Term.realize langR ℝ structR _ v (prodTermsR z1 ts) =
      (ts.map fun t => @Term.realize langR ℝ structR _ v t).prod := by
  induction ts with
  | nil => simp [prodTermsR, hz1]
  | cons t rest ih => simp [prodTermsR, realize_tMulR, ih]

lemma list_map_sum_toList {α : Type*} (s : Finset α) (f : α → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change (s.toList.map f).sum = (s.val.map f).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]

/-- Build a `langR.Formula (Fin k)` realizing `evalMv v p = 0`. -/
def mvPolyEqZeroFormula {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : langR.Formula (Fin k) :=
  let z0 : langR.Term (Fin k ⊕ Fin 2) := Term.var (Sum.inr (Fin.castSucc 0))
  let z1 : langR.Term (Fin k ⊕ Fin 2) := Term.var (Sum.inr (Fin.last 1))
  let monTerm (d : Fin k →₀ ℕ) : langR.Term (Fin k ⊕ Fin 2) :=
    prodTermsR z1 ((List.finRange k).map fun i => powTermR z1 (Term.var (Sum.inl i)) (d i))
  let posList : List (langR.Term (Fin k ⊕ Fin 2)) :=
    p.support.toList.map fun d => natMulTermR z0 (monTerm d) (p.coeff d).toNat
  let negList : List (langR.Term (Fin k ⊕ Fin 2)) :=
    p.support.toList.map fun d => natMulTermR z0 (monTerm d) (-(p.coeff d)).toNat
  (((fIsZeroR z0 ⊓ fIsOneR z1) ⊓ (sumTermsR z0 posList).bdEqual (sumTermsR z0 negList)).ex).ex

lemma realize_mvPolyEqZeroFormula {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (v : Fin k → ℝ) :
    @Formula.Realize langR ℝ structR (Fin k) (mvPolyEqZeroFormula p) v ↔ evalMv v p = 0 := by
  let _ : langR.Structure ℝ := structR
  unfold mvPolyEqZeroFormula
  simp only [Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsZeroR, realize_fIsOneR, BoundedFormula.realize_bdEqual, Term.realize,
    Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  let def0 : Fin 0 → ℝ := @default (Fin 0 → ℝ) Unique.instInhabited
  let env : Fin k ⊕ Fin 2 → ℝ :=
    Sum.elim v (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) def0 (0 : ℝ)) (1 : ℝ))
  let z0 : langR.Term (Fin k ⊕ Fin 2) := Term.var (Sum.inr (Fin.castSucc 0))
  let z1 : langR.Term (Fin k ⊕ Fin 2) := Term.var (Sum.inr (Fin.last 1))
  let monTerm (d : Fin k →₀ ℕ) : langR.Term (Fin k ⊕ Fin 2) :=
    prodTermsR z1 ((List.finRange k).map fun i => powTermR z1 (Term.var (Sum.inl i)) (d i))
  have hcast :
      @Term.realize langR ℝ structR _ env
          (sumTermsR z0 (p.support.toList.map fun d =>
            natMulTermR z0 (monTerm d) (p.coeff d).toNat)) -
        @Term.realize langR ℝ structR _ env
          (sumTermsR z0 (p.support.toList.map fun d =>
            natMulTermR z0 (monTerm d) (-(p.coeff d)).toNat)) =
        evalMv v p := by
    have hz0 : @Term.realize langR ℝ structR _ env z0 = 0 := by
      change Fin.snoc (α := fun _ => ℝ)
        (Fin.snoc (α := fun _ => ℝ) def0 (0 : ℝ)) (1 : ℝ) (Fin.castSucc (Fin.last 0)) = 0
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    have hz1 : @Term.realize langR ℝ structR _ env z1 = 1 := by
      change Fin.snoc (α := fun _ => ℝ)
        (Fin.snoc (α := fun _ => ℝ) def0 (0 : ℝ)) (1 : ℝ) (Fin.last 1) = 1
      rw [Fin.snoc_last]
    rw [realize_sumTermsR _ _ _ hz0, realize_sumTermsR _ _ _ hz0]
    simp only [List.map_map, Function.comp_def]
    have hmon : ∀ d : Fin k →₀ ℕ,
        @Term.realize langR ℝ structR _ env (monTerm d) = ∏ i : Fin k, (v i) ^ (d i) := by
      intro d
      unfold monTerm
      rw [realize_prodTermsR _ _ _ hz1, List.map_map]
      have hmap : ((List.finRange k).map (fun i =>
          @Term.realize langR ℝ structR _ env (powTermR z1 (Term.var (Sum.inl i)) (d i)))) =
          (List.finRange k).map (fun i => (v i) ^ (d i)) := by
        refine List.map_congr_left fun i _ => ?_
        rw [realize_powTermR _ _ _ hz1]
        simp [env, Term.realize]
      change ((List.finRange k).map (fun i =>
          @Term.realize langR ℝ structR _ env (powTermR z1 (Term.var (Sum.inl i)) (d i)))).prod = _
      rw [hmap]
      have hfin : (∏ i : Fin k, (v i) ^ (d i)) =
          ((List.finRange k).map fun i => (v i) ^ (d i)).prod := by
        change ((Finset.univ : Finset (Fin k)).val.map fun i => (v i) ^ (d i)).prod = _
        have hv : (Finset.univ : Finset (Fin k)).val = (List.finRange k : Multiset (Fin k)) := rfl
        rw [hv, Multiset.map_coe, Multiset.prod_coe]
      exact hfin.symm
    have hsum_pos : (p.support.toList.map fun d =>
        @Term.realize langR ℝ structR _ env (natMulTermR z0 (monTerm d) (p.coeff d).toNat)).sum =
        ∑ d ∈ p.support, ((p.coeff d).toNat : ℝ) * ∏ i : Fin k, (v i) ^ (d i) := by
      rw [← list_map_sum_toList]
      refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
      rw [realize_natMulTermR _ _ _ hz0, hmon d]
    have hsum_neg : (p.support.toList.map fun d =>
        @Term.realize langR ℝ structR _ env (natMulTermR z0 (monTerm d) (-(p.coeff d)).toNat)).sum =
        ∑ d ∈ p.support, ((-(p.coeff d)).toNat : ℝ) * ∏ i : Fin k, (v i) ^ (d i) := by
      rw [← list_map_sum_toList]
      refine congrArg List.sum (List.map_congr_left fun d _ => ?_)
      rw [realize_natMulTermR _ _ _ hz0, hmon d]
    rw [hsum_pos, hsum_neg, ← Finset.sum_sub_distrib, evalMv, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    have hint : ((p.coeff d).toNat : ℝ) - ((-(p.coeff d)).toNat : ℝ) = ((p.coeff d : ℤ) : ℝ) := by
      have hz : ((p.coeff d).toNat : ℤ) - ((-(p.coeff d)).toNat : ℤ) = p.coeff d := by omega
      exact_mod_cast hz
    rw [← sub_mul, hint]
    rfl
  constructor
  · rintro ⟨a, b, ⟨rfl, rfl⟩, heq⟩
    have heq' : @Term.realize langR ℝ structR _ env
        (sumTermsR z0 (p.support.toList.map fun d =>
          natMulTermR z0 (monTerm d) (p.coeff d).toNat)) =
        @Term.realize langR ℝ structR _ env
        (sumTermsR z0 (p.support.toList.map fun d =>
          natMulTermR z0 (monTerm d) (-(p.coeff d)).toNat)) :=
      heq
    rw [← hcast, heq', sub_self]
  · intro hev
    refine ⟨0, 1, ⟨rfl, rfl⟩, ?_⟩
    exact sub_eq_zero.mp (hcast.trans hev)

/-- Parameter substitution lemma for any first-order language `L`: if `φ : L.Formula (Fin (n + 1))`
and every singleton `{v i}` is `A`-definable in `L`, then `{y | φ.Realize (Fin.snoc v y)}` is
`A`-definable in `L`. -/
lemma definable₁_subst_params {L : FirstOrder.Language} [L.Structure ℝ]
    (A : Set ℝ) {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i : Fin n, A.Definable₁ L {v i})
    (φ : L.Formula (Fin (n + 1))) :
    A.Definable₁ L {y : ℝ | φ.Realize (Fin.snoc v y)} := by
  let Sφ0 : Set (Fin (n + 1) → ℝ) := Set.ofPred φ.Realize
  have hSφ0 : A.Definable L Sφ0 :=
    ((Set.empty_definable_iff (L := L) (s := Sφ0)).mpr ⟨φ, rfl⟩).mono (Set.empty_subset A)
  let ρ : Fin (n + 1) → Fin 1 ⊕ Fin n :=
    Fin.snoc (fun i : Fin n => Sum.inr i) (Sum.inl 0)
  have hSφ : A.Definable L ((fun g : (Fin 1 ⊕ Fin n) → ℝ => g ∘ ρ) ⁻¹' Sφ0) :=
    hSφ0.preimage_comp ρ
  have hSvi : ∀ i : Fin n,
      A.Definable L ((fun g : (Fin 1 ⊕ Fin n) → ℝ => g ∘ fun _ : Fin 1 => Sum.inr i) ⁻¹'
        {x : Fin 1 → ℝ | x 0 ∈ ({v i} : Set ℝ)}) := fun i =>
    (hv i).preimage_comp (fun _ : Fin 1 => Sum.inr i)
  have hSall : A.Definable L
      (⋂ i : Fin n, (fun g : (Fin 1 ⊕ Fin n) → ℝ => g ∘ fun _ : Fin 1 => Sum.inr i) ⁻¹'
        {x : Fin 1 → ℝ | x 0 ∈ ({v i} : Set ℝ)}) :=
    Set.definable_iInter_of_finite hSvi
  have hex := (hSall.inter hSφ).exists_of_finite
  rw [Set.Definable₁]
  convert hex using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
    Set.mem_singleton_iff, Function.comp_apply, Sum.elim_inr, Sφ0]
  have hcomp : ∀ u : Fin n → ℝ, Sum.elim x u ∘ ρ = Fin.snoc u (x 0) := by
    intro u; funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [ρ]
    · intro j; simp [ρ]
  simp_rw [hcomp]
  constructor
  · intro hx
    exact ⟨v, fun _ => rfl, hx⟩
  · rintro ⟨u, hu, hreal⟩
    have huv : u = v := funext hu
    rwa [huv] at hreal

/-- If `x` is a real root of a nonzero real polynomial `q`, there exist rationals `p₁ < x < p₂`
isolating `x` from all other real roots of `q`. -/
lemma exists_rat_Ioo_isolating_root {q : Polynomial ℝ} (hq : q ≠ 0) {x : ℝ} (hx : q.eval x = 0) :
    ∃ p₁ p₂ : ℚ, (p₁ : ℝ) < x ∧ x < (p₂ : ℝ) ∧
      {z : ℝ | q.eval z = 0} ∩ Set.Ioo (p₁ : ℝ) (p₂ : ℝ) = {x} := by
  classical
  let R : Finset ℝ := (q.roots.toFinset).erase x
  have hε_ex : ∃ ε > 0, ∀ r ∈ R, ε ≤ |r - x| := by
    by_cases hR : R.Nonempty
    · obtain ⟨r₀, hr₀, hmin⟩ := R.exists_min_image (fun r => |r - x|) hR
      have hne : r₀ ≠ x := (Finset.mem_erase.mp hr₀).1
      exact ⟨|r₀ - x|, abs_pos.mpr (sub_ne_zero.mpr hne), hmin⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hR
      exact ⟨1, zero_lt_one, fun r hr => by rw [hR] at hr; exact absurd hr (Finset.notMem_empty _)⟩
  obtain ⟨ε, hε, hRmin⟩ := hε_ex
  obtain ⟨p₁, hp₁1, hp₁2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨p₂, hp₂1, hp₂2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨p₁, p₂, hp₁2, hp₂1, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz0, hzp₁, hzp₂⟩
    by_contra hne
    have hzR : z ∈ R := Finset.mem_erase.mpr
      ⟨hne, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr hz0)⟩
    have hd := hRmin z hzR
    have hlt : |z - x| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  · rintro rfl
    exact ⟨hx, hp₁2, hp₂1⟩

/-- **Dichotomy for `R_{U0}`**: for every `A ⊆ ℝ`, every `R_{U0}(A)`-definable `D ⊆ ℝ`, and every
`y ∈ D`, either `y ∈ interior D` or `{y}` is `R_{U0}(A)`-definable. -/
theorem definable_RU_U0_dichotomy (A D : Set ℝ)
    (hD : @Set.Definable₁ ℝ A langRU (structRU U0) D) :
    ∀ y ∈ D, y ∈ interior D ∨ @Set.Definable₁ ℝ A langRU (structRU U0) {y} := by
  let _ : langRU.Structure ℝ := structRU U0
  obtain ⟨n, v, φ, hv, hφ⟩ := langRU_definable_to_UBounded hD
  intro y hy
  let L := atomsY (r := 0) φ
  by_cases hy_star : y ∈ Zstar L v
  · right
    obtain ⟨a, _, uStar, π, huStar, hQne, hQroot⟩ := hy_star
    set Q := limitPoly (degBound (toUniY a.2)) (toUniY a.2) π
    obtain ⟨p₁, p₂, _, _, hiso⟩ := exists_rat_Ioo_isolating_root hQne hQroot
    let w : Fin (n + a.1) → ℝ := Fin.append v uStar
    have hw_def : ∀ i : Fin (n + a.1), @Set.Definable₁ ℝ A langRU (structRU U0) {w i} := by
      intro i
      by_cases hi : i.val < n
      · have h1 : i = Fin.castAdd a.1 ⟨i.val, hi⟩ := Fin.ext rfl
        have hwi : w i = v ⟨i.val, hi⟩ := by
          conv_lhs => rw [h1]
          exact Fin.append_left v uStar ⟨i.val, hi⟩
        rw [hwi]
        exact Set.Definable.singleton_of_mem langRU (hv ⟨i.val, hi⟩)
      · have h1 : i = Fin.natAdd n ⟨i.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
        have hwi : w i = uStar ⟨i.val - n, by omega⟩ := by
          conv_lhs => rw [h1]
          exact Fin.append_right v uStar ⟨i.val - n, by omega⟩
        rw [hwi]
        exact (mem_U0_singleton_empty_definable
          (huStar ⟨i.val - n, by omega⟩)).mono (Set.empty_subset A)
    let θR : langR.Formula (Fin (n + a.1 + 1)) := mvPolyEqZeroFormula (fromUniLast Q)
    let θRU : langRU.Formula (Fin (n + a.1 + 1)) := lhomRToRU.onFormula θR
    have hZ_def : @Set.Definable₁ ℝ A langRU (structRU U0) {z : ℝ | (evalPoly w Q).eval z = 0} := by
      have hsub := @definable₁_subst_params langRU (structRU U0) A (n + a.1) w hw_def θRU
      have hset : {z : ℝ | @Formula.Realize langRU ℝ (structRU U0) _ θRU (Fin.snoc w z)} =
          {z : ℝ | (evalPoly w Q).eval z = 0} := by
        ext z
        simp only [Set.mem_ofPred_eq, θRU]
        have hexp := lhomRToRU_isExpansion U0
        let _ : langR.Structure ℝ := structR
        rw [LHom.realize_onFormula]
        change @Formula.Realize langR ℝ structR _ θR (Fin.snoc w z) ↔ _
        rw [realize_mvPolyEqZeroFormula, evalMv_fromUniLast]
      rwa [hset] at hsub
    have hIoo_def : @Set.Definable₁ ℝ A langRU (structRU U0) (Set.Ioo (p₁ : ℝ) (p₂ : ℝ)) :=
      (Ioo_rat_definable_RU U0 p₁ p₂).mono (Set.empty_subset A)
    have hinter := hZ_def.inter hIoo_def
    rw [Set.Definable₁]
    convert hinter using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← hiso]
    rfl
  · left
    have hy_notcl : y ∉ closure (Zset L v) := fun hcl => hy_star (closure_Zset_subset_Zstar L v hcl)
    have hopen : IsOpen (closure (Zset L v))ᶜ := isClosed_closure.isOpen_compl
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen y hy_notcl
    have hdisj : Disjoint (Set.Ioo (y - ε) (y + ε)) (Zset L v) := by
      rw [Set.disjoint_left]
      intro z hz hzZ
      have hz_ball : z ∈ Metric.ball y ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact hball hz_ball (subset_closure hzZ)
    have hsubD : Set.Ioo (y - ε) (y + ε) ⊆ D := by
      intro z hz
      rw [hφ z]
      have hc := ubounded_const_on_interval (r := 0) φ v Fin.elim0 (fun i => Fin.elim0 i)
        isPreconnected_Ioo hdisj y ⟨by linarith, by linarith⟩ z hz
      simp only [vecVY_zero] at hc
      exact hc.mp ((hφ y).mp hy)
    exact mem_interior.mpr ⟨Set.Ioo (y - ε) (y + ε), hsubD, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩

/-- **Dichotomy for `R = (ℝ; +, ×)`**: for every `B ⊆ ℝ`, every `langR(B)`-definable `E ⊆ ℝ`,
and every `x ∈ E`, either `x ∈ interior E` or `{x}` is `langR(B)`-definable. -/
theorem definable_R_dichotomy (B E : Set ℝ)
    (hE : @Set.Definable₁ ℝ B langR structR E) :
    ∀ x ∈ E, x ∈ interior E ∨ @Set.Definable₁ ℝ B langR structR {x} := by
  let _ : langR.Structure ℝ := structR
  obtain ⟨n, v, φ, hv, hφ⟩ := langR_definable_to_QF hE
  intro x hx
  let Z : Set ℝ := {z : ℝ | ∃ p ∈ φ.atoms, evalPoly v (toUniLast p) ≠ 0 ∧
    (evalPoly v (toUniLast p)).eval z = 0}
  by_cases hxZ : x ∈ Z
  · right
    obtain ⟨p, _, hqne, hqroot⟩ := hxZ
    obtain ⟨p₁, p₂, _, _, hiso⟩ := exists_rat_Ioo_isolating_root hqne hqroot
    have hv_def : ∀ i : Fin n, @Set.Definable₁ ℝ B langR structR {v i} := fun i =>
      Set.Definable.singleton_of_mem langR (hv i)
    have hZ_def : @Set.Definable₁ ℝ B langR structR
        {z : ℝ | (evalPoly v (toUniLast p)).eval z = 0} := by
      have hsub := @definable₁_subst_params langR structR B n v hv_def (mvPolyEqZeroFormula p)
      have hset : {z : ℝ | @Formula.Realize langR ℝ structR _
          (mvPolyEqZeroFormula p) (Fin.snoc v z)} =
          {z : ℝ | (evalPoly v (toUniLast p)).eval z = 0} := by
        ext z
        simp only [Set.mem_ofPred_eq, realize_mvPolyEqZeroFormula, eval_evalPoly_toUniLast]
      rwa [hset] at hsub
    have hIoo_def : @Set.Definable₁ ℝ B langR structR (Set.Ioo (p₁ : ℝ) (p₂ : ℝ)) :=
      (Ioo_rat_definable_R p₁ p₂).mono (Set.empty_subset B)
    have hinter := hZ_def.inter hIoo_def
    rw [Set.Definable₁]
    convert hinter using 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ← hiso]
  · left
    have hZ_fin : Z.Finite := by
      have hsub : Z ⊆ ⋃ p ∈ φ.atoms, {z : ℝ | evalPoly v (toUniLast p) ≠ 0 ∧
          (evalPoly v (toUniLast p)).eval z = 0} := by
        intro z ⟨p, hp, hne, hr⟩
        exact Set.mem_iUnion₂.mpr ⟨p, hp, hne, hr⟩
      refine Set.Finite.subset (φ.atoms.finite_toSet.biUnion fun p _ => ?_) hsub
      by_cases hq : evalPoly v (toUniLast p) = 0
      · simp [hq]
      · refine Set.Finite.subset (evalPoly v (toUniLast p)).roots.toFinset.finite_toSet
          fun z hz => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz.1).mpr hz.2)
    have hopen : IsOpen Zᶜ := hZ_fin.isClosed.isOpen_compl
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hball⟩ := hopen x hxZ
    have hdisj : Disjoint (Set.Ioo (x - ε) (x + ε)) Z := by
      rw [Set.disjoint_left]
      intro z hz hzZ
      have hz_ball : z ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact hball hz_ball hzZ
    have hsubE : Set.Ioo (x - ε) (x + ε) ⊆ E := by
      intro z hz
      rw [hφ z]
      refine (QFForm.eval_congr_of_sign φ fun p hp => ?_).mp ((hφ x).mp hx)
      rw [← eval_evalPoly_toUniLast, ← eval_evalPoly_toUniLast]
      set q := evalPoly v (toUniLast p)
      by_cases hq : q = 0
      · simp [hq]
      · have hno : ∀ w ∈ Set.Ioo (x - ε) (x + ε), q.eval w ≠ 0 := fun w hw h0 =>
          Set.disjoint_left.mp hdisj hw ⟨p, hp, hq, h0⟩
        have hsame : ∀ a ∈ Set.Ioo (x - ε) (x + ε), ∀ b ∈ Set.Ioo (x - ε) (x + ε),
            0 < q.eval a → 0 < q.eval b := by
          intro a ha b hb hpos
          by_contra hle
          have hneg : q.eval b < 0 := lt_of_le_of_ne (not_lt.mp hle) (hno b hb)
          obtain ⟨c, hcI, hc0⟩ := isPreconnected_Ioo.intermediate_value hb ha
            (Polynomial.continuous q).continuousOn ⟨le_of_lt hneg, le_of_lt hpos⟩
          exact hno c hcI hc0
        have hxI : x ∈ Set.Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
        rcases lt_or_gt_of_ne (hno x hxI) with hxneg | hxpos
        · have hzneg : q.eval z < 0 := by
            by_contra hge
            have hzpos : 0 < q.eval z := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hno z hz))
            linarith [hsame z hz x hxI hzpos]
          rw [signOf_eq_neg.mpr hxneg, signOf_eq_neg.mpr hzneg]
        · rw [signOf_eq_pos.mpr hxpos, signOf_eq_pos.mpr (hsame x hxI z hz hxpos)]
    exact mem_interior.mpr ⟨Set.Ioo (x - ε) (x + ε), hsubE, isOpen_Ioo, ⟨by linarith, by linarith⟩⟩

/-- **Exact Universal Characterization of Restrainedness** for every `U ⊆ ℝ`. -/
theorem isRestrained_iff (U : Set ℝ) :
    IsRestrained U ↔
      ∀ (A D : Set ℝ), @Set.Definable₁ ℝ A langRU (structRU U) D →
        ∀ x ∈ D, x ∈ interior D ∨ @Set.Definable₁ ℝ A langRU (structRU U) {x} := by
  let _ : langR.Structure ℝ := structR
  let _ : langRU.Structure ℝ := structRU U
  constructor
  · intro hR A D hD x hxD
    obtain ⟨B, hτ⟩ := hR A
    let T_B : TopologicalSpace ℝ :=
      { IsOpen := fun W => ∀ z ∈ W, z ∈ interior W ∨ (definableTopologyR B).IsOpen {z}
        isOpen_univ := fun z _ => Or.inl (by simp)
        isOpen_inter := fun W₁ W₂ h₁ h₂ z ⟨hz₁, hz₂⟩ => by
          rcases h₁ z hz₁ with hi₁ | hs
          · rcases h₂ z hz₂ with hi₂ | hs
            · left; rw [interior_inter]; exact ⟨hi₁, hi₂⟩
            · exact Or.inr hs
          · exact Or.inr hs
        isOpen_sUnion := fun S hS z ⟨W, hWS, hzW⟩ => by
          rcases hS W hWS z hzW with hi | hs
          · left; exact interior_mono (Set.subset_sUnion_of_mem hWS) hi
          · exact Or.inr hs }
    have hTB_le : T_B ≤ definableTopologyR B := by
      refine le_generateFrom fun E hE z hz => ?_
      rcases definable_R_dichotomy B E hE z hz with hi | hsing
      · exact Or.inl hi
      · exact Or.inr (TopologicalSpace.GenerateOpen.basic {z} hsing)
    have hD_open_B : (definableTopologyR B).IsOpen D := by
      rw [← hτ]
      exact TopologicalSpace.GenerateOpen.basic D hD
    have hD_TB : T_B.IsOpen D := hTB_le D hD_open_B
    rcases hD_TB x hxD with hi | hsing_open_B
    · exact Or.inl hi
    · right
      have hsing_open_RU : (definableTopologyRU U A).IsOpen {x} := by rwa [hτ]
      let T_basis : TopologicalSpace ℝ :=
        { IsOpen := fun W => ∀ z ∈ W, ∃ E : Set ℝ,
            @Set.Definable₁ ℝ A langRU (structRU U) E ∧ z ∈ E ∧ E ⊆ W
          isOpen_univ := fun z _ => ⟨Set.univ, by
            rw [Set.Definable₁]
            have : {v : Fin 1 → ℝ | v 0 ∈ (Set.univ : Set ℝ)} = Set.univ := by ext v; simp
            rw [this]; exact Set.definable_univ, Set.mem_univ z, Set.subset_univ _⟩
          isOpen_inter := fun W₁ W₂ h₁ h₂ z ⟨hz₁, hz₂⟩ => by
            obtain ⟨E₁, hE₁, hzE₁, hsub₁⟩ := h₁ z hz₁
            obtain ⟨E₂, hE₂, hzE₂, hsub₂⟩ := h₂ z hz₂
            refine ⟨E₁ ∩ E₂, ?_, ⟨hzE₁, hzE₂⟩, Set.inter_subset_inter hsub₁ hsub₂⟩
            rw [Set.Definable₁] at hE₁ hE₂ ⊢
            exact hE₁.inter hE₂
          isOpen_sUnion := fun S hS z ⟨W, hWS, hzW⟩ => by
            obtain ⟨E, hE, hzE, hsub⟩ := hS W hWS z hzW
            exact ⟨E, hE, hzE, Set.Subset.trans hsub (Set.subset_sUnion_of_mem hWS)⟩ }
      have hTbasis_le : T_basis ≤ definableTopologyRU U A :=
        le_generateFrom fun E hE z hz => ⟨E, hE, hz, Set.Subset.rfl⟩
      obtain ⟨E, hE_def, hxE, hE_sub⟩ := hTbasis_le {x} hsing_open_RU x (Set.mem_singleton x)
      have hE_eq : E = {x} := Set.Subset.antisymm hE_sub (Set.singleton_subset_iff.mpr hxE)
      rwa [← hE_eq]
  · intro hdich A
    let B : Set ℝ := {x : ℝ | @Set.Definable₁ ℝ A langRU (structRU U) {x}}
    refine ⟨B, ?_⟩
    rw [TopologicalSpace.ext_iff]
    intro W
    constructor
    · have hle : definableTopologyR B ≤ definableTopologyRU U A := by
        refine le_generateFrom fun D hD => ?_
        have hpoint : ∀ x ∈ D, ∃ V : Set ℝ, (definableTopologyR B).IsOpen V ∧ x ∈ V ∧ V ⊆ D := by
          intro x hx
          rcases hdich A D hD x hx with hi | hsing
          · rw [mem_interior] at hi
            obtain ⟨O, hOD, hOopen, hxO⟩ := hi
            rw [Metric.isOpen_iff] at hOopen
            obtain ⟨ε, hε, hball⟩ := hOopen x hxO
            obtain ⟨p₁, hp₁1, hp₁2⟩ := exists_rat_btwn (show x - ε < x by linarith)
            obtain ⟨p₂, hp₂1, hp₂2⟩ := exists_rat_btwn (show x < x + ε by linarith)
            refine ⟨Set.Ioo (p₁ : ℝ) (p₂ : ℝ),
              TopologicalSpace.GenerateOpen.basic _
                ((Ioo_rat_definable_R p₁ p₂).mono (Set.empty_subset B)),
              ⟨hp₁2, hp₂1⟩, fun z hz => hOD (hball (by
                rw [Metric.mem_ball, Real.dist_eq, abs_lt]
                exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))⟩
          · have hxB : x ∈ B := hsing
            refine ⟨{x},
              TopologicalSpace.GenerateOpen.basic _ (Set.Definable.singleton_of_mem langR hxB),
              Set.mem_singleton x, Set.singleton_subset_iff.mpr hx⟩
        have hopen_union : (definableTopologyR B).IsOpen
            (⋃₀ {V : Set ℝ | ∃ (x : ℝ) (hx : x ∈ D), V = (hpoint x hx).choose}) :=
          (definableTopologyR B).isOpen_sUnion _ (by
            rintro V ⟨x, hx, rfl⟩
            exact (hpoint x hx).choose_spec.1)
        have hEq : ⋃₀ {V : Set ℝ | ∃ (x : ℝ) (hx : x ∈ D), V = (hpoint x hx).choose} = D := by
          ext z
          simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨V, ⟨x, hx, rfl⟩, hzV⟩
            exact (hpoint x hx).choose_spec.2.2 hzV
          · intro hz
            exact ⟨(hpoint z hz).choose, ⟨z, hz, rfl⟩, (hpoint z hz).choose_spec.2.1⟩
        rwa [hEq] at hopen_union
      exact fun hW => hle W hW
    · have hle : definableTopologyRU U A ≤ definableTopologyR B := by
        refine le_generateFrom fun E hE => ?_
        have hE_RU : @Set.Definable₁ ℝ A langRU (structRU U) E := by
          have hE' : @Set.Definable₁ ℝ B langR structR E := hE
          rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hE'
          obtain ⟨θ, hθ⟩ := hE'
          obtain ⟨n, v, ψ, hv, hψ⟩ := relabel_fin_params θ
          have hv_def : ∀ i : Fin n, @Set.Definable₁ ℝ A langRU (structRU U) {v i} := fun i => hv i
          let ψRU : langRU.Formula (Fin (n + 1)) := lhomRToRU.onFormula ψ
          have hsub := @definable₁_subst_params langRU (structRU U) A n v hv_def ψRU
          have hset :
              {y : ℝ | @Formula.Realize langRU ℝ (structRU U) _ ψRU (Fin.snoc v y)} = E := by
            ext y
            simp only [Set.mem_ofPred_eq, ψRU]
            have hexp := lhomRToRU_isExpansion U
            rw [LHom.realize_onFormula]
            change @Formula.Realize langR ℝ structR _ ψ (Fin.snoc v y) ↔ y ∈ E
            rw [← hψ y]
            have h1 : y ∈ E ↔ ![y] ∈ {x : Fin 1 → ℝ | x 0 ∈ E} := by simp
            rw [h1, hθ, Set.mem_ofPred_eq]
          rwa [hset] at hsub
        exact TopologicalSpace.GenerateOpen.basic E hE_RU
      exact fun hW => hle W hW

/-- Combined proof of `OMA.S_mo_463947.main`. -/
theorem mo_463947_proof :
    (∃ U : Set ℝ, U.Countable ∧ IsClosed U ∧ ¬ IsDMinimal U ∧ IsRestrained U) ∧
    (∀ U : Set ℝ, IsRestrained U ↔
      ∀ (A D : Set ℝ), @Set.Definable₁ ℝ A langRU (structRU U) D →
        ∀ x ∈ D, x ∈ interior D ∨ @Set.Definable₁ ℝ A langRU (structRU U) {x}) := by
  refine ⟨?_, isRestrained_iff⟩
  refine ⟨U0, U0_countable, U0_isClosed, not_isDMinimal_U0, ?_⟩
  rw [isRestrained_iff U0]
  exact definable_RU_U0_dichotomy

end OMA_P463947_QE

theorem OMA.solution : type_of% @OMA.S_mo_463947.main :=
  OMA_P463947_QE.mo_463947_proof
