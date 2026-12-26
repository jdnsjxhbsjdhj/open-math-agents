import OMAStatements.S_e_frac_matching_local
import Mathlib

namespace OMA.S_e_frac_matching_local

open scoped BigOperators

/-! ### Section 1: Weak LP Duality & 2-Approximation -/

lemma load_nonneg {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → Fin n → ℝ}
    (hx : IsFracMatching G x) (u : Fin n) : 0 ≤ load x u :=
  Finset.sum_nonneg (fun v _ => hx.1 u v)

lemma weak_duality_vertexCover {n : ℕ} (G : SimpleGraph (Fin n))
    (y : Fin n → Fin n → ℝ) (C : Finset (Fin n))
    (hy : IsFracMatching G y) (hC : IsVertexCover G C) :
    matchingSize y ≤ (C.card : ℝ) := by
  classical
  have hpair : ∀ u v : Fin n,
      y u v ≤ (if u ∈ C then y u v else 0) + (if v ∈ C then y u v else 0) := by
    intro u v
    by_cases hadj : G.Adj u v
    · rcases hC u v hadj with hu | hv
      · simp only [hu, ↓reduceIte]
        have h0 : 0 ≤ (if v ∈ C then y u v else 0) := by
          split_ifs
          · exact hy.1 u v
          · exact le_rfl
        linarith
      · simp only [hv, ↓reduceIte]
        have h0 : 0 ≤ (if u ∈ C then y u v else 0) := by
          split_ifs
          · exact hy.1 u v
          · exact le_rfl
        linarith
    · rw [hy.2.2.1 u v hadj]
      simp
  have hsum : ∑ u : Fin n, load y u ≤ 2 * (C.card : ℝ) := by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, y u v ≤
        ∑ u : Fin n, ∑ v : Fin n,
          ((if u ∈ C then y u v else 0) + (if v ∈ C then y u v else 0)) :=
      Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hpair u v))
    have h2 : ∑ u : Fin n, ∑ v : Fin n,
          ((if u ∈ C then y u v else 0) + (if v ∈ C then y u v else 0)) =
        (∑ u : Fin n, ∑ v : Fin n, if u ∈ C then y u v else 0) +
        (∑ u : Fin n, ∑ v : Fin n, if v ∈ C then y u v else 0) := by
      simp only [Finset.sum_add_distrib]
    have hleft : (∑ u : Fin n, ∑ v : Fin n, if u ∈ C then y u v else 0) =
        ∑ u ∈ C, load y u := by
      have : ∀ u : Fin n, (∑ v : Fin n, if u ∈ C then y u v else 0) =
          if u ∈ C then load y u else 0 := by
        intro u
        split_ifs <;> simp [load]
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    have hright : (∑ u : Fin n, ∑ v : Fin n, if v ∈ C then y u v else 0) =
        ∑ v ∈ C, load y v := by
      rw [Finset.sum_comm]
      have : ∀ v : Fin n, (∑ u : Fin n, if v ∈ C then y u v else 0) =
          if v ∈ C then load y v else 0 := by
        intro v
        split_ifs with hv
        · simp only [load]
          refine Finset.sum_congr rfl (fun u _ => hy.2.1 u v)
        · simp
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    have hCsum : ∑ u ∈ C, load y u ≤ (C.card : ℝ) := by
      calc ∑ u ∈ C, load y u
          ≤ ∑ _u ∈ C, (1 : ℝ) := Finset.sum_le_sum (fun u _ => hy.2.2.2 u)
        _ = (C.card : ℝ) := by simp
    unfold load at h1 ⊢
    linarith
  unfold matchingSize
  linarith

lemma maximal_two_approx {n : ℕ} (G : SimpleGraph (Fin n)) (x y : Fin n → Fin n → ℝ)
    (hx : IsMaximalFracMatching G x) (hy : IsFracMatching G y) :
    matchingSize y ≤ 2 * matchingSize x := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun u => load x u = 1)
  have hSC : IsVertexCover G S := by
    intro u v huv
    rcases hx.2 u v huv with hu | hv
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)
  have h1 : matchingSize y ≤ (S.card : ℝ) := weak_duality_vertexCover G y S hy hSC
  have h2 : (S.card : ℝ) ≤ ∑ u : Fin n, load x u := by
    calc (S.card : ℝ)
        = ∑ _u ∈ S, (1 : ℝ) := by simp
      _ = ∑ u ∈ S, load x u := by
          refine Finset.sum_congr rfl (fun u hu => ?_)
          exact ((Finset.mem_filter.mp hu).2).symm
      _ ≤ ∑ u : Fin n, load x u :=
          Finset.sum_le_univ_sum_of_nonneg (fun u => load_nonneg hx.1 u)
  unfold matchingSize at h1 ⊢
  linarith

/-! ### Section 2: Neighbor Port List & Bipartite Proportional Proposal Lemmas -/

lemma mem_nbrList_iff {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    v ∈ nbrList G u ↔ G.Adj u v := by
  classical
  unfold nbrList
  simp [Finset.mem_sort]

lemma length_nbrList {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) :
    (nbrList G u).length = vdeg G u := by
  classical
  unfold nbrList vdeg
  exact Finset.length_sort _

lemma bipProp_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (hx : IsFracMatching G x) (t : ℕ) (u v : Fin n) :
    0 ≤ bipProp G col x t u v := by
  classical
  unfold bipProp
  split_ifs
  · linarith [hx.2.2.2 u]
  · exact le_rfl

lemma bipProp_eq_zero_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (t : ℕ) (u v : Fin n) (h : ¬ G.Adj u v) :
    bipProp G col x t u v = 0 := by
  classical
  unfold bipProp
  split_ifs with hc
  · exfalso
    have hmem : v ∈ nbrList G u := List.mem_of_getElem? hc.2
    exact h ((mem_nbrList_iff G u v).mp hmem)
  · rfl

lemma bipProp_eq_zero_of_col_eq {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (x : Fin n → Fin n → ℝ) (t : ℕ) (u v : Fin n)
    (h : col u = false → col v = false) :
    bipProp G col x t u v = 0 := by
  classical
  unfold bipProp
  split_ifs with hc
  · exfalso
    have hmem : v ∈ nbrList G u := List.mem_of_getElem? hc.2
    have hadj : G.Adj u v := (mem_nbrList_iff G u v).mp hmem
    exact hcol u v hadj (hc.1.trans (h hc.1).symm)
  · rfl

lemma bipInProp_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (hx : IsFracMatching G x) (t : ℕ) (v : Fin n) :
    0 ≤ bipInProp G col x t v :=
  Finset.sum_nonneg (fun u _ => bipProp_nonneg G col x hx t u v)

lemma bipScale_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (hx : IsFracMatching G x) (t : ℕ) (v : Fin n) :
    0 ≤ bipScale G col x t v ∧ bipScale G col x t v ≤ 1 := by
  classical
  unfold bipScale
  split_ifs with h
  · exact ⟨by norm_num, le_rfl⟩
  · have hrem : 0 ≤ 1 - load x v := by linarith [hx.2.2.2 v]
    have hpos : 0 < bipInProp G col x t v := by linarith
    refine ⟨div_nonneg hrem (le_of_lt hpos), ?_⟩
    exact (div_le_one hpos).mpr (le_of_lt (lt_of_not_ge h))

lemma bipScale_mul_inProp_le {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (hx : IsFracMatching G x) (t : ℕ) (v : Fin n) :
    bipScale G col x t v * bipInProp G col x t v ≤ 1 - load x v := by
  classical
  unfold bipScale
  split_ifs with h
  · linarith
  · have hrem : 0 ≤ 1 - load x v := by linarith [hx.2.2.2 v]
    have hpos : 0 < bipInProp G col x t v := by linarith
    rw [div_mul_cancel₀ _ (ne_of_gt hpos)]

lemma bipStep_load_black {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (t : ℕ) (x : Fin n → Fin n → ℝ)
    (u : Fin n) (hu : col u = false) :
    load (bipStep G col t x) u =
      load x u + ∑ v : Fin n, bipScale G col x t v * bipProp G col x t u v := by
  unfold load bipStep
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  cases hcv : col v
  · simp only [hu, hcv, Bool.false_eq_true, and_false, ↓reduceIte]
    have hp : bipProp G col x t u v = 0 :=
      bipProp_eq_zero_of_col_eq G col hcol x t u v (fun _ => hcv)
    simp [hp]
  · simp [hu, hcv]

lemma bipStep_load_white {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (t : ℕ) (x : Fin n → Fin n → ℝ) (v : Fin n) (hv : col v = true) :
    load (bipStep G col t x) v =
      load x v + bipScale G col x t v * bipInProp G col x t v := by
  unfold load bipStep bipInProp
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  cases hcu : col u
  · simp [hv, hcu]
  · simp only [hv, hcu, Bool.true_eq_false, false_and, and_false, ↓reduceIte]
    have hp : bipProp G col x t u v = 0 := by
      classical
      unfold bipProp
      simp [hcu]
    simp [hp]

lemma bipStep_isFracMatching {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (t : ℕ) (x : Fin n → Fin n → ℝ)
    (hx : IsFracMatching G x) :
    IsFracMatching G (bipStep G col t x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v
    unfold bipStep
    split_ifs
    · exact add_nonneg (hx.1 u v) (mul_nonneg (bipScale_bounds G col x hx t v).1
        (bipProp_nonneg G col x hx t u v))
    · exact add_nonneg (hx.1 u v) (mul_nonneg (bipScale_bounds G col x hx t u).1
        (bipProp_nonneg G col x hx t v u))
    · exact hx.1 u v
  · intro u v
    unfold bipStep
    cases hcu : col u <;> cases hcv : col v <;> simp [hcu, hcv, hx.2.1 u v]
  · intro u v hnot
    unfold bipStep
    have hnot' : ¬ G.Adj v u := fun h => hnot h.symm
    split_ifs
    · rw [hx.2.2.1 u v hnot, bipProp_eq_zero_of_not_adj G col x t u v hnot]; ring
    · rw [hx.2.2.1 u v hnot, bipProp_eq_zero_of_not_adj G col x t v u hnot']; ring
    · exact hx.2.2.1 u v hnot
  · intro w
    cases hcw : col w
    · rw [bipStep_load_black G col hcol t x w hcw]
      cases hget : (nbrList G w)[t]? with
      | none =>
          have hzero : ∀ v : Fin n, bipProp G col x t w v = 0 := by
            intro v
            classical
            unfold bipProp
            simp [hget]
          simp_rw [hzero, mul_zero, Finset.sum_const_zero, add_zero]
          exact hx.2.2.2 w
      | some v₀ =>
          have hsum : ∑ v : Fin n, bipScale G col x t v * bipProp G col x t w v =
              bipScale G col x t v₀ * (1 - load x w) := by
            rw [Finset.sum_eq_single v₀]
            · classical
              unfold bipProp
              simp [hcw, hget]
            · intro v _ hne
              classical
              unfold bipProp
              have : ¬ ((nbrList G w)[t]? = some v) := by
                rw [hget]; simp [Ne.symm hne]
              simp [this]
            · intro h; exact absurd (Finset.mem_univ v₀) h
          rw [hsum]
          have hs := (bipScale_bounds G col x hx t v₀).2
          have hrem : 0 ≤ 1 - load x w := by linarith [hx.2.2.2 w]
          nlinarith
    · rw [bipStep_load_white G col t x w hcw]
      linarith [bipScale_mul_inProp_le G col x hx t w]

lemma bipRun_isFracMatching {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) :
    ∀ t : ℕ, IsFracMatching G (bipRun G col t)
  | 0 => by
      refine ⟨fun _ _ => le_rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => ?_⟩
      simp [bipRun, load]
  | t + 1 => bipStep_isFracMatching G col hcol t (bipRun G col t) (bipRun_isFracMatching G col hcol t)

lemma bipRun_mono_step {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (t : ℕ) (u v : Fin n) :
    bipRun G col t u v ≤ bipRun G col (t + 1) u v := by
  have hx := bipRun_isFracMatching G col hcol t
  simp only [bipRun, bipStep]
  split_ifs
  · linarith [mul_nonneg (bipScale_bounds G col (bipRun G col t) hx t v).1
      (bipProp_nonneg G col (bipRun G col t) hx t u v)]
  · linarith [mul_nonneg (bipScale_bounds G col (bipRun G col t) hx t u).1
      (bipProp_nonneg G col (bipRun G col t) hx t v u)]
  · exact le_rfl

lemma bipRun_load_mono {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (u : Fin n) :
    load (bipRun G col t₁) u ≤ load (bipRun G col t₂) u := by
  induction hle with
  | refl => exact le_rfl
  | step _ ih =>
      refine le_trans ih ?_
      exact Finset.sum_le_sum (fun v _ => bipRun_mono_step G col hcol _ u v)

lemma bipStep_saturates_port {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (t : ℕ) (x : Fin n → Fin n → ℝ)
    (hx : IsFracMatching G x) (u v : Fin n) (hu : col u = false) (hv : col v = true)
    (hport : (nbrList G u)[t]? = some v) :
    load (bipStep G col t x) u = 1 ∨ load (bipStep G col t x) v = 1 := by
  by_cases hcond : bipInProp G col x t v ≤ 1 - load x v
  · left
    rw [bipStep_load_black G col hcol t x u hu]
    have hsum : ∑ w : Fin n, bipScale G col x t w * bipProp G col x t u w =
        bipScale G col x t v * (1 - load x u) := by
      rw [Finset.sum_eq_single v]
      · classical
        unfold bipProp
        simp [hu, hport]
      · intro w _ hne
        classical
        unfold bipProp
        have : ¬ ((nbrList G u)[t]? = some w) := by
          rw [hport]; simp [Ne.symm hne]
        simp [this]
      · intro h; exact absurd (Finset.mem_univ v) h
    have hs : bipScale G col x t v = 1 := by
      classical
      unfold bipScale
      simp [hcond]
    rw [hsum, hs]
    ring
  · right
    rw [bipStep_load_white G col t x v hv]
    have hrem : 0 ≤ 1 - load x v := by linarith [hx.2.2.2 v]
    have hpos : 0 < bipInProp G col x t v := by linarith
    have hs : bipScale G col x t v = (1 - load x v) / bipInProp G col x t v := by
      classical
      unfold bipScale
      simp [hcond]
    rw [hs, div_mul_cancel₀ _ (ne_of_gt hpos)]
    ring

lemma bipRun_maximal {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (hcol : IsBipartiteColoring G col) (Δ : ℕ)
    (hdeg : ∀ u : Fin n, col u = false → vdeg G u ≤ Δ) :
    IsMaximalFracMatching G (bipRun G col Δ) := by
  refine ⟨bipRun_isFracMatching G col hcol Δ, ?_⟩
  have hblack : ∀ u v : Fin n, G.Adj u v → col u = false →
      load (bipRun G col Δ) u = 1 ∨ load (bipRun G col Δ) v = 1 := by
    intro u v huv hu
    have hv : col v = true := by
      cases hcv : col v
      · exact absurd (hu.trans hcv.symm) (hcol u v huv)
      · rfl
    have hmem : v ∈ nbrList G u := (mem_nbrList_iff G u v).mpr huv
    obtain ⟨t, ht_lt, ht_eq⟩ := List.mem_iff_getElem.mp hmem
    have hport : (nbrList G u)[t]? = some v := by
      rw [List.getElem?_eq_getElem ht_lt, ht_eq]
    have ht_le : t + 1 ≤ Δ := by
      have hlen : (nbrList G u).length = vdeg G u := length_nbrList G u
      have hd : vdeg G u ≤ Δ := hdeg u hu
      omega
    have hsat := bipStep_saturates_port G col hcol t (bipRun G col t)
      (bipRun_isFracMatching G col hcol t) u v hu hv hport
    have hcap := (bipRun_isFracMatching G col hcol Δ).2.2.2
    rcases hsat with hsu | hsv
    · left
      have hm := bipRun_load_mono G col hcol ht_le u
      have hcu := hcap u
      simp only [bipRun] at hm
      linarith
    · right
      have hm := bipRun_load_mono G col hcol ht_le v
      have hcv' := hcap v
      simp only [bipRun] at hm
      linarith
  intro u v huv
  cases hcu : col u
  · exact hblack u v huv hcu
  · have hcv : col v = false := by
      cases h : col v
      · rfl
      · exact absurd (hcu.trans h.symm) (hcol u v huv)
    rcases hblack v u huv.symm hcv with h1 | h2
    · exact Or.inr h1
    · exact Or.inl h2

/-! ### Section 3: Exact `2t`-Hop LOCALity Theorem -/

lemma agree0_col {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {w : Fin n} (h : AgreeUpTo G₁ G₂ col₁ col₂ 0 w) : col₁ w = col₂ w := by
  rw [AgreeUpTo] at h
  exact h.1

lemma agree0_adj {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {w z : Fin n} (h : AgreeUpTo G₁ G₂ col₁ col₂ 0 w) : G₁.Adj w z ↔ G₂.Adj w z := by
  rw [AgreeUpTo] at h
  exact h.2 z

lemma agree_succ_zero {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {k : ℕ} {w : Fin n} (h : AgreeUpTo G₁ G₂ col₁ col₂ (k + 1) w) :
    AgreeUpTo G₁ G₂ col₁ col₂ 0 w := by
  rw [AgreeUpTo] at h
  exact h.1

lemma agree_succ_nbr {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {k : ℕ} {w z : Fin n} (h : AgreeUpTo G₁ G₂ col₁ col₂ (k + 1) w) (hz : G₁.Adj w z) :
    AgreeUpTo G₁ G₂ col₁ col₂ k z := by
  rw [AgreeUpTo] at h
  exact h.2 z hz

lemma agreeUpTo_mono {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {w : Fin n}
    (h : AgreeUpTo G₁ G₂ col₁ col₂ k₂ w) :
    AgreeUpTo G₁ G₂ col₁ col₂ k₁ w := by
  induction k₁ generalizing k₂ w with
  | zero =>
      cases k₂ with
      | zero => exact h
      | succ m => exact agree_succ_zero h
  | succ m ih =>
      cases k₂ with
      | zero => omega
      | succ k =>
          rw [AgreeUpTo]
          exact ⟨agree_succ_zero h,
            fun z hz => ih (Nat.le_of_succ_le_succ hle) (agree_succ_nbr h hz)⟩

lemma nbrList_eq_of_agree0 {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {u : Fin n} (h : AgreeUpTo G₁ G₂ col₁ col₂ 0 u) :
    nbrList G₁ u = nbrList G₂ u := by
  classical
  unfold nbrList
  congr 1
  ext z
  simp [agree0_adj h]

lemma load_eq_of_nbr_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin n)} {col₁ col₂ : Fin n → Bool}
    {x₁ x₂ : Fin n → Fin n → ℝ}
    (hx₁ : IsFracMatching G₁ x₁) (hx₂ : IsFracMatching G₂ x₂)
    {u : Fin n} (h0 : AgreeUpTo G₁ G₂ col₁ col₂ 0 u)
    (hnbr : ∀ z : Fin n, G₁.Adj u z → x₁ u z = x₂ u z) :
    load x₁ u = load x₂ u := by
  unfold load
  refine Finset.sum_congr rfl (fun z _ => ?_)
  by_cases hadj : G₁.Adj u z
  · exact hnbr z hadj
  · have hadj2 : ¬ G₂.Adj u z := fun h2 => hadj ((agree0_adj h0).mpr h2)
    rw [hx₁.2.2.1 u z hadj, hx₂.2.2.1 u z hadj2]

lemma bipRun_local {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (col₁ col₂ : Fin n → Bool)
    (hcol₁ : IsBipartiteColoring G₁ col₁) (hcol₂ : IsBipartiteColoring G₂ col₂) :
    ∀ (t : ℕ) (u v : Fin n),
      AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) u →
      AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) v →
      bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v
  | 0, _, _, _, _ => rfl
  | t + 1, a, b, ha, hb => by
      have hx₁ := bipRun_isFracMatching G₁ col₁ hcol₁ t
      have hx₂ := bipRun_isFracMatching G₂ col₂ hcol₂ t
      have ha0 : AgreeUpTo G₁ G₂ col₁ col₂ 0 a := agreeUpTo_mono (Nat.zero_le _) ha
      have hb0 : AgreeUpTo G₁ G₂ col₁ col₂ 0 b := agreeUpTo_mono (Nat.zero_le _) hb
      have hprev_eq : ∀ p q : Fin n,
          AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) p →
          AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) q →
          bipRun G₁ col₁ t p q = bipRun G₂ col₂ t p q :=
        fun p q hp hq => bipRun_local G₁ G₂ col₁ col₂ hcol₁ hcol₂ t p q hp hq
      have hload_eq : ∀ w : Fin n,
          AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) w →
          load (bipRun G₁ col₁ t) w = load (bipRun G₂ col₂ t) w := by
        intro w hw
        have hw0 : AgreeUpTo G₁ G₂ col₁ col₂ 0 w := agreeUpTo_mono (Nat.zero_le _) hw
        have hw2t : AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) w := agreeUpTo_mono (by omega) hw
        exact load_eq_of_nbr_eq hx₁ hx₂ hw0 (fun z hz => hprev_eq w z hw2t (agree_succ_nbr hw hz))
      have hprop_eq : ∀ p q : Fin n,
          AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) p →
          bipProp G₁ col₁ (bipRun G₁ col₁ t) t p q =
            bipProp G₂ col₂ (bipRun G₂ col₂ t) t p q := by
        intro p q hp
        have hp0 : AgreeUpTo G₁ G₂ col₁ col₂ 0 p := agreeUpTo_mono (Nat.zero_le _) hp
        classical
        unfold bipProp
        rw [agree0_col hp0, nbrList_eq_of_agree0 hp0, hload_eq p hp]
      have hscale_eq : ∀ w : Fin n,
          AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 2) w →
          bipScale G₁ col₁ (bipRun G₁ col₁ t) t w =
            bipScale G₂ col₂ (bipRun G₂ col₂ t) t w := by
        intro w hw
        have hw0 : AgreeUpTo G₁ G₂ col₁ col₂ 0 w := agreeUpTo_mono (Nat.zero_le _) hw
        have hw1 : AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) w := agreeUpTo_mono (by omega) hw
        have hin : bipInProp G₁ col₁ (bipRun G₁ col₁ t) t w =
            bipInProp G₂ col₂ (bipRun G₂ col₂ t) t w := by
          unfold bipInProp
          refine Finset.sum_congr rfl (fun z _ => ?_)
          by_cases hadj : G₁.Adj w z
          · exact hprop_eq z w (agree_succ_nbr hw hadj)
          · have hadj1 : ¬ G₁.Adj z w := fun h => hadj h.symm
            have hadj2 : ¬ G₂.Adj z w := fun h => hadj ((agree0_adj hw0).mpr h.symm)
            rw [bipProp_eq_zero_of_not_adj G₁ col₁ _ t z w hadj1,
                bipProp_eq_zero_of_not_adj G₂ col₂ _ t z w hadj2]
        classical
        unfold bipScale
        rw [hin, hload_eq w hw1]
      have ha2 : AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 2) a := by
        have : 2 * (t + 1) = 2 * t + 2 := by ring
        rwa [← this]
      have hb2 : AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 2) b := by
        have : 2 * (t + 1) = 2 * t + 2 := by ring
        rwa [← this]
      have ha1 : AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) a := agreeUpTo_mono (by omega) ha2
      have hb1 : AgreeUpTo G₁ G₂ col₁ col₂ (2 * t + 1) b := agreeUpTo_mono (by omega) hb2
      have hab_prev : bipRun G₁ col₁ t a b = bipRun G₂ col₂ t a b :=
        hprev_eq a b (agreeUpTo_mono (by omega) ha2) (agreeUpTo_mono (by omega) hb2)
      simp only [bipRun, bipStep]
      rw [agree0_col ha0, agree0_col hb0, hab_prev, hscale_eq a ha2, hscale_eq b hb2,
          hprop_eq a b ha1, hprop_eq b a hb1]

/-! ### Section 4: `0`-Round Optimality on `Δ`-Regular Graphs -/

lemma uniformFrac_regular_optimal {n Δ : ℕ} (G : SimpleGraph (Fin n))
    (hΔ : 0 < Δ) (hreg : ∀ u : Fin n, vdeg G u = Δ) :
    IsMaximalFracMatching G (uniformFrac G Δ) ∧
    matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 ∧
    ∀ y : Fin n → Fin n → ℝ, IsFracMatching G y →
      matchingSize y ≤ matchingSize (uniformFrac G Δ) := by
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ
  have hload : ∀ u : Fin n, load (uniformFrac G Δ) u = 1 := by
    intro u
    classical
    unfold load uniformFrac
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = Δ := by
      simpa [vdeg] using hreg u
    rw [hcard]
    field_simp [ne_of_gt hΔpos]
  have hfm : IsFracMatching G (uniformFrac G Δ) := by
    refine ⟨?_, ?_, ?_, fun u => by rw [hload u]⟩
    · intro u v
      classical
      unfold uniformFrac
      split_ifs
      · positivity
      · exact le_rfl
    · intro u v
      classical
      unfold uniformFrac
      by_cases h : G.Adj u v
      · simp [h, h.symm]
      · have h' : ¬ G.Adj v u := fun h2 => h h2.symm
        simp [h, h']
    · intro u v h
      classical
      unfold uniformFrac
      simp [h]
  have hmax : IsMaximalFracMatching G (uniformFrac G Δ) :=
    ⟨hfm, fun u _ _ => Or.inl (hload u)⟩
  have hsize : matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 := by
    unfold matchingSize
    simp [hload]
  refine ⟨hmax, hsize, ?_⟩
  intro y hy
  rw [hsize]
  unfold matchingSize
  have hsum : ∑ u : Fin n, load y u ≤ (n : ℝ) := by
    calc ∑ u : Fin n, load y u
        ≤ ∑ _u : Fin n, (1 : ℝ) := Finset.sum_le_sum (fun u _ => hy.2.2.2 u)
      _ = (n : ℝ) := by simp
  linarith

/-! ### Section 5: Main Theorem Assembly -/

theorem main_proof :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ) (C : Finset (Fin n)),
      IsFracMatching G y → IsVertexCover G C → matchingSize y ≤ (C.card : ℝ)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n → Fin n → ℝ),
      IsMaximalFracMatching G x → IsFracMatching G y →
      matchingSize y ≤ 2 * matchingSize x) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
      IsBipartiteColoring G col →
      (∀ t : ℕ, IsFracMatching G (bipRun G col t)) ∧
      (∀ t : ℕ, ∀ u v : Fin n, bipRun G col t u v ≤ bipRun G col (t + 1) u v) ∧
      (∀ Δ : ℕ, (∀ u : Fin n, col u = false → vdeg G u ≤ Δ) →
        IsMaximalFracMatching G (bipRun G col Δ))) ∧
    (∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) (col₁ col₂ : Fin n → Bool),
      IsBipartiteColoring G₁ col₁ → IsBipartiteColoring G₂ col₂ →
      ∀ (t : ℕ) (u v : Fin n),
        AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) u →
        AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) v →
        bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v) ∧
    (∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)),
      0 < Δ → (∀ u : Fin n, vdeg G u = Δ) →
      IsMaximalFracMatching G (uniformFrac G Δ) ∧
      matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 ∧
      ∀ y : Fin n → Fin n → ℝ, IsFracMatching G y →
        matchingSize y ≤ matchingSize (uniformFrac G Δ)) :=
  ⟨fun _ G y C hy hC => weak_duality_vertexCover G y C hy hC,
   fun _ G x y hx hy => maximal_two_approx G x y hx hy,
   fun _ G col hcol => ⟨bipRun_isFracMatching G col hcol,
     bipRun_mono_step G col hcol,
     fun Δ hdeg => bipRun_maximal G col hcol Δ hdeg⟩,
   fun _ G₁ G₂ col₁ col₂ h1 h2 => bipRun_local G₁ G₂ col₁ col₂ h1 h2,
   fun _ _ G hΔ hreg => uniformFrac_regular_optimal G hΔ hreg⟩

end OMA.S_e_frac_matching_local

theorem OMA.solution :
    type_of% @OMA.S_e_frac_matching_local.main :=
  OMA.S_e_frac_matching_local.main_proof
