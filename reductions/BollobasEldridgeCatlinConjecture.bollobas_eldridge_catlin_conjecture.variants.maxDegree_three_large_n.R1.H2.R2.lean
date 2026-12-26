import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Four-pillar reduction of Csaba-Shokoufandeh-Szemeredi (2003) for subcubic graph embedding:
- H1: Hajnal-Szemeredi equitable 4-coloring for graphs of maximum degree at most 3.
- H2: Degree-form Szemeredi regularity and non-extremal cluster-graph extraction on Fin n.
- H3: Extremal stability embedding when the host has an almost-independent quarter-sized set.
- H4: Cluster-graph super-regularization and blow-up embedding from the reduced cluster graph.

In this file we also discharge the dense Sauer-Spencer host range, the exact equitable complete
4-partite Turan host case, and the uniform cluster-size supremum threshold connecting H2 and H4.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2

/-- Hajnal-Szemeredi theorem for subcubic graphs: every graph F on Fin n with maximum degree at
most 3 admits a proper equitable 4-coloring. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    F.maxDegree ≤ 3 →
    ∃ c : Fin n → Fin 4,
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) ∧
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1)

/-- Degree-form Szemeredi regularity cluster-graph extraction for non-extremal minimum-degree
3n/4 hosts: produces a bounded-size equipartition and reduced cluster graph R with a high-degree
cluster core U and cluster independence number strictly below (1/4 - ε/2) t. -/
def H2 : Prop :=
  ∀ (ε d δ η : ℝ) (l : ℕ),
    0 < ε → ε ≤ 1 / 8 → 0 < d → d ≤ ε / 16 → 0 < δ → δ ≤ 1 → 0 < η → 1 ≤ l →
    ∃ T : ℕ, l ≤ T ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
        (∀ S : Finset (Fin n),
          (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) →
          ε * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ)) →
        ∃ (t : ℕ) (parts : Fin t → Finset (Fin n)) (R : SimpleGraph (Fin t))
          (U : Finset (Fin t)),
          l ≤ t ∧ t ≤ T ∧
          Pairwise (fun i j => Disjoint (parts i) (parts j)) ∧
          (∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) ∧
          (∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1) ∧
          (∀ i j : Fin t, R.Adj i j →
            H.IsUniform η (parts i) (parts j) ∧ d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)) ∧
          (1 - δ) * (t : ℝ) ≤ (U.card : ℝ) ∧
          (∀ i ∈ U, ∃ N : Finset (Fin t),
            (∀ j ∈ N, R.Adj i j) ∧ (3 / 4 - d - δ) * (t : ℝ) ≤ (N.card : ℝ)) ∧
          (∀ I : Finset (Fin t),
            (∀ i ∈ I, ∀ j ∈ I, ¬ R.Adj i j) → (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ))

/-- Extremal stability case of Csaba-Shokoufandeh-Szemeredi (2003): for some ε in (0, 1/8] and all
sufficiently large n, every equitably 4-colored subcubic graph F embeds into every ε-extremal host
H with minimum degree at least (3n - 1)/4 outside the Sauer-Spencer and exact Turan cases. -/
def H3 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ v : Fin n, 6 * H.degree v + 6 ≤ 5 * n) →
      (¬ ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)) →
      (∃ S : Finset (Fin n),
        (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

/-- Cluster-graph blow-up embedding theorem of Csaba-Shokoufandeh-Szemeredi (2003): given ε in
(0, 1/8], there exist regularity/density parameters (d, δ, η, l) and part-size thresholds m₀ t
such that whenever H admits an η-uniform d-dense cluster graph R on t >= l equipartite parts of
size at least m₀ t with high-degree core U and independence number below (1/4 - ε/2) t, every
equitably 4-colored subcubic F embeds into H. -/
def H4 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε ≤ 1 / 8 →
    ∃ (d δ η : ℝ) (l : ℕ),
      0 < d ∧ d ≤ ε / 16 ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < η ∧ 1 ≤ l ∧
      ∃ m₀ : ℕ → ℕ,
        ∀ (n t : ℕ) (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
          (c : Fin n → Fin 4) (parts : Fin t → Finset (Fin n))
          (R : SimpleGraph (Fin t)) (U : Finset (Fin t)),
          l ≤ t → m₀ t ≤ n / t →
          F.maxDegree ≤ 3 →
          (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
          (∀ i j : Fin 4,
            (Finset.univ.filter fun v => c v = i).card ≤
            (Finset.univ.filter fun v => c v = j).card + 1) →
          (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
          Pairwise (fun i j => Disjoint (parts i) (parts j)) →
          (∀ x : Fin n, ∃ i : Fin t, x ∈ parts i) →
          (∀ i : Fin t, n / t ≤ (parts i).card ∧ (parts i).card ≤ n / t + 1) →
          (∀ i j : Fin t, R.Adj i j →
            H.IsUniform η (parts i) (parts j) ∧ d ≤ (H.edgeDensity (parts i) (parts j) : ℝ)) →
          (1 - δ) * (t : ℝ) ≤ (U.card : ℝ) →
          (∀ i ∈ U, ∃ N : Finset (Fin t),
            (∀ j ∈ N, R.Adj i j) ∧ (3 / 4 - d - δ) * (t : ℝ) ≤ (N.card : ℝ)) →
          (∀ I : Finset (Fin t),
            (∀ i ∈ I, ∀ j ∈ I, ¬ R.Adj i j) → (I.card : ℝ) < (1 / 4 - ε / 2) * (t : ℝ)) →
          ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

lemma deg_add_compl_deg {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] [DecidableRel Hᶜ.Adj] (v : Fin n) :
    H.degree v + Hᶜ.degree v + 1 = n := by
  have hcompl : Hᶜ.degree v = n - 1 - H.degree v := by
    simpa only [Fintype.card_fin] using SimpleGraph.degree_compl (G := H) (v := v)
  have hlt : H.degree v < n := by
    simpa only [Fintype.card_fin] using H.degree_lt_card_verts v
  omega

private lemma embed_dense_sauer_spencer {n : ℕ}
    (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (hFmax : F.maxDegree = 3)
    (hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    exact ⟨id, Function.injective_id, fun u => Fin.elim0 u⟩
  · have hHc_deg : ∀ v : Fin n, Hᶜ.degree v ≤ (n - 1) / 6 := by
      intro v
      have hsum := deg_add_compl_deg H v
      have hdv := hdense v
      omega
    have hHc_max : Hᶜ.maxDegree ≤ (n - 1) / 6 :=
      Hᶜ.maxDegree_le_of_forall_degree_le ((n - 1) / 6) hHc_deg
    have hss : 2 * F.maxDegree * Hᶜ.maxDegree < Fintype.card (Fin n) := by
      rw [hFmax, Fintype.card_fin]
      omega
    obtain ⟨σ, hσ⟩ :=
      OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1.sauer_spencer_from_scratch
        F Hᶜ hss
    refine ⟨σ, σ.injective, ?_⟩
    intro u v huv
    by_contra hnot
    have hne : σ u ≠ σ v := fun heq => F.ne_of_adj huv (σ.injective heq)
    exact hσ u v huv ((SimpleGraph.compl_adj _ _ _).mpr ⟨hne, hnot⟩)

private lemma equitable_four_part_counts {n : ℕ} (p : Fin n → Fin 4)
    (heq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => p v = i).card ≤
      (Finset.univ.filter fun v => p v = j).card + 1) :
    (∀ i : Fin 4,
      (Finset.univ.filter fun v => p v = i).card = n / 4 ∨
      (Finset.univ.filter fun v => p v = i).card = n / 4 + 1) ∧
    (Finset.univ.filter fun i : Fin 4 =>
      (Finset.univ.filter fun v => p v = i).card = n / 4 + 1).card = n % 4 := by
  let a : Fin 4 → ℕ := fun i => (Finset.univ.filter fun v => p v = i).card
  have hsum : ∑ i : Fin 4, a i = n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin 4))) (f := p) (fun _ _ => Finset.mem_univ _)
    simpa [a] using h.symm
  rw [Fin.sum_univ_four] at hsum
  have h01 := heq 0 1; have h02 := heq 0 2; have h03 := heq 0 3
  have h10 := heq 1 0; have h12 := heq 1 2; have h13 := heq 1 3
  have h20 := heq 2 0; have h21 := heq 2 1; have h23 := heq 2 3
  have h30 := heq 3 0; have h31 := heq 3 1; have h32 := heq 3 2
  change a 0 ≤ a 1 + 1 at h01; change a 0 ≤ a 2 + 1 at h02; change a 0 ≤ a 3 + 1 at h03
  change a 1 ≤ a 0 + 1 at h10; change a 1 ≤ a 2 + 1 at h12; change a 1 ≤ a 3 + 1 at h13
  change a 2 ≤ a 0 + 1 at h20; change a 2 ≤ a 1 + 1 at h21; change a 2 ≤ a 3 + 1 at h23
  change a 3 ≤ a 0 + 1 at h30; change a 3 ≤ a 1 + 1 at h31; change a 3 ≤ a 2 + 1 at h32
  have ha0 : a 0 = n / 4 ∨ a 0 = n / 4 + 1 := by omega
  have ha1 : a 1 = n / 4 ∨ a 1 = n / 4 + 1 := by omega
  have ha2 : a 2 = n / 4 ∨ a 2 = n / 4 + 1 := by omega
  have ha3 : a 3 = n / 4 ∨ a 3 = n / 4 + 1 := by omega
  constructor
  · intro i
    fin_cases i
    · exact ha0
    · exact ha1
    · exact ha2
    · exact ha3
  · have hcard : (Finset.univ.filter fun i : Fin 4 => a i = n / 4 + 1).card =
        ∑ i : Fin 4, if a i = n / 4 + 1 then 1 else 0 := by
      rw [Finset.card_filter]
    rw [hcard, Fin.sum_univ_four]
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
      rcases ha2 with h2 | h2 <;> rcases ha3 with h3 | h3 <;> simp [h0, h1, h2, h3] <;> omega

private lemma embed_equitable_four_partite {n : ℕ}
    (F H : SimpleGraph (Fin n))
    (c q : Fin n → Fin 4)
    (hc_adj : ∀ u v : Fin n, F.Adj u v → c u ≠ c v)
    (hc_eq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => c v = i).card ≤
      (Finset.univ.filter fun v => c v = j).card + 1)
    (hq_adj : ∀ u v : Fin n, q u ≠ q v → H.Adj u v)
    (hq_eq : ∀ i j : Fin 4,
      (Finset.univ.filter fun v => q v = i).card ≤
      (Finset.univ.filter fun v => q v = j).card + 1) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨hc_vals, hc_big⟩ := equitable_four_part_counts c hc_eq
  obtain ⟨hq_vals, hq_big⟩ := equitable_four_part_counts q hq_eq
  let Sc : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => (Finset.univ.filter fun v => c v = i).card = n / 4 + 1
  let Sq : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => (Finset.univ.filter fun v => q v = i).card = n / 4 + 1
  have hS_card : Sc.card = Sq.card := by rw [hc_big, hq_big]
  have eBig : {i : Fin 4 // i ∈ Sc} ≃ {i : Fin 4 // i ∈ Sq} :=
    Fintype.equivOfCardEq (by simp [hS_card])
  have eSmall : {i : Fin 4 // i ∉ Sc} ≃ {i : Fin 4 // i ∉ Sq} :=
    Fintype.equivOfCardEq (by
      have h1 := Fintype.card_congr (Equiv.sumCompl (· ∈ Sc))
      have h2 := Fintype.card_congr (Equiv.sumCompl (· ∈ Sq))
      have h3 := Fintype.card_congr eBig
      rw [Fintype.card_sum] at h1 h2
      omega)
  let π : Fin 4 ≃ Fin 4 :=
    (Equiv.sumCompl (· ∈ Sc)).symm.trans ((Equiv.sumCongr eBig eSmall).trans (Equiv.sumCompl (· ∈ Sq)))
  have hπ_card : ∀ i : Fin 4,
      (Finset.univ.filter fun v => c v = i).card =
      (Finset.univ.filter fun v => q v = π i).card := by
    intro i
    by_cases hi : i ∈ Sc
    · have hπi : π i ∈ Sq := by
        dsimp [π]
        simp [Equiv.sumCompl_symm_apply_of_pos hi]
      have h1 : (Finset.univ.filter fun v => c v = i).card = n / 4 + 1 :=
        (Finset.mem_filter.mp hi).2
      have h2 : (Finset.univ.filter fun v => q v = π i).card = n / 4 + 1 :=
        (Finset.mem_filter.mp hπi).2
      rw [h1, h2]
    · have hπi : π i ∉ Sq := by
        dsimp [π]
        simp only [Equiv.sumCompl_symm_apply_of_neg hi,
          Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
        exact (eSmall ⟨i, hi⟩).2
      have h1 : (Finset.univ.filter fun v => c v = i).card = n / 4 := by
        rcases hc_vals i with h | h
        · exact h
        · exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      have h2 : (Finset.univ.filter fun v => q v = π i).card = n / 4 := by
        rcases hq_vals (π i) with h | h
        · exact h
        · exact False.elim (hπi (Finset.mem_filter.mpr ⟨Finset.mem_univ (π i), h⟩))
      rw [h1, h2]
  have he : ∀ i : Fin 4, Nonempty ({v : Fin n // c v = i} ≃ {w : Fin n // q w = π i}) := by
    intro i
    refine ⟨Fintype.equivOfCardEq ?_⟩
    simpa [Fintype.card_subtype] using hπ_card i
  let ef : ∀ i : Fin 4, {v : Fin n // c v = i} ≃ {w : Fin n // q w = π i} :=
    fun i => Classical.choice (he i)
  let f : Fin n → Fin n := fun v => (ef (c v) ⟨v, rfl⟩).1
  have hqf : ∀ v : Fin n, q (f v) = π (c v) := fun v => (ef (c v) ⟨v, rfl⟩).2
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    have hcu : c u = c v := by
      apply π.injective
      rw [← hqf u, ← hqf v, huv]
    have heq_f : ∀ {i j : Fin 4} (h : i = j) (x : Fin n) (hx : c x = i),
        (ef j ⟨x, hx.trans h⟩).1 = (ef i ⟨x, hx⟩).1 := by
      rintro i _ rfl x hx
      rfl
    have hsub : (⟨u, hcu⟩ : {x : Fin n // c x = c v}) = ⟨v, rfl⟩ := by
      apply (ef (c v)).injective
      apply Subtype.ext
      have : (ef (c v) ⟨u, hcu⟩).1 = f u := heq_f hcu u rfl
      rw [this, huv]
    exact congrArg Subtype.val hsub
  · intro u v huv
    apply hq_adj
    rw [hqf u, hqf v]
    exact fun heq => hc_adj u v huv (π.injective heq)

private lemma uniform_part_size_threshold {l T n : ℕ} (m₀ : ℕ → ℕ)
    (hl : 1 ≤ l) (hTM : T * ((Finset.Icc l T).sup m₀) ≤ n)
    {t : ℕ} (hlt : l ≤ t) (htT : t ≤ T) :
    m₀ t ≤ n / t := by
  have ht_pos : 0 < t := by omega
  have ht_mem : t ∈ Finset.Icc l T := Finset.mem_Icc.mpr ⟨hlt, htT⟩
  have hm_le : m₀ t ≤ (Finset.Icc l T).sup m₀ := Finset.le_sup (f := m₀) ht_mem
  have hmul : t * m₀ t ≤ T * ((Finset.Icc l T).sup m₀) := Nat.mul_le_mul htT hm_le
  have hmul_n : t * m₀ t ≤ t * (n / t) + n % t := by
    rw [Nat.div_add_mod]
    exact hmul.trans hTM
  have hrem : n % t < t := Nat.mod_lt n ht_pos
  by_contra hnot
  have hge : n / t + 1 ≤ m₀ t := by omega
  have hmul2 : t * (n / t + 1) ≤ t * m₀ t := Nat.mul_le_mul_left t hge
  have hdistrib : t * (n / t + 1) = t * (n / t) + t := by ring
  omega

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨ε, hε_pos, hε_le, n_ext, hn_ext⟩ := h3
  obtain ⟨d, δ, η, l, hd_pos, hd_le, hδ_pos, hδ_le, hη_pos, hl_ge, m₀, hm₀⟩ := h4 ε hε_pos hε_le
  obtain ⟨T, _hlT, n_reg, hn_reg⟩ :=
    h2 ε d δ η l hε_pos hε_le hd_pos hd_le hδ_pos hδ_le hη_pos hl_ge
  let M : ℕ := (Finset.Icc l T).sup m₀
  refine ⟨max n_ext (max n_reg (T * M)), ?_⟩
  intro n hn F H _ _ hFmax hHdeg
  have hn_ge_ext : n_ext ≤ n := le_trans (le_max_left _ _) hn
  have hn_rest : max n_reg (T * M) ≤ n := le_trans (le_max_right _ _) hn
  have hn_ge_reg : n_reg ≤ n := le_trans (le_max_left _ _) hn_rest
  have hn_ge_TM : T * M ≤ n := le_trans (le_max_right _ _) hn_rest
  have hF_le : F.maxDegree ≤ 3 := hFmax.le
  obtain ⟨c, hc_adj, hc_eq⟩ := h1 n F hF_le
  by_cases hdense : ∀ v : Fin n, 5 * n < 6 * H.degree v + 6
  · exact embed_dense_sauer_spencer F H hFmax hdense
  · push_neg at hdense
    by_cases hturan : ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)
    · obtain ⟨q, hq_adj, hq_eq⟩ := hturan
      exact embed_equitable_four_partite F H c q hc_adj hc_eq hq_adj hq_eq
    · by_cases hext : ∃ S : Finset (Fin n),
          (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
          (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2
      · exact hn_ext n hn_ge_ext F H c hF_le hc_adj hc_eq hHdeg hdense hturan hext
      · push_neg at hext
        obtain ⟨t, parts, R, U, hlt, htT, hdisj, hcov, hcard_parts, hR_adj, hU_card, hU_deg, hR_ind⟩ :=
          hn_reg n hn_ge_reg H hHdeg hext
        have hm_div : m₀ t ≤ n / t :=
          uniform_part_size_threshold m₀ hl_ge hn_ge_TM hlt htT
        exact hm₀ n t F H c parts R U hlt hm_div hF_le hc_adj hc_eq hHdeg
          hdisj hcov hcard_parts hR_adj hU_card hU_deg hR_ind

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2
