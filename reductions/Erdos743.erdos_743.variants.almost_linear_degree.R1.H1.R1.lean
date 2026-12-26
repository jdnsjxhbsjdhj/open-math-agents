import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1

-- Reduction Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1 of step Erdos743.erdos_743.variants.almost_linear_degree.R1.H1
-- Credit: @bigdegenenergy

/-!
Split the complete-host almost-linear-degree tree-packing hypothesis `R1.H1` along the
Allen-Boettcher-Clemens-Hladky-Piguet-Taraz dichotomy (arXiv:2106.11720):
1. Pad any family `S` of distinct tree sizes in `[1, n]` to the full interval `Icc 2 n`
   using path graphs (proved in `main`, with order-1 trees handled trivially).
2. `H3` establishes the structural dichotomy on `Icc 2 n`: either many medium trees each
   have many leaves, or many medium trees each contain many vertex-disjoint 12-vertex bare
   paths alongside a disjoint parity reservoir of trees with two non-adjacent leaves.
3. `H1` is the uniform leaf-rich packing theorem (ABCHPT Theorem 5).
4. `H2` is the bare-path packing theorem with parity reservoir (ABCHPT Theorem 10).
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1

open Filter Finset SimpleGraph Erdos743
open scoped Classical

/-- Uniform leaf-rich packing: full-interval trees of almost linear maximum degree pack
into `K_n` when `n / 1000` medium-sized trees each have at least `n / 1000` leaves. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),
      (∀ k ∈ Set.Icc 2 n,
        (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
      J ⊆ Finset.Icc ((n + 3) / 4) (n / 2) →
      J.card = n / 1000 →
      (∀ k ∈ J, n / 1000 ≤ (Finset.univ.filter (fun x : Fin k => (T k).degree x = 1)).card) →
        Erdos743.IsPacking n (Set.Icc 2 n) T

/-- Bare-path packing with parity reservoir: full-interval trees of almost linear maximum
degree pack into `K_n` when `n / 1000` medium-sized trees each contain `n / 1000`
vertex-disjoint 12-vertex bare paths and a disjoint reservoir `K` supplies trees with
two non-adjacent leaves. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J K : Finset ℕ),
      (∀ k ∈ Set.Icc 2 n,
        (T k).IsTree ∧ ((T k).maxDegree : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ)) →
      J ⊆ Finset.Icc ((n + 3) / 4) (n / 2) →
      J.card = n / 1000 →
      (∀ k ∈ J, ∃ f : Fin (n / 1000) × Fin 12 → Fin k,
        Function.Injective f ∧
        (∀ i (j : Fin 11), (T k).Adj (f (i, j.castSucc)) (f (i, j.succ))) ∧
        (∀ i j, (T k).degree (f (i, j)) = 2)) →
      K ⊆ Finset.Icc 3 (3 * n / 4) →
      Disjoint J K →
      4 * n ≤ 3 * (2 * K.card) →
      (∀ k ∈ K, ∃ x y : Fin k,
        x ≠ y ∧ (T k).degree x = 1 ∧ (T k).degree y = 1 ∧ ¬ (T k).Adj x y) →
        Erdos743.IsPacking n (Set.Icc 2 n) T

/-- Structural dichotomy for full-interval tree families: for `n ≥ 1000`, either `n / 1000`
medium-sized trees each have at least `n / 1000` leaves, or `n / 1000` medium-sized trees
each contain `n / 1000` vertex-disjoint 12-vertex bare paths with a disjoint parity
reservoir `K`. -/
def H3 : Prop :=
  ∀ (n : ℕ), 1000 ≤ n →
    ∀ (T : (k : ℕ) → SimpleGraph (Fin k)),
      (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →
      (∃ J : Finset ℕ,
        J ⊆ Finset.Icc ((n + 3) / 4) (n / 2) ∧
        J.card = n / 1000 ∧
        ∀ k ∈ J, n / 1000 ≤ (Finset.univ.filter (fun x : Fin k => (T k).degree x = 1)).card) ∨
      (∃ J K : Finset ℕ,
        J ⊆ Finset.Icc ((n + 3) / 4) (n / 2) ∧
        J.card = n / 1000 ∧
        (∀ k ∈ J, ∃ f : Fin (n / 1000) × Fin 12 → Fin k,
          Function.Injective f ∧
          (∀ i (j : Fin 11), (T k).Adj (f (i, j.castSucc)) (f (i, j.succ))) ∧
          (∀ i j, (T k).degree (f (i, j)) = 2)) ∧
        K ⊆ Finset.Icc 3 (3 * n / 4) ∧
        Disjoint J K ∧
        4 * n ≤ 3 * (2 * K.card) ∧
        ∀ k ∈ K, ∃ x y : Fin k,
          x ≠ y ∧ (T k).degree x = 1 ∧ (T k).degree y = 1 ∧ ¬ (T k).Adj x y)

section Helpers

private lemma pathGraph_isTree {k : ℕ} (hk : 1 ≤ k) : (pathGraph k).IsTree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hconn : (pathGraph (m + 1)).Connected := pathGraph_connected m
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hge := hconn.card_vert_le_card_edgeSet_add_one
  have hsub : (pathGraph (m + 1)).edgeFinset ⊆
      Finset.univ.image (fun i : Fin m => s(i.castSucc, i.succ)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, pathGraph_adj] at he
      rcases he with h | h
      · refine Finset.mem_image.mpr ⟨⟨u.val, by omega⟩, Finset.mem_univ _, ?_⟩
        have hu : (⟨u.val, by omega⟩ : Fin m).castSucc = u := Fin.ext rfl
        have hv : (⟨u.val, by omega⟩ : Fin m).succ = v := Fin.ext (by simp [h])
        rw [hu, hv]
      · refine Finset.mem_image.mpr ⟨⟨v.val, by omega⟩, Finset.mem_univ _, ?_⟩
        have hv : (⟨v.val, by omega⟩ : Fin m).castSucc = v := Fin.ext rfl
        have hu : (⟨v.val, by omega⟩ : Fin m).succ = u := Fin.ext (by simp [h])
        rw [hv, hu, Sym2.eq_swap]
  have hle : (pathGraph (m + 1)).edgeFinset.card ≤ m := by
    calc
      (pathGraph (m + 1)).edgeFinset.card
          ≤ (Finset.univ.image (fun i : Fin m => s(i.castSucc, i.succ))).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
  have hcard_e : Nat.card (pathGraph (m + 1)).edgeSet = (pathGraph (m + 1)).edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  have hcard_v : Nat.card (Fin (m + 1)) = m + 1 := by simp
  change Nat.card (Fin (m + 1)) ≤ Nat.card (pathGraph (m + 1)).edgeSet + 1 at hge
  rw [hcard_e, hcard_v] at hge ⊢
  omega

private lemma pathGraph_maxDegree_le_two (k : ℕ) : (pathGraph k).maxDegree ≤ 2 := by
  refine (pathGraph k).maxDegree_le_of_forall_degree_le 2 (fun u => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let A := Finset.univ.filter (fun v : Fin k => v.val = u.val + 1)
  let B := Finset.univ.filter (fun v : Fin k => v.val + 1 = u.val)
  have hsub : (pathGraph k).neighborFinset u ⊆ A ∪ B := by
    intro v hv
    simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj] at hv
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hA : A.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega))
  have hB : B.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb => by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Fin.ext (by omega))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le A B).trans (by omega))

private lemma two_le_mul_div_log_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
  refine Filter.eventually_atTop.2 ⟨max 2 (Nat.ceil ((4 / c) ^ 2) + 1), ?_⟩
  intro n hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hn)
  have hceil : (4 / c) ^ 2 ≤ (n : ℝ) := by
    have h1 : Nat.ceil ((4 / c) ^ 2) ≤ n := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hn)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hlog_sqrt : Real.log (Real.sqrt (n : ℝ)) = Real.log (n : ℝ) / 2 :=
    Real.log_sqrt (by linarith)
  have hlog_le : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  have h4c_pos : 0 < 4 / c := div_pos (by norm_num) hc
  have h4c_le : 4 / c ≤ Real.sqrt (n : ℝ) := by
    nlinarith
  have h4_le : 4 ≤ c * Real.sqrt (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left h4c_le (le_of_lt hc)
    have hcancel : c * (4 / c) = 4 := mul_div_cancel₀ 4 (ne_of_gt hc)
    linarith
  have hbound : 2 * Real.log (n : ℝ) ≤ c * (n : ℝ) := by
    nlinarith
  exact (le_div_iff₀ hlog_pos).2 hbound

private lemma packing_of_padded_Icc_two {n : ℕ} (hn : 1 ≤ n)
    (S : Finset ℕ) (T : (k : ℕ) → SimpleGraph (Fin k))
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ n)
    (hpack : Erdos743.IsPacking n (Set.Icc 2 n) (fun k => if k ∈ S then T k else pathGraph k)) :
    Erdos743.IsPacking n (S : Set ℕ) T := by
  let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k => if k ∈ S then T k else pathGraph k
  obtain ⟨f', hinj', hdisj'⟩ := hpack
  let f : (k : (S : Set ℕ)) → Fin k → Fin n := fun k =>
    if h2 : 2 ≤ (k : ℕ) then
      f' ⟨(k : ℕ), ⟨h2, (hS k.1 k.2).2⟩⟩
    else
      fun _ => ⟨0, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro k
    by_cases h2 : 2 ≤ (k : ℕ)
    · simp only [f, dif_pos h2]
      exact hinj' ⟨(k : ℕ), ⟨h2, (hS k.1 k.2).2⟩⟩
    · have hk1 : (k : ℕ) = 1 := by
        have := (hS k.1 k.2).1
        omega
      intro x y _
      exact Fin.ext (by omega)
  · intro k l hkl
    by_cases h2k : 2 ≤ (k : ℕ)
    · have h2l : 2 ≤ (l : ℕ) := by omega
      have hTk : T' k.1 = T k.1 := if_pos k.2
      have hTl : T' l.1 = T l.1 := if_pos l.2
      have hfk : f k = f' ⟨k.1, ⟨h2k, (hS k.1 k.2).2⟩⟩ := dif_pos h2k
      have hfl : f l = f' ⟨l.1, ⟨h2l, (hS l.1 l.2).2⟩⟩ := dif_pos h2l
      rw [hfk, hfl, ← hTk, ← hTl]
      exact hdisj' ⟨k.1, ⟨h2k, (hS k.1 k.2).2⟩⟩ ⟨l.1, ⟨h2l, (hS l.1 l.2).2⟩⟩ hkl
    · have hk1 : (k : ℕ) = 1 := by
        have := (hS k.1 k.2).1
        omega
      have hempty : ((T k.1).map (f k)).edgeSet = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.map_adj'] at he
          obtain ⟨_, x, y, hxy, _, _⟩ := he
          have hne := (T k.1).ne_of_adj hxy
          have hxeq : x = y := Fin.ext (by omega)
          exact hne hxeq
      rw [hempty]
      exact Set.empty_disjoint _

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1.H1 := by
  rintro ⟨c₁, hc₁, hleaf⟩ ⟨c₂, hc₂, hbare⟩ hdich
  let c := min c₁ c₂
  have hc : 0 < c := lt_min hc₁ hc₂
  refine ⟨c, hc, ?_⟩
  filter_upwards [hleaf, hbare, two_le_mul_div_log_eventually hc, eventually_ge_atTop 1000]
    with n h₁ h₂ htwo hn
  intro S T hS_tree hS_deg _ _
  let T' : (k : ℕ) → SimpleGraph (Fin k) := fun k => if k ∈ S then T k else pathGraph k
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hT'_tree : ∀ k ∈ Set.Icc 2 n, (T' k).IsTree := by
    intro k hk
    dsimp only [T']
    split_ifs with hmem
    · exact (hS_tree k hmem).2.2
    · exact pathGraph_isTree (le_trans (by decide : 1 ≤ 2) hk.1)
  have hT'_deg : ∀ (d : ℝ), c ≤ d → ∀ k ∈ Set.Icc 2 n,
      (T' k).IsTree ∧ ((T' k).maxDegree : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) := by
    intro d hd k hk
    refine ⟨hT'_tree k hk, ?_⟩
    have hmon : c * (n : ℝ) / Real.log (n : ℝ) ≤ d * (n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)) hlog_nonneg
    dsimp only [T']
    split_ifs with hmem
    · exact (hS_deg k hmem).trans hmon
    · have hdeg2 : ((pathGraph k).maxDegree : ℝ) ≤ (2 : ℝ) := by
        exact_mod_cast pathGraph_maxDegree_le_two k
      exact hdeg2.trans (htwo.trans hmon)
  apply packing_of_padded_Icc_two (by omega) S T (fun k hk => ⟨(hS_tree k hk).1, (hS_tree k hk).2.1⟩)
  rcases hdich n hn T' hT'_tree with ⟨J, hJM, hJcard, hJleaves⟩ |
      ⟨J, K, hJM, hJcard, hJpaths, hKS, hdisj, hKcard, hKleaves⟩
  · exact h₁ T' J (hT'_deg c₁ (min_le_left _ _)) hJM hJcard hJleaves
  · exact h₂ T' J K (hT'_deg c₂ (min_le_right _ _)) hJM hJcard hJpaths hKS hdisj hKcard hKleaves

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1
