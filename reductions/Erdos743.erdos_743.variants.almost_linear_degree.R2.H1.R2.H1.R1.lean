import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `R2.H1.R2.H1` (stripped core packing into `K_n`) into:
1. `H1`: Deterministic rooted parent-ordering of every finite tree `G` on a
   nonempty vertex set `V`, giving a bijection `σ : Fin (Fintype.card V) ≃ V`
   and parent array `pr` with `(pr i).val < i.val` for all `i > 0`.
2. `H2`: Uniform `(p, δ)`-quasirandom packing of a family of parent-ordered
   weighted trees `(m_k, pr_k, wt_k)` into `K_n`, stripping away all tree
   induce/parent/card boilerplate and all asymmetric tolerance constants.
-/

namespace OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2_H1_R1

open Filter Finset SimpleGraph Real
open scoped Classical

/-- Every finite tree admits a rooted parent ordering `σ : Fin |V| ≃ V`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsTree →
    ∃ (σ : Fin (Fintype.card V) ≃ V) (pr : Fin (Fintype.card V) → Fin (Fintype.card V)),
      (∀ i : Fin (Fintype.card V), 0 < i.val → (pr i).val < i.val) ∧
      ∀ a b : Fin (Fintype.card V),
        G.Adj (σ a) (σ b) ↔ (0 < a.val ∧ pr a = b) ∨ (0 < b.val ∧ pr b = a)

/-- Uniform `(p, δ)`-quasirandom packing of parent-ordered weighted trees into `K_n`. -/
def H2 : Prop :=
  ∀ p δ μ : ℝ, 0 < p → p < 1 → 0 < δ → 0 < μ → μ ≤ 1 →
  ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∀ (I : Type) [Fintype I] [DecidableEq I]
    (m : I → ℕ) (pr : (k : I) → Fin (m k) → Fin (m k)) (wt : (k : I) → Fin (m k) → ℕ),
    Fintype.card I ≤ n → (∀ k, 1 ≤ m k ∧ m k ≤ n) →
    (∀ k (i : Fin (m k)), 0 < i.val → (pr k i).val < i.val) →
    (∀ k (i : Fin (m k)), (((univ.filter fun j => 0 < j.val ∧ pr k j = i).card +
      if 0 < i.val then 1 else 0 : ℕ) : ℝ) ≤ c * n / Real.log n) →
    (∀ k (i : Fin (m k)), (wt k i : ℝ) ≤ c * n / Real.log n) →
    (∀ k, (∑ i, (wt k i : ℝ)) ≤ p * n / μ) →
    (∀ k, 0 < ∑ i, wt k i → m k ≤ n / 2) →
    (∑ k, (m k - 1)) + (∑ k, ∑ i, wt k i) = n.choose 2 →
    (∑ k, ∑ i, wt k i) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊ →
    ∃ (φ : (k : I) → Fin (m k) ↪ Fin n) (H : SimpleGraph (Fin n)),
      let G k := SimpleGraph.fromRel fun u v => ∃ i : Fin (m k), 0 < i.val ∧ φ k i = u ∧ φ k (pr k i) = v
      let N u := H.neighborFinset u
      let w u k := ∑ i, if φ k i = u then wt k i else 0
      let U k := (univ : Finset (Fin n)) \ univ.image (φ k)
      let α k : ℝ := ((U k).card : ℝ) / n
      H = (⨆ k, G k)ᶜ ∧
      (∀ k l, k ≠ l → Disjoint (G k).edgeSet (G l).edgeSet) ∧
      (∀ u, |(H.degree u : ℝ) - p * n| ≤ δ * n) ∧
      (∀ u, |((∑ k, w u k : ℕ) : ℝ) - p * n / 2| ≤ δ * n) ∧
      (∀ x y, x ≠ y → |((N x ∩ N y).card : ℝ) - p ^ 2 * n| ≤ δ * n) ∧
      (∀ u k, 0 < ∑ i, wt k i → |((N u ∩ U k).card : ℝ) - α k * p * n| ≤ δ * n) ∧
      (∀ u k l, k ≠ l → 0 < ∑ i, wt k i → 0 < ∑ i, wt l i →
        |((N u ∩ (U k ∩ U l)).card : ℝ) - α k * α l * p * n| ≤ δ * n) ∧
      (∀ u, ∀ y ∈ N u, |(∑ k, if y ∈ U k then (w u k : ℝ) / α k else 0) - p * n / 2| ≤ δ * n) ∧
      (∀ k, ∀ y ∈ U k, (∑ u ∈ N y, (w u k : ℝ)) ≤ 10 * p ^ 2 * n / μ)

section Helpers

private lemma map_induce_eq_fromRel {n k : ℕ}
    (T : SimpleGraph (Fin k)) (C : Set (Fin k))
    (σ : Fin (Fintype.card C) ≃ C) (pr : Fin (Fintype.card C) → Fin (Fintype.card C))
    (hpr_adj : ∀ a b : Fin (Fintype.card C),
      (T.induce C).Adj (σ a) (σ b) ↔ (0 < a.val ∧ pr a = b) ∨ (0 < b.val ∧ pr b = a))
    (φ : Fin (Fintype.card C) ↪ Fin n) :
    ((T.induce C).map (σ.symm.toEmbedding.trans φ)) =
      SimpleGraph.fromRel (fun u v => ∃ i : Fin (Fintype.card C), 0 < i.val ∧ φ i = u ∧ φ (pr i) = v) := by
  ext u v
  rw [SimpleGraph.map_adj, SimpleGraph.fromRel_adj]
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, y, hxy, rfl, rfl⟩
    let a := σ.symm x
    let b := σ.symm y
    have hxy' : (T.induce C).Adj (σ a) (σ b) := by simpa [a, b] using hxy
    have hne : φ a ≠ φ b := fun h => (T.induce C).ne_of_adj hxy' (by rw [φ.injective h])
    refine ⟨hne, ?_⟩
    rcases (hpr_adj a b).mp hxy' with ⟨ha, h⟩ | ⟨hb, h⟩
    · exact Or.inl ⟨a, ha, rfl, congrArg φ h⟩
    · exact Or.inr ⟨b, hb, rfl, congrArg φ h⟩
  · rintro ⟨_, ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩⟩
    · refine ⟨σ i, σ (pr i), (hpr_adj i (pr i)).mpr (Or.inl ⟨hi, rfl⟩), ?_, ?_⟩ <;> simp
    · refine ⟨σ (pr i), σ i, (hpr_adj (pr i) i).mpr (Or.inr ⟨hi, rfl⟩), ?_, ?_⟩ <;> simp

private lemma parentTreeDeg_le_maxDegree {k : ℕ}
    (T : SimpleGraph (Fin k)) (C : Set (Fin k))
    (σ : Fin (Fintype.card C) ≃ C) (pr : Fin (Fintype.card C) → Fin (Fintype.card C))
    (hpr_lt : ∀ i : Fin (Fintype.card C), 0 < i.val → (pr i).val < i.val)
    (hpr_adj : ∀ a b : Fin (Fintype.card C),
      (T.induce C).Adj (σ a) (σ b) ↔ (0 < a.val ∧ pr a = b) ∨ (0 < b.val ∧ pr b = a))
    (i : Fin (Fintype.card C)) :
    (univ.filter fun j : Fin (Fintype.card C) => 0 < j.val ∧ pr j = i).card +
      (if 0 < i.val then 1 else 0) ≤ T.maxDegree := by
  let children := univ.filter fun j : Fin (Fintype.card C) => 0 < j.val ∧ pr j = i
  let S_nb : Finset (Fin (Fintype.card C)) :=
    if 0 < i.val then insert (pr i) children else children
  have hcard : children.card + (if 0 < i.val then 1 else 0) = S_nb.card := by
    dsimp only [S_nb, children]
    split_ifs with hi
    · have hnot : pr i ∉ children := by
        intro hm
        have h1 := (mem_filter.mp hm).2
        have hlt1 := hpr_lt i hi
        have hlt2 := hpr_lt (pr i) h1.1
        rw [h1.2] at hlt2
        omega
      rw [Finset.card_insert_of_notMem hnot]
    · omega
  have hsub : S_nb.image (fun j => (σ j).val) ⊆ T.neighborFinset (σ i).val := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    rw [SimpleGraph.mem_neighborFinset]
    change (T.induce C).Adj (σ i) (σ j)
    rw [hpr_adj]
    dsimp only [S_nb] at hj
    split_ifs at hj with hi
    · rcases Finset.mem_insert.mp hj with rfl | hch
      · exact Or.inl ⟨hi, rfl⟩
      · exact Or.inr (Finset.mem_filter.mp hch).2
    · exact Or.inr (Finset.mem_filter.mp hj).2
  have h1 : S_nb.card ≤ (T.neighborFinset (σ i).val).card := by
    calc S_nb.card = (S_nb.image (fun j => (σ j).val)).card :=
          (Finset.card_image_of_injective _ (fun a b h => σ.injective (Subtype.ext h))).symm
      _ ≤ (T.neighborFinset (σ i).val).card := Finset.card_le_card hsub
  change children.card + (if 0 < i.val then 1 else 0) ≤ T.maxDegree
  rw [hcard]
  exact h1.trans ((T.card_neighborFinset_eq_degree _).le.trans (T.degree_le_maxDegree _))

private lemma wt_le_maxDegree {k : ℕ}
    (T : SimpleGraph (Fin k)) (C : Set (Fin k))
    (par : {v : Fin k // v ∉ C} → C)
    (hpar : ∀ x, T.Adj x.val (par x).val)
    (y : C) :
    Nat.card {x : {v : Fin k // v ∉ C} // par x = y} ≤ T.maxDegree := by
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card {x : {v : Fin k // v ∉ C} // par x = y} ≤
      (T.neighborFinset y.val).card := by
    have hinj : Function.Injective
        (fun x : {x : {v : Fin k // v ∉ C} // par x = y} =>
          (⟨x.val.val, by
            rw [SimpleGraph.mem_neighborFinset]
            have hadj := hpar x.val
            rw [x.property] at hadj
            exact hadj.symm⟩ : T.neighborFinset y.val)) := by
      intro a b hab
      exact Subtype.ext (Subtype.ext (Subtype.mk.inj hab))
    exact (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_coe _)
  exact hcard.trans ((T.card_neighborFinset_eq_degree y.val).le.trans (T.degree_le_maxDegree y.val))

private lemma sum_wt_eq_omitted {k : ℕ}
    (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (σ : Fin (Fintype.card C) ≃ C) :
    (∑ i : Fin (Fintype.card C), Nat.card {x : {v : Fin k // v ∉ C} // par x = σ i}) =
      Nat.card {v : Fin k // v ∉ C} := by
  simp_rw [Nat.card_eq_fintype_card]
  have h1 : ∀ i : Fin (Fintype.card C),
      Fintype.card {x : {v : Fin k // v ∉ C} // par x = σ i} =
        ((univ : Finset {v : Fin k // v ∉ C}).filter fun x => σ.symm (par x) = i).card := by
    intro i
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, by simp [x.2]⟩
        invFun := fun x => ⟨x.1, by have h := x.2; exact (Equiv.symm_apply_eq σ).mp h⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  simp_rw [h1]
  have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset {v : Fin k // v ∉ C}))
    (t := (univ : Finset (Fin (Fintype.card C)))) (f := fun x => σ.symm (par x)) (fun _ _ => mem_univ _)
  rw [Finset.card_univ] at this
  exact this.symm

private lemma weight_pullback_eq {n k : ℕ}
    (C : Set (Fin k)) (par : {v : Fin k // v ∉ C} → C)
    (σ : Fin (Fintype.card C) ≃ C) (φ : Fin (Fintype.card C) ↪ Fin n) (u : Fin n) :
    (∑ i : Fin (Fintype.card C),
      if φ i = u then Nat.card {x : {v : Fin k // v ∉ C} // par x = σ i} else 0) =
      Nat.card {x : {v : Fin k // v ∉ C} // (σ.symm.toEmbedding.trans φ) (par x) = u} := by
  by_cases hex : ∃ i : Fin (Fintype.card C), φ i = u
  · obtain ⟨i₀, hi₀⟩ := hex
    have hsum : (∑ i : Fin (Fintype.card C),
        if φ i = u then Nat.card {x : {v : Fin k // v ∉ C} // par x = σ i} else 0) =
        Nat.card {x : {v : Fin k // v ∉ C} // par x = σ i₀} := by
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have : φ i ≠ u := fun h => hne (φ.injective (h.trans hi₀.symm))
        simp [this]
      · intro h; exact absurd (mem_univ i₀) h
    rw [hsum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, by simp [x.2, hi₀]⟩
        invFun := fun x => ⟨x.1, by
          have h := x.2
          simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply] at h
          have h2 : σ.symm (par x.1) = i₀ := φ.injective (h.trans hi₀.symm)
          exact (Equiv.symm_apply_eq σ).mp h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · have hsum : (∑ i : Fin (Fintype.card C),
        if φ i = u then Nat.card {x : {v : Fin k // v ∉ C} // par x = σ i} else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have : φ i ≠ u := fun h => hex ⟨i, h⟩
      simp [this]
    rw [hsum, Nat.card_eq_fintype_card]
    symm
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun x => hex ⟨σ.symm (par x.1), ?_⟩⟩
    simpa using x.2

private lemma image_trans_eq {n : ℕ} {α : Type*} [Fintype α]
    (σ : Fin (Fintype.card α) ≃ α) (φ : Fin (Fintype.card α) ↪ Fin n) :
    univ.image (σ.symm.toEmbedding.trans φ) = univ.image φ := by
  ext v
  simp only [mem_image, mem_univ, true_and, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨σ.symm x, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ i, by simp⟩

private lemma card_Icc_le_n (n : ℕ) : Fintype.card (Set.Icc 2 n) ≤ n := by
  have h1 : Fintype.card (Set.Icc 2 n) = (Finset.Icc 2 n).card := by
    have e : Set.Icc 2 n ≃ (Finset.Icc 2 n) :=
      { toFun := fun x => ⟨x.1, Finset.mem_Icc.mpr x.2⟩
        invFun := fun x => ⟨x.1, Finset.mem_Icc.mp x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  rw [h1, Nat.card_Icc]
  omega

private lemma core_size_plus_omitted {k : ℕ} (T : SimpleGraph (Fin k))
    (C : Set (Fin k)) (hCtree : (T.induce C).IsTree) :
    (Fintype.card C - 1) + Nat.card {v : Fin k // v ∉ C} = k - 1 := by
  have hpos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr hCtree.connected.nonempty
  have hle : Fintype.card C ≤ k := by
    simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun v : Fin k => v ∈ C)
  have hcompl := Fintype.card_subtype_compl (p := fun v : Fin k => v ∈ C)
  change Fintype.card {v : Fin k // v ∉ C} = Fintype.card (Fin k) - Fintype.card C at hcompl
  rw [Fintype.card_fin] at hcompl
  rw [Nat.card_eq_fintype_card]
  omega

private lemma delta_bounds {p μ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) :
    let δ : ℝ := p ^ 5 * μ ^ 2 / 30000
    δ + δ / 2 ≤ p ^ 5 * μ ^ 2 / 10000 ∧
    δ ≤ p ^ 2 / 2 ∧
    δ / 2 ≤ (p / 2) * (p / 2) ∧
    δ / 2 ≤ (p / 4) * ((1 / 2) * (1 / 2) * (p / 2)) ∧
    δ ≤ (p / 2) * (p / 2) := by
  intro δ
  have hp2 : p ^ 2 ≤ 1 := by nlinarith
  have hp3 : p ^ 3 ≤ 1 := by nlinarith [sq_nonneg p]
  have hp5 : p ^ 5 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith
  have hp5μ2 : p ^ 5 * μ ^ 2 ≤ p ^ 2 := by nlinarith [sq_nonneg μ]
  have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
  have hp5μ2_nn : 0 ≤ p ^ 5 * μ ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [δ] <;> linarith

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2.H1 := by
  intro treeOrder uniPack
  dsimp only [OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2.H1]
  let μ : ℝ := 1 / 10000000
  have hμ0 : 0 < μ := by norm_num [μ]
  have hμ1 : μ ≤ 1 := by norm_num [μ]
  intro q hq
  let p : ℝ := (min q ((1 : ℝ) / 1000000000000000)) / 2
  have hp0 : 0 < p := by
    dsimp only [p]
    have : 0 < min q ((1 : ℝ) / 1000000000000000) := lt_min hq (by norm_num)
    linarith
  have hp_hi : p < min q ((1 : ℝ) / 1000000000000000) := by
    dsimp only [p]
    have : 0 < min q ((1 : ℝ) / 1000000000000000) := lt_min hq (by norm_num)
    linarith
  have hp1 : p < 1 := lt_of_lt_of_le hp_hi ((min_le_right _ _).trans (by norm_num))
  let δ : ℝ := p ^ 5 * μ ^ 2 / 30000
  have hδ0 : 0 < δ := by positivity
  obtain ⟨c, hc0, hpack⟩ := uniPack p δ μ hp0 hp1 hδ0 hμ0 hμ1
  refine ⟨p, ⟨hp0, hp_hi⟩, c, hc0, ?_⟩
  filter_upwards [hpack, eventually_ge_atTop 4] with n hpackN hn4
  have hn_pos : 0 < n := by omega
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  intro T C par hT hpar hCtree hmass hsmall htot
  let S := Set.Icc 2 n
  have hord : ∀ k : S, ∃ (σ : Fin (Fintype.card (C k)) ≃ C k)
      (pr : Fin (Fintype.card (C k)) → Fin (Fintype.card (C k))),
      (∀ i, 0 < i.val → (pr i).val < i.val) ∧
      ∀ a b, ((T k).induce (C k)).Adj (σ a) (σ b) ↔
        (0 < a.val ∧ pr a = b) ∨ (0 < b.val ∧ pr b = a) := fun k =>
    treeOrder (C k) ((T k).induce (C k)) (hCtree k)
  choose σ pr hpr_lt hpr_adj using hord
  let mk (k : S) : ℕ := Fintype.card (C k)
  let wt (k : S) (i : Fin (mk k)) : ℕ :=
    Nat.card {x : {v : Fin k // v ∉ C k} // par k x = σ k i}
  have hsum_wt : ∀ k : S, (∑ i : Fin (mk k), wt k i) = Nat.card {v : Fin k // v ∉ C k} :=
    fun k => sum_wt_eq_omitted (C k) (par k) (σ k)
  have hmk_bounds : ∀ k : S, 1 ≤ mk k ∧ mk k ≤ n := by
    intro k
    have hpos : 0 < Fintype.card (C k) := Fintype.card_pos_iff.mpr (hCtree k).connected.nonempty
    have hle_k : Fintype.card (C k) ≤ (k : ℕ) := by
      simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun v : Fin k => v ∈ C k)
    have hk_le_n : (k : ℕ) ≤ n := k.2.2
    exact ⟨hpos, hle_k.trans hk_le_n⟩
  have hdeg_bound : ∀ k : S, ∀ i : Fin (mk k),
      (((univ.filter fun j : Fin (mk k) => 0 < j.val ∧ pr k j = i).card +
        if 0 < i.val then 1 else 0 : ℕ) : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    intro k i
    have h1 := parentTreeDeg_le_maxDegree (T k) (C k) (σ k) (pr k) (hpr_lt k) (hpr_adj k) i
    exact (by exact_mod_cast h1 : (((univ.filter fun j : Fin (mk k) => 0 < j.val ∧ pr k j = i).card +
      if 0 < i.val then 1 else 0 : ℕ) : ℝ) ≤ ((T k).maxDegree : ℝ)).trans (hT k k.2).2
  have hwt_bound : ∀ k : S, ∀ i : Fin (mk k),
      (wt k i : ℝ) ≤ c * (n : ℝ) / Real.log (n : ℝ) := by
    intro k i
    have h1 := wt_le_maxDegree (T k) (C k) (par k) (fun x => (hpar k x).1) (σ k i)
    exact (by exact_mod_cast h1 : (wt k i : ℝ) ≤ ((T k).maxDegree : ℝ)).trans (hT k k.2).2
  have hwt_mass : ∀ k : S, (∑ i : Fin (mk k), (wt k i : ℝ)) ≤ p * (n : ℝ) / μ := by
    intro k
    have heq : (∑ i : Fin (mk k), (wt k i : ℝ)) = (Nat.card {v : Fin k // v ∉ C k} : ℝ) := by
      exact_mod_cast hsum_wt k
    rw [heq]
    exact hmass k
  have hwt_small : ∀ k : S, 0 < ∑ i : Fin (mk k), wt k i → mk k ≤ n / 2 := by
    intro k hpos
    rw [hsum_wt k] at hpos
    have hk_le : (k : ℕ) ≤ n / 2 := hsmall k hpos
    have hle_k : Fintype.card (C k) ≤ (k : ℕ) := by
      simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun v : Fin k => v ∈ C k)
    exact hle_k.trans hk_le
  have htotal_edges : (∑ k : S, (mk k - 1)) + (∑ k : S, ∑ i : Fin (mk k), wt k i) = n.choose 2 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ k : S, (mk k - 1) + ∑ i : Fin (mk k), wt k i = (k : ℕ) - 1 := by
      intro k
      rw [hsum_wt k]
      exact core_size_plus_omitted (T k) (C k) (hCtree k)
    simp_rw [hterm]
    have hcoe : (∑ k : S, ((k : ℕ) - 1)) = ∑ k ∈ Finset.Icc 2 n, (k - 1) := by
      refine Finset.sum_bij (fun (k : S) _ => (k : ℕ)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_Icc.mpr k.2
      · intro a _ b _ h; exact Subtype.ext h
      · intro b hb; exact ⟨⟨b, Finset.mem_Icc.mp hb⟩, mem_univ _, rfl⟩
      · intro k _; rfl
    rw [hcoe, Erdos743.sum_Icc_two_sub_one n]
  have htotal_wt : (∑ k : S, ∑ i : Fin (mk k), wt k i) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊ := by
    simp_rw [hsum_wt]
    exact htot
  obtain ⟨φ, H, hH0, hdisj, hdegH, ha_bal, hcodeg, hU1, hU2, hUrow, hUin⟩ :=
    hpackN S mk pr wt (card_Icc_le_n n) hmk_bounds hpr_lt hdeg_bound hwt_bound hwt_mass
      hwt_small htotal_edges htotal_wt
  let f (k : S) : C k ↪ Fin n := (σ k).symm.toEmbedding.trans (φ k)
  let G0 (k : S) := SimpleGraph.fromRel
    (fun u v => ∃ i : Fin (mk k), 0 < i.val ∧ φ k i = u ∧ φ k (pr k i) = v)
  have hG_eq : ∀ k : S, ((T k).induce (C k)).map (f k) = G0 k :=
    fun k => map_induce_eq_fromRel (T k) (C k) (σ k) (pr k) (hpr_adj k) (φ k)
  have hHeq : H = (⨆ k : S, ((T k).induce (C k)).map (f k))ᶜ := by
    rw [hH0]
    congr 1
    exact iSup_congr fun k => (hG_eq k).symm
  have hw_eq : ∀ u (k : S),
      Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} =
        ∑ i : Fin (mk k), if φ k i = u then wt k i else 0 :=
    fun u k => (weight_pullback_eq (C k) (par k) (σ k) (φ k) u).symm
  have hU_eq : ∀ k : S, (univ : Finset (Fin n)) \ univ.image (f k) =
      (univ : Finset (Fin n)) \ univ.image (φ k) :=
    fun k => by rw [image_trans_eq (σ k) (φ k)]
  have hpos_wt : ∀ u (k : S),
      0 < Nat.card {x : {v : Fin k // v ∉ C k} // f k (par k x) = u} →
      0 < ∑ i : Fin (mk k), wt k i := by
    intro u k hpos
    rw [hsum_wt k, Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card] at hpos
    obtain ⟨⟨x, _⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  have hα_ge : ∀ k : S, 0 < ∑ i : Fin (mk k), wt k i →
      (1 : ℝ) / 2 ≤ (((univ : Finset (Fin n)) \ univ.image (φ k)).card : ℝ) / (n : ℝ) := by
    intro k hpos
    have hm_le : mk k ≤ n / 2 := hwt_small k hpos
    have himg : (univ.image (φ k)).card = mk k := by
      rw [Finset.card_image_of_injective _ (φ k).injective, Finset.card_univ, Fintype.card_fin]
    have hsdiff : ((univ : Finset (Fin n)) \ univ.image (φ k)).card = n - (univ.image (φ k)).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hnat : n ≤ 2 * ((univ : Finset (Fin n)) \ univ.image (φ k)).card := by omega
    rw [div_le_div_iff₀ (by positivity) hn_posR]
    exact_mod_cast (by omega : 1 * n ≤ ((univ : Finset (Fin n)) \ univ.image (φ k)).card * 2)
  obtain ⟨hδ_eps, hδ_p2, hδ_deg, hδ_pair, hδ_row⟩ := delta_bounds hp0 hp1.le hμ0 hμ1
  refine ⟨f, H, hHeq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k l hlt
    rw [hG_eq k, hG_eq l]
    exact hdisj k l (fun h => ne_of_lt hlt (congrArg Subtype.val h))
  · intro u
    simp_rw [hw_eq]
    have h1 : |(H.degree u : ℝ) / 2 - p * (n : ℝ) / 2| ≤ (δ / 2) * (n : ℝ) := by
      have h := hdegH u
      have heq : (H.degree u : ℝ) / 2 - p * (n : ℝ) / 2 = ((H.degree u : ℝ) - p * (n : ℝ)) / 2 := by ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [h]
    have h2 := ha_bal u
    have htr := abs_sub_le ((H.degree u : ℝ) / 2) (p * (n : ℝ) / 2)
      ((∑ k : S, ∑ i : Fin (mk k), if φ k i = u then wt k i else 0 : ℕ) : ℝ)
    have htr2 : |p * (n : ℝ) / 2 - ((∑ k : S, ∑ i : Fin (mk k), if φ k i = u then wt k i else 0 : ℕ) : ℝ)| =
        |((∑ k : S, ∑ i : Fin (mk k), if φ k i = u then wt k i else 0 : ℕ) : ℝ) - p * (n : ℝ) / 2| :=
      abs_sub_comm _ _
    have hmul : (δ + δ / 2) * (n : ℝ) ≤ (p ^ 5 * μ ^ 2 / 10000) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hδ_eps hn_posR.le
    dsimp only [μ] at hmul ⊢
    linarith only [htr, htr2, h1, h2, hmul]
  · intro x y hxy
    have h := (abs_le.mp (hcodeg x y hxy)).1
    have hmul : δ * (n : ℝ) ≤ (p ^ 2 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_p2 hn_posR.le
    linarith only [h, hmul]
  · intro u
    have h := hdegH u
    have heq : (H.degree u : ℝ) / 2 - p * (n : ℝ) / 2 = ((H.degree u : ℝ) - p * (n : ℝ)) / 2 := by ring
    have hmul : (δ / 2) * (n : ℝ) ≤ (p / 2) * (p * (n : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hδ_deg hn_posR.le
      have h2 : (p / 2) * (p / 2) * (n : ℝ) = (p / 2) * (p * (n : ℝ) / 2) := by ring
      dsimp only [δ]
      linarith only [h1, h2]
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [h, hmul]
  · intro u v huv
    have h := (abs_le.mp (hcodeg u v huv)).2
    have hmul : δ * (n : ℝ) ≤ (p ^ 2 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hδ_p2 hn_posR.le
    have hp2n : 0 ≤ p ^ 2 * (n : ℝ) := by positivity
    linarith only [h, hmul, hp2n]
  · intro u k hpos
    have hwtpos := hpos_wt u k hpos
    rw [hU_eq k]
    have h := hU1 u k hwtpos
    dsimp only at h
    have hα := hα_ge k hwtpos
    let αk : ℝ := (((univ : Finset (Fin n)) \ univ.image (φ k)).card : ℝ) / (n : ℝ)
    have h' : |((H.neighborFinset u ∩ ((univ : Finset (Fin n)) \ univ.image (φ k))).card : ℝ) -
        αk * p * (n : ℝ)| ≤ δ * (n : ℝ) := h
    have heq : ((H.neighborFinset u ∩ ((univ : Finset (Fin n)) \ univ.image (φ k))).card : ℝ) / 2 -
        αk * (p * (n : ℝ) / 2) =
        (((H.neighborFinset u ∩ ((univ : Finset (Fin n)) \ univ.image (φ k))).card : ℝ) -
          αk * p * (n : ℝ)) / 2 := by ring
    change |((H.neighborFinset u ∩ ((univ : Finset (Fin n)) \ univ.image (φ k))).card : ℝ) / 2 -
        αk * (p * (n : ℝ) / 2)| ≤ (p / 4) * (αk * (p * (n : ℝ) / 2))
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (δ / 2) * (n : ℝ) ≤ (p / 4) * ((1 / 2) * (p * (n : ℝ) / 2)) := by
      have hstep : (δ / 2) ≤ (p / 4) * ((1 / 2) * (p / 2)) := by
        have hle : (p / 4) * ((1 / 2) * (1 / 2) * (p / 2)) ≤ (p / 4) * ((1 / 2) * (p / 2)) := by
          have hp2_nn : 0 ≤ p ^ 2 := sq_nonneg p
          have heq1 : (p / 4) * ((1 / 2) * (1 / 2) * (p / 2)) = p ^ 2 / 32 := by ring
          have heq2 : (p / 4) * ((1 / 2) * (p / 2)) = p ^ 2 / 16 := by ring
          linarith only [hp2_nn, heq1, heq2]
        exact hδ_pair.trans hle
      have hmul := mul_le_mul_of_nonneg_right hstep hn_posR.le
      have hr : (p / 4) * ((1 / 2) * (p / 2)) * (n : ℝ) = (p / 4) * ((1 / 2) * (p * (n : ℝ) / 2)) := by ring
      linarith only [hmul, hr]
    have h2 : (p / 4) * ((1 / 2) * (p * (n : ℝ) / 2)) ≤ (p / 4) * (αk * (p * (n : ℝ) / 2)) := by
      have hpm : 0 ≤ p * (n : ℝ) / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα hpm) (by positivity)
    linarith only [h', h1, h2]
  · intro u k l hkl hk hl
    have hwtk := hpos_wt u k hk
    have hwtl := hpos_wt u l hl
    rw [hU_eq k, hU_eq l]
    have h := hU2 u k l hkl hwtk hwtl
    dsimp only at h
    have hαk := hα_ge k hwtk
    have hαl := hα_ge l hwtl
    let αk : ℝ := (((univ : Finset (Fin n)) \ univ.image (φ k)).card : ℝ) / (n : ℝ)
    let αl : ℝ := (((univ : Finset (Fin n)) \ univ.image (φ l)).card : ℝ) / (n : ℝ)
    have h' : |((H.neighborFinset u ∩ (((univ : Finset (Fin n)) \ univ.image (φ k)) ∩
        ((univ : Finset (Fin n)) \ univ.image (φ l)))).card : ℝ) - αk * αl * p * (n : ℝ)| ≤ δ * (n : ℝ) := h
    have heq : ((H.neighborFinset u ∩ (((univ : Finset (Fin n)) \ univ.image (φ k)) ∩
        ((univ : Finset (Fin n)) \ univ.image (φ l)))).card : ℝ) / 2 -
        αk * αl * (p * (n : ℝ) / 2) =
        (((H.neighborFinset u ∩ (((univ : Finset (Fin n)) \ univ.image (φ k)) ∩
          ((univ : Finset (Fin n)) \ univ.image (φ l)))).card : ℝ) -
          αk * αl * p * (n : ℝ)) / 2 := by ring
    change |((H.neighborFinset u ∩ (((univ : Finset (Fin n)) \ univ.image (φ k)) ∩
        ((univ : Finset (Fin n)) \ univ.image (φ l)))).card : ℝ) / 2 - αk * αl * (p * (n : ℝ) / 2)| ≤
        (p / 4) * (αk * αl * (p * (n : ℝ) / 2))
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : (δ / 2) * (n : ℝ) ≤ (p / 4) * ((1 / 2) * (1 / 2) * (p * (n : ℝ) / 2)) := by
      have hmul := mul_le_mul_of_nonneg_right hδ_pair hn_posR.le
      have hr : (p / 4) * ((1 / 2) * (1 / 2) * (p / 2)) * (n : ℝ) =
          (p / 4) * ((1 / 2) * (1 / 2) * (p * (n : ℝ) / 2)) := by ring
      dsimp only [δ]
      linarith only [hmul, hr]
    have hαkl : (1 : ℝ) / 2 * (1 / 2) ≤ αk * αl :=
      mul_le_mul hαk hαl (by norm_num) (by linarith only [hαk])
    have h2 : (p / 4) * ((1 / 2) * (1 / 2) * (p * (n : ℝ) / 2)) ≤
        (p / 4) * (αk * αl * (p * (n : ℝ) / 2)) := by
      have hpm : 0 ≤ p * (n : ℝ) / 2 := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαkl hpm) (by positivity)
    linarith only [h', h1, h2]
  · intro u y hy
    simp_rw [hU_eq, hw_eq]
    have h := hUrow u y hy
    dsimp only at h
    have hmul : δ * (n : ℝ) ≤ (p / 2) * (p * (n : ℝ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hδ_row hn_posR.le
      have h2 : (p / 2) * (p / 2) * (n : ℝ) = (p / 2) * (p * (n : ℝ) / 2) := by ring
      dsimp only [δ]
      linarith only [h1, h2]
    exact h.trans hmul
  · intro k y hy
    rw [hU_eq k] at hy
    simp_rw [hw_eq]
    have h := hUin k y hy
    dsimp only at h
    refine (le_of_eq ?_).trans h
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u
    simp only [mem_filter, mem_univ, true_and]

end OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R2_H1_R2_H1_R1
