import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1

-- Credit: @ordinarybob

/-!
Rödl Nibble Counting Lower Bound for Toroidal n-Queens Outside a Balanced Reserve

Proves `OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H2`: in any balanced
4-partite 4-uniform linear toroidal hypergraph on `ZMod n` (`n` odd, sufficiently large)
outside a reserve of size `s = n / (Nat.log 2 n)^2` with degrees `D ± Δ`
(`n - 3 s ≤ D ≤ n`, `Δ = n / (Nat.log 2 n)^40`), the number `M_cnt` of toroidal matchings
of size at least `n - s - k` (`k = n / (Nat.log 2 n)^8`) satisfies
`0 < M_cnt` and `-3 - ε ≤ log M_cnt / n - log n`.

The proof works completely finitely using:
1. A 4-coordinate linear hypergraph representation on `ZMod n × ZMod n`.
2. A self-contained finite Bernoulli bounded-differences MGF and concentration inequality.
3. Exact inclusion-exclusion first-moment formulas for surviving degrees and isolated matchings.
4. A fixed-round (`R = O(log log n)`) factorial-weighted induction bounding `M_cnt` from below.
-/

namespace OMA.Green97BowtellKeevashH2

open Finset Filter Topology Real
open scoped BigOperators

section LinearHypergraph

variable {n : ℕ}

/-- The four incidence coordinates `(row, col, col - row, col + row)` on `ZMod n × ZMod n`. -/
def coord (i : Fin 4) (p : ZMod n × ZMod n) : ZMod n :=
  match i with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2
  | ⟨2, _⟩ => p.2 - p.1
  | ⟨3, _⟩ => p.2 + p.1

/-- Two edges in the toroidal 4-uniform hypergraph are vertex-disjoint iff all 4 coordinates differ. -/
def Disjoint4 (p q : ZMod n × ZMod n) : Prop :=
  ∀ i : Fin 4, coord i p ≠ coord i q

instance : DecidableRel (@Disjoint4 n) := fun p q => by
  unfold Disjoint4
  infer_instance

lemma zmod_two_mul_cancel (hodd : Odd n) {a b : ZMod n} (h : 2 * a = 2 * b) : a = b := by
  have hcop : Nat.Coprime 2 n := by
    rcases hodd with ⟨m, rfl⟩
    have : Nat.Coprime 2 (2 * m + 1) := by
      rw [Nat.coprime_two_left]
      exact ⟨m, rfl⟩
    exact this
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  exact hu.mul_left_cancel h

/-- Linearity of the toroidal 4-uniform hypergraph for odd `n`:
any two distinct coordinates uniquely determine an edge. -/
lemma coord_linear (hodd : Odd n) {p q : ZMod n × ZMod n} {i j : Fin 4}
    (hij : i ≠ j) (hi : coord i p = coord i q) (hj : coord j p = coord j q) : p = q := by
  fin_cases i <;> fin_cases j <;> simp [coord] at hij hi hj ⊢
  · exact Prod.ext hi hj
  · exact Prod.ext hi (by linear_combination hj + hi)
  · exact Prod.ext hi (by linear_combination hj - hi)
  · exact Prod.ext hj hi
  · exact Prod.ext (by linear_combination hi - hj) hi
  · exact Prod.ext (by linear_combination hj - hi) hi
  · exact Prod.ext hj (by linear_combination hi + hj)
  · exact Prod.ext (by linear_combination hj - hi) hj
  · have h2 : 2 * p.2 = 2 * q.2 := by linear_combination hi + hj
    have hp2 : p.2 = q.2 := zmod_two_mul_cancel hodd h2
    exact Prod.ext (by linear_combination hp2 - hi) hp2
  · exact Prod.ext hj (by linear_combination hi - hj)
  · exact Prod.ext (by linear_combination hi - hj) hj
  · have h2 : 2 * p.2 = 2 * q.2 := by linear_combination hi + hj
    have hp2 : p.2 = q.2 := zmod_two_mul_cancel hodd h2
    exact Prod.ext (by linear_combination hi - hp2) hp2

/-- Degree of vertex `(i, x)` in edge set `E`. -/
def deg (E : Finset (ZMod n × ZMod n)) (i : Fin 4) (x : ZMod n) : ℕ :=
  (E.filter fun p => coord i p = x).card

/-- Edges of `E` intersecting `p` other than `p` itself. -/
def nbhd (E : Finset (ZMod n × ZMod n)) (p : ZMod n × ZMod n) : Finset (ZMod n × ZMod n) :=
  E.filter fun q => q ≠ p ∧ ¬ Disjoint4 p q

/-- Isolated (non-colliding) edges of `S`. -/
def iso (S : Finset (ZMod n × ZMod n)) : Finset (ZMod n × ZMod n) :=
  S.filter fun p => ∀ q ∈ S, q ≠ p → Disjoint4 p q

/-- Pairwise vertex-disjointness of a matching `M`. -/
def IsMatching (M : Finset (ZMod n × ZMod n)) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint4 p q

lemma iso_subset (S : Finset (ZMod n × ZMod n)) : iso S ⊆ S :=
  Finset.filter_subset _ _

lemma iso_isMatching (S : Finset (ZMod n × ZMod n)) : IsMatching (iso S) := by
  intro p hp q hq hpq
  exact (Finset.mem_filter.mp hp).2 q (iso_subset S hq) hpq.symm

lemma mem_iso_iff_disjoint_nbhd {E S : Finset (ZMod n × ZMod n)} (hSE : S ⊆ E)
    {p : ZMod n × ZMod n} :
    p ∈ iso S ↔ p ∈ S ∧ Disjoint (nbhd E p) S := by
  simp only [iso, nbhd, Finset.mem_filter, Finset.disjoint_left]
  constructor
  · rintro ⟨hpS, hdisj⟩
    refine ⟨hpS, ?_⟩
    intro q ⟨_, hqp, hnd⟩ hqS
    exact hnd (hdisj q hqS hqp)
  · rintro ⟨hpS, hdisj⟩
    refine ⟨hpS, ?_⟩
    intro q hqS hqp
    by_contra hnd
    exact hdisj ⟨hSE hqS, hqp, hnd⟩ hqS

/-- Exact neighborhood size in a linear 4-uniform hypergraph:
`|nbhd E p| = ∑ i, (deg E i (coord i p) - 1)` for `p ∈ E`. -/
lemma card_nbhd_eq (hodd : Odd n) {E : Finset (ZMod n × ZMod n)}
    {p : ZMod n × ZMod n} (hp : p ∈ E) :
    (nbhd E p).card = ∑ i : Fin 4, (deg E i (coord i p) - 1) := by
  let A : Fin 4 → Finset (ZMod n × ZMod n) :=
    fun i => (E.filter fun q => coord i q = coord i p).erase p
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) A := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqi hqj
    have hqp : q ≠ p := (Finset.mem_erase.mp hqi).1
    have hci : coord i q = coord i p := (Finset.mem_filter.mp (Finset.mem_erase.mp hqi).2).2
    have hcj : coord j q = coord j p := (Finset.mem_filter.mp (Finset.mem_erase.mp hqj).2).2
    exact hqp (coord_linear hodd hij hci hcj)
  have hunion : nbhd E p = Finset.univ.biUnion A := by
    ext q
    simp only [nbhd, A, Disjoint4, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_erase, not_forall, not_not]
    constructor
    · rintro ⟨hqE, hqp, i, hci⟩
      exact ⟨i, hqp, hqE, hci.symm⟩
    · rintro ⟨i, hqp, hqE, hci⟩
      exact ⟨hqE, hqp, i, hci.symm⟩
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpA : p ∈ E.filter (fun q => coord i q = coord i p) :=
    Finset.mem_filter.mpr ⟨hp, rfl⟩
  rw [Finset.card_erase_of_mem hpA]
  rfl

/-- At most 16 edges lie in the common neighborhood of two disjoint edges. -/
lemma card_inter_nbhd_le (hodd : Odd n) (E : Finset (ZMod n × ZMod n))
    {p q : ZMod n × ZMod n} (hpq : Disjoint4 p q) :
    (nbhd E p ∩ nbhd E q).card ≤ 16 := by
  let f : (ZMod n × ZMod n) → Fin 4 × Fin 4 := fun r =>
    if h : ∃ i : Fin 4, coord i p = coord i r then
      if h2 : ∃ j : Fin 4, coord j q = coord j r then
        (Classical.choose h, Classical.choose h2)
      else (0, 0)
    else (0, 0)
  have hinj : Set.InjOn f ((nbhd E p ∩ nbhd E q : Finset _) : Set _) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have hr₁' : r₁ ∈ nbhd E p ∩ nbhd E q := Finset.mem_coe.mp hr₁
    have hr₂' : r₂ ∈ nbhd E p ∩ nbhd E q := Finset.mem_coe.mp hr₂
    have h1p : ∃ i : Fin 4, coord i p = coord i r₁ := by
      have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hr₁').1).2.2
      simpa [Disjoint4] using h
    have h1q : ∃ j : Fin 4, coord j q = coord j r₁ := by
      have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hr₁').2).2.2
      simpa [Disjoint4] using h
    have h2p : ∃ i : Fin 4, coord i p = coord i r₂ := by
      have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hr₂').1).2.2
      simpa [Disjoint4] using h
    have h2q : ∃ j : Fin 4, coord j q = coord j r₂ := by
      have h := (Finset.mem_filter.mp (Finset.mem_inter.mp hr₂').2).2.2
      simpa [Disjoint4] using h
    simp only [f, dif_pos h1p, dif_pos h1q, dif_pos h2p, dif_pos h2q, Prod.mk.injEq] at hEq
    set i := Classical.choose h1p
    set j := Classical.choose h1q
    have hi1 : coord i p = coord i r₁ := Classical.choose_spec h1p
    have hj1 : coord j q = coord j r₁ := Classical.choose_spec h1q
    have hi2 : coord i p = coord i r₂ := by rw [hEq.1]; exact Classical.choose_spec h2p
    have hj2 : coord j q = coord j r₂ := by rw [hEq.2]; exact Classical.choose_spec h2q
    have hij : i ≠ j := by
      intro h
      rw [h] at hi1
      exact hpq j (hi1.trans hj1.symm)
    exact coord_linear hodd hij (hi1.symm.trans hi2) (hj1.symm.trans hj2)
  calc (nbhd E p ∩ nbhd E q).card
      = ((nbhd E p ∩ nbhd E q).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 4 × Fin 4)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = 16 := by decide

/-- In any matching `M`, at most 4 edges can intersect a given edge `e`. -/
lemma card_matching_not_disjoint_le {M : Finset (ZMod n × ZMod n)} (hM : IsMatching M)
    (e : ZMod n × ZMod n) :
    (M.filter fun f => ¬ Disjoint4 e f).card ≤ 4 := by
  let g : (ZMod n × ZMod n) → Fin 4 := fun f =>
    if h : ∃ i : Fin 4, coord i e = coord i f then Classical.choose h else 0
  have hinj : Set.InjOn g (M.filter fun f => ¬ Disjoint4 e f) := by
    intro f₁ hf₁ f₂ hf₂ hEq
    have h1 : ∃ i : Fin 4, coord i e = coord i f₁ := by
      simpa [Disjoint4] using (Finset.mem_filter.mp hf₁).2
    have h2 : ∃ i : Fin 4, coord i e = coord i f₂ := by
      simpa [Disjoint4] using (Finset.mem_filter.mp hf₂).2
    simp only [g, dif_pos h1, dif_pos h2] at hEq
    set i := Classical.choose h1
    have hi1 : coord i e = coord i f₁ := Classical.choose_spec h1
    have hi2 : coord i e = coord i f₂ := by rw [hEq]; exact Classical.choose_spec h2
    by_contra hne
    exact hM f₁ (Finset.mem_filter.mp hf₁).1 f₂ (Finset.mem_filter.mp hf₂).1 hne i
      (hi1.symm.trans hi2)
  calc (M.filter fun f => ¬ Disjoint4 e f).card
      = ((M.filter fun f => ¬ Disjoint4 e f).image g).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 4 := by decide

/-- Inserting one edge `e` into `S` can add at most `e` to `iso S`, and can remove
at most 4 edges from `iso S`. -/
lemma iso_insert_sdiff_subset (S : Finset (ZMod n × ZMod n)) (e : ZMod n × ZMod n) :
    iso (insert e S) \ iso S ⊆ {e} := by
  intro f hf
  rcases Finset.mem_sdiff.mp hf with ⟨hf1, hf2⟩
  rcases Finset.mem_filter.mp hf1 with ⟨hfmem, hdisj⟩
  rcases Finset.mem_insert.mp hfmem with rfl | hfS
  · exact Finset.mem_singleton_self _
  · exfalso
    apply hf2
    refine Finset.mem_filter.mpr ⟨hfS, ?_⟩
    intro q hqS hqf
    exact hdisj q (Finset.mem_insert_of_mem hqS) hqf

lemma iso_sdiff_insert_subset (S : Finset (ZMod n × ZMod n)) (e : ZMod n × ZMod n) :
    iso S \ iso (insert e S) ⊆ (iso S).filter fun f => ¬ Disjoint4 e f := by
  intro f hf
  rcases Finset.mem_sdiff.mp hf with ⟨hf1, hf2⟩
  refine Finset.mem_filter.mpr ⟨hf1, ?_⟩
  intro hdisj
  apply hf2
  rcases Finset.mem_filter.mp hf1 with ⟨hfS, hdisjS⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hfS, ?_⟩
  intro q hq hqf
  rcases Finset.mem_insert.mp hq with rfl | hqS
  · exact fun i h => hdisj i h.symm
  · exact hdisjS q hqS hqf

lemma iso_symmDiff_card_le (S : Finset (ZMod n × ZMod n)) (e : ZMod n × ZMod n) :
    (iso (insert e S) \ iso S).card + (iso S \ iso (insert e S)).card ≤ 5 := by
  have h1 : (iso (insert e S) \ iso S).card ≤ 1 :=
    (Finset.card_le_card (iso_insert_sdiff_subset S e)).trans (by simp)
  have h2 : (iso S \ iso (insert e S)).card ≤ 4 :=
    (Finset.card_le_card (iso_sdiff_insert_subset S e)).trans
      (card_matching_not_disjoint_le (iso_isMatching S) e)
  omega

lemma iso_card_lipschitz (S : Finset (ZMod n × ZMod n)) (e : ZMod n × ZMod n) :
    |((iso (insert e S)).card : ℝ) - ((iso S).card : ℝ)| ≤ 5 := by
  have h := iso_symmDiff_card_le S e
  have h1 : (iso (insert e S)).card ≤ (iso S).card + (iso (insert e S) \ iso S).card := by
    have hsub : iso (insert e S) ⊆ iso S ∪ (iso (insert e S) \ iso S) := by
      intro x hx
      by_cases hxs : x ∈ iso S
      · exact Finset.mem_union_left _ hxs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (iso S).card ≤ (iso (insert e S)).card + (iso S \ iso (insert e S)).card := by
    have hsub : iso S ⊆ iso (insert e S) ∪ (iso S \ iso (insert e S)) := by
      intro x hx
      by_cases hxs : x ∈ iso (insert e S)
      · exact Finset.mem_union_left _ hxs
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hxs⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [abs_le]
  have hint : ((iso (insert e S)).card : ℤ) - ((iso S).card : ℤ) ≤ 5 ∧
      -5 ≤ ((iso (insert e S)).card : ℤ) - ((iso S).card : ℤ) := by omega
  constructor
  · exact_mod_cast hint.2
  · exact_mod_cast hint.1

/-- Surviving degree of vertex `(i, x)` given the isolated matching `iso S`:
number of edges `p ∈ E` with `coord i p = x` whose other 3 coordinates are not covered by `iso S`. -/
def survDeg (E S : Finset (ZMod n × ZMod n)) (i : Fin 4) (x : ZMod n) : ℕ :=
  (E.filter fun p => coord i p = x ∧
    ∀ j : Fin 4, j ≠ i → ∀ m ∈ iso S, coord j m ≠ coord j p).card

/-- Toggling one edge `e` changes `survDeg E S i x` by at most 20. -/
lemma survDeg_lipschitz (hodd : Odd n) (E S : Finset (ZMod n × ZMod n))
    (e : ZMod n × ZMod n) (i : Fin 4) (x : ZMod n) :
    |(survDeg E (insert e S) i x : ℝ) - (survDeg E S i x : ℝ)| ≤ 20 := by
  let A := E.filter fun p => coord i p = x ∧
    ∀ j : Fin 4, j ≠ i → ∀ m ∈ iso (insert e S), coord j m ≠ coord j p
  let B := E.filter fun p => coord i p = x ∧
    ∀ j : Fin 4, j ≠ i → ∀ m ∈ iso S, coord j m ≠ coord j p
  let ΔM := (iso (insert e S) \ iso S) ∪ (iso S \ iso (insert e S))
  have hΔM : ΔM.card ≤ 5 :=
    (Finset.card_union_le _ _).trans (iso_symmDiff_card_le S e)
  have hbad : ∀ C : Finset (ZMod n × ZMod n),
      (∀ p ∈ C, coord i p = x ∧ ∃ j : Fin 4, j ≠ i ∧ ∃ m ∈ ΔM, coord j m = coord j p) →
      C.card ≤ 20 := by
    intro C hC
    let ψ : (ZMod n × ZMod n) → Fin 4 × (ZMod n × ZMod n) := fun p =>
      if h : ∃ j : Fin 4, j ≠ i ∧ ∃ m ∈ ΔM, coord j m = coord j p then
        (Classical.choose h, Classical.choose (Classical.choose_spec h).2)
      else (0, (0, 0))
    have hinj : Set.InjOn ψ C := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have h1 : ∃ j : Fin 4, j ≠ i ∧ ∃ m ∈ ΔM, coord j m = coord j p₁ := (hC p₁ hp₁).2
      have h2 : ∃ j : Fin 4, j ≠ i ∧ ∃ m ∈ ΔM, coord j m = coord j p₂ := (hC p₂ hp₂).2
      simp only [ψ, dif_pos h1, dif_pos h2, Prod.mk.injEq] at hEq
      have hm1 : coord (Classical.choose h1) (Classical.choose (Classical.choose_spec h1).2) =
          coord (Classical.choose h1) p₁ := (Classical.choose_spec (Classical.choose_spec h1).2).2
      have hm2 : coord (Classical.choose h1) (Classical.choose (Classical.choose_spec h1).2) =
          coord (Classical.choose h1) p₂ := by
        have hspec2 := (Classical.choose_spec (Classical.choose_spec h2).2).2
        rw [hEq.2]
        rw [hEq.1]
        exact hspec2
      exact coord_linear hodd (Classical.choose_spec h1).1.symm
        ((hC p₁ hp₁).1.trans (hC p₂ hp₂).1.symm) (hm1.symm.trans hm2)
    have himg : C.image ψ ⊆ (Finset.univ : Finset (Fin 4)) ×ˢ ΔM := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have h1 : ∃ j : Fin 4, j ≠ i ∧ ∃ m ∈ ΔM, coord j m = coord j p := (hC p hp).2
      simp only [ψ, dif_pos h1, Finset.mem_product, Finset.mem_univ, true_and]
      exact (Classical.choose_spec (Classical.choose_spec h1).2).1
    calc C.card = (C.image ψ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.univ : Finset (Fin 4)) ×ˢ ΔM).card := Finset.card_le_card himg
      _ = 4 * ΔM.card := by simp
      _ ≤ 20 := by omega
  have hAB : (A \ B).card ≤ 20 := by
    apply hbad
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpA, hpB⟩
    rcases Finset.mem_filter.mp hpA with ⟨hpE, hpi, hcovA⟩
    refine ⟨hpi, ?_⟩
    by_contra hno
    push Not at hno
    apply hpB
    refine Finset.mem_filter.mpr ⟨hpE, hpi, ?_⟩
    intro j hji m hmS
    by_cases hmA : m ∈ iso (insert e S)
    · exact hcovA j hji m hmA
    · exact hno j hji m (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmS, hmA⟩))
  have hBA : (B \ A).card ≤ 20 := by
    apply hbad
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpA⟩
    rcases Finset.mem_filter.mp hpB with ⟨hpE, hpi, hcovB⟩
    refine ⟨hpi, ?_⟩
    by_contra hno
    push Not at hno
    apply hpA
    refine Finset.mem_filter.mpr ⟨hpE, hpi, ?_⟩
    intro j hji m hmA
    by_cases hmS : m ∈ iso S
    · exact hcovB j hji m hmS
    · exact hno j hji m (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmA, hmS⟩))
  have h1 : A.card ≤ B.card + (A \ B).card := by
    have hsub : A ⊆ B ∪ (A \ B) := fun x hx =>
      if h : x ∈ B then Finset.mem_union_left _ h
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : B.card ≤ A.card + (B \ A).card := by
    have hsub : B ⊆ A ∪ (B \ A) := fun x hx =>
      if h : x ∈ A then Finset.mem_union_left _ h
      else Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change |(A.card : ℝ) - (B.card : ℝ)| ≤ 20
  rw [abs_le]
  have hint : ((A.card : ℤ) - (B.card : ℤ)) ≤ 20 ∧ -20 ≤ ((A.card : ℤ) - (B.card : ℤ)) := by omega
  constructor
  · exact_mod_cast hint.2
  · exact_mod_cast hint.1

end LinearHypergraph

section BernoulliConcentration

variable {α : Type*}

/-- Product Bernoulli(`q`) weight of subset `S ⊆ E`. -/
def bernWeight (E : Finset α) (q : ℝ) (S : Finset α) : ℝ :=
  q ^ S.card * (1 - q) ^ (E.card - S.card)

/-- Expectation under independent Bernoulli(`q`) sampling on `E`. -/
def bernExp (E : Finset α) (q : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, bernWeight E q S * f S

lemma bernWeight_nonneg {E : Finset α} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (S : Finset α) :
    0 ≤ bernWeight E q S := by
  unfold bernWeight
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

lemma bernExp_insert [DecidableEq α] {E : Finset α} {e : α} (he : e ∉ E) (q : ℝ)
    (f : Finset α → ℝ) :
    bernExp (insert e E) q f =
      bernExp E q (fun S => (1 - q) * f S + q * f (insert e S)) := by
  unfold bernExp
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image]
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSE : S ⊆ E := Finset.mem_powerset.mp hS
      have heS : e ∉ S := fun h => he (hSE h)
      have hcard : S.card ≤ E.card := Finset.card_le_card hSE
      unfold bernWeight
      rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem heS]
      have hsub1 : E.card + 1 - S.card = (E.card - S.card) + 1 := by omega
      have hsub2 : E.card + 1 - (S.card + 1) = E.card - S.card := by omega
      rw [hsub1, hsub2, pow_succ, pow_succ]
      ring
    · intro S₁ hS₁ S₂ hS₂ hEq
      have he1 : e ∉ S₁ := fun h => he (Finset.mem_powerset.mp hS₁ h)
      have he2 : e ∉ S₂ := fun h => he (Finset.mem_powerset.mp hS₂ h)
      have h := congrArg (fun T => T.erase e) hEq
      simpa [Finset.erase_insert he1, Finset.erase_insert he2] using h
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rcases Finset.mem_image.mp hT2 with ⟨S, _, rfl⟩
    exact he (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e S))

lemma bernExp_const [DecidableEq α] (E : Finset α) (q c : ℝ) : bernExp E q (fun _ => c) = c := by
  induction E using Finset.induction_on with
  | empty => simp [bernExp, bernWeight]
  | insert e E he ih =>
    rw [bernExp_insert he]
    have : (fun _ : Finset α => (1 - q) * c + q * c) = (fun _ => c) := by
      ext _; ring
    rw [this, ih]

lemma bernExp_sum_weight [DecidableEq α] (E : Finset α) (q : ℝ) :
    ∑ S ∈ E.powerset, bernWeight E q S = 1 := by
  have h := bernExp_const E q 1
  simpa [bernExp] using h

lemma bernExp_le_bernExp {E : Finset α} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f g : Finset α → ℝ} (hfg : ∀ S ∈ E.powerset, f S ≤ g S) :
    bernExp E q f ≤ bernExp E q g := by
  refine Finset.sum_le_sum fun S hS => ?_
  exact mul_le_mul_of_nonneg_left (hfg S hS) (bernWeight_nonneg hq0 hq1 S)

lemma bernExp_mul_const (E : Finset α) (q c : ℝ) (f : Finset α → ℝ) :
    bernExp E q (fun S => c * f S) = c * bernExp E q f := by
  unfold bernExp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma bernExp_add (E : Finset α) (q : ℝ) (f g : Finset α → ℝ) :
    bernExp E q (fun S => f S + g S) = bernExp E q f + bernExp E q g := by
  unfold bernExp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma bernExp_sub (E : Finset α) (q : ℝ) (f g : Finset α → ℝ) :
    bernExp E q (fun S => f S - g S) = bernExp E q f - bernExp E q g := by
  unfold bernExp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ => by ring

lemma bernExp_finset_sum {ι : Type*} (I : Finset ι) (E : Finset α) (q : ℝ)
    (f : ι → Finset α → ℝ) :
    bernExp E q (fun S => ∑ i ∈ I, f i S) = ∑ i ∈ I, bernExp E q (f i) := by
  unfold bernExp
  calc ∑ S ∈ E.powerset, bernWeight E q S * ∑ i ∈ I, f i S
      = ∑ S ∈ E.powerset, ∑ i ∈ I, bernWeight E q S * f i S := by
        refine Finset.sum_congr rfl fun S _ => Finset.mul_sum ..
    _ = ∑ i ∈ I, ∑ S ∈ E.powerset, bernWeight E q S * f i S := Finset.sum_comm

/-- Exact Bernoulli probability of a cylinder event `A ⊆ S ∧ Disjoint B S`
for disjoint `A, B ⊆ E`. -/
lemma bernExp_cylinder [DecidableEq α] {E A B : Finset α} (hAE : A ⊆ E) (hBE : B ⊆ E)
    (hAB : Disjoint A B) (q : ℝ) :
    bernExp E q (fun S => if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) =
      q ^ A.card * (1 - q) ^ B.card := by
  induction E using Finset.induction_on generalizing A B with
  | empty =>
    have hA : A = ∅ := Finset.subset_empty.mp hAE
    have hB : B = ∅ := Finset.subset_empty.mp hBE
    subst hA; subst hB
    simp [bernExp, bernWeight]
  | insert e E he ih =>
    rw [bernExp_insert he]
    by_cases heA : e ∈ A
    · have heB : e ∉ B := Finset.disjoint_left.mp hAB heA
      have hA' : A.erase e ⊆ E := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
        exact (Finset.mem_insert.mp (hAE hxA)).resolve_left hne
      have hB' : B ⊆ E := fun x hx =>
        (Finset.mem_insert.mp (hBE hx)).resolve_left (fun h => heB (h ▸ hx))
      have hdisj' : Disjoint (A.erase e) B :=
        Finset.disjoint_of_subset_left (Finset.erase_subset e A) hAB
      have hrew : ∀ S ∈ E.powerset,
          (1 - q) * (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) +
            q * (if A ⊆ insert e S ∧ Disjoint B (insert e S) then (1 : ℝ) else 0) =
          q * (if A.erase e ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) := by
        intro S hS
        have heS : e ∉ S := fun h => he (Finset.mem_powerset.mp hS h)
        have hnot : ¬ (A ⊆ S ∧ Disjoint B S) := fun h => heS (h.1 heA)
        have hiff : (A ⊆ insert e S ∧ Disjoint B (insert e S)) ↔ (A.erase e ⊆ S ∧ Disjoint B S) := by
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, Finset.disjoint_of_subset_right (Finset.subset_insert e S) h2⟩
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hne, hxA⟩
            exact (Finset.mem_insert.mp (h1 hxA)).resolve_left hne
          · rintro ⟨h1, h2⟩
            refine ⟨?_, Finset.disjoint_insert_right.mpr ⟨heB, h2⟩⟩
            intro x hxA
            by_cases hxe : x = e
            · exact hxe ▸ Finset.mem_insert_self e S
            · exact Finset.mem_insert_of_mem (h1 (Finset.mem_erase.mpr ⟨hxe, hxA⟩))
        rw [if_neg hnot, if_congr hiff rfl rfl]
        ring
      have hsum : bernExp E q (fun S => (1 - q) * (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) +
            q * (if A ⊆ insert e S ∧ Disjoint B (insert e S) then (1 : ℝ) else 0)) =
          bernExp E q (fun S => q * (if A.erase e ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0)) := by
        unfold bernExp
        exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
      rw [hsum, bernExp_mul_const, ih hA' hB' hdisj']
      have hcard : (A.erase e).card + 1 = A.card := Finset.card_erase_add_one heA
      rw [← hcard, pow_succ]
      ring
    · by_cases heB : e ∈ B
      · have hA' : A ⊆ E := fun x hx =>
          (Finset.mem_insert.mp (hAE hx)).resolve_left (fun h => heA (h ▸ hx))
        have hB' : B.erase e ⊆ E := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hxB⟩
          exact (Finset.mem_insert.mp (hBE hxB)).resolve_left hne
        have hdisj' : Disjoint A (B.erase e) :=
          Finset.disjoint_of_subset_right (Finset.erase_subset e B) hAB
        have hrew : ∀ S ∈ E.powerset,
            (1 - q) * (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) +
              q * (if A ⊆ insert e S ∧ Disjoint B (insert e S) then (1 : ℝ) else 0) =
            (1 - q) * (if A ⊆ S ∧ Disjoint (B.erase e) S then (1 : ℝ) else 0) := by
          intro S hS
          have heS : e ∉ S := fun h => he (Finset.mem_powerset.mp hS h)
          have hnot : ¬ (A ⊆ insert e S ∧ Disjoint B (insert e S)) :=
            fun h => Finset.disjoint_left.mp h.2 heB (Finset.mem_insert_self e S)
          have hiff : (A ⊆ S ∧ Disjoint B S) ↔ (A ⊆ S ∧ Disjoint (B.erase e) S) := by
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨h1, Finset.disjoint_of_subset_left (Finset.erase_subset e B) h2⟩
            · rintro ⟨h1, h2⟩
              refine ⟨h1, Finset.disjoint_left.mpr fun x hxB hxS => ?_⟩
              have hxe : x ≠ e := fun h => heS (h ▸ hxS)
              exact Finset.disjoint_left.mp h2 (Finset.mem_erase.mpr ⟨hxe, hxB⟩) hxS
          rw [if_neg hnot, if_congr hiff rfl rfl]
          ring
        have hsum : bernExp E q (fun S => (1 - q) * (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) +
              q * (if A ⊆ insert e S ∧ Disjoint B (insert e S) then (1 : ℝ) else 0)) =
            bernExp E q (fun S => (1 - q) * (if A ⊆ S ∧ Disjoint (B.erase e) S then (1 : ℝ) else 0)) := by
          unfold bernExp
          exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
        rw [hsum, bernExp_mul_const, ih hA' hB' hdisj']
        have hcard : (B.erase e).card + 1 = B.card := Finset.card_erase_add_one heB
        rw [← hcard, pow_succ]
        ring
      · have hA' : A ⊆ E := fun x hx =>
          (Finset.mem_insert.mp (hAE hx)).resolve_left (fun h => heA (h ▸ hx))
        have hB' : B ⊆ E := fun x hx =>
          (Finset.mem_insert.mp (hBE hx)).resolve_left (fun h => heB (h ▸ hx))
        have hrew : ∀ S ∈ E.powerset,
            (1 - q) * (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) +
              q * (if A ⊆ insert e S ∧ Disjoint B (insert e S) then (1 : ℝ) else 0) =
            (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) := by
          intro S _
          have hiff : (A ⊆ insert e S ∧ Disjoint B (insert e S)) ↔ (A ⊆ S ∧ Disjoint B S) := by
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨?_, Finset.disjoint_of_subset_right (Finset.subset_insert e S) h2⟩
              intro x hxA
              exact (Finset.mem_insert.mp (h1 hxA)).resolve_left (fun h => heA (h ▸ hxA))
            · rintro ⟨h1, h2⟩
              exact ⟨h1.trans (Finset.subset_insert e S), Finset.disjoint_insert_right.mpr ⟨heB, h2⟩⟩
          rw [if_congr hiff rfl rfl]
          ring
        have hsum : bernExp E q (fun S => (1 - q) * (if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) +
              q * (if A ⊆ insert e S ∧ Disjoint B (insert e S) then (1 : ℝ) else 0)) =
            bernExp E q (fun S => if A ⊆ S ∧ Disjoint B S then (1 : ℝ) else 0) := by
          unfold bernExp
          exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
        rw [hsum, ih hA' hB' hAB]

/-- Elementary quadratic bound on `exp x` for `|x| ≤ 1`: `exp x ≤ 1 + x + x^2`. -/
lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
    Nat.cast_one, div_one, zero_add] at hb
  have h1 := (le_abs_self _).trans hb
  norm_num at h1
  nlinarith [sq_nonneg x]

/-- Self-contained Bernoulli bounded-differences MGF inequality. -/
lemma bernExp_mgf_lipschitz [DecidableEq α] {E : Finset α} {q c lam : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hlam : |lam| * c ≤ 1)
    {f : Finset α → ℝ}
    (hlip : ∀ S ⊆ E, ∀ e ∈ E, e ∉ S → |f (insert e S) - f S| ≤ c) :
    bernExp E q (fun S => Real.exp (lam * (f S - bernExp E q f))) ≤
      Real.exp (lam ^ 2 * c ^ 2 * q * (E.card : ℝ)) := by
  induction E using Finset.induction_on generalizing f with
  | empty =>
    simp [bernExp, bernWeight]
  | insert e E he ih =>
    let g : Finset α → ℝ := fun S => (1 - q) * f S + q * f (insert e S)
    have hμ : bernExp (insert e E) q f = bernExp E q g := bernExp_insert he q f
    have hglip : ∀ S ⊆ E, ∀ a ∈ E, a ∉ S → |g (insert a S) - g S| ≤ c := by
      intro S hSE a haE haS
      have h1 : |f (insert a S) - f S| ≤ c :=
        hlip S (hSE.trans (Finset.subset_insert e E)) a (Finset.mem_insert_of_mem haE) haS
      have hae : a ≠ e := fun h => he (h ▸ haE)
      have haeS : a ∉ insert e S := by
        simp [Finset.mem_insert, hae, haS]
      have h2 : |f (insert e (insert a S)) - f (insert e S)| ≤ c := by
        rw [Finset.insert_comm e a S]
        exact hlip (insert e S) (Finset.insert_subset_insert e hSE) a
          (Finset.mem_insert_of_mem haE) haeS
      have heq : g (insert a S) - g S =
          (1 - q) * (f (insert a S) - f S) + q * (f (insert e (insert a S)) - f (insert e S)) := by
        simp only [g]; ring
      rw [heq]
      calc |(1 - q) * (f (insert a S) - f S) + q * (f (insert e (insert a S)) - f (insert e S))|
          ≤ |(1 - q) * (f (insert a S) - f S)| + |q * (f (insert e (insert a S)) - f (insert e S))| :=
            abs_add_le _ _
        _ = (1 - q) * |f (insert a S) - f S| + q * |f (insert e (insert a S)) - f (insert e S)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hq0]
        _ ≤ (1 - q) * c + q * c := by
            have h1q : 0 ≤ 1 - q := by linarith
            nlinarith
        _ = c := by ring
    rw [bernExp_insert he]
    have hstep : ∀ S ∈ E.powerset,
        (1 - q) * Real.exp (lam * (f S - bernExp (insert e E) q f)) +
          q * Real.exp (lam * (f (insert e S) - bernExp (insert e E) q f)) ≤
        Real.exp (lam ^ 2 * c ^ 2 * q) * Real.exp (lam * (g S - bernExp E q g)) := by
      intro S hS
      have hSE : S ⊆ E := Finset.mem_powerset.mp hS
      have heS : e ∉ S := fun h => he (hSE h)
      set δ := f (insert e S) - f S
      have hδ : |δ| ≤ c := hlip S (hSE.trans (Finset.subset_insert e E)) e
        (Finset.mem_insert_self e E) heS
      set u := lam * δ
      have hu : |u| ≤ 1 := by
        rw [abs_mul]
        calc |lam| * |δ| ≤ |lam| * c := mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
          _ ≤ 1 := hlam
      have h1q : 0 ≤ 1 - q := by linarith
      have hu1 : |- (q * u)| ≤ 1 := by
        rw [abs_neg, abs_mul, abs_of_nonneg hq0]
        nlinarith [abs_nonneg u]
      have hu2 : |(1 - q) * u| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg h1q]
        nlinarith [abs_nonneg u]
      have hf0 : lam * (f S - bernExp (insert e E) q f) =
          lam * (g S - bernExp E q g) + (-(q * u)) := by
        rw [hμ]; simp only [g, u, δ]; ring
      have hf1 : lam * (f (insert e S) - bernExp (insert e E) q f) =
          lam * (g S - bernExp E q g) + (1 - q) * u := by
        rw [hμ]; simp only [g, u, δ]; ring
      rw [hf0, hf1, Real.exp_add, Real.exp_add]
      have hcomb : (1 - q) * Real.exp (-(q * u)) + q * Real.exp ((1 - q) * u) ≤
          Real.exp (lam ^ 2 * c ^ 2 * q) := by
        have hb1 := exp_le_one_add_add_sq hu1
        have hb2 := exp_le_one_add_add_sq hu2
        have hlin : (1 - q) * (1 + -(q * u) + (-(q * u)) ^ 2) +
            q * (1 + (1 - q) * u + ((1 - q) * u) ^ 2) = 1 + q * (1 - q) * u ^ 2 := by ring
        have hu_sq : u ^ 2 ≤ lam ^ 2 * c ^ 2 := by
          have : δ ^ 2 ≤ c ^ 2 := by nlinarith [abs_le.mp hδ]
          simp only [u]; nlinarith [sq_nonneg lam]
        have hq_sq : q * (1 - q) * u ^ 2 ≤ lam ^ 2 * c ^ 2 * q := by
          have : q * (1 - q) ≤ q := by nlinarith
          nlinarith [sq_nonneg u]
        calc (1 - q) * Real.exp (-(q * u)) + q * Real.exp ((1 - q) * u)
            ≤ (1 - q) * (1 + -(q * u) + (-(q * u)) ^ 2) +
                q * (1 + (1 - q) * u + ((1 - q) * u) ^ 2) := by nlinarith
          _ = 1 + q * (1 - q) * u ^ 2 := hlin
          _ ≤ 1 + lam ^ 2 * c ^ 2 * q := by linarith
          _ ≤ Real.exp (lam ^ 2 * c ^ 2 * q) := by linarith [Real.add_one_le_exp (lam ^ 2 * c ^ 2 * q)]
      calc (1 - q) * (Real.exp (lam * (g S - bernExp E q g)) * Real.exp (-(q * u))) +
            q * (Real.exp (lam * (g S - bernExp E q g)) * Real.exp ((1 - q) * u))
          = ((1 - q) * Real.exp (-(q * u)) + q * Real.exp ((1 - q) * u)) *
              Real.exp (lam * (g S - bernExp E q g)) := by ring
        _ ≤ Real.exp (lam ^ 2 * c ^ 2 * q) * Real.exp (lam * (g S - bernExp E q g)) :=
            mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
    calc bernExp E q (fun S => (1 - q) * Real.exp (lam * (f S - bernExp (insert e E) q f)) +
            q * Real.exp (lam * (f (insert e S) - bernExp (insert e E) q f)))
        ≤ bernExp E q (fun S => Real.exp (lam ^ 2 * c ^ 2 * q) *
            Real.exp (lam * (g S - bernExp E q g))) := bernExp_le_bernExp hq0 hq1 hstep
      _ = Real.exp (lam ^ 2 * c ^ 2 * q) *
            bernExp E q (fun S => Real.exp (lam * (g S - bernExp E q g))) :=
          bernExp_mul_const E q _ _
      _ ≤ Real.exp (lam ^ 2 * c ^ 2 * q) * Real.exp (lam ^ 2 * c ^ 2 * q * (E.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih hglip) (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * c ^ 2 * q * ((insert e E).card : ℝ)) := by
          rw [← Real.exp_add, Finset.card_insert_of_notMem he]
          push_cast; ring

/-- Two-sided exponential tail inequality for Lipschitz functions of Bernoulli(`q`) subsets. -/
lemma bernProb_abs_ge_le [DecidableEq α] {E : Finset α} {q c V t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc : 0 < c) (hV : 0 < V) (ht : 0 < t)
    (hEV : q * (E.card : ℝ) ≤ V) (htV : t ≤ 2 * c * V)
    {f : Finset α → ℝ}
    (hlip : ∀ S ⊆ E, ∀ e ∈ E, e ∉ S → |f (insert e S) - f S| ≤ c) :
    ∑ S ∈ E.powerset.filter (fun S => t ≤ |f S - bernExp E q f|), bernWeight E q S ≤
      2 * Real.exp (- t ^ 2 / (4 * c ^ 2 * V)) := by
  set μ := bernExp E q f
  set lam := t / (2 * c ^ 2 * V)
  have hlam_pos : 0 < lam := by positivity
  have hlam_c : |lam| * c ≤ 1 := by
    rw [abs_of_pos hlam_pos]
    have h1 : lam * c = t / (2 * c * V) := by
      simp only [lam]; field_simp [hc.ne', hV.ne']
    rw [h1, div_le_one (by positivity)]
    exact htV
  have hone_side : ∀ sgn : ℝ, |sgn| = 1 →
      ∑ S ∈ E.powerset.filter (fun S => t ≤ sgn * (f S - μ)), bernWeight E q S ≤
        Real.exp (- t ^ 2 / (4 * c ^ 2 * V)) := by
    intro sgn hsgn
    have hslam : |sgn * lam| * c ≤ 1 := by
      rw [abs_mul, hsgn, one_mul]
      exact hlam_c
    have hmgf := bernExp_mgf_lipschitz hq0 hq1 hslam hlip
    have hmarkov : Real.exp (lam * t) *
        ∑ S ∈ E.powerset.filter (fun S => t ≤ sgn * (f S - μ)), bernWeight E q S ≤
        bernExp E q (fun S => Real.exp (sgn * lam * (f S - μ))) := by
      rw [Finset.mul_sum]
      calc ∑ S ∈ E.powerset.filter (fun S => t ≤ sgn * (f S - μ)),
              Real.exp (lam * t) * bernWeight E q S
          ≤ ∑ S ∈ E.powerset.filter (fun S => t ≤ sgn * (f S - μ)),
              bernWeight E q S * Real.exp (sgn * lam * (f S - μ)) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hge : t ≤ sgn * (f S - μ) := (Finset.mem_filter.mp hS).2
            have hexp : Real.exp (lam * t) ≤ Real.exp (sgn * lam * (f S - μ)) := by
              apply Real.exp_le_exp.mpr
              have : lam * t ≤ lam * (sgn * (f S - μ)) :=
                mul_le_mul_of_nonneg_left hge hlam_pos.le
              linarith
            have hw : 0 ≤ bernWeight E q S := bernWeight_nonneg hq0 hq1 S
            nlinarith
        _ ≤ ∑ S ∈ E.powerset, bernWeight E q S * Real.exp (sgn * lam * (f S - μ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro S _ _
            exact mul_nonneg (bernWeight_nonneg hq0 hq1 S) (Real.exp_pos _).le
    have hexp_le : (sgn * lam) ^ 2 * c ^ 2 * q * (E.card : ℝ) ≤ lam ^ 2 * c ^ 2 * V := by
      have hsgn2 : sgn ^ 2 = 1 := by
        have := sq_abs sgn
        rw [hsgn] at this
        linarith
      calc (sgn * lam) ^ 2 * c ^ 2 * q * (E.card : ℝ)
          = (lam ^ 2 * c ^ 2) * (q * (E.card : ℝ)) := by
            rw [mul_pow, hsgn2, one_mul]; ring
        _ ≤ (lam ^ 2 * c ^ 2) * V := mul_le_mul_of_nonneg_left hEV (by positivity)
        _ = lam ^ 2 * c ^ 2 * V := by ring
    have htot : Real.exp (lam * t) *
        ∑ S ∈ E.powerset.filter (fun S => t ≤ sgn * (f S - μ)), bernWeight E q S ≤
        Real.exp (lam ^ 2 * c ^ 2 * V) :=
      hmarkov.trans (hmgf.trans (Real.exp_le_exp.mpr hexp_le))
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * t))).mpr htot
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1
    simp only [lam]
    field_simp [hc.ne', hV.ne']
    ring
  have hsub : E.powerset.filter (fun S => t ≤ |f S - μ|) ⊆
      E.powerset.filter (fun S => t ≤ 1 * (f S - μ)) ∪
        E.powerset.filter (fun S => t ≤ (-1) * (f S - μ)) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSp, habs⟩
    rcases le_or_gt 0 (f S - μ) with hnn | hneg
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSp, by
        rw [abs_of_nonneg hnn] at habs; linarith⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSp, by
        rw [abs_of_neg hneg] at habs; linarith⟩)
  calc ∑ S ∈ E.powerset.filter (fun S => t ≤ |f S - μ|), bernWeight E q S
      ≤ ∑ S ∈ (E.powerset.filter (fun S => t ≤ 1 * (f S - μ)) ∪
          E.powerset.filter (fun S => t ≤ (-1) * (f S - μ))), bernWeight E q S :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => bernWeight_nonneg hq0 hq1 S
    _ ≤ (∑ S ∈ E.powerset.filter (fun S => t ≤ 1 * (f S - μ)), bernWeight E q S) +
        (∑ S ∈ E.powerset.filter (fun S => t ≤ (-1) * (f S - μ)), bernWeight E q S) := by
        have hiu := Finset.sum_union_inter
          (s₁ := E.powerset.filter (fun S => t ≤ 1 * (f S - μ)))
          (s₂ := E.powerset.filter (fun S => t ≤ (-1) * (f S - μ)))
          (f := bernWeight E q)
        have hnn : 0 ≤ ∑ S ∈ (E.powerset.filter (fun S => t ≤ 1 * (f S - μ)) ∩
            E.powerset.filter (fun S => t ≤ (-1) * (f S - μ))), bernWeight E q S :=
          Finset.sum_nonneg fun S _ => bernWeight_nonneg hq0 hq1 S
        linarith
    _ ≤ Real.exp (- t ^ 2 / (4 * c ^ 2 * V)) + Real.exp (- t ^ 2 / (4 * c ^ 2 * V)) :=
        add_le_add (hone_side 1 (by norm_num)) (hone_side (-1) (by norm_num))
    _ = 2 * Real.exp (- t ^ 2 / (4 * c ^ 2 * V)) := by ring

end BernoulliConcentration

section SingleRoundFirstMoments

lemma exp_neg_sub_two_sq_le {q : ℝ} (hq1 : q ≤ 1 / 2) :
    Real.exp (-q - 2 * q ^ 2) ≤ 1 - q := by
  have hmul : 1 ≤ (1 - q) * (1 + q + 2 * q ^ 2) := by nlinarith
  have hexp : 1 + q + 2 * q ^ 2 ≤ Real.exp (q + 2 * q ^ 2) := by
    linarith [Real.add_one_le_exp (q + 2 * q ^ 2)]
  have hprod : 1 ≤ (1 - q) * Real.exp (q + 2 * q ^ 2) := by
    have h1q : 0 ≤ 1 - q := by linarith
    exact hmul.trans (mul_le_mul_of_nonneg_left hexp h1q)
  have hpos := Real.exp_pos (-q - 2 * q ^ 2)
  have hmul2 := mul_le_mul_of_nonneg_right hprod hpos.le
  rw [one_mul, mul_assoc, ← Real.exp_add] at hmul2
  have h0 : q + 2 * q ^ 2 + (-q - 2 * q ^ 2) = 0 := by ring
  rw [h0, Real.exp_zero, mul_one] at hmul2
  exact hmul2

lemma one_sub_mul_le_pow {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * q ≤ (1 - q) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_mul_le_pow hq0 hq1 k
    have h1q : 0 ≤ 1 - q := by linarith
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg hk (sq_nonneg q)]

lemma pow_one_sub_diff_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ (1 - q) ^ a - (1 - q) ^ b ∧ (1 - q) ^ a - (1 - q) ^ b ≤ ((b - a : ℕ) : ℝ) * q := by
  have h1q : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  have hsplit : (1 - q) ^ b = (1 - q) ^ a * (1 - q) ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  rw [hsplit]
  have hpow_le1 : (1 - q) ^ a ≤ 1 := pow_le_one₀ h1q h1q1
  have hpow_b_le1 : (1 - q) ^ (b - a) ≤ 1 := pow_le_one₀ h1q h1q1
  have hpow_nn : 0 ≤ (1 - q) ^ a := pow_nonneg h1q a
  have hbern := one_sub_mul_le_pow hq0 hq1 (b - a)
  constructor
  · nlinarith
  · calc (1 - q) ^ a - (1 - q) ^ a * (1 - q) ^ (b - a)
        = (1 - q) ^ a * (1 - (1 - q) ^ (b - a)) := by ring
      _ ≤ 1 * (((b - a : ℕ) : ℝ) * q) := by
        apply mul_le_mul hpow_le1 (by linarith) (by linarith) zero_le_one
      _ = ((b - a : ℕ) : ℝ) * q := one_mul _

lemma pow_one_sub_approx {q α D η : ℝ} {m : ℕ}
    (hq : q = α / D) (hα0 : 0 < α) (hα1 : α ≤ 1 / 100) (hD : 1000 ≤ D)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hm : |(m : ℝ) - 4 * D| ≤ 4 * η * D + 4) :
    |(1 - q) ^ m - Real.exp (-4 * α)| ≤ Real.exp (-4 * α) * (5 * α * η + 15 / D) := by
  have hDpos : 0 < D := by linarith
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hq_le : q ≤ 1 / 100000 := by
    rw [hq, div_le_iff₀ hDpos]; linarith
  have hq12 : q ≤ 1 / 2 := by linarith
  have h1q_nn : 0 ≤ 1 - q := by linarith
  have hm_lo : 4 * D - 4 * η * D - 4 ≤ (m : ℝ) := by linarith [(abs_le.mp hm).1]
  have hm_hi : (m : ℝ) ≤ 4 * D + 4 * η * D + 4 := by linarith [(abs_le.mp hm).2]
  have hqm_lo : 4 * α - 4 * α * η - 4 * α / D ≤ q * (m : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hm_lo hq0
    have heq : q * (4 * D - 4 * η * D - 4) = 4 * α - 4 * α * η - 4 * α / D := by
      rw [hq]; field_simp [hDpos.ne']
    linarith
  have hqm_hi : q * (m : ℝ) ≤ 4 * α + 4 * α * η + 4 * α / D := by
    have hmul := mul_le_mul_of_nonneg_left hm_hi hq0
    have heq : q * (4 * D + 4 * η * D + 4) = 4 * α + 4 * α * η + 4 * α / D := by
      rw [hq]; field_simp [hDpos.ne']
    linarith
  have hupper : (1 - q) ^ m ≤ Real.exp (-4 * α) * (1 + (5 * α * η + 15 / D)) := by
    have h1 : (1 - q) ^ m ≤ Real.exp (- (q * (m : ℝ))) := by
      calc (1 - q) ^ m ≤ (Real.exp (-q)) ^ m := by
            apply pow_le_pow_left₀ h1q_nn
            linarith [Real.add_one_le_exp (-q)]
        _ = Real.exp ((m : ℝ) * (-q)) := (Real.exp_nat_mul (-q) m).symm
        _ = Real.exp (-(q * (m : ℝ))) := by ring_nf
    set x := 4 * α * η + 4 * α / D
    have hx_nn : 0 ≤ x := by positivity
    have hx_le : x ≤ 1 / 100 := by
      have h1 : 4 * α * η ≤ 4 * (1 / 100) * (1 / 20) := by nlinarith
      have h2 : 4 * α / D ≤ 4 * (1 / 100) / 1000 := by
        rw [div_le_div_iff₀ hDpos (by norm_num)]; linarith
      linarith
    have hexp_x : Real.exp x ≤ 1 + 5 * α * η + 15 / D := by
      have hb := exp_le_one_add_add_sq (show |x| ≤ 1 by rw [abs_of_nonneg hx_nn]; linarith)
      have hx2 : x ^ 2 ≤ x / 100 := by nlinarith only [hx_nn, hx_le]
      have h4a : 4 * α / D ≤ 1 / D := by
        rw [div_le_div_iff₀ hDpos hDpos]; nlinarith only [hα1, hDpos]
      have h1D : 0 ≤ 1 / D := by positivity
      have haη : 0 ≤ α * η := mul_nonneg hα0.le hη0
      have halg : 1 + 5 * α * η + 15 / D - (1 + x + x / 100) =
          (96 / 100) * (α * η) + (15 - 101 / 100 * (4 * α)) * (1 / D) := by
        simp only [x]; ring
      have hcoeff : 0 ≤ 15 - 101 / 100 * (4 * α) := by linarith only [hα1]
      have hnonneg : 0 ≤ (96 / 100) * (α * η) + (15 - 101 / 100 * (4 * α)) * (1 / D) := by
        nlinarith only [haη, h1D, hcoeff]
      linarith only [hb, hx2, halg, hnonneg]
    calc (1 - q) ^ m ≤ Real.exp (-(q * (m : ℝ))) := h1
      _ ≤ Real.exp (-4 * α + x) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-4 * α) * Real.exp x := Real.exp_add _ _
      _ ≤ Real.exp (-4 * α) * (1 + (5 * α * η + 15 / D)) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith
  have hlower : Real.exp (-4 * α) * (1 - (5 * α * η + 15 / D)) ≤ (1 - q) ^ m := by
    have h1 : Real.exp (-((q + 2 * q ^ 2) * (m : ℝ))) ≤ (1 - q) ^ m := by
      calc Real.exp (-((q + 2 * q ^ 2) * (m : ℝ)))
          = Real.exp ((m : ℝ) * (-q - 2 * q ^ 2)) := by ring_nf
        _ = (Real.exp (-q - 2 * q ^ 2)) ^ m := Real.exp_nat_mul _ m
        _ ≤ (1 - q) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_two_sq_le hq12) m
    have hm_le5 : (m : ℝ) ≤ 5 * D := by nlinarith
    have hq2m : 2 * q ^ 2 * (m : ℝ) ≤ 1 / D := by
      have h1 : 2 * q ^ 2 * (m : ℝ) ≤ 2 * (α / D) ^ 2 * (5 * D) := by
        rw [hq]; nlinarith [sq_nonneg (α / D)]
      have h2 : 2 * (α / D) ^ 2 * (5 * D) = 10 * α ^ 2 / D := by
        field_simp [hDpos.ne']; ring
      have h3 : 10 * α ^ 2 / D ≤ 1 / D := by
        have ha2 : 10 * α ^ 2 ≤ 1 := by nlinarith
        exact div_le_div_of_nonneg_right ha2 hDpos.le
      linarith
    set y := 4 * α * η + 4 * α / D + 1 / D
    have hy_le : y ≤ 5 * α * η + 15 / D := by
      have h1D : 0 ≤ 1 / D := by positivity
      have haη : 0 ≤ α * η := mul_nonneg hα0.le hη0
      have halg : (5 * α * η + 15 / D) - y = α * η + (14 - 4 * α) * (1 / D) := by
        simp only [y]; ring
      have hcoeff : 0 ≤ 14 - 4 * α := by linarith only [hα1]
      nlinarith only [halg, haη, h1D, hcoeff]
    calc Real.exp (-4 * α) * (1 - (5 * α * η + 15 / D))
        ≤ Real.exp (-4 * α) * (1 - y) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ Real.exp (-4 * α) * Real.exp (-y) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          linarith [Real.add_one_le_exp (-y)]
      _ = Real.exp (-4 * α - y) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-((q + 2 * q ^ 2) * (m : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ (1 - q) ^ m := h1
  rw [abs_le]
  constructor <;> linarith

/-- Active vertex subsets of the 4-partite toroidal hypergraph on `ZMod n`. -/
structure State (n : ℕ) where
  V : Fin 4 → Finset (ZMod n)

/-- Edges whose 4 coordinates all lie in the active vertex sets of `H`. -/
def State.edges {n : ℕ} [NeZero n] (H : State n) : Finset (ZMod n × ZMod n) :=
  Finset.univ.filter fun p => ∀ i : Fin 4, coord i p ∈ H.V i

/-- Removing all vertices covered by a matching `M`. -/
def State.removeMatching {n : ℕ} (H : State n) (M : Finset (ZMod n × ZMod n)) : State n where
  V := fun i => H.V i \ M.image (coord i)

lemma State.mem_edges {n : ℕ} [NeZero n] {H : State n} {p : ZMod n × ZMod n} :
    p ∈ H.edges ↔ ∀ i : Fin 4, coord i p ∈ H.V i := by
  simp [State.edges]

lemma State.card_removeMatching {n : ℕ} [NeZero n] {H : State n}
    {M : Finset (ZMod n × ZMod n)} (hM : IsMatching M) (hME : M ⊆ H.edges) (i : Fin 4) :
    ((H.removeMatching M).V i).card = (H.V i).card - M.card := by
  have hsub : M.image (coord i) ⊆ H.V i := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
    exact (State.mem_edges.mp (hME hm)) i
  have hinj : Set.InjOn (coord i) (↑M : Set (ZMod n × ZMod n)) := by
    intro p hp q hq hEq
    by_contra hne
    exact hM p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) hne i hEq
  rw [State.removeMatching, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_image_of_injOn hinj]

lemma State.deg_removeMatching_iso {n : ℕ} [NeZero n] {H : State n}
    {S : Finset (ZMod n × ZMod n)} {i : Fin 4} {x : ZMod n}
    (hx : x ∈ (H.removeMatching (iso S)).V i) :
    deg (H.removeMatching (iso S)).edges i x = survDeg H.edges S i x := by
  unfold deg survDeg
  congr 1
  ext p
  simp only [Finset.mem_filter, State.mem_edges, State.removeMatching, Finset.mem_sdiff,
    Finset.mem_image, not_exists, not_and]
  have hxV : x ∈ H.V i := (Finset.mem_sdiff.mp hx).1
  have hxM : ∀ m ∈ iso S, coord i m ≠ x := by
    intro m hm hEq
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨m, hm, hEq⟩)
  constructor
  · rintro ⟨hmem, hpi⟩
    refine ⟨fun j => (hmem j).1, hpi, ?_⟩
    intro j _ m hm
    exact (hmem j).2 m hm
  · rintro ⟨hmem, hpi, hsurv⟩
    refine ⟨fun j => ⟨hmem j, ?_⟩, hpi⟩
    intro m hm
    by_cases hji : j = i
    · subst hji; rw [hpi]; exact hxM m hm
    · exact hsurv j hji m hm

lemma State.edges_card_eq_sum_deg {n : ℕ} [NeZero n] (H : State n) (i : Fin 4) :
    H.edges.card = ∑ x ∈ H.V i, deg H.edges i x := by
  unfold deg
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨coord i p, (State.mem_edges.mp hp) i, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  · intro x _ y _ hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpx hpy
    exact hxy ((Finset.mem_filter.mp hpx).2.symm.trans (Finset.mem_filter.mp hpy).2)

/-- Edges of `E` incident to vertex `(j, u)`. -/
def inc {n : ℕ} (E : Finset (ZMod n × ZMod n)) (j : Fin 4) (u : ZMod n) :
    Finset (ZMod n × ZMod n) :=
  E.filter fun p => coord j p = u

lemma card_inc_eq {n : ℕ} (E : Finset (ZMod n × ZMod n)) (j : Fin 4) (u : ZMod n) :
    (inc E j u).card = deg E j u := rfl

lemma card_inc_inter_le {n : ℕ} (hodd : Odd n) (E : Finset (ZMod n × ZMod n))
    {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) (u₁ u₂ : ZMod n) :
    (inc E j₁ u₁ ∩ inc E j₂ u₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  have hp1 : coord j₁ p = u₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
  have hp2 : coord j₂ p = u₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2
  have hq1 : coord j₁ q = u₁ := (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).2
  have hq2 : coord j₂ q = u₂ := (Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2
  exact coord_linear hodd hj (hp1.trans hq1.symm) (hp2.trans hq2.symm)

/-- At most `4 * M` pairs in `inc E j₁ u₁ ×ˢ inc E j₂ u₂` fail to be `Disjoint4`. -/
lemma card_nonDisjoint_pairs_le {n : ℕ} (hodd : Odd n) (E : Finset (ZMod n × ZMod n))
    {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) (u₁ u₂ : ZMod n) {M : ℕ}
    (h1 : (inc E j₁ u₁).card ≤ M) (h2 : (inc E j₂ u₂).card ≤ M) :
    (((inc E j₁ u₁) ×ˢ (inc E j₂ u₂)).filter fun x => ¬ Disjoint4 x.1 x.2).card ≤ 4 * M := by
  let F₁ := inc E j₁ u₁
  let F₂ := inc E j₂ u₂
  let B : Fin 4 → Finset ((ZMod n × ZMod n) × (ZMod n × ZMod n)) :=
    fun k => (F₁ ×ˢ F₂).filter fun x => coord k x.1 = coord k x.2
  have hsub : ((F₁ ×ˢ F₂).filter fun x => ¬ Disjoint4 x.1 x.2) ⊆ Finset.univ.biUnion B := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxmem, hnd⟩
    have hex : ∃ k : Fin 4, coord k x.1 = coord k x.2 := by
      simpa [Disjoint4] using hnd
    rcases hex with ⟨k, hk⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, Finset.mem_filter.mpr ⟨hxmem, hk⟩⟩
  have hBk : ∀ k : Fin 4, (B k).card ≤ M := by
    intro k
    by_cases hkj : k = j₂
    · subst hkj
      have hinj : Set.InjOn Prod.snd
          (↑(B k) : Set ((ZMod n × ZMod n) × (ZMod n × ZMod n))) := by
        intro x hx y hy hEq
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have hx1 : x.1 ∈ F₁ := (Finset.mem_product.mp hx'.1).1
        have hx2 : x.2 ∈ F₂ := (Finset.mem_product.mp hx'.1).2
        have hy1 : y.1 ∈ F₁ := (Finset.mem_product.mp hy'.1).1
        have hy2 : y.2 ∈ F₂ := (Finset.mem_product.mp hy'.1).2
        have h1eq : x.1 = y.1 := coord_linear hodd hj
          ((Finset.mem_filter.mp hx1).2.trans (Finset.mem_filter.mp hy1).2.symm)
          ((hx'.2.trans (Finset.mem_filter.mp hx2).2).trans
            ((hy'.2.trans (Finset.mem_filter.mp hy2).2).symm))
        exact Prod.ext h1eq hEq
      have himg : (B k).image Prod.snd ⊆ F₂ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2
      calc (B k).card = ((B k).image Prod.snd).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ F₂.card := Finset.card_le_card himg
        _ ≤ M := h2
    · have hinj : Set.InjOn Prod.fst
          (↑(B k) : Set ((ZMod n × ZMod n) × (ZMod n × ZMod n))) := by
        intro x hx y hy hEq
        have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
        have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        have hx2 : x.2 ∈ F₂ := (Finset.mem_product.mp hx'.1).2
        have hy2 : y.2 ∈ F₂ := (Finset.mem_product.mp hy'.1).2
        have h2eq : x.2 = y.2 := coord_linear hodd (Ne.symm hkj)
          ((Finset.mem_filter.mp hx2).2.trans (Finset.mem_filter.mp hy2).2.symm)
          (hx'.2.symm.trans (by rw [hEq]; exact hy'.2))
        exact Prod.ext hEq h2eq
      have himg : (B k).image Prod.fst ⊆ F₁ := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
      calc (B k).card = ((B k).image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ F₁.card := Finset.card_le_card himg
        _ ≤ M := h1
  calc ((F₁ ×ˢ F₂).filter fun x => ¬ Disjoint4 x.1 x.2).card
      ≤ (Finset.univ.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ k : Fin 4, (B k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin 4, M := Finset.sum_le_sum fun k _ => hBk k
    _ = 4 * M := by simp

lemma prob_mem_iso {n : ℕ} {E : Finset (ZMod n × ZMod n)} (q : ℝ)
    {e : ZMod n × ZMod n} (he : e ∈ E) :
    bernExp E q (fun S => if e ∈ iso S then (1 : ℝ) else 0) =
      q * (1 - q) ^ (nbhd E e).card := by
  have hrew : ∀ S ∈ E.powerset,
      (if e ∈ iso S then (1 : ℝ) else 0) =
        (if ({e} : Finset _) ⊆ S ∧ Disjoint (nbhd E e) S then (1 : ℝ) else 0) := by
    intro S hS
    refine if_congr ?_ rfl rfl
    rw [mem_iso_iff_disjoint_nbhd (Finset.mem_powerset.mp hS), Finset.singleton_subset_iff]
  have hsum : bernExp E q (fun S => if e ∈ iso S then (1 : ℝ) else 0) =
      bernExp E q (fun S => if ({e} : Finset _) ⊆ S ∧ Disjoint (nbhd E e) S then 1 else 0) := by
    unfold bernExp
    exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
  rw [hsum]
  have hsubA : ({e} : Finset _) ⊆ E := Finset.singleton_subset_iff.mpr he
  have hsubB : nbhd E e ⊆ E := Finset.filter_subset _ _
  have hdisj : Disjoint ({e} : Finset _) (nbhd E e) := by
    rw [Finset.disjoint_singleton_left]
    intro h
    exact (Finset.mem_filter.mp h).2.1 rfl
  have hc := bernExp_cylinder hsubA hsubB hdisj q
  simpa using hc

lemma prob_mem_iso_pair {n : ℕ} {E : Finset (ZMod n × ZMod n)} (q : ℝ)
    {e₁ e₂ : ZMod n × ZMod n} (h1 : e₁ ∈ E) (h2 : e₂ ∈ E) (hd : Disjoint4 e₁ e₂) :
    bernExp E q (fun S => if e₁ ∈ iso S ∧ e₂ ∈ iso S then (1 : ℝ) else 0) =
      q ^ 2 * (1 - q) ^ (nbhd E e₁ ∪ nbhd E e₂).card := by
  have hne : e₁ ≠ e₂ := fun h => hd 0 (by rw [h])
  have hrew : ∀ S ∈ E.powerset,
      (if e₁ ∈ iso S ∧ e₂ ∈ iso S then (1 : ℝ) else 0) =
        (if ({e₁, e₂} : Finset _) ⊆ S ∧ Disjoint (nbhd E e₁ ∪ nbhd E e₂) S then 1 else 0) := by
    intro S hS
    refine if_congr ?_ rfl rfl
    have hSE := Finset.mem_powerset.mp hS
    rw [mem_iso_iff_disjoint_nbhd hSE, mem_iso_iff_disjoint_nbhd hSE,
      Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.disjoint_union_left]
    tauto
  have hsum : bernExp E q (fun S => if e₁ ∈ iso S ∧ e₂ ∈ iso S then (1 : ℝ) else 0) =
      bernExp E q (fun S => if ({e₁, e₂} : Finset _) ⊆ S ∧ Disjoint (nbhd E e₁ ∪ nbhd E e₂) S then 1 else 0) := by
    unfold bernExp
    exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
  rw [hsum]
  have hsubA : ({e₁, e₂} : Finset _) ⊆ E := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx2
    · exact h1
    · rw [Finset.mem_singleton.mp hx2]; exact h2
  have hsubB : nbhd E e₁ ∪ nbhd E e₂ ⊆ E :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisj : Disjoint ({e₁, e₂} : Finset _) (nbhd E e₁ ∪ nbhd E e₂) := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_insert.mp hxA with rfl | hx2
    · rcases Finset.mem_union.mp hxB with h | h
      · exact (Finset.mem_filter.mp h).2.1 rfl
      · exact (Finset.mem_filter.mp h).2.2 (fun i h => hd i h.symm)
    · rw [Finset.mem_singleton.mp hx2] at hxB
      rcases Finset.mem_union.mp hxB with h | h
      · exact (Finset.mem_filter.mp h).2.2 hd
      · exact (Finset.mem_filter.mp h).2.1 rfl
  have hc := bernExp_cylinder hsubA hsubB hdisj q
  rw [Finset.card_pair hne] at hc
  exact hc

lemma prob_mem_iso_triple {n : ℕ} {E : Finset (ZMod n × ZMod n)} (q : ℝ)
    {e₁ e₂ e₃ : ZMod n × ZMod n} (h1 : e₁ ∈ E) (h2 : e₂ ∈ E) (h3 : e₃ ∈ E)
    (h12 : Disjoint4 e₁ e₂) (h13 : Disjoint4 e₁ e₃) (h23 : Disjoint4 e₂ e₃) :
    bernExp E q (fun S => if e₁ ∈ iso S ∧ e₂ ∈ iso S ∧ e₃ ∈ iso S then (1 : ℝ) else 0) =
      q ^ 3 * (1 - q) ^ (nbhd E e₁ ∪ nbhd E e₂ ∪ nbhd E e₃).card := by
  have hne12 : e₁ ≠ e₂ := fun h => h12 0 (by rw [h])
  have hne13 : e₁ ≠ e₃ := fun h => h13 0 (by rw [h])
  have hne23 : e₂ ≠ e₃ := fun h => h23 0 (by rw [h])
  let A : Finset (ZMod n × ZMod n) := {e₁, e₂, e₃}
  let B : Finset (ZMod n × ZMod n) := nbhd E e₁ ∪ nbhd E e₂ ∪ nbhd E e₃
  have hrew : ∀ S ∈ E.powerset,
      (if e₁ ∈ iso S ∧ e₂ ∈ iso S ∧ e₃ ∈ iso S then (1 : ℝ) else 0) =
        (if A ⊆ S ∧ Disjoint B S then 1 else 0) := by
    intro S hS
    refine if_congr ?_ rfl rfl
    have hSE := Finset.mem_powerset.mp hS
    simp only [A, B, mem_iso_iff_disjoint_nbhd hSE, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.disjoint_union_left]
    tauto
  have hsum : bernExp E q (fun S => if e₁ ∈ iso S ∧ e₂ ∈ iso S ∧ e₃ ∈ iso S then (1 : ℝ) else 0) =
      bernExp E q (fun S => if A ⊆ S ∧ Disjoint B S then 1 else 0) := by
    unfold bernExp
    exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
  rw [hsum]
  have hsubA : A ⊆ E := by
    intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hsubB : B ⊆ E :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hxA
    simp only [B, Finset.mem_union] at hxB
    rcases hxA with rfl | rfl | rfl
    · rcases hxB with (h | h) | h
      · exact (Finset.mem_filter.mp h).2.1 rfl
      · exact (Finset.mem_filter.mp h).2.2 (fun i eq => h12 i eq.symm)
      · exact (Finset.mem_filter.mp h).2.2 (fun i eq => h13 i eq.symm)
    · rcases hxB with (h | h) | h
      · exact (Finset.mem_filter.mp h).2.2 h12
      · exact (Finset.mem_filter.mp h).2.1 rfl
      · exact (Finset.mem_filter.mp h).2.2 (fun i eq => h23 i eq.symm)
    · rcases hxB with (h | h) | h
      · exact (Finset.mem_filter.mp h).2.2 h13
      · exact (Finset.mem_filter.mp h).2.2 h23
      · exact (Finset.mem_filter.mp h).2.1 rfl
  have hc := bernExp_cylinder hsubA hsubB hdisj q
  have hcardA : A.card = 3 := by
    simp only [A]
    rw [Finset.card_insert_of_notMem, Finset.card_pair hne23]
    simp [hne12, hne13]
  rw [hcardA] at hc
  exact hc

lemma exp_S_card {n : ℕ} (E : Finset (ZMod n × ZMod n)) (q : ℝ) :
    bernExp E q (fun S => (S.card : ℝ)) = q * (E.card : ℝ) := by
  have hrew : ∀ S ∈ E.powerset,
      (S.card : ℝ) = ∑ e ∈ E, if ({e} : Finset _) ⊆ S ∧ Disjoint (∅ : Finset _) S then (1 : ℝ) else 0 := by
    intro S hS
    have hSE := Finset.mem_powerset.mp hS
    simp only [Finset.singleton_subset_iff, Finset.disjoint_empty_left, and_true,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSE]
  have h1 : bernExp E q (fun S => (S.card : ℝ)) =
      bernExp E q (fun S => ∑ e ∈ E, if ({e} : Finset _) ⊆ S ∧ Disjoint (∅ : Finset _) S then (1 : ℝ) else 0) := by
    unfold bernExp
    exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [hrew S hS]
  rw [h1, bernExp_finset_sum]
  calc ∑ e ∈ E, bernExp E q (fun S => if ({e} : Finset _) ⊆ S ∧ Disjoint (∅ : Finset _) S then (1 : ℝ) else 0)
      = ∑ _e ∈ E, q := by
        refine Finset.sum_congr rfl fun e he => ?_
        have hc := bernExp_cylinder (E := E) (A := {e}) (B := ∅)
          (Finset.singleton_subset_iff.mpr he) (Finset.empty_subset _) (Finset.disjoint_empty_right _) q
        simpa using hc
    _ = q * (E.card : ℝ) := by simp [mul_comm]

/-- Indicator of vertex `(j, u)` being covered by `iso S`. -/
def cov {n : ℕ} (S : Finset (ZMod n × ZMod n)) (j : Fin 4) (u : ZMod n) : Prop :=
  ∃ g ∈ iso S, coord j g = u

instance {n : ℕ} (S : Finset (ZMod n × ZMod n)) (j : Fin 4) (u : ZMod n) :
    Decidable (cov S j u) := by
  unfold cov; infer_instance

lemma cov_indicator_eq_sum {n : ℕ} {E S : Finset (ZMod n × ZMod n)} (hSE : S ⊆ E)
    (j : Fin 4) (u : ZMod n) :
    (if cov S j u then (1 : ℝ) else 0) =
      ∑ g ∈ inc E j u, if g ∈ iso S then (1 : ℝ) else 0 := by
  by_cases hc : cov S j u
  · rcases hc with ⟨g, hgIso, hgu⟩
    have hgInc : g ∈ inc E j u := Finset.mem_filter.mpr ⟨hSE (iso_subset S hgIso), hgu⟩
    rw [if_pos ⟨g, hgIso, hgu⟩, Finset.sum_eq_single g]
    · rw [if_pos hgIso]
    · intro g' hg' hne
      rw [if_neg]
      intro hg'Iso
      exact iso_isMatching S g hgIso g' hg'Iso hne.symm j (hgu.trans (Finset.mem_filter.mp hg').2.symm)
    · intro h; exact absurd hgInc h
  · rw [if_neg hc]
    symm
    refine Finset.sum_eq_zero fun g hg => ?_
    rw [if_neg]
    intro hgIso
    exact hc ⟨g, hgIso, (Finset.mem_filter.mp hg).2⟩

lemma prob_mem_iso_approx {n : ℕ} [NeZero n] (hodd : Odd n) {H : State n}
    {D η α : ℝ} (hD : 1000 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D)
    {e : ZMod n × ZMod n} (he : e ∈ H.edges) :
    |bernExp H.edges (α / D) (fun S => if e ∈ iso S then (1 : ℝ) else 0) -
        α * Real.exp (-4 * α) / D| ≤
      (α * Real.exp (-4 * α) / D) * (5 * α * η + 15 / D) := by
  rw [prob_mem_iso (α / D) he]
  have hnb : (nbhd H.edges e).card = ∑ i : Fin 4, (deg H.edges i (coord i e) - 1) :=
    card_nbhd_eq hodd he
  have hdeg_pos : ∀ i : Fin 4, 1 ≤ deg H.edges i (coord i e) := by
    intro i
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  have hm_eq : ((nbhd H.edges e).card : ℝ) = (∑ i : Fin 4, (deg H.edges i (coord i e) : ℝ)) - 4 := by
    rw [hnb]
    push_cast
    have : ∑ i : Fin 4, ((deg H.edges i (coord i e) - 1 : ℕ) : ℝ) =
        ∑ i : Fin 4, ((deg H.edges i (coord i e) : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sub (hdeg_pos i), Nat.cast_one]
    rw [this, Finset.sum_sub_distrib]
    simp
  have hm_approx : |((nbhd H.edges e).card : ℝ) - 4 * D| ≤ 4 * η * D + 4 := by
    have hsum : |(∑ i : Fin 4, (deg H.edges i (coord i e) : ℝ)) - 4 * D| ≤ 4 * η * D := by
      have h4 : (4 : ℝ) * D = ∑ _i : Fin 4, D := by simp
      rw [h4, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin 4, ((deg H.edges i (coord i e) : ℝ) - D)|
          ≤ ∑ i : Fin 4, |(deg H.edges i (coord i e) : ℝ) - D| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin 4, η * D := Finset.sum_le_sum fun i _ =>
            hdeg i (coord i e) ((State.mem_edges.mp he) i)
        _ = 4 * η * D := by simp [mul_assoc]
    rw [hm_eq]
    have htri : |((∑ i : Fin 4, (deg H.edges i (coord i e) : ℝ)) - 4) - 4 * D| =
        |((∑ i : Fin 4, (deg H.edges i (coord i e) : ℝ)) - 4 * D) + (-4)| := by ring_nf
    rw [htri]
    calc |((∑ i : Fin 4, (deg H.edges i (coord i e) : ℝ)) - 4 * D) + (-4)|
        ≤ |(∑ i : Fin 4, (deg H.edges i (coord i e) : ℝ)) - 4 * D| + |(-4 : ℝ)| := abs_add_le _ _
      _ ≤ 4 * η * D + 4 := by norm_num; linarith
  have hpow := pow_one_sub_approx rfl hα0 hα1 hD hη0 hη1 hm_approx
  have hq_pos : 0 < α / D := by positivity
  have heq : α / D * (1 - α / D) ^ (nbhd H.edges e).card - α * Real.exp (-4 * α) / D =
      (α / D) * ((1 - α / D) ^ (nbhd H.edges e).card - Real.exp (-4 * α)) := by ring
  rw [heq, abs_mul, abs_of_pos hq_pos]
  calc (α / D) * |(1 - α / D) ^ (nbhd H.edges e).card - Real.exp (-4 * α)|
      ≤ (α / D) * (Real.exp (-4 * α) * (5 * α * η + 15 / D)) :=
        mul_le_mul_of_nonneg_left hpow hq_pos.le
    _ = (α * Real.exp (-4 * α) / D) * (5 * α * η + 15 / D) := by ring

lemma exp_iso_card_approx {n : ℕ} [NeZero n] (hodd : Odd n) {H : State n}
    {N : ℕ} {D η α : ℝ} (hN : (H.V 0).card = N)
    (hD : 1000 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D) :
    |bernExp H.edges (α / D) (fun S => ((iso S).card : ℝ)) - (N : ℝ) * (α * Real.exp (-4 * α))| ≤
      (N : ℝ) * (α * Real.exp (-4 * α)) * ((1 + 6 * α) * η + 20 / D) := by
  set β := α * Real.exp (-4 * α)
  have hβ_pos : 0 < β := by positivity
  have hDpos : 0 < D := by linarith
  have hE_diff : |(H.edges.card : ℝ) - (N : ℝ) * D| ≤ η * (N : ℝ) * D := by
    rw [H.edges_card_eq_sum_deg 0]
    push_cast
    have hND : (N : ℝ) * D = ∑ _x ∈ H.V 0, D := by rw [Finset.sum_const, hN, nsmul_eq_mul]
    rw [hND, ← Finset.sum_sub_distrib]
    calc |∑ x ∈ H.V 0, ((deg H.edges 0 x : ℝ) - D)|
        ≤ ∑ x ∈ H.V 0, |(deg H.edges 0 x : ℝ) - D| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ H.V 0, η * D := Finset.sum_le_sum fun x hx => hdeg 0 x hx
      _ = η * (N : ℝ) * D := by rw [Finset.sum_const, hN, nsmul_eq_mul]; ring
  have hE_le : (H.edges.card : ℝ) ≤ (1 + η) * (N : ℝ) * D := by
    linarith [(abs_le.mp hE_diff).2]
  have hrew : bernExp H.edges (α / D) (fun S => ((iso S).card : ℝ)) =
      ∑ e ∈ H.edges, bernExp H.edges (α / D) (fun S => if e ∈ iso S then (1 : ℝ) else 0) := by
    rw [← bernExp_finset_sum]
    unfold bernExp
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    have hSE := Finset.mem_powerset.mp hS
    have hisoE : iso S ⊆ H.edges := (iso_subset S).trans hSE
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hisoE]
  rw [hrew]
  have hsplit : (∑ e ∈ H.edges, bernExp H.edges (α / D) (fun S => if e ∈ iso S then (1 : ℝ) else 0)) -
        (N : ℝ) * β =
      (∑ e ∈ H.edges, (bernExp H.edges (α / D) (fun S => if e ∈ iso S then (1 : ℝ) else 0) - β / D)) +
        ((H.edges.card : ℝ) - (N : ℝ) * D) * (β / D) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hDpos.ne']
    ring
  rw [hsplit]
  have hterm1 : |∑ e ∈ H.edges,
        (bernExp H.edges (α / D) (fun S => if e ∈ iso S then (1 : ℝ) else 0) - β / D)| ≤
      (H.edges.card : ℝ) * ((β / D) * (5 * α * η + 15 / D)) := by
    calc |∑ e ∈ H.edges, _|
        ≤ ∑ e ∈ H.edges, |bernExp H.edges (α / D) (fun S => if e ∈ iso S then (1 : ℝ) else 0) - β / D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ H.edges, (β / D) * (5 * α * η + 15 / D) :=
          Finset.sum_le_sum fun e he => prob_mem_iso_approx hodd hD hη0 hη1 hα0 hα1 hdeg he
      _ = (H.edges.card : ℝ) * ((β / D) * (5 * α * η + 15 / D)) := by simp
  have hterm2 : |((H.edges.card : ℝ) - (N : ℝ) * D) * (β / D)| ≤ (N : ℝ) * β * η := by
    rw [abs_mul, abs_of_pos (div_pos hβ_pos hDpos)]
    calc |(H.edges.card : ℝ) - (N : ℝ) * D| * (β / D)
        ≤ (η * (N : ℝ) * D) * (β / D) := mul_le_mul_of_nonneg_right hE_diff (by positivity)
      _ = (N : ℝ) * β * η := by field_simp [hDpos.ne']
  have hterm1' : (H.edges.card : ℝ) * ((β / D) * (5 * α * η + 15 / D)) ≤
      (N : ℝ) * β * ((1 + η) * (5 * α * η + 15 / D)) := by
    have hmul := mul_le_mul_of_nonneg_right hE_le (show 0 ≤ (β / D) * (5 * α * η + 15 / D) by positivity)
    have heq : ((1 + η) * (N : ℝ) * D) * ((β / D) * (5 * α * η + 15 / D)) =
        (N : ℝ) * β * ((1 + η) * (5 * α * η + 15 / D)) := by field_simp [hDpos.ne']
    linarith
  have hcomb : (1 + η) * (5 * α * η + 15 / D) + η ≤ (1 + 6 * α) * η + 20 / D := by
    have h1 : η * (5 * α * η) ≤ α * η := by
      have haη : 0 ≤ α * η := mul_nonneg hα0.le hη0
      nlinarith only [hη1, haη]
    have h1D : 0 ≤ 1 / D := by positivity
    have halg : ((1 + 6 * α) * η + 20 / D) - ((1 + η) * (5 * α * η + 15 / D) + η) =
        (α * η - η * (5 * α * η)) + (5 - 15 * η) * (1 / D) := by ring
    have h5 : 0 ≤ 5 - 15 * η := by linarith only [hη1]
    nlinarith only [halg, h1, h5, h1D]
  calc |(∑ e ∈ H.edges, _) + ((H.edges.card : ℝ) - (N : ℝ) * D) * (β / D)|
      ≤ |∑ e ∈ H.edges, _| + |((H.edges.card : ℝ) - (N : ℝ) * D) * (β / D)| := abs_add_le _ _
    _ ≤ (N : ℝ) * β * ((1 + η) * (5 * α * η + 15 / D)) + (N : ℝ) * β * η := by linarith
    _ = (N : ℝ) * β * ((1 + η) * (5 * α * η + 15 / D) + η) := by ring
    _ ≤ (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

lemma exp_cov1_approx {n : ℕ} [NeZero n] (hodd : Odd n) {H : State n}
    {D η α : ℝ} (hD : 1000 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D)
    {j : Fin 4} {u : ZMod n} (hu : u ∈ H.V j) :
    |bernExp H.edges (α / D) (fun S => if cov S j u then (1 : ℝ) else 0) -
        α * Real.exp (-4 * α)| ≤
      (α * Real.exp (-4 * α)) * ((1 + 6 * α) * η + 20 / D) := by
  set β := α * Real.exp (-4 * α)
  have hβ_pos : 0 < β := by positivity
  have hDpos : 0 < D := by linarith
  have hrew : bernExp H.edges (α / D) (fun S => if cov S j u then (1 : ℝ) else 0) =
      ∑ g ∈ inc H.edges j u, bernExp H.edges (α / D) (fun S => if g ∈ iso S then (1 : ℝ) else 0) := by
    rw [← bernExp_finset_sum]
    unfold bernExp
    exact Finset.sum_congr rfl fun S hS => by dsimp only; rw [cov_indicator_eq_sum (Finset.mem_powerset.mp hS)]
  rw [hrew]
  have hd_diff : |((inc H.edges j u).card : ℝ) - D| ≤ η * D := hdeg j u hu
  have hd_le : ((inc H.edges j u).card : ℝ) ≤ (1 + η) * D := by linarith [(abs_le.mp hd_diff).2]
  have hsplit : (∑ g ∈ inc H.edges j u,
        bernExp H.edges (α / D) (fun S => if g ∈ iso S then (1 : ℝ) else 0)) - β =
      (∑ g ∈ inc H.edges j u,
        (bernExp H.edges (α / D) (fun S => if g ∈ iso S then (1 : ℝ) else 0) - β / D)) +
        (((inc H.edges j u).card : ℝ) - D) * (β / D) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp [hDpos.ne']
    ring
  rw [hsplit]
  have hterm1 : |∑ g ∈ inc H.edges j u,
        (bernExp H.edges (α / D) (fun S => if g ∈ iso S then (1 : ℝ) else 0) - β / D)| ≤
      ((inc H.edges j u).card : ℝ) * ((β / D) * (5 * α * η + 15 / D)) := by
    calc |∑ g ∈ inc H.edges j u, _|
        ≤ ∑ g ∈ inc H.edges j u,
            |bernExp H.edges (α / D) (fun S => if g ∈ iso S then (1 : ℝ) else 0) - β / D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _g ∈ inc H.edges j u, (β / D) * (5 * α * η + 15 / D) :=
          Finset.sum_le_sum fun g hg =>
            prob_mem_iso_approx hodd hD hη0 hη1 hα0 hα1 hdeg (Finset.mem_filter.mp hg).1
      _ = ((inc H.edges j u).card : ℝ) * ((β / D) * (5 * α * η + 15 / D)) := by simp
  have hterm2 : |(((inc H.edges j u).card : ℝ) - D) * (β / D)| ≤ β * η := by
    rw [abs_mul, abs_of_pos (div_pos hβ_pos hDpos)]
    calc |((inc H.edges j u).card : ℝ) - D| * (β / D)
        ≤ (η * D) * (β / D) := mul_le_mul_of_nonneg_right hd_diff (by positivity)
      _ = β * η := by field_simp [hDpos.ne']
  have hterm1' : ((inc H.edges j u).card : ℝ) * ((β / D) * (5 * α * η + 15 / D)) ≤
      β * ((1 + η) * (5 * α * η + 15 / D)) := by
    have hmul := mul_le_mul_of_nonneg_right hd_le (show 0 ≤ (β / D) * (5 * α * η + 15 / D) by positivity)
    have heq : ((1 + η) * D) * ((β / D) * (5 * α * η + 15 / D)) =
        β * ((1 + η) * (5 * α * η + 15 / D)) := by field_simp [hDpos.ne']
    linarith
  have hcomb : (1 + η) * (5 * α * η + 15 / D) + η ≤ (1 + 6 * α) * η + 20 / D := by
    have h1 : η * (5 * α * η) ≤ α * η := by
      have haη : 0 ≤ α * η := mul_nonneg hα0.le hη0
      nlinarith only [hη1, haη]
    have h1D : 0 ≤ 1 / D := by positivity
    have halg : ((1 + 6 * α) * η + 20 / D) - ((1 + η) * (5 * α * η + 15 / D) + η) =
        (α * η - η * (5 * α * η)) + (5 - 15 * η) * (1 / D) := by ring
    have h5 : 0 ≤ 5 - 15 * η := by linarith only [hη1]
    nlinarith only [halg, h1, h5, h1D]
  calc |(∑ g ∈ inc H.edges j u, _) + (((inc H.edges j u).card : ℝ) - D) * (β / D)|
      ≤ |∑ g ∈ inc H.edges j u, _| + |(((inc H.edges j u).card : ℝ) - D) * (β / D)| := abs_add_le _ _
    _ ≤ β * ((1 + η) * (5 * α * η + 15 / D)) + β * η := by linarith
    _ = β * ((1 + η) * (5 * α * η + 15 / D) + η) := by ring
    _ ≤ β * ((1 + 6 * α) * η + 20 / D) := mul_le_mul_of_nonneg_left hcomb hβ_pos.le

lemma exp_cov2_approx {n : ℕ} [NeZero n] (hodd : Odd n) {H : State n}
    {D η α : ℝ} (hD : 1000 ≤ D) (_hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D)
    {j₁ j₂ : Fin 4} (hj : j₁ ≠ j₂) {u₁ u₂ : ZMod n} (hu₁ : u₁ ∈ H.V j₁) (hu₂ : u₂ ∈ H.V j₂) :
    |bernExp H.edges (α / D) (fun S => if cov S j₁ u₁ ∧ cov S j₂ u₂ then (1 : ℝ) else 0) -
        bernExp H.edges (α / D) (fun S => if cov S j₁ u₁ then (1 : ℝ) else 0) *
          bernExp H.edges (α / D) (fun S => if cov S j₂ u₂ then (1 : ℝ) else 0)| ≤
      10 / D := by
  set E := H.edges
  set q := α / D
  set F₁ := inc E j₁ u₁
  set F₂ := inc E j₂ u₂
  have hDpos : 0 < D := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    show α / D ≤ 1
    rw [div_le_one hDpos]; linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  have hF1_le : (F₁.card : ℝ) ≤ 2 * D := by
    have h1 : (F₁.card : ℝ) - D ≤ η * D := (abs_le.mp (hdeg j₁ u₁ hu₁)).2
    nlinarith only [h1, hη1, hD]
  have hF2_le : (F₂.card : ℝ) ≤ 2 * D := by
    have h1 : (F₂.card : ℝ) - D ≤ η * D := (abs_le.mp (hdeg j₂ u₂ hu₂)).2
    nlinarith only [h1, hη1, hD]
  let M : ℕ := ⌊2 * D⌋₊
  have hF1M : F₁.card ≤ M := Nat.le_floor hF1_le
  have hF2M : F₂.card ≤ M := Nat.le_floor hF2_le
  have hM_le : (M : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
  let p1 : (ZMod n × ZMod n) → ℝ := fun g =>
    bernExp E q (fun S => if g ∈ iso S then (1 : ℝ) else 0)
  let p2 : (ZMod n × ZMod n) × (ZMod n × ZMod n) → ℝ := fun x =>
    bernExp E q (fun S => if x.1 ∈ iso S ∧ x.2 ∈ iso S then (1 : ℝ) else 0)
  have hp1_bounds : ∀ g ∈ E, 0 ≤ p1 g ∧ p1 g ≤ q := by
    intro g hg
    dsimp only [p1]
    rw [prob_mem_iso q hg]
    refine ⟨by positivity, ?_⟩
    calc q * (1 - q) ^ (nbhd E g).card ≤ q * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h1q0 h1q1) hq0
      _ = q := mul_one q
  have hcov2_eq : bernExp E q (fun S => if cov S j₁ u₁ ∧ cov S j₂ u₂ then (1 : ℝ) else 0) =
      ∑ x ∈ F₁ ×ˢ F₂, p2 x := by
    rw [← bernExp_finset_sum]
    unfold bernExp
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    have hSE := Finset.mem_powerset.mp hS
    have h1 := cov_indicator_eq_sum hSE j₁ u₁
    have h2 := cov_indicator_eq_sum hSE j₂ u₂
    have hprod : (if cov S j₁ u₁ ∧ cov S j₂ u₂ then (1 : ℝ) else 0) =
        (if cov S j₁ u₁ then (1 : ℝ) else 0) * (if cov S j₂ u₂ then (1 : ℝ) else 0) := by
      by_cases c1 : cov S j₁ u₁ <;> by_cases c2 : cov S j₂ u₂ <;> simp [c1, c2]
    dsimp only
    rw [hprod, h1, h2, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
    by_cases m1 : g₁ ∈ iso S <;> by_cases m2 : g₂ ∈ iso S <;> simp [m1, m2]
  have hprod_eq :
      bernExp E q (fun S => if cov S j₁ u₁ then (1 : ℝ) else 0) *
        bernExp E q (fun S => if cov S j₂ u₂ then (1 : ℝ) else 0) =
      ∑ x ∈ F₁ ×ˢ F₂, p1 x.1 * p1 x.2 := by
    have h1 : bernExp E q (fun S => if cov S j₁ u₁ then (1 : ℝ) else 0) = ∑ g ∈ F₁, p1 g := by
      rw [← bernExp_finset_sum]
      unfold bernExp
      exact Finset.sum_congr rfl fun S hS => by
        dsimp only; rw [cov_indicator_eq_sum (Finset.mem_powerset.mp hS)]
    have h2 : bernExp E q (fun S => if cov S j₂ u₂ then (1 : ℝ) else 0) = ∑ g ∈ F₂, p1 g := by
      rw [← bernExp_finset_sum]
      unfold bernExp
      exact Finset.sum_congr rfl fun S hS => by
        dsimp only; rw [cov_indicator_eq_sum (Finset.mem_powerset.mp hS)]
    rw [h1, h2, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hcov2_eq, hprod_eq, ← Finset.sum_sub_distrib]
  let A_disj := (F₁ ×ˢ F₂).filter fun x => Disjoint4 x.1 x.2
  let A_eq := (F₁ ×ˢ F₂).filter fun x => x.1 = x.2
  let A_nd := (F₁ ×ˢ F₂).filter fun x => x.1 ≠ x.2 ∧ ¬ Disjoint4 x.1 x.2
  have hterm_disj : ∀ x ∈ A_disj, |p2 x - p1 x.1 * p1 x.2| ≤ 16 * q ^ 3 := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxmem, hdisj⟩
    have hx1 : x.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp hxmem).1).1
    have hx2 : x.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp hxmem).2).1
    dsimp only [p2, p1]
    rw [prob_mem_iso_pair q hx1 hx2 hdisj, prob_mem_iso q hx1, prob_mem_iso q hx2]
    have hmul : q * (1 - q) ^ (nbhd E x.1).card * (q * (1 - q) ^ (nbhd E x.2).card) =
        q ^ 2 * (1 - q) ^ ((nbhd E x.1).card + (nbhd E x.2).card) := by
      rw [pow_add]; ring
    rw [hmul, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg q)]
    have hle : (nbhd E x.1 ∪ nbhd E x.2).card ≤ (nbhd E x.1).card + (nbhd E x.2).card :=
      Finset.card_union_le _ _
    have hdiff := pow_one_sub_diff_le hq0 hq1 hle
    have hinter : (nbhd E x.1).card + (nbhd E x.2).card - (nbhd E x.1 ∪ nbhd E x.2).card =
        (nbhd E x.1 ∩ nbhd E x.2).card := by
      have hu := Finset.card_union_add_card_inter (nbhd E x.1) (nbhd E x.2)
      omega
    have h16 : ((nbhd E x.1 ∩ nbhd E x.2).card : ℝ) ≤ 16 := by
      exact_mod_cast card_inter_nbhd_le hodd E hdisj
    rw [abs_of_nonneg hdiff.1]
    have hstep : (1 - q) ^ (nbhd E x.1 ∪ nbhd E x.2).card -
        (1 - q) ^ ((nbhd E x.1).card + (nbhd E x.2).card) ≤ 16 * q := by
      calc _ ≤ (((nbhd E x.1).card + (nbhd E x.2).card - (nbhd E x.1 ∪ nbhd E x.2).card : ℕ) : ℝ) * q :=
            hdiff.2
        _ = ((nbhd E x.1 ∩ nbhd E x.2).card : ℝ) * q := by rw [hinter]
        _ ≤ 16 * q := mul_le_mul_of_nonneg_right h16 hq0
    calc q ^ 2 * _ ≤ q ^ 2 * (16 * q) := mul_le_mul_of_nonneg_left hstep (sq_nonneg q)
      _ = 16 * q ^ 3 := by ring
  have hterm_eq : ∀ x ∈ A_eq, |p2 x - p1 x.1 * p1 x.2| ≤ q := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxmem, hxe⟩
    have hx1 : x.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp hxmem).1).1
    have hp2_eq : p2 x = p1 x.1 := by
      dsimp only [p2, p1]
      rw [← hxe]
      unfold bernExp
      exact Finset.sum_congr rfl fun S _ => by simp
    rw [hp2_eq, ← hxe]
    have hb := hp1_bounds x.1 hx1
    have hnn : 0 ≤ p1 x.1 - p1 x.1 * p1 x.1 := by nlinarith
    rw [abs_of_nonneg hnn]
    nlinarith
  have hterm_nd : ∀ x ∈ A_nd, |p2 x - p1 x.1 * p1 x.2| ≤ q ^ 2 := by
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxmem, hne, hnd⟩
    have hx1 : x.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp hxmem).1).1
    have hx2 : x.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp hxmem).2).1
    have hp2_zero : p2 x = 0 := by
      dsimp only [p2]; unfold bernExp
      refine Finset.sum_eq_zero fun S _ => ?_
      dsimp only
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2⟩
      exact hnd (iso_isMatching S x.1 h1 x.2 h2 hne)
    rw [hp2_zero, zero_sub, abs_neg]
    have hb1 := hp1_bounds x.1 hx1
    have hb2 := hp1_bounds x.2 hx2
    rw [abs_of_nonneg (mul_nonneg hb1.1 hb2.1)]
    nlinarith only [hb1, hb2]
  have hcard_eq : A_eq.card ≤ 1 := by
    have hinj : Set.InjOn Prod.fst
        (↑A_eq : Set ((ZMod n × ZMod n) × (ZMod n × ZMod n))) := by
      intro x hx y hy hEq
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy' := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      exact Prod.ext hEq (hx'.symm.trans (hEq.trans hy'))
    have himg : A_eq.image Prod.fst ⊆ F₁ ∩ F₂ := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxmem, hxe⟩
      refine Finset.mem_inter.mpr ⟨(Finset.mem_product.mp hxmem).1, ?_⟩
      rw [hxe]; exact (Finset.mem_product.mp hxmem).2
    calc A_eq.card = (A_eq.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (F₁ ∩ F₂).card := Finset.card_le_card himg
      _ ≤ 1 := card_inc_inter_le hodd E hj u₁ u₂
  have hcard_nd : A_nd.card ≤ 4 * M := by
    have hsub : A_nd ⊆ (F₁ ×ˢ F₂).filter fun x => ¬ Disjoint4 x.1 x.2 := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hm, _, hnd⟩
      exact Finset.mem_filter.mpr ⟨hm, hnd⟩
    exact (Finset.card_le_card hsub).trans (card_nonDisjoint_pairs_le hodd E hj u₁ u₂ hF1M hF2M)
  have hsum_split : ∑ x ∈ F₁ ×ˢ F₂, |p2 x - p1 x.1 * p1 x.2| ≤
      (∑ x ∈ A_disj, |p2 x - p1 x.1 * p1 x.2|) +
      (∑ x ∈ A_eq, |p2 x - p1 x.1 * p1 x.2|) +
      (∑ x ∈ A_nd, |p2 x - p1 x.1 * p1 x.2|) := by
    have hsub : F₁ ×ˢ F₂ ⊆ (A_disj ∪ A_eq) ∪ A_nd := by
      intro x hx
      by_cases hd : Disjoint4 x.1 x.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hd⟩))
      · by_cases heq : x.1 = x.2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, heq⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, heq, hd⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => |p2 x - p1 x.1 * p1 x.2|)
      hsub (fun _ _ _ => abs_nonneg _)
    have h2 := Finset.sum_union_inter (s₁ := A_disj ∪ A_eq) (s₂ := A_nd)
      (f := fun x => |p2 x - p1 x.1 * p1 x.2|)
    have h3 := Finset.sum_union_inter (s₁ := A_disj) (s₂ := A_eq)
      (f := fun x => |p2 x - p1 x.1 * p1 x.2|)
    have hnn1 : 0 ≤ ∑ x ∈ (A_disj ∪ A_eq) ∩ A_nd, |p2 x - p1 x.1 * p1 x.2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnn2 : 0 ≤ ∑ x ∈ A_disj ∩ A_eq, |p2 x - p1 x.1 * p1 x.2| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [h1, h2, h3, hnn1, hnn2]
  have hs_disj : ∑ x ∈ A_disj, |p2 x - p1 x.1 * p1 x.2| ≤ 1 / D := by
    have hcard : (A_disj.card : ℝ) ≤ 4 * D ^ 2 := by
      have h1 : A_disj.card ≤ (F₁ ×ˢ F₂).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (A_disj.card : ℝ) ≤ (F₁.card : ℝ) * (F₂.card : ℝ) := by
        rw [Finset.card_product] at h1; exact_mod_cast h1
      nlinarith only [h2, hF1_le, hF2_le, hDpos]
    calc ∑ x ∈ A_disj, |p2 x - p1 x.1 * p1 x.2|
        ≤ ∑ _x ∈ A_disj, 16 * q ^ 3 := Finset.sum_le_sum hterm_disj
      _ = (A_disj.card : ℝ) * (16 * q ^ 3) := by simp
      _ ≤ (4 * D ^ 2) * (16 * (α / D) ^ 3) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 64 * α ^ 3 / D := by field_simp [hDpos.ne']; ring
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1, sq_nonneg α]) hDpos.le
  have hs_eq : ∑ x ∈ A_eq, |p2 x - p1 x.1 * p1 x.2| ≤ 1 / D := by
    calc ∑ x ∈ A_eq, |p2 x - p1 x.1 * p1 x.2|
        ≤ ∑ _x ∈ A_eq, q := Finset.sum_le_sum hterm_eq
      _ = (A_eq.card : ℝ) * q := by simp
      _ ≤ 1 * (α / D) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_eq) hq0
      _ ≤ 1 / D := by rw [one_mul]; exact div_le_div_of_nonneg_right (by linarith only [hα1]) hDpos.le
  have hs_nd : ∑ x ∈ A_nd, |p2 x - p1 x.1 * p1 x.2| ≤ 1 / D := by
    have hcard : (A_nd.card : ℝ) ≤ 8 * D := by
      have h1 : (A_nd.card : ℝ) ≤ 4 * (M : ℝ) := by exact_mod_cast hcard_nd
      linarith only [h1, hM_le]
    calc ∑ x ∈ A_nd, |p2 x - p1 x.1 * p1 x.2|
        ≤ ∑ _x ∈ A_nd, q ^ 2 := Finset.sum_le_sum hterm_nd
      _ = (A_nd.card : ℝ) * q ^ 2 := by simp
      _ ≤ (8 * D) * (α / D) ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg q)
      _ = 8 * α ^ 2 / D := by field_simp [hDpos.ne']
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1]) hDpos.le
  calc |∑ x ∈ F₁ ×ˢ F₂, (p2 x - p1 x.1 * p1 x.2)|
      ≤ ∑ x ∈ F₁ ×ˢ F₂, |p2 x - p1 x.1 * p1 x.2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 / D + 1 / D + 1 / D := by linarith only [hsum_split, hs_disj, hs_eq, hs_nd]
    _ = 3 / D := by ring
    _ ≤ 10 / D := div_le_div_of_nonneg_right (by norm_num) hDpos.le

lemma exp_cov3_approx {n : ℕ} [NeZero n] (hodd : Odd n) {H : State n}
    {D η α : ℝ} (hD : 1000 ≤ D) (_hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D)
    {j₁ j₂ j₃ : Fin 4} (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    {u₁ u₂ u₃ : ZMod n} (hu₁ : u₁ ∈ H.V j₁) (hu₂ : u₂ ∈ H.V j₂) (hu₃ : u₃ ∈ H.V j₃) :
    |bernExp H.edges (α / D) (fun S => if cov S j₁ u₁ ∧ cov S j₂ u₂ ∧ cov S j₃ u₃ then (1 : ℝ) else 0) -
        bernExp H.edges (α / D) (fun S => if cov S j₁ u₁ then (1 : ℝ) else 0) *
          bernExp H.edges (α / D) (fun S => if cov S j₂ u₂ then (1 : ℝ) else 0) *
          bernExp H.edges (α / D) (fun S => if cov S j₃ u₃ then (1 : ℝ) else 0)| ≤
      10 / D := by
  set E := H.edges
  set q := α / D
  set F₁ := inc E j₁ u₁
  set F₂ := inc E j₂ u₂
  set F₃ := inc E j₃ u₃
  have hDpos : 0 < D := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    show α / D ≤ 1
    rw [div_le_one hDpos]; linarith
  have h1q0 : 0 ≤ 1 - q := by linarith
  have h1q1 : 1 - q ≤ 1 := by linarith
  have hF1_le : (F₁.card : ℝ) ≤ 2 * D := by
    have h1 : (F₁.card : ℝ) - D ≤ η * D := (abs_le.mp (hdeg j₁ u₁ hu₁)).2
    nlinarith only [h1, hη1, hD]
  have hF2_le : (F₂.card : ℝ) ≤ 2 * D := by
    have h1 : (F₂.card : ℝ) - D ≤ η * D := (abs_le.mp (hdeg j₂ u₂ hu₂)).2
    nlinarith only [h1, hη1, hD]
  have hF3_le : (F₃.card : ℝ) ≤ 2 * D := by
    have h1 : (F₃.card : ℝ) - D ≤ η * D := (abs_le.mp (hdeg j₃ u₃ hu₃)).2
    nlinarith only [h1, hη1, hD]
  let M : ℕ := ⌊2 * D⌋₊
  have hF1M : F₁.card ≤ M := Nat.le_floor hF1_le
  have hF2M : F₂.card ≤ M := Nat.le_floor hF2_le
  have hF3M : F₃.card ≤ M := Nat.le_floor hF3_le
  have hM_le : (M : ℝ) ≤ 2 * D := Nat.floor_le (by positivity)
  let p1 : (ZMod n × ZMod n) → ℝ := fun g =>
    bernExp E q (fun S => if g ∈ iso S then (1 : ℝ) else 0)
  let p3 : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) → ℝ := fun t =>
    bernExp E q (fun S => if t.1.1 ∈ iso S ∧ t.1.2 ∈ iso S ∧ t.2 ∈ iso S then (1 : ℝ) else 0)
  have hp1_bounds : ∀ g ∈ E, 0 ≤ p1 g ∧ p1 g ≤ q := by
    intro g hg
    dsimp only [p1]; rw [prob_mem_iso q hg]
    refine ⟨by positivity, ?_⟩
    calc q * (1 - q) ^ (nbhd E g).card ≤ q * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ h1q0 h1q1) hq0
      _ = q := mul_one q
  have hp3_le_p1 : ∀ t, 0 ≤ p3 t ∧ (t.1.1 ∈ E → p3 t ≤ q) := by
    intro t
    constructor
    · dsimp only [p3]; unfold bernExp
      refine Finset.sum_nonneg fun S _ => ?_
      dsimp only
      exact mul_nonneg (bernWeight_nonneg hq0 hq1 S) (by split_ifs <;> norm_num)
    · intro h1
      have hle : p3 t ≤ p1 t.1.1 := by
        refine bernExp_le_bernExp hq0 hq1 fun S _ => ?_
        split_ifs <;> simp_all
      exact hle.trans (hp1_bounds t.1.1 h1).2
  have hp3_le_pair : ∀ g₁ g₂ g₃, g₁ ∈ E → g₂ ∈ E → Disjoint4 g₁ g₂ →
      p3 ((g₁, g₂), g₃) ≤ q ^ 2 := by
    intro g₁ g₂ g₃ hg1 hg2 hd
    have hle : p3 ((g₁, g₂), g₃) ≤
        bernExp E q (fun S => if g₁ ∈ iso S ∧ g₂ ∈ iso S then (1 : ℝ) else 0) := by
      refine bernExp_le_bernExp hq0 hq1 fun S _ => ?_
      split_ifs <;> simp_all
    rw [prob_mem_iso_pair q hg1 hg2 hd] at hle
    calc p3 ((g₁, g₂), g₃) ≤ q ^ 2 * (1 - q) ^ (nbhd E g₁ ∪ nbhd E g₂).card := hle
      _ ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h1q0 h1q1) (sq_nonneg q)
      _ = q ^ 2 := mul_one _
  have hcov3_eq :
      bernExp E q (fun S => if cov S j₁ u₁ ∧ cov S j₂ u₂ ∧ cov S j₃ u₃ then (1 : ℝ) else 0) =
      ∑ t ∈ (F₁ ×ˢ F₂) ×ˢ F₃, p3 t := by
    rw [← bernExp_finset_sum]
    unfold bernExp
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 1
    have hSE := Finset.mem_powerset.mp hS
    have h1 := cov_indicator_eq_sum hSE j₁ u₁
    have h2 := cov_indicator_eq_sum hSE j₂ u₂
    have h3 := cov_indicator_eq_sum hSE j₃ u₃
    have hprod : (if cov S j₁ u₁ ∧ cov S j₂ u₂ ∧ cov S j₃ u₃ then (1 : ℝ) else 0) =
        ((if cov S j₁ u₁ then (1 : ℝ) else 0) * (if cov S j₂ u₂ then (1 : ℝ) else 0)) *
          (if cov S j₃ u₃ then (1 : ℝ) else 0) := by
      by_cases c1 : cov S j₁ u₁ <;> by_cases c2 : cov S j₂ u₂ <;> by_cases c3 : cov S j₃ u₃ <;>
        simp [c1, c2, c3]
    dsimp only
    rw [hprod, h1, h2, h3, Finset.sum_mul_sum]
    symm
    rw [Finset.sum_product, Finset.sum_product]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₃ _ => ?_
    by_cases m1 : g₁ ∈ iso S <;> by_cases m2 : g₂ ∈ iso S <;> by_cases m3 : g₃ ∈ iso S <;>
      simp [m1, m2, m3]
  have hprod_eq :
      bernExp E q (fun S => if cov S j₁ u₁ then (1 : ℝ) else 0) *
        bernExp E q (fun S => if cov S j₂ u₂ then (1 : ℝ) else 0) *
        bernExp E q (fun S => if cov S j₃ u₃ then (1 : ℝ) else 0) =
      ∑ t ∈ (F₁ ×ˢ F₂) ×ˢ F₃, p1 t.1.1 * p1 t.1.2 * p1 t.2 := by
    have h1 : bernExp E q (fun S => if cov S j₁ u₁ then (1 : ℝ) else 0) = ∑ g ∈ F₁, p1 g := by
      rw [← bernExp_finset_sum]; unfold bernExp
      exact Finset.sum_congr rfl fun S hS => by
        dsimp only; rw [cov_indicator_eq_sum (Finset.mem_powerset.mp hS)]
    have h2 : bernExp E q (fun S => if cov S j₂ u₂ then (1 : ℝ) else 0) = ∑ g ∈ F₂, p1 g := by
      rw [← bernExp_finset_sum]; unfold bernExp
      exact Finset.sum_congr rfl fun S hS => by
        dsimp only; rw [cov_indicator_eq_sum (Finset.mem_powerset.mp hS)]
    have h3 : bernExp E q (fun S => if cov S j₃ u₃ then (1 : ℝ) else 0) = ∑ g ∈ F₃, p1 g := by
      rw [← bernExp_finset_sum]; unfold bernExp
      exact Finset.sum_congr rfl fun S hS => by
        dsimp only; rw [cov_indicator_eq_sum (Finset.mem_powerset.mp hS)]
    rw [h1, h2, h3, Finset.sum_mul_sum, ← Finset.sum_product',
      Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hcov3_eq, hprod_eq, ← Finset.sum_sub_distrib]
  let U := (F₁ ×ˢ F₂) ×ˢ F₃
  let T_disj := U.filter fun t => Disjoint4 t.1.1 t.1.2 ∧ Disjoint4 t.1.1 t.2 ∧ Disjoint4 t.1.2 t.2
  let T_allEq := U.filter fun t => t.1.1 = t.1.2 ∧ t.1.2 = t.2
  let T_eq12 := U.filter fun t => t.1.1 = t.1.2 ∧ t.1.1 ≠ t.2
  let T_eq13 := U.filter fun t => t.1.1 = t.2 ∧ t.1.1 ≠ t.1.2
  let T_eq23 := U.filter fun t => t.1.2 = t.2 ∧ t.1.1 ≠ t.1.2
  let T_nd := U.filter fun t =>
    t.1.1 ≠ t.1.2 ∧ t.1.1 ≠ t.2 ∧ t.1.2 ≠ t.2 ∧
      ¬ (Disjoint4 t.1.1 t.1.2 ∧ Disjoint4 t.1.1 t.2 ∧ Disjoint4 t.1.2 t.2)
  have hterm_disj : ∀ t ∈ T_disj, |p3 t - p1 t.1.1 * p1 t.1.2 * p1 t.2| ≤ 48 * q ^ 4 := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htmem, hd12, hd13, hd23⟩
    have ht1 : t.1.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htmem).1).1).1
    have ht2 : t.1.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htmem).1).2).1
    have ht3 : t.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp htmem).2).1
    dsimp only [p3, p1]
    rw [prob_mem_iso_triple q ht1 ht2 ht3 hd12 hd13 hd23,
      prob_mem_iso q ht1, prob_mem_iso q ht2, prob_mem_iso q ht3]
    have hmul : q * (1 - q) ^ (nbhd E t.1.1).card * (q * (1 - q) ^ (nbhd E t.1.2).card) *
          (q * (1 - q) ^ (nbhd E t.2).card) =
        q ^ 3 * (1 - q) ^ ((nbhd E t.1.1).card + (nbhd E t.1.2).card + (nbhd E t.2).card) := by
      rw [pow_add, pow_add]; ring
    rw [hmul, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ q ^ 3)]
    have hle : (nbhd E t.1.1 ∪ nbhd E t.1.2 ∪ nbhd E t.2).card ≤
        (nbhd E t.1.1).card + (nbhd E t.1.2).card + (nbhd E t.2).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hdiff := pow_one_sub_diff_le hq0 hq1 hle
    have h48_nat : (nbhd E t.1.1).card + (nbhd E t.1.2).card + (nbhd E t.2).card -
        (nbhd E t.1.1 ∪ nbhd E t.1.2 ∪ nbhd E t.2).card ≤ 48 := by
      have hu1 := Finset.card_union_add_card_inter (nbhd E t.1.1 ∪ nbhd E t.1.2) (nbhd E t.2)
      have hu2 := Finset.card_union_add_card_inter (nbhd E t.1.1) (nbhd E t.1.2)
      have hi12 := card_inter_nbhd_le hodd E hd12
      have hi13 := card_inter_nbhd_le hodd E hd13
      have hi23 := card_inter_nbhd_le hodd E hd23
      have hsub_i : (nbhd E t.1.1 ∪ nbhd E t.1.2) ∩ nbhd E t.2 ⊆
          (nbhd E t.1.1 ∩ nbhd E t.2) ∪ (nbhd E t.1.2 ∩ nbhd E t.2) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx12, hx3⟩
        rcases Finset.mem_union.mp hx12 with hx1 | hx2
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx1, hx3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx2, hx3⟩)
      have hi_u : ((nbhd E t.1.1 ∪ nbhd E t.1.2) ∩ nbhd E t.2).card ≤ 32 :=
        (Finset.card_le_card hsub_i).trans ((Finset.card_union_le _ _).trans (by omega))
      omega
    rw [abs_of_nonneg hdiff.1]
    have hstep : (1 - q) ^ (nbhd E t.1.1 ∪ nbhd E t.1.2 ∪ nbhd E t.2).card -
        (1 - q) ^ ((nbhd E t.1.1).card + (nbhd E t.1.2).card + (nbhd E t.2).card) ≤ 48 * q := by
      calc _ ≤ (((nbhd E t.1.1).card + (nbhd E t.1.2).card + (nbhd E t.2).card -
            (nbhd E t.1.1 ∪ nbhd E t.1.2 ∪ nbhd E t.2).card : ℕ) : ℝ) * q := hdiff.2
        _ ≤ 48 * q := mul_le_mul_of_nonneg_right (by exact_mod_cast h48_nat) hq0
    calc q ^ 3 * _ ≤ q ^ 3 * (48 * q) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 48 * q ^ 4 := by ring
  have hterm_allEq : ∀ t ∈ T_allEq, |p3 t - p1 t.1.1 * p1 t.1.2 * p1 t.2| ≤ q := by
    intro t ht
    have htmem := (Finset.mem_filter.mp ht).1
    have ht1 : t.1.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htmem).1).1).1
    have ht2 : t.1.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htmem).1).2).1
    have ht3 : t.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp htmem).2).1
    have h3b := hp3_le_p1 t
    have h1b := hp1_bounds t.1.1 ht1
    have h2b := hp1_bounds t.1.2 ht2
    have h3b' := hp1_bounds t.2 ht3
    have hprod_le : p1 t.1.1 * p1 t.1.2 * p1 t.2 ≤ q := by
      have h12_le : p1 t.1.1 * p1 t.1.2 ≤ q * 1 :=
        mul_le_mul h1b.2 (h2b.2.trans hq1) h2b.1 hq0
      have h123_le : p1 t.1.1 * p1 t.1.2 * p1 t.2 ≤ (q * 1) * 1 :=
        mul_le_mul h12_le (h3b'.2.trans hq1) h3b'.1 (mul_nonneg hq0 zero_le_one)
      linarith only [h123_le]
    have hprod_nn : 0 ≤ p1 t.1.1 * p1 t.1.2 * p1 t.2 :=
      mul_nonneg (mul_nonneg h1b.1 h2b.1) h3b'.1
    rw [abs_le]
    have h3u := h3b.2 ht1
    constructor <;> linarith only [h3b.1, h3u, hprod_le, hprod_nn]
  have hterm_twoEq : ∀ t ∈ U, (t.1.1 ≠ t.2 ∨ t.1.1 ≠ t.1.2) →
      |p3 t - p1 t.1.1 * p1 t.1.2 * p1 t.2| ≤ q ^ 2 := by
    intro t ht hne
    have ht1 : t.1.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).1).1
    have ht2 : t.1.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).1).2).1
    have ht3 : t.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp ht).2).1
    have h1b := hp1_bounds t.1.1 ht1
    have h2b := hp1_bounds t.1.2 ht2
    have h3b := hp1_bounds t.2 ht3
    have hp3_le : p3 t ≤ q ^ 2 := by
      rcases hne with h13ne | h12ne
      · by_cases hd : Disjoint4 t.1.1 t.2
        · have hle : p3 t ≤ bernExp E q (fun S => if t.1.1 ∈ iso S ∧ t.2 ∈ iso S then (1 : ℝ) else 0) := by
            refine bernExp_le_bernExp hq0 hq1 fun S _ => ?_
            split_ifs <;> simp_all
          rw [prob_mem_iso_pair q ht1 ht3 hd] at hle
          calc p3 t ≤ q ^ 2 * (1 - q) ^ (nbhd E t.1.1 ∪ nbhd E t.2).card := hle
            _ ≤ q ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h1q0 h1q1) (sq_nonneg q)
            _ = q ^ 2 := mul_one _
        · have hz : p3 t = 0 := by
            dsimp only [p3]; unfold bernExp
            refine Finset.sum_eq_zero fun S _ => ?_
            dsimp only
            rw [if_neg, mul_zero]
            rintro ⟨h1, _, h3⟩
            exact hd (iso_isMatching S t.1.1 h1 t.2 h3 h13ne)
          rw [hz]; exact sq_nonneg q
      · by_cases hd : Disjoint4 t.1.1 t.1.2
        · exact hp3_le_pair t.1.1 t.1.2 t.2 ht1 ht2 hd
        · have hz : p3 t = 0 := by
            dsimp only [p3]; unfold bernExp
            refine Finset.sum_eq_zero fun S _ => ?_
            dsimp only
            rw [if_neg, mul_zero]
            rintro ⟨h1, h2, _⟩
            exact hd (iso_isMatching S t.1.1 h1 t.1.2 h2 h12ne)
          rw [hz]; exact sq_nonneg q
    have hprod_le : p1 t.1.1 * p1 t.1.2 * p1 t.2 ≤ q ^ 2 := by
      have h12_le : p1 t.1.1 * p1 t.1.2 ≤ q * q := mul_le_mul h1b.2 h2b.2 h2b.1 hq0
      have h123_le : p1 t.1.1 * p1 t.1.2 * p1 t.2 ≤ (q * q) * 1 :=
        mul_le_mul h12_le (h3b.2.trans hq1) h3b.1 (mul_nonneg hq0 hq0)
      linarith only [h123_le, show (q * q) * 1 = q ^ 2 by ring]
    have hprod_nn : 0 ≤ p1 t.1.1 * p1 t.1.2 * p1 t.2 :=
      mul_nonneg (mul_nonneg h1b.1 h2b.1) h3b.1
    rw [abs_le]
    have h3nn := (hp3_le_p1 t).1
    constructor <;> linarith only [h3nn, hp3_le, hprod_le, hprod_nn]
  have hterm_nd : ∀ t ∈ T_nd, |p3 t - p1 t.1.1 * p1 t.1.2 * p1 t.2| ≤ q ^ 3 := by
    intro t ht
    rcases Finset.mem_filter.mp ht with ⟨htmem, hne12, hne13, hne23, hnd⟩
    have ht1 : t.1.1 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htmem).1).1).1
    have ht2 : t.1.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp htmem).1).2).1
    have ht3 : t.2 ∈ E := (Finset.mem_filter.mp (Finset.mem_product.mp htmem).2).1
    have hz : p3 t = 0 := by
      dsimp only [p3]; unfold bernExp
      refine Finset.sum_eq_zero fun S _ => ?_
      dsimp only
      rw [if_neg, mul_zero]
      rintro ⟨h1, h2, h3⟩
      exact hnd ⟨iso_isMatching S t.1.1 h1 t.1.2 h2 hne12,
        iso_isMatching S t.1.1 h1 t.2 h3 hne13,
        iso_isMatching S t.1.2 h2 t.2 h3 hne23⟩
    rw [hz, zero_sub, abs_neg]
    have h1b := hp1_bounds t.1.1 ht1
    have h2b := hp1_bounds t.1.2 ht2
    have h3b := hp1_bounds t.2 ht3
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg h1b.1 h2b.1) h3b.1)]
    calc p1 t.1.1 * p1 t.1.2 * p1 t.2 ≤ q * q * q := by
          apply mul_le_mul _ h3b.2 h3b.1 (mul_nonneg hq0 hq0)
          exact mul_le_mul h1b.2 h2b.2 h2b.1 hq0
      _ = q ^ 3 := by ring
  have hcard_allEq : T_allEq.card ≤ 1 := by
    have hinj : Set.InjOn (fun t : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) => t.1.1)
        (↑T_allEq : Set _) := by
      intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      exact Prod.ext (Prod.ext hEq (ha'.1.symm.trans (hEq.trans hb'.1)))
        ((ha'.1.trans ha'.2).symm.trans (hEq.trans (hb'.1.trans hb'.2)))
    have himg : T_allEq.image (fun t => t.1.1) ⊆ F₁ ∩ F₂ := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htm, h1, _⟩
      refine Finset.mem_inter.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp htm).1).1, ?_⟩
      rw [h1]; exact (Finset.mem_product.mp (Finset.mem_product.mp htm).1).2
    calc T_allEq.card = (T_allEq.image (fun t => t.1.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (F₁ ∩ F₂).card := Finset.card_le_card himg
      _ ≤ 1 := card_inc_inter_le hodd E h12 u₁ u₂
  have hcard_eq12 : T_eq12.card ≤ M := by
    have hinj : Set.InjOn (fun t : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) => (t.1.1, t.2))
        (↑T_eq12 : Set _) := by
      intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
      rcases Prod.mk.inj hEq with ⟨h1, h3⟩
      exact Prod.ext (Prod.ext h1 (ha'.symm.trans (h1.trans hb'))) h3
    have himg : T_eq12.image (fun t => (t.1.1, t.2)) ⊆ (F₁ ∩ F₂) ×ˢ F₃ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htm, h1, _⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_product.mp htm).1).1, ?_⟩,
        (Finset.mem_product.mp htm).2⟩
      rw [h1]; exact (Finset.mem_product.mp (Finset.mem_product.mp htm).1).2
    calc T_eq12.card = (T_eq12.image (fun t => (t.1.1, t.2))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((F₁ ∩ F₂) ×ˢ F₃).card := Finset.card_le_card himg
      _ = (F₁ ∩ F₂).card * F₃.card := Finset.card_product _ _
      _ ≤ 1 * M := Nat.mul_le_mul (card_inc_inter_le hodd E h12 u₁ u₂) hF3M
      _ = M := one_mul M
  have hcard_eq13 : T_eq13.card ≤ M := by
    have hinj : Set.InjOn (fun t : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) => (t.1.1, t.1.2))
        (↑T_eq13 : Set _) := by
      intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (Prod.ext h1 h2) (ha'.symm.trans (h1.trans hb'))
    have himg : T_eq13.image (fun t => (t.1.1, t.1.2)) ⊆ (F₁ ∩ F₃) ×ˢ F₂ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htm, h1, _⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_product.mp htm).1).1, ?_⟩,
        (Finset.mem_product.mp (Finset.mem_product.mp htm).1).2⟩
      rw [h1]; exact (Finset.mem_product.mp htm).2
    calc T_eq13.card = (T_eq13.image (fun t => (t.1.1, t.1.2))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((F₁ ∩ F₃) ×ˢ F₂).card := Finset.card_le_card himg
      _ = (F₁ ∩ F₃).card * F₂.card := Finset.card_product _ _
      _ ≤ 1 * M := Nat.mul_le_mul (card_inc_inter_le hodd E h13 u₁ u₃) hF2M
      _ = M := one_mul M
  have hcard_eq23 : T_eq23.card ≤ M := by
    have hinj : Set.InjOn (fun t : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) => (t.1.2, t.1.1))
        (↑T_eq23 : Set _) := by
      intro a ha b hb hEq
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.1
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
      rcases Prod.mk.inj hEq with ⟨h2, h1⟩
      exact Prod.ext (Prod.ext h1 h2) (ha'.symm.trans (h2.trans hb'))
    have himg : T_eq23.image (fun t => (t.1.2, t.1.1)) ⊆ (F₂ ∩ F₃) ×ˢ F₁ := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
      rcases Finset.mem_filter.mp ht with ⟨htm, h2, _⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_inter.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_product.mp htm).1).2, ?_⟩,
        (Finset.mem_product.mp (Finset.mem_product.mp htm).1).1⟩
      rw [h2]; exact (Finset.mem_product.mp htm).2
    calc T_eq23.card = (T_eq23.image (fun t => (t.1.2, t.1.1))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((F₂ ∩ F₃) ×ˢ F₁).card := Finset.card_le_card himg
      _ = (F₂ ∩ F₃).card * F₁.card := Finset.card_product _ _
      _ ≤ 1 * M := Nat.mul_le_mul (card_inc_inter_le hodd E h23 u₂ u₃) hF1M
      _ = M := one_mul M
  have hcard_nd : T_nd.card ≤ 12 * M ^ 2 := by
    let B12 := U.filter fun t => ¬ Disjoint4 t.1.1 t.1.2
    let B13 := U.filter fun t => ¬ Disjoint4 t.1.1 t.2
    let B23 := U.filter fun t => ¬ Disjoint4 t.1.2 t.2
    have hsub : T_nd ⊆ B12 ∪ B13 ∪ B23 := by
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htm, _, _, _, hnd⟩
      by_cases h1 : Disjoint4 t.1.1 t.1.2
      · by_cases h2 : Disjoint4 t.1.1 t.2
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htm, fun h3 => hnd ⟨h1, h2, h3⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htm, h2⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htm, h1⟩))
    have hB12 : B12.card ≤ 4 * M ^ 2 := by
      have hsub12 : B12 ⊆ ((F₁ ×ˢ F₂).filter fun x => ¬ Disjoint4 x.1 x.2) ×ˢ F₃ := by
        intro t ht
        rcases Finset.mem_filter.mp ht with ⟨htm, hnd⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp htm).1, hnd⟩,
          (Finset.mem_product.mp htm).2⟩
      calc B12.card ≤ (((F₁ ×ˢ F₂).filter fun x => ¬ Disjoint4 x.1 x.2) ×ˢ F₃).card :=
            Finset.card_le_card hsub12
        _ = ((F₁ ×ˢ F₂).filter fun x => ¬ Disjoint4 x.1 x.2).card * F₃.card := Finset.card_product _ _
        _ ≤ (4 * M) * M := Nat.mul_le_mul (card_nonDisjoint_pairs_le hodd E h12 u₁ u₂ hF1M hF2M) hF3M
        _ = 4 * M ^ 2 := by ring
    have hB13 : B13.card ≤ 4 * M ^ 2 := by
      let φ : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) →
          ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) :=
        fun t => ((t.1.1, t.2), t.1.2)
      have hinj : Function.Injective φ := fun a b h => by
        simp only [φ, Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.1 h.2) h.1.2
      have himg : B13.image φ ⊆ ((F₁ ×ˢ F₃).filter fun x => ¬ Disjoint4 x.1 x.2) ×ˢ F₂ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨htm, hnd⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp htm).1).1,
            (Finset.mem_product.mp htm).2⟩, hnd⟩,
          (Finset.mem_product.mp (Finset.mem_product.mp htm).1).2⟩
      calc B13.card = (B13.image φ).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (((F₁ ×ˢ F₃).filter fun x => ¬ Disjoint4 x.1 x.2) ×ˢ F₂).card := Finset.card_le_card himg
        _ = ((F₁ ×ˢ F₃).filter fun x => ¬ Disjoint4 x.1 x.2).card * F₂.card := Finset.card_product _ _
        _ ≤ (4 * M) * M := Nat.mul_le_mul (card_nonDisjoint_pairs_le hodd E h13 u₁ u₃ hF1M hF3M) hF2M
        _ = 4 * M ^ 2 := by ring
    have hB23 : B23.card ≤ 4 * M ^ 2 := by
      let φ : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) →
          ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) :=
        fun t => ((t.1.2, t.2), t.1.1)
      have hinj : Function.Injective φ := fun a b h => by
        simp only [φ, Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.2 h.1.1) h.1.2
      have himg : B23.image φ ⊆ ((F₂ ×ˢ F₃).filter fun x => ¬ Disjoint4 x.1 x.2) ×ˢ F₁ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨htm, hnd⟩
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_product.mp htm).1).2,
            (Finset.mem_product.mp htm).2⟩, hnd⟩,
          (Finset.mem_product.mp (Finset.mem_product.mp htm).1).1⟩
      calc B23.card = (B23.image φ).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (((F₂ ×ˢ F₃).filter fun x => ¬ Disjoint4 x.1 x.2) ×ˢ F₁).card := Finset.card_le_card himg
        _ = ((F₂ ×ˢ F₃).filter fun x => ¬ Disjoint4 x.1 x.2).card * F₁.card := Finset.card_product _ _
        _ ≤ (4 * M) * M := Nat.mul_le_mul (card_nonDisjoint_pairs_le hodd E h23 u₂ u₃ hF2M hF3M) hF1M
        _ = 4 * M ^ 2 := by ring
    calc T_nd.card ≤ (B12 ∪ B13 ∪ B23).card := Finset.card_le_card hsub
      _ ≤ (B12 ∪ B13).card + B23.card := Finset.card_union_le _ _
      _ ≤ B12.card + B13.card + B23.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ 12 * M ^ 2 := by omega
  let err := fun t : ((ZMod n × ZMod n) × (ZMod n × ZMod n)) × (ZMod n × ZMod n) =>
    |p3 t - p1 t.1.1 * p1 t.1.2 * p1 t.2|
  have hcover : U ⊆ ((((T_disj ∪ T_allEq) ∪ T_eq12) ∪ T_eq13) ∪ T_eq23) ∪ T_nd := by
    intro t ht
    by_cases hd : Disjoint4 t.1.1 t.1.2 ∧ Disjoint4 t.1.1 t.2 ∧ Disjoint4 t.1.2 t.2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hd⟩)))))
    · by_cases h12e : t.1.1 = t.1.2
      · by_cases h23e : t.1.2 = t.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨ht, h12e, h23e⟩)))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h12e, by rwa [h12e]⟩))))
      · by_cases h13e : t.1.1 = t.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h13e, h12e⟩)))
        · by_cases h23e : t.1.2 = t.2
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h23e, h12e⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ht, h12e, h13e, h23e, hd⟩)
  have hsum_union_le : ∀ A B : Finset _, ∑ t ∈ A ∪ B, err t ≤ (∑ t ∈ A, err t) + ∑ t ∈ B, err t := by
    intro A B
    have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := err)
    have hnn : 0 ≤ ∑ t ∈ A ∩ B, err t := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hsum_split : ∑ t ∈ U, err t ≤
      (∑ t ∈ T_disj, err t) + (∑ t ∈ T_allEq, err t) +
      (∑ t ∈ T_eq12, err t) + (∑ t ∈ T_eq13, err t) +
      (∑ t ∈ T_eq23, err t) + (∑ t ∈ T_nd, err t) := by
    have h0 := Finset.sum_le_sum_of_subset_of_nonneg (f := err) hcover (fun _ _ _ => abs_nonneg _)
    have h1 := hsum_union_le ((((T_disj ∪ T_allEq) ∪ T_eq12) ∪ T_eq13) ∪ T_eq23) T_nd
    have h2 := hsum_union_le (((T_disj ∪ T_allEq) ∪ T_eq12) ∪ T_eq13) T_eq23
    have h3 := hsum_union_le ((T_disj ∪ T_allEq) ∪ T_eq12) T_eq13
    have h4 := hsum_union_le (T_disj ∪ T_allEq) T_eq12
    have h5 := hsum_union_le T_disj T_allEq
    linarith only [h0, h1, h2, h3, h4, h5]
  have hs_disj : ∑ t ∈ T_disj, err t ≤ 1 / D := by
    have hcard : (T_disj.card : ℝ) ≤ 8 * D ^ 3 := by
      have h1 : T_disj.card ≤ U.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (T_disj.card : ℝ) ≤ (F₁.card : ℝ) * (F₂.card : ℝ) * (F₃.card : ℝ) := by
        simp only [U, Finset.card_product] at h1; exact_mod_cast h1
      have h12_le : (F₁.card : ℝ) * (F₂.card : ℝ) ≤ (2 * D) * (2 * D) :=
        mul_le_mul hF1_le hF2_le (Nat.cast_nonneg _) (by linarith only [hDpos])
      have h123_le : (F₁.card : ℝ) * (F₂.card : ℝ) * (F₃.card : ℝ) ≤ ((2 * D) * (2 * D)) * (2 * D) :=
        mul_le_mul h12_le hF3_le (Nat.cast_nonneg _) (by positivity)
      linarith only [h2, h123_le, show ((2 * D) * (2 * D)) * (2 * D) = 8 * D ^ 3 by ring]
    calc ∑ t ∈ T_disj, err t
        ≤ ∑ _t ∈ T_disj, 48 * q ^ 4 := Finset.sum_le_sum hterm_disj
      _ = (T_disj.card : ℝ) * (48 * q ^ 4) := by simp
      _ ≤ (8 * D ^ 3) * (48 * (α / D) ^ 4) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 384 * α ^ 4 / D := by field_simp [hDpos.ne']; ring
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by
          have ha2 : α ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith only [hα0, hα1]
          have ha4 : α ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := by
            have := mul_le_mul ha2 ha2 (sq_nonneg α) (by norm_num)
            linarith only [this, show α ^ 2 * α ^ 2 = α ^ 4 by ring, show (1/100 : ℝ)^2 * (1/100)^2 = (1/100)^4 by norm_num]
          linarith only [ha4]) hDpos.le
  have hs_allEq : ∑ t ∈ T_allEq, err t ≤ 1 / D := by
    calc ∑ t ∈ T_allEq, err t
        ≤ ∑ _t ∈ T_allEq, q := Finset.sum_le_sum hterm_allEq
      _ = (T_allEq.card : ℝ) * q := by simp
      _ ≤ 1 * (α / D) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_allEq) hq0
      _ ≤ 1 / D := by rw [one_mul]; exact div_le_div_of_nonneg_right (by linarith only [hα1]) hDpos.le
  have hs_eq12 : ∑ t ∈ T_eq12, err t ≤ 1 / D := by
    calc ∑ t ∈ T_eq12, err t
        ≤ ∑ _t ∈ T_eq12, q ^ 2 := Finset.sum_le_sum fun t ht =>
          hterm_twoEq t (Finset.mem_filter.mp ht).1 (Or.inl (Finset.mem_filter.mp ht).2.2)
      _ = (T_eq12.card : ℝ) * q ^ 2 := by simp
      _ ≤ (2 * D) * (α / D) ^ 2 :=
          mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard_eq12 : (T_eq12.card : ℝ) ≤ M).trans hM_le) (sq_nonneg q)
      _ = 2 * α ^ 2 / D := by field_simp [hDpos.ne']
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1]) hDpos.le
  have hs_eq13 : ∑ t ∈ T_eq13, err t ≤ 1 / D := by
    calc ∑ t ∈ T_eq13, err t
        ≤ ∑ _t ∈ T_eq13, q ^ 2 := Finset.sum_le_sum fun t ht =>
          hterm_twoEq t (Finset.mem_filter.mp ht).1 (Or.inr (Finset.mem_filter.mp ht).2.2)
      _ = (T_eq13.card : ℝ) * q ^ 2 := by simp
      _ ≤ (2 * D) * (α / D) ^ 2 :=
          mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard_eq13 : (T_eq13.card : ℝ) ≤ M).trans hM_le) (sq_nonneg q)
      _ = 2 * α ^ 2 / D := by field_simp [hDpos.ne']
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1]) hDpos.le
  have hs_eq23 : ∑ t ∈ T_eq23, err t ≤ 1 / D := by
    calc ∑ t ∈ T_eq23, err t
        ≤ ∑ _t ∈ T_eq23, q ^ 2 := Finset.sum_le_sum fun t ht =>
          hterm_twoEq t (Finset.mem_filter.mp ht).1 (Or.inr (Finset.mem_filter.mp ht).2.2)
      _ = (T_eq23.card : ℝ) * q ^ 2 := by simp
      _ ≤ (2 * D) * (α / D) ^ 2 :=
          mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard_eq23 : (T_eq23.card : ℝ) ≤ M).trans hM_le) (sq_nonneg q)
      _ = 2 * α ^ 2 / D := by field_simp [hDpos.ne']
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1]) hDpos.le
  have hs_nd : ∑ t ∈ T_nd, err t ≤ 1 / D := by
    have hcard : (T_nd.card : ℝ) ≤ 48 * D ^ 2 := by
      have h1 : (T_nd.card : ℝ) ≤ 12 * (M : ℝ) ^ 2 := by exact_mod_cast hcard_nd
      have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hM2 : (M : ℝ) ^ 2 ≤ (2 * D) ^ 2 := by nlinarith only [hM_le, hMnn, hDpos]
      linarith only [h1, hM2, show 12 * (2 * D) ^ 2 = 48 * D ^ 2 by ring]
    calc ∑ t ∈ T_nd, err t
        ≤ ∑ _t ∈ T_nd, q ^ 3 := Finset.sum_le_sum hterm_nd
      _ = (T_nd.card : ℝ) * q ^ 3 := by simp
      _ ≤ (48 * D ^ 2) * (α / D) ^ 3 := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 48 * α ^ 3 / D := by field_simp [hDpos.ne']
      _ ≤ 1 / D := div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1, sq_nonneg α]) hDpos.le
  calc |∑ t ∈ U, (p3 t - p1 t.1.1 * p1 t.1.2 * p1 t.2)|
      ≤ ∑ t ∈ U, err t := Finset.abs_sum_le_sum_abs _ _
    _ ≤ 1 / D + 1 / D + 1 / D + 1 / D + 1 / D + 1 / D := by
        linarith only [hsum_split, hs_disj, hs_allEq, hs_eq12, hs_eq13, hs_eq23, hs_nd]
    _ = 6 / D := by ring
    _ ≤ 10 / D := div_le_div_of_nonneg_right (by norm_num) hDpos.le

/-- Helper for 3-factor perturbation bound without context blowup. -/
lemma prod_three_diff_le {r x₁ x₂ x₃ δ : ℝ}
    (hr : 9 / 10 ≤ r) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 1000)
    (h1 : |x₁ - r| ≤ δ) (h2 : |x₂ - r| ≤ δ) (h3 : |x₃ - r| ≤ δ) :
    |x₁ * x₂ * x₃ - r ^ 3| ≤ 3.05 * r ^ 2 * δ := by
  set a := x₁ - r
  set b := x₂ - r
  set c := x₃ - r
  have halg : x₁ * x₂ * x₃ - r ^ 3 =
      r ^ 2 * (a + b + c) + r * (a * b + a * c + b * c) + a * b * c := by
    simp only [a, b, c]; ring
  rw [halg]
  have hr0 : 0 ≤ r := by linarith only [hr]
  have ht1 : |r ^ 2 * (a + b + c)| ≤ 3 * r ^ 2 * δ := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    have habc : |a + b + c| ≤ 3 * δ := by
      have t1 := abs_add_le (a + b) c
      have t2 := abs_add_le a b
      linarith only [t1, t2, h1, h2, h3]
    have := mul_le_mul_of_nonneg_left habc (sq_nonneg r)
    linarith only [this]
  have ht2 : |r * (a * b + a * c + b * c)| ≤ 3 * r * δ ^ 2 := by
    rw [abs_mul, abs_of_nonneg hr0]
    have hab : |a * b| ≤ δ ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul h1 h2 (abs_nonneg b) hδ0
      linarith only [this, show δ * δ = δ ^ 2 by ring]
    have hac : |a * c| ≤ δ ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul h1 h3 (abs_nonneg c) hδ0
      linarith only [this, show δ * δ = δ ^ 2 by ring]
    have hbc : |b * c| ≤ δ ^ 2 := by
      rw [abs_mul]
      have := mul_le_mul h2 h3 (abs_nonneg c) hδ0
      linarith only [this, show δ * δ = δ ^ 2 by ring]
    have hsum : |a * b + a * c + b * c| ≤ 3 * δ ^ 2 := by
      have t1 := abs_add_le (a * b + a * c) (b * c)
      have t2 := abs_add_le (a * b) (a * c)
      linarith only [t1, t2, hab, hac, hbc]
    have := mul_le_mul_of_nonneg_left hsum hr0
    linarith only [this]
  have ht3 : |a * b * c| ≤ δ ^ 3 := by
    rw [abs_mul, abs_mul]
    have hab : |a| * |b| ≤ δ ^ 2 := by
      have := mul_le_mul h1 h2 (abs_nonneg b) hδ0
      linarith only [this, show δ * δ = δ ^ 2 by ring]
    have habc := mul_le_mul hab h3 (abs_nonneg c) (sq_nonneg δ)
    linarith only [habc, show δ ^ 2 * δ = δ ^ 3 by ring]
  have hcomb : 3 * r ^ 2 * δ + 3 * r * δ ^ 2 + δ ^ 3 ≤ 3.05 * r ^ 2 * δ := by
    have hd1 : 3 * r * δ ≤ 0.04 * r ^ 2 := by nlinarith only [hr, hδ1]
    have hd2 : δ ^ 2 ≤ 0.01 * r ^ 2 := by nlinarith only [hr, hδ0, hδ1]
    have hmul := mul_le_mul_of_nonneg_right (show 3 * r * δ + δ ^ 2 ≤ 0.05 * r ^ 2 by linarith only [hd1, hd2]) hδ0
    linarith only [hmul, show (3 * r * δ + δ ^ 2) * δ = 3 * r * δ ^ 2 + δ ^ 3 by ring,
      show 0.05 * r ^ 2 * δ = 0.05 * r ^ 2 * δ by ring]
  have u1 := abs_add_le (r ^ 2 * (a + b + c) + r * (a * b + a * c + b * c)) (a * b * c)
  have u2 := abs_add_le (r ^ 2 * (a + b + c)) (r * (a * b + a * c + b * c))
  linarith only [u1, u2, ht1, ht2, ht3, hcomb]

/-- Helper returning the three coordinates in `Fin 4` distinct from `i`. -/
def other3 (i : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  match i with
  | ⟨0, _⟩ => (1, 2, 3)
  | ⟨1, _⟩ => (0, 2, 3)
  | ⟨2, _⟩ => (0, 1, 3)
  | ⟨3, _⟩ => (0, 1, 2)

lemma other3_spec (i : Fin 4) :
    let (j₁, j₂, j₃) := other3 i
    j₁ ≠ i ∧ j₂ ≠ i ∧ j₃ ≠ i ∧ j₁ ≠ j₂ ∧ j₁ ≠ j₃ ∧ j₂ ≠ j₃ ∧
      ∀ j : Fin 4, j ≠ i → j = j₁ ∨ j = j₂ ∨ j = j₃ := by
  fin_cases i <;> decide

lemma exp_survDeg_approx {n : ℕ} [NeZero n] (hodd : Odd n) {H : State n}
    {D η α : ℝ} (hD : 1000 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D)
    {i : Fin 4} {x : ZMod n} (hx : x ∈ H.V i) :
    let β := α * Real.exp (-4 * α)
    |bernExp H.edges (α / D) (fun S => (survDeg H.edges S i x : ℝ)) - D * (1 - β) ^ 3| ≤
      D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) := by
  dsimp only
  set E := H.edges
  set q := α / D
  set β := α * Real.exp (-4 * α)
  have hDpos : 0 < D := by linarith
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have h1β_lo : (99 : ℝ) / 100 ≤ 1 - β := by linarith only [hβ_le, hα1]
  have h1β3_lo : (9 / 10 : ℝ) ≤ (1 - β) ^ 3 := by
    have hsq : (99 / 100 : ℝ) ^ 2 ≤ (1 - β) ^ 2 := by nlinarith only [h1β_lo]
    nlinarith only [h1β_lo, hsq]
  obtain ⟨j₁, j₂, j₃, hj123⟩ : ∃ j₁ j₂ j₃ : Fin 4, other3 i = (j₁, j₂, j₃) :=
    ⟨(other3 i).1, (other3 i).2.1, (other3 i).2.2, rfl⟩
  have hspec := other3_spec i
  rw [hj123] at hspec
  rcases hspec with ⟨hj1i, hj2i, hj3i, h12, h13, h23, hcov_all⟩
  have hrew : bernExp E q (fun S => (survDeg E S i x : ℝ)) =
      ∑ p ∈ inc E i x,
        bernExp E q (fun S =>
          if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
          then (1 : ℝ) else 0) := by
    rw [← bernExp_finset_sum]
    unfold bernExp
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    dsimp only
    unfold survDeg inc
    symm
    rw [Finset.sum_boole]
    exact_mod_cast congrArg Finset.card (by
      ext p
      simp only [Finset.mem_filter, cov, not_exists, not_and]
      constructor
      · rintro ⟨⟨hpE, hpi⟩, h1, h2, h3⟩
        refine ⟨hpE, hpi, fun j hji => ?_⟩
        rcases hcov_all j hji with rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
      · rintro ⟨hpE, hpi, hall⟩
        exact ⟨⟨hpE, hpi⟩, hall j₁ hj1i, hall j₂ hj2i, hall j₃ hj3i⟩)
  rw [hrew]
  have hedge : ∀ p ∈ inc E i x,
      |bernExp E q (fun S =>
          if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
          then (1 : ℝ) else 0) - (1 - β) ^ 3| ≤
        (1 - β) ^ 3 * (3.3 * α * η + 150 / D) := by
    intro p hp
    have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
    have hu1 : coord j₁ p ∈ H.V j₁ := (State.mem_edges.mp hpE) j₁
    have hu2 : coord j₂ p ∈ H.V j₂ := (State.mem_edges.mp hpE) j₂
    have hu3 : coord j₃ p ∈ H.V j₃ := (State.mem_edges.mp hpE) j₃
    set P1 := bernExp E q (fun S => if cov S j₁ (coord j₁ p) then (1 : ℝ) else 0)
    set P2 := bernExp E q (fun S => if cov S j₂ (coord j₂ p) then (1 : ℝ) else 0)
    set P3 := bernExp E q (fun S => if cov S j₃ (coord j₃ p) then (1 : ℝ) else 0)
    set P12 := bernExp E q (fun S => if cov S j₁ (coord j₁ p) ∧ cov S j₂ (coord j₂ p) then (1 : ℝ) else 0)
    set P13 := bernExp E q (fun S => if cov S j₁ (coord j₁ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0)
    set P23 := bernExp E q (fun S => if cov S j₂ (coord j₂ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0)
    set P123 := bernExp E q (fun S => if cov S j₁ (coord j₁ p) ∧ cov S j₂ (coord j₂ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0)
    have hie : bernExp E q (fun S =>
          if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
          then (1 : ℝ) else 0) =
        1 - P1 - P2 - P3 + P12 + P13 + P23 - P123 := by
      have hpt : ∀ S : Finset (ZMod n × ZMod n),
          (if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
            then (1 : ℝ) else 0) =
          1 - (if cov S j₁ (coord j₁ p) then (1 : ℝ) else 0) -
            (if cov S j₂ (coord j₂ p) then (1 : ℝ) else 0) -
            (if cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) +
            (if cov S j₁ (coord j₁ p) ∧ cov S j₂ (coord j₂ p) then (1 : ℝ) else 0) +
            (if cov S j₁ (coord j₁ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) +
            (if cov S j₂ (coord j₂ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) -
            (if cov S j₁ (coord j₁ p) ∧ cov S j₂ (coord j₂ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) := by
        intro S
        by_cases c1 : cov S j₁ (coord j₁ p) <;>
        by_cases c2 : cov S j₂ (coord j₂ p) <;>
        by_cases c3 : cov S j₃ (coord j₃ p) <;> simp [c1, c2, c3]
      have hfun : (fun S => if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
            then (1 : ℝ) else 0) =
          fun S => 1 - (if cov S j₁ (coord j₁ p) then (1 : ℝ) else 0) -
            (if cov S j₂ (coord j₂ p) then (1 : ℝ) else 0) -
            (if cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) +
            (if cov S j₁ (coord j₁ p) ∧ cov S j₂ (coord j₂ p) then (1 : ℝ) else 0) +
            (if cov S j₁ (coord j₁ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) +
            (if cov S j₂ (coord j₂ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) -
            (if cov S j₁ (coord j₁ p) ∧ cov S j₂ (coord j₂ p) ∧ cov S j₃ (coord j₃ p) then (1 : ℝ) else 0) :=
        funext hpt
      rw [hfun, bernExp_sub, bernExp_add, bernExp_add, bernExp_add,
        bernExp_sub, bernExp_sub, bernExp_sub, bernExp_const]
    rw [hie]
    have he12 := exp_cov2_approx hodd hD hη0 hη1 hα0 hα1 hdeg h12 hu1 hu2
    have he13 := exp_cov2_approx hodd hD hη0 hη1 hα0 hα1 hdeg h13 hu1 hu3
    have he23 := exp_cov2_approx hodd hD hη0 hη1 hα0 hα1 hdeg h23 hu2 hu3
    have he123 := exp_cov3_approx hodd hD hη0 hη1 hα0 hα1 hdeg h12 h13 h23 hu1 hu2 hu3
    have hp1 := exp_cov1_approx hodd hD hη0 hη1 hα0 hα1 hdeg hu1
    have hp2 := exp_cov1_approx hodd hD hη0 hη1 hα0 hα1 hdeg hu2
    have hp3 := exp_cov1_approx hodd hD hη0 hη1 hα0 hα1 hdeg hu3
    have hsplit : (1 - P1 - P2 - P3 + P12 + P13 + P23 - P123) - (1 - β) ^ 3 =
        ((1 - P1) * (1 - P2) * (1 - P3) - (1 - β) ^ 3) +
          ((P12 - P1 * P2) + (P13 - P1 * P3) + (P23 - P2 * P3) - (P123 - P1 * P2 * P3)) := by ring
    rw [hsplit]
    set δ := β * ((1 + 6 * α) * η + 20 / D)
    have hδ_nn : 0 ≤ δ := by positivity
    have hδ_small : δ ≤ 1 / 1000 := by
      have h1 : (1 + 6 * α) * η ≤ 6 / 100 := by nlinarith only [hα0, hα1, hη0, hη1]
      have h2 : 20 / D ≤ 20 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
      have hsum : (1 + 6 * α) * η + 20 / D ≤ 1 / 10 := by linarith only [h1, h2]
      have hmul := mul_le_mul hβ_le hsum (by positivity) hα0.le
      have hfin_s : α * (1 / 10) ≤ 1 / 1000 := by linarith only [hα1]
      linarith only [hmul, hfin_s]
    have hP1_b : |(1 - P1) - (1 - β)| ≤ δ := by
      have : (1 - P1) - (1 - β) = -(P1 - β) := by ring
      rw [this, abs_neg]; exact hp1
    have hP2_b : |(1 - P2) - (1 - β)| ≤ δ := by
      have : (1 - P2) - (1 - β) = -(P2 - β) := by ring
      rw [this, abs_neg]; exact hp2
    have hP3_b : |(1 - P3) - (1 - β)| ≤ δ := by
      have : (1 - P3) - (1 - β) = -(P3 - β) := by ring
      rw [this, abs_neg]; exact hp3
    have hprod_diff : |(1 - P1) * (1 - P2) * (1 - P3) - (1 - β) ^ 3| ≤ 3.05 * (1 - β) ^ 2 * δ :=
      prod_three_diff_le (by linarith only [h1β_lo]) hδ_nn hδ_small hP1_b hP2_b hP3_b
    have hcov_err : |(P12 - P1 * P2) + (P13 - P1 * P3) + (P23 - P2 * P3) - (P123 - P1 * P2 * P3)| ≤
        40 / D := by
      have u1 := abs_sub ((P12 - P1 * P2) + (P13 - P1 * P3) + (P23 - P2 * P3)) (P123 - P1 * P2 * P3)
      have u2 := abs_add_le ((P12 - P1 * P2) + (P13 - P1 * P3)) (P23 - P2 * P3)
      have u3 := abs_add_le (P12 - P1 * P2) (P13 - P1 * P3)
      have h40 : 10 / D + 10 / D + 10 / D + 10 / D = 40 / D := by ring
      linarith only [u1, u2, u3, he12, he13, he23, he123, h40]
    have hfin : 3.05 * (1 - β) ^ 2 * δ + 40 / D ≤ (1 - β) ^ 3 * (3.3 * α * η + 150 / D) := by
      have h1 : 3.05 * (1 - β) ^ 2 * (β * ((1 + 6 * α) * η)) ≤ (1 - β) ^ 3 * (3.3 * α * η) := by
        have hcoeff : 3.05 * (1 + 6 * α) ≤ 3.3 * (1 - β) := by linarith only [hα1, h1β_lo]
        have hba : β * η ≤ α * η := mul_le_mul_of_nonneg_right hβ_le hη0
        have hsq : 0 ≤ (1 - β) ^ 2 := sq_nonneg _
        have h16 : 0 ≤ 1 + 6 * α := by linarith only [hα0]
        have hstep1 : 3.05 * (1 - β) ^ 2 * (β * ((1 + 6 * α) * η)) ≤
            3.05 * (1 - β) ^ 2 * (α * ((1 + 6 * α) * η)) := by
          have := mul_le_mul_of_nonneg_left hba (mul_nonneg (by positivity : 0 ≤ 3.05 * (1 - β) ^ 2) h16)
          linarith only [this, show 3.05 * (1 - β) ^ 2 * (1 + 6 * α) * (β * η) =
            3.05 * (1 - β) ^ 2 * (β * ((1 + 6 * α) * η)) by ring,
            show 3.05 * (1 - β) ^ 2 * (1 + 6 * α) * (α * η) =
            3.05 * (1 - β) ^ 2 * (α * ((1 + 6 * α) * η)) by ring]
        have hstep2 : 3.05 * (1 - β) ^ 2 * (α * ((1 + 6 * α) * η)) ≤
            (1 - β) ^ 3 * (3.3 * α * η) := by
          have haη : 0 ≤ α * η := mul_nonneg hα0.le hη0
          have := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hsq haη)
          linarith only [this, show 3.05 * (1 + 6 * α) * ((1 - β) ^ 2 * (α * η)) =
            3.05 * (1 - β) ^ 2 * (α * ((1 + 6 * α) * η)) by ring,
            show 3.3 * (1 - β) * ((1 - β) ^ 2 * (α * η)) = (1 - β) ^ 3 * (3.3 * α * η) by ring]
        linarith only [hstep1, hstep2]
      have h2 : 3.05 * (1 - β) ^ 2 * (β * (20 / D)) + 40 / D ≤ (1 - β) ^ 3 * (150 / D) := by
        have h1β1 : 1 - β ≤ 1 := by linarith only [hβ_pos]
        have hsq1 : (1 - β) ^ 2 ≤ 1 := by nlinarith only [h1β_lo, h1β1]
        have hb20 : 3.05 * (1 - β) ^ 2 * (β * (20 / D)) ≤ 10 / D := by
          have hc1 : 3.05 * (1 - β) ^ 2 * β * 20 ≤ 10 := by nlinarith only [hsq1, hβ_pos, hβ_le, hα1]
          calc 3.05 * (1 - β) ^ 2 * (β * (20 / D)) = (3.05 * (1 - β) ^ 2 * β * 20) / D := by ring
            _ ≤ 10 / D := div_le_div_of_nonneg_right hc1 hDpos.le
        have h50 : 50 / D ≤ (1 - β) ^ 3 * (150 / D) := by
          calc 50 / D ≤ (9 / 10 * 150) / D := div_le_div_of_nonneg_right (by norm_num) hDpos.le
            _ = (9 / 10) * (150 / D) := by ring
            _ ≤ (1 - β) ^ 3 * (150 / D) := mul_le_mul_of_nonneg_right h1β3_lo (by positivity)
        have h1040 : 10 / D + 40 / D = 50 / D := by ring
        linarith only [hb20, h50, h1040]
      have hδ_eq : 3.05 * (1 - β) ^ 2 * δ =
          3.05 * (1 - β) ^ 2 * (β * ((1 + 6 * α) * η)) + 3.05 * (1 - β) ^ 2 * (β * (20 / D)) := by
        simp only [δ]; ring
      have hrhs : (1 - β) ^ 3 * (3.3 * α * η + 150 / D) =
          (1 - β) ^ 3 * (3.3 * α * η) + (1 - β) ^ 3 * (150 / D) := by ring
      linarith only [h1, h2, hδ_eq, hrhs]
    have htri := abs_add_le ((1 - P1) * (1 - P2) * (1 - P3) - (1 - β) ^ 3)
      ((P12 - P1 * P2) + (P13 - P1 * P3) + (P23 - P2 * P3) - (P123 - P1 * P2 * P3))
    linarith only [htri, hprod_diff, hcov_err, hfin]
  have hd_diff : |((inc E i x).card : ℝ) - D| ≤ η * D := hdeg i x hx
  have hd_le : ((inc E i x).card : ℝ) ≤ (1 + η) * D := by
    have := (abs_le.mp hd_diff).2; linarith only [this]
  have hsplit : (∑ p ∈ inc E i x,
        bernExp E q (fun S =>
          if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
          then (1 : ℝ) else 0)) - D * (1 - β) ^ 3 =
      (∑ p ∈ inc E i x,
        (bernExp E q (fun S =>
          if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
          then (1 : ℝ) else 0) - (1 - β) ^ 3)) +
        (((inc E i x).card : ℝ) - D) * (1 - β) ^ 3 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsplit]
  have hterm1 : |∑ p ∈ inc E i x,
        (bernExp E q (fun S =>
          if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
          then (1 : ℝ) else 0) - (1 - β) ^ 3)| ≤
      ((inc E i x).card : ℝ) * ((1 - β) ^ 3 * (3.3 * α * η + 150 / D)) := by
    calc |∑ p ∈ inc E i x,
          (bernExp E q (fun S =>
            if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
            then (1 : ℝ) else 0) - (1 - β) ^ 3)|
        ≤ ∑ p ∈ inc E i x, |bernExp E q (fun S =>
            if ¬ cov S j₁ (coord j₁ p) ∧ ¬ cov S j₂ (coord j₂ p) ∧ ¬ cov S j₃ (coord j₃ p)
            then (1 : ℝ) else 0) - (1 - β) ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ inc E i x, (1 - β) ^ 3 * (3.3 * α * η + 150 / D) := Finset.sum_le_sum hedge
      _ = ((inc E i x).card : ℝ) * ((1 - β) ^ 3 * (3.3 * α * η + 150 / D)) := by simp
  have hterm2 : |(((inc E i x).card : ℝ) - D) * (1 - β) ^ 3| ≤ D * (1 - β) ^ 3 * η := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - β) ^ 3)]
    calc |((inc E i x).card : ℝ) - D| * (1 - β) ^ 3
        ≤ (η * D) * (1 - β) ^ 3 := mul_le_mul_of_nonneg_right hd_diff (by positivity)
      _ = D * (1 - β) ^ 3 * η := by ring
  have hterm1' : ((inc E i x).card : ℝ) * ((1 - β) ^ 3 * (3.3 * α * η + 150 / D)) ≤
      D * (1 - β) ^ 3 * ((1 + η) * (3.3 * α * η + 150 / D)) := by
    have hmul := mul_le_mul_of_nonneg_right hd_le
      (show 0 ≤ (1 - β) ^ 3 * (3.3 * α * η + 150 / D) by positivity)
    linarith only [hmul, show ((1 + η) * D) * ((1 - β) ^ 3 * (3.3 * α * η + 150 / D)) =
      D * (1 - β) ^ 3 * ((1 + η) * (3.3 * α * η + 150 / D)) by ring]
  have hcomb : (1 + η) * (3.3 * α * η + 150 / D) + η ≤ (1 + 3.5 * α) * η + 200 / D := by
    have h1 : η * (3.3 * α * η) ≤ 0.2 * α * η := by
      have haη : 0 ≤ α * η := mul_nonneg hα0.le hη0
      nlinarith only [hη1, haη]
    have h1D : 0 ≤ 1 / D := by positivity
    have halg : ((1 + 3.5 * α) * η + 200 / D) - ((1 + η) * (3.3 * α * η + 150 / D) + η) =
        (0.2 * α * η - η * (3.3 * α * η)) + (50 - 150 * η) * (1 / D) := by ring
    have h50 : 0 ≤ 50 - 150 * η := by linarith only [hη1]
    nlinarith only [halg, h1, h50, h1D]
  calc |(∑ p ∈ inc E i x, _) + (((inc E i x).card : ℝ) - D) * (1 - β) ^ 3|
      ≤ |∑ p ∈ inc E i x, _| + |(((inc E i x).card : ℝ) - D) * (1 - β) ^ 3| := abs_add_le _ _
    _ ≤ D * (1 - β) ^ 3 * ((1 + η) * (3.3 * α * η + 150 / D)) + D * (1 - β) ^ 3 * η := by
        linarith only [hterm1, hterm1', hterm2]
    _ = D * (1 - β) ^ 3 * ((1 + η) * (3.3 * α * η + 150 / D) + η) := by ring
    _ ≤ D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)

end SingleRoundFirstMoments

section SingleRoundNibble

lemma sum_biUnion_le_sum {ι β : Type*} [DecidableEq ι] [DecidableEq β]
    (s : Finset ι) (t : ι → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ i ∈ s, ∑ b ∈ t i, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith only [hu, hnn, ih]

/-- Elementary Stirling lower bound: `k^k / k! ≤ exp k`. -/
lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hsingle : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact hsingle.trans hsum

/-- Logarithmic Stirling lower bound: `m log m - m ≤ log (m!)`. -/
lemma mul_log_sub_le_log_factorial {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) ≤ Real.log (m.factorial : ℝ) := by
  have hle := pow_div_factorial_le_exp m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_div (by positivity) hf_pos.ne', Real.log_pow, Real.log_exp] at hlog
  linarith only [hlog]

/-- Logarithmic Stirling upper bound: `log (m!) ≤ (m + 1) log (m + 1) - m`. -/
lemma log_factorial_le (m : ℕ) :
    Real.log (m.factorial : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - (m : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hlog_step : 1 ≤ ((k + 2 : ℕ) : ℝ) *
        (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk2_pos)
      rw [Real.log_div hk1_pos.ne' hk2_pos.ne'] at h1
      have hsub : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = - (1 / ((k + 2 : ℕ) : ℝ)) := by
        push_cast; field_simp [hk2_pos.ne']; ring
      rw [hsub] at h1
      have hmul := mul_le_mul_of_nonneg_left (show 1 / ((k + 2 : ℕ) : ℝ) ≤
          Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) by linarith only [h1]) hk2_pos.le
      have hcancel : ((k + 2 : ℕ) : ℝ) * (1 / ((k + 2 : ℕ) : ℝ)) = 1 := by
        field_simp [hk2_pos.ne']
      linarith only [hmul, hcancel]
    have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, Real.log_mul hk1_pos.ne' hfk_pos.ne']
    set L1 := Real.log ((k + 1 : ℕ) : ℝ)
    set L2 := Real.log ((k + 2 : ℕ) : ℝ)
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have hdiff : ((k + 2 : ℕ) : ℝ) * L2 - ((k + 1 : ℕ) : ℝ) -
        (((k + 1 : ℕ) : ℝ) * L1 - (k : ℝ) + L1) =
        ((k + 2 : ℕ) : ℝ) * (L2 - L1) - 1 := by
      rw [hcast2, hcast]; ring
    linarith only [ih, hlog_step, hdiff]

/-- Monotonicity of `X^j / j!` for `j ≤ b ≤ X`. -/
lemma pow_div_factorial_mono {X : ℝ} (hX : 0 ≤ X) {j b : ℕ} (hjb : j ≤ b) (hbX : (b : ℝ) ≤ X) :
    X ^ j / (j.factorial : ℝ) ≤ X ^ b / (b.factorial : ℝ) := by
  induction b, hjb using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have hmX : (m : ℝ) ≤ X := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      linarith only [this, hbX]
    have hstep := ih hmX
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hratio : 1 ≤ X / ((m + 1 : ℕ) : ℝ) := (one_le_div hm1_pos).mpr hbX
    have heq : X ^ (m + 1) / ((m + 1).factorial : ℝ) =
        (X ^ m / (m.factorial : ℝ)) * (X / ((m + 1 : ℕ) : ℝ)) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp [hm1_pos.ne', hmf_pos.ne']
    rw [heq]
    have hnn : 0 ≤ X ^ m / (m.factorial : ℝ) := by positivity
    exact hstep.trans (le_mul_of_one_le_right hnn hratio)

/-- Collision-sum upper bound for `j ≤ b ≤ E_card * r`. -/
lemma collision_sum_bound {E_card b : ℕ} {r : ℝ} (hr0 : 0 < r) (hb1 : 1 ≤ b)
    (hbX : (b : ℝ) ≤ (E_card : ℝ) * r) :
    ∑ j ∈ Finset.range (b + 1), (E_card.choose j : ℝ) * r ^ j ≤
      ((b + 1 : ℕ) : ℝ) * (Real.exp 1 * (E_card : ℝ) * r / (b : ℝ)) ^ b := by
  set X := (E_card : ℝ) * r
  have hX_nn : 0 ≤ X := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ j ∈ Finset.range (b + 1),
      (E_card.choose j : ℝ) * r ^ j ≤ (Real.exp 1 * X / (b : ℝ)) ^ b := by
    intro j hj
    have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hchoose : (E_card.choose j : ℝ) ≤ (E_card : ℝ) ^ j / (j.factorial : ℝ) := by
      have hnat : E_card.choose j * j.factorial ≤ E_card ^ j := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow E_card j
      have hcast : (E_card.choose j : ℝ) * (j.factorial : ℝ) ≤ (E_card : ℝ) ^ j := by
        exact_mod_cast hnat
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr hcast
    have h1 : (E_card.choose j : ℝ) * r ^ j ≤ X ^ j / (j.factorial : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hchoose (pow_nonneg hr0.le j)
      have heq : ((E_card : ℝ) ^ j / (j.factorial : ℝ)) * r ^ j = X ^ j / (j.factorial : ℝ) := by
        simp only [X, mul_pow]; ring
      linarith only [hmul, heq]
    have h2 : X ^ j / (j.factorial : ℝ) ≤ X ^ b / (b.factorial : ℝ) :=
      pow_div_factorial_mono hX_nn hjb hbX
    have h3 : X ^ b / (b.factorial : ℝ) ≤ (Real.exp 1 * X / (b : ℝ)) ^ b := by
      have hst := pow_div_factorial_le_exp b
      have heq1 : X ^ b / (b.factorial : ℝ) = (X / (b : ℝ)) ^ b * ((b : ℝ) ^ b / (b.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hb_pos.ne']
      have heq2 : (X / (b : ℝ)) ^ b * Real.exp (b : ℝ) = (Real.exp 1 * X / (b : ℝ)) ^ b := by
        have hexp : Real.exp (b : ℝ) = (Real.exp 1) ^ b := by
          rw [← Real.exp_nat_mul]; simp
        rw [hexp, ← mul_pow]; congr 1; ring
      rw [heq1, ← heq2]
      exact mul_le_mul_of_nonneg_left hst (by positivity)
    exact (h1.trans h2).trans h3
  calc ∑ j ∈ Finset.range (b + 1), (E_card.choose j : ℝ) * r ^ j
      ≤ ∑ _j ∈ Finset.range (b + 1), (Real.exp 1 * X / (b : ℝ)) ^ b := Finset.sum_le_sum hterm
    _ = ((b + 1 : ℕ) : ℝ) * (Real.exp 1 * (E_card : ℝ) * r / (b : ℝ)) ^ b := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, X, mul_assoc]

/-- Standalone fiber log-weight bound used by `single_round_nibble`. -/
lemma single_round_fiber_log_bound {n N m E_card b : ℕ} {D η α t : ℝ}
    (hN1 : 1 ≤ N) (hD : 1000 ≤ D) (hη0 : 0 ≤ η) (_hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100) (ht0 : 0 < t)
    (hN_large : 1 ≤ 3 * α ^ 2 * (N : ℝ))
    (hE_lo : (1 - η) * (N : ℝ) * D ≤ (E_card : ℝ))
    (hm_le_E : m ≤ E_card)
    (hb_hi : (b : ℝ) ≤ 10 * α ^ 2 * (N : ℝ))
    (hδm_le : (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * (α * Real.exp (-4 * α))) ≤ 1 / 4)
    (hMcard : |(m : ℝ) - (N : ℝ) * (α * Real.exp (-4 * α))| ≤
      (N : ℝ) * (α * Real.exp (-4 * α)) * ((1 + 6 * α) * η + 20 / D) + t) :
    let q := α / D
    let β := α * Real.exp (-4 * α)
    let δm := (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * β)
    let U :=
      - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
      (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D) * (N : ℝ) +
      Real.log ((n + 1 : ℕ) : ℝ)
    q ^ m * (1 - q) ^ (E_card - m) * (((n + 1 : ℕ) : ℝ) * (2 / α) ^ b) ≤
      (m.factorial : ℝ) * Real.exp U := by
  dsimp only
  set q := α / D
  set β := α * Real.exp (-4 * α)
  set δm := (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * β)
  set U :=
    - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
    (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D) * (N : ℝ) +
    Real.log ((n + 1 : ℕ) : ℝ)
  have hDpos : 0 < D := by linarith only [hD]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hN1)
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hβ_lo : α * (1 - 4 * α) ≤ β := by
    have : 1 - 4 * α ≤ Real.exp (-4 * α) := by linarith only [Real.add_one_le_exp (-4 * α)]
    nlinarith only [hα0, this]
  have hq0 : 0 ≤ q := by positivity
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 100000 := by
    show α / D ≤ 1 / 100000
    rw [div_le_div_iff₀ hDpos (by norm_num)]; linarith only [hα1, hD]
  have h1q_pos : 0 < 1 - q := by linarith only [hq_le]
  have hm_lo : (N : ℝ) * β * (1 - δm) ≤ (m : ℝ) := by
    have h1 := (abs_le.mp hMcard).1
    have heq : (N : ℝ) * β * (1 - δm) =
        (N : ℝ) * β - ((N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t) := by
      simp only [δm]; field_simp [hNpos.ne', hβ_pos.ne']
    linarith only [h1, heq]
  have hm_hi : (m : ℝ) ≤ (N : ℝ) * β * (1 + δm) := by
    have h1 := (abs_le.mp hMcard).2
    have heq : (N : ℝ) * β * (1 + δm) =
        (N : ℝ) * β + ((N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t) := by
      simp only [δm]; field_simp [hNpos.ne', hβ_pos.ne']
    linarith only [h1, heq]
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by
      have haN : 0 ≤ α * (N : ℝ) := mul_nonneg hα0.le hNpos.le
      have hNb : 1 ≤ (N : ℝ) * β * (3 / 4) := by
        have h3a : 3 * α ^ 2 * (N : ℝ) ≤ (N : ℝ) * β * (3 / 4) := by
          have hc : 3 * α ≤ (3 / 4) * (1 - 4 * α) := by linarith only [hα1]
          have h1 : 3 * α ^ 2 * (N : ℝ) ≤ (3 / 4) * (1 - 4 * α) * (α * (N : ℝ)) := by
            have := mul_le_mul_of_nonneg_right hc haN
            linarith only [this, show 3 * α * (α * (N : ℝ)) = 3 * α ^ 2 * (N : ℝ) by ring]
          have h2 : (3 / 4) * (1 - 4 * α) * (α * (N : ℝ)) ≤ (N : ℝ) * β * (3 / 4) := by
            have := mul_le_mul_of_nonneg_left hβ_lo (show 0 ≤ (3 / 4 : ℝ) * (N : ℝ) by positivity)
            linarith only [this, show (3 / 4 : ℝ) * (N : ℝ) * (α * (1 - 4 * α)) =
              (3 / 4) * (1 - 4 * α) * (α * (N : ℝ)) by ring,
              show (3 / 4 : ℝ) * (N : ℝ) * β = (N : ℝ) * β * (3 / 4) by ring]
          exact h1.trans h2
        linarith only [hN_large, h3a]
      have h34 : (N : ℝ) * β * (3 / 4) ≤ (N : ℝ) * β * (1 - δm) :=
        mul_le_mul_of_nonneg_left (by linarith only [hδm_le]) (by positivity)
      linarith only [hNb, h34, hm_lo]
    exact_mod_cast h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hm1)
  have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hδ0 : 0 ≤ δm := by positivity
  have hlog_bound :
      Real.log (q ^ m * (1 - q) ^ (E_card - m) * (((n + 1 : ℕ) : ℝ) * (2 / α) ^ b) / (m.factorial : ℝ)) ≤ U := by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.log_div (by positivity) hmf_pos.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul hn1_pos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    have hst := mul_log_sub_le_log_factorial hm1
    have hlog1q : Real.log (1 - q) ≤ -q := by
      linarith only [Real.log_le_sub_one_of_pos h1q_pos]
    have hm_2a : (m : ℝ) ≤ 2 * α * (N : ℝ) := by
      have h12 : 1 + δm ≤ 2 := by linarith only [hδm_le]
      have hNβ : (N : ℝ) * β ≤ α * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_left hβ_le hNpos.le
        linarith only [this]
      have hmul := mul_le_mul hNβ h12 (by positivity) (by positivity)
      linarith only [hm_hi, hmul, show α * (N : ℝ) * 2 = 2 * α * (N : ℝ) by ring]
    have hterm_1q : ((E_card - m : ℕ) : ℝ) * Real.log (1 - q) ≤
        - α * (1 - η) * (N : ℝ) + 2 * α ^ 2 / D * (N : ℝ) := by
      have h1 : ((E_card - m : ℕ) : ℝ) * Real.log (1 - q) ≤ - q * ((E_card : ℝ) - (m : ℝ)) := by
        rw [Nat.cast_sub hm_le_E]
        have hnn : 0 ≤ (E_card : ℝ) - (m : ℝ) := sub_nonneg.mpr (by exact_mod_cast hm_le_E)
        have hmul := mul_le_mul_of_nonneg_left hlog1q hnn
        linarith only [hmul]
      have hqE : (1 - η) * α * (N : ℝ) ≤ q * (E_card : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hE_lo hq0
        have heq : q * ((1 - η) * (N : ℝ) * D) = (1 - η) * α * (N : ℝ) := by
          simp only [q]; field_simp [hDpos.ne']
        linarith only [hmul, heq]
      have hqm : q * (m : ℝ) ≤ 2 * α ^ 2 / D * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hm_2a hq0
        have heq : q * (2 * α * (N : ℝ)) = 2 * α ^ 2 / D * (N : ℝ) := by
          simp only [q]; ring
        linarith only [hmul, heq]
      linarith only [h1, hqE, hqm]
    have hlog_mq : Real.log ((N : ℝ) * D) - 4 * α - 2 * δm ≤ Real.log ((m : ℝ) / q) := by
      have h1δ_pos : 0 < 1 - δm := by linarith only [hδm_le]
      have hratio : (N : ℝ) * D * Real.exp (-4 * α) * (1 - δm) ≤ (m : ℝ) / q := by
        rw [le_div_iff₀ hq_pos]
        have heq : (N : ℝ) * D * Real.exp (-4 * α) * (1 - δm) * q = (N : ℝ) * β * (1 - δm) := by
          simp only [q, β]; field_simp [hDpos.ne']
        linarith only [hm_lo, heq]
      have hlog_r := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by positivity) h1δ_pos.ne',
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp] at hlog_r
      have hlog1δ : - 2 * δm ≤ Real.log (1 - δm) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1δ_pos)
        rw [Real.log_inv] at hinv
        have hsub : (1 - δm)⁻¹ - 1 ≤ 2 * δm := by
          rw [sub_le_iff_le_add]
          have hinv_le : (1 - δm)⁻¹ ≤ 1 + 2 * δm :=
            (inv_le_iff_one_le_mul₀' h1δ_pos).mpr (by nlinarith only [hδ0, hδm_le])
          linarith only [hinv_le]
        linarith only [hinv, hsub]
      linarith only [hlog_r, hlog1δ]
    have hlog_ND_nn : 0 ≤ Real.log ((N : ℝ) * D) :=
      Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1, hD])
    have hterm_mq : (m : ℝ) * Real.log q - ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤
        - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
        (m : ℝ) * (4 * α + 2 * δm) + (m : ℝ) := by
      have h1 : (m : ℝ) * Real.log q - (m : ℝ) * Real.log (m : ℝ) = - ((m : ℝ) * Real.log ((m : ℝ) / q)) := by
        rw [Real.log_div hm_pos.ne' hq_pos.ne']; ring
      have h2 : (m : ℝ) * (Real.log ((N : ℝ) * D) - 4 * α - 2 * δm) ≤ (m : ℝ) * Real.log ((m : ℝ) / q) :=
        mul_le_mul_of_nonneg_left hlog_mq hm_pos.le
      have h3 : (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) ≤ (m : ℝ) * Real.log ((N : ℝ) * D) :=
        mul_le_mul_of_nonneg_right hm_lo hlog_ND_nn
      linarith only [h1, h2, h3]
    have hterm_b : (b : ℝ) * Real.log (2 / α) ≤ 10 * α ^ 2 * Real.log (2 / α) * (N : ℝ) := by
      have hlog2a_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by
        rw [one_le_div hα0]; linarith only [hα1])
      have hmul := mul_le_mul_of_nonneg_right hb_hi hlog2a_nn
      linarith only [hmul, show 10 * α ^ 2 * (N : ℝ) * Real.log (2 / α) =
        10 * α ^ 2 * Real.log (2 / α) * (N : ℝ) by ring]
    have hterm_lin : (m : ℝ) * (4 * α + 2 * δm) + (m : ℝ) - α * (1 - η) * (N : ℝ) ≤
        (10 * α ^ 2 + 10 * α * (δm + η)) * (N : ℝ) := by
      have h1 : (m : ℝ) * (4 * α + 2 * δm) ≤ (2 * α * (N : ℝ)) * (4 * α + 2 * δm) :=
        mul_le_mul_of_nonneg_right hm_2a (by positivity)
      have h2 : (m : ℝ) - α * (1 - η) * (N : ℝ) ≤ α * (δm + η) * (N : ℝ) := by
        have hle : (m : ℝ) ≤ α * (1 + δm) * (N : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ_le hNpos.le) (by positivity : 0 ≤ 1 + δm)
          linarith only [hm_hi, hmul, show (N : ℝ) * α * (1 + δm) = α * (1 + δm) * (N : ℝ) by ring]
        linarith only [hle]
      have halg : (2 * α * (N : ℝ)) * (4 * α + 2 * δm) + α * (δm + η) * (N : ℝ) =
          (8 * α ^ 2 + 5 * α * δm + α * η) * (N : ℝ) := by ring
      have hle : (8 * α ^ 2 + 5 * α * δm + α * η) * (N : ℝ) ≤
          (10 * α ^ 2 + 10 * α * (δm + η)) * (N : ℝ) := by
        have : 8 * α ^ 2 + 5 * α * δm + α * η ≤ 10 * α ^ 2 + 10 * α * (δm + η) := by
          nlinarith only [hα0, hδ0, hη0]
        exact mul_le_mul_of_nonneg_right this hNpos.le
      linarith only [h1, h2, halg, hle]
    have hU_eq : U = - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
        (10 * α ^ 2 + 10 * α * (δm + η)) * (N : ℝ) +
        10 * α ^ 2 * Real.log (2 / α) * (N : ℝ) +
        2 * α ^ 2 / D * (N : ℝ) + Real.log ((n + 1 : ℕ) : ℝ) := by
      simp only [U]; ring
    linarith only [hst, hterm_1q, hterm_mq, hterm_b, hterm_lin, hU_eq]
  have hpos : 0 < q ^ m * (1 - q) ^ (E_card - m) * (((n + 1 : ℕ) : ℝ) * (2 / α) ^ b) / (m.factorial : ℝ) := by
    positivity
  have h1 := Real.exp_le_exp.mpr hlog_bound
  rw [Real.exp_log hpos] at h1
  rw [mul_comm (m.factorial : ℝ) (Real.exp U)]
  exact (div_le_iff₀ hmf_pos).mp h1

open Classical in
/-- Single-round nibble step: produces a lower bound on the factorial-weighted sum of
good matchings `M ⊆ H.edges` preserving regularity into the next round. -/
lemma single_round_nibble {n : ℕ} [NeZero n] (hodd : Odd n)
    (H : State n) (N : ℕ) (D η α t : ℝ)
    (hN_card : ∀ i : Fin 4, (H.V i).card = N) (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (hD : 1000 ≤ D) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 20)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 100)
    (hdeg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(deg H.edges i x : ℝ) - D| ≤ η * D)
    (ht0 : 0 < t)
    (ht_small : t ≤ α * (N : ℝ))
    (htail : (4 * (N : ℝ) + 2) * (2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ)))) ≤ 1 / 2)
    (hη_small : η ≤ α)
    (herr_small : (1 + 6 * α) * η + 20 / D ≤ α)
    (ht_coll : 2 * t ≤ α ^ 2 * (N : ℝ))
    (hN_large : 1 ≤ 3 * α ^ 2 * (N : ℝ))
    (hδm_le : (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * (α * Real.exp (-4 * α))) ≤ 1 / 4) :
    let β := α * Real.exp (-4 * α)
    let δm := (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * β)
    let GoodM := H.edges.powerset.filter fun M =>
      IsMatching M ∧
      |(M.card : ℝ) - (N : ℝ) * β| ≤ (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t ∧
      ∀ i : Fin 4, ∀ x ∈ (H.removeMatching M).V i,
        |(deg (H.removeMatching M).edges i x : ℝ) - D * (1 - β) ^ 3| ≤
          D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) + t
    let U :=
      - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
      (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D) * (N : ℝ) +
      Real.log ((n + 1 : ℕ) : ℝ)
    (1 / 2 : ℝ) * Real.exp (- U) ≤ ∑ M ∈ GoodM, (M.card.factorial : ℝ) := by
  dsimp only
  set E := H.edges
  set q := α / D
  set β := α * Real.exp (-4 * α)
  set δm := (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * β)
  set GoodM := E.powerset.filter fun M =>
    IsMatching M ∧
    |(M.card : ℝ) - (N : ℝ) * β| ≤ (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t ∧
    ∀ i : Fin 4, ∀ x ∈ (H.removeMatching M).V i,
      |(deg (H.removeMatching M).edges i x : ℝ) - D * (1 - β) ^ 3| ≤
        D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) + t
  set U :=
    - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
    (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D) * (N : ℝ) +
    Real.log ((n + 1 : ℕ) : ℝ)
  have hDpos : 0 < D := by linarith only [hD]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hβ_lo : α * (1 - 4 * α) ≤ β := by
    have : 1 - 4 * α ≤ Real.exp (-4 * α) := by linarith only [Real.add_one_le_exp (-4 * α)]
    nlinarith only [hα0, this]
  have hq0 : 0 ≤ q := by positivity
  have hq_le : q ≤ 1 / 100000 := by
    show α / D ≤ 1 / 100000
    rw [div_le_div_iff₀ hDpos (by norm_num)]; linarith only [hα1, hD]
  have hq1 : q ≤ 1 := by linarith only [hq_le]
  have hE_diff : |(E.card : ℝ) - (N : ℝ) * D| ≤ η * (N : ℝ) * D := by
    rw [H.edges_card_eq_sum_deg 0]
    push_cast
    have hND : (N : ℝ) * D = ∑ _x ∈ H.V 0, D := by
      rw [Finset.sum_const, hN_card 0, nsmul_eq_mul]
    rw [hND, ← Finset.sum_sub_distrib]
    calc |∑ x ∈ H.V 0, ((deg E 0 x : ℝ) - D)|
        ≤ ∑ x ∈ H.V 0, |(deg E 0 x : ℝ) - D| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ H.V 0, η * D := Finset.sum_le_sum fun x hx => hdeg 0 x hx
      _ = η * (N : ℝ) * D := by rw [Finset.sum_const, hN_card 0, nsmul_eq_mul]; ring
  have hE_hi : (E.card : ℝ) ≤ (1 + η) * (N : ℝ) * D := by linarith only [(abs_le.mp hE_diff).2]
  have hE_lo : (1 - η) * (N : ℝ) * D ≤ (E.card : ℝ) := by linarith only [(abs_le.mp hE_diff).1]
  -- Variance parameter `V = 2 * α * N`
  set V := 2 * α * (N : ℝ)
  have hV_pos : 0 < V := by positivity
  have hEV : q * (E.card : ℝ) ≤ V := by
    have hmul := mul_le_mul_of_nonneg_left hE_hi hq0
    have heq : q * ((1 + η) * (N : ℝ) * D) = (1 + η) * α * (N : ℝ) := by
      simp only [q]; field_simp [hDpos.ne']
    have hle2 : (1 + η) * α * (N : ℝ) ≤ 2 * α * (N : ℝ) := by
      have haN : 0 ≤ α * (N : ℝ) := mul_nonneg hα0.le hNpos.le
      nlinarith only [hη1, haN]
    linarith only [hmul, heq, hle2]
  have htV : t ≤ 2 * 20 * V := by nlinarith only [ht_small, hα0, hNpos]
  -- Define GoodS via concentration around expectations
  let μ_iso := bernExp E q (fun S => ((iso S).card : ℝ))
  let μ_S := bernExp E q (fun S => (S.card : ℝ))
  let μ_deg : Fin 4 → ZMod n → ℝ := fun i x => bernExp E q (fun S => (survDeg E S i x : ℝ))
  let Bad_iso := E.powerset.filter fun S => t ≤ |((iso S).card : ℝ) - μ_iso|
  let Bad_S := E.powerset.filter fun S => t ≤ |(S.card : ℝ) - μ_S|
  let Bad_deg : Fin 4 → ZMod n → Finset (Finset (ZMod n × ZMod n)) := fun i x =>
    E.powerset.filter fun S => t ≤ |(survDeg E S i x : ℝ) - μ_deg i x|
  let BadAll := Bad_iso ∪ Bad_S ∪ (Finset.univ : Finset (Fin 4)).biUnion fun i =>
    (H.V i).biUnion fun x => Bad_deg i x
  let GoodS := E.powerset \ BadAll
  -- Tail probability of each bad event using c = 20 uniformly
  have htail_iso : ∑ S ∈ Bad_iso, bernWeight E q S ≤
      2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ))) := by
    have h := bernProb_abs_ge_le (E := E) (q := q) (c := 20) (V := V) (t := t)
      hq0 hq1 (by norm_num) hV_pos ht0 hEV htV (f := fun S => ((iso S).card : ℝ))
      (fun S _ e _ _ => (iso_card_lipschitz S e).trans (by norm_num))
    convert h using 2
    simp only [V]; ring
  have htail_S : ∑ S ∈ Bad_S, bernWeight E q S ≤
      2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ))) := by
    have h := bernProb_abs_ge_le (E := E) (q := q) (c := 20) (V := V) (t := t)
      hq0 hq1 (by norm_num) hV_pos ht0 hEV htV (f := fun S => (S.card : ℝ))
      (fun S _ e _ heS => by
        rw [Finset.card_insert_of_notMem heS]; push_cast
        have : ((S.card : ℝ) + 1) - (S.card : ℝ) = 1 := by ring
        rw [this, abs_one]; norm_num)
    convert h using 2
    simp only [V]; ring
  have htail_deg : ∀ i : Fin 4, ∀ x ∈ H.V i,
      ∑ S ∈ Bad_deg i x, bernWeight E q S ≤ 2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ))) := by
    intro i x _
    have h := bernProb_abs_ge_le (E := E) (q := q) (c := 20) (V := V) (t := t)
      hq0 hq1 (by norm_num) hV_pos ht0 hEV htV (f := fun S => (survDeg E S i x : ℝ))
      (fun S _ e _ _ => survDeg_lipschitz hodd E S e i x)
    convert h using 2
    simp only [V]; ring
  -- Union bound: weight of BadAll ≤ 1/2
  have hBad_wt : ∑ S ∈ BadAll, bernWeight E q S ≤ 1 / 2 := by
    set p_err := 2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ)))
    have hsum_u : ∀ A B : Finset (Finset (ZMod n × ZMod n)),
        ∑ S ∈ A ∪ B, bernWeight E q S ≤ (∑ S ∈ A, bernWeight E q S) + ∑ S ∈ B, bernWeight E q S := by
      intro A B
      have hu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := bernWeight E q)
      have hnn : 0 ≤ ∑ S ∈ A ∩ B, bernWeight E q S :=
        Finset.sum_nonneg fun S _ => bernWeight_nonneg hq0 hq1 S
      linarith only [hu, hnn]
    have hbiU : ∑ S ∈ (Finset.univ : Finset (Fin 4)).biUnion (fun i => (H.V i).biUnion fun x => Bad_deg i x),
          bernWeight E q S ≤ 4 * (N : ℝ) * p_err := by
      have h1 := sum_biUnion_le_sum (Finset.univ : Finset (Fin 4))
        (fun i => (H.V i).biUnion fun x => Bad_deg i x) (bernWeight E q)
        (fun S => bernWeight_nonneg hq0 hq1 S)
      have h2 : ∑ i : Fin 4, ∑ S ∈ (H.V i).biUnion (fun x => Bad_deg i x), bernWeight E q S ≤
          ∑ _i : Fin 4, (N : ℝ) * p_err := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi1 := sum_biUnion_le_sum (H.V i) (fun x => Bad_deg i x) (bernWeight E q)
          (fun S => bernWeight_nonneg hq0 hq1 S)
        have hi2 : ∑ x ∈ H.V i, ∑ S ∈ Bad_deg i x, bernWeight E q S ≤ ∑ _x ∈ H.V i, p_err :=
          Finset.sum_le_sum fun x hx => htail_deg i x hx
        have hi3 : ∑ _x ∈ H.V i, p_err = (N : ℝ) * p_err := by
          rw [Finset.sum_const, hN_card i, nsmul_eq_mul]
        linarith only [hi1, hi2, hi3]
      have h3 : ∑ _i : Fin 4, (N : ℝ) * p_err = 4 * (N : ℝ) * p_err := by simp [mul_assoc]
      linarith only [h1, h2, h3]
    have hu1 := hsum_u (Bad_iso ∪ Bad_S)
      ((Finset.univ : Finset (Fin 4)).biUnion fun i => (H.V i).biUnion fun x => Bad_deg i x)
    have hu2 := hsum_u Bad_iso Bad_S
    have hcomb : p_err + p_err + 4 * (N : ℝ) * p_err = (4 * (N : ℝ) + 2) * p_err := by ring
    linarith only [hu1, hu2, htail_iso, htail_S, hbiU, hcomb, htail]
  have hGoodS_wt : (1 / 2 : ℝ) ≤ ∑ S ∈ GoodS, bernWeight E q S := by
    have hBad_sub : BadAll ⊆ E.powerset := by
      refine Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_
      refine Finset.biUnion_subset.mpr fun i _ => Finset.biUnion_subset.mpr fun x _ =>
        Finset.filter_subset _ _
    have hpart := Finset.sum_sdiff hBad_sub (f := bernWeight E q)
    rw [bernExp_sum_weight E q] at hpart
    linarith only [hpart, hBad_wt]
  -- Collision bound `b = ⌊10 * α ^ 2 * N⌋₊`
  set b : ℕ := ⌊10 * α ^ 2 * (N : ℝ)⌋₊
  have hb_lo : 5 * α ^ 2 * (N : ℝ) ≤ (b : ℝ) := by
    have h1 := Nat.sub_one_lt_floor (10 * α ^ 2 * (N : ℝ))
    linarith only [h1, hN_large]
  have hb_hi : (b : ℝ) ≤ 10 * α ^ 2 * (N : ℝ) := Nat.floor_le (by positivity)
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ (b : ℝ) := by linarith only [hb_lo, hN_large]
    exact_mod_cast this
  have hbn : b ≤ n := by
    have : (b : ℝ) ≤ (n : ℝ) := by
      have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
      have h10 : 10 * α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
      nlinarith only [hb_hi, h10, hNn_r, hNpos]
    exact_mod_cast this
  -- Every S ∈ GoodS has iso S ∈ GoodM and (S \ iso S).card ≤ b
  have hGoodS_maps : ∀ S ∈ GoodS, iso S ∈ GoodM ∧ (S \ iso S).card ≤ b := by
    intro S hS
    rcases Finset.mem_sdiff.mp hS with ⟨hSp, hSnotBad⟩
    have hSE : S ⊆ E := Finset.mem_powerset.mp hSp
    have hS_iso : |((iso S).card : ℝ) - μ_iso| < t := by
      by_contra hge
      push Not at hge
      apply hSnotBad
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hSp, hge⟩))
    have hS_card : |(S.card : ℝ) - μ_S| < t := by
      by_contra hge
      push Not at hge
      apply hSnotBad
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hSp, hge⟩))
    have hS_deg : ∀ i : Fin 4, ∀ x ∈ H.V i, |(survDeg E S i x : ℝ) - μ_deg i x| < t := by
      intro i x hx
      by_contra hge
      push Not at hge
      apply hSnotBad
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hSp, hge⟩⟩⟩)
    have hiso_approx := exp_iso_card_approx hodd (hN_card 0) hD hη0 hη1 hα0 hα1 hdeg
    have hiso_dev : |((iso S).card : ℝ) - (N : ℝ) * β| ≤
        (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t := by
      have htri := abs_add_le (((iso S).card : ℝ) - μ_iso) (μ_iso - (N : ℝ) * β)
      have heq : ((iso S).card : ℝ) - (N : ℝ) * β =
          (((iso S).card : ℝ) - μ_iso) + (μ_iso - (N : ℝ) * β) := by ring
      rw [heq]
      linarith only [htri, hS_iso, hiso_approx]
    have hdeg_dev : ∀ i : Fin 4, ∀ x ∈ (H.removeMatching (iso S)).V i,
        |(deg (H.removeMatching (iso S)).edges i x : ℝ) - D * (1 - β) ^ 3| ≤
          D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) + t := by
      intro i x hx
      rw [State.deg_removeMatching_iso hx]
      have hxV : x ∈ H.V i := (Finset.mem_sdiff.mp hx).1
      have h1 := hS_deg i x hxV
      have h2 := exp_survDeg_approx hodd hD hη0 hη1 hα0 hα1 hdeg hxV
      have htri := abs_add_le ((survDeg E S i x : ℝ) - μ_deg i x) (μ_deg i x - D * (1 - β) ^ 3)
      have heq : (survDeg E S i x : ℝ) - D * (1 - β) ^ 3 =
          ((survDeg E S i x : ℝ) - μ_deg i x) + (μ_deg i x - D * (1 - β) ^ 3) := by ring
      rw [heq]
      linarith only [htri, h1, h2]
    have hmem : iso S ∈ GoodM := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((iso_subset S).trans hSE),
        iso_isMatching S, hiso_dev, hdeg_dev⟩
    have hcoll : (S \ iso S).card ≤ b := by
      have hsub_card : ((S \ iso S).card : ℝ) = (S.card : ℝ) - ((iso S).card : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (iso_subset S)]
        exact Nat.cast_sub (Finset.card_le_card (iso_subset S))
      have hμS_eq : μ_S = q * (E.card : ℝ) := exp_S_card E q
      have hS_hi : (S.card : ℝ) ≤ (1 + η) * α * (N : ℝ) + t := by
        have h1 : (S.card : ℝ) ≤ μ_S + t := by linarith only [(abs_le.mp hS_card.le).2]
        have h2 : q * (E.card : ℝ) ≤ (1 + η) * α * (N : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hE_hi hq0
          have heq : q * ((1 + η) * (N : ℝ) * D) = (1 + η) * α * (N : ℝ) := by
            simp only [q]; field_simp [hDpos.ne']
          linarith only [hmul, heq]
        linarith only [h1, h2, hμS_eq]
      have hiso_lo : (N : ℝ) * β - (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) - t ≤ ((iso S).card : ℝ) := by
        linarith only [(abs_le.mp hiso_dev).1]
      have hdiff_le : ((S \ iso S).card : ℝ) ≤ 7 * α ^ 2 * (N : ℝ) := by
        have h1 : (N : ℝ) * (α - β) ≤ 4 * α ^ 2 * (N : ℝ) := by nlinarith only [hβ_lo, hNpos]
        have h2 : η * α * (N : ℝ) ≤ α ^ 2 * (N : ℝ) := by
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη_small hα0.le) hNpos.le
          linarith only [this, show α * α * (N : ℝ) = α ^ 2 * (N : ℝ) by ring]
        have h3 : (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) ≤ α ^ 2 * (N : ℝ) := by
          have hnb : (N : ℝ) * β ≤ α * (N : ℝ) := by nlinarith only [hβ_le, hNpos]
          have hpos_e : 0 ≤ (1 + 6 * α) * η + 20 / D := by positivity
          have hmul := mul_le_mul hnb herr_small hpos_e (by positivity)
          linarith only [hmul, show α * (N : ℝ) * α = α ^ 2 * (N : ℝ) by ring]
        have halg : (1 + η) * α * (N : ℝ) + t -
            ((N : ℝ) * β - (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) - t) =
            (N : ℝ) * (α - β) + η * α * (N : ℝ) +
              (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + 2 * t := by ring
        linarith only [hsub_card, hS_hi, hiso_lo, halg, h1, h2, h3, ht_coll]
      have h7_le : 7 * α ^ 2 * (N : ℝ) ≤ (b : ℝ) := by
        have h1 := Nat.sub_one_lt_floor (10 * α ^ 2 * (N : ℝ))
        linarith only [h1, hN_large]
      exact_mod_cast (hdiff_le.trans h7_le)
    exact ⟨hmem, hcoll⟩
  -- For each M ∈ GoodM, upper-bound the total weight of S ∈ GoodS with iso S = M
  have hfiber : ∀ M ∈ GoodM,
      ∑ S ∈ GoodS.filter (fun S => iso S = M), bernWeight E q S ≤
        (M.card.factorial : ℝ) * Real.exp U := by
    intro M hM
    rcases Finset.mem_filter.mp hM with ⟨hMp, _, hMcard, _⟩
    have hME : M ⊆ E := Finset.mem_powerset.mp hMp
    set m := M.card
    have hm_le_E : m ≤ E.card := Finset.card_le_card hME
    set r := q / (1 - q)
    have h1q_pos : 0 < 1 - q := by linarith only [hq_le]
    have hr_pos : 0 < r := div_pos (by positivity) h1q_pos
    -- Inject fiber into ⋃_{j ≤ b} E.powersetCard j via S ↦ S \ M
    let F := GoodS.filter (fun S => iso S = M)
    have hinj : Set.InjOn (fun S => S \ M) (↑F : Set (Finset (ZMod n × ZMod n))) := by
      intro S₁ h1 S₂ h2 hEq
      dsimp only at hEq
      have hm1 : M ⊆ S₁ := by
        rw [← (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2]; exact iso_subset S₁
      have hm2 : M ⊆ S₂ := by
        rw [← (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2]; exact iso_subset S₂
      calc S₁ = M ∪ (S₁ \ M) := (Finset.union_sdiff_of_subset hm1).symm
        _ = M ∪ (S₂ \ M) := by rw [hEq]
        _ = S₂ := Finset.union_sdiff_of_subset hm2
    have hwt_eq : ∀ S ∈ F,
        bernWeight E q S = q ^ m * (1 - q) ^ (E.card - m) * r ^ (S \ M).card := by
      intro S hS
      have hiso : iso S = M := (Finset.mem_filter.mp hS).2
      have hMS : M ⊆ S := by rw [← hiso]; exact iso_subset S
      have hSE : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS).1).1
      have hScard : S.card = m + (S \ M).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hMS
        omega
      have hdiff_le : (S \ M).card ≤ E.card - m := by
        have : S.card ≤ E.card := Finset.card_le_card hSE
        omega
      unfold bernWeight
      rw [hScard, pow_add]
      have hpow1q : (1 - q) ^ (E.card - m) = (1 - q) ^ (E.card - (m + (S \ M).card)) * (1 - q) ^ (S \ M).card := by
        rw [← pow_add]
        congr 1; omega
      simp only [r, div_pow]
      rw [hpow1q]
      field_simp [(pow_pos h1q_pos _).ne']
    have himg_sub : F.image (fun S => S \ M) ⊆
        (Finset.range (b + 1)).biUnion fun j => E.powersetCard j := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨S, hSF, rfl⟩
      rcases Finset.mem_filter.mp hSF with ⟨hSG, hiso⟩
      have hSE : S ⊆ E := Finset.mem_powerset.mp (Finset.mem_sdiff.mp hSG).1
      have hBcard : (S \ M).card ≤ b := by
        rw [← hiso]; exact (hGoodS_maps S hSG).2
      exact Finset.mem_biUnion.mpr ⟨(S \ M).card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hSE, rfl⟩⟩
    have hsum_F : ∑ S ∈ F, bernWeight E q S ≤
        q ^ m * (1 - q) ^ (E.card - m) *
          ∑ j ∈ Finset.range (b + 1), (E.card.choose j : ℝ) * r ^ j := by
      have h1 : ∑ S ∈ F, bernWeight E q S =
          q ^ m * (1 - q) ^ (E.card - m) * ∑ S ∈ F, r ^ (S \ M).card := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun S hS => hwt_eq S hS
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h2 : ∑ S ∈ F, r ^ (S \ M).card = ∑ B ∈ F.image (fun S => S \ M), r ^ B.card :=
        (Finset.sum_image (f := fun B : Finset (ZMod n × ZMod n) => r ^ B.card)
          (fun S₁ h1 S₂ h2 h => hinj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) h)).symm
      rw [h2]
      calc ∑ B ∈ F.image (fun S => S \ M), r ^ B.card
          ≤ ∑ B ∈ (Finset.range (b + 1)).biUnion (fun j => E.powersetCard j), r ^ B.card :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
        _ ≤ ∑ j ∈ Finset.range (b + 1), ∑ B ∈ E.powersetCard j, r ^ B.card :=
            sum_biUnion_le_sum (Finset.range (b + 1)) (fun j => E.powersetCard j)
              (fun B => r ^ B.card) (fun _ => by positivity)
        _ = ∑ j ∈ Finset.range (b + 1), (E.card.choose j : ℝ) * r ^ j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have : ∑ B ∈ E.powersetCard j, r ^ B.card = ∑ _B ∈ E.powersetCard j, r ^ j :=
              Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.mp hB).2]
            rw [this, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    -- Apply collision_sum_bound
    have hEr_lo : (1 - η) * α * (N : ℝ) ≤ (E.card : ℝ) * r := by
      have hr_ge : q ≤ r := by
        show q ≤ q / (1 - q)
        rw [le_div_iff₀ h1q_pos]
        nlinarith only [hq0, hq1]
      have hqE_lo : (1 - η) * α * (N : ℝ) ≤ (E.card : ℝ) * q := by
        have hmul := mul_le_mul_of_nonneg_right hE_lo hq0
        have heq : ((1 - η) * (N : ℝ) * D) * q = (1 - η) * α * (N : ℝ) := by
          simp only [q]; field_simp [hDpos.ne']
        linarith only [hmul, heq]
      have hmul2 := mul_le_mul_of_nonneg_left hr_ge (Nat.cast_nonneg E.card)
      linarith only [hqE_lo, hmul2]
    have hEr_hi : (E.card : ℝ) * r ≤ 1.2 * α * (N : ℝ) := by
      have hr_le : r ≤ 1.01 * q := by
        show q / (1 - q) ≤ 1.01 * q
        rw [div_le_iff₀ h1q_pos]
        nlinarith only [hq0, hq_le]
      have hqE_hi : (E.card : ℝ) * q ≤ (1 + η) * α * (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hE_hi hq0
        have heq : ((1 + η) * (N : ℝ) * D) * q = (1 + η) * α * (N : ℝ) := by
          simp only [q]; field_simp [hDpos.ne']
        linarith only [hmul, heq]
      have h1 : (E.card : ℝ) * r ≤ (E.card : ℝ) * (1.01 * q) :=
        mul_le_mul_of_nonneg_left hr_le (Nat.cast_nonneg E.card)
      have h2 : 1.01 * (1 + η) ≤ 1.2 := by linarith only [hη1]
      have haN : 0 ≤ α * (N : ℝ) := mul_nonneg hα0.le hNpos.le
      nlinarith only [h1, hqE_hi, h2, haN]
    have hbX : (b : ℝ) ≤ (E.card : ℝ) * r := by
      have : 10 * α ^ 2 ≤ (1 - η) * α := by nlinarith only [hα0, hα1, hη1]
      nlinarith only [hb_hi, hEr_lo, this, hNpos]
    have hcoll_sum := collision_sum_bound (E_card := E.card) hr_pos hb1 hbX
    have hbase_le : Real.exp 1 * (E.card : ℝ) * r / (b : ℝ) ≤ 2 / α := by
      have he1 : Real.exp 1 ≤ 3 := by
        have hb := exp_le_one_add_add_sq (show |(1 : ℝ)| ≤ 1 by norm_num)
        linarith only [hb]
      have hnum : Real.exp 1 * ((E.card : ℝ) * r) ≤ 3 * (1.2 * α * (N : ℝ)) :=
        mul_le_mul he1 hEr_hi (by positivity) (by norm_num)
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hb1)
      rw [div_le_div_iff₀ hb_pos hα0]
      have h1 : Real.exp 1 * (E.card : ℝ) * r * α ≤ 3.6 * α ^ 2 * (N : ℝ) := by
        have := mul_le_mul_of_nonneg_right hnum hα0.le
        linarith only [this, show 3 * (1.2 * α * (N : ℝ)) * α = 3.6 * α ^ 2 * (N : ℝ) by ring,
          show Real.exp 1 * ((E.card : ℝ) * r) * α = Real.exp 1 * (E.card : ℝ) * r * α by ring]
      nlinarith only [h1, hb_lo]
    have hcoll_bound : ∑ j ∈ Finset.range (b + 1), (E.card.choose j : ℝ) * r ^ j ≤
        ((n + 1 : ℕ) : ℝ) * (2 / α) ^ b := by
      have hb1_le : ((b + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hbn 1
      have hpow_le : (Real.exp 1 * (E.card : ℝ) * r / (b : ℝ)) ^ b ≤ (2 / α) ^ b :=
        pow_le_pow_left₀ (by positivity) hbase_le b
      exact hcoll_sum.trans (mul_le_mul hb1_le hpow_le (by positivity) (by positivity))
    have hexp_bound := single_round_fiber_log_bound (n := n) (N := N) (m := m) (E_card := E.card) (b := b)
      hN1 hD hη0 hη1 hα0 hα1 ht0 hN_large hE_lo hm_le_E hb_hi hδm_le hMcard
    exact (hsum_F.trans (mul_le_mul_of_nonneg_left hcoll_bound (by positivity))).trans hexp_bound
  -- Group GoodS by M = iso S ∈ GoodM
  have hgroup : ∑ S ∈ GoodS, bernWeight E q S =
      ∑ M ∈ GoodM, ∑ S ∈ GoodS.filter (fun S => iso S = M), bernWeight E q S :=
    (Finset.sum_fiberwise_of_maps_to (fun S hS => (hGoodS_maps S hS).1) (bernWeight E q)).symm
  have hsum_le : (1 / 2 : ℝ) ≤ Real.exp U * ∑ M ∈ GoodM, (M.card.factorial : ℝ) := by
    calc (1 / 2 : ℝ) ≤ ∑ S ∈ GoodS, bernWeight E q S := hGoodS_wt
      _ = ∑ M ∈ GoodM, ∑ S ∈ GoodS.filter (fun S => iso S = M), bernWeight E q S := hgroup
      _ ≤ ∑ M ∈ GoodM, (M.card.factorial : ℝ) * Real.exp U := Finset.sum_le_sum hfiber
      _ = Real.exp U * ∑ M ∈ GoodM, (M.card.factorial : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hmul := mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos (- U)).le
  have hcancel : Real.exp (- U) * (Real.exp U * ∑ M ∈ GoodM, (M.card.factorial : ℝ)) =
      ∑ M ∈ GoodM, (M.card.factorial : ℝ) := by
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  linarith only [hmul, hcancel, show Real.exp (- U) * (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.exp (- U) by ring]

end SingleRoundNibble

section MultiRoundHelpers

/-- Ordered-partition factorial bound: the number of pairwise-disjoint lists of subsets
of `M` with prescribed sizes `v` and union `M`, multiplied by `∏ v_i!`, is at most `|M|!`. -/
lemma ordered_partitions_factorial_le {α : Type*} [DecidableEq α] :
    ∀ (v : List ℕ) (M : Finset α) (C : Finset (List (Finset α))),
      (∀ L ∈ C, L.map Finset.card = v ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ = M) →
      C.card * (v.map Nat.factorial).prod ≤ M.card.factorial
  | [], M, C, hC => by
    have hsub : C ⊆ {[]} := by
      intro L hL
      have hm : L.map Finset.card = [] := (hC L hL).1
      cases L with
      | nil => exact Finset.mem_singleton_self []
      | cons _ _ => simp at hm
    have hcard : C.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    simpa using hcard.trans (Nat.factorial_pos M.card)
  | a :: v', M, C, hC => by
    by_cases haM : a ≤ M.card
    · let fiber : Finset α → Finset (List (Finset α)) := fun M₁ =>
        (C.filter fun L => L.head? = some M₁).image List.tail
      have hcard_fiber : ∀ M₁ ∈ M.powersetCard a,
          (C.filter fun L => L.head? = some M₁).card = (fiber M₁).card := by
        intro M₁ _
        refine (Finset.card_image_of_injOn ?_).symm
        intro L₁ h1 L₂ h2 htail
        have hh1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hh2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        cases L₁ with
        | nil => simp at hh1
        | cons x xs =>
          cases L₂ with
          | nil => simp at hh2
          | cons y ys =>
            simp only [List.head?_cons, Option.some.injEq] at hh1 hh2
            simp only [List.tail_cons] at htail
            rw [hh1, hh2, htail]
      have hC_cover : C ⊆ (M.powersetCard a).biUnion fun M₁ => C.filter fun L => L.head? = some M₁ := by
        intro L hL
        rcases hC L hL with ⟨hmap, hpw, hunion⟩
        cases L with
        | nil => simp at hmap
        | cons M₁ L' =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          simp only [List.foldr_cons] at hunion
          have hM1_sub : M₁ ⊆ M := by rw [← hunion]; exact Finset.subset_union_left
          exact Finset.mem_biUnion.mpr ⟨M₁, Finset.mem_powersetCard.mpr ⟨hM1_sub, hmap.1⟩,
            Finset.mem_filter.mpr ⟨hL, rfl⟩⟩
      have hC_card_le : C.card ≤ ∑ M₁ ∈ M.powersetCard a, (fiber M₁).card := by
        calc C.card ≤ ((M.powersetCard a).biUnion fun M₁ => C.filter fun L => L.head? = some M₁).card :=
              Finset.card_le_card hC_cover
          _ ≤ ∑ M₁ ∈ M.powersetCard a, (C.filter fun L => L.head? = some M₁).card := Finset.card_biUnion_le
          _ = ∑ M₁ ∈ M.powersetCard a, (fiber M₁).card := Finset.sum_congr rfl hcard_fiber
      have hfib_ih : ∀ M₁ ∈ M.powersetCard a,
          (fiber M₁).card * (v'.map Nat.factorial).prod ≤ (M.card - a).factorial := by
        intro M₁ hM₁
        rcases Finset.mem_powersetCard.mp hM₁ with ⟨hM1_sub, hM1_card⟩
        have hdiff_card : (M \ M₁).card = M.card - a := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hM1_sub, hM1_card]
        rw [← hdiff_card]
        refine ordered_partitions_factorial_le v' (M \ M₁) (fiber M₁) ?_
        intro L' hL'
        rcases Finset.mem_image.mp hL' with ⟨L, hLF, rfl⟩
        rcases Finset.mem_filter.mp hLF with ⟨hLC, hhead⟩
        rcases hC L hLC with ⟨hmap, hpw, hunion⟩
        cases L with
        | nil => simp at hhead
        | cons X xs =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp only [List.tail_cons]
          simp only [List.map_cons, List.cons.injEq] at hmap
          simp only [List.pairwise_cons] at hpw
          simp only [List.foldr_cons] at hunion
          have hdisj_union : Disjoint X (xs.foldr (· ∪ ·) ∅) := by
            rw [Finset.disjoint_left]
            intro e heX heU
            have hmem : ∀ (ys : List (Finset α)), (∀ Y ∈ ys, Disjoint X Y) →
                e ∈ ys.foldr (· ∪ ·) ∅ → False := by
              intro ys
              induction ys with
              | nil => simp
              | cons Y ys ih =>
                intro hall he
                simp only [List.foldr_cons, Finset.mem_union] at he
                rcases he with heY | heys
                · exact Finset.disjoint_left.mp (hall Y (by simp)) heX heY
                · exact ih (fun Z hZ => hall Z (by simp [hZ])) heys
            exact hmem xs hpw.1 heU
          refine ⟨hmap.2, hpw.2, ?_⟩
          rw [← hunion, Finset.union_sdiff_cancel_left hdisj_union]
      calc C.card * ((a :: v').map Nat.factorial).prod
          = C.card * (a.factorial * (v'.map Nat.factorial).prod) := by simp
        _ ≤ (∑ M₁ ∈ M.powersetCard a, (fiber M₁).card) * (a.factorial * (v'.map Nat.factorial).prod) :=
            Nat.mul_le_mul_right _ hC_card_le
        _ = ∑ M₁ ∈ M.powersetCard a, a.factorial * ((fiber M₁).card * (v'.map Nat.factorial).prod) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ _M₁ ∈ M.powersetCard a, a.factorial * (M.card - a).factorial :=
            Finset.sum_le_sum fun M₁ hM₁ => Nat.mul_le_mul_left _ (hfib_ih M₁ hM₁)
        _ = M.card.choose a * a.factorial * (M.card - a).factorial := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]; ring
        _ = M.card.factorial := Nat.choose_mul_factorial_mul_factorial haM
    · have hC_empty : C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro L hL
        rcases hC L hL with ⟨hmap, _, hunion⟩
        cases L with
        | nil => simp at hmap
        | cons M₁ L' =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          simp only [List.foldr_cons] at hunion
          have hsub : M₁ ⊆ M := by rw [← hunion]; exact Finset.subset_union_left
          have hle : a ≤ M.card := by rw [← hmap.1]; exact Finset.card_le_card hsub
          exact haM hle
      rw [hC_empty]; simp

lemma subset_foldr_union {α : Type*} [DecidableEq α] {X : Finset α} :
    ∀ {L : List (Finset α)}, X ∈ L → X ⊆ L.foldr (· ∪ ·) ∅
  | [], hX => by simp at hX
  | Y :: ys, hX => by
    simp only [List.mem_cons] at hX
    simp only [List.foldr_cons]
    rcases hX with rfl | hys
    · exact Finset.subset_union_left
    · exact Finset.Subset.trans (subset_foldr_union hys) Finset.subset_union_right

/-- Factorial-weighted sum over a Finset of `R`-step chains is bounded by
`|Valid| * (n + 1)^R * n!`. -/
lemma chains_weight_le {α : Type*} [DecidableEq α] (R n : ℕ)
    (Valid : Finset (Finset α)) (C : Finset (List (Finset α)))
    (hValid : ∀ M ∈ Valid, M.card ≤ n)
    (hC : ∀ L ∈ C, L.length = R ∧ L.Pairwise Disjoint ∧ L.foldr (· ∪ ·) ∅ ∈ Valid) :
    ∑ L ∈ C, (L.map fun M => (M.card.factorial : ℝ)).prod ≤
      (Valid.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ R * (n.factorial : ℝ) := by
  let Vecs : Finset (List ℕ) :=
    (Finset.univ : Finset (Fin R → Fin (n + 1))).image fun f => List.ofFn fun i => (f i).val
  have hVecs_card : Vecs.card ≤ (n + 1) ^ R := by
    calc Vecs.card ≤ (Finset.univ : Finset (Fin R → Fin (n + 1))).card := Finset.card_image_le
      _ = (n + 1) ^ R := by simp
  have hmaps : ∀ L ∈ C, (L.foldr (· ∪ ·) ∅, L.map Finset.card) ∈ Valid ×ˢ Vecs := by
    intro L hL
    rcases hC L hL with ⟨hlen, _, hmemV⟩
    refine Finset.mem_product.mpr ⟨hmemV, ?_⟩
    have hMle : (L.foldr (· ∪ ·) ∅).card ≤ n := hValid _ hmemV
    have hsub_each : ∀ X ∈ L, X.card < n + 1 := by
      intro X hX
      have := (Finset.card_le_card (subset_foldr_union hX)).trans hMle
      omega
    let f : Fin R → Fin (n + 1) := fun i =>
      ⟨(L.get (i.cast hlen.symm)).card, hsub_each _ (List.get_mem L _)⟩
    refine Finset.mem_image.mpr ⟨f, Finset.mem_univ f, ?_⟩
    refine List.ext_get ?_ ?_
    · simp [hlen]
    · intro idx h1 h2
      simp [f]
  have hgroup : ∑ L ∈ C, (L.map fun M => (M.card.factorial : ℝ)).prod =
      ∑ p ∈ Valid ×ˢ Vecs,
        ∑ L ∈ C.filter (fun L => (L.foldr (· ∪ ·) ∅, L.map Finset.card) = p),
          (L.map fun M => (M.card.factorial : ℝ)).prod :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  rw [hgroup]
  have hfib : ∀ p ∈ Valid ×ˢ Vecs,
      ∑ L ∈ C.filter (fun L => (L.foldr (· ∪ ·) ∅, L.map Finset.card) = p),
        (L.map fun M => (M.card.factorial : ℝ)).prod ≤ (n.factorial : ℝ) := by
    intro p hp
    rcases p with ⟨M, v⟩
    have hM_mem : M ∈ Valid := (Finset.mem_product.mp hp).1
    let F := C.filter fun L => (L.foldr (· ∪ ·) ∅, L.map Finset.card) = (M, v)
    have hprod_eq : ∀ L ∈ F,
        (L.map fun X => (X.card.factorial : ℝ)).prod = ((v.map Nat.factorial).prod : ℝ) := by
      intro L hL
      have hv : L.map Finset.card = v := (Prod.mk.inj (Finset.mem_filter.mp hL).2).2
      rw [← hv, List.map_map]
      have hcast : ∀ (xs : List (Finset α)),
          (xs.map fun X => (X.card.factorial : ℝ)).prod =
            ((xs.map (Nat.factorial ∘ Finset.card)).prod : ℝ) := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih => simp [ih]
      exact hcast L
    have hsum_F : ∑ L ∈ F, (L.map fun X => (X.card.factorial : ℝ)).prod =
        ((F.card * (v.map Nat.factorial).prod : ℕ) : ℝ) := by
      calc ∑ L ∈ F, (L.map fun X => (X.card.factorial : ℝ)).prod
          = ∑ _L ∈ F, ((v.map Nat.factorial).prod : ℝ) := Finset.sum_congr rfl hprod_eq
        _ = (F.card : ℝ) * ((v.map Nat.factorial).prod : ℝ) := by simp
        _ = ((F.card * (v.map Nat.factorial).prod : ℕ) : ℝ) := by push_cast; ring
    rw [hsum_F]
    have hnat : F.card * (v.map Nat.factorial).prod ≤ M.card.factorial := by
      refine ordered_partitions_factorial_le v M F ?_
      intro L hL
      rcases Finset.mem_filter.mp hL with ⟨hLC, heq⟩
      rcases Prod.mk.inj heq with ⟨hu, hv⟩
      exact ⟨hv, (hC L hLC).2.1, hu⟩
    have hfac_le : M.card.factorial ≤ n.factorial := Nat.factorial_le (hValid M hM_mem)
    exact_mod_cast hnat.trans hfac_le
  calc ∑ p ∈ Valid ×ˢ Vecs, _
      ≤ ∑ _p ∈ Valid ×ˢ Vecs, (n.factorial : ℝ) := Finset.sum_le_sum hfib
    _ = ((Valid ×ˢ Vecs).card : ℝ) * (n.factorial : ℝ) := by simp
    _ = (Valid.card : ℝ) * (Vecs.card : ℝ) * (n.factorial : ℝ) := by
        rw [Finset.card_product]; push_cast; ring
    _ ≤ (Valid.card : ℝ) * (((n + 1 : ℕ) : ℝ) ^ R) * (n.factorial : ℝ) := by
        have hV_r : (Vecs.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ R := by exact_mod_cast hVecs_card
        have h1 : (Valid.card : ℝ) * (Vecs.card : ℝ) ≤ (Valid.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ R :=
          mul_le_mul_of_nonneg_left hV_r (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

/-- Exact finite geometric sum for `p = 1 - β`. -/
lemma geom_sum_one_sub {β : ℝ} (hβ : 0 < β) (R : ℕ) :
    ∑ i ∈ Finset.range R, (1 - β) ^ i = (1 - (1 - β) ^ R) / β := by
  have hne : 1 - β ≠ 1 := by linarith only [hβ]
  rw [geom_sum_eq hne]
  have : 1 - β - 1 = -β := by ring
  rw [this]
  field_simp [hβ.ne']
  ring

/-- Upper bound on the finite arithmetic-geometric sum `∑_{i < R} i * (1 - β)^i ≤ (1 - β) / β^2`. -/
lemma arith_geom_sum_one_sub_le {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (R : ℕ) :
    ∑ i ∈ Finset.range R, (i : ℝ) * (1 - β) ^ i ≤ (1 - β) / β ^ 2 := by
  set p := 1 - β
  have hp0 : 0 < p := by linarith only [hβ1]
  cases R with
  | zero => simp; positivity
  | succ m =>
    have hexact : ∀ k : ℕ,
        β ^ 2 * (∑ i ∈ Finset.range (k + 1), (i : ℝ) * p ^ i) +
          (1 + (k : ℝ) * β) * p ^ (k + 1) = p := by
      intro k
      induction k with
      | zero => simp [p]
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hstep : β ^ 2 * (((j + 1 : ℕ) : ℝ) * p ^ (j + 1)) +
              (1 + ((j + 1 : ℕ) : ℝ) * β) * p ^ (j + 2) =
            (1 + (j : ℝ) * β) * p ^ (j + 1) := by
          rw [pow_succ]
          push_cast
          simp only [p]
          ring
        linarith only [ih, hstep]
    have h := hexact m
    have hrem : 0 ≤ (1 + (m : ℝ) * β) * p ^ (m + 1) := by positivity
    have hmul : β ^ 2 * (∑ i ∈ Finset.range (m + 1), (i : ℝ) * p ^ i) ≤ p := by
      linarith only [h, hrem]
    exact (le_div_iff₀' (sq_pos_of_pos hβ0)).mpr hmul

/-- Exact sign-preserving bound `(1 - β) * log (1 - β) ≥ -β` for `β ∈ (0, 1)`. -/
lemma one_sub_mul_log_ge {β : ℝ} (hβ1 : β < 1) :
    -β ≤ (1 - β) * Real.log (1 - β) := by
  have hp : 0 < 1 - β := by linarith only [hβ1]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h1
  have hmul := mul_le_mul_of_nonneg_left h1 hp.le
  have hcancel : (1 - β) * ((1 - β)⁻¹ - 1) = β := by
    field_simp [hp.ne']; ring
  linarith only [hmul, hcancel]

end MultiRoundHelpers

section MultiRoundNibble

/-- Round-`i` invariant for the fixed-schedule Rödl nibble. -/
def RoundInv {n : ℕ} [NeZero n] (L N₀ D₀ : ℕ) (α : ℝ) (i : ℕ) (H : State n) : Prop :=
  let β := α * Real.exp (-4 * α)
  let p := 1 - β
  let N_seq := (N₀ : ℝ) * p ^ i
  let D_seq := (D₀ : ℝ) * p ^ (3 * i)
  let η_seq := (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
  (∀ a : Fin 4, (H.V a).card = (H.V 0).card) ∧
  |((H.V 0).card : ℝ) - N_seq| ≤ (i : ℝ) / (L : ℝ) ^ 9 * N_seq ∧
  ∀ a : Fin 4, ∀ x ∈ H.V a, |(deg H.edges a x : ℝ) - D_seq| ≤ η_seq * D_seq

open Classical in
/-- Good round-`i` matchings from state `H`. -/
noncomputable def GoodStep {n : ℕ} [NeZero n] (L D₀ : ℕ) (α t : ℝ) (i : ℕ) (H : State n) :
    Finset (Finset (ZMod n × ZMod n)) :=
  let β := α * Real.exp (-4 * α)
  let p := 1 - β
  let N := (H.V 0).card
  let D := (D₀ : ℝ) * p ^ (3 * i)
  let η := (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
  H.edges.powerset.filter fun M =>
    IsMatching M ∧
    |(M.card : ℝ) - (N : ℝ) * β| ≤ (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t ∧
    ∀ a : Fin 4, ∀ x ∈ (H.removeMatching M).V a,
      |(deg (H.removeMatching M).edges a x : ℝ) - D * (1 - β) ^ 3| ≤
        D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) + t

/-- Step-level log lower bound depending only on round index `i`. -/
noncomputable def LBStep (n L N₀ D₀ : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  let β := α * Real.exp (-4 * α)
  let p := 1 - β
  let N_seq := (N₀ : ℝ) * p ^ i
  N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) +
  N_seq * β * (4 * (i : ℝ) * Real.log p) -
  (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * N_seq -
  Real.log ((n + 1 : ℕ) : ℝ) - Real.log 2

open Classical in
/-- Single-round preservation of `RoundInv`. -/
lemma round_step_preserves {n L N₀ D₀ R i : ℕ} [NeZero n]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 1000)
    (hL_ge_100k : (100000 : ℝ) ≤ (L : ℝ))
    (hαL : 1000000 ≤ α * (L : ℝ))
    (hn_exp : (L : ℝ) ^ 140 ≤ (n : ℝ))
    (hR_le_L2 : (R : ℝ) ≤ (L : ℝ) ^ 2)
    (hi : i < R)
    (hη_le : (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40) ≤ 2 / (L : ℝ) ^ 10)
    (hNseq_i_lo : (n : ℝ) / (16 * (L : ℝ) ^ 8) ≤ (N₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ i)
    (hD_lo_n : (n : ℝ) / (1024 * (L : ℝ) ^ 24) ≤ (D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * i))
    (hD1_lo_n : (n : ℝ) / (1024 * (L : ℝ) ^ 24) ≤ (D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * (i + 1)))
    (H : State n) (hInv : RoundInv L N₀ D₀ α i H) :
    ∀ M ∈ GoodStep L D₀ α ((n : ℝ) / (L : ℝ) ^ 66) i H,
      RoundInv L N₀ D₀ α (i + 1) (H.removeMatching M) := by
  set β := α * Real.exp (-4 * α)
  set p := 1 - β
  set t := (n : ℝ) / (L : ℝ) ^ 66
  set N := (H.V 0).card
  set N_seq := (N₀ : ℝ) * p ^ i
  set N_seq1 := (N₀ : ℝ) * p ^ (i + 1)
  set D := (D₀ : ℝ) * p ^ (3 * i)
  set D1 := (D₀ : ℝ) * p ^ (3 * (i + 1))
  set η := (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
  rcases hInv with ⟨hV_eq, hN_dev, _⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_ge_100k]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 140 := one_le_pow₀ (by linarith only [hL_ge_100k])
    linarith only [this, hn_exp]
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hβ_lo : 0.995 * α ≤ β := by
    have h1 : 1 - 4 * α ≤ Real.exp (-4 * α) := by linarith only [Real.add_one_le_exp (-4 * α)]
    have h2 : 0.995 ≤ 1 - 4 * α := by linarith only [hα1]
    nlinarith only [hα0, h1, h2]
  have hp_lo : (99 / 100 : ℝ) ≤ p := by linarith only [hβ_le, hα1]
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hNseq_nn : 0 ≤ N_seq := by
    have : 0 ≤ (n : ℝ) / (16 * (L : ℝ) ^ 8) := by positivity
    linarith only [this, hNseq_i_lo]
  have hNseq1_eq : N_seq1 = N_seq * p := by simp only [N_seq1, N_seq, pow_succ]; ring
  have hNseq1_nn : 0 ≤ N_seq1 := by rw [hNseq1_eq]; exact mul_nonneg hNseq_nn hp_pos.le
  have hη_ge : 2 / (L : ℝ) ^ 40 ≤ η := by
    have : (1 : ℝ) ≤ (1 + 3.6 * α) ^ i := one_le_pow₀ (by linarith only [hα0])
    calc 2 / (L : ℝ) ^ 40 = 1 * (2 / (L : ℝ) ^ 40) := (one_mul _).symm
      _ ≤ (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40) := mul_le_mul_of_nonneg_right this (by positivity)
  have hη0 : 0 ≤ η := by positivity
  have hiL9 : (i : ℝ) / (L : ℝ) ^ 9 ≤ 1 / (L : ℝ) ^ 7 := by
    have hi_le : (i : ℝ) ≤ (L : ℝ) ^ 2 := (by exact_mod_cast hi.le : (i : ℝ) ≤ (R : ℝ)).trans hR_le_L2
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have heq : (L : ℝ) ^ 9 = (L : ℝ) ^ 2 * (L : ℝ) ^ 7 := by rw [← pow_add]
    rw [heq]; exact mul_le_mul_of_nonneg_right hi_le (by positivity)
  have hL7_small : 1 / (L : ℝ) ^ 7 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ (L : ℝ) ^ 7 :=
      (by linarith only [hL_ge_100k] : (100 : ℝ) ≤ (L : ℝ)).trans
        (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
    linarith only [this]
  have hN_lo : (1 - 1 / (L : ℝ) ^ 7) * N_seq ≤ (N : ℝ) := by
    have h1 := (abs_le.mp hN_dev).1
    have h2 := mul_le_mul_of_nonneg_right hiL9 hNseq_nn
    linarith only [h1, h2]
  have hN_hi : (N : ℝ) ≤ (1 + 1 / (L : ℝ) ^ 7) * N_seq := by
    have h1 := (abs_le.mp hN_dev).2
    have h2 := mul_le_mul_of_nonneg_right hiL9 hNseq_nn
    linarith only [h1, h2]
  have hN_lo_n : (n : ℝ) / (32 * (L : ℝ) ^ 8) ≤ (N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * N_seq ≤ (N : ℝ) := by
      have : (1 / 2 : ℝ) ≤ 1 - 1 / (L : ℝ) ^ 7 := by linarith only [hL7_small]
      nlinarith only [hN_lo, this, hNseq_nn]
    linarith only [h1, hNseq_i_lo, show (1 / 2 : ℝ) * ((n : ℝ) / (16 * (L : ℝ) ^ 8)) =
      (n : ℝ) / (32 * (L : ℝ) ^ 8) by ring]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_lo_n
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD_lo_n
  have hD1_pos : 0 < D1 := lt_of_lt_of_le (by positivity) hD1_lo_n
  have hD1_eq : D * (1 - β) ^ 3 = D1 := by
    simp only [D, D1, p]
    rw [show 3 * (i + 1) = 3 * i + 3 by omega, pow_add, mul_assoc]
  have h200D : 200 / D ≤ 1 / (L : ℝ) ^ 42 := by
    have h1 : 200 / D ≤ 200 / ((n : ℝ) / (1024 * (L : ℝ) ^ 24)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_lo_n
    have heq : 200 / ((n : ℝ) / (1024 * (L : ℝ) ^ 24)) = 204800 * (L : ℝ) ^ 24 / (n : ℝ) := by
      field_simp [hn_pos.ne', hL_pos.ne']; ring
    have h2 : 204800 * (L : ℝ) ^ 24 / (n : ℝ) ≤ 1 / (L : ℝ) ^ 42 := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hL66 : 204800 * (L : ℝ) ^ 66 ≤ (L : ℝ) ^ 140 := by
        have hL2 : (204800 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge_100k]
        have hL74 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 74 :=
          pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num)
        calc 204800 * (L : ℝ) ^ 66 ≤ (L : ℝ) ^ 74 * (L : ℝ) ^ 66 :=
              mul_le_mul_of_nonneg_right (hL2.trans hL74) (by positivity)
          _ = (L : ℝ) ^ 140 := by rw [← pow_add]
      have heq2 : 204800 * (L : ℝ) ^ 24 * (L : ℝ) ^ 42 = 204800 * (L : ℝ) ^ 66 := by
        rw [mul_assoc, ← pow_add]
      linarith only [hL66, heq2, hn_exp]
    linarith only [h1, heq, h2]
  have htD1 : t / D1 ≤ 1024 / (L : ℝ) ^ 42 := by
    have h1 : t / D1 ≤ t / ((n : ℝ) / (1024 * (L : ℝ) ^ 24)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hD1_lo_n
    have heq : t / ((n : ℝ) / (1024 * (L : ℝ) ^ 24)) = 1024 / (L : ℝ) ^ 42 := by
      simp only [t]
      have hL66 : (L : ℝ) ^ 66 = (L : ℝ) ^ 24 * (L : ℝ) ^ 42 := by rw [← pow_add]
      rw [hL66]; field_simp [hn_pos.ne', hL_pos.ne']
    linarith only [h1, heq]
  have htNβ : t / ((N : ℝ) * β) ≤ 1 / (L : ℝ) ^ 42 := by
    have h1 : t / ((N : ℝ) * β) ≤ t / (((n : ℝ) / (32 * (L : ℝ) ^ 8)) * (0.995 * α)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hN_lo_n hβ_lo (by positivity) hN_pos.le)
    have heq : t / (((n : ℝ) / (32 * (L : ℝ) ^ 8)) * (0.995 * α)) =
        (32 / 0.995) / (α * (L : ℝ) ^ 58) := by
      simp only [t]
      have hL66 : (L : ℝ) ^ 66 = (L : ℝ) ^ 8 * (L : ℝ) ^ 58 := by rw [← pow_add]
      rw [hL66]; field_simp [hn_pos.ne', hL_pos.ne', hα0.ne']
    have h2 : (32 / 0.995 : ℝ) / (α * (L : ℝ) ^ 58) ≤ 1 / (L : ℝ) ^ 42 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL16 : (L : ℝ) ^ 58 = (L : ℝ) ^ 42 * (L : ℝ) * (L : ℝ) ^ 15 := by
        rw [← pow_succ, ← pow_add]
      rw [hL16]
      have hL15 : (1 : ℝ) ≤ (L : ℝ) ^ 15 := one_le_pow₀ (by linarith only [hL_ge_100k])
      have hcoeff : (32 / 0.995 : ℝ) ≤ α * (L : ℝ) := by linarith only [hαL]
      have hmul : (32 / 0.995 : ℝ) * (L : ℝ) ^ 42 ≤ α * (L : ℝ) * (L : ℝ) ^ 42 :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hmul2 : α * (L : ℝ) * (L : ℝ) ^ 42 ≤ α * (L : ℝ) * (L : ℝ) ^ 42 * (L : ℝ) ^ 15 :=
        le_mul_of_one_le_right (by positivity) hL15
      linarith only [hmul, hmul2, show 1 * (α * ((L : ℝ) ^ 42 * (L : ℝ) * (L : ℝ) ^ 15)) =
        α * (L : ℝ) * (L : ℝ) ^ 42 * (L : ℝ) ^ 15 by ring]
    linarith only [h1, heq, h2]
  set δm := (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * β)
  have hδm_nn : 0 ≤ δm := by positivity
  have hδm_bound : δm ≤ 3 / (L : ℝ) ^ 10 := by
    have h1 : (1 + 6 * α) * η ≤ 2.1 / (L : ℝ) ^ 10 := by
      have h16 : 1 + 6 * α ≤ 1.05 := by linarith only [hα1]
      have hmul := mul_le_mul h16 hη_le hη0 (by norm_num)
      linarith only [hmul, show (1.05 : ℝ) * (2 / (L : ℝ) ^ 10) = 2.1 / (L : ℝ) ^ 10 by ring]
    have h2 : 20 / D ≤ 1 / (L : ℝ) ^ 42 := by
      have : 20 / D ≤ 200 / D := div_le_div_of_nonneg_right (by norm_num) hDpos.le
      linarith only [this, h200D]
    have hL42_le : 1 / (L : ℝ) ^ 42 ≤ 0.4 / (L : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL32 : (L : ℝ) ^ 42 = (L : ℝ) ^ 10 * (L : ℝ) ^ 32 := by rw [← pow_add]
      rw [hL32]
      have h3 : (1 : ℝ) ≤ 0.4 * (L : ℝ) ^ 32 := by
        have : (3 : ℝ) ≤ (L : ℝ) ^ 32 :=
          (by linarith only [hL_ge_100k] : (3 : ℝ) ≤ (L : ℝ)).trans
            (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (L : ℝ) ^ 10)
      linarith only [hmul, show (L : ℝ) ^ 10 * (0.4 * (L : ℝ) ^ 32) = 0.4 * ((L : ℝ) ^ 10 * (L : ℝ) ^ 32) by ring]
    have hsum : 2.1 / (L : ℝ) ^ 10 + 0.4 / (L : ℝ) ^ 10 + 0.4 / (L : ℝ) ^ 10 = 2.9 / (L : ℝ) ^ 10 := by ring
    have h29 : 2.9 / (L : ℝ) ^ 10 ≤ 3 / (L : ℝ) ^ 10 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, h2, htNβ, hL42_le, hsum, h29]
  intro M hM
  rcases Finset.mem_filter.mp hM with ⟨hMp, hMmatch, hMcard, hMdeg⟩
  have hME : M ⊆ H.edges := Finset.mem_powerset.mp hMp
  have hV_new : ∀ a : Fin 4, ((H.removeMatching M).V a).card = ((H.removeMatching M).V 0).card := by
    intro a
    rw [State.card_removeMatching hMmatch hME a, State.card_removeMatching hMmatch hME 0, hV_eq a]
  have hM_le_N : M.card ≤ N := by
    have hsub : M.image (coord 0) ⊆ H.V 0 := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact (State.mem_edges.mp (hME hm)) 0
    have hinj : Set.InjOn (coord 0) (↑M : Set (ZMod n × ZMod n)) := by
      intro a ha b hb hEq; by_contra hne
      exact hMmatch a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne 0 hEq
    calc M.card = (M.image (coord 0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (H.V 0).card := Finset.card_le_card hsub
  have hN_new : |(((H.removeMatching M).V 0).card : ℝ) - N_seq1| ≤
      ((i + 1 : ℕ) : ℝ) / (L : ℝ) ^ 9 * N_seq1 := by
    rw [State.card_removeMatching hMmatch hME 0, Nat.cast_sub hM_le_N]
    have hsplit : ((N : ℝ) - (M.card : ℝ)) - N_seq1 =
        ((N : ℝ) - N_seq) * p - ((M.card : ℝ) - (N : ℝ) * β) := by
      rw [hNseq1_eq]; simp only [p]; ring
    rw [hsplit]
    have hM_dev' : |(M.card : ℝ) - (N : ℝ) * β| ≤ (N : ℝ) * β * δm := by
      have hMcard' : |(M.card : ℝ) - (N : ℝ) * β| ≤ (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t := hMcard
      have heq : (N : ℝ) * β * δm = (N : ℝ) * β * ((1 + 6 * α) * η + 20 / D) + t := by
        simp only [δm]; field_simp [hN_pos.ne', hβ_pos.ne']
      linarith only [hMcard', heq]
    have hM_step : (N : ℝ) * β * δm ≤ 1 / (L : ℝ) ^ 9 * N_seq1 := by
      have h1L7_nn : 0 ≤ 1 + 1 / (L : ℝ) ^ 7 := by positivity
      have h1 : (N : ℝ) * β * δm ≤ ((1 + 1 / (L : ℝ) ^ 7) * N_seq) * p * (3 / (L : ℝ) ^ 10) := by
        have hβp : β ≤ p := by linarith only [hβ_le, hα1, hp_lo]
        have hNβ : (N : ℝ) * β ≤ ((1 + 1 / (L : ℝ) ^ 7) * N_seq) * p :=
          mul_le_mul hN_hi hβp hβ_pos.le (mul_nonneg h1L7_nn hNseq_nn)
        exact mul_le_mul hNβ hδm_bound hδm_nn (mul_nonneg (mul_nonneg h1L7_nn hNseq_nn) hp_pos.le)
      have h2 : (1 + 1 / (L : ℝ) ^ 7) * (3 / (L : ℝ) ^ 10) ≤ 1 / (L : ℝ) ^ 9 := by
        have h11 : 1 + 1 / (L : ℝ) ^ 7 ≤ 2 := by linarith only [hL7_small]
        have hmul := mul_le_mul_of_nonneg_right h11 (by positivity : 0 ≤ 3 / (L : ℝ) ^ 10)
        have h6 : 6 / (L : ℝ) ^ 10 ≤ 1 / (L : ℝ) ^ 9 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have hL10 : (L : ℝ) ^ 10 = (L : ℝ) ^ 9 * (L : ℝ) := pow_succ (L : ℝ) 9
          rw [hL10]
          have h6L : (6 : ℝ) ≤ (L : ℝ) := by linarith only [hL_ge_100k]
          have := mul_le_mul_of_nonneg_left h6L (by positivity : 0 ≤ (L : ℝ) ^ 9)
          linarith only [this]
        linarith only [hmul, h6, show (2 : ℝ) * (3 / (L : ℝ) ^ 10) = 6 / (L : ℝ) ^ 10 by ring]
      have h3 : ((1 + 1 / (L : ℝ) ^ 7) * N_seq) * p * (3 / (L : ℝ) ^ 10) =
          ((1 + 1 / (L : ℝ) ^ 7) * (3 / (L : ℝ) ^ 10)) * N_seq1 := by
        rw [hNseq1_eq]; ring
      have h4 := mul_le_mul_of_nonneg_right h2 hNseq1_nn
      linarith only [h1, h3, h4]
    have htri := abs_sub (((N : ℝ) - N_seq) * p) ((M.card : ℝ) - (N : ℝ) * β)
    have hterm1 : |((N : ℝ) - N_seq) * p| ≤ (i : ℝ) / (L : ℝ) ^ 9 * N_seq1 := by
      rw [abs_mul, abs_of_pos hp_pos, hNseq1_eq]
      have := mul_le_mul_of_nonneg_right hN_dev hp_pos.le
      linarith only [this, show (i : ℝ) / (L : ℝ) ^ 9 * N_seq * p =
        (i : ℝ) / (L : ℝ) ^ 9 * (N_seq * p) by ring]
    have hsum_eq : (i : ℝ) / (L : ℝ) ^ 9 * N_seq1 + 1 / (L : ℝ) ^ 9 * N_seq1 =
        ((i + 1 : ℕ) : ℝ) / (L : ℝ) ^ 9 * N_seq1 := by push_cast; ring
    linarith only [htri, hterm1, hM_dev', hM_step, hsum_eq]
  have hdeg_new : ∀ a : Fin 4, ∀ x ∈ (H.removeMatching M).V a,
      |(deg (H.removeMatching M).edges a x : ℝ) - D1| ≤
        ((1 + 3.6 * α) ^ (i + 1) * (2 / (L : ℝ) ^ 40)) * D1 := by
    intro a x hx
    have h1 : |(deg (H.removeMatching M).edges a x : ℝ) - D * (1 - β) ^ 3| ≤
        D * (1 - β) ^ 3 * ((1 + 3.5 * α) * η + 200 / D) + t := hMdeg a x hx
    rw [hD1_eq] at h1
    have habsorb : 200 / D + t / D1 ≤ 0.1 * α * η := by
      have hsum : 200 / D + t / D1 ≤ 1025 / (L : ℝ) ^ 42 := by
        have heq : 1 / (L : ℝ) ^ 42 + 1024 / (L : ℝ) ^ 42 = 1025 / (L : ℝ) ^ 42 := by ring
        linarith only [h200D, htD1, heq]
      have hlow : 1025 / (L : ℝ) ^ 42 ≤ 0.2 * α / (L : ℝ) ^ 40 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hL42 : (L : ℝ) ^ 42 = (L : ℝ) ^ 40 * (L : ℝ) ^ 2 := by rw [← pow_add]
        rw [hL42]
        have hcoeff : (1025 : ℝ) ≤ 0.2 * α * (L : ℝ) ^ 2 := by
          have h1' : 1025 ≤ 0.2 * (α * (L : ℝ)) := by linarith only [hαL]
          have h2' : 0.2 * (α * (L : ℝ)) ≤ 0.2 * (α * (L : ℝ)) * (L : ℝ) :=
            le_mul_of_one_le_right (by positivity) (by linarith only [hL_ge_100k])
          linarith only [h1', h2', show 0.2 * (α * (L : ℝ)) * (L : ℝ) = 0.2 * α * (L : ℝ) ^ 2 by ring]
        have := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ (L : ℝ) ^ 40)
        linarith only [this, show (L : ℝ) ^ 40 * (0.2 * α * (L : ℝ) ^ 2) =
          0.2 * α * ((L : ℝ) ^ 40 * (L : ℝ) ^ 2) by ring,
          show (L : ℝ) ^ 40 * 1025 = 1025 * (L : ℝ) ^ 40 by ring]
      have hlow2 : 0.2 * α / (L : ℝ) ^ 40 ≤ 0.1 * α * η := by
        have := mul_le_mul_of_nonneg_left hη_ge (by positivity : 0 ≤ 0.1 * α)
        linarith only [this, show 0.1 * α * (2 / (L : ℝ) ^ 40) = 0.2 * α / (L : ℝ) ^ 40 by ring]
      linarith only [hsum, hlow, hlow2]
    have hstep : D1 * ((1 + 3.5 * α) * η + 200 / D) + t ≤
        ((1 + 3.6 * α) ^ (i + 1) * (2 / (L : ℝ) ^ 40)) * D1 := by
      have ht_eq : t = D1 * (t / D1) := by field_simp [hD1_pos.ne']
      have hη_succ : (1 + 3.6 * α) ^ (i + 1) * (2 / (L : ℝ) ^ 40) = (1 + 3.6 * α) * η := by
        simp only [η, pow_succ]; ring
      rw [hη_succ]
      have hle : (1 + 3.5 * α) * η + 200 / D + t / D1 ≤ (1 + 3.6 * α) * η := by
        linarith only [habsorb]
      have hmul := mul_le_mul_of_nonneg_left hle hD1_pos.le
      linarith only [hmul, ht_eq]
    exact h1.trans hstep
  exact ⟨hV_new, hN_new, hdeg_new⟩

/-- Pure arithmetic comparison between `LBStep` and the single-round nibble exponent `-U_act - log 2`. -/
lemma round_step_lb_ineq {n L N₀ D₀ i N : ℕ} {α δm : ℝ}
    (hN1 : 1 ≤ N) (hα0 : 0 < α) (hα1 : α ≤ 1 / 1000)
    (hL_ge_100k : (100000 : ℝ) ≤ (L : ℝ))
    (hη_le : (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40) ≤ 2 / (L : ℝ) ^ 10)
    (hNseq_pos : 0 < (N₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ i)
    (hN_lo : (1 - 1 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ i) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ (1 + 1 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ i))
    (hD_1000 : 1000 ≤ (D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * i))
    (h200D : 200 / ((D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * i)) ≤ 1 / (L : ℝ) ^ 42)
    (hδm_nn : 0 ≤ δm) (hδm_bound : δm ≤ 3 / (L : ℝ) ^ 10) :
    let β := α * Real.exp (-4 * α)
    let D := (D₀ : ℝ) * (1 - β) ^ (3 * i)
    let η := (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
    let U_act :=
      - (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) +
      (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D) * (N : ℝ) +
      Real.log ((n + 1 : ℕ) : ℝ)
    LBStep n L N₀ D₀ α i ≤ - U_act - Real.log 2 := by
  dsimp only
  set β := α * Real.exp (-4 * α)
  set p := 1 - β
  set N_seq := (N₀ : ℝ) * p ^ i
  set D := (D₀ : ℝ) * p ^ (3 * i)
  set η := (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_ge_100k]
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hp_lo : (99 / 100 : ℝ) ≤ p := by linarith only [hβ_le, hα1]
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hp_lt1 : p < 1 := by linarith only [hβ_pos]
  have hNseq_nn : 0 ≤ N_seq := hNseq_pos.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hN1)
  have hDpos : 0 < D := by linarith only [hD_1000]
  have hη0 : 0 ≤ η := by positivity
  have hL7_small : 1 / (L : ℝ) ^ 7 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ (L : ℝ) ^ 7 :=
      (by linarith only [hL_ge_100k] : (100 : ℝ) ≤ (L : ℝ)).trans
        (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
    linarith only [this]
  have hND_prod : N_seq * D = (N₀ : ℝ) * (D₀ : ℝ) * p ^ (4 * i) := by
    simp only [N_seq, D]
    have : p ^ i * p ^ (3 * i) = p ^ (4 * i) := by rw [← pow_add]; congr 1; omega
    linarith only [show (N₀ : ℝ) * p ^ i * ((D₀ : ℝ) * p ^ (3 * i)) =
      (N₀ : ℝ) * (D₀ : ℝ) * (p ^ i * p ^ (3 * i)) by ring,
      congrArg ((N₀ : ℝ) * (D₀ : ℝ) * ·) this]
  have h1L7_pos : 0 < 1 - 1 / (L : ℝ) ^ 7 := by linarith only [hL7_small]
  have hlog_ND : Real.log ((N₀ : ℝ) * (D₀ : ℝ)) + 4 * (i : ℝ) * Real.log p - 2 / (L : ℝ) ^ 7 ≤
      Real.log ((N : ℝ) * D) := by
    have h1 : (1 - 1 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * (D₀ : ℝ) * p ^ (4 * i)) ≤ (N : ℝ) * D := by
      rw [← hND_prod, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hN_lo hDpos.le
    have hN0D0_pos : 0 < (N₀ : ℝ) * (D₀ : ℝ) := by
      have hprod_pos : 0 < N_seq * D := mul_pos hNseq_pos hDpos
      rw [hND_prod] at hprod_pos
      exact pos_of_mul_pos_left hprod_pos (pow_nonneg hp_pos.le _)
    have h2 := Real.log_le_log (mul_pos h1L7_pos (mul_pos hN0D0_pos (pow_pos hp_pos _))) h1
    rw [Real.log_mul h1L7_pos.ne' (mul_pos hN0D0_pos (pow_pos hp_pos _)).ne',
      Real.log_mul hN0D0_pos.ne' (pow_pos hp_pos _).ne', Real.log_pow] at h2
    have hlog1L7 : - 2 / (L : ℝ) ^ 7 ≤ Real.log (1 - 1 / (L : ℝ) ^ 7) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1L7_pos)
      rw [Real.log_inv] at hinv
      have hsub : (1 - 1 / (L : ℝ) ^ 7)⁻¹ - 1 ≤ 2 / (L : ℝ) ^ 7 := by
        rw [sub_le_iff_le_add]
        have hnn : 0 ≤ 1 / (L : ℝ) ^ 7 := by positivity
        have hinv_le : (1 - 1 / (L : ℝ) ^ 7)⁻¹ ≤ 1 + 2 / (L : ℝ) ^ 7 :=
          (inv_le_iff_one_le_mul₀' h1L7_pos).mpr (by
            have halg : (1 - 1 / (L : ℝ) ^ 7) * (1 + 2 / (L : ℝ) ^ 7) =
                1 + (1 / (L : ℝ) ^ 7) * (1 - 2 * (1 / (L : ℝ) ^ 7)) := by ring
            nlinarith only [halg, hnn, hL7_small])
        linarith only [hinv_le]
      linarith only [hinv, hsub, show - (2 / (L : ℝ) ^ 7) = - 2 / (L : ℝ) ^ 7 by ring]
    push_cast at h2
    linarith only [h2, hlog1L7, show (- 2 : ℝ) / (L : ℝ) ^ 7 = - (2 / (L : ℝ) ^ 7) by ring]
  have hlog_ND_nn : 0 ≤ Real.log ((N : ℝ) * D) :=
    Real.log_nonneg (by nlinarith only [show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN1, hD_1000])
  have hδm_L7 : δm ≤ 1 / (L : ℝ) ^ 7 := by
    have h3L : 3 / (L : ℝ) ^ 10 ≤ 1 / (L : ℝ) ^ 7 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hL10 : (L : ℝ) ^ 10 = (L : ℝ) ^ 7 * (L : ℝ) ^ 3 := by rw [← pow_add]
      rw [hL10]
      have : (3 : ℝ) ≤ (L : ℝ) ^ 3 :=
        (by linarith only [hL_ge_100k] : (3 : ℝ) ≤ (L : ℝ)).trans
          (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
      nlinarith only [this, show (0 : ℝ) ≤ (L : ℝ) ^ 7 by positivity]
    linarith only [hδm_bound, h3L]
  have hN1δ : N_seq * (1 - 2 / (L : ℝ) ^ 7) ≤ (N : ℝ) * (1 - δm) := by
    have h1 : 1 - 1 / (L : ℝ) ^ 7 ≤ 1 - δm := by linarith only [hδm_L7]
    have hmul := mul_le_mul hN_lo h1 h1L7_pos.le hN_pos.le
    have hsq : 1 - 2 / (L : ℝ) ^ 7 ≤ (1 - 1 / (L : ℝ) ^ 7) * (1 - 1 / (L : ℝ) ^ 7) := by
      have : (1 - 1 / (L : ℝ) ^ 7) * (1 - 1 / (L : ℝ) ^ 7) - (1 - 2 / (L : ℝ) ^ 7) =
          (1 / (L : ℝ) ^ 7) ^ 2 := by ring
      linarith only [this, sq_nonneg (1 / (L : ℝ) ^ 7)]
    have h2 := mul_le_mul_of_nonneg_left hsq hNseq_nn
    linarith only [hmul, h2, show (1 - 1 / (L : ℝ) ^ 7) * N_seq * (1 - 1 / (L : ℝ) ^ 7) =
      N_seq * ((1 - 1 / (L : ℝ) ^ 7) * (1 - 1 / (L : ℝ) ^ 7)) by ring]
  have hmain_term :
      N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) +
      N_seq * β * (4 * (i : ℝ) * Real.log p) - 2 / (L : ℝ) ^ 7 * N_seq ≤
      (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) := by
    have h1 : N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N : ℝ) * D) ≤
        (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) := by
      have hmul := mul_le_mul_of_nonneg_right hN1δ hβ_pos.le
      have hmul2 := mul_le_mul_of_nonneg_right hmul hlog_ND_nn
      linarith only [hmul2, show N_seq * (1 - 2 / (L : ℝ) ^ 7) * β * Real.log ((N : ℝ) * D) =
        N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N : ℝ) * D) by ring,
        show (N : ℝ) * (1 - δm) * β * Real.log ((N : ℝ) * D) =
        (N : ℝ) * β * (1 - δm) * Real.log ((N : ℝ) * D) by ring]
    have h12 : 0 ≤ 1 - 2 / (L : ℝ) ^ 7 := by
      linarith only [hL7_small, show 2 / (L : ℝ) ^ 7 = 2 * (1 / (L : ℝ) ^ 7) by ring]
    have h2 : N_seq * β * (1 - 2 / (L : ℝ) ^ 7) *
        (Real.log ((N₀ : ℝ) * (D₀ : ℝ)) + 4 * (i : ℝ) * Real.log p - 2 / (L : ℝ) ^ 7) ≤
        N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hlog_ND (mul_nonneg (mul_nonneg hNseq_nn hβ_pos.le) h12)
    have hlogp_le : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp_lt1.le
    have h4i : (4 * (i : ℝ) * Real.log p) ≤ (1 - 2 / (L : ℝ) ^ 7) * (4 * (i : ℝ) * Real.log p) := by
      have hneg : 4 * (i : ℝ) * Real.log p ≤ 0 := by
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        nlinarith only [hlogp_le, hi_nn]
      have hle1 : 1 - 2 / (L : ℝ) ^ 7 ≤ 1 := by
        have : 0 ≤ 2 / (L : ℝ) ^ 7 := by positivity
        linarith only [this]
      nlinarith only [hneg, hle1]
    have h4i_mul := mul_le_mul_of_nonneg_left h4i (mul_nonneg hNseq_nn hβ_pos.le)
    have hβ1 : β * (1 - 2 / (L : ℝ) ^ 7) ≤ 1 := by
      nlinarith only [hβ_pos, hβ_le, hα1, h12, show (0 : ℝ) ≤ 2 / (L : ℝ) ^ 7 by positivity]
    have hrem : N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * (2 / (L : ℝ) ^ 7) ≤ 2 / (L : ℝ) ^ 7 * N_seq := by
      have := mul_le_mul_of_nonneg_right hβ1 (mul_nonneg (by positivity : 0 ≤ 2 / (L : ℝ) ^ 7) hNseq_nn)
      linarith only [this, show β * (1 - 2 / (L : ℝ) ^ 7) * (2 / (L : ℝ) ^ 7 * N_seq) =
        N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * (2 / (L : ℝ) ^ 7) by ring]
    linarith only [h1, h2, h4i_mul, hrem,
      show N_seq * β * (1 - 2 / (L : ℝ) ^ 7) *
        (Real.log ((N₀ : ℝ) * (D₀ : ℝ)) + 4 * (i : ℝ) * Real.log p - 2 / (L : ℝ) ^ 7) =
        N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) +
        N_seq * β * ((1 - 2 / (L : ℝ) ^ 7) * (4 * (i : ℝ) * Real.log p)) -
        N_seq * β * (1 - 2 / (L : ℝ) ^ 7) * (2 / (L : ℝ) ^ 7) by ring]
  have herr_term :
      (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D) * (N : ℝ) ≤
      (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 28 / (L : ℝ) ^ 7) * N_seq := by
    have hlog2a_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith only [hα1])
    have hN_11 : (N : ℝ) ≤ 1.1 * N_seq := by
      have : 1 + 1 / (L : ℝ) ^ 7 ≤ 1.1 := by linarith only [hL7_small]
      nlinarith only [hN_hi, this, hNseq_nn]
    have hη_L7 : η ≤ 1 / (L : ℝ) ^ 7 := by
      have : 2 / (L : ℝ) ^ 10 ≤ 1 / (L : ℝ) ^ 7 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hL10 : (L : ℝ) ^ 10 = (L : ℝ) ^ 7 * (L : ℝ) ^ 3 := by rw [← pow_add]
        rw [hL10]
        have : (2 : ℝ) ≤ (L : ℝ) ^ 3 :=
          (by linarith only [hL_ge_100k] : (2 : ℝ) ≤ (L : ℝ)).trans
            (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
        nlinarith only [this, show (0 : ℝ) ≤ (L : ℝ) ^ 7 by positivity]
      linarith only [hη_le, this]
    have h2aD : 2 * α ^ 2 / D ≤ 1 / (L : ℝ) ^ 7 := by
      have h1 : 2 * α ^ 2 / D ≤ 200 / D :=
        div_le_div_of_nonneg_right (by nlinarith only [hα0, hα1]) hDpos.le
      have h2 : 1 / (L : ℝ) ^ 42 ≤ 1 / (L : ℝ) ^ 7 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num))
      linarith only [h1, h200D, h2]
    have h10a : 10 * α * (δm + η) ≤ 20 / (L : ℝ) ^ 7 := by
      have h1 : δm + η ≤ 2 / (L : ℝ) ^ 7 := by
        have : 1 / (L : ℝ) ^ 7 + 1 / (L : ℝ) ^ 7 = 2 / (L : ℝ) ^ 7 := by ring
        linarith only [hδm_L7, hη_L7, this]
      have h2 : 10 * α ≤ 10 := by linarith only [hα1]
      have h3 := mul_le_mul h2 h1 (add_nonneg hδm_nn hη0) (by norm_num)
      linarith only [h3, show (10 : ℝ) * (2 / (L : ℝ) ^ 7) = 20 / (L : ℝ) ^ 7 by ring]
    have hsum_coeff : 10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 10 * α * (δm + η) + 2 * α ^ 2 / D ≤
        10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 21 / (L : ℝ) ^ 7 := by
      have : 20 / (L : ℝ) ^ 7 + 1 / (L : ℝ) ^ 7 = 21 / (L : ℝ) ^ 7 := by ring
      linarith only [h10a, h2aD, this]
    have hcoeff_nn : 0 ≤ 10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 21 / (L : ℝ) ^ 7 := by positivity
    have hmul := mul_le_mul hsum_coeff hN_11 hN_pos.le hcoeff_nn
    have h11_le : 1.1 * (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 21 / (L : ℝ) ^ 7) ≤
        12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 28 / (L : ℝ) ^ 7 := by
      have h1 : 0 ≤ α ^ 2 := sq_nonneg α
      have h2 : 0 ≤ α ^ 2 * Real.log (2 / α) := mul_nonneg h1 hlog2a_nn
      have h3 : 0 ≤ 1 / (L : ℝ) ^ 7 := by positivity
      have halg : (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 28 / (L : ℝ) ^ 7) -
          1.1 * (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 21 / (L : ℝ) ^ 7) =
          1 * α ^ 2 + 1 * (α ^ 2 * Real.log (2 / α)) + 4.9 * (1 / (L : ℝ) ^ 7) := by ring
      linarith only [halg, h1, h2, h3]
    have hmul2 := mul_le_mul_of_nonneg_right h11_le hNseq_nn
    linarith only [hmul, hmul2,
      show (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 21 / (L : ℝ) ^ 7) * (1.1 * N_seq) =
        1.1 * (10 * α ^ 2 + 10 * α ^ 2 * Real.log (2 / α) + 21 / (L : ℝ) ^ 7) * N_seq by ring]
  have halg : (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 28 / (L : ℝ) ^ 7) * N_seq +
        2 / (L : ℝ) ^ 7 * N_seq =
      (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * N_seq := by ring
  simp only [LBStep]
  linarith only [hmain_term, herr_term, halg]

open Classical in
/-- Single-round factorial-weight lower bound in terms of `LBStep`. -/
lemma round_step_weight_lb {n L N₀ D₀ R i : ℕ} [NeZero n] (hodd : Odd n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 1000)
    (hL_eq : L = Nat.log 2 n)
    (hL_ge_100k : (100000 : ℝ) ≤ (L : ℝ))
    (hαL : 1000000 ≤ α * (L : ℝ))
    (hn_exp : (L : ℝ) ^ 140 ≤ (n : ℝ))
    (hR_le_L2 : (R : ℝ) ≤ (L : ℝ) ^ 2)
    (hi : i < R)
    (hη_le : (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40) ≤ 2 / (L : ℝ) ^ 10)
    (hNseq_i_lo : (n : ℝ) / (16 * (L : ℝ) ^ 8) ≤ (N₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ i)
    (hD_lo_n : (n : ℝ) / (1024 * (L : ℝ) ^ 24) ≤ (D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * i))
    (H : State n) (hInv : RoundInv L N₀ D₀ α i H) :
    Real.exp (LBStep n L N₀ D₀ α i) ≤
      ∑ M ∈ GoodStep L D₀ α ((n : ℝ) / (L : ℝ) ^ 66) i H, (M.card.factorial : ℝ) := by
  set β := α * Real.exp (-4 * α)
  set p := 1 - β
  set t := (n : ℝ) / (L : ℝ) ^ 66
  set N := (H.V 0).card
  set N_seq := (N₀ : ℝ) * p ^ i
  set D := (D₀ : ℝ) * p ^ (3 * i)
  set η := (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
  rcases hInv with ⟨hV_eq, hN_dev, hdeg_i⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_ge_100k]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 140 := one_le_pow₀ (by linarith only [hL_ge_100k])
    linarith only [this, hn_exp]
  have hn_ge_1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 140 := one_le_pow₀ (by linarith only [hL_ge_100k])
    exact_mod_cast (this.trans hn_exp)
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hβ_lo : 0.995 * α ≤ β := by
    have h1 : 1 - 4 * α ≤ Real.exp (-4 * α) := by linarith only [Real.add_one_le_exp (-4 * α)]
    have h2 : 0.995 ≤ 1 - 4 * α := by linarith only [hα1]
    nlinarith only [hα0, h1, h2]
  have hNseq_pos : 0 < N_seq := lt_of_lt_of_le (by positivity) hNseq_i_lo
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 20 := by
    have h1 : 2 / (L : ℝ) ^ 10 ≤ 1 / 20 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (40 : ℝ) ≤ (L : ℝ) ^ 10 :=
        (by linarith only [hL_ge_100k] : (40 : ℝ) ≤ (L : ℝ)).trans
          (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
      linarith only [this]
    linarith only [hη_le, h1]
  have hiL9 : (i : ℝ) / (L : ℝ) ^ 9 ≤ 1 / (L : ℝ) ^ 7 := by
    have hi_le : (i : ℝ) ≤ (L : ℝ) ^ 2 := (by exact_mod_cast hi.le : (i : ℝ) ≤ (R : ℝ)).trans hR_le_L2
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have heq : (L : ℝ) ^ 9 = (L : ℝ) ^ 2 * (L : ℝ) ^ 7 := by rw [← pow_add]
    rw [heq]; exact mul_le_mul_of_nonneg_right hi_le (by positivity)
  have hL7_small : 1 / (L : ℝ) ^ 7 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ (L : ℝ) ^ 7 :=
      (by linarith only [hL_ge_100k] : (100 : ℝ) ≤ (L : ℝ)).trans
        (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
    linarith only [this]
  have hN_lo : (1 - 1 / (L : ℝ) ^ 7) * N_seq ≤ (N : ℝ) := by
    have h1 := (abs_le.mp hN_dev).1
    have h2 := mul_le_mul_of_nonneg_right hiL9 hNseq_pos.le
    linarith only [h1, h2]
  have hN_hi : (N : ℝ) ≤ (1 + 1 / (L : ℝ) ^ 7) * N_seq := by
    have h1 := (abs_le.mp hN_dev).2
    have h2 := mul_le_mul_of_nonneg_right hiL9 hNseq_pos.le
    linarith only [h1, h2]
  have hN_lo_n : (n : ℝ) / (32 * (L : ℝ) ^ 8) ≤ (N : ℝ) := by
    have h1 : (1 / 2 : ℝ) * N_seq ≤ (N : ℝ) := by
      have : (1 / 2 : ℝ) ≤ 1 - 1 / (L : ℝ) ^ 7 := by linarith only [hL7_small]
      nlinarith only [hN_lo, this, hNseq_pos]
    linarith only [h1, hNseq_i_lo, show (1 / 2 : ℝ) * ((n : ℝ) / (16 * (L : ℝ) ^ 8)) =
      (n : ℝ) / (32 * (L : ℝ) ^ 8) by ring]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_lo_n
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by
      have h32 : 32 * (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 140 := by
        have : (32 : ℝ) ≤ (L : ℝ) ^ 132 :=
          (by linarith only [hL_ge_100k] : (32 : ℝ) ≤ (L : ℝ)).trans
            (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
        calc 32 * (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 132 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_right this (by positivity)
          _ = (L : ℝ) ^ 140 := by rw [← pow_add]
      have : (1 : ℝ) ≤ (n : ℝ) / (32 * (L : ℝ) ^ 8) :=
        (one_le_div (by positivity)).mpr (h32.trans hn_exp)
      exact this.trans hN_lo_n
    exact_mod_cast h1
  have hNn : N ≤ n := by
    have h1 : (H.V 0).card ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
    rwa [ZMod.card n] at h1
  have hD_1000 : 1000 ≤ D := by
    have h1 : 1024000 * (L : ℝ) ^ 24 ≤ (L : ℝ) ^ 140 := by
      have hL2 : (1024000 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge_100k]
      have hL116 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 116 :=
        pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num)
      calc 1024000 * (L : ℝ) ^ 24 ≤ (L : ℝ) ^ 116 * (L : ℝ) ^ 24 :=
            mul_le_mul_of_nonneg_right (hL2.trans hL116) (by positivity)
        _ = (L : ℝ) ^ 140 := by rw [← pow_add]
    have h2 : 1000 ≤ (n : ℝ) / (1024 * (L : ℝ) ^ 24) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h1, hn_exp]
    exact h2.trans hD_lo_n
  have hDpos : 0 < D := by linarith only [hD_1000]
  have h200D : 200 / D ≤ 1 / (L : ℝ) ^ 42 := by
    have h1 : 200 / D ≤ 200 / ((n : ℝ) / (1024 * (L : ℝ) ^ 24)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hD_lo_n
    have heq : 200 / ((n : ℝ) / (1024 * (L : ℝ) ^ 24)) = 204800 * (L : ℝ) ^ 24 / (n : ℝ) := by
      field_simp [hn_pos.ne', hL_pos.ne']; ring
    have h2 : 204800 * (L : ℝ) ^ 24 / (n : ℝ) ≤ 1 / (L : ℝ) ^ 42 := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hL66 : 204800 * (L : ℝ) ^ 66 ≤ (L : ℝ) ^ 140 := by
        have hL2 : (204800 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge_100k]
        have hL74 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 74 :=
          pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num)
        calc 204800 * (L : ℝ) ^ 66 ≤ (L : ℝ) ^ 74 * (L : ℝ) ^ 66 :=
              mul_le_mul_of_nonneg_right (hL2.trans hL74) (by positivity)
          _ = (L : ℝ) ^ 140 := by rw [← pow_add]
      have heq2 : 204800 * (L : ℝ) ^ 24 * (L : ℝ) ^ 42 = 204800 * (L : ℝ) ^ 66 := by
        rw [mul_assoc, ← pow_add]
      linarith only [hL66, heq2, hn_exp]
    linarith only [h1, heq, h2]
  have htNβ : t / ((N : ℝ) * β) ≤ 1 / (L : ℝ) ^ 42 := by
    have h1 : t / ((N : ℝ) * β) ≤ t / (((n : ℝ) / (32 * (L : ℝ) ^ 8)) * (0.995 * α)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul hN_lo_n hβ_lo (by positivity) hN_pos.le)
    have heq : t / (((n : ℝ) / (32 * (L : ℝ) ^ 8)) * (0.995 * α)) =
        (32 / 0.995) / (α * (L : ℝ) ^ 58) := by
      simp only [t]
      have hL66 : (L : ℝ) ^ 66 = (L : ℝ) ^ 8 * (L : ℝ) ^ 58 := by rw [← pow_add]
      rw [hL66]; field_simp [hn_pos.ne', hL_pos.ne', hα0.ne']
    have h2 : (32 / 0.995 : ℝ) / (α * (L : ℝ) ^ 58) ≤ 1 / (L : ℝ) ^ 42 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL16 : (L : ℝ) ^ 58 = (L : ℝ) ^ 42 * (L : ℝ) * (L : ℝ) ^ 15 := by
        rw [← pow_succ, ← pow_add]
      rw [hL16]
      have hL15 : (1 : ℝ) ≤ (L : ℝ) ^ 15 := one_le_pow₀ (by linarith only [hL_ge_100k])
      have hcoeff : (32 / 0.995 : ℝ) ≤ α * (L : ℝ) := by linarith only [hαL]
      have hmul : (32 / 0.995 : ℝ) * (L : ℝ) ^ 42 ≤ α * (L : ℝ) * (L : ℝ) ^ 42 :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      have hmul2 : α * (L : ℝ) * (L : ℝ) ^ 42 ≤ α * (L : ℝ) * (L : ℝ) ^ 42 * (L : ℝ) ^ 15 :=
        le_mul_of_one_le_right (by positivity) hL15
      linarith only [hmul, hmul2, show 1 * (α * ((L : ℝ) ^ 42 * (L : ℝ) * (L : ℝ) ^ 15)) =
        α * (L : ℝ) * (L : ℝ) ^ 42 * (L : ℝ) ^ 15 by ring]
    linarith only [h1, heq, h2]
  set δm := (1 + 6 * α) * η + 20 / D + t / ((N : ℝ) * β)
  have hδm_nn : 0 ≤ δm := by positivity
  have hδm_bound : δm ≤ 3 / (L : ℝ) ^ 10 := by
    have h1 : (1 + 6 * α) * η ≤ 2.1 / (L : ℝ) ^ 10 := by
      have h16 : 1 + 6 * α ≤ 1.05 := by linarith only [hα1]
      have hmul := mul_le_mul h16 hη_le hη0 (by norm_num)
      linarith only [hmul, show (1.05 : ℝ) * (2 / (L : ℝ) ^ 10) = 2.1 / (L : ℝ) ^ 10 by ring]
    have h2 : 20 / D ≤ 1 / (L : ℝ) ^ 42 := by
      have : 20 / D ≤ 200 / D := div_le_div_of_nonneg_right (by norm_num) hDpos.le
      linarith only [this, h200D]
    have hL42_le : 1 / (L : ℝ) ^ 42 ≤ 0.4 / (L : ℝ) ^ 10 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL32 : (L : ℝ) ^ 42 = (L : ℝ) ^ 10 * (L : ℝ) ^ 32 := by rw [← pow_add]
      rw [hL32]
      have h3 : (1 : ℝ) ≤ 0.4 * (L : ℝ) ^ 32 := by
        have : (3 : ℝ) ≤ (L : ℝ) ^ 32 :=
          (by linarith only [hL_ge_100k] : (3 : ℝ) ≤ (L : ℝ)).trans
            (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (L : ℝ) ^ 10)
      linarith only [hmul, show (L : ℝ) ^ 10 * (0.4 * (L : ℝ) ^ 32) = 0.4 * ((L : ℝ) ^ 10 * (L : ℝ) ^ 32) by ring]
    have hsum : 2.1 / (L : ℝ) ^ 10 + 0.4 / (L : ℝ) ^ 10 + 0.4 / (L : ℝ) ^ 10 = 2.9 / (L : ℝ) ^ 10 := by ring
    have h29 : 2.9 / (L : ℝ) ^ 10 ≤ 3 / (L : ℝ) ^ 10 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, h2, htNβ, hL42_le, hsum, h29]
  have ht0 : 0 < t := by positivity
  have hNβ_pos : 0 < (N : ℝ) * β := mul_pos hN_pos hβ_pos
  have ht_small : t ≤ α * (N : ℝ) := by
    have h1 : t ≤ (N : ℝ) * β := by
      have h2 := (div_le_iff₀ hNβ_pos).mp htNβ
      have hL42 : 1 / (L : ℝ) ^ 42 ≤ 1 := (div_le_one (by positivity)).mpr
        (one_le_pow₀ (by linarith only [hL_ge_100k]))
      have h3 := mul_le_mul_of_nonneg_right hL42 hNβ_pos.le
      linarith only [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left hβ_le hN_pos.le
    linarith only [h1, h4, show (N : ℝ) * α = α * (N : ℝ) by ring]
  have ht_coll : 2 * t ≤ α ^ 2 * (N : ℝ) := by
    have h1 : t ≤ ((N : ℝ) * β) / (L : ℝ) ^ 42 := by
      have h2 := (div_le_iff₀ hNβ_pos).mp htNβ
      linarith only [h2, show 1 / (L : ℝ) ^ 42 * ((N : ℝ) * β) = ((N : ℝ) * β) / (L : ℝ) ^ 42 by ring]
    have h2 : 2 * ((N : ℝ) * β / (L : ℝ) ^ 42) ≤ α ^ 2 * (N : ℝ) := by
      have hβL : 2 * β / (L : ℝ) ^ 42 ≤ α ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hL41 : (1 : ℝ) ≤ (L : ℝ) ^ 41 := one_le_pow₀ (by linarith only [hL_ge_100k])
        have h1' : 2 ≤ α * (L : ℝ) := by linarith only [hαL]
        have h2' : 2 ≤ α * (L : ℝ) ^ 42 := by
          rw [show (L : ℝ) ^ 42 = (L : ℝ) * (L : ℝ) ^ 41 by rw [← pow_succ']]
          have := mul_le_mul_of_nonneg_left hL41 (by positivity : 0 ≤ α * (L : ℝ))
          linarith only [h1', this, show α * (L : ℝ) * (L : ℝ) ^ 41 = α * ((L : ℝ) * (L : ℝ) ^ 41) by ring]
        have h3' := mul_le_mul_of_nonneg_left h2' hα0.le
        have h4' : 2 * β ≤ 2 * α := by linarith only [hβ_le]
        linarith only [h3', h4', show α * (α * (L : ℝ) ^ 42) = α ^ 2 * (L : ℝ) ^ 42 by ring]
      have := mul_le_mul_of_nonneg_left hβL hN_pos.le
      linarith only [this, show (N : ℝ) * (2 * β / (L : ℝ) ^ 42) = 2 * ((N : ℝ) * β / (L : ℝ) ^ 42) by ring,
        show (N : ℝ) * α ^ 2 = α ^ 2 * (N : ℝ) by ring]
    linarith only [h1, h2]
  have hη_small : η ≤ α := by
    have : 2 / (L : ℝ) ^ 10 ≤ α := by
      rw [div_le_iff₀ (by positivity)]
      have hL9 : (1 : ℝ) ≤ (L : ℝ) ^ 9 := one_le_pow₀ (by linarith only [hL_ge_100k])
      have hL10 : (L : ℝ) ^ 10 = (L : ℝ) * (L : ℝ) ^ 9 := by rw [← pow_succ']
      rw [hL10]
      have := mul_le_mul_of_nonneg_left hL9 (by positivity : 0 ≤ α * (L : ℝ))
      linarith only [hαL, this, show α * (L : ℝ) * (L : ℝ) ^ 9 = α * ((L : ℝ) * (L : ℝ) ^ 9) by ring]
    linarith only [hη_le, this]
  have herr_small : (1 + 6 * α) * η + 20 / D ≤ α := by
    have : 3 / (L : ℝ) ^ 10 ≤ α := by
      rw [div_le_iff₀ (by positivity)]
      have hL9 : (1 : ℝ) ≤ (L : ℝ) ^ 9 := one_le_pow₀ (by linarith only [hL_ge_100k])
      have hL10 : (L : ℝ) ^ 10 = (L : ℝ) * (L : ℝ) ^ 9 := by rw [← pow_succ']
      rw [hL10]
      have := mul_le_mul_of_nonneg_left hL9 (by positivity : 0 ≤ α * (L : ℝ))
      linarith only [hαL, this, show α * (L : ℝ) * (L : ℝ) ^ 9 = α * ((L : ℝ) * (L : ℝ) ^ 9) by ring]
    have hpos_t : 0 ≤ t / ((N : ℝ) * β) := by positivity
    linarith only [hδm_bound, this, hpos_t]
  have hN_large : 1 ≤ 3 * α ^ 2 * (N : ℝ) := by
    have h1 : 3 * α ^ 2 * ((n : ℝ) / (32 * (L : ℝ) ^ 8)) ≤ 3 * α ^ 2 * (N : ℝ) :=
      mul_le_mul_of_nonneg_left hN_lo_n (by positivity)
    have h2 : 1 ≤ 3 * α ^ 2 * ((n : ℝ) / (32 * (L : ℝ) ^ 8)) := by
      have heq : 3 * α ^ 2 * ((n : ℝ) / (32 * (L : ℝ) ^ 8)) = (3 * α ^ 2 * (n : ℝ)) / (32 * (L : ℝ) ^ 8) := by ring
      rw [heq, one_le_div (by positivity)]
      have hα2 : (1 : ℝ) ≤ (α * (L : ℝ)) ^ 2 := by nlinarith only [hαL]
      have h32 : (32 : ℝ) ≤ 3 * (L : ℝ) ^ 128 := by
        have : (32 : ℝ) ≤ (L : ℝ) ^ 128 :=
          (by linarith only [hL_ge_100k] : (32 : ℝ) ≤ (L : ℝ)).trans
            (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
        linarith only [this]
      calc 32 * (L : ℝ) ^ 8 ≤ 32 * (L : ℝ) ^ 10 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num)) (by norm_num)
        _ ≤ (3 * (L : ℝ) ^ 128) * (L : ℝ) ^ 10 := mul_le_mul_of_nonneg_right h32 (by positivity)
        _ = 3 * (L : ℝ) ^ 138 := by rw [mul_assoc, ← pow_add]
        _ ≤ 3 * ((α * (L : ℝ)) ^ 2 * (L : ℝ) ^ 138) := by
            have := mul_le_mul_of_nonneg_right hα2 (by positivity : 0 ≤ (L : ℝ) ^ 138)
            linarith only [this]
        _ = 3 * α ^ 2 * (L : ℝ) ^ 140 := by rw [mul_pow, mul_assoc, ← pow_add]; ring
        _ ≤ 3 * α ^ 2 * (n : ℝ) := mul_le_mul_of_nonneg_left hn_exp (by positivity)
    exact h2.trans h1
  have hδm_le : δm ≤ 1 / 4 := by
    have : 3 / (L : ℝ) ^ 10 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (12 : ℝ) ≤ (L : ℝ) ^ 10 :=
        (by linarith only [hL_ge_100k] : (12 : ℝ) ≤ (L : ℝ)).trans
          (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
      linarith only [this]
    linarith only [hδm_bound, this]
  have htail : (4 * (N : ℝ) + 2) * (2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ)))) ≤ 1 / 2 := by
    have hNn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
    have hexp_ge : 4 * (L : ℝ) ≤ t ^ 2 / (3200 * α * (N : ℝ)) := by
      have h1 : t ^ 2 / (3200 * α * (n : ℝ)) ≤ t ^ 2 / (3200 * α * (N : ℝ)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
          (mul_le_mul_of_nonneg_left hNn_r (by positivity))
      have heq : t ^ 2 / (3200 * α * (n : ℝ)) = (n : ℝ) / (3200 * α * (L : ℝ) ^ 132) := by
        simp only [t, div_pow]; field_simp [hn_pos.ne', hL_pos.ne', hα0.ne']
      have h2 : 4 * (L : ℝ) ≤ (n : ℝ) / (3200 * α * (L : ℝ) ^ 132) := by
        rw [le_div_iff₀ (by positivity)]
        have hcoeff : 4 * (3200 * α) ≤ (L : ℝ) ^ 7 := by
          have hc : 4 * (3200 * α) ≤ 13 := by linarith only [hα1]
          have h13 : (13 : ℝ) ≤ (L : ℝ) ^ 7 :=
            (by linarith only [hL_ge_100k] : (13 : ℝ) ≤ (L : ℝ)).trans
              (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
          linarith only [hc, h13]
        have hmul : (4 * (3200 * α)) * (L : ℝ) ^ 133 ≤ (L : ℝ) ^ 7 * (L : ℝ) ^ 133 :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
        have hpow140 : (L : ℝ) ^ 7 * (L : ℝ) ^ 133 = (L : ℝ) ^ 140 := by rw [← pow_add]
        have heq2 : 4 * (L : ℝ) * (3200 * α * (L : ℝ) ^ 132) = (4 * (3200 * α)) * (L : ℝ) ^ 133 := by
          rw [show (L : ℝ) ^ 133 = (L : ℝ) * (L : ℝ) ^ 132 by rw [← pow_succ']]; ring
        linarith only [hmul, hpow140, heq2, hn_exp]
      linarith only [h1, heq, h2]
    have hn_lt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      rw [hL_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h4N2 : (4 * (N : ℝ) + 2) * 2 ≤ Real.exp (2 * (L : ℝ)) := by
      have h1 : (4 * (N : ℝ) + 2) * 2 ≤ 12 * (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_1
        linarith only [hNn_r, this]
      have h2 : 12 * (n : ℝ) ≤ 24 * (2 : ℝ) ^ L := by
        rw [pow_succ] at hn_lt; linarith only [hn_lt]
      have h3 : (24 : ℝ) ≤ (Real.exp 1) ^ 4 := by
        have h24 : (24 : ℝ) ≤ (2.5 : ℝ) ^ 4 := by norm_num
        have he25 : (2.5 : ℝ) ≤ Real.exp 1 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this
          linarith only [this]
        exact h24.trans (pow_le_pow_left₀ (by norm_num) he25 4)
      have h4 : 24 * (2 : ℝ) ^ L ≤ Real.exp (4 + (L : ℝ)) := by
        have h2L : (2 : ℝ) ^ L ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h2_le_e L
        have hmul := mul_le_mul h3 h2L (by positivity) (by positivity)
        have heq : (Real.exp 1) ^ 4 * (Real.exp 1) ^ L = Real.exp (4 + (L : ℝ)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        linarith only [hmul, heq]
      have h5 : Real.exp (4 + (L : ℝ)) ≤ Real.exp (2 * (L : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith only [hL_ge_100k])
      linarith only [h1, h2, h4, h5]
    have hexp_le : Real.exp (- t ^ 2 / (3200 * α * (N : ℝ))) ≤ Real.exp (- 4 * (L : ℝ)) :=
      Real.exp_le_exp.mpr (by
        have : - t ^ 2 / (3200 * α * (N : ℝ)) = - (t ^ 2 / (3200 * α * (N : ℝ))) := by ring
        linarith only [this, hexp_ge])
    calc (4 * (N : ℝ) + 2) * (2 * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ))))
        = ((4 * (N : ℝ) + 2) * 2) * Real.exp (- t ^ 2 / (3200 * α * (N : ℝ))) := by ring
      _ ≤ Real.exp (2 * (L : ℝ)) * Real.exp (- 4 * (L : ℝ)) :=
          mul_le_mul h4N2 hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (- 2 * (L : ℝ)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hL_ge_100k])
      _ ≤ 1 / 2 := by
          have hinv := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h2_le_e
          rw [← Real.exp_neg] at hinv
          norm_num at hinv ⊢
          exact hinv
  have hnib := single_round_nibble hodd H N D η α t hV_eq hN1 hNn hD_1000 hη0 hη1 hα0
    (by linarith only [hα1]) hdeg_i ht0 ht_small htail hη_small herr_small ht_coll hN_large hδm_le
  dsimp only at hnib
  have hLB_le := round_step_lb_ineq (n := n) (L := L) (N₀ := N₀) (D₀ := D₀) (i := i) (N := N)
    hN1 hα0 hα1 hL_ge_100k hη_le hNseq_pos hN_lo hN_hi hD_1000 h200D hδm_nn hδm_bound
  dsimp only at hLB_le
  have hexp_LB := Real.exp_le_exp.mpr hLB_le
  rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp_LB
  have hhalf : ∀ x : ℝ, x / 2 = (1 / 2 : ℝ) * x := fun x => by ring
  rw [hhalf] at hexp_LB
  exact hexp_LB.trans hnib

open Classical in
/-- Standalone single-round preservation of `RoundInv` and weight lower bound `LBStep`. -/
lemma round_step_transition {n L N₀ D₀ R i : ℕ} [NeZero n] (hodd : Odd n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 1000)
    (hL_eq : L = Nat.log 2 n)
    (hL_ge_100k : (100000 : ℝ) ≤ (L : ℝ))
    (hαL : 1000000 ≤ α * (L : ℝ))
    (hn_exp : (L : ℝ) ^ 140 ≤ (n : ℝ))
    (hR_le_L2 : (R : ℝ) ≤ (L : ℝ) ^ 2)
    (hi : i < R)
    (hη_le : (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40) ≤ 2 / (L : ℝ) ^ 10)
    (hNseq_i_lo : (n : ℝ) / (16 * (L : ℝ) ^ 8) ≤ (N₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ i)
    (hD_lo_n : (n : ℝ) / (1024 * (L : ℝ) ^ 24) ≤ (D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * i))
    (hD1_lo_n : (n : ℝ) / (1024 * (L : ℝ) ^ 24) ≤ (D₀ : ℝ) * (1 - α * Real.exp (-4 * α)) ^ (3 * (i + 1)))
    (H : State n) (hInv : RoundInv L N₀ D₀ α i H) :
    let t := (n : ℝ) / (L : ℝ) ^ 66
    (∀ M ∈ GoodStep L D₀ α t i H, RoundInv L N₀ D₀ α (i + 1) (H.removeMatching M)) ∧
    Real.exp (LBStep n L N₀ D₀ α i) ≤ ∑ M ∈ GoodStep L D₀ α t i H, (M.card.factorial : ℝ) :=
  ⟨round_step_preserves hα0 hα1 hL_ge_100k hαL hn_exp hR_le_L2 hi hη_le hNseq_i_lo hD_lo_n hD1_lo_n H hInv,
   round_step_weight_lb hodd hα0 hα1 hL_eq hL_ge_100k hαL hn_exp hR_le_L2 hi hη_le hNseq_i_lo hD_lo_n H hInv⟩

open Classical in
/-- Recursive finset of `r`-round matching chains starting at round `i` from state `H`. -/
noncomputable def NibbleChains {n : ℕ} [NeZero n] (L D₀ : ℕ) (α t : ℝ) :
    ℕ → ℕ → State n → Finset (List (Finset (ZMod n × ZMod n)))
  | _, 0, _ => {[]}
  | i, r + 1, H => (GoodStep L D₀ α t i H).biUnion fun M =>
      (NibbleChains L D₀ α t (i + 1) r (H.removeMatching M)).image (fun L => M :: L)

/-- Pure asymptotic evaluation of the summed `LBStep` lower bound. -/
lemma multi_round_asymptotic_bound {n L N₀ D₀ R : ℕ} {ε α : ℝ}
    (hn1 : 1 ≤ n) (hn3 : 3 ≤ n)
    (hL_eq : L = Nat.log 2 n)
    (hε0 : 0 < ε) (hα0 : 0 < α) (hα1 : α ≤ 1 / 1000)
    (hα_eps : α ≤ ε / 2000) (hαlog : α * Real.log (2 / α) ≤ 3 * ε / 2000)
    (hL_ge_100k : (100000 : ℝ) ≤ (L : ℝ))
    (hαL : 1000000 ≤ α * (L : ℝ))
    (hn_exp : (L : ℝ) ^ 140 ≤ (n : ℝ))
    (hN₀_le_n : N₀ ≤ n)
    (hN₀_lo : (n : ℝ) * (1 - 1 / (L : ℝ) ^ 2) ≤ (N₀ : ℝ))
    (hD₀_lo_r : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (D₀ : ℝ))
    (hR_le_L2 : (R : ℝ) ≤ (L : ℝ) ^ 2)
    (hpR_hi : (1 - α * Real.exp (-4 * α)) ^ R ≤ 1 / (L : ℝ) ^ 8) :
    (n : ℝ) * Real.log (n : ℝ) - (3 + ε) * (n : ℝ) ≤
      (∑ j ∈ Finset.range R, LBStep n L N₀ D₀ α j) -
        (R : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n.factorial : ℝ) := by
  set β : ℝ := α * Real.exp (-4 * α)
  set p : ℝ := 1 - β
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_ge_100k]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hβ_lo : 0.995 * α ≤ β := by
    have h1 : 1 - 4 * α ≤ Real.exp (-4 * α) := by linarith only [Real.add_one_le_exp (-4 * α)]
    have h2 : 0.995 ≤ 1 - 4 * α := by linarith only [hα1]
    nlinarith only [hα0, h1, h2]
  have hp_lo : (99 / 100 : ℝ) ≤ p := by linarith only [hβ_le, hα1]
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hp_lt1 : p < 1 := by linarith only [hβ_pos]
  have hsum_LB : ∑ j ∈ Finset.range R, LBStep n L N₀ D₀ α j =
      (N₀ : ℝ) * (1 - p ^ R) * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) +
      4 * (N₀ : ℝ) * β * Real.log p * (∑ j ∈ Finset.range R, (j : ℝ) * p ^ j) -
      (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * (1 - p ^ R) / β) -
      (R : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) := by
    have hgs := geom_sum_one_sub hβ_pos R
    simp only [LBStep]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hs1 : ∑ j ∈ Finset.range R,
        (N₀ : ℝ) * p ^ j * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) =
        (N₀ : ℝ) * (1 - p ^ R) * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) := by
      have : ∀ j, (N₀ : ℝ) * p ^ j * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) =
          ((N₀ : ℝ) * β * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ))) * p ^ j := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum]
      rw [show ∑ j ∈ Finset.range R, p ^ j = (1 - p ^ R) / β from hgs]
      field_simp [hβ_pos.ne']
    have hs2 : ∑ j ∈ Finset.range R, (N₀ : ℝ) * p ^ j * β * (4 * (j : ℝ) * Real.log p) =
        4 * (N₀ : ℝ) * β * Real.log p * (∑ j ∈ Finset.range R, (j : ℝ) * p ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hs3 : ∑ j ∈ Finset.range R,
        (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * p ^ j) =
        (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * (1 - p ^ R) / β) := by
      have : ∀ j, (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * p ^ j) =
          ((12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * (N₀ : ℝ)) * p ^ j := fun _ => by ring
      simp_rw [this, ← Finset.mul_sum]
      rw [show ∑ j ∈ Finset.range R, p ^ j = (1 - p ^ R) / β from hgs]
      ring
    have hs4 : (∑ _j ∈ Finset.range R, Real.log ((n + 1 : ℕ) : ℝ)) +
        (∑ _j ∈ Finset.range R, Real.log 2) =
        (R : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) := by
      simp [Finset.sum_const]; ring
    linarith only [hs1, hs2, hs3, hs4]
  have hlogn_le : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := by
    have hlt : (n : ℝ) < (2 : ℝ) ^ (L + 1) := by
      rw [hL_eq]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h
    calc Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hn_pos hlt.le
      _ = ((L + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (L + 1)
      _ ≤ ((L + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = (L : ℝ) + 1 := by push_cast; ring
  have hT1 : 2 * (n : ℝ) * Real.log (n : ℝ) - (ε / 10) * (n : ℝ) ≤
      (N₀ : ℝ) * (1 - p ^ R) * (1 - 2 / (L : ℝ) ^ 7) * Real.log ((N₀ : ℝ) * (D₀ : ℝ)) := by
    have hL2_gt : 1 / (L : ℝ) ^ 8 ≤ 1 / (L : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num))
    have hL7_gt : 2 / (L : ℝ) ^ 7 ≤ 1 / (L : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL7 : (L : ℝ) ^ 7 = (L : ℝ) ^ 2 * (L : ℝ) ^ 5 := by rw [← pow_add]
      rw [hL7]
      have : (2 : ℝ) ≤ (L : ℝ) ^ 5 :=
        (by linarith only [hL_ge_100k] : (2 : ℝ) ≤ (L : ℝ)).trans
          (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
      nlinarith only [this, show (0 : ℝ) ≤ (L : ℝ) ^ 2 by positivity]
    have hpref : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (N₀ : ℝ) * (1 - p ^ R) * (1 - 2 / (L : ℝ) ^ 7) := by
      have h1 : 1 - 1 / (L : ℝ) ^ 2 ≤ 1 - p ^ R := by linarith only [hpR_hi, hL2_gt]
      have h2 : 1 - 1 / (L : ℝ) ^ 2 ≤ 1 - 2 / (L : ℝ) ^ 7 := by linarith only [hL7_gt]
      have hu : 0 ≤ 1 - 1 / (L : ℝ) ^ 2 := by
        have : 1 / (L : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith only [hL_ge_100k]))
        linarith only [this]
      have h1pR_nn : 0 ≤ 1 - p ^ R := by linarith only [h1, hu]
      have hmul1 := mul_le_mul hN₀_lo h1 hu (Nat.cast_nonneg N₀)
      have hmul2 := mul_le_mul hmul1 h2 hu (mul_nonneg (Nat.cast_nonneg N₀) h1pR_nn)
      have hcube : 1 - 3 / (L : ℝ) ^ 2 ≤ (1 - 1 / (L : ℝ) ^ 2) ^ 3 := by
        have h := one_sub_mul_le_pow (q := 1 / (L : ℝ) ^ 2) (by positivity)
          ((div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith only [hL_ge_100k]))) 3
        push_cast at h
        linarith only [h, show (3 : ℝ) * (1 / (L : ℝ) ^ 2) = 3 / (L : ℝ) ^ 2 by ring]
      have hmul3 := mul_le_mul_of_nonneg_left hcube hn_pos.le
      linarith only [hmul2, hmul3, show (n : ℝ) * (1 - 1 / (L : ℝ) ^ 2) * (1 - 1 / (L : ℝ) ^ 2) *
        (1 - 1 / (L : ℝ) ^ 2) = (n : ℝ) * (1 - 1 / (L : ℝ) ^ 2) ^ 3 by ring]
    have hlog_N0D0 : 2 * Real.log (n : ℝ) - 10 / (L : ℝ) ^ 2 ≤ Real.log ((N₀ : ℝ) * (D₀ : ℝ)) := by
      have h1L2 : 0 < 1 - 3 / (L : ℝ) ^ 2 := by
        have : 3 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hL_ge_100k]
        linarith only [this]
      have hprod : (n : ℝ) ^ 2 * (1 - 3 / (L : ℝ) ^ 2) ^ 2 ≤ (N₀ : ℝ) * (D₀ : ℝ) := by
        have hN₀' : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (N₀ : ℝ) := by
          have hsub : 1 - 3 / (L : ℝ) ^ 2 ≤ 1 - 1 / (L : ℝ) ^ 2 := by
            have : (0 : ℝ) ≤ 2 / (L : ℝ) ^ 2 := by positivity
            linarith only [this, show 1 / (L : ℝ) ^ 2 + 2 / (L : ℝ) ^ 2 = 3 / (L : ℝ) ^ 2 by ring]
          exact (mul_le_mul_of_nonneg_left hsub hn_pos.le).trans hN₀_lo
        have hmul := mul_le_mul hN₀' hD₀_lo_r (mul_nonneg hn_pos.le h1L2.le) (Nat.cast_nonneg N₀)
        linarith only [hmul, show ((n : ℝ) * (1 - 3 / (L : ℝ) ^ 2)) * ((n : ℝ) * (1 - 3 / (L : ℝ) ^ 2)) =
          (n : ℝ) ^ 2 * (1 - 3 / (L : ℝ) ^ 2) ^ 2 by ring]
      have hlog := Real.log_le_log (mul_pos (sq_pos_of_pos hn_pos) (sq_pos_of_pos h1L2)) hprod
      rw [Real.log_mul (sq_pos_of_pos hn_pos).ne' (sq_pos_of_pos h1L2).ne', Real.log_pow, Real.log_pow] at hlog
      have hlog13 : - 5 / (L : ℝ) ^ 2 ≤ Real.log (1 - 3 / (L : ℝ) ^ 2) := by
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1L2)
        rw [Real.log_inv] at hinv
        have h3L : 3 / (L : ℝ) ^ 2 ≤ 1 / 10 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hL_ge_100k]
        have hsub : (1 - 3 / (L : ℝ) ^ 2)⁻¹ - 1 ≤ 5 / (L : ℝ) ^ 2 := by
          rw [sub_le_iff_le_add]
          have hinv_le : (1 - 3 / (L : ℝ) ^ 2)⁻¹ ≤ 1 + 5 / (L : ℝ) ^ 2 :=
            (inv_le_iff_one_le_mul₀' h1L2).mpr (by
              have hnn : 0 ≤ 1 / (L : ℝ) ^ 2 := by positivity
              have halg : (1 - 3 / (L : ℝ) ^ 2) * (1 + 5 / (L : ℝ) ^ 2) =
                  1 + (1 / (L : ℝ) ^ 2) * (2 - 5 * (3 / (L : ℝ) ^ 2)) := by ring
              nlinarith only [halg, hnn, h3L])
          linarith only [hinv_le]
        linarith only [hinv, hsub, show - (5 / (L : ℝ) ^ 2) = - 5 / (L : ℝ) ^ 2 by ring]
      push_cast at hlog
      linarith only [hlog, hlog13, show (2 : ℝ) * ((- 5 : ℝ) / (L : ℝ) ^ 2) = - (10 / (L : ℝ) ^ 2) by ring]
    have hlog_N0D0_nn : 0 ≤ 2 * Real.log (n : ℝ) - 10 / (L : ℝ) ^ 2 := by
      have h1 : 1 ≤ Real.log (n : ℝ) := by
        have : Real.exp 1 ≤ (n : ℝ) := by
          have := exp_le_one_add_add_sq (show |(1 : ℝ)| ≤ 1 by norm_num)
          have hn3_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
          linarith only [this, hn3_r]
        have h := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at h
      have h2 : 10 / (L : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hL_ge_100k]
      linarith only [h1, h2]
    have hpref_nn : 0 ≤ (N₀ : ℝ) * (1 - p ^ R) * (1 - 2 / (L : ℝ) ^ 7) := by
      have h1L2 : 0 ≤ 1 - 3 / (L : ℝ) ^ 2 := by
        have : 3 / (L : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith only [hL_ge_100k])
        linarith only [this]
      exact (mul_nonneg hn_pos.le h1L2).trans hpref
    have hmul := mul_le_mul hpref hlog_N0D0 hlog_N0D0_nn hpref_nn
    have herr : 6 * (Real.log (n : ℝ) / (L : ℝ) ^ 2) + 10 / (L : ℝ) ^ 2 ≤ ε / 10 := by
      have h1 : Real.log (n : ℝ) / (L : ℝ) ^ 2 ≤ 2 / (L : ℝ) := by
        have h2L : Real.log (n : ℝ) ≤ 2 * (L : ℝ) := by linarith only [hlogn_le, hL_ge_100k]
        calc Real.log (n : ℝ) / (L : ℝ) ^ 2 ≤ (2 * (L : ℝ)) / (L : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right h2L (by positivity)
          _ = 2 / (L : ℝ) := by field_simp [hL_pos.ne']
      have h2 : 10 / (L : ℝ) ^ 2 ≤ 1 / (L : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hL_pos]; nlinarith only [hL_ge_100k]
      have h3 : 13 / (L : ℝ) ≤ ε / 10 := by
        have hεL : 1000000 ≤ (ε / 2000) * (L : ℝ) := by nlinarith only [hαL, hα_eps, hL_pos]
        rw [div_le_div_iff₀ hL_pos (by norm_num)]
        linarith only [hεL]
      linarith only [h1, h2, h3, show 6 * (2 / (L : ℝ)) + 1 / (L : ℝ) = 13 / (L : ℝ) by ring]
    have hexp_mul : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) * (2 * Real.log (n : ℝ) - 10 / (L : ℝ) ^ 2) =
        2 * (n : ℝ) * Real.log (n : ℝ) -
        (n : ℝ) * (6 * (Real.log (n : ℝ) / (L : ℝ) ^ 2) + 10 / (L : ℝ) ^ 2) +
        (n : ℝ) * (30 / (L : ℝ) ^ 4) := by ring
    have hpos30 : 0 ≤ (n : ℝ) * (30 / (L : ℝ) ^ 4) := by positivity
    have hmul_e := mul_le_mul_of_nonneg_left herr hn_pos.le
    linarith only [hmul, hexp_mul, hpos30, hmul_e]
  have hT2 : - 4 * (n : ℝ) ≤ 4 * (N₀ : ℝ) * β * Real.log p * (∑ j ∈ Finset.range R, (j : ℝ) * p ^ j) := by
    have hag := arith_geom_sum_one_sub_le hβ_pos (by linarith only [hβ_le, hα1]) R
    have hlogp_le : Real.log p ≤ 0 := Real.log_nonpos hp_pos.le hp_lt1.le
    have hneg_coeff : 4 * (N₀ : ℝ) * β * Real.log p ≤ 0 := by
      have : 0 ≤ 4 * (N₀ : ℝ) * β := by positivity
      nlinarith only [this, hlogp_le]
    have h1 : 4 * (N₀ : ℝ) * β * Real.log p * (p / β ^ 2) ≤
        4 * (N₀ : ℝ) * β * Real.log p * (∑ j ∈ Finset.range R, (j : ℝ) * p ^ j) :=
      mul_le_mul_of_nonpos_left hag hneg_coeff
    have h2 : 4 * (N₀ : ℝ) * β * Real.log p * (p / β ^ 2) = 4 * (N₀ : ℝ) * (p * Real.log p / β) := by
      field_simp [hβ_pos.ne']
    have hplog := one_sub_mul_log_ge (show β < 1 by linarith only [hβ_le, hα1])
    have h3 : -1 ≤ p * Real.log p / β := by
      rw [le_div_iff₀ hβ_pos]
      linarith only [hplog]
    have h4 : - 4 * (N₀ : ℝ) ≤ 4 * (N₀ : ℝ) * (p * Real.log p / β) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * (N₀ : ℝ) by positivity)
      linarith only [this]
    have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀_le_n
    linarith only [h1, h2, h4, hN₀_le]
  have hT3 : (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * ((N₀ : ℝ) * (1 - p ^ R) / β) ≤
      (ε / 10) * (n : ℝ) := by
    have hN₀_le : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀_le_n
    have h1pR : 1 - p ^ R ≤ 1 := by
      have : 0 ≤ p ^ R := by positivity
      linarith only [this]
    have hfrac : (N₀ : ℝ) * (1 - p ^ R) / β ≤ (n : ℝ) / (0.995 * α) := by
      have hnum : (N₀ : ℝ) * (1 - p ^ R) ≤ (n : ℝ) := by
        have h1 := mul_le_mul hN₀_le h1pR (by
          have : p ^ R ≤ 1 := pow_le_one₀ hp_pos.le hp_lt1.le
          linarith only [this]) hn_pos.le
        linarith only [h1]
      exact div_le_div₀ hn_pos.le hnum (by positivity) hβ_lo
    have hlog2a_nn : 0 ≤ Real.log (2 / α) := Real.log_nonneg (by rw [one_le_div hα0]; linarith only [hα1])
    have hmul := mul_le_mul_of_nonneg_left hfrac (by positivity :
      0 ≤ 12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7)
    have hsplit : (12 * α ^ 2 + 12 * α ^ 2 * Real.log (2 / α) + 30 / (L : ℝ) ^ 7) * ((n : ℝ) / (0.995 * α)) =
        ((12 / 0.995) * α + (12 / 0.995) * (α * Real.log (2 / α)) + (30 / 0.995) / (α * (L : ℝ) ^ 7)) * (n : ℝ) := by
      field_simp [hα0.ne', hL_pos.ne']
    have hc1 : (12 / 0.995 : ℝ) * α ≤ ε / 100 := by
      have h12 : (12 / 0.995 : ℝ) * α ≤ 13 * α := mul_le_mul_of_nonneg_right (by norm_num) hα0.le
      linarith only [h12, hα_eps]
    have hc2 : (12 / 0.995 : ℝ) * (α * Real.log (2 / α)) ≤ ε / 50 := by
      have h12 : (12 / 0.995 : ℝ) * (α * Real.log (2 / α)) ≤ 13 * (α * Real.log (2 / α)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hα0.le hlog2a_nn)
      linarith only [h12, hαlog]
    have hc3 : (30 / 0.995 : ℝ) / (α * (L : ℝ) ^ 7) ≤ ε / 100 := by
      have hL7 : (L : ℝ) ^ 7 = (L : ℝ) * (L : ℝ) ^ 6 := by rw [← pow_succ']
      rw [hL7, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 1000000 ≤ α * (L : ℝ) := hαL
      have h2 : 1000000 ≤ ε * (L : ℝ) ^ 6 := by
        have hεL : 1000000 ≤ (ε / 2000) * (L : ℝ) := by nlinarith only [hαL, hα_eps, hL_pos]
        have hL5 : (1 : ℝ) ≤ (L : ℝ) ^ 5 := one_le_pow₀ (by linarith only [hL_ge_100k])
        have hL6 : (L : ℝ) ^ 6 = (L : ℝ) * (L : ℝ) ^ 5 := by rw [← pow_succ']
        rw [hL6]
        have := mul_le_mul_of_nonneg_left hL5 (by positivity : 0 ≤ ε * (L : ℝ))
        linarith only [hεL, this, show ε * (L : ℝ) * (L : ℝ) ^ 5 = ε * ((L : ℝ) * (L : ℝ) ^ 5) by ring]
      have hprod := mul_le_mul h1 h2 (by norm_num) (by positivity)
      have h30 : (30 / 0.995 : ℝ) * 100 ≤ 1000000 * 1000000 := by norm_num
      linarith only [hprod, h30, show ε * (α * ((L : ℝ) * (L : ℝ) ^ 6)) = (α * (L : ℝ)) * (ε * (L : ℝ) ^ 6) by ring]
    have hc_tot : (12 / 0.995 : ℝ) * α + (12 / 0.995) * (α * Real.log (2 / α)) +
        (30 / 0.995) / (α * (L : ℝ) ^ 7) ≤ ε / 10 := by linarith only [hc1, hc2, hc3, hε0]
    have hmul2 := mul_le_mul_of_nonneg_right hc_tot hn_pos.le
    linarith only [hmul, hsplit, hmul2]
  have hlogn1_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) + 1 / (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
    rw [Real.log_div (by positivity) hn_pos.ne'] at h1
    have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      push_cast; field_simp [hn_pos.ne']; ring
    linarith only [h1, hsub]
  have hRlog_small : 2 * (R : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) ≤ (ε / 10) * (n : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      have h := Real.log_le_log (by norm_num) this; rwa [Real.log_exp] at h
    have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn1)
    have hsum : Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2 ≤ 2 * (L : ℝ) := by
      linarith only [hlogn1_le, hlogn_le, hlog2, h1n, hL_ge_100k]
    have hmul : 2 * (R : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) ≤ 4 * (L : ℝ) ^ 3 := by
      have h1 := mul_le_mul hR_le_L2 hsum (by positivity) (by positivity)
      linarith only [h1, show (L : ℝ) ^ 2 * (2 * (L : ℝ)) = 2 * (L : ℝ) ^ 3 by ring]
    have hL3 : 4 * (L : ℝ) ^ 3 ≤ (ε / 10) * (n : ℝ) := by
      have hεL : 1000000 ≤ (ε / 2000) * (L : ℝ) := by nlinarith only [hαL, hα_eps, hL_pos]
      have h1 : 40 ≤ ε * (L : ℝ) := by linarith only [hεL]
      have h2 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 139 := pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num)
      have h3 : 40 * (L : ℝ) ^ 3 ≤ (ε * (L : ℝ)) * (L : ℝ) ^ 139 :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (ε * (L : ℝ)) * (L : ℝ) ^ 139 = ε * (L : ℝ) ^ 140 := by rw [mul_assoc, ← pow_succ']
      have h5 : ε * (L : ℝ) ^ 140 ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hn_exp hε0.le
      linarith only [h3, h4, h5]
    exact hmul.trans hL3
  have hfac_ub : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (ε / 10) * (n : ℝ) := by
    have hf := log_factorial_le n
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have h1 : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogn1_le (by positivity)
    have h2 : ((n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 1 / (n : ℝ)) =
        (n : ℝ) * Real.log (n : ℝ) + Real.log (n : ℝ) + 1 + 1 / (n : ℝ) := by
      rw [hcast]; field_simp [hn_pos.ne']; ring
    have hrem : Real.log (n : ℝ) + 1 + 1 / (n : ℝ) ≤ (ε / 10) * (n : ℝ) := by
      have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn1)
      have hle : Real.log (n : ℝ) + 1 + 1 / (n : ℝ) ≤ 2 * (L : ℝ) := by
        linarith only [hlogn_le, h1n, hL_ge_100k]
      have hεL : 1000000 ≤ (ε / 2000) * (L : ℝ) := by nlinarith only [hαL, hα_eps, hL_pos]
      have hL139 : (L : ℝ) ≤ (L : ℝ) ^ 139 := le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num)
      have hmul : 20 * (L : ℝ) ≤ (ε * (L : ℝ)) * (L : ℝ) ^ 139 :=
        mul_le_mul (by linarith only [hεL]) hL139 hL_pos.le (by positivity)
      have heq : (ε * (L : ℝ)) * (L : ℝ) ^ 139 = ε * (L : ℝ) ^ 140 := by rw [mul_assoc, ← pow_succ']
      have hn' : ε * (L : ℝ) ^ 140 ≤ ε * (n : ℝ) := mul_le_mul_of_nonneg_left hn_exp hε0.le
      linarith only [hle, hmul, heq, hn']
    linarith only [hf, h1, h2, hrem]
  have hR_log2 : (R : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) + (R : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) ≤
      2 * (R : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) + Real.log 2) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hRnn : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith only [hlog2_nn, hRnn]
  have h04 : (ε / 10) * (n : ℝ) + (ε / 10) * (n : ℝ) + (ε / 10) * (n : ℝ) + (ε / 10) * (n : ℝ) ≤
      ε * (n : ℝ) := by nlinarith only [hε0, hn_pos]
  linarith only [hsum_LB, hT1, hT2, hT3, hRlog_small, hfac_ub, hR_log2, h04]

open Classical in
/-- Multi-round fixed-schedule Rödl nibble lower bound on `ZMod n × ZMod n`. -/
lemma multi_round_nibble {n : ℕ} [NeZero n] (hodd : Odd n)
    (H₀ : State n) (D₀ : ℕ) (ε α : ℝ)
    (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 1000)
    (hα_eps : α ≤ ε / 2000) (hαlog : α * Real.log (2 / α) ≤ 3 * ε / 2000)
    (hL_large : max 100000 (1000000 / α) ≤ (Nat.log 2 n : ℝ))
    (hn_exp : (Nat.log 2 n : ℝ) ^ 140 ≤ (n : ℝ))
    (hD₀_lo : n - 3 * (n / (Nat.log 2 n) ^ 2) ≤ D₀) (_hD₀_hi : D₀ ≤ n)
    (hH₀_card : ∀ a : Fin 4, (H₀.V a).card = n - n / (Nat.log 2 n) ^ 2)
    (hH₀_deg : ∀ a : Fin 4, ∀ x ∈ H₀.V a,
      |(deg H₀.edges a x : ℝ) - (D₀ : ℝ)| ≤ ((n / (Nat.log 2 n) ^ 40 : ℕ) : ℝ)) :
    let s := n / (Nat.log 2 n) ^ 2
    let k := n / (Nat.log 2 n) ^ 8
    let Valid := H₀.edges.powerset.filter fun M =>
      IsMatching M ∧ n ≤ M.card + s + k
    0 < Valid.card ∧ -3 - ε ≤ Real.log (Valid.card : ℝ) / (n : ℝ) - Real.log (n : ℝ) := by
  dsimp only
  set L : ℕ := Nat.log 2 n
  set s : ℕ := n / L ^ 2
  set k : ℕ := n / L ^ 8
  set Δ : ℕ := n / L ^ 40
  set N₀ : ℕ := n - s
  set β : ℝ := α * Real.exp (-4 * α)
  set p : ℝ := 1 - β
  set t : ℝ := (n : ℝ) / (L : ℝ) ^ 66
  have hL_ge_100k : (100000 : ℝ) ≤ (L : ℝ) := le_trans (le_max_left _ _) hL_large
  have hL_ge_inv : 1000000 / α ≤ (L : ℝ) := le_trans (le_max_right _ _) hL_large
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith only [hL_ge_100k]
  have hL_nat : 100000 ≤ L := by exact_mod_cast hL_ge_100k
  have hαL : 1000000 ≤ α * (L : ℝ) := by
    have := (div_le_iff₀ hα0).mp hL_ge_inv
    linarith only [this]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) ^ 140 := one_le_pow₀ (by linarith only [hL_ge_100k])
    linarith only [this, hn_exp]
  have hn_ge_100 : 100 ≤ n := by
    have h1 : (100 : ℝ) ≤ (L : ℝ) := by linarith only [hL_ge_100k]
    have h2 : (L : ℝ) ≤ (L : ℝ) ^ 140 := le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num)
    exact_mod_cast (h1.trans (h2.trans hn_exp))
  -- Bounds on β and p
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ α := by
    have : Real.exp (-4 * α) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hα0])
    nlinarith only [hα0, this]
  have hβ_lo : 0.995 * α ≤ β := by
    have h1 : 1 - 4 * α ≤ Real.exp (-4 * α) := by linarith only [Real.add_one_le_exp (-4 * α)]
    have h2 : 0.995 ≤ 1 - 4 * α := by linarith only [hα1]
    nlinarith only [hα0, h1, h2]
  have hp_lo : (99 / 100 : ℝ) ≤ p := by linarith only [hβ_le, hα1]
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hp_lt1 : p < 1 := by linarith only [hβ_pos]
  have hp_le_exp : p ≤ Real.exp (- 0.995 * α) := by
    have : p ≤ Real.exp (-β) := by linarith only [Real.add_one_le_exp (-β)]
    exact this.trans (Real.exp_le_exp.mpr (by linarith only [hβ_lo]))
  -- Bounds on s, k, Δ, N₀, D₀
  have hs_le : (s : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 2 := by
    have h1 : s * L ^ 2 ≤ n := Nat.div_mul_le_self n (L ^ 2)
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
  have hk_le : (k : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 8 := by
    have h1 : k * L ^ 8 ≤ n := Nat.div_mul_le_self n (L ^ 8)
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
  have hk_lo : (n : ℝ) / (2 * (L : ℝ) ^ 8) ≤ (k : ℝ) := by
    have hL8_pos : (0 : ℝ) < (L : ℝ) ^ 8 := by positivity
    have hlt : n < (k + 1) * L ^ 8 := by
      have h1 := Nat.lt_div_mul_add (a := n) (b := L ^ 8) (by positivity)
      have h2 : (k + 1) * L ^ 8 = n / L ^ 8 * L ^ 8 + L ^ 8 := by
        simp only [k]; ring
      omega
    have hlt_r : (n : ℝ) < ((k : ℝ) + 1) * (L : ℝ) ^ 8 := by exact_mod_cast hlt
    have h1 : (n : ℝ) / (L : ℝ) ^ 8 - 1 < (k : ℝ) := by
      have := (div_lt_iff₀ hL8_pos).mpr hlt_r
      linarith only [this]
    have h2 : 2 ≤ (n : ℝ) / (L : ℝ) ^ 8 := by
      rw [le_div_iff₀ hL8_pos]
      have hL8_le : 2 * (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 140 := by
        have h10 : (2 : ℝ) ≤ (L : ℝ) ^ 132 :=
          le_trans (by linarith only [hL_ge_100k]) (le_self_pow₀ (by linarith only [hL_ge_100k]) (by norm_num))
        calc 2 * (L : ℝ) ^ 8 ≤ (L : ℝ) ^ 132 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_right h10 (by positivity)
          _ = (L : ℝ) ^ 140 := by rw [← pow_add]
      linarith only [hL8_le, hn_exp]
    have h3 : (n : ℝ) / (2 * (L : ℝ) ^ 8) = ((n : ℝ) / (L : ℝ) ^ 8) / 2 := by ring
    linarith only [h1, h2, h3]
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_lo
  have hΔ_le : (Δ : ℝ) ≤ (n : ℝ) / (L : ℝ) ^ 40 := by
    have h1 : Δ * L ^ 40 ≤ n := Nat.div_mul_le_self n (L ^ 40)
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h1)
  have hs_le_n10 : 10 * s ≤ n := by
    have : 10 * (s : ℝ) ≤ (n : ℝ) := by
      have h10 : (10 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL_ge_100k]
      have h2 := mul_le_mul_of_nonneg_left hs_le (by norm_num : (0 : ℝ) ≤ 10)
      have h3 : 10 * ((n : ℝ) / (L : ℝ) ^ 2) ≤ (n : ℝ) := by
        rw [show 10 * ((n : ℝ) / (L : ℝ) ^ 2) = (n : ℝ) * (10 / (L : ℝ) ^ 2) by ring]
        exact mul_le_of_le_one_right hn_pos.le ((div_le_one (by positivity)).mpr h10)
      linarith only [h2, h3]
    exact_mod_cast this
  have hN₀_lo : (n : ℝ) * (1 - 1 / (L : ℝ) ^ 2) ≤ (N₀ : ℝ) := by
    have hcast : (N₀ : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
    rw [hcast]
    have : (n : ℝ) * (1 - 1 / (L : ℝ) ^ 2) = (n : ℝ) - (n : ℝ) / (L : ℝ) ^ 2 := by ring
    linarith only [hs_le, this]
  have hN₀_half : (n : ℝ) / 2 ≤ (N₀ : ℝ) := by
    have : 1 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hL_ge_100k]
    nlinarith only [hN₀_lo, this, hn_pos]
  have hD₀_lo_r : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) ≤ (D₀ : ℝ) := by
    have h1 : ((n - 3 * s : ℕ) : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD₀_lo
    have h2 : ((n - 3 * s : ℕ) : ℝ) = (n : ℝ) - 3 * (s : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : (n : ℝ) * (1 - 3 / (L : ℝ) ^ 2) = (n : ℝ) - 3 * ((n : ℝ) / (L : ℝ) ^ 2) := by ring
    linarith only [h1, h2, h3, hs_le]
  have hD₀_half : (n : ℝ) / 2 ≤ (D₀ : ℝ) := by
    have : 3 / (L : ℝ) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hL_ge_100k]
    nlinarith only [hD₀_lo_r, this, hn_pos]
  -- Choose fixed round count R = Nat.find (n * p^r ≤ k / 2)
  have hexR : ∃ r : ℕ, (n : ℝ) * p ^ r ≤ (k : ℝ) / 2 := by
    have htend : Tendsto (fun r : ℕ => (n : ℝ) * p ^ r) atTop (nhds ((n : ℝ) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hp_pos.le hp_lt1).const_mul (n : ℝ)
    rw [mul_zero] at htend
    have hev := (tendsto_order.mp htend).2 ((k : ℝ) / 2) (by positivity)
    rcases hev.exists with ⟨r, hr⟩
    exact ⟨r, hr.le⟩
  set R : ℕ := Nat.find hexR
  have hR_spec : (n : ℝ) * p ^ R ≤ (k : ℝ) / 2 := Nat.find_spec hexR
  have hR_pos : 1 ≤ R := by
    by_contra h0
    have hR0 : R = 0 := by omega
    rw [hR0, pow_zero, mul_one] at hR_spec
    have h1 : (k : ℝ) / 2 < (n : ℝ) := by
      have : (L : ℝ) ^ 8 ≥ 1 := one_le_pow₀ (by linarith only [hL_ge_100k])
      have : (k : ℝ) ≤ (n : ℝ) := hk_le.trans (div_le_self hn_pos.le this)
      linarith only [this, hn_pos]
    linarith only [hR_spec, h1]
  have hR_prev : (k : ℝ) / 2 < (n : ℝ) * p ^ (R - 1) :=
    lt_of_not_ge (Nat.find_min hexR (by omega : R - 1 < R))
  have hpR_lo : 1 / (8 * (L : ℝ) ^ 8) ≤ p ^ R := by
    have h1 : (n : ℝ) / (4 * (L : ℝ) ^ 8) ≤ (n : ℝ) * p ^ (R - 1) := by
      have h4 : (n : ℝ) / (4 * (L : ℝ) ^ 8) = ((n : ℝ) / (2 * (L : ℝ) ^ 8)) / 2 := by ring
      linarith only [hk_lo, hR_prev, h4]
    have h2 : 1 / (4 * (L : ℝ) ^ 8) ≤ p ^ (R - 1) := by
      have hmul : (n : ℝ) * (1 / (4 * (L : ℝ) ^ 8)) ≤ (n : ℝ) * p ^ (R - 1) := by
        have heq : (n : ℝ) * (1 / (4 * (L : ℝ) ^ 8)) = (n : ℝ) / (4 * (L : ℝ) ^ 8) := by ring
        linarith only [h1, heq]
      exact le_of_mul_le_mul_left hmul hn_pos
    have h3 : p ^ R = p ^ (R - 1) * p := by
      conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ]
    rw [h3]
    calc 1 / (8 * (L : ℝ) ^ 8) = (1 / (4 * (L : ℝ) ^ 8)) * (1 / 2) := by ring
      _ ≤ p ^ (R - 1) * p := mul_le_mul h2 (by linarith only [hp_lo]) (by norm_num) (by positivity)
  have hR_le : (R : ℝ) ≤ (8.2 / α) * Real.log (L : ℝ) := by
    have h1 : 1 / (4 * (L : ℝ) ^ 8) ≤ p ^ (R - 1) := by
      have h4 : (n : ℝ) / (4 * (L : ℝ) ^ 8) = ((n : ℝ) / (2 * (L : ℝ) ^ 8)) / 2 := by ring
      have hmul : (n : ℝ) * (1 / (4 * (L : ℝ) ^ 8)) ≤ (n : ℝ) * p ^ (R - 1) := by
        have heq : (n : ℝ) * (1 / (4 * (L : ℝ) ^ 8)) = (n : ℝ) / (4 * (L : ℝ) ^ 8) := by ring
        linarith only [hk_lo, hR_prev, h4, heq]
      exact le_of_mul_le_mul_left hmul hn_pos
    have h2 : p ^ (R - 1) ≤ Real.exp (- 0.995 * α * ((R - 1 : ℕ) : ℝ)) := by
      calc p ^ (R - 1) ≤ (Real.exp (- 0.995 * α)) ^ (R - 1) := pow_le_pow_left₀ hp_pos.le hp_le_exp _
        _ = Real.exp (((R - 1 : ℕ) : ℝ) * (- 0.995 * α)) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (- 0.995 * α * ((R - 1 : ℕ) : ℝ)) := by ring_nf
    have hlog := Real.log_le_log (by positivity) (h1.trans h2)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp] at hlog
    push_cast at hlog
    have hlog4 : Real.log 4 ≤ 1.5 := by
      have : (4 : ℝ) ≤ Real.exp 1.5 := by
        have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.5) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith only [hsum]
      have := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at this
    have hlogL : 10 ≤ Real.log (L : ℝ) := by
      have he10 : Real.exp 10 ≤ 100000 := by
        have h1 : Real.exp 1 ≤ 3 := by
          have := exp_le_one_add_add_sq (show |(1 : ℝ)| ≤ 1 by norm_num)
          linarith only [this]
        have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h10]
        calc (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le h1 10
          _ ≤ 100000 := by norm_num
      have h := Real.log_le_log (Real.exp_pos 10) (he10.trans hL_ge_100k)
      rwa [Real.log_exp] at h
    have hRm1 : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR_pos, Nat.cast_one]
    rw [hRm1] at hlog
    have hmul2 : 0.995 * α * (R : ℝ) ≤ 0.995 * (8.2 * Real.log (L : ℝ)) := by
      have h01 : 0.995 * α ≤ 0.001 := by linarith only [hα1]
      have halg : - 0.995 * α * ((R : ℝ) - 1) = - (0.995 * α * (R : ℝ)) + 0.995 * α := by ring
      linarith only [hlog, hlog4, hlogL, h01, halg]
    have hmul3 : α * (R : ℝ) ≤ 8.2 * Real.log (L : ℝ) := by linarith only [hmul2]
    have hdiv : (R : ℝ) ≤ 8.2 * Real.log (L : ℝ) / α := (le_div_iff₀' hα0).mpr hmul3
    linarith only [hdiv, show 8.2 * Real.log (L : ℝ) / α = (8.2 / α) * Real.log (L : ℝ) by ring]
  have hlogL_le : Real.log (L : ℝ) ≤ (L : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hL_pos]
  have hR_le_L2 : (R : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h1 : (8.2 / α) ≤ (L : ℝ) := by
      have : 8.2 / α ≤ 1000000 / α := div_le_div_of_nonneg_right (by norm_num) hα0.le
      linarith only [this, hL_ge_inv]
    have h2 : (8.2 / α) * Real.log (L : ℝ) ≤ (L : ℝ) * (L : ℝ) :=
      mul_le_mul h1 hlogL_le (Real.log_nonneg (by linarith only [hL_ge_100k])) hL_pos.le
    linarith only [hR_le, h2, show (L : ℝ) * (L : ℝ) = (L : ℝ) ^ 2 by ring]
  -- Define round schedules
  let N_seq : ℕ → ℝ := fun i => (N₀ : ℝ) * p ^ i
  let D_seq : ℕ → ℝ := fun i => (D₀ : ℝ) * p ^ (3 * i)
  let η_seq : ℕ → ℝ := fun i => (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40)
  have hη_bound : ∀ i ≤ R, η_seq i ≤ 2 / (L : ℝ) ^ 10 := by
    intro i hi
    have hi_r : (i : ℝ) ≤ (R : ℝ) := by exact_mod_cast hi
    have h1 : (1 + 3.6 * α) ^ i ≤ Real.exp (3.6 * α * (i : ℝ)) := by
      calc (1 + 3.6 * α) ^ i ≤ (Real.exp (3.6 * α)) ^ i :=
            pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (3.6 * α)]) i
        _ = Real.exp ((i : ℝ) * (3.6 * α)) := (Real.exp_nat_mul _ i).symm
        _ = Real.exp (3.6 * α * (i : ℝ)) := by ring_nf
    have h2 : 3.6 * α * (i : ℝ) ≤ 30 * Real.log (L : ℝ) := by
      have haR : α * (R : ℝ) ≤ 8.2 * Real.log (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left hR_le hα0.le
        have heq : α * ((8.2 / α) * Real.log (L : ℝ)) = 8.2 * Real.log (L : ℝ) := by
          field_simp [hα0.ne']
        linarith only [this, heq]
      have haI : α * (i : ℝ) ≤ α * (R : ℝ) := mul_le_mul_of_nonneg_left hi_r hα0.le
      have hlogL_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by linarith only [hL_ge_100k])
      linarith only [haR, haI, hlogL_nn]
    have h3 : Real.exp (30 * Real.log (L : ℝ)) = (L : ℝ) ^ 30 := by
      rw [show (30 : ℝ) * Real.log (L : ℝ) = ((30 : ℕ) : ℝ) * Real.log (L : ℝ) by norm_num,
        ← Real.log_pow, Real.exp_log (by positivity)]
    have hpow : (1 + 3.6 * α) ^ i ≤ (L : ℝ) ^ 30 :=
      (h1.trans (Real.exp_le_exp.mpr h2)).trans_eq h3
    calc η_seq i = (1 + 3.6 * α) ^ i * (2 / (L : ℝ) ^ 40) := rfl
      _ ≤ (L : ℝ) ^ 30 * (2 / (L : ℝ) ^ 40) := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 / (L : ℝ) ^ 10 := by
          have : (L : ℝ) ^ 40 = (L : ℝ) ^ 30 * (L : ℝ) ^ 10 := by rw [← pow_add]
          rw [this]; field_simp [hL_pos.ne']
  have hpi_lo : ∀ i ≤ R, 1 / (8 * (L : ℝ) ^ 8) ≤ p ^ i := fun i hi =>
    hpR_lo.trans (pow_le_pow_of_le_one hp_pos.le hp_lt1.le hi)
  have hNseq_lo : ∀ i ≤ R, (n : ℝ) / (16 * (L : ℝ) ^ 8) ≤ N_seq i := by
    intro i hi
    have h1 := hpi_lo i hi
    have hmul := mul_le_mul hN₀_half h1 (by positivity) (by positivity)
    linarith only [hmul, show ((n : ℝ) / 2) * (1 / (8 * (L : ℝ) ^ 8)) = (n : ℝ) / (16 * (L : ℝ) ^ 8) by ring]
  have hDseq_lo : ∀ i ≤ R, (n : ℝ) / (1024 * (L : ℝ) ^ 24) ≤ D_seq i := by
    intro i hi
    have h1 := hpi_lo i hi
    have h3 : (1 / (8 * (L : ℝ) ^ 8)) ^ 3 ≤ (p ^ i) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hp3 : (p ^ i) ^ 3 = p ^ (3 * i) := by rw [← pow_mul, mul_comm]
    rw [hp3] at h3
    have hmul := mul_le_mul hD₀_half h3 (by positivity) (by positivity)
    have heq : ((n : ℝ) / 2) * (1 / (8 * (L : ℝ) ^ 8)) ^ 3 = (n : ℝ) / (1024 * (L : ℝ) ^ 24) := by
      field_simp [hL_pos.ne']; ring
    linarith only [hmul, heq]
  -- Key one-step lemma delegated to `round_step_transition`
  have hstep_all : ∀ i < R, ∀ H : State n, RoundInv L N₀ D₀ α i H →
      (∀ M ∈ GoodStep L D₀ α t i H, RoundInv L N₀ D₀ α (i + 1) (H.removeMatching M)) ∧
      Real.exp (LBStep n L N₀ D₀ α i) ≤ ∑ M ∈ GoodStep L D₀ α t i H, (M.card.factorial : ℝ) :=
    fun i hi H hInv => round_step_transition hodd hα0 hα1 rfl hL_ge_100k hαL hn_exp hR_le_L2 hi
      (hη_bound i hi.le) (hNseq_lo i hi.le) (hDseq_lo i hi.le) (hDseq_lo (i + 1) hi) H hInv
  -- Validity & lower bound on NibbleChains by induction on r
  have hChains_prop : ∀ r i (H : State n), i + r = R → RoundInv L N₀ D₀ α i H →
      (∀ C ∈ NibbleChains L D₀ α t i r H,
        C.length = r ∧ C.Pairwise Disjoint ∧
        IsMatching (C.foldr (· ∪ ·) ∅) ∧
        C.foldr (· ∪ ·) ∅ ⊆ H.edges ∧
        (H.V 0).card ≤ (C.foldr (· ∪ ·) ∅).card + k) ∧
      Real.exp (∑ j ∈ Finset.Ico i R, LBStep n L N₀ D₀ α j) ≤
        ∑ C ∈ NibbleChains L D₀ α t i r H, (C.map fun M => (M.card.factorial : ℝ)).prod := by
    intro r
    induction r with
    | zero =>
      intro i H hiR hInv
      have hi_eq : i = R := by omega
      subst hi_eq
      constructor
      · intro C hC
        simp only [NibbleChains, Finset.mem_singleton] at hC
        subst hC
        refine ⟨rfl, List.Pairwise.nil, by simp [IsMatching], Finset.empty_subset _, ?_⟩
        simp only [List.foldr_nil, Finset.card_empty, zero_add]
        rcases hInv with ⟨_, hN_dev, _⟩
        have hN_hi : ((H.V 0).card : ℝ) ≤ (1 + (R : ℝ) / (L : ℝ) ^ 9) * N_seq R := by
          linarith only [(abs_le.mp hN_dev).2]
        have hRL9 : (R : ℝ) / (L : ℝ) ^ 9 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact hR_le_L2.trans (pow_le_pow_right₀ (by linarith only [hL_ge_100k]) (by norm_num))
        have hNseq_R : N_seq R ≤ (k : ℝ) / 2 := by
          have hN₀n : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n s
          have h1 : (N₀ : ℝ) * p ^ R ≤ (n : ℝ) * p ^ R := mul_le_mul_of_nonneg_right hN₀n (by positivity)
          exact h1.trans hR_spec
        have hle_k : ((H.V 0).card : ℝ) ≤ (k : ℝ) := by
          have h1 : (1 + (R : ℝ) / (L : ℝ) ^ 9) * N_seq R ≤ 2 * ((k : ℝ) / 2) :=
            mul_le_mul (by linarith only [hRL9]) hNseq_R (by positivity) (by norm_num)
          linarith only [hN_hi, h1]
        exact_mod_cast hle_k
      · simp [NibbleChains]
    | succ r ih =>
      intro i H hiR hInv
      have hi_lt : i < R := by omega
      rcases hstep_all i hi_lt H hInv with ⟨hpres, hsum_M⟩
      have hdisj_bi : Set.PairwiseDisjoint (GoodStep L D₀ α t i H : Set _)
          (fun M => (NibbleChains L D₀ α t (i + 1) r (H.removeMatching M)).image (fun C => M :: C)) := by
        intro M₁ _ M₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro C h1 h2
        rcases Finset.mem_image.mp h1 with ⟨C₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨C₂, _, hEq⟩
        exact hne (List.cons.inj hEq).1.symm
      constructor
      · intro C hC
        simp only [NibbleChains] at hC
        rcases Finset.mem_biUnion.mp hC with ⟨M, hM, hCim⟩
        rcases Finset.mem_image.mp hCim with ⟨C', hC', rfl⟩
        have hIH := (ih (i + 1) (H.removeMatching M) (by omega) (hpres M hM)).1 C' hC'
        rcases hIH with ⟨hlen', hpw', hmatch', hsub', hcard'⟩
        rcases Finset.mem_filter.mp hM with ⟨hMp, hMmatch, _, _⟩
        have hME : M ⊆ H.edges := Finset.mem_powerset.mp hMp
        have hsub_H : (H.removeMatching M).edges ⊆ H.edges := by
          intro e he
          rw [State.mem_edges] at he ⊢
          intro a; exact (Finset.mem_sdiff.mp (he a)).1
        have hdisj4_M_rem : ∀ e ∈ M, ∀ f ∈ (H.removeMatching M).edges, Disjoint4 e f := by
          intro e he f hf a hEq
          have hf_sdiff := (State.mem_edges.mp hf) a
          exact (Finset.mem_sdiff.mp hf_sdiff).2 (Finset.mem_image.mpr ⟨e, he, hEq⟩)
        have hdisj_M_U : Disjoint M (C'.foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]
          intro e heM heU
          exact hdisj4_M_rem e heM e (hsub' heU) 0 rfl
        have hpw : (M :: C').Pairwise Disjoint := by
          rw [List.pairwise_cons]
          exact ⟨fun Y hY => Finset.disjoint_of_subset_right (subset_foldr_union hY) hdisj_M_U, hpw'⟩
        have hmatch : IsMatching (M ∪ C'.foldr (· ∪ ·) ∅) := by
          intro e he f hf hef
          rcases Finset.mem_union.mp he with heM | heU <;>
          rcases Finset.mem_union.mp hf with hfM | hfU
          · exact hMmatch e heM f hfM hef
          · exact hdisj4_M_rem e heM f (hsub' hfU)
          · exact fun a hEq => hdisj4_M_rem f hfM e (hsub' heU) a hEq.symm
          · exact hmatch' e heU f hfU hef
        have hcard : (H.V 0).card ≤ (M ∪ C'.foldr (· ∪ ·) ∅).card + k := by
          rw [Finset.card_union_of_disjoint hdisj_M_U]
          rw [State.card_removeMatching hMmatch hME 0] at hcard'
          omega
        exact ⟨by simp [hlen'], hpw, hmatch, Finset.union_subset hME (hsub'.trans hsub_H), hcard⟩
      · have hsum_eq : ∑ C ∈ NibbleChains L D₀ α t i (r + 1) H, (C.map fun X => (X.card.factorial : ℝ)).prod =
            ∑ M ∈ GoodStep L D₀ α t i H, (M.card.factorial : ℝ) *
              ∑ C' ∈ NibbleChains L D₀ α t (i + 1) r (H.removeMatching M),
                (C'.map fun X => (X.card.factorial : ℝ)).prod := by
          simp only [NibbleChains]
          rw [Finset.sum_biUnion hdisj_bi]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [Finset.sum_image (fun C₁ _ C₂ _ h => (List.cons.inj h).2), Finset.mul_sum]
          refine Finset.sum_congr rfl fun C' _ => by simp
        rw [hsum_eq]
        have hIco : Finset.Ico i R = insert i (Finset.Ico (i + 1) R) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hi_not : i ∉ Finset.Ico (i + 1) R := by simp
        rw [hIco, Finset.sum_insert hi_not, Real.exp_add]
        calc Real.exp (LBStep n L N₀ D₀ α i) * Real.exp (∑ j ∈ Finset.Ico (i + 1) R, LBStep n L N₀ D₀ α j)
            ≤ (∑ M ∈ GoodStep L D₀ α t i H, (M.card.factorial : ℝ)) *
                Real.exp (∑ j ∈ Finset.Ico (i + 1) R, LBStep n L N₀ D₀ α j) :=
              mul_le_mul_of_nonneg_right hsum_M (Real.exp_pos _).le
          _ = ∑ M ∈ GoodStep L D₀ α t i H, (M.card.factorial : ℝ) *
                Real.exp (∑ j ∈ Finset.Ico (i + 1) R, LBStep n L N₀ D₀ α j) := Finset.sum_mul ..
          _ ≤ ∑ M ∈ GoodStep L D₀ α t i H, (M.card.factorial : ℝ) *
                ∑ C' ∈ NibbleChains L D₀ α t (i + 1) r (H.removeMatching M),
                  (C'.map fun X => (X.card.factorial : ℝ)).prod := by
              refine Finset.sum_le_sum fun M hM => ?_
              exact mul_le_mul_of_nonneg_left
                (ih (i + 1) (H.removeMatching M) (by omega) (hpres M hM)).2 (Nat.cast_nonneg _)
  -- Verify RoundInv 0 H₀
  have hInv0 : RoundInv L N₀ D₀ α 0 H₀ := by
    refine ⟨fun a => by rw [hH₀_card a, hH₀_card 0], ?_, ?_⟩
    · simp only [pow_zero, mul_one, hH₀_card 0, sub_self, abs_zero, Nat.cast_zero, zero_div, zero_mul, le_refl]
    · intro a x hx
      simp only [mul_zero, pow_zero, mul_one, one_mul]
      have h1 := hH₀_deg a x hx
      have h2 : (Δ : ℝ) ≤ (2 / (L : ℝ) ^ 40) * (D₀ : ℝ) := by
        have := mul_le_mul_of_nonneg_left hD₀_half (by positivity : 0 ≤ 2 / (L : ℝ) ^ 40)
        linarith only [hΔ_le, this, show 2 / (L : ℝ) ^ 40 * ((n : ℝ) / 2) = (n : ℝ) / (L : ℝ) ^ 40 by ring]
      exact h1.trans h2
  -- Combine lower bound and upper bound on NibbleChains L D₀ α t 0 R H₀
  set Valid := H₀.edges.powerset.filter fun M => IsMatching M ∧ n ≤ M.card + s + k
  have h0R := hChains_prop R 0 H₀ (zero_add R) hInv0
  have hValid_le_n : ∀ M ∈ Valid, M.card ≤ n := by
    intro M hM
    have hMmatch : IsMatching M := (Finset.mem_filter.mp hM).2.1
    have hinj : Set.InjOn (coord 0) (↑M : Set (ZMod n × ZMod n)) := by
      intro a ha b hb hEq; by_contra hne
      exact hMmatch a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne 0 hEq
    calc M.card = (M.image (coord 0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (ZMod n) := Finset.card_le_univ _
      _ = n := ZMod.card n
  have hC_maps : ∀ C ∈ NibbleChains L D₀ α t 0 R H₀,
      C.length = R ∧ C.Pairwise Disjoint ∧ C.foldr (· ∪ ·) ∅ ∈ Valid := by
    intro C hC
    rcases h0R.1 C hC with ⟨hlen, hpw, hmatch, hsub, hcard⟩
    rw [hH₀_card 0] at hcard
    refine ⟨hlen, hpw, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hmatch, by omega⟩⟩
  have hupper := chains_weight_le R n Valid (NibbleChains L D₀ α t 0 R H₀) hValid_le_n hC_maps
  have hIco0 : Finset.Ico 0 R = Finset.range R := by ext x; simp
  have hlower : Real.exp (∑ j ∈ Finset.range R, LBStep n L N₀ D₀ α j) ≤
      (Valid.card : ℝ) * ((n + 1 : ℕ) : ℝ) ^ R * (n.factorial : ℝ) := by
    rw [← hIco0]
    exact h0R.2.trans hupper
  have hVpos : 0 < Valid.card := by
    by_contra h0
    have hVz : Valid.card = 0 := by omega
    rw [hVz, Nat.cast_zero, zero_mul, zero_mul] at hlower
    linarith only [hlower, Real.exp_pos (∑ j ∈ Finset.range R, LBStep n L N₀ D₀ α j)]
  refine ⟨hVpos, ?_⟩
  have hVpos_r : (0 : ℝ) < (Valid.card : ℝ) := Nat.cast_pos.mpr hVpos
  have hlog_main := Real.log_le_log (Real.exp_pos _) hlower
  rw [Real.log_exp, Real.log_mul (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne',
    Real.log_mul hVpos_r.ne' (by positivity), Real.log_pow] at hlog_main
  have hpR_hi : p ^ R ≤ 1 / (L : ℝ) ^ 8 := by
    have hdiv2 : ((n : ℝ) / (L : ℝ) ^ 8) / 2 = (n : ℝ) / (2 * (L : ℝ) ^ 8) := by ring
    have h1 : (n : ℝ) * p ^ R ≤ (n : ℝ) / (2 * (L : ℝ) ^ 8) := by linarith only [hR_spec, hk_le, hdiv2]
    have h2 : p ^ R ≤ 1 / (2 * (L : ℝ) ^ 8) := le_of_mul_le_mul_left (by
      have heq : (n : ℝ) * (1 / (2 * (L : ℝ) ^ 8)) = (n : ℝ) / (2 * (L : ℝ) ^ 8) := by ring
      linarith only [h1, heq]) hn_pos
    have h3 : 1 / (2 * (L : ℝ) ^ 8) ≤ 1 / (L : ℝ) ^ 8 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith only [show (0 : ℝ) < (L : ℝ) ^ 8 by positivity])
    exact h2.trans h3
  have hasym := multi_round_asymptotic_bound (n := n) (L := L) (N₀ := N₀) (D₀ := D₀) (R := R)
    (by omega) (by omega) rfl hε0 hα0 hα1 hα_eps hαlog hL_ge_100k hαL hn_exp
    (Nat.sub_le n s) hN₀_lo hD₀_lo_r hR_le_L2 hpR_hi
  have hlogV : (n : ℝ) * Real.log (n : ℝ) - (3 + ε) * (n : ℝ) ≤ Real.log (Valid.card : ℝ) := by
    linarith only [hlog_main, hasym]
  have hdiv := div_le_div_of_nonneg_right hlogV hn_pos.le
  have hsimp : ((n : ℝ) * Real.log (n : ℝ) - (3 + ε) * (n : ℝ)) / (n : ℝ) = Real.log (n : ℝ) - 3 - ε := by
    field_simp [hn_pos.ne']; ring
  linarith only [hdiv, hsimp]

/-- Asymptotic threshold: eventually `(Nat.log 2 n : ℝ) ^ 140 ≤ n` and `C ≤ Nat.log 2 n`. -/
lemma eventually_natLog_thresholds (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (Nat.log 2 n : ℝ) ∧ (Nat.log 2 n : ℝ) ^ 140 ≤ (n : ℝ) := by
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ 140 / (2 : ℝ) ^ m) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 140 (by norm_num : (1 : ℝ) < 2)
  have hev := (tendsto_order.mp htend).2 1 zero_lt_one
  rcases Filter.eventually_atTop.mp hev with ⟨M₁, hM₁⟩
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (max C 1)
  let M := max M₁ M₂
  filter_upwards [eventually_ge_atTop (2 ^ M)] with n hn
  have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hL_ge_M : M ≤ Nat.log 2 n := by
    have h1 := Nat.log_mono_right (b := 2) hn
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h1
  constructor
  · have hC_le : C ≤ (M₂ : ℝ) := (le_max_left C 1).trans hM₂.le
    have hM2_le : (M₂ : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast (le_max_right M₁ M₂).trans hL_ge_M
    exact hC_le.trans hM2_le
  · have h1 := hM₁ (Nat.log 2 n) ((le_max_left M₁ M₂).trans hL_ge_M)
    have h2 : (Nat.log 2 n : ℝ) ^ 140 ≤ (2 : ℝ) ^ (Nat.log 2 n) :=
      (div_lt_one (by positivity)).mp h1 |>.le
    have h3 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne'
    exact h2.trans h3

end MultiRoundNibble

end OMA.Green97BowtellKeevashH2

open Filter Finset Green97 OMA.Green97BowtellKeevashH2

theorem OMA.solution :
    OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H2 := by
  intro ε_raw hε_raw
  set ε : ℝ := min ε_raw 1
  have hε0 : 0 < ε := lt_min hε_raw zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hε_le : ε ≤ ε_raw := min_le_left _ _
  set α : ℝ := min (1 / 1000) ((ε / 2000) ^ 2)
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα1 : α ≤ 1 / 1000 := min_le_left _ _
  have hα_sq : α ≤ (ε / 2000) ^ 2 := min_le_right _ _
  have hα_eps : α ≤ ε / 2000 := by
    have h1 : ε / 2000 ≤ 1 := by linarith only [hε1]
    have h2 : (ε / 2000) ^ 2 ≤ ε / 2000 := by nlinarith only [hε0, h1]
    exact hα_sq.trans h2
  have hαlog : α * Real.log (2 / α) ≤ 3 * ε / 2000 := by
    have hsqrt_pos : 0 < Real.sqrt (2 / α) := Real.sqrt_pos.mpr (by positivity)
    have hlog_sq : Real.log (2 / α) = 2 * Real.log (Real.sqrt (2 / α)) := by
      have hsq : Real.sqrt (2 / α) ^ 2 = 2 / α := Real.sq_sqrt (by positivity)
      conv_lhs => rw [← hsq, Real.log_pow]
      norm_num
    have hlog_le : Real.log (Real.sqrt (2 / α)) ≤ Real.sqrt (2 / α) := by
      linarith only [Real.log_le_sub_one_of_pos hsqrt_pos]
    have h1 : α * Real.log (2 / α) ≤ 2 * α * Real.sqrt (2 / α) := by
      rw [hlog_sq]; nlinarith only [hα0, hlog_le]
    have h2 : 2 * α * Real.sqrt (2 / α) = 2 * Real.sqrt 2 * Real.sqrt α := by
      have hsq : (2 * α * Real.sqrt (2 / α)) ^ 2 = (2 * Real.sqrt 2 * Real.sqrt α) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num), Real.sq_sqrt hα0.le]
        field_simp [hα0.ne']
      have hl : 0 ≤ 2 * α * Real.sqrt (2 / α) := by positivity
      have hr : 0 ≤ 2 * Real.sqrt 2 * Real.sqrt α := by positivity
      nlinarith only [hsq, hl, hr]
    have hsqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 2]
    have hsqrtα : Real.sqrt α ≤ ε / 2000 := by
      calc Real.sqrt α ≤ Real.sqrt ((ε / 2000) ^ 2) := Real.sqrt_le_sqrt hα_sq
        _ = ε / 2000 := Real.sqrt_sq (by positivity)
    have h3 : 2 * Real.sqrt 2 * Real.sqrt α ≤ 3 * (ε / 2000) :=
      mul_le_mul hsqrt2 hsqrtα (Real.sqrt_nonneg α) (by norm_num)
    linarith only [h1, h2, h3]
  have hmod : ∀ᶠ n : ℕ in toroidalDegrees, n % 6 = 1 ∨ n % 6 = 5 :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
  have hthr : ∀ᶠ n : ℕ in toroidalDegrees,
      max 100000 (1000000 / α) ≤ (Nat.log 2 n : ℝ) ∧ (Nat.log 2 n : ℝ) ^ 140 ≤ (n : ℝ) :=
    Filter.Eventually.filter_mono inf_le_left (eventually_natLog_thresholds (max 100000 (1000000 / α)))
  have hge1 : ∀ᶠ n : ℕ in toroidalDegrees, 1 ≤ n :=
    Filter.Eventually.filter_mono inf_le_left (eventually_ge_atTop 1)
  filter_upwards [hmod, hthr, hge1] with n hmodn ⟨hL_large, hn_exp⟩ hn1
  dsimp only
  have hodd : Odd n := by rcases hmodn with h | h <;> exact ⟨n / 2, by omega⟩
  have : NeZero n := ⟨by omega⟩
  intro AR AC AM AP D₀ hHyp
  rcases hHyp with ⟨hAR, hAC, hAM, hAP, hD₀_lo, hD₀_hi, hdegR, hdegC, hdegM, hdegP⟩
  classical
  let toZ : Fin n ≃ ZMod n :=
    { toFun := fun i => (i.val : ZMod n)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let H₀ : State n :=
    { V := fun a => match a with
        | ⟨0, _⟩ => Finset.univ \ AR.image toZ
        | ⟨1, _⟩ => Finset.univ \ AC.image toZ
        | ⟨2, _⟩ => Finset.univ \ AM
        | ⟨3, _⟩ => Finset.univ \ AP }
  let s := n / (Nat.log 2 n) ^ 2
  let k := n / (Nat.log 2 n) ^ 8
  let Δ := n / (Nat.log 2 n) ^ 40
  let dm : Fin n × Fin n → ZMod n := fun p => (p.2.val : ZMod n) - (p.1.val : ZMod n)
  let dp : Fin n × Fin n → ZMod n := fun p => (p.2.val : ZMod n) + (p.1.val : ZMod n)
  let pairEquiv : (Fin n × Fin n) ≃ (ZMod n × ZMod n) := Equiv.prodCongr toZ toZ
  have hpair_coord : ∀ p : Fin n × Fin n,
      coord 0 (pairEquiv p) = toZ p.1 ∧
      coord 1 (pairEquiv p) = toZ p.2 ∧
      coord 2 (pairEquiv p) = dm p ∧
      coord 3 (pairEquiv p) = dp p := by
    intro p
    simp only [pairEquiv, Equiv.prodCongr_apply, coord, dm, dp]
    exact ⟨rfl, rfl, rfl, rfl⟩
  have hmem_H₀_edges : ∀ p : Fin n × Fin n,
      pairEquiv p ∈ H₀.edges ↔ p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP := by
    intro p
    rw [State.mem_edges]
    rcases hpair_coord p with ⟨h0, h1, h2, h3⟩
    constructor
    · intro h
      have h0' := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
      rw [h0] at h0'; rw [h1] at h1'; rw [h2] at h2'; rw [h3] at h3'
      simp only [H₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        toZ.injective.eq_iff, exists_eq_right] at h0' h1' h2' h3'
      exact ⟨h0', h1', h2', h3'⟩
    · intro ⟨h0', h1', h2', h3'⟩ a
      fin_cases a
      · change coord 0 (pairEquiv p) ∈ H₀.V 0
        rw [h0]
        simp only [H₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          toZ.injective.eq_iff, exists_eq_right]
        exact h0'
      · change coord 1 (pairEquiv p) ∈ H₀.V 1
        rw [h1]
        simp only [H₀, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
          toZ.injective.eq_iff, exists_eq_right]
        exact h1'
      · change coord 2 (pairEquiv p) ∈ H₀.V 2
        rw [h2]
        simp only [H₀, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact h2'
      · change coord 3 (pairEquiv p) ∈ H₀.V 3
        rw [h3]
        simp only [H₀, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact h3'
  have hH₀_card : ∀ a : Fin 4, (H₀.V a).card = n - s := by
    intro a
    fin_cases a <;>
    simp only [H₀, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, ZMod.card n]
    · rw [Finset.card_image_of_injective _ toZ.injective, hAR]
    · rw [Finset.card_image_of_injective _ toZ.injective, hAC]
    · rw [hAM]
    · rw [hAP]
  have hH₀_deg : ∀ a : Fin 4, ∀ x ∈ H₀.V a, |(deg H₀.edges a x : ℝ) - (D₀ : ℝ)| ≤ (Δ : ℝ) := by
    intro a x hx
    have hdeg_abs : ∀ d : ℕ, D₀ ≤ d + Δ ∧ d ≤ D₀ + Δ → |(d : ℝ) - (D₀ : ℝ)| ≤ (Δ : ℝ) := by
      intro d ⟨hlo, hhi⟩
      rw [abs_le]
      have hlo_r : (D₀ : ℝ) ≤ (d : ℝ) + (Δ : ℝ) := by exact_mod_cast hlo
      have hhi_r : (d : ℝ) ≤ (D₀ : ℝ) + (Δ : ℝ) := by exact_mod_cast hhi
      constructor <;> linarith only [hlo_r, hhi_r]
    fin_cases a
    · change |(deg H₀.edges (0 : Fin 4) x : ℝ) - (D₀ : ℝ)| ≤ (Δ : ℝ)
      set r := toZ.symm x
      have hr : r ∉ AR := by
        intro hrA
        have hx' := (Finset.mem_sdiff.mp hx).2
        exact hx' (Finset.mem_image.mpr ⟨r, hrA, toZ.apply_symm_apply x⟩)
      have hcard_eq : deg H₀.edges (0 : Fin 4) x = (Finset.univ.filter fun c : Fin n =>
          r ∉ AR ∧ c ∉ AC ∧ dm (r, c) ∉ AM ∧ dp (r, c) ∉ AP).card := by
        unfold deg
        refine Finset.card_bij (fun q _ => toZ.symm q.2) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqE, hq0⟩
          have hq_eq : q = pairEquiv (r, toZ.symm q.2) := by
            apply Prod.ext
            · simp only [pairEquiv, Equiv.prodCongr_apply, Prod.map_apply, r, toZ.apply_symm_apply]
              exact hq0
            · simp only [pairEquiv, Equiv.prodCongr_apply, Prod.map_apply, toZ.apply_symm_apply]
          rw [hq_eq, hmem_H₀_edges] at hqE
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqE⟩
        · intro q₁ h1 q₂ h2 hEq
          have h10 : q₁.1 = x := (Finset.mem_filter.mp h1).2
          have h20 : q₂.1 = x := (Finset.mem_filter.mp h2).2
          exact Prod.ext (h10.trans h20.symm) (toZ.symm.injective hEq)
        · intro c hc
          have hc' := (Finset.mem_filter.mp hc).2
          refine ⟨pairEquiv (r, c), Finset.mem_filter.mpr ⟨(hmem_H₀_edges (r, c)).mpr hc', ?_⟩, ?_⟩
          · simp [pairEquiv, coord, r]
          · simp [pairEquiv]
      rw [hcard_eq]
      exact hdeg_abs _ (hdegR r hr)
    · change |(deg H₀.edges (1 : Fin 4) x : ℝ) - (D₀ : ℝ)| ≤ (Δ : ℝ)
      set c := toZ.symm x
      have hc : c ∉ AC := by
        intro hcA
        have hx' := (Finset.mem_sdiff.mp hx).2
        exact hx' (Finset.mem_image.mpr ⟨c, hcA, toZ.apply_symm_apply x⟩)
      have hcard_eq : deg H₀.edges (1 : Fin 4) x = (Finset.univ.filter fun r : Fin n =>
          r ∉ AR ∧ c ∉ AC ∧ dm (r, c) ∉ AM ∧ dp (r, c) ∉ AP).card := by
        unfold deg
        refine Finset.card_bij (fun q _ => toZ.symm q.1) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqE, hq1⟩
          have hq_eq : q = pairEquiv (toZ.symm q.1, c) := by
            apply Prod.ext
            · simp only [pairEquiv, Equiv.prodCongr_apply, Prod.map_apply, toZ.apply_symm_apply]
            · simp only [pairEquiv, Equiv.prodCongr_apply, Prod.map_apply, c, toZ.apply_symm_apply]
              exact hq1
          rw [hq_eq, hmem_H₀_edges] at hqE
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqE⟩
        · intro q₁ h1 q₂ h2 hEq
          have h11 : q₁.2 = x := (Finset.mem_filter.mp h1).2
          have h21 : q₂.2 = x := (Finset.mem_filter.mp h2).2
          exact Prod.ext (toZ.symm.injective hEq) (h11.trans h21.symm)
        · intro r hr
          have hr' := (Finset.mem_filter.mp hr).2
          refine ⟨pairEquiv (r, c), Finset.mem_filter.mpr ⟨(hmem_H₀_edges (r, c)).mpr hr', ?_⟩, ?_⟩
          · simp [pairEquiv, coord, c]
          · simp [pairEquiv]
      rw [hcard_eq]
      exact hdeg_abs _ (hdegC c hc)
    · change |(deg H₀.edges (2 : Fin 4) x : ℝ) - (D₀ : ℝ)| ≤ (Δ : ℝ)
      have hm : x ∉ AM := (Finset.mem_sdiff.mp hx).2
      have hcard_eq : deg H₀.edges (2 : Fin 4) x = (Finset.univ.filter fun p : Fin n × Fin n =>
          (p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧ dm p = x).card := by
        unfold deg
        refine Finset.card_bij (fun q _ => pairEquiv.symm q) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqE, hq2⟩
          have hpE : pairEquiv (pairEquiv.symm q) ∈ H₀.edges := by simpa using hqE
          have hav := (hmem_H₀_edges (pairEquiv.symm q)).mp hpE
          have hdm : dm (pairEquiv.symm q) = x := by
            have := (hpair_coord (pairEquiv.symm q)).2.2.1
            rw [Equiv.apply_symm_apply] at this
            exact this.symm.trans hq2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hdm⟩
        · intro q₁ _ q₂ _ hEq; exact pairEquiv.symm.injective hEq
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hav, hdm⟩
          refine ⟨pairEquiv p, Finset.mem_filter.mpr ⟨(hmem_H₀_edges p).mpr hav, ?_⟩,
            pairEquiv.symm_apply_apply p⟩
          exact (hpair_coord p).2.2.1.trans hdm
      rw [hcard_eq]
      exact hdeg_abs _ (hdegM x hm)
    · change |(deg H₀.edges (3 : Fin 4) x : ℝ) - (D₀ : ℝ)| ≤ (Δ : ℝ)
      have hu : x ∉ AP := (Finset.mem_sdiff.mp hx).2
      have hcard_eq : deg H₀.edges (3 : Fin 4) x = (Finset.univ.filter fun p : Fin n × Fin n =>
          (p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧ dp p = x).card := by
        unfold deg
        refine Finset.card_bij (fun q _ => pairEquiv.symm q) ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqE, hq3⟩
          have hpE : pairEquiv (pairEquiv.symm q) ∈ H₀.edges := by simpa using hqE
          have hav := (hmem_H₀_edges (pairEquiv.symm q)).mp hpE
          have hdp : dp (pairEquiv.symm q) = x := by
            have := (hpair_coord (pairEquiv.symm q)).2.2.2
            rw [Equiv.apply_symm_apply] at this
            exact this.symm.trans hq3
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav, hdp⟩
        · intro q₁ _ q₂ _ hEq; exact pairEquiv.symm.injective hEq
        · intro p hp
          rcases (Finset.mem_filter.mp hp).2 with ⟨hav, hdp⟩
          refine ⟨pairEquiv p, Finset.mem_filter.mpr ⟨(hmem_H₀_edges p).mpr hav, ?_⟩,
            pairEquiv.symm_apply_apply p⟩
          exact (hpair_coord p).2.2.2.trans hdp
      rw [hcard_eq]
      exact hdeg_abs _ (hdegP x hu)
  -- Run multi_round_nibble!
  rcases multi_round_nibble hodd H₀ D₀ ε α hε0 hε1 hα0 hα1 hα_eps hαlog hL_large hn_exp
      hD₀_lo hD₀_hi hH₀_card hH₀_deg with ⟨hVpos, hVlog⟩
  -- Pull back Valid from ZMod n × ZMod n to Fin n × Fin n
  set Valid := H₀.edges.powerset.filter fun M => IsMatching M ∧ n ≤ M.card + s + k
  let Target := (Finset.univ : Finset (Finset (Fin n × Fin n))).filter fun M =>
    (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
    (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧
    n ≤ M.card + s + k
  have hM_cnt_eq : Nat.card { M : Finset (Fin n × Fin n) //
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q) ∧
      (∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP) ∧
      n ≤ M.card + s + k } = Target.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hV_le_T : Valid.card ≤ Target.card := by
    let pull : Finset (ZMod n × ZMod n) → Finset (Fin n × Fin n) := fun M => M.image pairEquiv.symm
    have hinj : Function.Injective pull := by
      intro M₁ M₂ hEq
      ext q
      have h := Finset.ext_iff.mp hEq (pairEquiv.symm q)
      simp only [pull, Finset.mem_image, pairEquiv.symm.injective.eq_iff, exists_eq_right] at h
      exact h
    have himg : Valid.image pull ⊆ Target := by
      intro M' hM'
      rcases Finset.mem_image.mp hM' with ⟨M, hM, rfl⟩
      rcases Finset.mem_filter.mp hM with ⟨hMp, hMmatch, hMcard⟩
      have hME : M ⊆ H₀.edges := Finset.mem_powerset.mp hMp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
        have hab : a ≠ b := fun h => hpq (by rw [h])
        have hd := hMmatch a ha b hb hab
        have hpa := hpair_coord (pairEquiv.symm a)
        have hpb := hpair_coord (pairEquiv.symm b)
        simp only [Equiv.apply_symm_apply] at hpa hpb
        refine ⟨fun h => hd 0 (by rw [hpa.1, hpb.1, h]),
          fun h => hd 1 (by rw [hpa.2.1, hpb.2.1, h]),
          fun h => hd 2 (by rw [hpa.2.2.1, hpb.2.2.1, h]),
          fun h => hd 3 (by rw [hpa.2.2.2, hpb.2.2.2, h])⟩
      · intro p hp
        rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
        have haE : pairEquiv (pairEquiv.symm a) ∈ H₀.edges := by simpa using hME ha
        exact (hmem_H₀_edges (pairEquiv.symm a)).mp haE
      · rw [Finset.card_image_of_injective _ pairEquiv.symm.injective]
        exact hMcard
    calc Valid.card = (Valid.image pull).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Target.card := Finset.card_le_card himg
  rw [hM_cnt_eq]
  refine ⟨lt_of_lt_of_le hVpos hV_le_T, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_le : Real.log (Valid.card : ℝ) ≤ Real.log (Target.card : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hVpos) (by exact_mod_cast hV_le_T)
  have hdiv_le : Real.log (Valid.card : ℝ) / (n : ℝ) ≤ Real.log (Target.card : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlog_le hn_pos.le
  linarith only [hVlog, hdiv_le, hε_le]
