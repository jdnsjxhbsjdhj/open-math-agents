import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
One almost independent quarter: the sparse class is removed from the host.

- H1 (host cleaning): the sparse set becomes a set `A` of at most `(n + 1) / 4` vertices that is
  almost complete to the rest; the few exceptional vertices get distinct partners in `A`.
- H2 (three-class core): embed the guest without an independent set of `A.card` vertices into the
  rest of the host. This is a statement about the host outside `A` only.

The file proves (`complete`), with the marriage theorem, that such an embedding extends to `A`.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

/-- Cleaning of the host: the sparse quarter becomes a set `A` with at most `(n + 1) / 4` vertices
that is almost complete to the rest. The few exceptional vertices `X` outside `A` get distinct
partners `p x` in `A`, and each partner misses very few vertices outside `A`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 1000 → ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∃ S : Finset (Fin n), (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε * (n : ℝ) ^ 2) →
      ∃ (A X : Finset (Fin n)) (p : Fin n → Fin n),
        (∀ x ∈ X, x ∉ A) ∧ (X.card : ℝ) ≤ δ * n ∧
        (1 / 4 - δ) * (n : ℝ) ≤ (A.card : ℝ) ∧ 4 * A.card ≤ n + 1 ∧
        (((A ×ˢ A).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ δ * (n : ℝ) ^ 2 ∧
        (∀ x ∈ X, p x ∈ A ∧ H.Adj x (p x) ∧
          ((Finset.univ.filter fun b => b ∉ A ∧ ¬ H.Adj (p x) b).card : ℝ) ≤ δ * n) ∧
        (∀ x ∈ X, ∀ y ∈ X, p x = p y → x = y) ∧
        (∀ b, b ∉ A → b ∉ X → 40 * (A.filter fun a => ¬ H.Adj b a).card ≤ n) ∧
        (∀ a ∈ A, 30 * (Finset.univ.filter fun b => b ∉ A ∧ ¬ H.Adj a b).card ≤ n)

/-- The three-class core. Only the part of the host outside `A` matters: there the degree is at
least about two thirds and no third is almost independent. The guest loses an independent set `I`
with `A.card` vertices. A vertex placed on the small set `X` has at most one neighbor `i` in `I`, and
the other neighbors of `i` avoid `X` and a small forbidden set. -/
def H2 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 8 → ∃ δ : ℝ, 0 < δ ∧ δ ≤ γ ∧ ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F T : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel T.Adj]
      (c : Fin n → Fin 4) (A X : Finset (Fin n)) (D : Fin n → Finset (Fin n)),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4, (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (1 / 4 - δ) * (n : ℝ) ≤ (A.card : ℝ) → 4 * A.card ≤ n + 1 →
      (∀ v, v ∉ A → 3 * n ≤ 4 * ((Finset.univ.filter fun b => b ∉ A ∧ T.Adj v b).card + A.card) + 1) →
      (∀ S : Finset (Fin n), (∀ v ∈ S, v ∉ A) → (1 / 4 - γ) * (n : ℝ) ≤ (S.card : ℝ) →
        γ * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => T.Adj p.1 p.2).card : ℝ)) →
      (∀ x ∈ X, x ∉ A) → (X.card : ℝ) ≤ δ * n → (∀ x ∈ X, ((D x).card : ℝ) ≤ δ * n) →
      ∃ (I : Finset (Fin n)) (g : Fin n → Fin n), Function.Injective g ∧
        (∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) ∧ (∀ u, u ∈ I ↔ g u ∈ A) ∧
        (∀ u v, u ∉ I → v ∉ I → F.Adj u v → T.Adj (g u) (g v)) ∧
        (∀ u, g u ∈ X → (∀ i ∈ I, ∀ j ∈ I, F.Adj u i → F.Adj u j → i = j) ∧
          ∀ i ∈ I, F.Adj u i → ∀ v, F.Adj i v → v ≠ u → g v ∉ X ∧ g v ∉ D (g u))

/-- Marriage theorem when each side is compatible with at least half of the other side. -/
theorem half_hall {n : ℕ} (I A : Finset (Fin n)) (r : Fin n → Fin n → Prop)
    (hc : I.card = A.card)
    (h1 : ∀ i ∈ I, ∃ B ⊆ A, A.card ≤ 2 * B.card ∧ ∀ a ∈ B, r i a)
    (h2 : ∀ a ∈ A, ∃ J ⊆ I, A.card ≤ 2 * J.card ∧ ∀ i ∈ J, r i a) :
    ∃ φ : Fin n → Fin n, (∀ i ∈ I, φ i ∈ A ∧ r i (φ i)) ∧
      ∀ i ∈ I, ∀ j ∈ I, φ i = φ j → i = j := by
  classical
  let t : I → Finset (Fin n) := fun i => A.filter fun a => r i a
  have hall : ∀ s : Finset I, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    by_cases hs : 2 * s.card ≤ A.card
    · obtain ⟨B, hBA, hB, hBr⟩ := h1 i.1 i.2
      have h4 : (t i).card ≤ (s.biUnion t).card :=
        Finset.card_le_card (Finset.subset_biUnion_of_mem t hi)
      have h5 : B.card ≤ (t i).card :=
        Finset.card_le_card fun a ha => Finset.mem_filter.2 ⟨hBA ha, hBr a ha⟩
      omega
    · have hsI : s.card ≤ I.card := by simpa using Finset.card_le_univ s
      have hsub : A ⊆ s.biUnion t := by
        intro a ha
        obtain ⟨J, hJI, hJ, hJr⟩ := h2 a ha
        by_contra hna
        have hdis : Disjoint (s.map (Function.Embedding.subtype _)) J := by
          rw [Finset.disjoint_left]
          intro x hx hx2
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          exact hna (Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2 ⟨ha, hJr _ hx2⟩⟩)
        have hle : (s.map (Function.Embedding.subtype _) ∪ J).card ≤ I.card := by
          apply Finset.card_le_card
          apply Finset.union_subset _ hJI
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          exact y.2
        rw [Finset.card_union_of_disjoint hdis, Finset.card_map] at hle
        omega
      have := Finset.card_le_card hsub
      omega
  obtain ⟨φ, hφ, hφt⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨fun u => if hu : u ∈ I then φ ⟨u, hu⟩ else u, ?_, ?_⟩
  · intro i hi
    simp only [hi, dif_pos]
    exact Finset.mem_filter.1 (hφt ⟨i, hi⟩)
  · intro i hi j hj hij
    simp only [hi, hj, dif_pos] at hij
    exact congrArg Subtype.val (hφ hij)

/-- The embedding outside `A` extends to `A`: special vertices of `I` go to the partners, the rest is
placed by the marriage theorem. -/
theorem complete {n : ℕ} (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
    (A X I : Finset (Fin n)) (p g : Fin n → Fin n)
    (hF : ∀ u, F.degree u ≤ 3)
    (hp : ∀ x ∈ X, p x ∈ A ∧ H.Adj x (p x))
    (hpi : ∀ x ∈ X, ∀ y ∈ X, p x = p y → x = y)
    (hb : ∀ b, b ∉ A → b ∉ X → 40 * (A.filter fun a => ¬ H.Adj b a).card ≤ n)
    (ha : ∀ a ∈ A, 30 * (Finset.univ.filter fun b => b ∉ A ∧ ¬ H.Adj a b).card ≤ n)
    (hAc : 24 * n + 100 * X.card ≤ 100 * A.card)
    (hg : Function.Injective g) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ F.Adj u v) (hIA : ∀ u, u ∈ I ↔ g u ∈ A)
    (hE : ∀ u v, u ∉ I → v ∉ I → F.Adj u v → H.Adj (g u) (g v))
    (hS : ∀ u, g u ∈ X → (∀ i ∈ I, ∀ j ∈ I, F.Adj u i → F.Adj u j → i = j) ∧
      ∀ i ∈ I, F.Adj u i → ∀ v, F.Adj i v → v ≠ u → H.Adj (p (g u)) (g v)) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  have hgb : Function.Bijective g := Finite.injective_iff_bijective.mp hg
  have hcard : I.card = A.card := by
    refine Finset.card_bij (fun a _ => g a) (fun a ha => (hIA a).1 ha) (fun a _ b _ hab => hg hab) ?_
    intro b hb
    obtain ⟨a, rfl⟩ := hgb.2 b
    exact ⟨a, (hIA a).2 hb, rfl⟩
  let I1 := I.filter fun i => ∃ u, F.Adj i u ∧ g u ∈ X
  have hw : ∀ i, ∃ u, i ∈ I1 → F.Adj i u ∧ g u ∈ X := by
    intro i
    by_cases hi : i ∈ I1
    · obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hi).2
      exact ⟨u, fun _ => hu⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose w hw using hw
  have hI1 : ∀ i ∈ I1, i ∈ I := fun i hi => (Finset.mem_filter.1 hi).1
  have hwinj : ∀ i ∈ I1, ∀ j ∈ I1, w i = w j → i = j := by
    intro i hi j hj hij
    have h1 := hw i hi
    have h2 := hw j hj
    rw [← hij] at h2
    exact (hS (w i) h1.2).1 i (hI1 i hi) j (hI1 j hj) h1.1.symm h2.1.symm
  let q : Fin n → Fin n := fun i => p (g (w i))
  have hqinj : ∀ i ∈ I1, ∀ j ∈ I1, q i = q j → i = j := by
    intro i hi j hj hij
    exact hwinj i hi j hj (hg (hpi _ (hw i hi).2 _ (hw j hj).2 hij))
  have hqA : ∀ i ∈ I1, q i ∈ A := fun i hi => (hp _ (hw i hi).2).1
  have hq : ∀ i ∈ I1, ∀ v, F.Adj i v → H.Adj (q i) (g v) := by
    intro i hi v hv
    by_cases hvw : v = w i
    · subst hvw
      exact (hp _ (hw i hi).2).2.symm
    · exact (hS (w i) (hw i hi).2).2 i (hI1 i hi) (hw i hi).1.symm v hv hvw
  let P := I1.image q
  have hPc : P.card = I1.card := Finset.card_image_of_injOn fun i hi j hj h => hqinj i hi j hj h
  have hPA : P ⊆ A := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    exact hqA i hi
  have hI1X : I1.card ≤ X.card := by
    refine Finset.card_le_card_of_injOn (fun i => g (w i)) (fun i hi => (hw i hi).2) ?_
    intro i hi j hj h
    exact hwinj i hi j hj (hg h)
  have hI2c : (I \ I1).card = I.card - I1.card := Finset.card_sdiff_of_subset fun i hi => hI1 i hi
  have hA2c : (A \ P).card = A.card - P.card := Finset.card_sdiff_of_subset hPA
  obtain ⟨φ, hφ, hφi⟩ := half_hall (I \ I1) (A \ P) (fun i a => ∀ v, F.Adj i v → H.Adj a (g v))
    (by omega) (by
      intro i hi
      obtain ⟨hiI, hi1⟩ := Finset.mem_sdiff.1 hi
      let bad := (F.neighborFinset i).biUnion fun v => A.filter fun a => ¬ H.Adj (g v) a
      have hbad : 40 * bad.card ≤ 3 * n := by
        have h1 : bad.card ≤ ∑ v ∈ F.neighborFinset i, (A.filter fun a => ¬ H.Adj (g v) a).card :=
          Finset.card_biUnion_le
        have h2 : ∑ v ∈ F.neighborFinset i, 40 * (A.filter fun a => ¬ H.Adj (g v) a).card ≤
            (F.neighborFinset i).card • n := by
          refine Finset.sum_le_card_nsmul _ _ _ ?_
          intro v hv
          rw [SimpleGraph.mem_neighborFinset] at hv
          refine hb (g v) (fun h => hI i hiI v ((hIA v).2 h) hv) fun h => ?_
          exact hi1 (Finset.mem_filter.2 ⟨hiI, v, hv, h⟩)
        rw [← Finset.mul_sum, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree] at h2
        have h3 := Nat.mul_le_mul_right n (hF i)
        omega
      refine ⟨(A \ P) \ bad, Finset.sdiff_subset, ?_, ?_⟩
      · have := Finset.le_card_sdiff bad (A \ P)
        omega
      · intro a haa v hv
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 haa
        by_contra h3
        refine h2 (Finset.mem_biUnion.2 ⟨v, by rwa [SimpleGraph.mem_neighborFinset], ?_⟩)
        exact Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, fun h => h3 h.symm⟩)
    (by
      intro a haa
      obtain ⟨haA, haP⟩ := Finset.mem_sdiff.1 haa
      let V := Finset.univ.filter fun v => g v ∉ A ∧ ¬ H.Adj a (g v)
      have hV : V.card ≤ (Finset.univ.filter fun b => b ∉ A ∧ ¬ H.Adj a b).card := by
        refine Finset.card_le_card_of_injOn g ?_ (fun x _ y _ h => hg h)
        intro v hv
        have := (Finset.mem_filter.1 hv).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, this⟩
      let bad := V.biUnion fun v => F.neighborFinset v
      have hbad : bad.card ≤ V.card * 3 := by
        refine Finset.card_biUnion_le_card_mul _ _ _ ?_
        intro v _
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hF v
      have h4 := ha a haA
      refine ⟨(I \ I1) \ bad, Finset.sdiff_subset, ?_, ?_⟩
      · have := Finset.le_card_sdiff bad (I \ I1)
        omega
      · intro i hi v hv
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        have hiI := (Finset.mem_sdiff.1 h1).1
        by_contra h3
        refine h2 (Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h3⟩, ?_⟩)
        · exact fun h => hI i hiI v ((hIA v).2 h) hv
        · rw [SimpleGraph.mem_neighborFinset]
          exact hv.symm)
  let f : Fin n → Fin n := fun u => if u ∈ I1 then q u else if u ∈ I then φ u else g u
  have f1 : ∀ u, u ∈ I1 → f u = q u := fun u hu => if_pos hu
  have f2 : ∀ u, u ∈ I \ I1 → f u = φ u := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hu
    simp only [f, h1, h2, if_true, if_false]
  have f3 : ∀ u, u ∉ I → f u = g u := by
    intro u hu
    have h2 : u ∉ I1 := fun h => hu (hI1 u h)
    simp only [f, hu, h2, if_false]
  have tri : ∀ u, u ∈ I1 ∨ u ∈ I \ I1 ∨ u ∉ I := by
    intro u
    by_cases h1 : u ∈ I
    · by_cases h2 : u ∈ I1
      · exact Or.inl h2
      · exact Or.inr (Or.inl (Finset.mem_sdiff.2 ⟨h1, h2⟩))
    · exact Or.inr (Or.inr h1)
  have m1 : ∀ u ∈ I1, f u ∈ P := fun u hu => by rw [f1 u hu]; exact Finset.mem_image_of_mem q hu
  have m2 : ∀ u ∈ I \ I1, f u ∈ A \ P := fun u hu => by rw [f2 u hu]; exact (hφ u hu).1
  have m3 : ∀ u, u ∉ I → f u ∉ A := fun u hu => by rw [f3 u hu]; exact fun h => hu ((hIA u).2 h)
  have hadj : ∀ u ∈ I, ∀ v, F.Adj u v → H.Adj (f u) (g v) := by
    intro u hu v hv
    rcases tri u with h | h | h
    · rw [f1 u h]; exact hq u h v hv
    · rw [f2 u h]; exact (hφ u h).2 v hv
    · exact absurd hu h
  refine ⟨f, ?_, ?_⟩
  · intro u v huv
    rcases tri u with h | h | h <;> rcases tri v with h' | h' | h'
    · rw [f1 u h, f1 v h'] at huv; exact hqinj u h v h' huv
    · exact absurd (huv ▸ m1 u h) (Finset.mem_sdiff.1 (m2 v h')).2
    · exact absurd (hPA (huv ▸ m1 u h)) (m3 v h')
    · exact absurd (huv.symm ▸ m1 v h') (Finset.mem_sdiff.1 (m2 u h)).2
    · rw [f2 u h, f2 v h'] at huv; exact hφi u h v h' huv
    · exact absurd (Finset.mem_sdiff.1 (huv ▸ m2 u h)).1 (m3 v h')
    · exact absurd (hPA (huv.symm ▸ m1 v h')) (m3 u h)
    · exact absurd (Finset.mem_sdiff.1 (huv.symm ▸ m2 v h')).1 (m3 u h)
    · rw [f3 u h, f3 v h'] at huv; exact hg huv
  · intro u v huv
    by_cases hu : u ∈ I
    · have hv : v ∉ I := fun hv => hI u hu v hv huv
      rw [f3 v hv]; exact hadj u hu v huv
    · by_cases hv : v ∈ I
      · rw [f3 u hu]; exact (hadj v hv u huv.symm).symm
      · rw [f3 u hu, f3 v hv]; exact hE u v hu hv huv

theorem main : H1 → H2 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  classical
  intro h1 h2 ε₂ hpos hle
  obtain ⟨δ', hδ', hδγ, n₁, hn₁⟩ := h2 ε₂ hpos hle
  obtain ⟨ε, he, heδ, n₂, hn₂⟩ := h1 (min δ' (1 / 1000)) (lt_min hδ' (by norm_num)) (min_le_right _ _)
  have hd1 : min δ' (1 / 1000 : ℝ) ≤ δ' := min_le_left _ _
  have hd2 : min δ' (1 / 1000 : ℝ) ≤ 1 / 1000 := min_le_right _ _
  generalize min δ' (1 / 1000 : ℝ) = δ at *
  refine ⟨ε, he, by linarith, max n₁ n₂, ?_⟩
  intro n hn F H _ _ c hF hc hceq hH _ _ hS hS2
  obtain ⟨A, X, p, hXA, hXc, hA1, hA2, hA3, hp, hpi, hb, ha⟩ :=
    hn₂ n ((le_max_right _ _).trans hn) H hH hS
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul : δ * n ≤ δ' * n := mul_le_mul_of_nonneg_right hd1 hn0
  have hmul2 : δ * (n : ℝ) ^ 2 ≤ ε₂ * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (hd1.trans hδγ) (by positivity)
  have hmul3 : δ' * n ≤ ε₂ * n := mul_le_mul_of_nonneg_right hδγ hn0
  have hmul4 : δ * n ≤ 1 / 1000 * n := mul_le_mul_of_nonneg_right hd2 hn0
  obtain ⟨I, g, hg, hI, hIA, hE, hX⟩ := hn₁ n ((le_max_left _ _).trans hn) F H c A X
    (fun x => Finset.univ.filter fun b => b ∉ A ∧ ¬ H.Adj (p x) b) hF hc hceq
    (by linarith) hA2 (by
      intro v hv
      have h3 := hH v
      have h4 : H.degree v ≤ (Finset.univ.filter fun b => b ∉ A ∧ H.Adj v b).card + A.card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
        intro b hb'
        rw [SimpleGraph.mem_neighborFinset] at hb'
        by_cases h : b ∈ A
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hb'⟩)
      omega) (by
      intro S hSA hSc
      by_contra hcon
      apply hS2
      have hdis : Disjoint A S := by
        rw [Finset.disjoint_left]
        exact fun v hv hv' => hSA v hv' hv
      refine ⟨![A, S], ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hdis
        · exact hdis.symm
        · exact absurd rfl hij
      · intro i
        fin_cases i
        · exact ⟨by change _ ≤ (A.card : ℝ); linarith, le_trans hA3 hmul2⟩
        · exact ⟨hSc, not_lt.1 hcon⟩)
    hXA (by linarith) (fun x hx => (hp x hx).2.2.trans hmul)
  obtain ⟨f, hf, hfa⟩ := complete F H A X I p g (fun u => (F.degree_le_maxDegree u).trans hF)
    (fun x hx => ⟨(hp x hx).1, (hp x hx).2.1⟩) hpi hb ha (by
      have : (24 * n + 100 * X.card : ℝ) ≤ 100 * A.card := by linarith
      exact_mod_cast this) hg hI hIA hE (by
      intro u hu
      refine ⟨(hX u hu).1, fun i hi hui v hiv hvu => ?_⟩
      have h3 := ((hX u hu).2 i hi hui v hiv hvu).2
      by_contra h4
      refine h3 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h4⟩)
      exact fun h => hI i hi v ((hIA v).2 h) hiv)
  exact ⟨∅, ∅, f, hf, by simp, by simp, fun u v _ _ huv => hfa u v huv, by simp, by simp⟩

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
