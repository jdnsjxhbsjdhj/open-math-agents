import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The prepared buffer follows from any embedding of the guest (H1): the relation
"y can take the place of x" is a dense digraph, and the regularity lemma gives a closed
system of regular pairs in it. The embedding itself comes from an equitable coloring (H2),
the extremal hosts (H3) and the hosts without a sparse quarter set (H4).
The cluster graph of the hypothesis is not necessary.
-/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1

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

/-- Bounds on candidate sizes and ordered pair intersections. -/
private def PairBounds {α : Type} [DecidableEq α]
    (X W Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧ Y ⊆ W ∧ 0 < k ∧
  (∀ x ∈ X, A x ⊆ W ∧ k ≤ (A x ∩ Y).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  ∃ (L : α → ℕ) (B : Finset (α × α)) (a e : ℕ),
    0 < a ∧ (∀ x ∈ X, a ≤ L x ∧ L x ≤ (A x).card) ∧
    (∀ x ∈ X, ∀ z ∈ X, (x, z) ∉ B →
      W.card * (A x ∩ A z).card ≤ L x * L z + e) ∧
    W.card * (k ^ 2 * e + W.card ^ 2 * B.card) ≤ k ^ 3 * a ^ 2

private def remaining {n r : ℕ} (D : Finset (Fin n)) (p : Fin n → Fin r) (i : Fin r) :
    Finset (Fin n) :=
  Finset.univ.filter fun u => u ∉ D ∧ p u = i

private def free {n r : ℕ} (V : Fin r → Finset (Fin n)) (D : Finset (Fin n))
    (f : Fin n → Fin n) (i : Fin r) : Finset (Fin n) :=
  V i \ D.image f

private noncomputable def candidates {n : ℕ} (F H : SimpleGraph (Fin n))
    (D W : Finset (Fin n)) (f : Fin n → Fin n) (u : Fin n) : Finset (Fin n) := by
  classical
  exact W.filter fun y => ∀ v ∈ D, F.Adj u v → H.Adj y (f v)

private def PointwisePrepared {n : ℕ} (F H : SimpleGraph (Fin n)) (m : ℕ) (β κ : ℝ) : Prop :=
  ∃ (r : ℕ) (V : Fin r → Finset (Fin n))
      (D : Finset (Fin n)) (f : Fin n → Fin n) (p : Fin n → Fin r) (k : Fin r → ℕ)
      (W : Fin r → Finset (Fin n)) (A : Fin n → Finset (Fin n)),
    Pairwise (fun i j => Disjoint (V i) (V j)) ∧
    Set.InjOn f (D : Set (Fin n)) ∧
    (∀ u ∈ D, ∀ v ∈ D, F.Adj u v → H.Adj (f u) (f v)) ∧
    (∀ u ∉ D, ∀ v ∉ D, ¬ F.Adj u v) ∧
    β * (n : ℝ) ≤ ((Finset.univ \ D).card : ℝ) ∧
    (∀ i, (free V D f i).Nonempty → κ * (m : ℝ) ≤ (k i : ℝ)) ∧
    (∀ u ∉ D, A u ⊆ candidates F H D (V (p u)) f u) ∧
    ∀ i, PairBounds (remaining D p i) (W i) (free V D f i) (k i) A

/-- An embedding in a host with minimum degree about 3n/4 gives a buffer with pairwise bounds. -/
def H1 : Prop :=
  ∃ (β κ : ℝ) (n₀ : ℕ), 0 < β ∧ 0 < κ ∧ ∀ (n m : ℕ) (F H : SimpleGraph (Fin n))
    [DecidableRel F.Adj] [DecidableRel H.Adj], n₀ ≤ n → m ≤ n → F.maxDegree ≤ 3 →
    (∀ v, 3 * n ≤ 4 * H.degree v + 1) →
    (∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v)) →
    PointwisePrepared F H m β κ

/-- Equitable coloring with four colors (Hajnal and Szemeredi). -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
    F.maxDegree ≤ 3 →
    ∃ c : Fin n → Fin 4,
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) ∧
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1)

/-- Hosts with a sparse set of about a quarter of the vertices. -/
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

/-- Hosts in which each set of about a quarter of the vertices contains many edges. -/
def H4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
      (c : Fin n → Fin 4),
      F.maxDegree ≤ 3 →
      (∀ u v : Fin n, F.Adj u v → c u ≠ c v) →
      (∀ i j : Fin 4,
        (Finset.univ.filter fun v => c v = i).card ≤
        (Finset.univ.filter fun v => c v = j).card + 1) →
      (∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1) →
      (∀ S : Finset (Fin n), (1 / 4 - ε) * (n : ℝ) ≤ (S.card : ℝ) →
        ε * (n : ℝ) ^ 2 < (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ)) →
      ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v : Fin n, F.Adj u v → H.Adj (f u) (f v)

theorem main : H1 → H2 → H3 → H4 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 ε ρ he _ _ _
  obtain ⟨β, κ, n₁, hβ, hκ, h1⟩ := h1
  obtain ⟨ε₀, he0, he1, n₃, h3⟩ := h3
  obtain ⟨n₄, h4⟩ := h4 ε₀ he0 he1
  refine ⟨ε / 16, 1, β, κ, 1, fun _ => max n₁ (max n₃ n₄), by linarith, le_refl _, one_pos,
    hβ, hκ, le_refl _, ?_⟩
  intro d n r m F H _ _ c V Q hr hm hF _ _ _ hdeg hnd _ hsize _ _ _ _ _ _ _
  have hmn : m ≤ n := by
    let i : Fin r := ⟨0, by omega⟩
    rw [← hsize i]
    simpa only [Fintype.card_fin] using Finset.card_le_univ (V i)
  have hn : max n₁ (max n₃ n₄) ≤ n := hm.trans hmn
  simp only [max_le_iff] at hn
  refine h1 n m F H hn.1 hmn hF.le hdeg ?_
  obtain ⟨c', hc, hceq⟩ := h2 n F hF.le
  by_cases hq : ∃ q : Fin n → Fin 4,
        (∀ u v : Fin n, q u ≠ q v → H.Adj u v) ∧
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => q v = i).card ≤
          (Finset.univ.filter fun v => q v = j).card + 1)
  · obtain ⟨q, hq1, hq2⟩ := hq
    exact embed_equitable_four_partite F H c' q hc hceq hq1 hq2
  by_cases hext : ∃ S : Finset (Fin n),
        (1 / 4 - ε₀) * (n : ℝ) ≤ (S.card : ℝ) ∧
        (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ ε₀ * (n : ℝ) ^ 2
  · exact h3 n hn.2.1 F H c' hF.le hc hceq hdeg hnd hq hext
  · push Not at hext
    exact h4 n hn.2.2 F H c' hF.le hc hceq hdeg hext

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
