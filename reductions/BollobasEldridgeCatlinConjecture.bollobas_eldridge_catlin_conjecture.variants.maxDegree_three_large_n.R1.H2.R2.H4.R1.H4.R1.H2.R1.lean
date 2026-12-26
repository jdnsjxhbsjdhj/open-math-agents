import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1
import Mathlib

/-!
Reduce the embedding to the construction of an embedding outside an independent buffer.
An incidence moment bound supports the matching that embeds the buffer.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1

private def closed {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  insert x (F.neighborFinset x)

private def ball {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (x : Fin n) :
    Finset (Fin n) :=
  (closed F x).biUnion fun y => (closed F y).biUnion (closed F)

private def InCliqueComponent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (x : Fin n) : Prop :=
  (closed F x).card = 4 ∧
  ∀ u ∈ closed F x, ∀ v ∈ closed F x, u ≠ v → F.Adj u v

private noncomputable def outside {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x => ¬ InCliqueComponent F x

private def Separated {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → y ∉ ball F x

private def MaximumIndependent {n : ℕ} (F : SimpleGraph (Fin n)) (I : Finset (Fin n)) : Prop :=
  F.IsIndepSet (I : Set (Fin n)) ∧
  ∀ J : Finset (Fin n), F.IsIndepSet (J : Set (Fin n)) → J.card ≤ I.card

private def HallReady {α : Type} [DecidableEq α]
    (X Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧
  (∀ x ∈ X, A x ⊆ Y ∧ k ≤ (A x).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  (∀ S ⊆ X, k ≤ S.card → Y.card - k ≤ (S.biUnion A).card)

open scoped BigOperators

private def candidateMass {α : Type} (S : Finset α) (A : α → Finset α) : ℕ :=
  ∑ x ∈ S, (A x).card

private def codegreeMass {α : Type} [DecidableEq α] (S : Finset α) (A : α → Finset α) : ℕ :=
  ∑ x ∈ S, ∑ z ∈ S, (A x ∩ A z).card

private def MomentReady {α : Type} [DecidableEq α]
    (X W Y : Finset α) (k : ℕ) (A : α → Finset α) : Prop :=
  X.card = Y.card ∧ Y ⊆ W ∧
  (∀ x ∈ X, A x ⊆ W ∧ k ≤ (A x ∩ Y).card) ∧
  (∀ y ∈ Y, k ≤ (X.filter fun x => y ∈ A x).card) ∧
  (∀ S ⊆ X, k ≤ S.card → k < Y.card →
    0 < codegreeMass S A ∧ (W.card - k) * codegreeMass S A ≤ candidateMass S A ^ 2)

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

private def Prepared {n : ℕ} (F H : SimpleGraph (Fin n)) (m : ℕ) (β κ : ℝ) : Prop :=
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
    ∀ i, MomentReady (remaining D p i) (W i) (free V D f i) (k i) A

private def GuestSupport {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj] (ρ : ℝ) : Prop :=
  ∃ I : Finset (Fin n), MaximumIndependent F I ∧
    (∀ x ∉ I, (F.neighborFinset x \ I).card ≤ 2) ∧
    ρ * (n : ℝ) ≤ ((I ∩ outside F).card : ℝ) ∧
    ∃ T : Finset (Fin n), T ⊆ I ∩ outside F ∧ Separated F T ∧
      ρ * (n : ℝ) ≤ 64 * (T.card : ℝ)

private def ClusterIntersectionBound {r : ℕ} (Q : SimpleGraph (Fin r)) (d δ : ℝ) : Prop :=
  ∀ J T : Finset (Fin r), ∃ C : Finset (Fin r),
    C ⊆ J ∧
    (J.card : ℝ) - (T.card : ℝ) * ((1 / 4 + 2 * d + δ) * (r : ℝ)) ≤ (C.card : ℝ) ∧
    ∀ i ∈ T, ∀ j ∈ C, Q.Adj i j

/-- A maximum independent set contains at least as many vertices outside clique components
as any separated set of centers outside clique components. Retain separated
centers in that independent set at a bounded cost. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F.maxDegree ≤ 3 →
    ∀ S : Finset (Fin n), S ⊆ outside F → Separated F S →
      ∃ I : Finset (Fin n), MaximumIndependent F I ∧
        (∀ x ∉ I, ((F.neighborFinset x) \ I).card ≤ 2) ∧
        S.card ≤ (I ∩ outside F).card ∧
        ∃ T : Finset (Fin n), T ⊆ I ∩ outside F ∧ Separated F T ∧
          S.card ≤ 64 * T.card

/-- Embed the vertices outside the buffer. The unembedded vertices form an independent
set. Their candidate sets satisfy two degree bounds and an incidence moment bound
on a partition that can be chosen during the construction. -/
def H2 : Prop :=
  ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 8 → 0 < ρ → ρ ≤ 1 / 64 →
    ∃ (δ η β κ : ℝ) (l : ℕ) (m₀ : ℕ → ℕ),
      0 < δ ∧ δ ≤ ε / 16 ∧ 0 < η ∧ 0 < β ∧ 0 < κ ∧ 1 ≤ l ∧
      let d := ε / 32
      ∀ (n r m : ℕ) (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
        (c : Fin n → Fin 4) (V : Fin r → Finset (Fin n)) (Q : SimpleGraph (Fin r)),
        l ≤ r → m₀ r ≤ m → F.maxDegree = 3 →
        (∀ u v, F.Adj u v → c u ≠ c v) →
        (∀ u v, c u ≠ c v → F.degree u < 3 → F.degree v < 3 → F.Adj u v) →
        (∀ i j : Fin 4,
          (Finset.univ.filter fun v => c v = i).card ≤
          (Finset.univ.filter fun v => c v = j).card + 1) →
        (∀ v, 3 * n ≤ 4 * H.degree v + 1) →
        (∃ v, 6 * H.degree v + 6 ≤ 5 * n) →
        Pairwise (fun i j => Disjoint (V i) (V j)) →
        (∀ i, (V i).card = m) →
        (1 - δ) * (n : ℝ) ≤ (r : ℝ) * (m : ℝ) →
        (∀ i j, Q.Adj i j → H.IsUniform η (V i) (V j) ∧
          d ≤ (H.edgeDensity (V i) (V j) : ℝ)) →
        (∀ i, ∃ N : Finset (Fin r), (∀ j ∈ N, Q.Adj i j) ∧
          (3 / 4 - 2 * d - δ) * (r : ℝ) ≤ (N.card : ℝ)) →
        (∀ I : Finset (Fin r), (∀ i ∈ I, ∀ j ∈ I, ¬ Q.Adj i j) →
          (I.card : ℝ) < (1 / 4 - ε / 4) * (r : ℝ)) →
        (∀ x, ∃ J : Finset (Fin r), (3 / 4 - 2 * δ - d) * (r : ℝ) ≤ (J.card : ℝ) ∧
          ∀ i ∈ J, d * (m : ℝ) ≤ (((V i).filter (H.Adj x)).card : ℝ)) →
        ClusterIntersectionBound Q d δ → GuestSupport F ρ → Prepared F H m β κ

/-- Convert bounds on incidence moments and degrees to the three matching estimates. -/
def H3 : Prop :=
  ∀ (α : Type) [DecidableEq α] (X W Y : Finset α) (k : ℕ) (A : α → Finset α),
    MomentReady X W Y k A → HallReady X Y k (fun x => A x ∩ Y)
/-- Match all buffer vertices to distinct vertices from their candidate sets. -/
def H4 : Prop :=
  ∀ (α : Type) [DecidableEq α] (X Y : Finset α) (k : ℕ) (A : α → Finset α),
    HallReady X Y k A → ∃ f : X → α, Function.Injective f ∧ ∀ x : X, f x ∈ A x

section

private theorem cluster_intersection_bound {r : ℕ} (Q : SimpleGraph (Fin r)) (d δ : ℝ)
    (hQ : ∀ i, ∃ N : Finset (Fin r), (∀ j ∈ N, Q.Adj i j) ∧
      (3 / 4 - 2 * d - δ) * (r : ℝ) ≤ (N.card : ℝ)) :
    ClusterIntersectionBound Q d δ := by
  classical
  choose N hN hsize using hQ
  intro J T
  let bad := T.biUnion (fun i => (N i)ᶜ)
  refine ⟨J \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · have hb (i : Fin r) : ((N i)ᶜ.card : ℝ) ≤ (1 / 4 + 2 * d + δ) * (r : ℝ) := by
      have hcount : ((N i)ᶜ.card : ℝ) + ((N i).card : ℝ) = (r : ℝ) := by
        exact_mod_cast (by simp : (N i)ᶜ.card + (N i).card = r)
      linarith [hsize i]
    have hsum : (bad.card : ℝ) ≤ (T.card : ℝ) * ((1 / 4 + 2 * d + δ) * (r : ℝ)) := by
      calc
        (bad.card : ℝ) ≤ ∑ i ∈ T, ((N i)ᶜ.card : ℝ) := by
          exact_mod_cast (Finset.card_biUnion_le (s := T) (t := fun i => (N i)ᶜ))
        _ ≤ ∑ _i ∈ T, (1 / 4 + 2 * d + δ) * (r : ℝ) :=
          Finset.sum_le_sum fun i _ => hb i
        _ = (T.card : ℝ) * ((1 / 4 + 2 * d + δ) * (r : ℝ)) := by simp
    have hJ : (J.card : ℝ) ≤ ((J \ bad).card : ℝ) + (bad.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := J) (t := bad))
    linarith
  · intro i hi j hj
    apply hN i j
    by_contra hn
    exact (Finset.mem_sdiff.mp hj).2
      (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_compl.mpr hn⟩)

private theorem finish_embedding (moment : H3) (matchBuffers : H4) {n m : ℕ} {β κ : ℝ}
    (F H : SimpleGraph (Fin n))
    (hready : Prepared F H m β κ) :
    ∃ f : Fin n → Fin n, Function.Injective f ∧ ∀ u v, F.Adj u v → H.Adj (f u) (f v) := by
  classical
  obtain ⟨r, V, D, f, p, k, W, A, hdis, hf, hadj, hind, _, _, hvalid, hhall⟩ := hready
  have matched (i : Fin r) :=
    matchBuffers (Fin n) (remaining D p i) (free V D f i) (k i)
      (fun x => A x ∩ free V D f i)
      (moment (Fin n) (remaining D p i) (W i) (free V D f i) (k i) A (hhall i))
  choose g hg hgmem using matched
  let placed := fun a : (Σ i, ↥(remaining D p i)) => g a.1 a.2
  have hinjPlaced : Function.Injective placed := by
    rintro ⟨i, x⟩ ⟨j, y⟩ heq
    change g i x = g j y at heq
    have hxi := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hgmem i x)).2).1
    have hyj := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hgmem j y)).2).1
    have hij : i = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hne) hxi (heq.symm ▸ hyj)
    subst j
    exact congrArg (Sigma.mk i) (hg i heq)
  let pin (x : Fin n) (hx : x ∉ D) : ↥(remaining D p (p x)) :=
    ⟨x, by simp [remaining, hx]⟩
  let emb (x : Fin n) := if hx : x ∈ D then f x else g (p x) (pin x hx)
  have hkeep (x : Fin n) (hx : x ∈ D) : emb x = f x := dif_pos hx
  have hswap (x : Fin n) (hx : x ∉ D) : emb x = g (p x) (pin x hx) := dif_neg hx
  have fresh (x : Fin n) (hx : x ∉ D) :
      emb x ∈ V (p x) ∧ emb x ∉ D.image f ∧
        ∀ v ∈ D, F.Adj x v → H.Adj (emb x) (f v) := by
    have hm : emb x ∈ A x ∩ free V D f (p x) := by
      rw [hswap x hx]
      exact hgmem (p x) (pin x hx)
    obtain ⟨hcan, hfree⟩ := Finset.mem_inter.mp hm
    have hlinks := (Finset.mem_filter.mp (hvalid x hx hcan)).2
    exact ⟨(Finset.mem_sdiff.mp hfree).1, (Finset.mem_sdiff.mp hfree).2, hlinks⟩
  refine ⟨emb, ?_, ?_⟩
  · intro x y heq
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · exact hf hx hy ((hkeep x hx).symm.trans (heq.trans (hkeep y hy)))
      · exact ((fresh y hy).2.1 (heq ▸ (hkeep x hx).symm ▸ Finset.mem_image_of_mem f hx)).elim
    · by_cases hy : y ∈ D
      · exact ((fresh x hx).2.1 (heq.symm ▸ (hkeep y hy).symm ▸ Finset.mem_image_of_mem f hy)).elim
      · have hxy : placed ⟨p x, pin x hx⟩ = placed ⟨p y, pin y hy⟩ :=
          (hswap x hx).symm.trans (heq.trans (hswap y hy))
        exact congrArg (fun a : (Σ i, ↥(remaining D p i)) => a.2.val) (hinjPlaced hxy)
  · intro x y hxy
    by_cases hx : x ∈ D
    · by_cases hy : y ∈ D
      · rw [hkeep x hx, hkeep y hy]
        exact hadj x hx y hy hxy
      · rw [hkeep x hx]
        exact ((fresh y hy).2.2 x hx hxy.symm).symm
    · by_cases hy : y ∈ D
      · rw [hkeep y hy]
        exact (fresh x hx).2.2 y hy hxy
      · exact (hind x hx y hy hxy).elim
end

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1.H2 := by
  intro guest place moment matchBuffers ε ρ hε hεmax hρ hρmax
  obtain ⟨δ, η, β, κ, l, m₀, hδ, hδmax, hη, _, _, hl, hplace⟩ :=
    place ε ρ hε hεmax hρ hρmax
  refine ⟨δ, η, l, m₀, hδ, hδmax, hη, hl, ?_⟩
  intro n r m F H _ _ c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov
    hreg hQ hα hJ
  rintro ⟨S, hS, hsep, hcount⟩
  obtain ⟨I, hI, hIdegrees, hIlarge, T, hT, hTsep, hTlarge⟩ := guest n F hF.le S hS hsep
  have hcast : (S.card : ℝ) ≤ ((I ∩ outside F).card : ℝ) := by
    exact_mod_cast hIlarge
  have hTcast : (S.card : ℝ) ≤ 64 * (T.card : ℝ) := by
    exact_mod_cast hTlarge
  have hsupp : GuestSupport F ρ :=
    ⟨I, hI, hIdegrees, hcount.trans hcast, T, hT, hTsep, hcount.trans hTcast⟩
  exact finish_embedding moment matchBuffers F H
    (hplace n r m F H c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov
      hreg hQ hα hJ (cluster_intersection_bound Q (ε / 32) δ hQ) hsupp)

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1
