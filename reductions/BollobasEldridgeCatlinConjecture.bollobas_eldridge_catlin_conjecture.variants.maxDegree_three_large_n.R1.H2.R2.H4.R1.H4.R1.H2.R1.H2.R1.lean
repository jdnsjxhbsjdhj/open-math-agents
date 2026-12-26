import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Reserve a whole color class in the complete cross-edge case. In the
general case prepare an almost cubic guest and aggregate the candidate
codegrees over an arbitrary subset of the buffer. -/

namespace OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1

open scoped BigOperators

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

private def CompleteCross {n : ℕ} (H : SimpleGraph (Fin n)) (c : Fin n → Fin 4) : Prop :=
  ∃ f : Equiv.Perm (Fin n), ∀ u v, c u ≠ c v → H.Adj (f u) (f v)

private def lowDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin n) :=
  Finset.univ.filter fun v => G.degree v < 3

private def CoreIndependent {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (I : Finset (Fin n)) : Prop :=
  MaximumIndependent F I ∧ (∀ x ∉ I, (F.neighborFinset x \ I).card ≤ 2)

private theorem prepared_of_completeCross {n m : ℕ} (F H : SimpleGraph (Fin n))
    (c : Fin n → Fin 4) (hc : ∀ u v, F.Adj u v → c u ≠ c v)
    (hmn : m ≤ n) (h : CompleteCross H c) :
    Prepared F H m (1 / 4) (1 / 4) := by
  classical
  obtain ⟨f, hf⟩ := h
  let C := fun i => (Finset.univ : Finset (Fin n)).filter fun u => c u = i
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 4)) (fun j => (C j).card) Finset.univ_nonempty
  let S := C j
  let D : Finset (Fin n) := Finset.univ \ S
  let Y := S.image f
  let U : Fin 1 → Finset (Fin n) := fun _ => Y
  let p : Fin n → Fin 1 := fun _ => 0
  have hd (u : Fin n) : u ∉ D ↔ u ∈ S := by simp [D]
  have hcS (u : Fin n) (hu : u ∈ S) : c u = j := (Finset.mem_filter.mp hu).2
  have hsum : (∑ i : Fin 4, (C i).card) = n := by
    symm
    simpa [C] using Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin 4))) (f := c)
      (fun _ _ => Finset.mem_univ _)
  have hn4 : n ≤ 4 * S.card := by
    calc
      n = ∑ i : Fin 4, (C i).card := hsum.symm
      _ ≤ ∑ _i : Fin 4, S.card := Finset.sum_le_sum fun i hi => hj i hi
      _ = _ := by simp
  have hY : Y.card = S.card := Finset.card_image_of_injective _ f.injective
  have hfree : ∀ i, free U D f i = Y := by
    intro i
    refine Finset.Subset.antisymm Finset.sdiff_subset ?_
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
    intro hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hy
    exact (hd u).mpr hu (f.injective hvu ▸ hv)
  have hremaining : ∀ i, remaining D p i = S := by
    intro i
    ext u
    simp [remaining, p, hd, Subsingleton.elim (0 : Fin 1) i]
  have hbuf : (1 / 4 : ℝ) * n ≤ S.card := by
    have hcast : (n : ℝ) ≤ 4 * (S.card : ℝ) := by exact_mod_cast hn4
    linarith
  refine ⟨1, U, D, f, p, (fun _ => S.card), (fun _ => Y), (fun _ => Y),
    (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim),
    f.injective.injOn, (fun u _ v _ huv => hf u v (hc u v huv)), ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    exact hc u v huv ((hcS u ((hd u).mp hu)).trans (hcS v ((hd v).mp hv)).symm)
  · simpa [D] using hbuf
  · intro i _
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) (by norm_num)).trans hbuf
  · intro u hu y hy
    apply Finset.mem_filter.mpr
    refine ⟨hy, ?_⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    intro v hv _
    apply hf
    intro hzv
    exact (hd v).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv.symm.trans (hcS z hz)⟩) hv
  · intro i
    rw [hremaining, hfree]
    refine ⟨hY.symm, (fun _ h => h), ?_, ?_, ?_⟩
    · intro u hu
      exact ⟨(fun _ h => h), by simpa using hY.ge⟩
    · intro y hy
      simp [hy]
    · intro T hT hk hkY
      change S.card < Y.card at hkY
      omega

private theorem weakenPrepared {n m : ℕ} {F H : SimpleGraph (Fin n)}
    {β β' κ κ' : ℝ} (hβ : β' ≤ β) (hκ : κ' ≤ κ)
    (h : Prepared F H m β κ) : Prepared F H m β' κ' := by
  obtain ⟨r, V, D, f, p, k, W, A, hd, hi, hl, hI, hsize, hk, hA, hM⟩ := h
  exact ⟨r, V, D, f, p, k, W, A, hd, hi, hl, hI,
    (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg n)).trans hsize,
    (fun i hi => (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg m)).trans (hk i hi)), hA, hM⟩

private theorem prepared_of_supergraph {n m : ℕ} {F G H : SimpleGraph (Fin n)} {β κ : ℝ}
    (hFG : F ≤ G) (h : Prepared G H m β κ) : Prepared F H m β κ := by
  classical
  obtain ⟨r, V, D, f, p, k, W, A, hd, hi, hl, hI, hsize, hk, hA, hM⟩ := h
  refine ⟨r, V, D, f, p, k, W, A, hd, hi,
    (fun u hu v hv huv => hl u hu v hv (hFG huv)),
    (fun u hu v hv huv => hI u hu v hv (hFG huv)), hsize, hk, ?_, hM⟩
  intro u hu y hy
  obtain ⟨hm, hc⟩ := Finset.mem_filter.mp (hA u hu hy)
  exact Finset.mem_filter.mpr ⟨hm, fun v hv huv => hc v hv (hFG huv)⟩

def H1 : Prop :=
  ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 8 → 0 < ρ → ρ ≤ 1 / 64 →
    ∃ (δ η β κ : ℝ) (l : ℕ) (m₀ : ℕ → ℕ),
      0 < δ ∧ δ ≤ ε / 16 ∧ 0 < η ∧ 0 < β ∧ 0 < κ ∧ 1 ≤ l ∧
      let d := ε / 32
      ∀ (n r m : ℕ) (F H : SimpleGraph (Fin n)) [DecidableRel F.Adj] [DecidableRel H.Adj]
        (c : Fin n → Fin 4) (V : Fin r → Finset (Fin n)) (Q : SimpleGraph (Fin r)),
        l ≤ r → m₀ r ≤ m → F.maxDegree = 3 →
        (lowDegree F).card ≤ 12 →
        (∃ I : Finset (Fin n), CoreIndependent F I ∧
          (ρ / 4) * (n : ℝ) ≤ ((I ∩ outside F).card : ℝ)) →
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
        ClusterIntersectionBound Q d δ → (¬ CompleteCross H c) → PointwisePrepared F H m β κ

/-- A maximum independent set dominates the vertices outside clique
components and leaves maximum degree two on its complement. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F.maxDegree ≤ 3 →
    ∃ I : Finset (Fin n), CoreIndependent F I ∧ (outside F).card ≤ 4 * (I ∩ outside F).card

/-- Convert the individual sizes and pairwise bounds to an incidence moment. -/
def H3 : Prop :=
  ∀ (α : Type) [DecidableEq α] (X W Y : Finset α) (k : ℕ)
    (A : α → Finset α), PairBounds X W Y k A → MomentReady X W Y k A

/-- Add edges between low-degree vertices without creating triangles.
At maximality all low-degree vertices lie within two steps of one of them. -/
def H4 : Prop :=
  ∀ (n : ℕ) (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F.maxDegree = 3 →
    ∃ (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj),
      letI := inst
      F ≤ G ∧ G.maxDegree = 3 ∧ (lowDegree G).card ≤ 12 ∧ outside F ⊆ outside G

/-- Aggregate the pointwise certificate on every free cluster. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1.H2 := by
  intro phase independent moments saturate ε ρ he hemax hρ hρmax
  obtain ⟨δ, η, β, κ, l, m₀, hδ, hδmax, hη, hβ, hκ, hl, hphase⟩ :=
    phase ε ρ he hemax hρ hρmax
  refine ⟨δ, η, min β (1 / 4), min κ (1 / 4), l, m₀, hδ, hδmax, hη,
    lt_min hβ (by norm_num), lt_min hκ (by norm_num), hl, ?_⟩
  intro d n r m F H _ _ c V Q hr hm hF hc hsat hceq hdeg hnd hdis hsize hcov
    hreg hQ hα hJ hcommon hguest
  by_cases hx : CompleteCross H c
  · have hmn : m ≤ n := by
      let i : Fin r := ⟨0, by omega⟩
      rw [← hsize i]
      simpa only [Fintype.card_fin] using Finset.card_le_univ (V i)
    exact weakenPrepared (min_le_right _ _) (min_le_right _ _)
      (prepared_of_completeCross F H c hc hmn hx)
  obtain ⟨G, instG, hFG, hG, hlow, hmono⟩ := saturate n F hF
  let _ : DecidableRel G.Adj := instG
  obtain ⟨K, hK, hKcard⟩ := independent n G hG.le
  change GuestSupport F ρ at hguest
  obtain ⟨I, _, _, hI, _⟩ := hguest
  have hcard : (I ∩ outside F).card ≤ (outside G).card :=
    Finset.card_le_card fun x h => hmono (Finset.mem_inter.mp h).2
  have houtside : ρ * (n : ℝ) ≤ ((outside G).card : ℝ) :=
    hI.trans (by exact_mod_cast hcard)
  have hlarge : (ρ / 4) * (n : ℝ) ≤ ((K ∩ outside G).card : ℝ) := by
    have hcast : ((outside G).card : ℝ) ≤ 4 * ((K ∩ outside G).card : ℝ) := by
      exact_mod_cast hKcard
    linarith only [houtside, hcast]
  apply weakenPrepared (min_le_left _ _) (min_le_left _ _)
  apply prepared_of_supergraph hFG
  obtain ⟨s, U, D, f, p, k, W, A, hU, hf, hlinks, hind, hbuf, hk, hvalid, hp⟩ :=
    hphase n r m G H c V Q hr hm hG hlow ⟨K, hK, hlarge⟩ hceq hdeg hnd hdis hsize hcov
      hreg hQ hα hJ hcommon hx
  refine ⟨s, U, D, f, p, k, W, A, hU, hf, hlinks, hind, hbuf, hk, hvalid, ?_⟩
  intro i
  exact moments (Fin n) (remaining D p i) (W i) (free U D f i) (k i) A (hp i)

end OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1
