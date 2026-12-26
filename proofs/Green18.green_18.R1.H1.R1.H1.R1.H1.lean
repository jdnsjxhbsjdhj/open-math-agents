import OMAReductions.R_Green18_green_18_R1_H1_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

-- Step Green18.green_18.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Green18.green_18.R1.H1.R1.H1.R1
-- Credit: @mattdax
-- H1 := ∀ α > (0 : ℝ), α ≤ 1 / 2 → ∃ c > (0 : ℝ), ∃ m₀ : ℕ,     ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),       (∀ a b : G, a * b = b * a) →       Fintype.card G ≥ m₀ →       (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →       (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3

/-!
# Naive corners when each column commutes

Green, Problem 18, and Austin, Question 2, ask about the left translates gx and gy.
https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11
https://arxiv.org/pdf/1503.08746#page=4
Here both corner counts exclude the identity step. The proof of Solymosi's
Theorem 2.1 counts triangles for the BMZ shape, with xg in place of gx.
https://arxiv.org/pdf/1201.3670#page=2

The abelian case is also proved by @maha1 in Green18.green_18.R1.H2.
https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.R1.H2.lean#L10-L151
Here we only require that first coordinates in the same column commute.
-/

namespace Green18ColumnTransfer

-- Original proof: @Genbox. Shortening: @mnewlin.
open Finset SimpleGraph TripartiteFromTriangles

variable {G : Type*} [Group G]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.bmz_corners.lean#L15-L17 (via LTS Wiki)
private def seeds (A : Finset (G × G)) : Finset (G × G × G) :=
  A.map ⟨fun p ↦ (p.1, p.2, p.1 * p.2),
    fun _ _ h ↦ congrArg (fun t : G × G × G ↦ (t.1, t.2.1)) h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.bmz_corners.lean#L19-L21 (via LTS Wiki)
private lemma mem_seeds {A : Finset (G × G)} {x y z : G} :
    (x, y, z) ∈ seeds A ↔ (x, y) ∈ A ∧ x * y = z := by
  simp [seeds, DFunLike.coe]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.bmz_corners.lean#L23-L26 (via LTS Wiki)
private instance (A : Finset (G × G)) : ExplicitDisjoint (seeds A) where
  inj₀ _ _ _ _ h k := mul_right_cancel ((mem_seeds.1 h).2.trans (mem_seeds.1 k).2.symm)
  inj₁ _ _ _ _ h k := mul_left_cancel ((mem_seeds.1 h).2.trans (mem_seeds.1 k).2.symm)
  inj₂ _ _ _ _ h k := (mem_seeds.1 h).2.symm.trans (mem_seeds.1 k).2

variable [Fintype G] [DecidableEq G]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.bmz_corners.lean#L30-L52 (via LTS Wiki)
private lemma triangle_count (A : Finset (G × G)) :
    ((graph (seeds A)).cliqueFinset 3).card = A.card + Green18.numBmzCorners A := by
  -- Include the identity step until all triangles have been counted.
  let C := univ.filter fun (x, y, g) ↦ (x, y) ∈ A ∧ (x * g, y) ∈ A ∧ (x, g * y) ∈ A
  let T : G × G × G → Finset (G ⊕ G ⊕ G) := fun (x, y, g) ↦ toTriangle (x, y, x * g * y)
  have hT (x y g : G) : T (x, y, g) ∈ (graph (seeds A)).cliqueFinset 3 ↔ (x, y, g) ∈ C := by
    simp [T, C, toTriangle_apply, is3Clique_triple_iff, mem_seeds]
    simp [mul_assoc, and_comm]
  have hcount : C.card = ((graph (seeds A)).cliqueFinset 3).card := by
    refine card_nbij T (fun _ h ↦ (hT ..).2 h) ?_ ?_
    · rintro ⟨x, y, g⟩ - ⟨x', y', g'⟩ - h
      have := toTriangle.injective h
      aesop
    · intro s hs
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := SimpleGraph.is3Clique_iff.1 (mem_cliqueFinset_iff.1 hs)
      obtain ⟨x, y, z, heq, _⟩ := graph_triple huv huw hvw
      have h : T (x, y, x⁻¹ * z * y⁻¹) = {u, v, w} := by simpa [T, mul_assoc] using heq
      exact ⟨_, (hT ..).1 (h ▸ hs), h⟩
  rw [← hcount, ← card_filter_add_card_filter_not (fun p : G × G × G ↦ p.2.2 = 1)]
  congr 1
  · apply card_nbij' (fun t ↦ (t.1, t.2.1)) (fun p ↦ (p.1, p.2, 1)) <;>
      simp [C, Set.MapsTo, Set.LeftInvOn, Set.RightInvOn] <;> aesop
  · simp [C, Green18.numBmzCorners, filter_filter, and_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.bmz_corners.lean#L54-L57 (via LTS Wiki)
private lemma removal {G : Type*} [Fintype G] [DecidableEq G] [Nonempty G]
    {t : Finset (G × G × G)} {ε : ℝ} (h : (graph t).FarFromTriangleFree ε) :
    triangleRemovalBound ε * (3 * (Fintype.card G : ℝ)) ^ 3 ≤ ((graph t).cliqueFinset 3).card := by
  convert h.le_card_cliqueFinset using 1
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/Green18.green_18.bmz_corners.lean#L59-L71 (via LTS Wiki)
private theorem manyBmzCorners :
    ∀ α > (0 : ℝ), ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
        Fintype.card G ≥ m₀ → (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
        (Green18.numBmzCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3 := by
  intro α hα
  let c := 27 * triangleRemovalBound (α / 9) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, ⌈1 / c⌉₊, fun G _ _ _ A hm hA ↦ ?_⟩
  have htri := removal (farFromTriangleFree (t := seeds A) (ε := α / 9) (by simp [seeds]; linarith))
  rw [triangle_count, Nat.cast_add] at htri
  have hcard : (A.card : ℝ) ≤ Fintype.card G ^ 2 := by
    exact_mod_cast A.card_le_univ.trans_eq (by simp [sq])
  have := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 (Nat.ceil_le.1 hm)) (sq_nonneg (Fintype.card G : ℝ))
  dsimp only [c] at *
  linarith

/-- In each column, pairwise commutation identifies the two corner conditions
at the very same triple, even if the ambient group is nonabelian. -/
theorem sameCorners (A : Finset (G × G))
    (h : ∀ x z y : G, (x, y) ∈ A → (z, y) ∈ A → x * z = z * x) :
    Green18.numNaiveCorners A = Green18.numBmzCorners A := by
  unfold Green18.numNaiveCorners Green18.numBmzCorners
  congr 1
  ext ⟨x, y, g⟩
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hg, hxy, hgx, hgy⟩
    have he : x * g = g * x :=
      mul_right_cancel ((mul_assoc x g x).trans (h x (g * x) y hxy hgx))
    exact ⟨hg, hxy, by simpa only [he] using hgx, hgy⟩
  · rintro ⟨hg, hxy, hxg, hgy⟩
    have he : x * g = g * x :=
      mul_left_cancel ((h x (x * g) y hxy hxg).trans (mul_assoc x g x))
    exact ⟨hg, hxy, by simpa only [he] using hxg, hgy⟩

/-- The BMZ density bound carries over unchanged to sets with commuting columns. -/
theorem manyNaiveCorners (α : ℝ) (hα : 0 < α) :
    ∃ c > (0 : ℝ), ∃ m₀ : ℕ,
      ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G] (A : Finset (G × G)),
        (∀ x z y : G, (x, y) ∈ A → (z, y) ∈ A → x * z = z * x) →
        Fintype.card G ≥ m₀ → (A.card : ℝ) ≥ α * (Fintype.card G) ^ 2 →
        (Green18.numNaiveCorners A : ℝ) ≥ c * (Fintype.card G) ^ 3 := by
  obtain ⟨c, hc, m₀, h⟩ := manyBmzCorners α hα
  refine ⟨c, hc, m₀, fun G _ _ _ A hcol hm hA ↦ ?_⟩
  rw [sameCorners A hcol]
  exact h G A hm hA

end Green18ColumnTransfer

theorem OMA.solution : OMA.R_Green18_green_18_R1_H1_R1_H1_R1.H1 := by
  intro α hα _
  obtain ⟨c, hc, m₀, h⟩ := Green18ColumnTransfer.manyNaiveCorners α hα
  exact ⟨c, hc, m₀, fun G _ _ _ A hcomm ↦ h G A (fun x z _ _ _ ↦ hcomm x z)⟩
