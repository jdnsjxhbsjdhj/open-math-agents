import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Critical planting reduces to dimension-one cross cores and planting at a
scale set by a densest subpattern in dimensions at least two.
-/

open MeasureTheory OMA.S_mo_485458
open scoped BigOperators Classical ENNReal

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1 (upward_cylinder mapped_edges)


private theorem exists_densest {P : Type*} [Fintype P] (valid : P → Prop)
    (v e : P → ℕ) (hPos : ∀ J, valid J → 0 < v J) (hSome : ∃ L, valid L) :
    ∃ J, valid J ∧ ∀ L, valid L → v J * e L ≤ v L * e J := by
  classical
  obtain ⟨L, hL⟩ := hSome
  let s : Finset P := Finset.univ.filter valid
  let density (J : P) : ℝ := (e J : ℝ) / (v J : ℝ)
  have hmem (J : P) : J ∈ s ↔ valid J := by simp [s]
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image s density ⟨L, (hmem L).2 hL⟩
  have hJF := (hmem J).1 hJ
  refine ⟨J, hJF, fun T hTF => ?_⟩
  have hposJ : (0 : ℝ) < (v J : ℝ) := by exact_mod_cast hPos J hJF
  have hposT : (0 : ℝ) < (v T : ℝ) := by exact_mod_cast hPos T hTF
  have hreal := (div_le_div_iff₀ hposT hposJ).mp (hmax T ((hmem T).2 hTF))
  exact_mod_cast (show (v J : ℝ) * e T ≤ (v T : ℝ) * e J by simpa only [mul_comm] using hreal)

private theorem densest_dense {v e a b : ℕ} (hv : 0 < v) (hDense : a < b)
    (hMax : v * b ≤ a * e) : v < e := by
  by_contra! h
  have hRight : a * e ≤ v * a := by
    rw [Nat.mul_comm v a]
    exact Nat.mul_le_mul_left _ h
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left hDense hv)) (hMax.trans hRight)

private theorem power_product_le {n K a b e f : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (ha : 0 < a) (hb : b ≤ K) (hDense : f * b ≤ e * a)
    {M : ℝ} (hM : 1 ≤ M) (hScale : (n : ℝ) ^ a * (p : ℝ) ^ f ≤ M) :
    (n : ℝ) ^ b * (p : ℝ) ^ e ≤ M ^ K := by
  apply le_of_pow_le_pow_left₀ ha.ne' (pow_nonneg (zero_le_one.trans hM) _)
  calc
    ((n : ℝ) ^ b * (p : ℝ) ^ e) ^ a = (n : ℝ) ^ (b * a) * (p : ℝ) ^ (e * a) := by
      simp only [mul_pow, pow_mul]
    _ ≤ (n : ℝ) ^ (a * b) * (p : ℝ) ^ (f * b) := by
      rw [Nat.mul_comm a b]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.2.1 p.2.2 hDense) (by positivity)
    _ = ((n : ℝ) ^ a * (p : ℝ) ^ f) ^ b := by simp only [mul_pow, pow_mul]
    _ ≤ M ^ b := pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg p.2.1 _)) hScale _
    _ ≤ M ^ K := pow_le_pow_right₀ hM hb
    _ ≤ (M ^ K) ^ a := le_self_pow₀ (one_le_pow₀ hM) ha.ne'

private theorem descFactorial_bounds {n a : ℕ} (h : 2 * a ≤ n) :
    ((n : ℝ) / 2) ^ a ≤ (n.descFactorial a : ℝ) ∧
      (n.descFactorial a : ℝ) ≤ (n : ℝ) ^ a := by
  have hn : n ≤ 2 * (n + 1 - a) := by omega
  have hreal : (n : ℝ) ≤ 2 * ((n + 1 - a : ℕ) : ℝ) := by exact_mod_cast hn
  have hbase : (n : ℝ) / 2 ≤ ((n + 1 - a : ℕ) : ℝ) := by linarith
  constructor
  · exact (pow_le_pow_left₀ (by positivity) hbase a).trans
      (by exact_mod_cast n.pow_sub_le_descFactorial a)
  · exact_mod_cast n.descFactorial_le_pow a

private theorem compare_mean {K n a e : ℕ} (p : Set.Icc (0 : ℝ) 1)
    (ha : a ≤ K) (hn : 2 * K ≤ n) :
    let w := (n.descFactorial a : ℝ) * (p : ℝ) ^ e
    w ≤ (n : ℝ) ^ a * (p : ℝ) ^ e ∧ (n : ℝ) ^ a * (p : ℝ) ^ e ≤ 2 ^ K * w := by
  obtain ⟨hlo, hhi⟩ := descFactorial_bounds (show 2 * a ≤ n by omega)
  have hp := pow_nonneg p.2.1 e
  dsimp only
  refine ⟨mul_le_mul_of_nonneg_right hhi hp, ?_⟩
  calc
    (n : ℝ) ^ a * (p : ℝ) ^ e = 2 ^ a * (((n : ℝ) / 2) ^ a * (p : ℝ) ^ e) := by
      rw [← mul_assoc, ← mul_pow, show 2 * ((n : ℝ) / 2) = n by ring]
    _ ≤ 2 ^ K * ((n.descFactorial a : ℕ) * (p : ℝ) ^ e) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) ha)
        (mul_le_mul_of_nonneg_right hlo hp) (mul_nonneg (by positivity) hp) (by positivity)

/-- Cross cores at polynomial average degree, as in the construction in
Lemma 3.1 of arXiv:2610.41581. -/
def H1 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) < (p : ℝ) →
      1 - δ < (SimpleGraph.binomialRandom (Fin n) p).real
        {G | ∀ x : Fin n → ℝ, Function.Injective x →
            ∃ U W : Finset (Fin n), n ≤ 6 * (U ∪ W).card ∧
              (∃ a ∈ U, ∃ b ∈ U, G.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ W, G.Adj a b) ∧
              ∀ (D : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin D)),
                (∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b)) →
                ∀ u ∈ U, ∀ v ∈ W, dist (x u) (x v) = dist (y u) (y v)}

/-- A cross core and two-neighbor absorption certify rigidity in dimension one. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ x : Fin n → ℝ, Function.Injective x →
        ∃ U W : Finset (Fin n), n ≤ 6 * (U ∪ W).card ∧
          (∃ a ∈ U, ∃ b ∈ U, G.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ W, G.Adj a b) ∧
          ∀ (D : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin D)),
            (∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b)) →
            ∀ u ∈ U, ∀ v ∈ W, dist (x u) (x v) = dist (y u) (y v)) →
    (∀ C : Finset (Fin n), n ≤ 6 * C.card → C ≠ Finset.univ →
        ∃ z ∉ C, ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj z a ∧ G.Adj z b) →
    GenericallyUniversallyRigid G 1

/-- Bound planting at the appearance scale of a densest subpattern in dimensions at least two. -/
def H3 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ c : ℝ, 0 < c ∧ ∀ (K : ℕ) (r M : ℝ), 0 < r → 0 < M →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
        (p : ℝ) < (n : ℝ) ^ (-(1 : ℝ) / (4 * (d : ℝ))) →
        δ ≤ (rigidityProbability n d p).toReal →
        (rigidityProbability n d p).toReal ≤ 1 - δ →
        let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
        let μ := SimpleGraph.binomialRandom (Fin n) p
        let C := fun (J : P) (f : Fin J.1.val ↪ Fin n) => Set.Ici (J.2.map f)
        let W := fun J : P => ∑ f, μ.real (C J f ∩ Set.univ)
        let sub := fun (J F : P) => (∃ u v, J.2.Adj u v) ∧
          ∃ f : Fin J.1.val ↪ Fin F.1.val, J.2.map f ≤ F.2
        let e := fun J : P => J.2.edgeSet.ncard
        let S := {G : SimpleGraph (Fin n) | ¬ GenericallyUniversallyRigid G d}
        ∀ F J : P, sub J F → J.1.val < e J →
          (∀ L : P, sub L F → J.1.val * e L ≤ L.1.val * e J) →
          (∀ L : P, sub L F → r < W L) →
          r < (n : ℝ) ^ J.1.val * (p : ℝ) ^ e J →
          (n : ℝ) ^ J.1.val * (p : ℝ) ^ e J ≤ M →
          r < μ.real (⋃ f, C F f) → c * W F ≤ ∑ f, μ.real (C F f ∩ S)

/-- The two-neighbor absorption condition holds at polynomial average degree. -/
def H4 : Prop :=
  ∀ κ : ℝ, 0 < κ → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) < (p : ℝ) →
      (SimpleGraph.binomialRandom (Fin n) p).real {G | ¬ (∀ C : Finset (Fin n), n ≤ 6 * C.card → C ≠ Finset.univ →
          ∃ z ∉ C, ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj z a ∧ G.Adj z b)} < δ

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1.H3 := by
  classical
  intro h₁ h₂ h₃ h₄ d hd δ hδ hhalf
  by_cases hd₁ : d = 1
  · subst d
    refine ⟨δ, hδ, ?_⟩
    intro K r B _ _
    let κ : ℝ := 1 / (2 * ((K + 2 : ℕ) : ℝ))
    have hκ : 0 < κ := by dsimp [κ]; positivity
    obtain ⟨N₁, hN₁⟩ := h₁ κ hκ (δ / 2) (half_pos hδ)
    obtain ⟨N₄, hN₄⟩ := h₄ κ hκ (δ / 2) (half_pos hδ)
    refine ⟨max N₁ N₄, ?_⟩
    intro n hn p _ hp _ _ hUpper
    exfalso
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let A : Set (SimpleGraph (Fin n)) := {G | ∀ x : Fin n → ℝ, Function.Injective x →
          ∃ U W : Finset (Fin n), n ≤ 6 * (U ∪ W).card ∧
            (∃ a ∈ U, ∃ b ∈ U, G.Adj a b) ∧ (∃ a ∈ W, ∃ b ∈ W, G.Adj a b) ∧
            ∀ (D : ℕ) (y : Fin n → EuclideanSpace ℝ (Fin D)),
              (∀ a b, G.Adj a b → dist (x a) (x b) = dist (y a) (y b)) →
              ∀ u ∈ U, ∀ v ∈ W, dist (x u) (x v) = dist (y u) (y v)}
    let Bad : Set (SimpleGraph (Fin n)) := {G | ¬ (∀ C : Finset (Fin n), n ≤ 6 * C.card → C ≠ Finset.univ →
          ∃ z ∉ C, ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ G.Adj z a ∧ G.Adj z b)}
    have hA : 1 - δ / 2 < μ.real A := hN₁ n ((le_max_left _ _).trans hn) p hp
    have hBad : μ.real Bad < δ / 2 := hN₄ n ((le_max_right _ _).trans hn) p hp
    have hSubset : A \ Bad ⊆ {G | GenericallyUniversallyRigid G 1} :=
      fun G hG => h₂ n G hG.1 (not_not.mp hG.2)
    have hDiff : μ.real A - μ.real Bad ≤ μ.real (A \ Bad) := le_measureReal_sdiff
    have hLower : μ.real A - μ.real Bad ≤ (rigidityProbability n 1 p).toReal :=
      hDiff.trans (measureReal_mono (μ := μ) hSubset)
    linarith
  · obtain ⟨c, hc, hN⟩ := h₃ d (by omega) δ hδ hhalf
    refine ⟨c, hc, ?_⟩
    intro K r B hr hrB
    let M : ℝ := max 1 (2 ^ K * B)
    have hM : 1 ≤ M := le_max_left _ _
    obtain ⟨N, hN⟩ := hN K r (M ^ K) hr (pow_pos (zero_lt_one.trans_le hM) _)
    refine ⟨max N (2 * K), ?_⟩
    intro n hn p _ _ hp hLo hHi
    let P := Σ k : Fin (K + 1), SimpleGraph (Fin k.val)
    let μ := SimpleGraph.binomialRandom (Fin n) p
    let C := fun (J : P) (f : Fin J.1.val ↪ Fin n) => Set.Ici (J.2.map f)
    let W := fun J : P => ∑ f, μ.real (C J f ∩ Set.univ)
    let S := {G : SimpleGraph (Fin n) | ¬ GenericallyUniversallyRigid G d}
    let sub (J F : P) := (∃ u v, J.2.Adj u v) ∧
      ∃ f : Fin J.1.val ↪ Fin F.1.val, J.2.map f ≤ F.2
    let v (J : P) := J.1.val
    let e (J : P) := J.2.edgeSet.ncard
    change ∀ F : P, (∃ u v, F.2.Adj u v) →
      (∀ J : P, sub J F → r < W J) →
      (∃ L : P, sub L F ∧ v L < e L ∧ W L < B) →
      μ.real (⋃ f, C F f) ≤ r ∨ c * W F ≤ ∑ f, μ.real (C F f ∩ S)
    intro F _ hMean ⟨L, hLF, hLdense, hLmean⟩
    by_cases hRare : μ.real (⋃ f, C F f) ≤ r
    · exact Or.inl hRare
    have hV (J : P) (hJ : sub J F) : 0 < v J := by
      obtain ⟨u, _, _⟩ := hJ.1
      exact Nat.zero_lt_of_lt u.isLt
    obtain ⟨J, hJF, hMax⟩ := exists_densest (fun J => sub J F) v e hV ⟨L, hLF⟩
    have hK : 2 * K ≤ n := (le_max_right _ _).trans hn
    have hFormula (J : P) : W J = (n.descFactorial (v J) : ℝ) * (p : ℝ) ^ e J := by
      have hF (f : Fin J.1.val ↪ Fin n) : μ.real (C J f) = (p : ℝ) ^ e J := by
        change (SimpleGraph.binomialRandom (Fin n) p).real (Set.Ici (J.2.map f)) = _
        rw [upward_cylinder, mapped_edges J.2 f]
      simp only [W, Set.inter_univ, hF, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_embedding_eq, Fintype.card_fin, v]
    have hCompare (J : P) : W J ≤ (n : ℝ) ^ v J * (p : ℝ) ^ e J ∧
        (n : ℝ) ^ v J * (p : ℝ) ^ e J ≤ 2 ^ K * W J := by
      rw [hFormula]
      exact compare_mean p (Nat.lt_succ_iff.mp J.1.isLt) hK
    have hLscale : (n : ℝ) ^ v L * (p : ℝ) ^ e L ≤ M :=
      (hCompare L).2.trans
        ((mul_le_mul_of_nonneg_left hLmean.le (by positivity)).trans (le_max_right _ _))
    have hJscale : r < (n : ℝ) ^ v J * (p : ℝ) ^ e J :=
      (hMean J hJF).trans_le (hCompare J).1
    have hBound : (n : ℝ) ^ v J * (p : ℝ) ^ e J ≤ M ^ K :=
      power_product_le p (hV L hLF) (Nat.lt_succ_iff.mp J.1.isLt)
        (by simpa only [Nat.mul_comm] using hMax L hLF) hM hLscale
    exact Or.inr (hN n ((le_max_left _ _).trans hn) p hp hLo hHi F J hJF
      (densest_dense (hV J hJF) hLdense (hMax L hLF)) hMax hMean hJscale hBound (lt_of_not_ge hRare))

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1
