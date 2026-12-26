import OMAReductions.R_arxiv_2609_15591_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2609_15591_R1_H2_R2_H4_R1

open OMA.S_arxiv_2609_15591
open OMA.R_arxiv_2609_15591_R1_H2_R2 (hasEig_iff sum_ite_one transport)

private theorem hadamard_energy {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (e : V ↪ W) (h : W → W → ℝ) (m : ℝ)
    (orth : ∀ u v, (∑ j, h j u * h j v) = if u = v then m else 0)
    (x : V → ℝ) :
    (∑ j : W, (∑ i : V, h j (e i) * x i) ^ 2) = m * ∑ i, x i ^ 2 := by
  classical
  calc
    _ = ∑ j : W, ∑ u : V, ∑ v : V, (x u * x v) * (h j (e u) * h j (e v)) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ u : V, ∑ v : V, (x u * x v) * ∑ j, h j (e u) * h j (e v) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u hu
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [orth, EmbeddingLike.apply_eq_iff_eq]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      simp [mul_ite, Finset.sum_ite_eq]
      ring

private theorem principal_energy {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (e : V ↪ W) (h : W → W → ℝ) (m : ℝ) (hm : 0 ≤ m)
    (orth : ∀ u v, (∑ j, h j u * h j v) = if u = v then m else 0)
    (x : V → ℝ) :
    |∑ i, x i * ∑ j, h (e i) (e j) * x j| ≤ Real.sqrt m * ∑ i, x i ^ 2 := by
  classical
  let y (j : W) := ∑ i : V, h j (e i) * x i
  have hrestrict : (∑ i, y (e i) ^ 2) ≤ ∑ j, y j ^ 2 := by
    rw [← Finset.sum_map Finset.univ e (fun j => y j ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun i => y (e i))
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply abs_le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hx)
  rw [mul_pow, Real.sq_sqrt hm]
  calc
    _ ≤ (∑ i, x i ^ 2) * ∑ i, y (e i) ^ 2 := hc
    _ ≤ (∑ i, x i ^ 2) * ∑ j, y j ^ 2 := mul_le_mul_of_nonneg_left hrestrict hx
    _ = _ := by rw [show (∑ j, y j ^ 2) = m * ∑ i, x i ^ 2 from hadamard_energy e h m orth x]; ring

private theorem removed_energy {V : Type} [Fintype V] (p : V → V → Prop) [DecidableRel p]
    (symm : ∀ i j, p i j ↔ p j i) (h : V → V → ℝ) (hab : ∀ i j, |h i j| = 1)
    (r : ℝ) (hr : ∀ i, (∑ j, if p i j then (1 : ℝ) else 0) = r)
    (x : V → ℝ) :
    |∑ i, x i * ∑ j, if p i j then h i j * x j else 0| ≤ r * ∑ i, x i ^ 2 := by
  have point (i j : V) : |x i * (if p i j then h i j * x j else 0)| ≤
      (if p i j then x i ^ 2 + x j ^ 2 else 0) / 2 := by
    split_ifs with hp
    · rw [abs_mul, abs_mul, hab, one_mul]
      nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
    · simp
  have row (i : V) : (∑ j, if p i j then x i ^ 2 else 0) = r * x i ^ 2 := by
    rw [← hr i, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have swap : (∑ i, ∑ j, if p i j then x j ^ 2 else 0) =
      ∑ i, ∑ j, if p i j then x i ^ 2 else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      if_congr (symm j i) rfl rfl
  calc
    _ ≤ ∑ i, ∑ j, |x i * (if p i j then h i j * x j else 0)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mul_sum]
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (if p i j then x i ^ 2 + x j ^ 2 else 0) / 2 := by
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j
    _ = _ := by
      simp_rw [← Finset.sum_div, ite_add_zero, Finset.sum_add_distrib, swap,
        row, ← Finset.mul_sum]
      ring

-- Symmetric sign tables with orthogonal columns at orders that are powers of two.
def H1 : Prop :=
  ∀ k : ℕ, ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (h : W → W → ℝ),
    Fintype.card W = 2 ^ k ∧ (∀ u v, h u v = h v u) ∧
    (∀ u v, h u v = 1 ∨ h u v = -1) ∧
    ∀ u v, (∑ j, h j u * h j v) = if u = v then (2 : ℝ) ^ k else 0

section

private theorem dense_signing (tables : H1) {V : Type}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d k : ℕ) (reg : G.IsRegularOfDegree d) (size : Fintype.card V ≤ 2 ^ k)
    (bound : Real.sqrt ((2 : ℝ) ^ k) + ((Fintype.card V : ℝ) - d) ≤
      2 * Real.sqrt ((d : ℝ) - 1)) :
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1) := by
  classical
  obtain ⟨W, hF, hD, h, hcard, hsymm, hcases, horth⟩ := tables k
  obtain ⟨e⟩ : Nonempty (V ↪ W) := Function.Embedding.nonempty_of_card_le (by rwa [hcard])
  let σ : V → V → ℝ := fun i j => h (e i) (e j)
  have hab (i j : V) : |σ i j| = 1 := by
    rcases hcases (e i) (e j) with hp | hp <;> norm_num [σ, hp]
  refine ⟨σ, ⟨fun i j => hsymm _ _, fun i j _ => hcases _ _⟩, ?_⟩
  intro μ hμ
  obtain ⟨x, hne, hx⟩ := (hasEig_iff (signedAdj G σ) μ).mp hμ
  let q : ℝ := ∑ i, x i ^ 2
  have hq : 0 < q := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hzero
      exact hne (funext hzero)
    exact (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i))
  have hcount (i : V) :
      (∑ j, if ¬ G.Adj i j then (1 : ℝ) else 0) = (Fintype.card V : ℝ) - d := by
    rw [← sum_ite_one G d reg i, ← show (∑ _ : V, (1 : ℝ)) = Fintype.card V by simp,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hij : G.Adj i j <;> simp [hij]
  let a : ℝ := ∑ i, x i * ∑ j, σ i j * x j
  let b : ℝ := ∑ i, x i * ∑ j, if ¬ G.Adj i j then σ i j * x j else 0
  have ha : |a| ≤ Real.sqrt ((2 : ℝ) ^ k) * q :=
    principal_energy e h _ (by positivity) horth x
  have hb : |b| ≤ ((Fintype.card V : ℝ) - d) * q :=
    removed_energy (fun i j => ¬ G.Adj i j) (fun i j => not_congr (G.adj_comm i j))
      σ hab _ hcount x
  have hrow (i : V) : (∑ j, σ i j * x j) -
      (∑ j, if ¬ G.Adj i j then σ i j * x j else 0) = μ * x i := by
    have hi := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, signedAdj, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul] at hi
    rw [← hi, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases hij : G.Adj i j <;> simp [hij]
  have heq : a - b = μ * q := by
    dsimp only [a, b, q]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_sub, hrow]; ring
  apply le_of_mul_le_mul_right _ hq
  calc
    |μ| * q = |a - b| := by rw [heq, abs_mul, abs_of_pos hq]
    _ ≤ |a| + |b| := by simpa [sub_eq_add_neg] using abs_add_le a (-b)
    _ ≤ (Real.sqrt ((2 : ℝ) ^ k) + ((Fintype.card V : ℝ) - d)) * q := by
      rw [add_mul]
      exact add_le_add ha hb
    _ ≤ _ := mul_le_mul_of_nonneg_right bound hq.le

end

-- The small complete graph below the dense signing bound.
def H2 : Prop :=
  ∃ σ : Fin 5 → Fin 5 → ℝ, IsSigning (⊤ : SimpleGraph (Fin 5)) σ ∧
    ∀ μ : ℝ, Module.End.HasEigenvalue
      (Matrix.toLin' (signedAdj (⊤ : SimpleGraph (Fin 5)) σ)) μ →
      |μ| ≤ 2 * Real.sqrt 3

-- Cubic graphs that survive the earlier structural reductions.
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G 3 → ¬ G.Colorable 2 → ¬ (∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : DecidableEq V₁) (_ : DecidableEq V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (_ : DecidableRel G₁.Adj)
      (_ : DecidableRel G₂.Adj) (d₁ d₂ : ℕ), 1 ≤ d₁ ∧ 2 ≤ d₂ ∧ G₁.IsRegularOfDegree d₁ ∧
        G₂.IsRegularOfDegree d₂ ∧ G₁.Colorable 2 ∧ Nonempty (G ≃g G₁ □ G₂)) →
    ¬ (∃ (f : V → Bool) (b c : ℕ), b ^ 2 + c ^ 2 + 4 ≤ 4 * 3 ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u ≠ f v).card = b) ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u = f v).card = c) ∧
      ∀ u w, (Finset.univ.filter fun v =>
          (G.Adj u v ∧ f u ≠ f v) ∧ (G.Adj v w ∧ f v = f w)).card =
        (Finset.univ.filter fun v => (G.Adj u v ∧ f u = f v) ∧ (G.Adj v w ∧ f v ≠ f w)).card) →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((3 : ℝ) - 1)

-- Higher degrees outside the dense signing bound and the small complete case.
def H4 : Prop :=
  ∀ (d : ℕ), 4 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], IsRamanujan G d → ¬ G.Colorable 2 → ¬ (∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : DecidableEq V₁) (_ : DecidableEq V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (_ : DecidableRel G₁.Adj)
      (_ : DecidableRel G₂.Adj) (d₁ d₂ : ℕ), 1 ≤ d₁ ∧ 2 ≤ d₂ ∧ G₁.IsRegularOfDegree d₁ ∧
        G₂.IsRegularOfDegree d₂ ∧ G₁.Colorable 2 ∧ Nonempty (G ≃g G₁ □ G₂)) →
    ¬ (∃ (f : V → Bool) (b c : ℕ), b ^ 2 + c ^ 2 + 4 ≤ 4 * d ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u ≠ f v).card = b) ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u = f v).card = c) ∧
      ∀ u w, (Finset.univ.filter fun v =>
          (G.Adj u v ∧ f u ≠ f v) ∧ (G.Adj v w ∧ f v = f w)).card =
        (Finset.univ.filter fun v => (G.Adj u v ∧ f u = f v) ∧ (G.Adj v w ∧ f v ≠ f w)).card) →
    ¬ (d = 4 ∧ Fintype.card V = 5) →
    ¬ (∃ k : ℕ, Fintype.card V ≤ 2 ^ k ∧
      Real.sqrt ((2 : ℝ) ^ k) + ((Fintype.card V : ℝ) - d) ≤
        2 * Real.sqrt ((d : ℝ) - 1)) →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_15591_R1_H2_R2.H4 := by
  intro tables five cubic residual d hd V instF instD G instAdj hR hb hfac hcut
  by_cases h3 : d = 3
  · subst d
    exact cubic V G hR hb hfac hcut
  by_cases hsmall : d = 4 ∧ Fintype.card V = 5
  · obtain ⟨rfl, hcard⟩ := hsmall
    have hall (u v : V) (huv : u ≠ v) : G.Adj u v :=
      ((G.degree_eq_card_sub_one u).1 (by rw [hR.2.1 u, hcard])) huv
    let e : V ≃ Fin 5 := Fintype.equivFinOfCardEq hcard
    let g : G ≃g (⊤ : SimpleGraph (Fin 5)) :=
      { toEquiv := e
        map_rel_iff' := by
          intro u v
          exact ⟨fun h => hall u v (fun heq => h (congrArg e heq)),
            fun h heq => h.ne (e.injective heq)⟩ }
    have h := transport G _ g _ five
    norm_num at h ⊢
    exact h
  by_cases hdense : ∃ k : ℕ, Fintype.card V ≤ 2 ^ k ∧
      Real.sqrt ((2 : ℝ) ^ k) + ((Fintype.card V : ℝ) - d) ≤
        2 * Real.sqrt ((d : ℝ) - 1)
  · obtain ⟨k, hsize, hbound⟩ := hdense
    exact dense_signing tables G d k hR.2.1 hsize hbound
  exact residual d (by omega) V G hR hb hfac hcut hsmall hdense

end OMA.R_arxiv_2609_15591_R1_H2_R2_H4_R1
