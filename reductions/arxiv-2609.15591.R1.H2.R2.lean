import OMAReductions.R_arxiv_2609_15591_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Reduction arxiv-2609.15591.R1.H2.R2. The non-bipartite case is reduced to graphs which
--   (a) are not a box product of a regular bipartite graph with a regular graph of degree >= 2, and
--   (b) have no two-colouring of the vertices whose crossing part and inner part commute and
--       have degrees b, c with b^2 + c^2 <= 4 (d - 1).
-- The tool is the identity (B + D C)^2 = B^2 + C^2, for D the diagonal sign of a cut, B the
-- crossing part and C the inner part, when B and C commute. H1 is the theorem of Marcus, Spielman
-- and Srivastava. H2 and H3 are the two consequences of the identity. H4 is the open core.

namespace OMA.R_arxiv_2609_15591_R1_H2_R2

open OMA.S_arxiv_2609_15591

/-- Marcus, Spielman and Srivastava: every bipartite regular graph has a good signing. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsRegularOfDegree d → G.Colorable 2 →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- A commuting cut gives a good signing. The hypothesis: `G` has a cut `f` whose crossing part
(degree `b`) and inner part (degree `c`) commute, with `b ^ 2 + c ^ 2 ≤ 4 * (d - 1)`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], (∃ (f : V → Bool) (b c : ℕ), b ^ 2 + c ^ 2 + 4 ≤ 4 * d ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u ≠ f v).card = b) ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u = f v).card = c) ∧
      ∀ u w, (Finset.univ.filter fun v =>
          (G.Adj u v ∧ f u ≠ f v) ∧ (G.Adj v w ∧ f v = f w)).card =
        (Finset.univ.filter fun v => (G.Adj u v ∧ f u = f v) ∧ (G.Adj v w ∧ f v ≠ f w)).card) →
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

/-- Signings of the two factors of a box product, one of them bipartite, combine: the squares of
the spectral bounds add. -/
def H3 : Prop :=
  ∀ (V₁ V₂ : Type) [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ □ G₂).Adj], G₁.Colorable 2 → ∀ r₁ r₂ r : ℝ, 0 ≤ r →
    r₁ ^ 2 + r₂ ^ 2 ≤ r ^ 2 →
    (∃ σ : V₁ → V₁ → ℝ, IsSigning G₁ σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G₁ σ)) μ → |μ| ≤ r₁) →
    (∃ σ : V₂ → V₂ → ℝ, IsSigning G₂ σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G₂ σ)) μ → |μ| ≤ r₂) →
    ∃ σ : V₁ × V₂ → V₁ × V₂ → ℝ, IsSigning (G₁ □ G₂) σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj (G₁ □ G₂) σ)) μ → |μ| ≤ r

/-- The open core: non-bipartite Ramanujan graphs with no bipartite box factor (not a box
product of a bipartite regular graph of degree at least 1 and a regular graph of degree at least 2)
and no commuting cut. -/
def H4 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1)

lemma hasEig_iff {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ ∃ x : V → ℝ, x ≠ 0 ∧ M.mulVec x = μ • x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa [Matrix.toLin'_apply] using hx.apply_eq_smul⟩
  · rintro ⟨x, hx, h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply] using h), hx⟩

lemma transport {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel K.Adj]
    (e : G ≃g K) (r : ℝ)
    (h : ∃ σ : W → W → ℝ, IsSigning K σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj K σ)) μ → |μ| ≤ r) :
    ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ → |μ| ≤ r := by
  obtain ⟨σ, hσ, hr⟩ := h
  refine ⟨fun u v => σ (e u) (e v), ⟨fun u v => hσ.1 _ _, fun u v huv =>
    hσ.2 _ _ (e.map_adj_iff.2 huv)⟩, fun μ hμ => hr μ ?_⟩
  rw [hasEig_iff] at hμ ⊢
  obtain ⟨x, hx, h⟩ := hμ
  refine ⟨fun w => x (e.symm w), fun h0 => hx ?_, ?_⟩
  · funext v
    have := congrFun h0 (e v)
    simpa using this
  · funext w
    have h2 := congrFun h (e.symm w)
    simp only [Matrix.mulVec, dotProduct, signedAdj, Matrix.of_apply, Pi.smul_apply] at h2 ⊢
    rw [← h2, ← Equiv.sum_comp e.toEquiv]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h3 : K.Adj w (e v) ↔ G.Adj (e.symm w) v := by
      rw [← e.map_adj_iff]; simp
    simp [h3]

lemma box_sum {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ □ G₂).Adj] (F : V₁ × V₂ → ℝ) (a : V₁) (b : V₂) :
    (∑ p, if (G₁ □ G₂).Adj (a, b) p then F p else 0) =
      (∑ a', if G₁.Adj a a' then F (a', b) else 0) +
        ∑ b', if G₂.Adj b b' then F (a, b') else 0 := by
  have h1 : ∀ p : V₁ × V₂, (if (G₁ □ G₂).Adj (a, b) p then F p else 0) =
      (if b = p.2 then (if G₁.Adj a p.1 then F (p.1, b) else 0) else 0) +
        (if a = p.1 then (if G₂.Adj b p.2 then F (a, p.2) else 0) else 0) := by
    rintro ⟨x, y⟩
    simp only [SimpleGraph.boxProd_adj]
    by_cases hx : a = x <;> by_cases hy : b = y
    · subst hx; subst hy; simp
    · subst hx; simp [hy]
    · subst hy; simp [hx]
    · simp [hx, hy]
  simp_rw [h1, Finset.sum_add_distrib, Fintype.sum_prod_type]
  congr 1
  · simp
  · rw [Finset.sum_comm]; simp

lemma lift_eig {V V₁ V₂ : Type} [Fintype V] [DecidableEq V] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] (G : SimpleGraph V)
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G.Adj] [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (e : G ≃g G₁ □ G₂) (s : V₁ → ℝ) (hs : ∃ a, s a ≠ 0) (c θ : ℝ)
    (h1 : ∀ a, (∑ a', if G₁.Adj a a' then s a' else 0) = c * s a)
    (hθ : Module.End.HasEigenvalue (Matrix.toLin' (G₂.adjMatrix ℝ)) θ) :
    Module.End.HasEigenvalue (Matrix.toLin' (G.adjMatrix ℝ)) (c + θ) := by
  classical
  rw [hasEig_iff] at hθ ⊢
  obtain ⟨x, hx, h⟩ := hθ
  obtain ⟨a₀, ha₀⟩ := hs
  obtain ⟨b₀, hb₀⟩ := Function.ne_iff.1 hx
  refine ⟨fun v => s (e v).1 * x (e v).2, fun h0 => ?_, ?_⟩
  · have := congrFun h0 (e.symm (a₀, b₀))
    simp only [RelIso.apply_symm_apply, Pi.zero_apply] at this
    exact mul_ne_zero ha₀ hb₀ this
  · funext v
    have h2 := congrFun h (e v).2
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul,
      ite_mul, one_mul, zero_mul] at h2 ⊢
    have h3 : (∑ w, if G.Adj v w then s (e w).1 * x (e w).2 else 0) =
        ∑ p, if (G₁ □ G₂).Adj ((e v).1, (e v).2) p then s p.1 * x p.2 else 0 := by
      rw [← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : (G₁ □ G₂).Adj (e v) (e w) ↔ G.Adj v w := e.map_adj_iff
      exact if_congr this.symm rfl rfl
    rw [h3, box_sum G₁ G₂ (fun p => s p.1 * x p.2)]
    have h4 : (∑ a', if G₁.Adj (e v).1 a' then s a' * x (e v).2 else 0) =
        c * s (e v).1 * x (e v).2 := by
      rw [← h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> simp
    have h5 : (∑ b', if G₂.Adj (e v).2 b' then s (e v).1 * x b' else 0) =
        s (e v).1 * (θ * x (e v).2) := by
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by split_ifs <;> simp
    simp only
    rw [h4, h5]
    ring

lemma sum_ite_one {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (h : G.IsRegularOfDegree d) (a : V) : (∑ v, if G.Adj a v then (1 : ℝ) else 0) = d := by
  rw [← h a, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  simp

lemma sqrt_step (a b : ℝ) (ha : 1 ≤ a) (hb : 0 ≤ b) :
    2 * Real.sqrt (a + b) ≤ 2 * Real.sqrt a + b := by
  have h1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 ha
  have h2 : Real.sqrt (a + b) ≤ Real.sqrt a + b / 2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have := Real.sq_sqrt (show (0 : ℝ) ≤ a by linarith)
    nlinarith [sq_nonneg b, mul_nonneg hb (sub_nonneg.2 h1)]
  linarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2609_15591_R1.H2 := by
  intro h1 h2 h3 h4 d hd V
  suffices H : ∀ n : ℕ, ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj], Fintype.card V = n → IsRamanujan G d →
      ¬ G.Colorable 2 → ∃ σ : V → V → ℝ, IsSigning G σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d : ℝ) - 1) by
    intro _ _ G _ hR hb
    exact H _ d hd V G rfl hR hb
  clear hd d V
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d hd V _ _ G _ hn hR hb
  by_cases hcut : (∃ (f : V → Bool) (b c : ℕ), b ^ 2 + c ^ 2 + 4 ≤ 4 * d ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u ≠ f v).card = b) ∧
      (∀ u, (Finset.univ.filter fun v => G.Adj u v ∧ f u = f v).card = c) ∧
      ∀ u w, (Finset.univ.filter fun v =>
          (G.Adj u v ∧ f u ≠ f v) ∧ (G.Adj v w ∧ f v = f w)).card =
        (Finset.univ.filter fun v => (G.Adj u v ∧ f u = f v) ∧ (G.Adj v w ∧ f v ≠ f w)).card)
  · exact h2 d V G hcut
  by_cases hfac : (∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂) (_ : DecidableEq V₁) (_ : DecidableEq V₂)
      (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (_ : DecidableRel G₁.Adj)
      (_ : DecidableRel G₂.Adj) (d₁ d₂ : ℕ), 1 ≤ d₁ ∧ 2 ≤ d₂ ∧ G₁.IsRegularOfDegree d₁ ∧
        G₂.IsRegularOfDegree d₂ ∧ G₁.Colorable 2 ∧ Nonempty (G ≃g G₁ □ G₂))
  swap
  · exact h4 d hd V G hR hb hfac hcut
  obtain ⟨V₁, V₂, _, _, _, _, G₁, G₂, _, _, d₁, d₂, hd₁, hd₂, hr₁, hr₂, hc₁, ⟨e⟩⟩ := hfac
  classical
  have hconn : (G₁ □ G₂).Connected := (SimpleGraph.Iso.connected_iff e).1 hR.1
  have hconn₂ : G₂.Connected := hconn.ofBoxProdRight
  obtain ⟨v₀⟩ := hR.1.nonempty
  have hdeg : d = d₁ + d₂ := by
    have t1 := sum_ite_one G d hR.2.1 v₀
    have t2 : (∑ w, if G.Adj v₀ w then (1 : ℝ) else 0) =
        ∑ p, if (G₁ □ G₂).Adj ((e v₀).1, (e v₀).2) p then (1 : ℝ) else 0 := by
      rw [← Equiv.sum_comp e.toEquiv]
      refine Finset.sum_congr rfl fun w _ => ?_
      have : (G₁ □ G₂).Adj (e v₀) (e w) ↔ G.Adj v₀ w := e.map_adj_iff
      exact if_congr this.symm rfl rfl
    rw [t2, box_sum G₁ G₂ (fun _ => 1), sum_ite_one G₁ d₁ hr₁, sum_ite_one G₂ d₂ hr₂] at t1
    exact_mod_cast t1.symm
  have hd₁' : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
  have hd₂' : (2 : ℝ) ≤ d₂ := by exact_mod_cast hd₂
  have hdR : (d : ℝ) = d₁ + d₂ := by exact_mod_cast hdeg
  -- a signing of the first factor
  have g₁ : ∃ r₁ : ℝ, r₁ ^ 2 ≤ 4 * (d₁ : ℝ) ∧ (2 ≤ d₁ ∨ d₁ = 1) ∧
      r₁ ^ 2 ≤ 4 * (d₁ : ℝ) ∧ ∃ σ : V₁ → V₁ → ℝ, IsSigning G₁ σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G₁ σ)) μ → |μ| ≤ r₁ := by
    rcases Nat.lt_or_ge d₁ 2 with h | h
    · have h1' : d₁ = 1 := by omega
      subst h1'
      refine ⟨1, by norm_num, Or.inr rfl, by norm_num, fun _ _ => 1,
        ⟨fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩, fun μ hμ => ?_⟩
      have := OMA.R_arxiv_2609_15591_R1.eig_le_deg G₁ 1 hr₁ _
        ⟨fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩ μ hμ
      simpa using this
    · have hh : (2 * Real.sqrt ((d₁ : ℝ) - 1)) ^ 2 ≤ 4 * (d₁ : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      exact ⟨_, hh, Or.inl h, hh, h1 d₁ h V₁ G₁ hr₁ hc₁⟩
  obtain ⟨r₁, hr1, -, -, hs₁⟩ := g₁
  -- a signing of the second factor
  have g₂ : ∃ σ : V₂ → V₂ → ℝ, IsSigning G₂ σ ∧
      ∀ μ : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G₂ σ)) μ →
        |μ| ≤ 2 * Real.sqrt ((d₂ : ℝ) - 1) := by
    by_cases hb₂ : G₂.Colorable 2
    · exact h1 d₂ hd₂ V₂ G₂ hr₂ hb₂
    rcases Nat.lt_or_ge d₂ 3 with h | h
    · have h2' : d₂ = 2 := by omega
      subst h2'
      refine ⟨fun _ _ => 1, ⟨fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩, fun μ hμ => ?_⟩
      have := OMA.R_arxiv_2609_15591_R1.eig_le_deg G₂ 2 hr₂ _
        ⟨fun _ _ => rfl, fun _ _ _ => Or.inl rfl⟩ μ hμ
      norm_num at this ⊢
      exact this
    · have hcard : Fintype.card V₂ < n := by
        have hv : Fintype.card V = Fintype.card V₁ * Fintype.card V₂ := by
          rw [← Fintype.card_prod]; exact Fintype.card_congr e.toEquiv
        have h2c : 0 < Fintype.card V₂ := Fintype.card_pos_iff.2 ⟨(e v₀).2⟩
        have h1c : 1 < Fintype.card V₁ := by
          have hp : 0 < G₁.degree (e v₀).1 := by rw [hr₁]; omega
          obtain ⟨w, hw⟩ := (G₁.degree_pos_iff_exists_adj _).1 hp
          exact Fintype.one_lt_card_iff.2 ⟨_, _, hw.ne⟩
        rw [← hn, hv]
        nlinarith
      refine ih _ hcard d₂ h V₂ G₂ rfl ⟨hconn₂, hr₂, fun θ hθ hne => ?_⟩ hb₂
      have hbd : 2 * Real.sqrt ((d : ℝ) - 1) ≤ 2 * Real.sqrt ((d₂ : ℝ) - 1) + d₁ := by
        have := sqrt_step ((d₂ : ℝ) - 1) d₁ (by linarith) (by linarith)
        rwa [show (d₂ : ℝ) - 1 + d₁ = d - 1 by rw [hdR]; ring] at this
      rcases le_or_gt 0 θ with hpos | hneg
      · have hl := lift_eig G G₁ G₂ e (fun _ => 1) ⟨(e v₀).1, one_ne_zero⟩ d₁ θ
          (fun a => by simpa using sum_ite_one G₁ d₁ hr₁ a) hθ
        have := hR.2.2 _ hl (by
          rw [abs_of_nonneg (by linarith), hdR]
          rw [abs_of_nonneg hpos] at hne
          intro hh; exact hne (by linarith))
        rw [abs_of_nonneg (by linarith)] at this
        rw [abs_of_nonneg hpos]
        linarith
      · obtain ⟨col⟩ := hc₁
        have hl := lift_eig G G₁ G₂ e (fun a => if col a = 0 then 1 else -1)
          ⟨(e v₀).1, by split_ifs <;> norm_num⟩ (-d₁) θ (fun a => by
            rw [← sum_ite_one G₁ d₁ hr₁ a, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : G₁.Adj a b
            · have hne' := col.valid hab
              have : (col b = 0) ↔ ¬ (col a = 0) := by
                generalize col a = p at *
                generalize col b = q at *
                revert p q; decide
              by_cases h0 : col a = 0
              · have h0' : ¬ col b = 0 := fun h => (this.1 h) h0
                simp [hab, h0, h0']
              · have h0' : col b = 0 := this.2 h0
                simp [hab, h0, h0']
            · simp [hab]) hθ
        have := hR.2.2 _ hl (by
          rw [abs_of_neg (by linarith), hdR]
          rw [abs_of_neg hneg] at hne
          intro hh; exact hne (by linarith))
        rw [abs_of_neg (by linarith)] at this
        rw [abs_of_neg hneg]
        linarith
  refine transport G (G₁ □ G₂) e _ (h3 V₁ V₂ G₁ G₂ hc₁ r₁ (2 * Real.sqrt ((d₂ : ℝ) - 1))
    (2 * Real.sqrt ((d : ℝ) - 1)) (by positivity) ?_ hs₁ g₂)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), hdR]
  linarith

end OMA.R_arxiv_2609_15591_R1_H2_R2
