import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1
import Mathlib

/-!
A reduction of Ol'shanskii's small-cancellation quotient theorem for torsion-free
Gromov word-hyperbolic groups (`OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1.H2`)
via a single cyclically geodesic primitive small-cancellation relator `R`:

1. `H1`: Existence of a cyclically geodesic primitive small-cancellation relator `R`
   representing a conjugate of `t⁻¹ * w` (with `w ∈ P`) satisfying arbitrarily strong
   piece and peripheral-overlap bounds `(ε, μ, ρ)` in any torsion-free `δ`-hyperbolic
   group with a suitable subgroup `P`.
2. `H2`: Hyperbolicity and Greendlinger lower bound (`R.length ≤ 2 * d(1, g)` for every
   nontrivial `g ∈ normalClosure {r}`) for a single-relator small-cancellation quotient
   of a torsion-free `δ`-hyperbolic group.
3. `H3`: Torsion-freeness of a single-relator small-cancellation quotient of a
   torsion-free `δ`-hyperbolic group by a primitive relator.
4. `H4`: Preservation of primitivity of a nontrivial primitive element `a` under a
   single-relator small-cancellation quotient whose relator has small `ε`-overlap with
   cosets of `⟨a⟩`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1_H2_R1

private lemma comm_ne_one_of_suitable {G : Type} [Group G] {a x y : G}
    (hx_ne : ∀ k : ℤ, ¬ IsConj x (a ^ k))
    (hE : ∀ u : G,
      (∃ m : ℕ, m ≠ 0 ∧ (u * x ^ m * u⁻¹ = x ^ m ∨ u * x ^ m * u⁻¹ = (x ^ m)⁻¹)) →
      (∃ m : ℕ, m ≠ 0 ∧ (u * y ^ m * u⁻¹ = y ^ m ∨ u * y ^ m * u⁻¹ = (y ^ m)⁻¹)) →
      u = 1) :
    x * y * x⁻¹ * y⁻¹ ≠ 1 := by
  intro hcomm
  have hxy : x * y * x⁻¹ = y := by
    calc
      x * y * x⁻¹ = (x * y * x⁻¹ * y⁻¹) * y := by group
      _ = y := by rw [hcomm, one_mul]
  have hx1 : x = 1 := hE x
    ⟨1, one_ne_zero, Or.inl (by simp)⟩
    ⟨1, one_ne_zero, Or.inl (by simpa using hxy)⟩
  exact hx_ne 0 (by rw [hx1, zpow_zero])

private lemma mem_normalClosure_of_isConj {G : Type} [Group G] {r s : G}
    (h : IsConj r s) : s ∈ Subgroup.normalClosure ({r} : Set G) := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  have hr : r ∈ Subgroup.normalClosure ({r} : Set G) :=
    Subgroup.subset_normalClosure (Set.mem_singleton r)
  have hconj : u * r * u⁻¹ ∈ Subgroup.normalClosure ({r} : Set G) :=
    (inferInstance : (Subgroup.normalClosure ({r} : Set G)).Normal).conj_mem r hr u
  simpa [hu] using hconj

/-- Existence of a cyclically geodesic primitive small-cancellation relator representing a
conjugate of `t⁻¹ * w` with `w ∈ P` for arbitrarily strong parameters `(ε, μ, ρ)`. -/
def H1 : Prop :=
  let d {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (u v : G) :=
    sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
  let Hyp4 {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (δ : ℕ) :=
    ∀ x y z w : G,
      d f x y + d f z w ≤ max (d f x z + d f y w) (d f x w + d f y z) + 2 * δ
  let S (G : Type) [Group G] (a : G) (P : Subgroup G) :=
    let E (g u : G) := ∃ m : ℕ, m ≠ 0 ∧
      (u * g ^ m * u⁻¹ = g ^ m ∨ u * g ^ m * u⁻¹ = (g ^ m)⁻¹)
    ∃ x ∈ P, ∃ y ∈ P, (∀ k : ℤ, ¬ IsConj x (a ^ k)) ∧
      (∀ k : ℤ, ¬ IsConj y (a ^ k)) ∧
      (∀ m k : ℤ, m ≠ 0 → k ≠ 0 → ¬ IsConj (x ^ m) (y ^ k)) ∧
      ∀ u, E x u → E y u → u = 1
  let TF (G : Type) [Group G] := ∀ g : G, ∀ m : ℕ, m ≠ 0 → g ^ m = 1 → g = 1
  let SymShift {n : ℕ} (R R' : List (Fin n × Bool)) :=
    (∃ p q, R = p ++ q ∧ R' = q ++ p) ∨
    (∃ p q, FreeGroup.invRev R = p ++ q ∧ R' = q ++ p)
  let SC {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (a : G) (ε μ ρ : ℕ)
      (R : List (Fin n × Bool)) :=
    ρ ≤ R.length ∧
    (∀ R' u v, SymShift R R' → R' = u ++ v → d f 1 (f (FreeGroup.mk u)) = u.length) ∧
    (∀ h : G, ∀ k : ℤ, h ^ k = f (FreeGroup.mk R) → k = 1 ∨ k = -1) ∧
    (∀ R₁ R₂ u₁ v₁ u₂ v₂, SymShift R R₁ → SymShift R R₂ →
      R₁ = u₁ ++ v₁ → R₂ = u₂ ++ v₂ →
      ∀ g : G, d f 1 g ≤ ε → d f (f (FreeGroup.mk u₁)) (g * f (FreeGroup.mk u₂)) ≤ ε →
        g * f (FreeGroup.mk R₂) * g⁻¹ ≠ f (FreeGroup.mk R₁) →
        μ * u₁.length ≤ R.length) ∧
    (a ≠ 1 → ∀ R₁ u v, SymShift R R₁ → R₁ = u ++ v →
      ∀ g : G, ∀ k : ℤ, d f 1 g ≤ ε → d f (f (FreeGroup.mk u)) (g * a ^ k) ≤ ε →
        μ * u.length ≤ R.length)
  ∀ (G : Type) [Group G] (n : ℕ) (f : FreeGroup (Fin n) →* G) (δ : ℕ)
    (a t : G) (P : Subgroup G),
    Function.Surjective f → TF G → Hyp4 f δ →
    (a = 1 ∨ ∀ h : G, ∀ k : ℤ, h ^ k = a → k = 1 ∨ k = -1) → S G a P →
    ∀ ε μ ρ : ℕ, ∃ w ∈ P, ∃ R : List (Fin n × Bool),
      IsConj (f (FreeGroup.mk R)) (t⁻¹ * w) ∧ SC f a ε μ ρ R

/-- Hyperbolicity and Greendlinger lower bound for a single-relator small-cancellation
quotient of a torsion-free Gromov word-hyperbolic group. -/
def H2 : Prop :=
  let d {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (u v : G) :=
    sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
  let Hyp4 {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (δ : ℕ) :=
    ∀ x y z w : G,
      d f x y + d f z w ≤ max (d f x z + d f y w) (d f x w + d f y z) + 2 * δ
  let IsHyp (K : Type) [Group K] :=
    ∃ (m : ℕ) (g : FreeGroup (Fin m) →* K), Function.Surjective g ∧
      ∃ δ' : ℕ, Hyp4 g δ'
  let TF (G : Type) [Group G] := ∀ g : G, ∀ m : ℕ, m ≠ 0 → g ^ m = 1 → g = 1
  let SymShift {n : ℕ} (R R' : List (Fin n × Bool)) :=
    (∃ p q, R = p ++ q ∧ R' = q ++ p) ∨
    (∃ p q, FreeGroup.invRev R = p ++ q ∧ R' = q ++ p)
  let SC0 {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (ε μ ρ : ℕ)
      (R : List (Fin n × Bool)) :=
    ρ ≤ R.length ∧
    (∀ R' u v, SymShift R R' → R' = u ++ v → d f 1 (f (FreeGroup.mk u)) = u.length) ∧
    (∀ h : G, ∀ k : ℤ, h ^ k = f (FreeGroup.mk R) → k = 1 ∨ k = -1) ∧
    (∀ R₁ R₂ u₁ v₁ u₂ v₂, SymShift R R₁ → SymShift R R₂ →
      R₁ = u₁ ++ v₁ → R₂ = u₂ ++ v₂ →
      ∀ g : G, d f 1 g ≤ ε → d f (f (FreeGroup.mk u₁)) (g * f (FreeGroup.mk u₂)) ≤ ε →
        g * f (FreeGroup.mk R₂) * g⁻¹ ≠ f (FreeGroup.mk R₁) →
        μ * u₁.length ≤ R.length)
  ∀ (G : Type) [Group G] (n : ℕ) (f : FreeGroup (Fin n) →* G) (δ : ℕ),
    Function.Surjective f → TF G → Hyp4 f δ →
    ∃ ε μ ρ : ℕ, ∀ R : List (Fin n × Bool), SC0 f ε μ ρ R →
      let N := Subgroup.normalClosure ({f (FreeGroup.mk R)} : Set G)
      IsHyp (G ⧸ N) ∧ ∀ g ∈ N, g ≠ 1 → R.length ≤ 2 * d f 1 g

/-- Torsion-freeness of a single-relator small-cancellation quotient of a torsion-free
Gromov word-hyperbolic group by a primitive relator. -/
def H3 : Prop :=
  let d {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (u v : G) :=
    sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
  let Hyp4 {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (δ : ℕ) :=
    ∀ x y z w : G,
      d f x y + d f z w ≤ max (d f x z + d f y w) (d f x w + d f y z) + 2 * δ
  let TF (G : Type) [Group G] := ∀ g : G, ∀ m : ℕ, m ≠ 0 → g ^ m = 1 → g = 1
  let SymShift {n : ℕ} (R R' : List (Fin n × Bool)) :=
    (∃ p q, R = p ++ q ∧ R' = q ++ p) ∨
    (∃ p q, FreeGroup.invRev R = p ++ q ∧ R' = q ++ p)
  let SC0 {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (ε μ ρ : ℕ)
      (R : List (Fin n × Bool)) :=
    ρ ≤ R.length ∧
    (∀ R' u v, SymShift R R' → R' = u ++ v → d f 1 (f (FreeGroup.mk u)) = u.length) ∧
    (∀ h : G, ∀ k : ℤ, h ^ k = f (FreeGroup.mk R) → k = 1 ∨ k = -1) ∧
    (∀ R₁ R₂ u₁ v₁ u₂ v₂, SymShift R R₁ → SymShift R R₂ →
      R₁ = u₁ ++ v₁ → R₂ = u₂ ++ v₂ →
      ∀ g : G, d f 1 g ≤ ε → d f (f (FreeGroup.mk u₁)) (g * f (FreeGroup.mk u₂)) ≤ ε →
        g * f (FreeGroup.mk R₂) * g⁻¹ ≠ f (FreeGroup.mk R₁) →
        μ * u₁.length ≤ R.length)
  ∀ (G : Type) [Group G] (n : ℕ) (f : FreeGroup (Fin n) →* G) (δ : ℕ),
    Function.Surjective f → TF G → Hyp4 f δ →
    ∃ ε μ ρ : ℕ, ∀ R : List (Fin n × Bool), SC0 f ε μ ρ R →
      TF (G ⧸ Subgroup.normalClosure ({f (FreeGroup.mk R)} : Set G))

/-- Preservation of primitivity of a nontrivial primitive element under a single-relator
small-cancellation quotient whose relator has small overlap with cosets of `⟨a⟩`. -/
def H4 : Prop :=
  let d {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (u v : G) :=
    sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
  let Hyp4 {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (δ : ℕ) :=
    ∀ x y z w : G,
      d f x y + d f z w ≤ max (d f x z + d f y w) (d f x w + d f y z) + 2 * δ
  let TF (G : Type) [Group G] := ∀ g : G, ∀ m : ℕ, m ≠ 0 → g ^ m = 1 → g = 1
  let SymShift {n : ℕ} (R R' : List (Fin n × Bool)) :=
    (∃ p q, R = p ++ q ∧ R' = q ++ p) ∨
    (∃ p q, FreeGroup.invRev R = p ++ q ∧ R' = q ++ p)
  let SC {G : Type} [Group G] {n : ℕ} (f : FreeGroup (Fin n) →* G) (a : G) (ε μ ρ : ℕ)
      (R : List (Fin n × Bool)) :=
    ρ ≤ R.length ∧
    (∀ R' u v, SymShift R R' → R' = u ++ v → d f 1 (f (FreeGroup.mk u)) = u.length) ∧
    (∀ h : G, ∀ k : ℤ, h ^ k = f (FreeGroup.mk R) → k = 1 ∨ k = -1) ∧
    (∀ R₁ R₂ u₁ v₁ u₂ v₂, SymShift R R₁ → SymShift R R₂ →
      R₁ = u₁ ++ v₁ → R₂ = u₂ ++ v₂ →
      ∀ g : G, d f 1 g ≤ ε → d f (f (FreeGroup.mk u₁)) (g * f (FreeGroup.mk u₂)) ≤ ε →
        g * f (FreeGroup.mk R₂) * g⁻¹ ≠ f (FreeGroup.mk R₁) →
        μ * u₁.length ≤ R.length) ∧
    (∀ R₁ u v, SymShift R R₁ → R₁ = u ++ v →
      ∀ g : G, ∀ k : ℤ, d f 1 g ≤ ε → d f (f (FreeGroup.mk u)) (g * a ^ k) ≤ ε →
        μ * u.length ≤ R.length)
  ∀ (G : Type) [Group G] (n : ℕ) (f : FreeGroup (Fin n) →* G) (δ : ℕ) (a : G),
    Function.Surjective f → TF G → Hyp4 f δ →
    a ≠ 1 → (∀ h : G, ∀ k : ℤ, h ^ k = a → k = 1 ∨ k = -1) →
    ∃ ε μ ρ : ℕ, ∀ R : List (Fin n × Bool), SC f a ε μ ρ R →
      ∀ h : G ⧸ Subgroup.normalClosure ({f (FreeGroup.mk R)} : Set G), ∀ k : ℤ,
        h ^ k = QuotientGroup.mk a → k = 1 ∨ k = -1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 G _ a t P htf hhyp hap hS
  obtain ⟨n, f, hf, δ, hδ⟩ := hhyp
  obtain ⟨x, hxP, y, hyP, hx_a, hy_a, hxy_conj, hE⟩ := hS
  have hcomm_ne : x * y * x⁻¹ * y⁻¹ ≠ 1 := comm_ne_one_of_suitable hx_a hE
  let d (u v : G) : ℕ :=
    sInf {k : ℕ | ∃ s : FreeGroup (Fin n), s.toWord.length = k ∧ f s = u⁻¹ * v}
  obtain ⟨ε₂, μ₂, ρ₂, hsc₂⟩ := h2 G n f δ hf htf hδ
  obtain ⟨ε₃, μ₃, ρ₃, hsc₃⟩ := h3 G n f δ hf htf hδ
  have h4_pkg : ∃ ε₄ μ₄ ρ₄ : ℕ, ∀ R : List (Fin n × Bool),
      ρ₄ ≤ R.length →
      (∀ R' u v, ((∃ p q, R = p ++ q ∧ R' = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R' = q ++ p)) →
        R' = u ++ v → d 1 (f (FreeGroup.mk u)) = u.length) →
      (∀ h : G, ∀ k : ℤ, h ^ k = f (FreeGroup.mk R) → k = 1 ∨ k = -1) →
      (∀ R₁ R₂ u₁ v₁ u₂ v₂,
        ((∃ p q, R = p ++ q ∧ R₁ = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R₁ = q ++ p)) →
        ((∃ p q, R = p ++ q ∧ R₂ = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R₂ = q ++ p)) →
        R₁ = u₁ ++ v₁ → R₂ = u₂ ++ v₂ →
        ∀ g : G, d 1 g ≤ ε₄ → d (f (FreeGroup.mk u₁)) (g * f (FreeGroup.mk u₂)) ≤ ε₄ →
          g * f (FreeGroup.mk R₂) * g⁻¹ ≠ f (FreeGroup.mk R₁) →
          μ₄ * u₁.length ≤ R.length) →
      (a ≠ 1 → ∀ R₁ u v,
        ((∃ p q, R = p ++ q ∧ R₁ = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R₁ = q ++ p)) →
        R₁ = u ++ v →
        ∀ g : G, ∀ k : ℤ, d 1 g ≤ ε₄ → d (f (FreeGroup.mk u)) (g * a ^ k) ≤ ε₄ →
          μ₄ * u.length ≤ R.length) →
      a ≠ 1 → ∀ h : G ⧸ Subgroup.normalClosure ({f (FreeGroup.mk R)} : Set G), ∀ k : ℤ,
        h ^ k = QuotientGroup.mk a → k = 1 ∨ k = -1 := by
    by_cases ha : a = 1
    · exact ⟨0, 0, 0, fun _ _ _ _ _ _ hne => absurd ha hne⟩
    · have hap' : ∀ h : G, ∀ k : ℤ, h ^ k = a → k = 1 ∨ k = -1 := by
        rcases hap with rfl | h
        · exact absurd rfl ha
        · exact h
      obtain ⟨ε₄, μ₄, ρ₄, hsc₄⟩ := h4 G n f δ a hf htf hδ ha hap'
      exact ⟨ε₄, μ₄, ρ₄, fun R hρ hgeo hprim hpiece hax _ =>
        hsc₄ R ⟨hρ, hgeo, hprim, hpiece, hax ha⟩⟩
  obtain ⟨ε₄, μ₄, ρ₄, hsc₄⟩ := h4_pkg
  let ε : ℕ := max (max ε₂ ε₃) ε₄
  let μ : ℕ := max (max μ₂ μ₃) μ₄
  let ρ : ℕ := max (max (max ρ₂ ρ₃) ρ₄) (2 * d 1 (x * y * x⁻¹ * y⁻¹) + 1)
  obtain ⟨w, hwP, R, hconj, hR_len, hR_geo, hR_prim, hR_piece, hR_ax⟩ :=
    h1 G n f δ a t P hf htf hδ hap ⟨x, hxP, y, hyP, hx_a, hy_a, hxy_conj, hE⟩ ε μ ρ
  have hmono_piece : ∀ {ε' μ' : ℕ}, ε' ≤ ε → μ' ≤ μ →
      ∀ R₁ R₂ u₁ v₁ u₂ v₂,
        ((∃ p q, R = p ++ q ∧ R₁ = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R₁ = q ++ p)) →
        ((∃ p q, R = p ++ q ∧ R₂ = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R₂ = q ++ p)) →
        R₁ = u₁ ++ v₁ → R₂ = u₂ ++ v₂ →
        ∀ g : G, d 1 g ≤ ε' → d (f (FreeGroup.mk u₁)) (g * f (FreeGroup.mk u₂)) ≤ ε' →
          g * f (FreeGroup.mk R₂) * g⁻¹ ≠ f (FreeGroup.mk R₁) →
          μ' * u₁.length ≤ R.length := by
    intro ε' μ' hε hμ R₁ R₂ u₁ v₁ u₂ v₂ hS₁ hS₂ h₁ h₂ g hg₁ hg₂ hne
    have hbig := hR_piece R₁ R₂ u₁ v₁ u₂ v₂ hS₁ hS₂ h₁ h₂ g (hg₁.trans hε) (hg₂.trans hε) hne
    exact (Nat.mul_le_mul_right u₁.length hμ).trans hbig
  have hmono_ax : ∀ {ε' μ' : ℕ}, ε' ≤ ε → μ' ≤ μ →
      a ≠ 1 → ∀ R₁ u v,
        ((∃ p q, R = p ++ q ∧ R₁ = q ++ p) ∨
          (∃ p q, FreeGroup.invRev R = p ++ q ∧ R₁ = q ++ p)) →
        R₁ = u ++ v →
        ∀ g : G, ∀ k : ℤ, d 1 g ≤ ε' → d (f (FreeGroup.mk u)) (g * a ^ k) ≤ ε' →
          μ' * u.length ≤ R.length := by
    intro ε' μ' hε hμ ha R₁ u v hS₁ h₁ g k hg₁ hg₂
    have hbig := hR_ax ha R₁ u v hS₁ h₁ g k (hg₁.trans hε) (hg₂.trans hε)
    exact (Nat.mul_le_mul_right u.length hμ).trans hbig
  let N : Subgroup G := Subgroup.normalClosure ({f (FreeGroup.mk R)} : Set G)
  have h2_out := hsc₂ R ⟨by omega, hR_geo, hR_prim, hmono_piece (by omega) (by omega)⟩
  have h3_out := hsc₃ R ⟨by omega, hR_geo, hR_prim, hmono_piece (by omega) (by omega)⟩
  have h4_out := hsc₄ R (by omega) hR_geo hR_prim
    (hmono_piece (by omega) (by omega)) (hmono_ax (by omega) (by omega))
  refine ⟨G ⧸ N, inferInstance, QuotientGroup.mk' N, QuotientGroup.mk'_surjective N,
    ?_, h4_out, h3_out, h2_out.1, ?_⟩
  · have hmem : t⁻¹ * w ∈ N := mem_normalClosure_of_isConj hconj
    have heq : (QuotientGroup.mk' N t : G ⧸ N) = QuotientGroup.mk' N w := by
      have h1' : (QuotientGroup.mk' N (t⁻¹ * w) : G ⧸ N) = 1 :=
        (QuotientGroup.eq_one_iff (t⁻¹ * w)).mpr hmem
      rw [map_mul, map_inv, inv_mul_eq_one] at h1'
      exact h1'
    exact ⟨w, hwP, heq.symm⟩
  · refine ⟨QuotientGroup.mk' N x, QuotientGroup.mk' N y, ?_⟩
    intro hcomm
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' N (x * y * x⁻¹ * y⁻¹) : G ⧸ N) = 1
      simp only [map_mul, map_inv]
      rw [hcomm.eq]
      group
    have hle : R.length ≤ 2 * d 1 (x * y * x⁻¹ * y⁻¹) :=
      h2_out.2 (x * y * x⁻¹ * y⁻¹) hmem hcomm_ne
    omega

end OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H2_R1_H2_R1
