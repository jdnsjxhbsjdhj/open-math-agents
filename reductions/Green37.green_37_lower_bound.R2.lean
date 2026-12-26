import FormalConjectures.GreensOpenProblems.«37»
import Mathlib

-- Reduction Green37.green_37_lower_bound.R2 of Ben Green's Open Problem 37 — green 37 lower bound
-- Credit: @AdamOl135
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Ben Green's Open Problem 37: Entropic Arithmetic Kakeya Reduction and Unconditional Bounds

This reduction develops a self-contained discrete Shannon entropy engine (submodularity,
monotonicity, subadditivity, cardinality upper bound, and conditional-independence Copy Lemma)
and proves unconditionally the classical Katz-Tao (1999) bounds strictly beyond exponent `1/2`,
together with Ruzsa's small-doubling lower bound:
1. Base cases and monotonicity (`m_mono`, `m_pos`, `m_two_sq`): `m(N, 1) >= 1` and `N <= m(N, 2)^2`.
2. Katz-Tao (1999) `6/11` theorem (`katz_tao_six_elevenths_ent`, `katz_tao_m_six_elevenths`):
   `6 * H(Y) <= 4 * H(X) + 3 * H(X + Y) + 4 * H(X + 2 * Y)`, hence `N ^ 6 <= m(N, k) ^ 11` for
   all `N >= 1` and `k >= 3` (exponent `6 / 11`).
3. Katz-Tao (1999) `4/7` theorem (`katz_tao_four_sevenths_ent`, `katz_tao_m_four_sevenths`):
   `4 * H(U - V) <= 2 * H(U) + 2 * H(V) + 2 * H(U + V) + H(U + 2 * V)`, hence via `(U, V) =
   (X + 6 * Y, X)` that `N ^ 4 <= m(N, k) ^ 7` for all `N >= 1` and `k >= 7` (exponent `4 / 7`).
4. Ruzsa small-doubling bound (`ruzsa_small_doubling`): `N * |A| <= |A + A| ^ 2` for every
   `k`-AP cover `A` (`k >= 2`).

The remaining open entropic arithmetic Kakeya conjecture splits into two independent steps:
* `H1`: reaching entropic arithmetic Kakeya constant `3 / 2` (exponent `2 / 3`) at some `k >= 1`.
* `H2`: uniform entropic contraction on `(1, 3 / 2]` by some factor `theta in (0, 1)`.
-/

namespace OMA.Green37R2

open Filter Finset Real
open scoped Asymptotics

/- ## Part 1: Discrete Shannon entropy on finite probability spaces -/

private noncomputable def mass {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) (a : α) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), w ω

private noncomputable def ent {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) : ℝ :=
  ∑ a ∈ Finset.univ.image f, Real.negMulLog (mass w f a)

private lemma mass_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (f : Ω → α) (a : α) :
    0 ≤ mass w f a :=
  Finset.sum_nonneg fun ω _ => hw ω

private lemma mass_eq_zero_of_notMem {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) {a : α} (ha : a ∉ Finset.univ.image f) :
    mass w f a = 0 := by
  unfold mass
  have hempty : Finset.univ.filter (fun ω => f ω = a) = ∅ := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h
    exact ha (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, h⟩)
  rw [hempty, Finset.sum_empty]

private lemma sum_mass {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) :
    ∑ a ∈ Finset.univ.image f, mass w f a = ∑ ω, w ω :=
  Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem f (Finset.mem_univ ω)) w

private lemma sum_mass_of_subset {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) {S : Finset α} (hS : Finset.univ.image f ⊆ S) :
    ∑ a ∈ S, mass w f a = ∑ ω, w ω := by
  rw [← sum_mass w f]
  exact (Finset.sum_subset hS fun a _ ha => mass_eq_zero_of_notMem w f ha).symm

private lemma ent_eq_sum_of_subset {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    (w : Ω → ℝ) (f : Ω → α) {S : Finset α} (hS : Finset.univ.image f ⊆ S) :
    ent w f = ∑ a ∈ S, Real.negMulLog (mass w f a) := by
  unfold ent
  exact Finset.sum_subset hS fun a _ ha => by rw [mass_eq_zero_of_notMem w f ha, Real.negMulLog_zero]

private lemma ent_eq_of_eq_iff {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, f ω₁ = f ω₂ ↔ g ω₁ = g ω₂) :
    ent w f = ent w g := by
  unfold ent
  refine Finset.sum_bij
    (fun a ha => g (Finset.mem_image.mp ha).choose)
    (fun a ha => Finset.mem_image_of_mem g (Finset.mem_univ _))
    (fun a₁ ha₁ a₂ ha₂ heq => ?_)
    (fun b hb => ?_)
    (fun a ha => ?_)
  · have h1 := (Finset.mem_image.mp ha₁).choose_spec.2
    have h2 := (Finset.mem_image.mp ha₂).choose_spec.2
    rw [← h1, ← h2]
    exact (h _ _).mpr heq
  · obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨f ω, Finset.mem_image_of_mem f (Finset.mem_univ ω), ?_⟩
    have hspec := (Finset.mem_image.mp (Finset.mem_image_of_mem f (Finset.mem_univ ω))).choose_spec.2
    exact (h _ _).mp hspec
  · congr 1
    let ω₀ := (Finset.mem_image.mp ha).choose
    have hspec : f ω₀ = a := (Finset.mem_image.mp ha).choose_spec.2
    unfold mass
    congr 1
    ext ω
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun h' => (h ω ω₀).mp (h'.trans hspec.symm), fun h' => ((h ω ω₀).mpr h').trans hspec⟩

private lemma ent_comp_injective {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (f : Ω → α) {g : α → β} (hg : Function.Injective g) :
    ent w (fun ω => g (f ω)) = ent w f :=
  ent_eq_of_eq_iff w (fun ω => g (f ω)) f fun _ _ => hg.eq_iff

private lemma ent_const {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {w : Ω → ℝ} (hsum : ∑ ω, w ω = 1) (c : α) :
    ent w (fun _ : Ω => c) = 0 := by
  by_cases hne : (Finset.univ : Finset Ω).Nonempty
  · have : Nonempty Ω := let ⟨ω, _⟩ := hne; ⟨ω⟩
    have himg : Finset.univ.image (fun _ : Ω => c) = {c} := by
      ext x
      simp [eq_comm]
    unfold ent
    rw [himg, Finset.sum_singleton]
    have hmass : mass w (fun _ : Ω => c) c = 1 := by
      unfold mass
      simp [hsum]
    rw [hmass, Real.negMulLog_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    unfold ent
    rw [hne, Finset.image_empty, Finset.sum_empty]

private lemma mass_proj_fst {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (A : Ω → α) (B : Ω → β) (a : α) :
    ∑ b ∈ Finset.univ.image B, mass w (fun ω => (A ω, B ω)) (a, b) = mass w A a := by
  have h1 := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun ω => A ω = a))
    (t := Finset.univ.image B)
    (g := B)
    (fun ω _ => Finset.mem_image_of_mem B (Finset.mem_univ ω))
    w
  rw [show mass w A a = ∑ ω ∈ Finset.univ.filter (fun ω => A ω = a), w ω from rfl, ← h1]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold mass
  congr 1
  ext ω
  simp [Prod.ext_iff]

private lemma mass_proj_snd {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (A : Ω → α) (B : Ω → β) (b : β) :
    ∑ a ∈ Finset.univ.image A, mass w (fun ω => (A ω, B ω)) (a, b) = mass w B b := by
  have h1 := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun ω => B ω = b))
    (t := Finset.univ.image A)
    (g := A)
    (fun ω _ => Finset.mem_image_of_mem A (Finset.mem_univ ω))
    w
  rw [show mass w B b = ∑ ω ∈ Finset.univ.filter (fun ω => B ω = b), w ω from rfl, ← h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold mass
  congr 1
  ext ω
  simp [Prod.ext_iff, and_comm]

private lemma mass_pair_le_fst {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (A : Ω → α) (B : Ω → β) (a : α) (b : β) :
    mass w (fun ω => (A ω, B ω)) (a, b) ≤ mass w A a := by
  unfold mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hω ⊢
  exact hω.1

private lemma mass_pair_le_snd {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (A : Ω → α) (B : Ω → β) (a : α) (b : β) :
    mass w (fun ω => (A ω, B ω)) (a, b) ≤ mass w B b := by
  unfold mass
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hw ω
  intro ω hω
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hω ⊢
  exact hω.2

private lemma ent_mono_pair {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (A : Ω → α) (B : Ω → β) :
    ent w A ≤ ent w (fun ω => (A ω, B ω)) := by
  have hsub : Finset.univ.image (fun ω => (A ω, B ω)) ⊆ Finset.univ.image A ×ˢ Finset.univ.image B := by
    intro p hp
    obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ ω),
      Finset.mem_image_of_mem B (Finset.mem_univ ω)⟩
  rw [ent_eq_sum_of_subset w (fun ω => (A ω, B ω)) hsub, Finset.sum_product]
  unfold ent
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum_a : mass w A a = ∑ b ∈ Finset.univ.image B, mass w (fun ω => (A ω, B ω)) (a, b) :=
    (mass_proj_fst w A B a).symm
  calc Real.negMulLog (mass w A a)
      = -(mass w A a * Real.log (mass w A a)) := by unfold Real.negMulLog; ring
    _ = -((∑ b ∈ Finset.univ.image B, mass w (fun ω => (A ω, B ω)) (a, b)) *
          Real.log (mass w A a)) := by rw [← hsum_a]
    _ = ∑ b ∈ Finset.univ.image B,
          -(mass w (fun ω => (A ω, B ω)) (a, b) * Real.log (mass w A a)) := by
          rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    _ ≤ ∑ b ∈ Finset.univ.image B,
          Real.negMulLog (mass w (fun ω => (A ω, B ω)) (a, b)) := by
          refine Finset.sum_le_sum fun b _ => ?_
          unfold Real.negMulLog
          have hp0 : 0 ≤ mass w (fun ω => (A ω, B ω)) (a, b) := mass_nonneg hw _ _
          rcases hp0.eq_or_lt with hp_eq | hp_pos
          · rw [← hp_eq]; simp
          · have hle : mass w (fun ω => (A ω, B ω)) (a, b) ≤ mass w A a :=
              mass_pair_le_fst hw A B a b
            have hlog : Real.log (mass w (fun ω => (A ω, B ω)) (a, b)) ≤
                Real.log (mass w A a) := Real.log_le_log hp_pos hle
            linarith [mul_le_mul_of_nonneg_left hlog hp_pos.le]

private lemma ent_le_of_imp {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (f : Ω → α) (g : Ω → β)
    (h : ∀ ω₁ ω₂, g ω₁ = g ω₂ → f ω₁ = f ω₂) :
    ent w f ≤ ent w g := by
  calc ent w f ≤ ent w (fun ω => (f ω, g ω)) := ent_mono_pair hw f g
    _ = ent w g := ent_eq_of_eq_iff w (fun ω => (f ω, g ω)) g fun ω₁ ω₂ =>
          ⟨fun hfg => (Prod.mk.inj hfg).2, fun hg => Prod.ext (h ω₁ ω₂ hg) hg⟩

private lemma ent_submod {Ω α β γ : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (_hsum : ∑ ω, w ω = 1)
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) :
    ent w (fun ω => ((A ω, B ω), C ω)) + ent w C ≤
      ent w (fun ω => (A ω, C ω)) + ent w (fun ω => (B ω, C ω)) := by
  set SA := Finset.univ.image A
  set SB := Finset.univ.image B
  set SC := Finset.univ.image C
  let p : α → β → γ → ℝ := fun a b c => mass w (fun ω => ((A ω, B ω), C ω)) ((a, b), c)
  let p1 : α → γ → ℝ := fun a c => mass w (fun ω => (A ω, C ω)) (a, c)
  let p2 : β → γ → ℝ := fun b c => mass w (fun ω => (B ω, C ω)) (b, c)
  let p0 : γ → ℝ := fun c => mass w C c
  have hp_sum_b (a : α) (c : γ) : ∑ b ∈ SB, p a b c = p1 a c := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun ω => (A ω, C ω) = (a, c)))
      (t := SB) (g := B) (fun ω _ => Finset.mem_image_of_mem B (Finset.mem_univ ω)) w
    dsimp only [p1]
    rw [show mass w (fun ω => (A ω, C ω)) (a, c) =
        ∑ ω ∈ Finset.univ.filter (fun ω => (A ω, C ω) = (a, c)), w ω from rfl, ← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp [p, mass]
    congr 1; ext ω; simp [Prod.ext_iff]; tauto
  have hp_sum_a (b : β) (c : γ) : ∑ a ∈ SA, p a b c = p2 b c := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun ω => (B ω, C ω) = (b, c)))
      (t := SA) (g := A) (fun ω _ => Finset.mem_image_of_mem A (Finset.mem_univ ω)) w
    dsimp only [p2]
    rw [show mass w (fun ω => (B ω, C ω)) (b, c) =
        ∑ ω ∈ Finset.univ.filter (fun ω => (B ω, C ω) = (b, c)), w ω from rfl, ← h1]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp [p, mass]
    congr 1; ext ω; simp [Prod.ext_iff]; tauto
  have hp1_sum_a (c : γ) : ∑ a ∈ SA, p1 a c = p0 c := mass_proj_snd w A C c
  have hp2_sum_b (c : γ) : ∑ b ∈ SB, p2 b c = p0 c := mass_proj_snd w B C c
  have hp_sum_ab (c : γ) : ∑ a ∈ SA, ∑ b ∈ SB, p a b c = p0 c := by
    simp_rw [hp_sum_b, hp1_sum_a]
  have hE_abc : ent w (fun ω => ((A ω, B ω), C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, -(p a b c * Real.log (p a b c)) := by
    have hsub : Finset.univ.image (fun ω => ((A ω, B ω), C ω)) ⊆ (SA ×ˢ SB) ×ˢ SC := by
      intro x hx
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_image_of_mem A (Finset.mem_univ ω),
         Finset.mem_image_of_mem B (Finset.mem_univ ω)⟩,
        Finset.mem_image_of_mem C (Finset.mem_univ ω)⟩
    rw [ent_eq_sum_of_subset w _ hsub, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [p]; unfold Real.negMulLog; ring
  have hE_ac : ent w (fun ω => (A ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, -(p a b c * Real.log (p1 a c)) := by
    have hsub : Finset.univ.image (fun ω => (A ω, C ω)) ⊆ SA ×ˢ SC := by
      intro x hx
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ ω),
        Finset.mem_image_of_mem C (Finset.mem_univ ω)⟩
    rw [ent_eq_sum_of_subset w _ hsub, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    have hnm : Real.negMulLog (p1 a c) = -(p1 a c * Real.log (p1 a c)) := by
      unfold Real.negMulLog; ring
    change Real.negMulLog (p1 a c) = _
    rw [hnm, ← hp_sum_b a c, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hE_bc : ent w (fun ω => (B ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, -(p a b c * Real.log (p2 b c)) := by
    have hsub : Finset.univ.image (fun ω => (B ω, C ω)) ⊆ SB ×ˢ SC := by
      intro x hx
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem B (Finset.mem_univ ω),
        Finset.mem_image_of_mem C (Finset.mem_univ ω)⟩
    rw [ent_eq_sum_of_subset w _ hsub, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hnm : Real.negMulLog (p2 b c) = -(p2 b c * Real.log (p2 b c)) := by
      unfold Real.negMulLog; ring
    change Real.negMulLog (p2 b c) = _
    rw [hnm, ← hp_sum_a b c, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hE_c : ent w C =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB, -(p a b c * Real.log (p0 c)) := by
    unfold ent
    refine Finset.sum_congr rfl fun c _ => ?_
    have hnm : Real.negMulLog (p0 c) = -(p0 c * Real.log (p0 c)) := by
      unfold Real.negMulLog; ring
    change Real.negMulLog (p0 c) = _
    rw [hnm, ← hp_sum_ab c, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hdiff : ent w (fun ω => ((A ω, B ω), C ω)) + ent w C -
      ent w (fun ω => (A ω, C ω)) - ent w (fun ω => (B ω, C ω)) =
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
        p a b c * (Real.log (p1 a c) + Real.log (p2 b c) - Real.log (p a b c) - Real.log (p0 c)) := by
    rw [hE_abc, hE_c, hE_ac, hE_bc]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring
  have hbound : ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
      p a b c * (Real.log (p1 a c) + Real.log (p2 b c) - Real.log (p a b c) - Real.log (p0 c)) ≤
      ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
        ((if p0 c = 0 then 0 else p1 a c * p2 b c / p0 c) - p a b c) := by
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    have hp_nn : 0 ≤ p a b c := mass_nonneg hw _ _
    have hp1_nn : 0 ≤ p1 a c := mass_nonneg hw _ _
    have hp2_nn : 0 ≤ p2 b c := mass_nonneg hw _ _
    have hp0_nn : 0 ≤ p0 c := mass_nonneg hw _ _
    rcases hp_nn.eq_or_lt with hp_eq | hp_pos
    · rw [← hp_eq, zero_mul, sub_zero]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg hp1_nn hp2_nn) hp0_nn
    · have hp_le_p1 : p a b c ≤ p1 a c := by
        rw [← hp_sum_b a c]
        exact Finset.single_le_sum (f := fun b' => p a b' c) (fun b' _ => mass_nonneg hw _ _)
          (by assumption)
      have hp_le_p2 : p a b c ≤ p2 b c := by
        rw [← hp_sum_a b c]
        exact Finset.single_le_sum (f := fun a' => p a' b c) (fun a' _ => mass_nonneg hw _ _)
          (by assumption)
      have hp1_pos : 0 < p1 a c := lt_of_lt_of_le hp_pos hp_le_p1
      have hp2_pos : 0 < p2 b c := lt_of_lt_of_le hp_pos hp_le_p2
      have hp0_pos : 0 < p0 c := lt_of_lt_of_le hp1_pos (mass_pair_le_snd hw A C a c)
      rw [if_neg hp0_pos.ne']
      have hlog_eq : Real.log (p1 a c) + Real.log (p2 b c) - Real.log (p a b c) - Real.log (p0 c) =
          Real.log ((p1 a c * p2 b c) / (p a b c * p0 c)) := by
        rw [Real.log_div (mul_ne_zero hp1_pos.ne' hp2_pos.ne') (mul_ne_zero hp_pos.ne' hp0_pos.ne'),
            Real.log_mul hp1_pos.ne' hp2_pos.ne', Real.log_mul hp_pos.ne' hp0_pos.ne']
        ring
      have hratio_pos : 0 < (p1 a c * p2 b c) / (p a b c * p0 c) :=
        div_pos (mul_pos hp1_pos hp2_pos) (mul_pos hp_pos hp0_pos)
      have hle1 := Real.log_le_sub_one_of_pos hratio_pos
      have hmul := mul_le_mul_of_nonneg_left hle1 hp_pos.le
      rw [hlog_eq]
      have halg : p a b c * ((p1 a c * p2 b c) / (p a b c * p0 c) - 1) =
          p1 a c * p2 b c / p0 c - p a b c := by
        field_simp [hp_pos.ne', hp0_pos.ne']
      linarith
  have hrhs_zero : ∑ c ∈ SC, ∑ a ∈ SA, ∑ b ∈ SB,
      ((if p0 c = 0 then 0 else p1 a c * p2 b c / p0 c) - p a b c) = 0 := by
    have hinner (c : γ) :
        ∑ a ∈ SA, ∑ b ∈ SB, ((if p0 c = 0 then 0 else p1 a c * p2 b c / p0 c) - p a b c) = 0 := by
      simp only [Finset.sum_sub_distrib, hp_sum_ab c]
      by_cases h0 : p0 c = 0
      · simp [h0]
      · simp only [if_neg h0]
        have hfact : ∑ a ∈ SA, ∑ b ∈ SB, p1 a c * p2 b c / p0 c =
            (∑ a ∈ SA, p1 a c) * (∑ b ∈ SB, p2 b c) / p0 c := by
          simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
        rw [hfact, hp1_sum_a c, hp2_sum_b c, mul_div_cancel_right₀ _ h0, sub_self]
    exact Finset.sum_eq_zero fun c _ => hinner c
  linarith

private lemma ent_subadd {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (A : Ω → α) (B : Ω → β) :
    ent w (fun ω => (A ω, B ω)) ≤ ent w A + ent w B := by
  have hsm := ent_submod hw hsum A B (fun _ : Ω => ())
  have h0 : ent w (fun _ : Ω => ()) = 0 := ent_const hsum ()
  have h1 : ent w (fun ω => ((A ω, B ω), ())) = ent w (fun ω => (A ω, B ω)) :=
    ent_eq_of_eq_iff w _ _ fun _ _ => by simp
  have h2 : ent w (fun ω => (A ω, ())) = ent w A :=
    ent_eq_of_eq_iff w _ _ fun _ _ => by simp
  have h3 : ent w (fun ω => (B ω, ())) = ent w B :=
    ent_eq_of_eq_iff w _ _ fun _ _ => by simp
  linarith

private lemma ent_le_log_card {Ω α : Type*} [Fintype Ω] [DecidableEq α]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1)
    (f : Ω → α) {S : Finset α} (hS : Finset.univ.image f ⊆ S) (hSne : S.Nonempty) :
    ent w f ≤ Real.log S.card := by
  have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hSne.card_pos
  rw [ent_eq_sum_of_subset w f hS]
  have hsumS : ∑ a ∈ S, mass w f a = 1 := by rw [sum_mass_of_subset w f hS, hsum]
  have hdiff : (∑ a ∈ S, Real.negMulLog (mass w f a)) - Real.log S.card =
      ∑ a ∈ S, mass w f a * (-Real.log (mass w f a) - Real.log S.card) := by
    have h1 : Real.log S.card = ∑ a ∈ S, mass w f a * Real.log S.card := by
      rw [← Finset.sum_mul, hsumS, one_mul]
    conv_lhs => rw [h1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold Real.negMulLog; ring
  have hle : ∑ a ∈ S, mass w f a * (-Real.log (mass w f a) - Real.log S.card) ≤
      ∑ a ∈ S, ((1 : ℝ) / S.card - mass w f a) := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hp0 : 0 ≤ mass w f a := mass_nonneg hw f a
    rcases hp0.eq_or_lt with hp_eq | hp_pos
    · rw [← hp_eq, zero_mul, sub_zero]
      positivity
    · have hlog : -Real.log (mass w f a) - Real.log S.card =
          Real.log (1 / (S.card * mass w f a)) := by
        rw [Real.log_div one_ne_zero (mul_ne_zero hcard_pos.ne' hp_pos.ne'),
            Real.log_one, Real.log_mul hcard_pos.ne' hp_pos.ne']
        ring
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hcard_pos hp_pos))
      have h2 := mul_le_mul_of_nonneg_left h1 hp_pos.le
      rw [hlog]
      have halg : mass w f a * (1 / ((S.card : ℝ) * mass w f a) - 1) =
          1 / (S.card : ℝ) - mass w f a := by
        field_simp [hp_pos.ne', hcard_pos.ne']
      linarith
  have hrhs : ∑ a ∈ S, ((1 : ℝ) / S.card - mass w f a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumS]
    field_simp [hcard_pos.ne']
    ring
  linarith

private lemma ent_uniform_fin (N : ℕ) (hN : 0 < N) :
    ent (fun _ : Fin N => (1 : ℝ) / N) (fun i : Fin N => (i.val + 1 : ℤ)) = Real.log N := by
  have hinj : Function.Injective (fun i : Fin N => (i.val + 1 : ℤ)) := by
    intro i j h
    exact Fin.ext (by exact_mod_cast add_right_cancel h)
  have heq : ent (fun _ : Fin N => (1 : ℝ) / N) (fun i : Fin N => (i.val + 1 : ℤ)) =
      ent (fun _ : Fin N => (1 : ℝ) / N) id := by
    simpa [id] using ent_comp_injective (fun _ : Fin N => (1 : ℝ) / N) (id : Fin N → Fin N) hinj
  rw [heq]
  unfold ent
  have himg : Finset.univ.image (id : Fin N → Fin N) = Finset.univ := by
    ext i; simp
  rw [himg]
  have hmass (i : Fin N) : mass (fun _ : Fin N => (1 : ℝ) / N) id i = (1 : ℝ) / N := by
    unfold mass
    have hf : Finset.univ.filter (fun j : Fin N => id j = i) = {i} := by ext j; simp
    rw [hf, Finset.sum_singleton]
  simp_rw [hmass]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Real.negMulLog
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [one_div, Real.log_inv]
  field_simp [hNpos.ne']

/- ## Part 2: Pushforward and Conditional-Independence Copy Lemma -/

private lemma ent_pushforward {Ω α β : Type*} [Fintype Ω] [DecidableEq α] [DecidableEq β]
    (w : Ω → ℝ) (φ : Ω → α) (g : α → β) :
    ent (fun a : (Finset.univ.image φ) => mass w φ a.1) (fun a : (Finset.univ.image φ) => g a.1) =
      ent w (fun ω => g (φ ω)) := by
  let S := (Finset.univ.image φ)
  have hmass (b : β) :
      mass (fun a : S => mass w φ a.1) (fun a : S => g a.1) b = mass w (fun ω => g (φ ω)) b := by
    unfold mass
    have hbij :
        ∑ a ∈ Finset.univ.filter (fun a : S => g a.1 = b),
          ∑ ω ∈ Finset.univ.filter (fun ω => φ ω = a.1), w ω =
        ∑ a ∈ (Finset.univ.image φ).filter (fun a => g a = b),
          ∑ ω ∈ Finset.univ.filter (fun ω => φ ω = a), w ω := by
      refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨a.2, ha⟩
      · intro a₁ _ a₂ _ h; exact Subtype.ext h
      · intro a ha
        simp only [Finset.mem_filter] at ha
        exact ⟨⟨a, ha.1⟩, by simp [ha.2], rfl⟩
    rw [hbij]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun ω => g (φ ω) = b))
      (t := (Finset.univ.image φ).filter (fun a => g a = b))
      (g := φ)
      (fun ω hω => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact ⟨Finset.mem_image_of_mem φ (Finset.mem_univ ω), hω⟩)
      w
    rw [← hfib]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter] at ha
    congr 1; ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ ha.2, h⟩, fun h => h.2⟩
  have himg : Finset.univ.image (fun a : S => g a.1) = Finset.univ.image (fun ω => g (φ ω)) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨ω, _, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨ω, rfl⟩
    · rintro ⟨ω, rfl⟩
      exact ⟨⟨φ ω, Finset.mem_image_of_mem φ (Finset.mem_univ ω)⟩, rfl⟩
  unfold ent
  rw [himg]
  refine Finset.sum_congr rfl fun b _ => by rw [hmass b]

private abbrev CoupledSpace (Ω : Type*) {γ : Type*} (Z : Ω → γ) :=
  {p : Ω × Ω // Z p.1 = Z p.2}

private noncomputable def coupledWeight {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    (w : Ω → ℝ) (Z : Ω → γ) (p : CoupledSpace Ω Z) : ℝ :=
  w p.1.1 * w p.1.2 / mass w Z (Z p.1.1)

private lemma coupledWeight_nonneg {Ω γ : Type*} [Fintype Ω] [DecidableEq γ]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (Z : Ω → γ) (p : CoupledSpace Ω Z) :
    0 ≤ coupledWeight w Z p :=
  div_nonneg (mul_nonneg (hw p.1.1) (hw p.1.2)) (mass_nonneg hw Z (Z p.1.1))

private lemma sum_coupledWeight_fst {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (Z : Ω → γ) (ω₁ : Ω) :
    ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω₁),
      coupledWeight w Z p = w ω₁ := by
  have hbij :
      ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω₁),
        coupledWeight w Z p =
      ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Z ω₂ = Z ω₁),
        w ω₁ * w ω₂ / mass w Z (Z ω₁) := by
    refine Finset.sum_bij (fun p _ => p.1.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp ▸ p.2.symm
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
    · intro ω₂ hω₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₂
      exact ⟨⟨(ω₁, ω₂), hω₂.symm⟩, by simp, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      unfold coupledWeight
      rw [hp]
  rw [hbij]
  have hfact : ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Z ω₂ = Z ω₁),
      w ω₁ * w ω₂ / mass w Z (Z ω₁) =
      w ω₁ * (mass w Z (Z ω₁)) / mass w Z (Z ω₁) := by
    unfold mass
    rw [Finset.mul_sum, Finset.sum_div]
  rw [hfact]
  by_cases hm : mass w Z (Z ω₁) = 0
  · have hle : w ω₁ ≤ mass w Z (Z ω₁) :=
      Finset.single_le_sum (f := w) (fun ω _ => hw ω)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, rfl⟩)
    have hw0 : w ω₁ = 0 := le_antisymm (hm ▸ hle) (hw ω₁)
    rw [hw0, hm]; simp
  · exact mul_div_cancel_right₀ (w ω₁) hm

private lemma sum_coupledWeight_snd {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (Z : Ω → γ) (ω₂ : Ω) :
    ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.2 = ω₂),
      coupledWeight w Z p = w ω₂ := by
  have hswap :
      ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.2 = ω₂),
        coupledWeight w Z p =
      ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω₂),
        coupledWeight w Z p := by
    refine Finset.sum_bij (fun p _ => ⟨(p.1.2, p.1.1), p.2.symm⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h
      have h1 := congrArg (fun q : CoupledSpace Ω Z => q.1) h
      simp only [Prod.mk.injEq] at h1
      exact Subtype.ext (Prod.ext h1.2 h1.1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨(p.1.2, p.1.1), p.2.symm⟩, by simp [hp], by ext <;> rfl⟩
    · intro p _
      unfold coupledWeight
      simp only [p.2, mul_comm]
  rw [hswap, sum_coupledWeight_fst hw Z ω₂]

private lemma sum_coupledWeight {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (Z : Ω → γ) :
    ∑ p : CoupledSpace Ω Z, coupledWeight w Z p = 1 := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (CoupledSpace Ω Z)))
    (t := (Finset.univ : Finset Ω))
    (g := fun p => p.1.1)
    (fun _ _ => Finset.mem_univ _)
    (coupledWeight w Z)
  rw [← hfib]
  simp_rw [sum_coupledWeight_fst hw Z]
  exact hsum

private lemma ent_coupled_fst {Ω α γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    [DecidableEq γ] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (Z : Ω → γ) (f : Ω → α) :
    ent (coupledWeight w Z) (fun p => f p.1.1) = ent w f := by
  have himg : Finset.univ.image (fun p : CoupledSpace Ω Z => f p.1.1) = Finset.univ.image f := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1.1, hp⟩, fun ⟨ω, hω⟩ => ⟨⟨(ω, ω), rfl⟩, hω⟩⟩
  have hmass (a : α) : mass (coupledWeight w Z) (fun p => f p.1.1) a = mass w f a := by
    unfold mass
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun p : CoupledSpace Ω Z => f p.1.1 = a))
      (t := Finset.univ.filter (fun ω => f ω = a))
      (g := fun p => p.1.1)
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (coupledWeight w Z)
    rw [← hfib]
    refine Finset.sum_congr rfl fun ω hω => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have heq : (Finset.univ.filter (fun p : CoupledSpace Ω Z => f p.1.1 = a)).filter
        (fun p => p.1.1 = ω) = Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hω, h⟩⟩
    rw [heq, sum_coupledWeight_fst hw Z ω]
  unfold ent
  rw [himg]
  refine Finset.sum_congr rfl fun a _ => by rw [hmass a]

private lemma ent_coupled_snd {Ω α γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq α]
    [DecidableEq γ] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (Z : Ω → γ) (f : Ω → α) :
    ent (coupledWeight w Z) (fun p => f p.1.2) = ent w f := by
  have himg : Finset.univ.image (fun p : CoupledSpace Ω Z => f p.1.2) = Finset.univ.image f := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨p, hp⟩ => ⟨p.1.2, hp⟩, fun ⟨ω, hω⟩ => ⟨⟨(ω, ω), rfl⟩, hω⟩⟩
  have hmass (a : α) : mass (coupledWeight w Z) (fun p => f p.1.2) a = mass w f a := by
    unfold mass
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun p : CoupledSpace Ω Z => f p.1.2 = a))
      (t := Finset.univ.filter (fun ω => f ω = a))
      (g := fun p => p.1.2)
      (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (coupledWeight w Z)
    rw [← hfib]
    refine Finset.sum_congr rfl fun ω hω => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    have heq : (Finset.univ.filter (fun p : CoupledSpace Ω Z => f p.1.2 = a)).filter
        (fun p => p.1.2 = ω) = Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.2 = ω) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hω, h⟩⟩
    rw [heq, sum_coupledWeight_snd hw Z ω]
  unfold ent
  rw [himg]
  refine Finset.sum_congr rfl fun a _ => by rw [hmass a]

private lemma ent_id_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (w : Ω → ℝ) :
    ent w id = ∑ ω : Ω, Real.negMulLog (w ω) := by
  unfold ent
  have himg : Finset.univ.image (id : Ω → Ω) = Finset.univ := by ext ω; simp
  rw [himg]
  refine Finset.sum_congr rfl fun ω _ => ?_
  congr 1
  unfold mass
  have hf : Finset.univ.filter (fun ω' : Ω => id ω' = ω) = {ω} := by ext ω'; simp
  rw [hf, Finset.sum_singleton]

private lemma ent_coupled_id {Ω γ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq γ]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (Z : Ω → γ) :
    ent (coupledWeight w Z) (fun p : CoupledSpace Ω Z => p.1) = 2 * ent w id - ent w Z := by
  have hval : ent (coupledWeight w Z) (fun p : CoupledSpace Ω Z => p.1) =
      ent (coupledWeight w Z) id := by
    simpa [id] using ent_comp_injective (coupledWeight w Z)
      (id : CoupledSpace Ω Z → CoupledSpace Ω Z) Subtype.val_injective
  rw [hval, ent_id_eq_sum]
  have hterm (p : CoupledSpace Ω Z) :
      Real.negMulLog (coupledWeight w Z p) =
        (if mass w Z (Z p.1.1) = 0 then 0 else w p.1.2 / mass w Z (Z p.1.1) * Real.negMulLog (w p.1.1)) +
        (if mass w Z (Z p.1.2) = 0 then 0 else w p.1.1 / mass w Z (Z p.1.2) * Real.negMulLog (w p.1.2)) +
        coupledWeight w Z p * Real.log (mass w Z (Z p.1.1)) := by
    have hm_eq : mass w Z (Z p.1.2) = mass w Z (Z p.1.1) := by rw [p.2]
    rw [hm_eq]
    by_cases hm : mass w Z (Z p.1.1) = 0
    · unfold coupledWeight; rw [if_pos hm, if_pos hm, hm]; simp
    · rw [if_neg hm, if_neg hm]
      have hw1_nn : 0 ≤ w p.1.1 := hw p.1.1
      have hw2_nn : 0 ≤ w p.1.2 := hw p.1.2
      rcases hw1_nn.eq_or_lt with h1 | h1
      · unfold coupledWeight; rw [← h1]; simp
      · rcases hw2_nn.eq_or_lt with h2 | h2
        · unfold coupledWeight; rw [← h2]; simp
        · unfold coupledWeight Real.negMulLog
          rw [Real.log_div (mul_ne_zero h1.ne' h2.ne') hm, Real.log_mul h1.ne' h2.ne']
          ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have hS1 : ∑ p : CoupledSpace Ω Z,
      (if mass w Z (Z p.1.1) = 0 then 0 else w p.1.2 / mass w Z (Z p.1.1) * Real.negMulLog (w p.1.1)) =
      ent w id := by
    rw [ent_id_eq_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (CoupledSpace Ω Z)))
      (t := (Finset.univ : Finset Ω))
      (g := fun p => p.1.1) (fun _ _ => Finset.mem_univ _)
      (fun p => if mass w Z (Z p.1.1) = 0 then 0 else w p.1.2 / mass w Z (Z p.1.1) * Real.negMulLog (w p.1.1))
    rw [← hfib]
    refine Finset.sum_congr rfl fun ω₁ _ => ?_
    by_cases hm : mass w Z (Z ω₁) = 0
    · have hle : w ω₁ ≤ mass w Z (Z ω₁) :=
        Finset.single_le_sum (f := w) (fun ω _ => hw ω)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ ω₁, rfl⟩)
      have hw0 : w ω₁ = 0 := le_antisymm (hm ▸ hle) (hw ω₁)
      have hzero : ∀ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω₁),
          (if mass w Z (Z p.1.1) = 0 then 0 else w p.1.2 / mass w Z (Z p.1.1) * Real.negMulLog (w p.1.1)) = 0 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp, if_pos hm]
      rw [Finset.sum_eq_zero hzero, hw0, Real.negMulLog_zero]
    · have hbij :
          ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω₁),
            (if mass w Z (Z p.1.1) = 0 then 0 else w p.1.2 / mass w Z (Z p.1.1) * Real.negMulLog (w p.1.1)) =
          ∑ ω₂ ∈ Finset.univ.filter (fun ω₂ => Z ω₂ = Z ω₁),
            w ω₂ / mass w Z (Z ω₁) * Real.negMulLog (w ω₁) := by
        refine Finset.sum_bij (fun p _ => p.1.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp ▸ p.2.symm
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Subtype.ext (Prod.ext (hp₁.trans hp₂.symm) h)
        · intro ω₂ hω₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω₂
          exact ⟨⟨(ω₁, ω₂), hω₂.symm⟩, by simp, rfl⟩
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rw [hp, if_neg hm]
      rw [hbij, ← Finset.sum_mul, ← Finset.sum_div]
      change mass w Z (Z ω₁) / mass w Z (Z ω₁) * Real.negMulLog (w ω₁) = _
      rw [div_self hm, one_mul]
  have hS2 : ∑ p : CoupledSpace Ω Z,
      (if mass w Z (Z p.1.2) = 0 then 0 else w p.1.1 / mass w Z (Z p.1.2) * Real.negMulLog (w p.1.2)) =
      ent w id := by
    have hswap : ∑ p : CoupledSpace Ω Z,
        (if mass w Z (Z p.1.2) = 0 then 0 else w p.1.1 / mass w Z (Z p.1.2) * Real.negMulLog (w p.1.2)) =
        ∑ p : CoupledSpace Ω Z,
        (if mass w Z (Z p.1.1) = 0 then 0 else w p.1.2 / mass w Z (Z p.1.1) * Real.negMulLog (w p.1.1)) := by
      refine Finset.sum_bij (fun p _ => ⟨(p.1.2, p.1.1), p.2.symm⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ h => by
          have h1 := congrArg (fun q : CoupledSpace Ω Z => q.1) h
          simp only [Prod.mk.injEq] at h1
          exact Subtype.ext (Prod.ext h1.2 h1.1))
        (fun p _ => ⟨⟨(p.1.2, p.1.1), p.2.symm⟩, Finset.mem_univ _, by ext <;> rfl⟩)
        (fun _ _ => rfl)
    rw [hswap, hS1]
  have hS3 : ∑ p : CoupledSpace Ω Z,
      coupledWeight w Z p * Real.log (mass w Z (Z p.1.1)) = -ent w Z := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (CoupledSpace Ω Z)))
      (t := Finset.univ.image Z)
      (g := fun p => Z p.1.1)
      (fun p _ => Finset.mem_image_of_mem Z (Finset.mem_univ p.1.1))
      (fun p => coupledWeight w Z p * Real.log (mass w Z (Z p.1.1)))
    rw [← hfib]
    unfold ent
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hconst : ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => Z p.1.1 = z),
        coupledWeight w Z p * Real.log (mass w Z (Z p.1.1)) =
        (∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => Z p.1.1 = z),
          coupledWeight w Z p) * Real.log (mass w Z z) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
    rw [hconst]
    have hm_eq : ∑ p ∈ Finset.univ.filter (fun p : CoupledSpace Ω Z => Z p.1.1 = z),
        coupledWeight w Z p = mass w Z z := by
      have hfib2 := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun p : CoupledSpace Ω Z => Z p.1.1 = z))
        (t := Finset.univ.filter (fun ω => Z ω = z))
        (g := fun p => p.1.1)
        (fun p hp => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
        (coupledWeight w Z)
      rw [← hfib2]
      unfold mass
      refine Finset.sum_congr rfl fun ω hω => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      have heq : (Finset.univ.filter (fun p : CoupledSpace Ω Z => Z p.1.1 = z)).filter
          (fun p => p.1.1 = ω) = Finset.univ.filter (fun p : CoupledSpace Ω Z => p.1.1 = ω) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hω, h⟩⟩
      rw [heq, sum_coupledWeight_fst hw Z ω]
    rw [hm_eq]
    unfold Real.negMulLog
    ring
  rw [hS1, hS2, hS3]
  ring

/- ## Part 3: Unconditional Katz-Tao (1999) `6/11` and `4/7` Entropy Theorems -/

/-- Katz-Tao (1999) `11/6` sum-difference theorem (3-term progression form):
for every discrete probability distribution on `ℤ × ℤ`,
`6 * H(Y) ≤ 4 * H(X) + 3 * H(X + Y) + 4 * H(X + 2 * Y)`. -/
theorem katz_tao_six_elevenths_ent {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (X Y : Ω → ℤ) :
    6 * ent w Y ≤
      4 * ent w X + 3 * ent w (fun ω => X ω + Y ω) + 4 * ent w (fun ω => X ω + 2 * Y ω) := by
  set Sfin := Finset.univ.image (fun ω => (X ω, Y ω))
  let ws : Sfin → ℝ := fun v => mass w (fun ω => (X ω, Y ω)) v.1
  have hws : ∀ v : Sfin, 0 ≤ ws v := fun v => mass_nonneg hw _ _
  have hws_sum : ∑ v : Sfin, ws v = 1 := by
    have hbij : ∑ v : Sfin, ws v = ∑ v ∈ Sfin, mass w (fun ω => (X ω, Y ω)) v := by
      refine Finset.sum_bij (fun v _ => v.1) (fun v _ => v.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hbij, sum_mass, hsum]
  let Zs : Sfin → ℤ := fun v => v.1.1 + v.1.2
  let wc := coupledWeight ws Zs
  have hwc : ∀ p, 0 ≤ wc p := coupledWeight_nonneg hws Zs
  have hwc_sum : ∑ p, wc p = 1 := sum_coupledWeight hws hws_sum Zs
  -- Coordinate projections on the coupled space `Z₁ = Z₂`:
  let X₁ : CoupledSpace Sfin Zs → ℤ := fun p => p.1.1.1.1
  let Y₁ : CoupledSpace Sfin Zs → ℤ := fun p => p.1.1.1.2
  let X₂ : CoupledSpace Sfin Zs → ℤ := fun p => p.1.2.1.1
  let Y₂ : CoupledSpace Sfin Zs → ℤ := fun p => p.1.2.1.2
  let Z : CoupledSpace Sfin Zs → ℤ := fun p => X₁ p + Y₁ p
  let W₁ : CoupledSpace Sfin Zs → ℤ := fun p => X₁ p + 2 * Y₁ p
  let W₂ : CoupledSpace Sfin Zs → ℤ := fun p => X₂ p + 2 * Y₂ p
  have hZeq (p : CoupledSpace Sfin Zs) : X₁ p + Y₁ p = X₂ p + Y₂ p := p.2
  -- Pushforward marginal identities back to `(Ω, w)`:
  have hX₁ : ent wc X₁ = ent w X :=
    (ent_coupled_fst hws Zs (fun v => v.1.1)).trans (ent_pushforward w (fun ω => (X ω, Y ω)) Prod.fst)
  have hX₂ : ent wc X₂ = ent w X :=
    (ent_coupled_snd hws Zs (fun v => v.1.1)).trans (ent_pushforward w (fun ω => (X ω, Y ω)) Prod.fst)
  have hY₁ : ent wc Y₁ = ent w Y :=
    (ent_coupled_fst hws Zs (fun v => v.1.2)).trans (ent_pushforward w (fun ω => (X ω, Y ω)) Prod.snd)
  have hW₁ : ent wc W₁ = ent w (fun ω => X ω + 2 * Y ω) :=
    (ent_coupled_fst hws Zs (fun v => v.1.1 + 2 * v.1.2)).trans
      (ent_pushforward w (fun ω => (X ω, Y ω)) (fun v => v.1 + 2 * v.2))
  have hW₂ : ent wc W₂ = ent w (fun ω => X ω + 2 * Y ω) :=
    (ent_coupled_snd hws Zs (fun v => v.1.1 + 2 * v.1.2)).trans
      (ent_pushforward w (fun ω => (X ω, Y ω)) (fun v => v.1 + 2 * v.2))
  have hZ : ent ws Zs = ent w (fun ω => X ω + Y ω) :=
    ent_pushforward w (fun ω => (X ω, Y ω)) (fun v => v.1 + v.2)
  have hXY₁ : ent wc (fun p => (Z p, Y₁ p)) = ent ws id := by
    have heq : ent wc (fun p => (Z p, Y₁ p)) = ent wc (fun p => p.1.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, Subtype.ext_iff, Z, X₁, Y₁]
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext (by linarith) h2
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
    rw [heq]
    exact ent_coupled_fst hws Zs id
  have hci : ent wc (fun p => p.1) = 2 * ent ws id - ent ws Zs := ent_coupled_id hws Zs
  -- Step 1: Submodularity on `(Z, Y₁)` and `(Y₁, Y₂)` with intersection `Y₁`
  have h1 : ent wc (fun p => p.1) + ent wc Y₁ ≤
      ent wc (fun p => (Z p, Y₁ p)) + ent wc (fun p => (Y₁ p, Y₂ p)) := by
    have hsm := ent_submod hwc hwc_sum Z Y₂ Y₁
    have heq1 : ent wc (fun p => ((Z p, Y₂ p), Y₁ p)) = ent wc (fun p => p.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hZeq p; have hq := hZeq q
      simp only [Prod.mk.injEq, Z, X₁, Y₁, Y₂]
      constructor
      · rintro ⟨⟨hz, hy2⟩, hy1⟩
        exact Prod.ext (Subtype.ext (Prod.ext (by linarith) hy1))
          (Subtype.ext (Prod.ext (by linarith) hy2))
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp [h1, h2]
    have heq2 : ent wc (fun p => (Y₂ p, Y₁ p)) = ent wc (fun p => (Y₁ p, Y₂ p)) :=
      ent_eq_of_eq_iff wc _ _ fun _ _ => by simp [Prod.mk.injEq, and_comm]
    linarith
  -- Step 2: Submodularity on `(X₁, X₂)` and `(W₁, W₂)` with intersection `Y₁ - Y₂`
  have h2 : ent wc (fun p => p.1) + ent wc (fun p => Y₁ p - Y₂ p) ≤
      ent wc (fun p => (X₁ p, X₂ p)) + ent wc (fun p => (W₁ p, W₂ p)) := by
    have hsm := ent_submod hwc hwc_sum
      (fun p => (X₁ p, X₂ p)) (fun p => (W₁ p, W₂ p)) (fun p => Y₁ p - Y₂ p)
    have hfull : ent wc (fun p => (((X₁ p, X₂ p), (W₁ p, W₂ p)), Y₁ p - Y₂ p)) =
        ent wc (fun p => p.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, X₁, Y₁, X₂, Y₂, W₁, W₂]
      constructor
      · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hw1, hw2⟩⟩, _⟩
        exact Prod.ext (Subtype.ext (Prod.ext hx1 (by linarith)))
          (Subtype.ext (Prod.ext hx2 (by linarith)))
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp [h1, h2]
    have hleft : ent wc (fun p => ((X₁ p, X₂ p), Y₁ p - Y₂ p)) = ent wc (fun p => (X₁ p, X₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hZeq p; have hq := hZeq q
      simp only [Prod.mk.injEq, X₁, Y₁, X₂, Y₂]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨hx1, hx2⟩; exact ⟨⟨hx1, hx2⟩, by linarith⟩
    have hright : ent wc (fun p => ((W₁ p, W₂ p), Y₁ p - Y₂ p)) = ent wc (fun p => (W₁ p, W₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hZeq p; have hq := hZeq q
      simp only [Prod.mk.injEq, X₁, Y₁, X₂, Y₂, W₁, W₂]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨hw1, hw2⟩; exact ⟨⟨hw1, hw2⟩, by linarith⟩
    linarith
  -- Step 3: Submodularity on `(X₁, W₂)` and `(W₁, X₂)` with intersection `Y₁ + Y₂`
  have h3 : ent wc (fun p => p.1) + ent wc (fun p => Y₁ p + Y₂ p) ≤
      ent wc (fun p => (X₁ p, W₂ p)) + ent wc (fun p => (W₁ p, X₂ p)) := by
    have hsm := ent_submod hwc hwc_sum
      (fun p => (X₁ p, W₂ p)) (fun p => (W₁ p, X₂ p)) (fun p => Y₁ p + Y₂ p)
    have hfull : ent wc (fun p => (((X₁ p, W₂ p), (W₁ p, X₂ p)), Y₁ p + Y₂ p)) =
        ent wc (fun p => p.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, X₁, Y₁, X₂, Y₂, W₁, W₂]
      constructor
      · rintro ⟨⟨⟨hx1, hw2⟩, ⟨hw1, hx2⟩⟩, _⟩
        exact Prod.ext (Subtype.ext (Prod.ext hx1 (by linarith)))
          (Subtype.ext (Prod.ext hx2 (by linarith)))
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp [h1, h2]
    have hleft : ent wc (fun p => ((X₁ p, W₂ p), Y₁ p + Y₂ p)) = ent wc (fun p => (X₁ p, W₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hZeq p; have hq := hZeq q
      simp only [Prod.mk.injEq, X₁, Y₁, X₂, Y₂, W₂]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨hx1, hw2⟩; exact ⟨⟨hx1, hw2⟩, by linarith⟩
    have hright : ent wc (fun p => ((W₁ p, X₂ p), Y₁ p + Y₂ p)) = ent wc (fun p => (W₁ p, X₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hZeq p; have hq := hZeq q
      simp only [Prod.mk.injEq, X₁, Y₁, X₂, Y₂, W₁]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨hw1, hx2⟩; exact ⟨⟨hw1, hx2⟩, by linarith⟩
    linarith
  -- Step 4: Subadditivity on `(Y₁ - Y₂, Y₁ + Y₂)` and pairs of marginals
  have h4 : ent wc (fun p => (Y₁ p, Y₂ p)) ≤
      ent wc (fun p => Y₁ p - Y₂ p) + ent wc (fun p => Y₁ p + Y₂ p) := by
    have heq : ent wc (fun p => (Y₁ p, Y₂ p)) = ent wc (fun p => (Y₁ p - Y₂ p, Y₁ p + Y₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    rw [heq]
    exact ent_subadd hwc hwc_sum _ _
  have h5 : ent wc (fun p => (X₁ p, X₂ p)) ≤ ent wc X₁ + ent wc X₂ := ent_subadd hwc hwc_sum _ _
  have h6 : ent wc (fun p => (W₁ p, W₂ p)) ≤ ent wc W₁ + ent wc W₂ := ent_subadd hwc hwc_sum _ _
  have h7 : ent wc (fun p => (X₁ p, W₂ p)) ≤ ent wc X₁ + ent wc W₂ := ent_subadd hwc hwc_sum _ _
  have h8 : ent wc (fun p => (W₁ p, X₂ p)) ≤ ent wc W₁ + ent wc X₂ := ent_subadd hwc hwc_sum _ _
  have hmono : ent wc Y₁ ≤ ent wc (fun p => (Z p, Y₁ p)) :=
    ent_le_of_imp hwc _ _ fun _ _ h => (Prod.mk.inj h).2
  linarith

/-- Katz-Tao (1999) `7/4` sum-difference theorem:
for every discrete probability distribution on `ℤ × ℤ`,
`4 * H(U - V) ≤ 2 * H(U) + 2 * H(V) + 2 * H(U + V) + H(U + 2 * V)`. -/
theorem katz_tao_four_sevenths_ent {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (U V : Ω → ℤ) :
    4 * ent w (fun ω => U ω - V ω) ≤
      2 * ent w U + 2 * ent w V + 2 * ent w (fun ω => U ω + V ω) +
        ent w (fun ω => U ω + 2 * V ω) := by
  set Sfin := Finset.univ.image (fun ω => (U ω, V ω))
  let ws : Sfin → ℝ := fun v => mass w (fun ω => (U ω, V ω)) v.1
  have hws : ∀ v : Sfin, 0 ≤ ws v := fun v => mass_nonneg hw _ _
  have hws_sum : ∑ v : Sfin, ws v = 1 := by
    have hbij : ∑ v : Sfin, ws v = ∑ v ∈ Sfin, mass w (fun ω => (U ω, V ω)) v := by
      refine Finset.sum_bij (fun v _ => v.1) (fun v _ => v.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, hv⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    rw [hbij, sum_mass, hsum]
  let Vs : Sfin → ℤ := fun v => v.1.2
  let wc := coupledWeight ws Vs
  have hwc : ∀ p, 0 ≤ wc p := coupledWeight_nonneg hws Vs
  have hwc_sum : ∑ p, wc p = 1 := sum_coupledWeight hws hws_sum Vs
  -- Coordinate projections on the coupled space `V₁ = V₂`:
  let U₁ : CoupledSpace Sfin Vs → ℤ := fun p => p.1.1.1.1
  let U₂ : CoupledSpace Sfin Vs → ℤ := fun p => p.1.2.1.1
  let Vc : CoupledSpace Sfin Vs → ℤ := fun p => p.1.1.1.2
  let D₁ : CoupledSpace Sfin Vs → ℤ := fun p => U₁ p - Vc p
  let S₁ : CoupledSpace Sfin Vs → ℤ := fun p => U₁ p + Vc p
  let S₂ : CoupledSpace Sfin Vs → ℤ := fun p => U₂ p + Vc p
  let T₂ : CoupledSpace Sfin Vs → ℤ := fun p => U₂ p + 2 * Vc p
  let W : CoupledSpace Sfin Vs → ℤ := fun p => U₁ p - U₂ p - Vc p
  have hVeq (p : CoupledSpace Sfin Vs) : p.1.1.1.2 = p.1.2.1.2 := p.2
  -- Pushforward marginal identities back to `(Ω, w)`:
  have hU₁ : ent wc U₁ = ent w U :=
    (ent_coupled_fst hws Vs (fun v => v.1.1)).trans (ent_pushforward w (fun ω => (U ω, V ω)) Prod.fst)
  have hU₂ : ent wc U₂ = ent w U :=
    (ent_coupled_snd hws Vs (fun v => v.1.1)).trans (ent_pushforward w (fun ω => (U ω, V ω)) Prod.fst)
  have hV : ent ws Vs = ent w V :=
    ent_pushforward w (fun ω => (U ω, V ω)) Prod.snd
  have hD₁ : ent wc D₁ = ent w (fun ω => U ω - V ω) :=
    (ent_coupled_fst hws Vs (fun v => v.1.1 - v.1.2)).trans
      (ent_pushforward w (fun ω => (U ω, V ω)) (fun v => v.1 - v.2))
  have hS₁ : ent wc S₁ = ent w (fun ω => U ω + V ω) :=
    (ent_coupled_fst hws Vs (fun v => v.1.1 + v.1.2)).trans
      (ent_pushforward w (fun ω => (U ω, V ω)) (fun v => v.1 + v.2))
  have hS₂ : ent wc S₂ = ent w (fun ω => U ω + V ω) := by
    have heq : ent wc S₂ = ent wc (fun p => p.1.2.1.1 + p.1.2.1.2) :=
      ent_eq_of_eq_iff wc _ _ fun p q => by
        dsimp only [S₂, U₂, Vc]
        rw [hVeq p, hVeq q]
    rw [heq]
    exact (ent_coupled_snd hws Vs (fun v => v.1.1 + v.1.2)).trans
      (ent_pushforward w (fun ω => (U ω, V ω)) (fun v => v.1 + v.2))
  have hT₂ : ent wc T₂ = ent w (fun ω => U ω + 2 * V ω) := by
    have heq : ent wc T₂ = ent wc (fun p => p.1.2.1.1 + 2 * p.1.2.1.2) :=
      ent_eq_of_eq_iff wc _ _ fun p q => by
        dsimp only [T₂, U₂, Vc]
        rw [hVeq p, hVeq q]
    rw [heq]
    exact (ent_coupled_snd hws Vs (fun v => v.1.1 + 2 * v.1.2)).trans
      (ent_pushforward w (fun ω => (U ω, V ω)) (fun v => v.1 + 2 * v.2))
  have hUV₁ : ent wc (fun p => (Vc p, U₁ p)) = ent ws id := by
    have heq : ent wc (fun p => (Vc p, U₁ p)) = ent wc (fun p => p.1.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, Subtype.ext_iff, Vc, U₁]
      exact ⟨fun ⟨h1, h2⟩ => Prod.ext h2 h1, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩
    rw [heq]
    exact ent_coupled_fst hws Vs id
  have hci : ent wc (fun p => p.1) = 2 * ent ws id - ent ws Vs := ent_coupled_id hws Vs
  -- Step 1: Submodularity on `(Vc, U₁)` and `(D₁, U₂)` with intersection `D₁`
  have h1 : ent wc (fun p => p.1) + ent wc D₁ ≤
      ent wc (fun p => (Vc p, U₁ p)) + ent wc (fun p => (D₁ p, U₂ p)) := by
    have hsm := ent_submod hwc hwc_sum Vc U₂ D₁
    have hfull : ent wc (fun p => ((Vc p, U₂ p), D₁ p)) = ent wc (fun p => p.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hVeq p; have hq := hVeq q
      simp only [Prod.mk.injEq, Vc, U₁, U₂, D₁]
      constructor
      · rintro ⟨⟨hv, hu2⟩, hd1⟩
        exact Prod.ext (Subtype.ext (Prod.ext (by linarith) hv))
          (Subtype.ext (Prod.ext hu2 (by linarith)))
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp [h1, h2]
    have hleft : ent wc (fun p => (Vc p, D₁ p)) = ent wc (fun p => (Vc p, U₁ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, Vc, U₁, D₁]
      exact ⟨fun ⟨hv, hd⟩ => ⟨hv, by linarith⟩, fun ⟨hv, hu⟩ => ⟨hv, by linarith⟩⟩
    have hright : ent wc (fun p => (U₂ p, D₁ p)) = ent wc (fun p => (D₁ p, U₂ p)) :=
      ent_eq_of_eq_iff wc _ _ fun _ _ => by simp [Prod.mk.injEq, and_comm]
    linarith
  -- Step 2: Monotonicity `H(D₁, U₂) ≤ H(V, U₁, U₂)`
  have h2 : ent wc (fun p => (D₁ p, U₂ p)) ≤ ent wc (fun p => p.1) := by
    refine ent_le_of_imp hwc _ _ fun p q hpq => ?_
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [D₁, U₁, U₂, Vc, h1, h2]
  -- Step 3: Subadditivity `H(D₁, U₂) = H(W, U₂) ≤ H(W) + H(U₂)`
  have h3 : ent wc (fun p => (D₁ p, U₂ p)) ≤ ent wc W + ent wc U₂ := by
    have heq : ent wc (fun p => (D₁ p, U₂ p)) = ent wc (fun p => (W p, U₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, D₁, W, U₁, U₂, Vc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩, fun ⟨h1, h2⟩ => ⟨by linarith, h2⟩⟩
    rw [heq]
    exact ent_subadd hwc hwc_sum W U₂
  -- Step 4: Submodularity on `(U₁, S₂)` and `(S₁, T₂)` with intersection `W`
  have h4 : ent wc (fun p => p.1) + ent wc W ≤
      ent wc (fun p => (U₁ p, S₂ p)) + ent wc (fun p => (S₁ p, T₂ p)) := by
    have hsm := ent_submod hwc hwc_sum (fun p => (U₁ p, S₂ p)) (fun p => (S₁ p, T₂ p)) W
    have hfull : ent wc (fun p => (((U₁ p, S₂ p), (S₁ p, T₂ p)), W p)) = ent wc (fun p => p.1) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      have hp := hVeq p; have hq := hVeq q
      simp only [Prod.mk.injEq, U₁, U₂, Vc, S₁, S₂, T₂, W]
      constructor
      · rintro ⟨⟨⟨hu1, hs2⟩, ⟨hs1, _⟩⟩, _⟩
        exact Prod.ext (Subtype.ext (Prod.ext hu1 (by linarith)))
          (Subtype.ext (Prod.ext (by linarith) (by linarith)))
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp [h1, h2]
    have hleft : ent wc (fun p => ((U₁ p, S₂ p), W p)) = ent wc (fun p => (U₁ p, S₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, U₁, U₂, Vc, S₂, W]
      exact ⟨fun ⟨h, _⟩ => h, fun ⟨hu1, hs2⟩ => ⟨⟨hu1, hs2⟩, by linarith⟩⟩
    have hright : ent wc (fun p => ((S₁ p, T₂ p), W p)) = ent wc (fun p => (S₁ p, T₂ p)) := by
      refine ent_eq_of_eq_iff wc _ _ fun p q => ?_
      simp only [Prod.mk.injEq, U₁, U₂, Vc, S₁, T₂, W]
      exact ⟨fun ⟨h, _⟩ => h, fun ⟨hs1, ht2⟩ => ⟨⟨hs1, ht2⟩, by linarith⟩⟩
    linarith
  have h5 : ent wc (fun p => (U₁ p, S₂ p)) ≤ ent wc U₁ + ent wc S₂ := ent_subadd hwc hwc_sum _ _
  have h6 : ent wc (fun p => (S₁ p, T₂ p)) ≤ ent wc S₁ + ent wc T₂ := ent_subadd hwc hwc_sum _ _
  linarith

/-- Katz-Tao (1999) `7/4` theorem in 7-term arithmetic progression form, via the Mobius substitution
`U = X + 6 * Y`, `V = X` (giving `U - V = 6 * Y`, `U + V = 2 * (X + 3 * Y)`, `U + 2 * V = 3 * (X + 2 * Y)`). -/
theorem katz_tao_four_sevenths_ap_ent {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hsum : ∑ ω, w ω = 1) (X Y : Ω → ℤ) :
    4 * ent w Y ≤
      2 * ent w (fun ω => X ω + 6 * Y ω) + 2 * ent w X +
        2 * ent w (fun ω => X ω + 3 * Y ω) + ent w (fun ω => X ω + 2 * Y ω) := by
  have hkt := katz_tao_four_sevenths_ent hw hsum (fun ω => X ω + 6 * Y ω) X
  have hD : ent w (fun ω => (X ω + 6 * Y ω) - X ω) = ent w Y := by
    refine ent_eq_of_eq_iff w _ _ fun ω₁ ω₂ => ?_
    constructor <;> intro h <;> linarith
  have hS : ent w (fun ω => (X ω + 6 * Y ω) + X ω) = ent w (fun ω => X ω + 3 * Y ω) := by
    refine ent_eq_of_eq_iff w _ _ fun ω₁ ω₂ => ?_
    constructor <;> intro h <;> linarith
  have hT : ent w (fun ω => (X ω + 6 * Y ω) + 2 * X ω) = ent w (fun ω => X ω + 2 * Y ω) := by
    refine ent_eq_of_eq_iff w _ _ fun ω₁ ω₂ => ?_
    constructor <;> intro h <;> linarith
  linarith

/- ## Part 4: Bridge to `Green37.m` and Unconditional Lower Bounds -/

theorem cover_exists (N k : ℕ) :
    ∃ A : Finset ℕ, A.card = Green37.m N k ∧ Green37.IsAPCover (A : Set ℕ) N k := by
  have hne : { m | ∃ A : Finset ℕ, A.card = m ∧ Green37.IsAPCover (A : Set ℕ) N k }.Nonempty := by
    refine ⟨_, Finset.range (k * N + 1), rfl, ?_⟩
    intro d hd
    refine ⟨0, ((Finset.range k).image (fun i ↦ i * d) : Set ℕ), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul (Nat.le_of_lt hi) hd.2)
    · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
        Finset.card_image_of_injective _
          (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd.1 h), Finset.card_range]
    · ext x; simp
  exact Nat.sInf_mem hne

theorem m_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : Green37.m N k₁ ≤ Green37.m N k₂ := by
  obtain ⟨A, hcard, hcov⟩ := cover_exists N k₂
  rw [← hcard]
  apply Nat.sInf_le
  refine ⟨A, rfl, fun d hd => ?_⟩
  obtain ⟨a, s, hsA, hs⟩ := hcov d hd
  refine ⟨a, ((Finset.range k₁).image (fun i ↦ a + i * d) : Set ℕ), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi2 : i < k₂ := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
    have hmem : a + i • d ∈ s := by
      rw [hs.eq]
      exact ⟨i, by exact_mod_cast hi2, rfl⟩
    simpa [smul_eq_mul] using hsA hmem
  · rw [ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective _
        (fun i₁ i₂ h => Nat.eq_of_mul_eq_mul_right hd.1 (Nat.add_left_cancel h)),
      Finset.card_range]
  · ext x; simp [smul_eq_mul]

theorem m_pos {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) : 1 ≤ Green37.m N k := by
  obtain ⟨A, hcard, hcov⟩ := cover_exists N k
  obtain ⟨a, s, hsA, hs⟩ := hcov 1 ⟨le_rfl, hN⟩
  have hmem : a + 0 • 1 ∈ s := by
    rw [hs.eq]
    exact ⟨0, by exact_mod_cast (Nat.pos_of_ne_zero (by omega : k ≠ 0)), rfl⟩
  have haA : a ∈ A := by simpa using hsA hmem
  rw [← hcard]
  exact Finset.one_le_card.mpr ⟨a, haA⟩

/-- Bridge from an entropic arithmetic Kakeya bound at `(k, β)` to an exact constant-free lower
bound `(N : ℝ) ^ (1 / β) ≤ Green37.m N k` for all `N ≥ 1`. -/
theorem m_rpow_ge_of_ent_bound {k : ℕ} {β : ℝ} (hk : 0 < k) (hβ : 0 < β)
    (hent : ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
      (X Y : Fin n → ℤ) (M : ℝ),
      (∀ j : Fin k, ent p (fun i => X i + (j.val : ℤ) * Y i) ≤ M) →
      ent p Y ≤ β * M)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (1 / β) ≤ (Green37.m N k : ℝ) := by
  obtain ⟨A, hcard, hcov⟩ := cover_exists N k
  have hApos : 1 ≤ A.card := hcard ▸ m_pos hN hk
  have hAne : A.Nonempty := Finset.card_pos.mp hApos
  have hNpos : 0 < N := hN
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hAreal : (0 : ℝ) < A.card := Nat.cast_pos.mpr hApos
  have hex_a : ∀ i : Fin N, ∃ a : ℕ, ∀ j : Fin k, a + j.val * (i.val + 1) ∈ A := by
    intro i
    obtain ⟨a, s, hsA, hs⟩ := hcov (i.val + 1) ⟨Nat.succ_pos _, i.isLt⟩
    refine ⟨a, fun j => ?_⟩
    have hmem : a + j.val • (i.val + 1) ∈ s := by
      rw [hs.eq]
      exact ⟨j.val, by exact_mod_cast j.isLt, rfl⟩
    simpa [smul_eq_mul] using hsA hmem
  let p : Fin N → ℝ := fun _ => (1 : ℝ) / N
  have hp : ∀ i : Fin N, 0 ≤ p i := fun _ => by dsimp [p]; positivity
  have hpsum : ∑ i : Fin N, p i = 1 := by
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNreal.ne']
  let X : Fin N → ℤ := fun i => ((hex_a i).choose : ℤ)
  let Y : Fin N → ℤ := fun i => (i.val + 1 : ℤ)
  let Aint : Finset ℤ := A.image Nat.cast
  have hAint_card : Aint.card = A.card := Finset.card_image_of_injective A Nat.cast_injective
  have hAint_ne : Aint.Nonempty := hAne.image Nat.cast
  have hproj : ∀ j : Fin k, ent p (fun i => X i + (j.val : ℤ) * Y i) ≤ Real.log (A.card : ℝ) := by
    intro j
    have hsub : Finset.univ.image (fun i : Fin N => X i + (j.val : ℤ) * Y i) ⊆ Aint := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨(hex_a i).choose + j.val * (i.val + 1), (hex_a i).choose_spec j,
        by simp [X, Y]⟩
    have hle := ent_le_log_card hp hpsum (fun i => X i + (j.val : ℤ) * Y i) hsub hAint_ne
    rwa [hAint_card] at hle
  have hbound := hent N p hp hpsum X Y (Real.log (A.card : ℝ)) hproj
  rw [ent_uniform_fin N hNpos] at hbound
  have hlog : Real.log (N : ℝ) * (1 / β) ≤ Real.log (A.card : ℝ) := by
    rw [mul_one_div, div_le_iff₀ hβ]
    linarith
  calc (N : ℝ) ^ (1 / β)
      = Real.exp (Real.log (N : ℝ) * (1 / β)) := Real.rpow_def_of_pos hNreal (1 / β)
    _ ≤ Real.exp (Real.log (A.card : ℝ)) := Real.exp_le_exp.mpr hlog
    _ = (A.card : ℝ) := Real.exp_log hAreal
    _ = (Green37.m N k : ℝ) := by rw [hcard]

/-- Unconditional `k = 2` lower bound: `N ≤ m(N, 2) ^ 2` for all `N ≥ 1`. -/
theorem m_two_ge_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (Green37.m N 2 : ℝ) := by
  refine m_rpow_ge_of_ent_bound (k := 2) (β := 2) (by decide) (by norm_num) ?_ hN
  intro n p hp hpsum X Y M hM
  have h0 := hM ⟨0, by decide⟩
  have h1 := hM ⟨1, by decide⟩
  have hY : ent p Y ≤ ent p (fun i => (X i, X i + Y i)) :=
    ent_le_of_imp hp _ _ fun i j h => by
      have h' := Prod.mk.inj h
      linarith
  have hsub := ent_subadd hp hpsum X (fun i => X i + Y i)
  have h0' : ent p X ≤ M := by simpa using h0
  have h1' : ent p (fun i => X i + Y i) ≤ M := by simpa using h1
  linarith

/-- Unconditional Katz-Tao (1999) `6/11` theorem for `Green37.m`:
for every `N ≥ 1` and `k ≥ 3`, `(N : ℝ) ^ (6 / 11) ≤ Green37.m N k` (equivalently `N ^ 6 ≤ m(N, k) ^ 11`). -/
theorem katz_tao_m_six_elevenths_rpow {N k : ℕ} (hN : 1 ≤ N) (hk : 3 ≤ k) :
    (N : ℝ) ^ ((6 : ℝ) / 11) ≤ (Green37.m N k : ℝ) := by
  have h3 : (N : ℝ) ^ ((1 : ℝ) / ((11 : ℝ) / 6)) ≤ (Green37.m N 3 : ℝ) := by
    refine m_rpow_ge_of_ent_bound (k := 3) (β := 11 / 6) (by decide) (by norm_num) ?_ hN
    intro n p hp hpsum X Y M hM
    have h0 : ent p X ≤ M := by simpa using hM ⟨0, by decide⟩
    have h1 : ent p (fun i => X i + Y i) ≤ M := by simpa using hM ⟨1, by decide⟩
    have h2 : ent p (fun i => X i + 2 * Y i) ≤ M := by simpa using hM ⟨2, by decide⟩
    have hkt := katz_tao_six_elevenths_ent hp hpsum X Y
    linarith
  have hmono : (Green37.m N 3 : ℝ) ≤ (Green37.m N k : ℝ) := Nat.cast_le.mpr (m_mono hk)
  have hexp : (6 : ℝ) / 11 = (1 : ℝ) / ((11 : ℝ) / 6) := by norm_num
  rw [hexp]
  exact h3.trans hmono

theorem katz_tao_m_six_elevenths {N k : ℕ} (hN : 1 ≤ N) (hk : 3 ≤ k) :
    N ^ 6 ≤ Green37.m N k ^ 11 := by
  have hr := katz_tao_m_six_elevenths_rpow hN hk
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hmnn : (0 : ℝ) ≤ (Green37.m N k : ℝ) := Nat.cast_nonneg _
  have hpow : ((N : ℝ) ^ ((6 : ℝ) / 11)) ^ (11 : ℕ) ≤ (Green37.m N k : ℝ) ^ (11 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hNnn _) hr 11
  have hlhs : ((N : ℝ) ^ ((6 : ℝ) / 11)) ^ (11 : ℕ) = (N : ℝ) ^ (6 : ℕ) := by
    rw [← Real.rpow_natCast _ 11, ← Real.rpow_mul hNnn]
    norm_num
  rw [hlhs] at hpow
  exact_mod_cast hpow

/-- Unconditional Katz-Tao (1999) `4/7` theorem for `Green37.m`:
for every `N ≥ 1` and `k ≥ 7`, `(N : ℝ) ^ (4 / 7) ≤ Green37.m N k` (equivalently `N ^ 4 ≤ m(N, k) ^ 7`). -/
theorem katz_tao_m_four_sevenths_rpow {N k : ℕ} (hN : 1 ≤ N) (hk : 7 ≤ k) :
    (N : ℝ) ^ ((4 : ℝ) / 7) ≤ (Green37.m N k : ℝ) := by
  have h7 : (N : ℝ) ^ ((1 : ℝ) / ((7 : ℝ) / 4)) ≤ (Green37.m N 7 : ℝ) := by
    refine m_rpow_ge_of_ent_bound (k := 7) (β := 7 / 4) (by decide) (by norm_num) ?_ hN
    intro n p hp hpsum X Y M hM
    have h0 : ent p X ≤ M := by simpa using hM ⟨0, by decide⟩
    have h2 : ent p (fun i => X i + 2 * Y i) ≤ M := by simpa using hM ⟨2, by decide⟩
    have h3 : ent p (fun i => X i + 3 * Y i) ≤ M := by simpa using hM ⟨3, by decide⟩
    have h6 : ent p (fun i => X i + 6 * Y i) ≤ M := by simpa using hM ⟨6, by decide⟩
    have hkt := katz_tao_four_sevenths_ap_ent hp hpsum X Y
    linarith
  have hmono : (Green37.m N 7 : ℝ) ≤ (Green37.m N k : ℝ) := Nat.cast_le.mpr (m_mono hk)
  have hexp : (4 : ℝ) / 7 = (1 : ℝ) / ((7 : ℝ) / 4) := by norm_num
  rw [hexp]
  exact h7.trans hmono

theorem katz_tao_m_four_sevenths {N k : ℕ} (hN : 1 ≤ N) (hk : 7 ≤ k) :
    N ^ 4 ≤ Green37.m N k ^ 7 := by
  have hr := katz_tao_m_four_sevenths_rpow hN hk
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hpow : ((N : ℝ) ^ ((4 : ℝ) / 7)) ^ (7 : ℕ) ≤ (Green37.m N k : ℝ) ^ (7 : ℕ) :=
    pow_le_pow_left₀ (Real.rpow_nonneg hNnn _) hr 7
  have hlhs : ((N : ℝ) ^ ((4 : ℝ) / 7)) ^ (7 : ℕ) = (N : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul hNnn]
    norm_num
  rw [hlhs] at hpow
  exact_mod_cast hpow

/-- Ruzsa's small-doubling lower bound: for every `k ≥ 2` and every `k`-AP cover `A ⊆ ℕ` of
`{1, …, N}`, `N * A.card ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2`.
In particular, any cover with small doubling `|A + A| ≤ |A| ^ (1 + δ)` satisfies
`|A| ≥ N ^ (1 / (1 + 2 * δ))`. -/
theorem ruzsa_small_doubling {N k : ℕ} (hk : 2 ≤ k) (A : Finset ℕ)
    (hcov : Green37.IsAPCover (A : Set ℕ) N k) :
    N * A.card ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 := by
  let S := (A ×ˢ A).image (fun p => p.1 + p.2)
  have hex : ∀ d ∈ Finset.Icc 1 N, ∃ x ∈ A, x + d ∈ A := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    obtain ⟨a, s, hsA, hs⟩ := hcov d hd
    have h0 : a + 0 • d ∈ s := by rw [hs.eq]; exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
    have h1 : a + 1 • d ∈ s := by rw [hs.eq]; exact ⟨1, by exact_mod_cast (by omega : 1 < k), rfl⟩
    exact ⟨a, by simpa using hsA h0, by simpa using hsA h1⟩
  let xof : ℕ → ℕ := fun d => if h : d ∈ Finset.Icc 1 N then (hex d h).choose else 0
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (p.2 + xof p.1, p.2 + (xof p.1 + p.1))
  have hmaps : ∀ p ∈ Finset.Icc 1 N ×ˢ A, φ p ∈ S ×ˢ S := by
    intro p hp
    obtain ⟨hd, ha⟩ := Finset.mem_product.mp hp
    have hx : xof p.1 ∈ A := by dsimp [xof]; rw [dif_pos hd]; exact (hex p.1 hd).choose_spec.1
    have hxd : xof p.1 + p.1 ∈ A := by dsimp [xof]; rw [dif_pos hd]; exact (hex p.1 hd).choose_spec.2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨(p.2, xof p.1), Finset.mem_product.mpr ⟨ha, hx⟩, rfl⟩,
       Finset.mem_image.mpr ⟨(p.2, xof p.1 + p.1), Finset.mem_product.mpr ⟨ha, hxd⟩, rfl⟩⟩
  have hinj : Set.InjOn φ ↑(Finset.Icc 1 N ×ˢ A) := by
    intro p _ q _ hpq
    simp only [φ, Prod.mk.injEq] at hpq
    have hd : p.1 = q.1 := by omega
    have ha : p.2 = q.2 := by rw [hd] at hpq; omega
    exact Prod.ext hd ha
  have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
  simpa [Finset.card_product, Nat.card_Icc, sq] using hcard

private lemma isBigO_of_rpow_le {k : ℕ} {e : ℝ}
    (hle : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ e ≤ (Green37.m N k : ℝ)) :
    (fun N : ℕ ↦ (N : ℝ) ^ e) =O[atTop] fun N ↦ (Green37.m N k : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) e),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle N hN

end OMA.Green37R2

namespace OMA.R_Green37_green_37_lower_bound_R2

open Filter Finset Real
open scoped Asymptotics

/-- Entropic arithmetic Kakeya threshold `3 / 2` (exponent `2 / 3`):
there exists a progression length `k ≥ 1` such that for every finite discrete probability
distribution `(n, p)` and `X, Y : Fin n → ℤ`, `2 * H(Y) ≤ 3 * max_{0 ≤ j < k} H(X + j * Y)`. -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧
    ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
      (X Y : Fin n → ℤ) (M : ℝ),
      (∀ j : Fin k,
        (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
          (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
      2 * (Finset.univ.image Y).sum
        (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤ 3 * M

/-- Entropic arithmetic Kakeya contraction on `(1, 3 / 2]`:
there exists `θ ∈ (0, 1)` such that any entropic arithmetic Kakeya bound `H(Y) ≤ β * M` with
`1 < β ≤ 3 / 2` at progression length `k ≥ 1` improves to `1 + θ * (β - 1)` at some `k' ≥ 1`. -/
def H2 : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ (k : ℕ) (β : ℝ), 0 < k → 1 < β → β ≤ 3 / 2 →
      (∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
        (X Y : Fin n → ℤ) (M : ℝ),
        (∀ j : Fin k,
          (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
            (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
        (Finset.univ.image Y).sum
          (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤ β * M) →
      ∃ k' : ℕ, 0 < k' ∧
        ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
          (X Y : Fin n → ℤ) (M : ℝ),
          (∀ j : Fin k',
            (Finset.univ.image (fun i => X i + (j.val : ℤ) * Y i)).sum
              (fun z => Real.negMulLog ((Finset.univ.filter (fun i => X i + (j.val : ℤ) * Y i = z)).sum p)) ≤ M) →
          (Finset.univ.image Y).sum
            (fun z => Real.negMulLog ((Finset.univ.filter (fun i => Y i = z)).sum p)) ≤
            (1 + θ * (β - 1)) * M

theorem main : H1 → H2 → type_of% @Green37.green_37_lower_bound := by
  classical
  rintro ⟨K₀, hK₀pos, hK₀bound⟩ ⟨θ, hθ0, hθ1, hstep⟩
  -- Monotonicity of entropic Kakeya in progression length `k`:
  have hent_mono : ∀ {k₁ k₂ : ℕ} {β : ℝ}, k₁ ≤ k₂ →
      (∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
        (X Y : Fin n → ℤ) (M : ℝ),
        (∀ j : Fin k₁, OMA.Green37R2.ent p (fun i => X i + (j.val : ℤ) * Y i) ≤ M) →
        OMA.Green37R2.ent p Y ≤ β * M) →
      (∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
        (X Y : Fin n → ℤ) (M : ℝ),
        (∀ j : Fin k₂, OMA.Green37R2.ent p (fun i => X i + (j.val : ℤ) * Y i) ≤ M) →
        OMA.Green37R2.ent p Y ≤ β * M) := by
    intro k₁ k₂ β hk h1 n p hp hpsum X Y M hM
    exact h1 n p hp hpsum X Y M (fun j => hM (Fin.castLE hk j))
  -- Build strictly increasing progression lengths `K t` achieving `β t = 1 + θ ^ t / 2`:
  let β : ℕ → ℝ := fun t => 1 + θ ^ t / 2
  have hβ_gt : ∀ t, 1 < β t := fun t => by
    dsimp [β]; have : 0 < θ ^ t := pow_pos hθ0 t; linarith
  have hβ_le : ∀ t, β t ≤ 3 / 2 := fun t => by
    dsimp [β]
    have : θ ^ t ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
    linarith
  have hbase : ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
      (X Y : Fin n → ℤ) (M : ℝ),
      (∀ j : Fin K₀, OMA.Green37R2.ent p (fun i => X i + (j.val : ℤ) * Y i) ≤ M) →
      OMA.Green37R2.ent p Y ≤ β 0 * M := by
    intro n p hp hpsum X Y M hM
    have h := hK₀bound n p hp hpsum X Y M hM
    change 2 * OMA.Green37R2.ent p Y ≤ 3 * M at h
    have hβ0 : β 0 = 3 / 2 := by dsimp [β]; norm_num
    rw [hβ0]
    linarith
  -- Construct `(K t, proof)` by `Nat.rec` on the dependent subtype with `β t`:
  let seq : ∀ t : ℕ, {k : ℕ // 0 < k ∧
      ∀ (n : ℕ) (p : Fin n → ℝ) (_ : ∀ i, 0 ≤ p i) (_ : ∑ i, p i = 1)
        (X Y : Fin n → ℤ) (M : ℝ),
        (∀ j : Fin k, OMA.Green37R2.ent p (fun i => X i + (j.val : ℤ) * Y i) ≤ M) →
        OMA.Green37R2.ent p Y ≤ β t * M} :=
    Nat.rec ⟨K₀, hK₀pos, hbase⟩ (fun t prev =>
      let hex := hstep prev.1 (β t) prev.2.1 (hβ_gt t) (hβ_le t) prev.2.2
      let k' := max hex.choose (prev.1 + 1)
      ⟨k', Nat.lt_of_lt_of_le (Nat.succ_pos prev.1) (le_max_right _ _), by
        have hstep_eq : 1 + θ * (β t - 1) = β (t + 1) := by
          dsimp [β]; rw [pow_succ']; ring
        refine hent_mono (le_max_left _ _) fun n p hp hpsum X Y M hM => ?_
        have hb := hex.choose_spec.2 n p hp hpsum X Y M hM
        change OMA.Green37R2.ent p Y ≤ (1 + θ * (β t - 1)) * M at hb
        rwa [hstep_eq] at hb⟩)
  let K : ℕ → ℕ := fun t => (seq t).1
  have hK_strict : ∀ t, K t < K (t + 1) := fun t => by
    change (seq t).1 < max _ ((seq t).1 + 1)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hK_ge : ∀ t, t < K t := by
    intro t
    induction t with
    | zero => exact hK₀pos
    | succ t ih => exact Nat.lt_of_le_of_lt ih (hK_strict t)
  -- Index function `idx k`: largest `t` with `K t ≤ k`, defined for `K 0 ≤ k`.
  let idx : ℕ → ℕ := fun k =>
    if h : ((Finset.range (k + 1)).filter (fun t => K t ≤ k)).Nonempty then
      ((Finset.range (k + 1)).filter (fun t => K t ≤ k)).max' h
    else 0
  have hidx_ne : ∀ k, K 0 ≤ k → ((Finset.range (k + 1)).filter (fun t => K t ≤ k)).Nonempty := by
    intro k hk
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), hk⟩⟩
  have hidx_le : ∀ k, K 0 ≤ k → K (idx k) ≤ k := by
    intro k hk
    have hne := hidx_ne k hk
    dsimp [idx]; rw [dif_pos hne]
    exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hidx_ge : ∀ T k, K T ≤ k → T ≤ idx k := by
    intro T k hTk
    have hK0_le : K 0 ≤ K T := by
      have hmono : Monotone K := monotone_nat_of_le_succ fun t => (hK_strict t).le
      exact hmono (Nat.zero_le T)
    have hne := hidx_ne k (hK0_le.trans hTk)
    dsimp [idx]; rw [dif_pos hne]
    refine Finset.le_max' _ T (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hTk⟩)
    exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hK_ge T) hTk)
  -- Piecewise sequence `c k` using unconditional bounds below `K 0` and iterated entropic bounds above:
  let c : ℕ → ℝ := fun k =>
    if K 0 ≤ k then 1 - 1 / β (idx k)
    else if 7 ≤ k then 3 / 7
    else if 3 ≤ k then 5 / 11
    else if 2 ≤ k then 1 / 2
    else 1
  refine ⟨c, ?_, ?_⟩
  · -- Prove `Tendsto c atTop (nhds 0)` using `θ ^ T → 0`:
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨T, hT⟩ := hpow ε hε
    refine ⟨K T, fun k hk => ?_⟩
    have hK0_le : K 0 ≤ k := by
      have hmono : Monotone K := monotone_nat_of_le_succ fun t => (hK_strict t).le
      exact (hmono (Nat.zero_le T)).trans hk
    have hck : c k = 1 - 1 / β (idx k) := if_pos hK0_le
    rw [hck, Real.dist_eq, sub_zero]
    have hβ_pos : 0 < β (idx k) := lt_trans zero_lt_one (hβ_gt (idx k))
    have hβ_gt1 : 1 < β (idx k) := hβ_gt (idx k)
    have hnn : 0 ≤ 1 - 1 / β (idx k) := by
      have : 1 / β (idx k) ≤ 1 := (div_le_one hβ_pos).mpr hβ_gt1.le
      linarith
    rw [abs_of_nonneg hnn]
    have hle_diff : 1 - 1 / β (idx k) ≤ θ ^ (idx k) := by
      have h1 : 1 - 1 / β (idx k) = (β (idx k) - 1) / β (idx k) := by
        field_simp [hβ_pos.ne']
      rw [h1]
      have h2 : (β (idx k) - 1) / β (idx k) ≤ β (idx k) - 1 := by
        rw [div_le_iff₀ hβ_pos]
        have hpos : 0 < β (idx k) - 1 := by linarith
        nlinarith
      have h3 : β (idx k) - 1 = θ ^ (idx k) / 2 := by dsimp [β]; ring
      have h4 : 0 ≤ θ ^ (idx k) := pow_nonneg hθ0.le _
      linarith
    have hTle : T ≤ idx k := hidx_ge T k hk
    have hpow_le : θ ^ (idx k) ≤ θ ^ T := pow_le_pow_of_le_one hθ0.le hθ1.le hTle
    have hTlt : θ ^ T < ε := by
      have := hT T le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hθ0.le T)] at this
      exact this
    linarith
  · -- Prove `(N : ℝ) ^ (1 - c k) =O[atTop] m(N, k)` for every `k > 0`:
    intro k hk
    apply OMA.Green37R2.isBigO_of_rpow_le
    intro N hN
    by_cases hK0 : K 0 ≤ k
    · have hck : c k = 1 - 1 / β (idx k) := if_pos hK0
      have hexp : 1 - c k = 1 / β (idx k) := by rw [hck]; ring
      rw [hexp]
      have hbound := OMA.Green37R2.m_rpow_ge_of_ent_bound
        (seq (idx k)).2.1 (lt_trans zero_lt_one (hβ_gt (idx k))) (seq (idx k)).2.2 hN
      exact hbound.trans (Nat.cast_le.mpr (OMA.Green37R2.m_mono (hidx_le k hK0)))
    · by_cases h7 : 7 ≤ k
      · have hck : c k = 3 / 7 := by dsimp [c]; rw [if_neg hK0, if_pos h7]
        have hexp : 1 - c k = 4 / 7 := by rw [hck]; norm_num
        rw [hexp]
        exact OMA.Green37R2.katz_tao_m_four_sevenths_rpow hN h7
      · by_cases h3 : 3 ≤ k
        · have hck : c k = 5 / 11 := by dsimp [c]; rw [if_neg hK0, if_neg h7, if_pos h3]
          have hexp : 1 - c k = 6 / 11 := by rw [hck]; norm_num
          rw [hexp]
          exact OMA.Green37R2.katz_tao_m_six_elevenths_rpow hN h3
        · by_cases h2 : 2 ≤ k
          · have hck : c k = 1 / 2 := by
              dsimp [c]; rw [if_neg hK0, if_neg h7, if_neg h3, if_pos h2]
            have hexp : 1 - c k = 1 / 2 := by rw [hck]; norm_num
            rw [hexp]
            exact (OMA.Green37R2.m_two_ge_sqrt hN).trans
              (Nat.cast_le.mpr (OMA.Green37R2.m_mono h2))
          · have hck : c k = 1 := by
              dsimp [c]; rw [if_neg hK0, if_neg h7, if_neg h3, if_neg h2]
            rw [hck, sub_self, Real.rpow_zero]
            exact_mod_cast OMA.Green37R2.m_pos hN hk

end OMA.R_Green37_green_37_lower_bound_R2
