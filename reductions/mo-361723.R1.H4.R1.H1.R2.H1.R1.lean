import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction R1 for mo-361723.R1.H4.R1.H1.R2.H1 (simplicial cell trading from a contractible
finite simplicial complex to a 2-stage (n, n+1)-attaching model).

This reduction proves the complete outer cell-trading induction and final model assembly in Lean:
starting from a (1, D)-layered simplicial CW tower with D >= 3 (H1), we eliminate all k-spheres
from the base wedge W(k, r) one by one via cell trading (H2) for each k = 1, ..., D - 2, promote
each empty base layer W(k, 0) = {none} to W(k + 1, r') (H3), and finally unpack the resulting
(n, n + 1)-tower (n = D - 1 >= 2) into the exact 2-stage attaching complex K(n, r1, r2, m, S, f)
via an explicit face-poset isomorphism.

The three hypotheses isolate the three orthogonal stages of Cohen's simplicial cell-trading proof:
- H1: Initial conversion of a contractible finite simplicial complex F to a (1, D)-CW tower (D >= 3).
- H2: Single cell-trading step: trading one k-sphere in W(k, r + 1) for a (k + 2)-cell (k + 2 <= D).
- H3: Base-layer promotion: converting a (k, D)-tower over W(k, 0) = {none} into a (k + 1, D)-tower.
-/

open Finset Sum Function

namespace OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1

open Classical

/-! ### Private helper: face-poset isomorphism from an injective map -/

private lemma facePoset_iso_of_inj {Z Y : Type} [DecidableEq Z] [DecidableEq Y]
    {C : Finset (Finset Z)} {D : Finset (Finset Y)} (φ : Z → Y) (hφ : Function.Injective φ)
    (hmap : ∀ s ∈ C, s.image φ ∈ D) (hsurj : ∀ t ∈ D, ∃ s ∈ C, s.image φ = t) :
    ∃ e : {s : Finset Z // s ∈ C} ≃ {t : Finset Y // t ∈ D},
      ∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1 := by
  have hinj : Function.Injective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    intro a b hab
    apply Subtype.ext
    exact Finset.image_injective hφ (congrArg Subtype.val hab)
  have hsurj' : Function.Surjective (fun a : {s : Finset Z // s ∈ C} =>
      (⟨a.1.image φ, hmap a.1 a.2⟩ : {t : Finset Y // t ∈ D})) := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    exact ⟨⟨s, hs⟩, rfl⟩
  let e := Equiv.ofBijective _ ⟨hinj, hsurj'⟩
  refine ⟨e, fun a b => ?_⟩
  change a.1 ⊆ b.1 ↔ a.1.image φ ⊆ b.1.image φ
  exact (Finset.image_subset_image_iff hφ).symm

/-! ### Hypotheses of the sub-reduction -/

def H1 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∃ D r, 3 ≤ D ∧ Tw 1 D r

def H2 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    ContractibleSpace ↥{x : Fin N → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ F, ∀ u, 0 < x u → u ∈ σ} →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∀ k D r, 1 ≤ k → k + 2 ≤ D → Tw k D (r + 1) → Tw k D r

def H3 : Prop :=
  ∀ (N : ℕ) (F : Finset (Finset (Fin N))),
    (∀ s ∈ F, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ F) →
    let Tw k D r := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
      (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
        s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
      (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
        (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
        let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
        let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
        let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
          (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
            s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
        (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
        (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
          (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
        ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
      ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
        (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
        (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
          σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
        P (X D) → P F
    ∀ k D, 1 ≤ k → k + 2 ≤ D → Tw k D 0 → ∃ r', Tw (k + 1) D r'

/-! ### Main reduction theorem -/

theorem main : H1 → H2 → H3 → OMA.R_mo_361723_R1_H4_R1_H1_R2.H1 := by
  intro h1 h2 h3
  unfold OMA.R_mo_361723_R1_H4_R1_H1_R2.H1
  intro N F hF hcontr
  let Tw k D r : Prop := ∃ (M : ℕ → ℕ) (X : ∀ j, Finset (Finset (Fin (M j)))),
    (∃ e : Fin (M k) ≃ Option (Fin r × Fin (k + 1)), ∀ s, s ∈ X k ↔
      s.image e ∈ univ.filter fun t : Finset _ => t.Nonempty ∧ t.card ≤ k + 1 ∧ ∀ a b, some a ∈ t → some b ∈ t → a.1 = b.1) ∧
    (∀ j, k ≤ j → j < D → ∃ (r' m : ℕ) (S : Fin r' → Finset (Finset (Fin m))) (f : Fin r' → Fin m → Fin (M j))
      (e' : (Fin (M j) ⊕ Fin r' × Option (Fin m)) ≃ Fin (M (j + 1))),
      let O := Option (Fin (j + 1)); let B := {x : O → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}
      let R i := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S i, ∀ u, 0 < x u → u ∈ σ}
      let Ks := univ.filter fun s : Finset (Fin (M j) ⊕ Fin r' × Option (Fin m)) => s.Nonempty ∧
        (s ∈ (X j).image (image inl) ∨ ∃ i, ∃ σ ∈ S i, let g u := inr (i, some u)
          s ⊆ insert (inr (i, none)) (σ.image g) ∨ ∃ t, s ⊆ (σ.filter (· ≤ t)).image g ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
      (∀ i, ∀ σ ∈ S i, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S i) ∧ σ.image (f i) ∈ X j) ∧
      (∃ (ψ : Fin r' → Fin m → O → ℝ) (hΨ : ∀ i, C(↥(R i), ↥B)),
        (∀ i, ∀ σ ∈ S i, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧ (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)) ∧
      ∀ s, s ∈ X (j + 1) ↔ s.image e'.symm ∈ Ks) ∧
    ∀ P : ∀ {Z : Type}, Finset (Finset Z) → Prop,
      (∀ {Z Y : Type} {C : Finset (Finset Z)} {E : Finset (Finset Y)} (e : C ≃ E), (∀ a b, a.1 ⊆ b.1 ↔ (e a).1 ⊆ (e b).1) → P C → P E) →
      (∀ {Z : Type} {C : Finset (Finset Z)} (σ τ), (∀ s ∈ C, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ C) →
        σ ∈ C → τ ∈ C → τ ⊂ σ → σ.card = τ.card + 1 → (∀ ρ ∈ C, τ ⊂ ρ → ρ = σ) → (P C ↔ P ((C.erase σ).erase τ))) →
      P (X D) → P F
  -- Step 1: Obtain initial (1, D)-tower with D >= 3
  obtain ⟨D, r0, hD3, hT0⟩ := h1 N F hF hcontr
  -- Step 2: Eliminate all r base k-spheres by induction on r using H2
  have hclear : ∀ k r : ℕ, 1 ≤ k → k + 2 ≤ D → Tw k D r → Tw k D 0 := by
    intro k r hk hle
    induction r with
    | zero => exact id
    | succ r ih => intro hTr; exact ih (h2 N F hF hcontr k D r hk hle hTr)
  -- Step 3: Climb from k = 1 to k = D - 1 using hclear + H3
  have hclimb : ∀ t : ℕ, t + 1 ≤ D - 1 → ∃ r, Tw (t + 1) D r := by
    intro t
    induction t with
    | zero => intro _; exact ⟨r0, hT0⟩
    | succ t ih =>
      intro hle
      obtain ⟨r, hTr⟩ := ih (by omega)
      have h0 : Tw (t + 1) D 0 := hclear (t + 1) r (by omega) (by omega) hTr
      exact h3 N F hF (t + 1) D (by omega) (by omega) h0
  -- Step 4: Instantiate at n = D - 1 >= 2
  let n := D - 1
  have hn2 : 2 ≤ n := by omega
  have hDn : n + 1 = D := by omega
  obtain ⟨r1, hTn⟩ := hclimb (n - 1) (by omega)
  have hTn' : Tw n (n + 1) r1 := by
    have h1eq : n - 1 + 1 = n := by omega
    rw [h1eq, ← hDn] at hTn
    exact hTn
  -- Step 5: Unpack Tw n (n + 1) r1 into the exact 2-stage attaching model K
  obtain ⟨M, X, ⟨eBase, hBase⟩, hSteps, hEquiv⟩ := hTn'
  obtain ⟨r2, m, S, f, eStep, hSf, ⟨ψ, hΨ, hψ0, hΨeq, hΨbij⟩, hXstep⟩ :=
    hSteps n le_rfl (Nat.lt_succ_self n)
  let V := Option (Fin r1 × Fin (n + 1))
  let W : Finset (Finset V) := univ.filter fun s : Finset V =>
    s.Nonempty ∧ s.card ≤ n + 1 ∧ ∀ a b, some a ∈ s → some b ∈ s → a.1 = b.1
  let f' : Fin r2 → Fin m → V := fun j u => eBase (f j u)
  let K : Finset (Finset (V ⊕ Fin r2 × Option (Fin m))) :=
    univ.filter fun s : Finset (V ⊕ Fin r2 × Option (Fin m)) => s.Nonempty ∧
      (s ∈ W.image (image inl) ∨ ∃ j, ∃ σ ∈ S j, let g u := inr (j, some u)
        s ⊆ insert (inr (j, none)) (σ.image g) ∨
        ∃ k, s ⊆ (σ.filter (· ≤ k)).image g ∪ (σ.filter (k ≤ ·)).image (inl ∘ f' j))
  have hSf' : ∀ j, ∀ σ ∈ S j, σ.Nonempty ∧ (∀ τ ⊆ σ, τ.Nonempty → τ ∈ S j) ∧ σ.image (f' j) ∈ W := by
    intro j σ hσ
    have h1 := hSf j σ hσ
    refine ⟨h1.1, h1.2.1, ?_⟩
    have himg : σ.image (f' j) = (σ.image (f j)).image eBase := by rw [Finset.image_image]; rfl
    rw [himg]
    exact (hBase (σ.image (f j))).mp h1.2.2
  -- Build explicit face-poset isomorphism between K and X (n + 1)
  let φ : V ⊕ Fin r2 × Option (Fin m) → Fin (M (n + 1)) :=
    fun x => eStep (Sum.map eBase.symm id x)
  have hφ_inj : Function.Injective φ :=
    eStep.injective.comp (Sum.map_injective.mpr ⟨eBase.symm.injective, Function.injective_id⟩)
  have hmap_K : ∀ s ∈ K, s.image φ ∈ X (n + 1) := by
    intro s hs
    rw [hXstep]
    have hs' := (Finset.mem_filter.mp hs).2
    have himg_eq : (s.image φ).image eStep.symm = s.image (Sum.map eBase.symm id) := by
      rw [Finset.image_image]
      refine Finset.image_congr fun x _ => by simp [φ]
    rw [himg_eq]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs'.1.image _, ?_⟩
    rcases hs'.2 with hWin | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
    · left
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hWin
      have hwXn : w.image eBase.symm ∈ X n := by
        rw [hBase]
        have : (w.image eBase.symm).image eBase = w := by rw [Finset.image_image]; simp
        rw [this]; exact hwW
      refine Finset.mem_image.mpr ⟨w.image eBase.symm, hwXn, ?_⟩
      rw [Finset.image_image, Finset.image_image]; rfl
    · right
      refine ⟨j, σ, hσ, Or.inl ?_⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp (hcone hx) with rfl | hx2
      · exact Finset.mem_insert_self _ _
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx2
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
    · right
      refine ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp (hcyl hx) with h1 | h2
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h1
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp h2
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, ?_⟩)
        simp [f']
  have hsurj_K : ∀ t ∈ X (n + 1), ∃ s ∈ K, s.image φ = t := by
    intro t ht
    rw [hXstep] at ht
    have ht' := (Finset.mem_filter.mp ht).2
    let ψinv : Fin (M (n + 1)) → V ⊕ Fin r2 × Option (Fin m) :=
      fun y => Sum.map eBase id (eStep.symm y)
    have hne_t : t.Nonempty := by
      obtain ⟨x, hx⟩ := ht'.1; obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hx; exact ⟨y, hy⟩
    refine ⟨t.image ψinv, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_t.image ψinv, ?_⟩
      rcases ht'.2 with hXin | ⟨j, σ, hσ, hcone | ⟨k, hcyl⟩⟩
      · left
        obtain ⟨w, hwXn, hwimg⟩ := Finset.mem_image.mp hXin
        refine Finset.mem_image.mpr ⟨w.image eBase, (hBase w).mp hwXn, ?_⟩
        have hstep1 : t.image ψinv = (t.image eStep.symm).image (Sum.map eBase id) := by
          rw [Finset.image_image]; rfl
        rw [hstep1, ← hwimg, Finset.image_image, Finset.image_image]; rfl
      · right
        refine ⟨j, σ, hσ, Or.inl ?_⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_insert.mp (hcone (Finset.mem_image_of_mem eStep.symm hy)) with h1 | h2
        · simp [ψinv, h1]
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          simp only [ψinv, ← hu_eq, Sum.map_inr, id_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu)
      · right
        refine ⟨j, σ, hσ, Or.inr ⟨k, ?_⟩⟩
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        rcases Finset.mem_union.mp (hcyl (Finset.mem_image_of_mem eStep.symm hy)) with h1 | h2
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h1
          simp only [ψinv, ← hu_eq, Sum.map_inr, id_eq]
          exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
        · obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp h2
          simp only [ψinv, ← hu_eq, Function.comp_apply, Sum.map_inl]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    · rw [Finset.image_image]
      have hid : φ ∘ ψinv = id := by
        funext y; simp [φ, ψinv, Sum.map_map]
      simp [hid]
  obtain ⟨eK, heK⟩ := facePoset_iso_of_inj φ hφ_inj hmap_K hsurj_K
  refine ⟨n, r1, r2, m, S, f', hn2, hSf', ⟨ψ, hΨ, hψ0, hΨeq, hΨbij⟩, ?_⟩
  intro P hiso hcol hPK
  exact hEquiv P hiso hcol (hiso eK heK hPK)

end OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1
