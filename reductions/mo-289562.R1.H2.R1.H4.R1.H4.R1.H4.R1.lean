import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1.H4` (further sharpened noncommutative open
core of Goodearl-Warfield Problem 1 for `2 ≤ leftGlobalDim R ≤ n`) into three classical theorem
families and a sharpened noncommutative open core:
1. `H1` (Noncommutative filtered-to-graded Krull descent, McConnell-Robson 6.5.6).
2. `H2` (Finite left-module subring extension Krull descent).
3. `H3` (Auslander-regular rings, Bjork 1989 / Levasseur 1992).
4. `H4` (Sharpened noncommutative open core outside `H2` and `H3`).
-/

namespace OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1

open CategoryTheory CategoryTheory.Abelian
open OMA.S_mo_289562

/-- Noncommutative filtered-to-graded Krull descent (McConnell-Robson 6.5.6). -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] (n : ℕ),
    (∃ (F : ℕ → AddSubgroup R)
        (G : Type) (_ : Ring G)
        (A : ℕ → AddSubgroup G) (_ : GradedRing A)
        (gr : ∀ k : ℕ, F k →+ G),
      Monotone F ∧
      (1 : R) ∈ F 0 ∧
      (∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
      (∀ r : R, ∃ k : ℕ, r ∈ F k) ∧
      (∀ k (x : F k), gr k x ∈ A k) ∧
      (∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g) ∧
      (∀ x : F 0, gr 0 x = 0 → (x : R) = 0) ∧
      (∀ k (x : F (k + 1)), gr (k + 1) x = 0 → (x : R) ∈ F k) ∧
      (∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
        gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y) ∧
      HasKrullDevLe n (Set.univ : Set (Submodule G G))) →
    HasKrullDevLe n (Set.univ : Set (Submodule R R))

/-- Finite left-module subring extension Krull descent. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] (n : ℕ),
    (∃ (C : Subring R),
      Module.Finite C R ∧
      HasKrullDevLe n (Set.univ : Set (Submodule C C))) →
    HasKrullDevLe n (Set.univ : Set (Submodule R R))

/-- Auslander-regular Krull-global dimension inequality (Bjork 1989 / Levasseur 1992). -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    leftGlobalDim R ≤ (n : ℕ∞) →
    (letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
     letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) :=
       hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
     (∀ (M : ModuleCat.{0} R) (_ : Module.Finite R M) (i : ℕ)
         (inst : Module Rᵐᵒᵖ (Ext.{0} M (ModuleCat.of R R) i)),
       (∀ (r : Rᵐᵒᵖ) (x : Ext.{0} M (ModuleCat.of R R) i),
         r • x = Ext.comp x (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight R r.unop))) (add_zero i)) →
       ∀ (N : Submodule Rᵐᵒᵖ (Ext.{0} M (ModuleCat.of R R) i)) (k : ℕ), k < i →
         Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ N) (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) k)) ∧
     (∀ (M : ModuleCat.{0} Rᵐᵒᵖ) (_ : Module.Finite Rᵐᵒᵖ M) (i : ℕ)
         (inst : Module R (Ext.{0} M (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i)),
       (∀ (r : R) (x : Ext.{0} M (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i),
         r • x = Ext.comp x (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op r)))) (add_zero i)) →
       ∀ (N : Submodule R (Ext.{0} M (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i)) (k : ℕ), k < i →
         Subsingleton (Ext.{0} (ModuleCat.of R N) (ModuleCat.of R R) k))) →
    HasKrullDevLe n (Set.univ : Set (Submodule R R))

/-- Sharpened noncommutative open core excluding finite subring extensions. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) → ¬ leftGlobalDim R ≤ (1 : ℕ∞) →
    ¬ (∀ a b : R, a * b = b * a) →
    ¬ (∃ C : Subring R, Module.Finite C R ∧ HasKrullDevLe n (Set.univ : Set (Submodule C C))) →
    ∀ P : Submodule R R, Ideal.IsTwoSided P → P ≠ ⊤ →
      (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ¬ HasKrullDevLe n {I : Submodule R R | P ≤ I} →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

private lemma hasKrullDevLe_mono {L : Type} [PartialOrder L] :
    ∀ (k : ℕ) {S T : Set L}, S ⊆ T → HasKrullDevLe k T → HasKrullDevLe k S
  | 0, _, _, hST, hT => fun a ha hanti => hT a (fun i => hST (ha i)) hanti
  | k + 1, _, _, hST, hT => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hT a (fun i => hST (ha i)) hanti
      refine ⟨N, fun i hi => hasKrullDevLe_mono k ?_ (hN i hi)⟩
      rintro x ⟨hxS, hlo, hhi⟩
      exact ⟨hST hxS, hlo, hhi⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 R _ _ _ n hn hgd hgd1 hcomm _ _ P hP2 hPtop hPprime hkn c hcregL hcregR
  by_cases hfilt :
      ∃ (F : ℕ → AddSubgroup R)
        (G : Type) (_ : Ring G)
        (A : ℕ → AddSubgroup G) (_ : GradedRing A)
        (gr : ∀ k : ℕ, F k →+ G),
        Monotone F ∧
        (1 : R) ∈ F 0 ∧
        (∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
        (∀ r : R, ∃ k : ℕ, r ∈ F k) ∧
        (∀ k (x : F k), gr k x ∈ A k) ∧
        (∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g) ∧
        (∀ x : F 0, gr 0 x = 0 → (x : R) = 0) ∧
        (∀ k (x : F (k + 1)), gr (k + 1) x = 0 → (x : R) ∈ F k) ∧
        (∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
          gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y) ∧
        HasKrullDevLe n (Set.univ : Set (Submodule G G))
  · exact absurd (hasKrullDevLe_mono n (Set.subset_univ _) (h1 R n hfilt)) hkn
  · by_cases hfin :
        ∃ C : Subring R, Module.Finite C R ∧ HasKrullDevLe n (Set.univ : Set (Submodule C C))
    · exact absurd (hasKrullDevLe_mono n (Set.subset_univ _) (h2 R n hfin)) hkn
    · by_cases haus :
          letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
          letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
          (∀ (M : ModuleCat.{0} R) (_ : Module.Finite R M) (i : ℕ)
              (inst : Module Rᵐᵒᵖ (Ext.{0} M (ModuleCat.of R R) i)),
            (∀ (r : Rᵐᵒᵖ) (x : Ext.{0} M (ModuleCat.of R R) i),
              r • x = Ext.comp x (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight R r.unop))) (add_zero i)) →
            ∀ (N : Submodule Rᵐᵒᵖ (Ext.{0} M (ModuleCat.of R R) i)) (k : ℕ), k < i →
              Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ N) (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) k)) ∧
          (∀ (M : ModuleCat.{0} Rᵐᵒᵖ) (_ : Module.Finite Rᵐᵒᵖ M) (i : ℕ)
              (inst : Module R (Ext.{0} M (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i)),
            (∀ (r : R) (x : Ext.{0} M (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i),
              r • x = Ext.comp x (Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulRight Rᵐᵒᵖ (MulOpposite.op r)))) (add_zero i)) →
            ∀ (N : Submodule R (Ext.{0} M (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) i)) (k : ℕ), k < i →
              Subsingleton (Ext.{0} (ModuleCat.of R N) (ModuleCat.of R R) k))
      · exact absurd (hasKrullDevLe_mono n (Set.subset_univ _) (h3 R n hgd haus)) hkn
      · exact h4 R n hn hgd hgd1 hcomm hfin P hP2 hPtop hPprime hkn c hcregL hcregR

end OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1
