import OMAReductions.R_mo_396784_R1_H3_R1
import Mathlib

/-!
Reduction of `mo-396784.R1.H3.R1.H2` (Gitik-Shelah nonexistence of normal, atomless,
countably dense kappa-complete ideals on weakly inaccessible cardinals below the continuum):

- `H1`: Any such `(κ, K)` satisfies the strict inequality `κ < continuum` (via a `κ.succ`-scale
  and countable-density counting) and every regressive function is bounded below `κ` mod `K`.
- `H2`: Any such `(κ, K)` admits a Cantor-space representation `π : κ.ord.ToType → (ℕ → Bool)`
  whose basic cylinders are `K`-positive and dense in `K⁺`, so every subset of `κ` is open mod `K`,
  every nowhere-dense subset of Cantor space has `K`-null preimage, and `π` is injective off a
  `K`-null set.
- `H3`: No `(κ, K, π)` with all of the above properties exists (the core Gitik-Shelah 1989
  contradiction for Cohen ideals).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_396784_R1_H3_R1_H2_R1
open OMA.R_mo_396784_R1_H3_R1

/-- `H1`: Strict inequality `κ < continuum` and mod-`K` boundedness of regressive functions. -/
def H1 : Prop :=
  ∀ (κ : Cardinal.{0}) (K : Set (Set κ.ord.ToType)),
    Cardinal.aleph0 < κ → κ.IsRegular → Order.IsSuccLimit κ →
    κ ≤ Cardinal.continuum →
    Set.univ ∉ K →
    (∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K) →
    (∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) →
    (∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K) →
    (∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K) →
    (∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
      ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K) →
    κ < Cardinal.continuum ∧
    (∀ s : Set κ.ord.ToType, ∀ f : κ.ord.ToType → κ.ord.ToType,
      (∀ x ∈ s, f x < x) → ∃ γ : κ.ord.ToType, {x ∈ s | γ ≤ f x} ∈ K)

/-- `H2`: Cantor-space representation `π` with dense positive cylinders, open-mod-`K`
approximation, nowhere-dense nullity, and injectivity off a `K`-null set. -/
def H2 : Prop :=
  ∀ (κ : Cardinal.{0}) (K : Set (Set κ.ord.ToType)),
    Cardinal.aleph0 < κ → κ.IsRegular → Order.IsSuccLimit κ →
    κ ≤ Cardinal.continuum →
    Set.univ ∉ K →
    (∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K) →
    (∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) →
    (∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K) →
    (∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K) →
    (∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
      ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K) →
    ∃ π : κ.ord.ToType → (ℕ → Bool),
      (∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K) ∧
      (∀ s : Set κ.ord.ToType, s ∉ K →
        ∃ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K) ∧
      (∀ s : Set κ.ord.ToType, ∃ D : Set (List Bool),
        (s \ ⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) ∈ K ∧
        ((⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) \ s) ∈ K) ∧
      (∀ F : Set (ℕ → Bool),
        (∀ l : List Bool, ∃ l' : List Bool, l <+: l' ∧
          ∀ y ∈ F, ∃ i : Fin l'.length, y i.val ≠ l'.get i) →
        π ⁻¹' F ∈ K) ∧
      (∃ N ∈ K, Set.InjOn π Nᶜ)

/-- `H3`: Core Gitik-Shelah nonexistence with strict bound `κ < continuum`, regressive
boundedness, and Cantor representation `π`. -/
def H3 : Prop :=
  ¬ ∃ (κ : Cardinal.{0}) (K : Set (Set κ.ord.ToType)) (π : κ.ord.ToType → (ℕ → Bool)),
    Cardinal.aleph0 < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ ∧
    κ < Cardinal.continuum ∧
    Set.univ ∉ K ∧
    (∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K) ∧
    (∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) ∧
    (∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K) ∧
    (∀ s : Set κ.ord.ToType, ∀ f : κ.ord.ToType → κ.ord.ToType,
      (∀ x ∈ s, f x < x) → ∃ γ : κ.ord.ToType, {x ∈ s | γ ≤ f x} ∈ K) ∧
    (∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K) ∧
    (∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
      ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K) ∧
    (∀ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} ∉ K) ∧
    (∀ s : Set κ.ord.ToType, s ∉ K →
      ∃ l : List Bool, {x | ∀ i : Fin l.length, π x i.val = l.get i} \ s ∈ K) ∧
    (∀ s : Set κ.ord.ToType, ∃ D : Set (List Bool),
      (s \ ⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) ∈ K ∧
      ((⋃ l ∈ D, {x | ∀ i : Fin l.length, π x i.val = l.get i}) \ s) ∈ K) ∧
    (∀ F : Set (ℕ → Bool),
      (∀ l : List Bool, ∃ l' : List Bool, l <+: l' ∧
        ∀ y ∈ F, ∃ i : Fin l'.length, y i.val ≠ l'.get i) →
      π ⁻¹' F ∈ K) ∧
    (∃ N ∈ K, Set.InjOn π Nᶜ)

theorem main : H1 → H2 → H3 → OMA.R_mo_396784_R1_H3_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨κ, K, hgt, hreg, hlim, hle, huniv, hmono, hcomp, hnorm, hatom, hdense⟩
  obtain ⟨hlt, hregbd⟩ := h1 κ K hgt hreg hlim hle huniv hmono hcomp hnorm hatom hdense
  obtain ⟨π, hcyl, hcyldense, hopen, hnwd, hinj⟩ :=
    h2 κ K hgt hreg hlim hle huniv hmono hcomp hnorm hatom hdense
  exact h3 ⟨κ, K, π, hgt, hreg, hlim, hlt, huniv, hmono, hcomp, hnorm, hregbd,
    hatom, hdense, hcyl, hcyldense, hopen, hnwd, hinj⟩

end OMA.R_mo_396784_R1_H3_R1_H2_R1
