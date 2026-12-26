import OMAReductions.R_mo_396784_R1
import Mathlib

/-!
Reduction of `mo-396784.R1.H3` via Solovay's normal ideal theorem:
- `H1`: Any weakly inaccessible cardinal `κ ≤ continuum` carrying an atomless, countably dense
  `κ`-complete ideal on `κ.out` also carries a normal (Fodor-property), atomless, countably
  dense `κ`-complete ideal on `κ.ord.ToType`.
- `H2`: No weakly inaccessible cardinal `κ ≤ continuum` carries a normal, atomless, countably
  dense `κ`-complete ideal on `κ.ord.ToType` (Gitik-Shelah 1989).
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_396784_R1_H3_R1
open OMA.R_mo_396784_R1

/-- `H1`: Solovay's normal ideal theorem for countably dense `κ`-complete ideals. -/
def H1 : Prop :=
  ∀ (κ : Cardinal.{0}) (J : Set (Set κ.out)),
    Cardinal.aleph0 < κ → κ.IsRegular → Order.IsSuccLimit κ →
    κ ≤ Cardinal.continuum →
    Set.univ ∉ J →
    (∀ s t : Set κ.out, s ⊆ t → t ∈ J → s ∈ J) →
    (∀ (ι : Type), Cardinal.mk ι < κ → ∀ f : ι → Set κ.out, (∀ i, f i ∈ J) → (⋃ i, f i) ∈ J) →
    (∀ s : Set κ.out, s ∉ J → ∃ t ⊆ s, t ∉ J ∧ s \ t ∉ J) →
    (∃ A : ℕ → Set κ.out, (∀ n, A n ∉ J) ∧ ∀ s : Set κ.out, s ∉ J → ∃ n, A n \ s ∈ J) →
    ∃ K : Set (Set κ.ord.ToType),
      Set.univ ∉ K ∧
      (∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K) ∧
      (∀ (ι : Type), Cardinal.mk ι < κ →
        ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) ∧
      (∀ s : Set κ.ord.ToType, s ∉ K →
        ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
          ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K) ∧
      (∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K) ∧
      (∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
        ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K)

/-- `H2`: No weakly inaccessible cardinal `κ ≤ continuum` carries a normal, atomless, countably
dense `κ`-complete ideal on `κ.ord.ToType`. -/
def H2 : Prop :=
  ¬ ∃ (κ : Cardinal.{0}) (K : Set (Set κ.ord.ToType)),
    Cardinal.aleph0 < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ ∧
    κ ≤ Cardinal.continuum ∧
    Set.univ ∉ K ∧
    (∀ s t : Set κ.ord.ToType, s ⊆ t → t ∈ K → s ∈ K) ∧
    (∀ (ι : Type), Cardinal.mk ι < κ →
      ∀ f : ι → Set κ.ord.ToType, (∀ i, f i ∈ K) → (⋃ i, f i) ∈ K) ∧
    (∀ s : Set κ.ord.ToType, s ∉ K →
      ∀ f : κ.ord.ToType → κ.ord.ToType, (∀ x ∈ s, f x < x) →
        ∃ δ : κ.ord.ToType, {x ∈ s | f x = δ} ∉ K) ∧
    (∀ s : Set κ.ord.ToType, s ∉ K → ∃ t ⊆ s, t ∉ K ∧ s \ t ∉ K) ∧
    (∃ B : ℕ → Set κ.ord.ToType, (∀ n, B n ∉ K) ∧
      ∀ s : Set κ.ord.ToType, s ∉ K → ∃ n, B n \ s ∈ K)

theorem main : H1 → H2 → OMA.R_mo_396784_R1.H3 := by
  intro h1 h2
  rintro ⟨κ, J, hgt, hreg, hlim, hle, huniv, hmono, hcomp, hatom, hdense⟩
  obtain ⟨K, hK1, hK2, hK3, hK4, hK5, hK6⟩ :=
    h1 κ J hgt hreg hlim hle huniv hmono hcomp hatom hdense
  exact h2 ⟨κ, K, hgt, hreg, hlim, hle, hK1, hK2, hK3, hK4, hK5, hK6⟩

end OMA.R_mo_396784_R1_H3_R1
