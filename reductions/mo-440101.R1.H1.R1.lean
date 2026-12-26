import OMAReductions.R_mo_440101_R1
import Mathlib


-- Credit: @bigdegenenergy

namespace OMA.R_mo_440101_R1_H1_R1

private theorem exponent_zero_of_le {G : Type} [Group G] {A B : Subgroup G}
    (h : A ≤ B) (ha : Monoid.exponent A = 0) : Monoid.exponent B = 0 := by
  have hd := Monoid.exponent_dvd_of_monoidHom (Subgroup.inclusion h)
    (Subgroup.inclusion_injective h)
  rw [ha] at hd
  exact Nat.zero_dvd.mp hd

-- Look for finite spans with large derived exponent inside the unavoidable elements.
def H1 : Prop :=
  ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ IsPGroup p G ∧
    (∀ H : Subgroup G, H.FG → Finite H) ∧
    let generated (l : List G) := Subgroup.closure {x | x ∈ l}
    ∀ k > 0, ∃ l : List G, (∀ a ∈ l, WellFounded (fun new old : List G =>
      ∃ x, new = x :: old ∧ x ^ Monoid.exponent (generated old) ≠ 1 ∧
        a ∉ generated new)) ∧
      ∃ x : (⁅generated l, generated l⁆ : Subgroup G), x ^ k ≠ 1

def H2 : Prop :=
  ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.FG → Finite H) →
    let generated (l : List G) := Subgroup.closure {x | x ∈ l}
    ∀ (a : G), WellFounded (fun new old : List G =>
      ∃ x, new = x :: old ∧ x ^ Monoid.exponent (generated old) ≠ 1 ∧
        a ∉ generated new) →
    ∀ H : Subgroup G, Monoid.exponent H = 0 → a ∈ H

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mo_440101_R1.H1 := by
  classical
  rintro ⟨p, G, hGroup, hp, hpG, hfinite, hwitness⟩ hforcing
  let generated (l : List G) := Subgroup.closure {x | x ∈ l}
  let K : Subgroup G := sInf {H : Subgroup G | Monoid.exponent H = 0}
  let C : Subgroup G := ⁅K, K⁆
  have hC : Monoid.exponent C = 0 := by
    rw [Monoid.exponent_eq_zero_iff_forall]
    intro k hk
    obtain ⟨l, hwf, x, hx⟩ := hwitness k hk
    have hl : generated l ≤ K := by
      apply (Subgroup.closure_le (K := K)).mpr
      intro a ha
      exact Subgroup.mem_sInf.mpr fun H hH => hforcing G hfinite a (hwf a ha) H hH
    let y : C := Subgroup.inclusion (Subgroup.commutator_mono hl hl) x
    refine ⟨y, ?_⟩
    intro hy
    apply hx
    apply Subtype.ext
    exact congrArg (fun z : C => (z : G)) hy
  have hKC : K ≤ C := sInf_le hC
  have hCK : C ≤ K := Subgroup.commutator_le_self K
  have hperfect : commutator K = ⊤ := by
    apply top_unique
    intro x _
    have hx : x.val ∈ C := hKC x.property
    change x.val ∈ ⁅K, K⁆ at hx
    rw [← Subgroup.map_subtype_commutator] at hx
    obtain ⟨y, hy, heq⟩ := hx
    exact (Subtype.ext heq : y = x) ▸ hy
  apply OMA.R_mo_440101_R1.finite_tower_of_witness
  refine ⟨p, K, inferInstance, hp, hpG.to_subgroup K, ?_, hperfect,
    exponent_zero_of_le hCK hC, ?_⟩
  · intro H hH
    have hFG : (H.map K.subtype).FG := by
      obtain ⟨s, rfl⟩ := hH
      refine ⟨s.image K.subtype, ?_⟩
      rw [Finset.coe_image, MonoidHom.map_closure]
    let := hfinite _ hFG
    exact Finite.of_injective _ (H.equivMapOfInjective K.subtype K.subtype_injective).injective
  · intro H hH hexp
    let e := H.equivMapOfInjective K.subtype K.subtype_injective
    have hd := Monoid.exponent_dvd_of_monoidHom e.toMonoidHom e.injective
    rw [hexp] at hd
    have hmap : Monoid.exponent (H.map K.subtype) = 0 := Nat.zero_dvd.mp hd
    have hle : K ≤ H.map K.subtype := sInf_le hmap
    apply hH (top_unique ?_)
    intro x _
    obtain ⟨y, hy, heq⟩ := hle x.property
    exact (Subtype.ext heq : y = x) ▸ hy

end OMA.R_mo_440101_R1_H1_R1
