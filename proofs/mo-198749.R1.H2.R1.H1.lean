import OMAReductions.R_mo_198749_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_198749_R1_H2_R1.H1`:
Any pretransitive subgroup `G ≤ Equiv.Perm (Fin n)` containing a prime `p`-cycle
with `n / 2 < p` acts preprimitively on `Fin n`.
-/

namespace OMA.P_mo_198749_R1_H2_R1_H1

private lemma zpow_mem_support {n : ℕ} (g : Equiv.Perm (Fin n)) (m : ℤ) {x : Fin n}
    (hx : x ∈ g.support) : (g ^ m) x ∈ g.support := by
  rw [Equiv.Perm.mem_support] at hx ⊢
  intro hfix
  apply hx
  have h1 : g ((g ^ m) x) = (g ^ m) x := hfix
  have h2 : (g ^ m) (g x) = g ((g ^ m) x) := by
    change ((g ^ m) * g) x = (g * (g ^ m)) x
    rw [Commute.zpow_left rfl m]
  rw [← h2] at h1
  exact (g ^ m).injective h1

private abbrev zpowersSupportAction {n : ℕ} (g : Equiv.Perm (Fin n)) :
    MulAction (Subgroup.zpowers g) {x : Fin n // x ∈ g.support} where
  smul k x :=
    ⟨k.1 x.1, by
      rcases k.2 with ⟨m, hm⟩
      rw [← hm]
      exact zpow_mem_support g m x.2⟩
  one_smul x := Subtype.ext rfl
  mul_smul k₁ k₂ x := Subtype.ext rfl

private lemma zpowersSupportAction_isPretransitive {n : ℕ} {g : Equiv.Perm (Fin n)}
    (hgc : g.IsCycle) :
    @MulAction.IsPretransitive (Subgroup.zpowers g) {x : Fin n // x ∈ g.support}
      (zpowersSupportAction g).toSMul := by
  let _ : MulAction (Subgroup.zpowers g) {x : Fin n // x ∈ g.support} := zpowersSupportAction g
  refine ⟨fun x y => ?_⟩
  have hsc : g.SameCycle x.1 y.1 :=
    hgc.sameCycle (Equiv.Perm.mem_support.mp x.2) (Equiv.Perm.mem_support.mp y.2)
  rcases hsc with ⟨m, hm⟩
  refine ⟨⟨g ^ m, ⟨m, rfl⟩⟩, Subtype.ext ?_⟩
  exact hm

end OMA.P_mo_198749_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1.H1 := by
  intro n p hp hhalf G htrans ⟨g, hgG, hgc, hgp⟩
  let _ : MulAction.IsPretransitive G (Fin n) := htrans
  let _ : MulAction (Subgroup.zpowers g) {x : Fin n // x ∈ g.support} :=
    OMA.P_mo_198749_R1_H2_R1_H1.zpowersSupportAction g
  have _ : MulAction.IsPretransitive (Subgroup.zpowers g) {x : Fin n // x ∈ g.support} :=
    OMA.P_mo_198749_R1_H2_R1_H1.zpowersSupportAction_isPretransitive hgc
  have hcard_supp : Nat.card {x : Fin n // x ∈ g.support} = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, hgp]
  have _ : MulAction.IsPreprimitive (Subgroup.zpowers g) {x : Fin n // x ∈ g.support} :=
    MulAction.IsPreprimitive.of_prime_card (by rw [hcard_supp]; exact hp)
  let φ : Subgroup.zpowers g → G := fun k => ⟨k.1, Subgroup.zpowers_le.mpr hgG k.2⟩
  let f : {x : Fin n // x ∈ g.support} →ₑ[φ] Fin n :=
    { toFun := Subtype.val
      map_smul' := fun _ _ => rfl }
  have hrange : Set.range f = (g.support : Set (Fin n)) := by
    ext x
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hncard : (Set.range f).ncard = p := by
    rw [hrange, Set.ncard_coe_finset, hgp]
  have hlt : Nat.card (Fin n) < 2 * (Set.range f).ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hncard]
    omega
  exact MulAction.IsPreprimitive.of_card_lt (f := f) hlt
