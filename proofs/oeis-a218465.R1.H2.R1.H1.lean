-- Credit: @longvvy
import OMAReductions.R_oeis_a218465_R1_H2_R1
import Mathlib

namespace A218465Aux
open Polynomial

lemma frob_card {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [Algebra (ZMod p) K] :
    Nat.card {x : K // x ^ p = x} = p := by
  classical
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hq : (X ^ p - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hp1
  have hdeg : (X ^ p - X : K[X]).natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K hp1
  have hsub : {x : K | x ^ p = x} ⊆ ↑((X ^ p - X : K[X]).roots.toFinset) := by
    intro x hx
    have hx' : x ^ p = x := hx
    simp [hq, hx']
  have hfin : Set.Finite {x : K | x ^ p = x} :=
    (Finset.finite_toSet _).subset hsub
  have : Finite {x : K // x ^ p = x} := hfin.to_subtype
  apply le_antisymm
  · have h1 : Nat.card {x : K // x ^ p = x} = ({x : K | x ^ p = x}).ncard :=
      Nat.card_coe_set_eq _
    rw [h1]
    calc ({x : K | x ^ p = x}).ncard
        ≤ (↑((X ^ p - X : K[X]).roots.toFinset) : Set K).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = ((X ^ p - X : K[X]).roots.toFinset).card := Set.ncard_coe_finset _
      _ ≤ (X ^ p - X : K[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ p - X : K[X]).natDegree := Polynomial.card_roots' _
      _ = p := hdeg
  · let f : ZMod p → {x : K // x ^ p = x} := fun c =>
      ⟨algebraMap (ZMod p) K c, by rw [← map_pow, ZMod.pow_card]⟩
    have hf : Function.Injective f := by
      intro c d h
      exact (algebraMap (ZMod p) K).injective (congrArg Subtype.val h)
    have := Nat.card_le_card_of_injective f hf
    rwa [Nat.card_eq_fintype_card, ZMod.card] at this

theorem h1_main : OMA.R_oeis_a218465_R1_H2_R1.H1 := by
  intro p _ a b ha hb hnd
  have hdvd : ¬ a ∣ b := fun h => hnd (mul_dvd_mul_left a h)
  have hcop : IsCoprime a b := (Irreducible.coprime_iff_not_dvd ha).2 hdvd
  have : Fact (Irreducible a) := ⟨ha⟩
  have : Fact (Irreducible b) := ⟨hb⟩
  have hI : IsCoprime (Ideal.span {a}) (Ideal.span {b}) :=
    (Ideal.isCoprime_span_singleton_iff a b).2 hcop
  have hspan : (Ideal.span {a * b} : Ideal (Polynomial (ZMod p))) =
      Ideal.span {a} ⊓ Ideal.span {b} := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hI, Ideal.span_singleton_mul_span_singleton]
  let e : AdjoinRoot (a * b) ≃+* AdjoinRoot a × AdjoinRoot b :=
    (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfEquivQuotientProd _ _ hI)
  have h1 : {x : AdjoinRoot (a * b) // x ^ p = x} ≃
      {z : AdjoinRoot a × AdjoinRoot b // z.1 ^ p = z.1 ∧ z.2 ^ p = z.2} :=
    e.toEquiv.subtypeEquiv (fun x => by
      constructor
      · intro h
        have : e x ^ p = e x := by rw [← map_pow, h]
        exact ⟨by simpa using congrArg Prod.fst this, by simpa using congrArg Prod.snd this⟩
      · rintro ⟨h1, h2⟩
        apply e.injective
        rw [map_pow]
        exact Prod.ext (by simpa using h1) (by simpa using h2))
  rw [Nat.card_congr (h1.trans (Equiv.subtypeProdEquivProd (p := fun x : AdjoinRoot a => x ^ p = x)
    (q := fun x : AdjoinRoot b => x ^ p = x))), Nat.card_prod]
  rw [frob_card (AdjoinRoot a), frob_card (AdjoinRoot b)]

end A218465Aux

theorem OMA.solution : OMA.R_oeis_a218465_R1_H2_R1.H1 := A218465Aux.h1_main
