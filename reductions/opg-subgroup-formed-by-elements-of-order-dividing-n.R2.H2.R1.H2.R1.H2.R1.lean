import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1
import Mathlib

/-!
# Fixed subgroups of outer automorphisms

For an automorphism of order dividing r and b coprime to r, each b-root
in the fixed subgroup gives one twisted root per coset. A collision
forces the difference of the two representatives to be fixed, by
iterating the intertwining relation r times and recovering the original
elements from their r-th powers.
-/

namespace OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1_H2_R1

open OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1
open Subgroup
variable {S : Type} [Group S]

private lemma recover {x y : S} {r b : ℕ} (cop : r.Coprime b)
    (hx : x ^ b = 1) (hy : y ^ b = 1) (he : x ^ r = y ^ r) : x = y := by
  have eq : (1 : ℤ) = r * Nat.gcdA r b + b * Nat.gcdB r b := by
    simpa only [cop.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab r b
  calc
    x = x ^ (1 : ℤ) := by rw [zpow_one]
    _ = y ^ (1 : ℤ) := by
      rw [eq, zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_mul, zpow_mul]
      simp only [zpow_natCast, he, hx, hy]
    _ = y := by rw [zpow_one]

private lemma collision (e : MulAut S) (x y d : S) {r b : ℕ}
    (cop : r.Coprime b) (er : e ^ r = 1) (ex : e x = x) (ey : e y = y)
    (hx : x ^ b = 1) (hy : y ^ b = 1) (rel : d * x = y * e d) :
    d ∈ e.toMonoidHom.eqLocus (MonoidHom.id S) := by
  have it (n : ℕ) : d * x ^ n = y ^ n * (e ^ n) d := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' x, pow_succ' y, pow_succ' e, ← mul_assoc, rel, mul_assoc,
        mul_assoc, MulAut.mul_apply]
      have step := congrArg e ih
      simp only [map_mul, map_pow, ex, ey] at step
      rw [step]
  have hr := it r
  rw [er, MulAut.one_apply] at hr
  have eq : MulAut.conj d x = y := by
    apply recover cop _ hy
    · rw [← map_pow, MulAut.conj_apply, hr, mul_inv_cancel_right]
    · rw [← map_pow, hx, map_one]
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at eq
  exact mul_left_cancel (rel.symm.trans eq)

private lemma move_conj (e : MulAut S) (g : S) :
    e * MulAut.conj g = MulAut.conj (e g) * e := by
  ext x
  simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]

private lemma twist (e : MulAut S) (g x : S) {r b : ℕ} (er : e^r = 1)
    (ex : e x = x) (hx : x^b = 1) :
    (MulAut.conj (g*x*(e g)⁻¹) * e)^(r*b) = 1 := by
  have comm : Commute e (MulAut.conj x) := by
    change e * MulAut.conj x = MulAut.conj x * e
    rw [move_conj, ex]
  have form : MulAut.conj (g*x*(e g)⁻¹) * e =
      MulAut.conj (MulAut.conj g) (MulAut.conj x * e) := by
    rw [MulAut.conj_apply, map_mul, map_mul, ← map_inv, mul_assoc, mul_assoc,
      mul_assoc, ← move_conj e g⁻¹, map_inv, mul_assoc]
  rw [form, ← map_pow, comm.symm.mul_pow, ← map_pow, pow_mul e, er, one_pow,
    pow_mul', hx, one_pow, map_one, one_mul, map_one]

/-- Distinct fixed-subgroup cosets give disjoint families of twisted roots. -/
theorem packing [Finite S] (e : MulAut S) {r b : ℕ}
    (cop : r.Coprime b) (er : e^r = 1) :
    (e.toMonoidHom.eqLocus (MonoidHom.id S)).index * {x : e.toMonoidHom.eqLocus (MonoidHom.id S) | x^b = 1}.ncard ≤
      {a : S | (MulAut.conj a * e)^(r*b) = 1}.ncard := by
  let X := {x : e.toMonoidHom.eqLocus (MonoidHom.id S) | x^b = 1}
  let Y := {a : S | (MulAut.conj a * e)^(r*b) = 1}
  have root (x : X) : x.val.val^b = 1 :=
    congrArg Subtype.val (show x.val^b = 1 from x.property)
  let f : (S ⧸ e.toMonoidHom.eqLocus (MonoidHom.id S)) × X → Y := fun z =>
    ⟨z.1.out * z.2.val.val * (e z.1.out)⁻¹, twist e _ _ er z.2.val.property (root z.2)⟩
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    have eq : u.out*x.val.val*(e u.out)⁻¹ = v.out*y.val.val*(e v.out)⁻¹ :=
      congrArg Subtype.val h
    have rel : v.out⁻¹*u.out*x.val.val = y.val.val*e (v.out⁻¹*u.out) := by
      rw [map_mul, map_inv]
      calc
        _ = v.out⁻¹ * (u.out*x.val.val*(e u.out)⁻¹) * e u.out := by group
        _ = _ := by rw [eq]; group
    have hv := collision e _ _ _ cop er x.val.property y.val.property (root x) (root y) rel
    have vu : v = u := by
      simpa only [QuotientGroup.out_eq'] using
        (QuotientGroup.eq.mpr hv : (v.out : S ⧸ e.toMonoidHom.eqLocus (MonoidHom.id S)) = (u.out : S ⧸ e.toMonoidHom.eqLocus (MonoidHom.id S)))
    subst v
    have xy : x = y := Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel eq)))
    rw [xy]
  rw [index_eq_card, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective f inj

private lemma lower [Finite S] (C : Subgroup S) (b : ℕ) (hb : 0 < b) :
    b.gcd (Nat.card C) ≤ {x : C | x^b = 1}.ncard := by
  refine (root_lower (Nat.gcd_pos_of_pos_left _ hb) (Nat.gcd_dvd_right b (Nat.card C))).trans ?_
  refine Set.ncard_le_ncard ?_
  intro x hx
  exact orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr hx).trans (Nat.gcd_dvd_left _ _))

private lemma divides [Finite S] (C : Subgroup S) {b : ℕ} (hd : b ∣ Nat.card S) :
    b ∣ C.index * b.gcd (Nat.card C) := by
  rw [Nat.mul_comm, Nat.dvd_gcd_mul_iff_dvd_mul, Nat.mul_comm, index_mul_card]
  exact hd

private lemma order_bound [Finite S] {h p : ℕ} (hd : h ∣ Nat.card S)
    (hc : p.Coprime (Nat.card S / h)) (e : MulAut S)
    (inner : ∃ a : S, e^p = MulAut.conj a) (primary : ∃ k : ℕ, e^(p^k) = 1) :
    e^(p*h) = 1 := by
  obtain ⟨a,ha⟩ := inner
  obtain ⟨k,hk⟩ := primary
  have he : e^(p * Nat.card S) = 1 := by
    rw [pow_mul, ha, ← map_pow, pow_card_eq_one', map_one]
  apply orderOf_dvd_iff_pow_eq_one.mp
  have cop := (hc.pow_left k).of_dvd_left (orderOf_dvd_iff_pow_eq_one.mpr hk)
  apply cop.dvd_of_dvd_mul_right
  rw [Nat.mul_assoc, Nat.mul_div_cancel' hd]
  exact orderOf_dvd_iff_pow_eq_one.mpr he

/-- The index-weighted count is between b and h. At the upper endpoint
for the gcd bound, the fixed subgroup has exactly the minimum root count. -/
private lemma constrain [Finite S] (e : MulAut S) {b h r : ℕ}
    (cop : r.Coprime b) (er : e^r = 1) (hb : 0 < b) (hd : b ∣ Nat.card S)
    (cnt : {a : S | (MulAut.conj a * e)^(r*b) = 1}.ncard = h) :
    let C := e.toMonoidHom.eqLocus (MonoidHom.id S)
    let d := b.gcd (Nat.card C)
    b ∣ C.index * d ∧ C.index * d ≤ h ∧
      C.index * {x : C | x^b = 1}.ncard ≤ h ∧
      (C.index * d = h → {x : C | x^b = 1}.ncard = d) := by
  have bound := (packing e cop er).trans cnt.le
  have low := lower (e.toMonoidHom.eqLocus (MonoidHom.id S)) b hb
  refine ⟨divides _ hd, (Nat.mul_le_mul_left _ low).trans bound, bound, fun he => ?_⟩
  exact le_antisymm (Nat.le_of_mul_le_mul_left (bound.trans he.ge)
    (by rw [index_eq_card]; exact Nat.card_pos)) low

private lemma translate [Finite S] (e : MulAut S) (g : S) (n : ℕ) :
    {a : S | (MulAut.conj a * (MulAut.conj g * e))^n = 1}.ncard =
    {a : S | (MulAut.conj a * e)^n = 1}.ncard := by
  refine Set.ncard_congr (fun a _ => a*g) ?_ ?_ ?_
  · intro a ha
    simpa only [Set.mem_ofPred_eq, map_mul, mul_assoc] using ha
  · intro a b _ _ h
    exact mul_right_cancel h
  · intro a ha
    refine ⟨a*g⁻¹, ?_, inv_mul_cancel_right a g⟩
    simpa only [Set.mem_ofPred_eq, map_mul, map_inv, mul_assoc, inv_mul_cancel_left] using ha

/-- In the coprime case the fixed subgroup has index dividing h,
and its h-roots have cardinality exactly h divided by that index. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
    ∀ h : ℕ, 1 < h → h < Nat.card G → h ∣ Nat.card G → ¬ IsPrimePow h →
    (∀ M : Subgroup G, M ≠ ⊤ → ¬ h ∣ Nat.card M) →
    ¬ h.Coprime (Nat.card G / h) →
    ∀ p : ℕ, p.Prime → p.Coprime (Nat.card G) →
    ∀ e : MulAut G, (∀ a : G, e ≠ MulAut.conj a) → e^p = 1 →
    let C := e.toMonoidHom.eqLocus (MonoidHom.id G)
    C.index ∣ h →
    C.index * h.gcd (Nat.card C) = h →
    {x : C | x^h = 1}.ncard = h.gcd (Nat.card C) →
    h < {x : G | x^h = 1}.ncard

/-- When the outer prime divides h, strip its full power from h.
For each primary representative in a nonidentity coset the remaining
exponent gives a local constraint in its fixed subgroup. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], ¬ IsMulCommutative G →
    ∀ h : ℕ, 1 < h → h < Nat.card G → h ∣ Nat.card G → ¬ IsPrimePow h →
    (∀ M : Subgroup G, M ≠ ⊤ → ¬ h ∣ Nat.card M) →
    ¬ h.Coprime (Nat.card G / h) →
    ∀ p : ℕ, p.Prime → p ∣ h → p.Coprime (Nat.card G / h) →
    ∀ e : MulAut G, (∀ a : G, e ≠ MulAut.conj a) → (∃ a : G, e^p = MulAut.conj a) →
    let r := p^(h.factorization p + 1)
    let b := h / p^h.factorization p
    e^r = 1 →
    (∀ i : ℕ, 0 < i → i < p → ∀ g : G, (MulAut.conj g * e^i)^r = 1 →
      let C := (MulAut.conj g * e^i).toMonoidHom.eqLocus (MonoidHom.id G)
      let d := b.gcd (Nat.card C)
      b ∣ C.index * d ∧ C.index * d ≤ h ∧
        C.index * {x : C | x^b = 1}.ncard ≤ h ∧
        (C.index * d = h → {x : C | x^b = 1}.ncard = d)) →
    h < {x : G | x^h = 1}.ncard

theorem main : H1 → H2 → OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1.H2 := by
  intro away above G _ _ _ nc h hh hlt hd hpp miss _ _ nonhall p hp hc e outer inner primary cnt
  have hpos : 0 < h := by omega
  have ep := order_bound hd hc e inner primary
  obtain ⟨k,hk⟩ := primary
  have ord := orderOf_dvd_iff_pow_eq_one.mpr hk
  by_cases div : p ∣ h
  · let r := p^(h.factorization p + 1)
    let b := h / p^h.factorization p
    have prod : r*b = p*h := by
      dsimp only [r,b]
      rw [pow_succ', Nat.mul_assoc, Nat.ordProj_mul_ordCompl_eq_self]
    have bp : 0 < b := Nat.pos_of_mul_pos_left (prod.symm ▸ Nat.mul_pos hp.pos hpos)
    have bd : b ∣ Nat.card G := (Nat.div_dvd_of_dvd
      (show p^h.factorization p ∣ h from ⟨b,(Nat.ordProj_mul_ordCompl_eq_self h p).symm⟩)).trans hd
    have cb : p.Coprime b := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hpos.ne')
    have er : e^r = 1 := by
      apply orderOf_dvd_iff_pow_eq_one.mp
      apply ((cb.pow_left k).of_dvd_left ord).dvd_of_dvd_mul_right
      rw [prod]
      exact orderOf_dvd_iff_pow_eq_one.mpr ep
    refine above G nc h hh hlt hd hpp miss nonhall p hp div hc e outer inner er ?_
    intro i hi hip g hg
    refine constrain _ (cb.pow_left (h.factorization p + 1)) hg bp bd ?_
    change {a : G | (MulAut.conj a * (MulAut.conj g * e^i))^(r*b) = 1}.ncard = h
    rw [prod, translate, cnt i hi hip]
  · have cp := hp.coprime_iff_not_dvd.mpr div
    have cg : p.Coprime (Nat.card G) := by
      have z := cp.mul_right hc
      rwa [Nat.mul_div_cancel' hd] at z
    have er : e^p = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (((cp.pow_left k).of_dvd_left ord).dvd_of_dvd_mul_right
        (orderOf_dvd_iff_pow_eq_one.mpr ep))
    have count := cnt 1 Nat.zero_lt_one hp.one_lt
    rw [pow_one] at count
    obtain ⟨dvd,le,_,sat⟩ := constrain e cp er hpos hd count
    have eq := le_antisymm le (Nat.le_of_dvd
      (Nat.mul_pos (by rw [index_eq_card]; exact Nat.card_pos)
        (Nat.gcd_pos_of_pos_left _ hpos)) dvd)
    exact away G nc h hh hlt hd hpp miss nonhall p hp cg e outer er
      ⟨_,eq.symm⟩ eq (sat eq)

end OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R2_H2_R1_H2_R1_H2_R1
