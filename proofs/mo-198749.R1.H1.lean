import OMAReductions.R_mo_198749_R1
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.Sylow

-- Credit: @GusEllerm

/-!
# Jordan's prime `p`-cycle theorem (`mo-198749.R1.H1`)

Proves `OMA.R_mo_198749_R1.H1`: every primitive subgroup `G ≤ Equiv.Perm (Fin n)` (`n ≥ 5`)
containing a `p`-cycle with `p` prime and `p + 3 ≤ n` contains `alternatingGroup (Fin n)`.

Proof (Jordan–Wielandt):
1. Let `S = g.support` (`|S| = p`) and `s = (S : Set (Fin n))ᶜ` (`|s| = n - p ≥ 3`).
   Since `fixingSubgroup G s` acts transitively on `ofFixingSubgroup G s` (via `g`) of prime
   size `p`, it acts preprimitively. By Mathlib's `MulAction.IsPreprimitive.isMultiplyPreprimitive`,
   `G` is `(n - p + 1)`-preprimitive and hence `(n - p)`-pretransitive.
2. Since `K = fixingSubgroup G s` injects into `Equiv.Perm S` of cardinality `p!`, `p^2 ∤ |K|`,
   so `P = ⟨g⟩` is a Sylow `p`-subgroup of `K`.
3. By `(n - p)`-pretransitivity and Sylow conjugacy in `K`, every `σ ∈ Equiv.Perm s` lifts to an
   element `m ∈ G` normalizing `⟨g⟩` and agreeing with `σ` on `s`.
4. Lifting two swaps on `s` (`|s| ≥ 3`) to `m₁, m₂ ∈ G` normalizing `⟨g⟩`, their commutator
   `c = (m₂ * m₁)⁻¹ * (m₁ * m₂) ∈ G` commutes with `g` and acts as a `3`-cycle on `s`.
5. Since `c` commutes with the `p`-cycle `g`, `c` agrees with `g ^ r` on `S` for some `r : ℤ`.
   Then `t = (g ^ r)⁻¹ * c ∈ G` fixes `S` pointwise and acts as a `3`-cycle on `s`, so `t` is a
   `3`-cycle in `G`, closing via Mathlib's
   `Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem`.
-/

namespace OMA.P_mo_198749_R1_H1

open Equiv Equiv.Perm MulAction SubMulAction Subgroup

private lemma prime_sq_not_dvd_factorial {p : ℕ} (hp : p.Prime) : ¬ p ^ 2 ∣ p.factorial := by
  intro hdvd
  rw [sq, ← Nat.mul_factorial_pred hp.ne_zero] at hdvd
  have h1 : p ∣ (p - 1).factorial := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
  have h2 : p ≤ p - 1 := hp.dvd_factorial.mp h1
  have := hp.pos
  omega

private lemma fixing_card_dvd_factorial {n : ℕ} {G : Subgroup (Perm (Fin n))} {S : Finset (Fin n)} :
    Nat.card (fixingSubgroup G (S : Set (Fin n))ᶜ) ∣ S.card.factorial := by
  let φ : fixingSubgroup G (S : Set (Fin n))ᶜ →* Perm S :=
    { toFun := fun k =>
        { toFun := fun x => ⟨(k.1.1 : Perm (Fin n)) x.1, by
            by_contra hnot
            have hk' : (k.1 : G)⁻¹ ∈ fixingSubgroup G (S : Set (Fin n))ᶜ :=
              (fixingSubgroup G (S : Set (Fin n))ᶜ).inv_mem k.2
            have hfix : (k.1.1 : Perm (Fin n))⁻¹ ((k.1.1 : Perm (Fin n)) x.1) =
                (k.1.1 : Perm (Fin n)) x.1 :=
              (mem_fixingSubgroup_iff G).mp hk' _ (by simpa using hnot)
            rw [Perm.inv_def, Equiv.symm_apply_apply] at hfix
            exact hnot (hfix ▸ x.2)⟩
          invFun := fun x => ⟨(k.1.1 : Perm (Fin n))⁻¹ x.1, by
            by_contra hnot
            have hfix : (k.1.1 : Perm (Fin n)) ((k.1.1 : Perm (Fin n))⁻¹ x.1) =
                (k.1.1 : Perm (Fin n))⁻¹ x.1 :=
              (mem_fixingSubgroup_iff G).mp k.2 _ (by simpa using hnot)
            rw [Perm.inv_def, Equiv.apply_symm_apply] at hfix
            exact hnot (hfix ▸ x.2)⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
          right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) }
      map_one' := by ext x; rfl
      map_mul' := fun _ _ => by ext x; rfl }
  have hinj : Function.Injective φ := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ S
    · exact congrArg (fun f : Perm S => (f ⟨x, hx⟩).1) hab
    · have ha : (a.1.1 : Perm (Fin n)) x = x := (mem_fixingSubgroup_iff G).mp a.2 x (by simpa using hx)
      have hb : (b.1.1 : Perm (Fin n)) x = x := (mem_fixingSubgroup_iff G).mp b.2 x (by simpa using hx)
      exact ha.trans hb.symm
  have hdvd : Nat.card (fixingSubgroup G (S : Set (Fin n))ᶜ) ∣ Nat.card (Perm S) := by
    have h1 := Subgroup.card_subgroup_dvd_card φ.range
    have h2 : Nat.card φ.range = Nat.card (fixingSubgroup G (S : Set (Fin n))ᶜ) :=
      Nat.card_congr (Equiv.ofBijective φ.rangeRestrict
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩).symm
    rwa [h2] at h1
  have hS : Nat.card S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rwa [Nat.card_perm, hS] at hdvd

private lemma perm_comm_pow_on_cycle {n : ℕ} {g c : Perm (Fin n)}
    (hgc : g.IsCycle) (hcomm : c * g = g * c)
    (hfix_supp : ∀ x ∈ g.support, c x ∈ g.support) :
    ∃ r : ℤ, ∀ x ∈ g.support, c x = (g ^ r) x := by
  obtain ⟨x0, hx0_mem, hx0_cyc⟩ := hgc
  have hx0_supp : x0 ∈ g.support := mem_support.mpr hx0_mem
  have hcx0_supp : c x0 ∈ g.support := hfix_supp x0 hx0_supp
  obtain ⟨r, hr⟩ := hx0_cyc (mem_support.mp hcx0_supp)
  refine ⟨r, fun y hy => ?_⟩
  obtain ⟨t, ht⟩ := hx0_cyc (mem_support.mp hy)
  have hcomm_zpow : ∀ m : ℤ, c * g ^ m = g ^ m * c := fun m => Commute.zpow_right hcomm m
  calc c y = c ((g ^ t) x0) := by rw [ht]
    _ = (c * g ^ t) x0 := rfl
    _ = (g ^ t * c) x0 := by rw [hcomm_zpow t]
    _ = (g ^ t) (c x0) := rfl
    _ = (g ^ t) ((g ^ r) x0) := by rw [hr]
    _ = (g ^ t * g ^ r) x0 := rfl
    _ = (g ^ r * g ^ t) x0 := by rw [← zpow_add, ← zpow_add, add_comm]
    _ = (g ^ r) ((g ^ t) x0) := rfl
    _ = (g ^ r) y := by rw [ht]

theorem jordan_prime_cycle : OMA.R_mo_198749_R1.H1 := by
  intro n p _hn hp hpn G hG ⟨g, hg, hgc, hgp⟩
  classical
  have : Fact p.Prime := ⟨hp⟩
  set S : Finset (Fin n) := g.support
  set s : Set (Fin n) := (S : Set (Fin n))ᶜ
  -- Step 1: Multiple preprimitivity & (n - p)-pretransitivity via Jordan.lean
  have hsc : s.ncard = (n - p - 1) + 1 := by
    have h1 : (S : Set (Fin n)).ncard + s.ncard = n := by
      simpa [s, Nat.card_eq_fintype_card, Fintype.card_fin] using
        Set.ncard_add_ncard_compl (S : Set (Fin n))
    rw [Set.ncard_coe_finset, hgp] at h1
    omega
  have hlt : (n - p - 1) + 2 < Nat.card (Fin n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    have := hp.two_le
    omega
  have hprim_fix : IsPreprimitive (fixingSubgroup G s) (ofFixingSubgroup G s) := by
    have := isPretransitive_of_isCycle_mem hgc hg
    apply IsPreprimitive.of_prime_card
    convert hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hgp]
    apply congr_arg
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff, s, S]
  have hmp : IsMultiplyPreprimitive G (Fin n) (n - p + 1) := by
    have := hG.isMultiplyPreprimitive hsc hlt hprim_fix
    rwa [show (n - p - 1) + 2 = n - p + 1 by omega] at this
  have hmt_succ : IsMultiplyPretransitive G (Fin n) (n - p + 1) := hmp.isMultiplyPretransitive
  have hmt : IsMultiplyPretransitive G (Fin n) (n - p) :=
    isMultiplyPretransitive_of_le' (Nat.le_succ (n - p)) (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      have := hp.two_le
      exact_mod_cast (by omega : n - p + 1 ≤ n))
  -- Step 2: P = ⟨g⟩ is a Sylow p-subgroup of K = fixingSubgroup G s
  let K := fixingSubgroup G s
  have hgK : (⟨g, hg⟩ : G) ∈ K := by
    rw [mem_fixingSubgroup_iff]
    intro x hx
    exact notMem_support.mp (by simpa [s, S] using hx)
  let gK : K := ⟨⟨g, hg⟩, hgK⟩
  let P0 : Subgroup K := Subgroup.zpowers gK
  have hord_gK : orderOf gK = p := by
    have h1 : orderOf gK = orderOf (⟨g, hg⟩ : G) := (Subgroup.orderOf_coe gK).symm
    have h2 : orderOf (⟨g, hg⟩ : G) = orderOf g := (Subgroup.orderOf_coe (⟨g, hg⟩ : G)).symm
    rw [h1, h2, hgc.orderOf, hgp]
  have hcard_P0 : Nat.card P0 = p := by rw [Nat.card_zpowers, hord_gK]
  have hK_not_p2 : ¬ p ^ 2 ∣ Nat.card K := fun h =>
    prime_sq_not_dvd_factorial hp (h.trans (hgp ▸ fixing_card_dvd_factorial (G := G) (S := S)))
  have hK_fact : (Nat.card K).factorization p = 1 := by
    have hdvd1 : p ∣ Nat.card K := by
      have := Subgroup.card_subgroup_dvd_card P0
      rwa [hcard_P0] at this
    have hpos : Nat.card K ≠ 0 := Nat.card_pos.ne'
    have hge1 : 1 ≤ (Nat.card K).factorization p :=
      (hp.dvd_iff_one_le_factorization hpos).mp hdvd1
    have hlt2 : (Nat.card K).factorization p < 2 := by
      by_contra! hge2
      exact hK_not_p2 ((hp.pow_dvd_iff_le_factorization hpos).mpr hge2)
    omega
  let sylP0 : Sylow p K := Sylow.ofCard P0 (by rw [hcard_P0, hK_fact, pow_one])
  -- Step 3: Lift any permutation σ ∈ Perm (Sᶜ : Finset (Fin n)) to m ∈ G normalizing ⟨g⟩
  have hScard : (Sᶜ : Finset (Fin n)).card = n - p := by
    rw [Finset.card_compl, Fintype.card_fin, hgp]
  have hlift : ∀ σ : Perm (Sᶜ : Finset (Fin n)),
      ∃ m ∈ G, (∀ x : (Sᶜ : Finset (Fin n)), m x.1 = (σ x).1) ∧
        ∃ e : ℤ, m * g * m⁻¹ = g ^ e := by
    intro σ
    let eS : Fin (n - p) ≃ (Sᶜ : Finset (Fin n)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])).symm
    let ι1 : Fin (n - p) ↪ Fin n := eS.toEmbedding.trans (Function.Embedding.subtype _)
    let ι2 : Fin (n - p) ↪ Fin n := (eS.trans σ).toEmbedding.trans (Function.Embedding.subtype _)
    obtain ⟨hG_el, hh⟩ := MulAction.exists_smul_eq G ι1 ι2
    have hh_apply : ∀ x : (Sᶜ : Finset (Fin n)), (hG_el : Perm (Fin n)) x.1 = (σ x).1 := by
      intro x
      have h0 := congrArg (fun f : Fin (n - p) ↪ Fin n => f (eS.symm x)) hh
      simpa [ι1, ι2, eS, Subgroup.smul_def, Perm.smul_def] using h0
    let g_conj : G := hG_el * ⟨g, hg⟩ * hG_el⁻¹
    have hgc_K : g_conj ∈ K := by
      rw [mem_fixingSubgroup_iff]
      intro x hx
      have hxS : x ∈ (Sᶜ : Finset (Fin n)) := by simpa [s] using hx
      let y : (Sᶜ : Finset (Fin n)) := σ.symm ⟨x, hxS⟩
      have hy : (hG_el : Perm (Fin n)) y.1 = x := by
        rw [hh_apply y]; simp [y]
      have hinv : (hG_el : Perm (Fin n))⁻¹ x = y.1 := by
        rw [← hy, Perm.inv_def, Equiv.symm_apply_apply]
      have hgy : g y.1 = y.1 := notMem_support.mp (Finset.mem_compl.mp y.2)
      change (hG_el : Perm (Fin n)) (g ((hG_el : Perm (Fin n))⁻¹ x)) = x
      rw [hinv, hgy, hy]
    let g_conjK : K := ⟨g_conj, hgc_K⟩
    let P1 : Subgroup K := Subgroup.zpowers g_conjK
    have hord_P1 : orderOf g_conjK = p := by
      have h1 : orderOf g_conjK = orderOf g_conj := (Subgroup.orderOf_coe g_conjK).symm
      rw [h1]
      have h2 : orderOf g_conj = orderOf (⟨g, hg⟩ : G) :=
        (MulAut.conj hG_el).orderOf_eq ⟨g, hg⟩
      rw [h2, ← Subgroup.orderOf_coe (⟨g, hg⟩ : G), hgc.orderOf, hgp]
    have hcard_P1 : Nat.card P1 = p := by rw [Nat.card_zpowers, hord_P1]
    let sylP1 : Sylow p K := Sylow.ofCard P1 (by rw [hcard_P1, hK_fact, pow_one])
    obtain ⟨kK, hkK⟩ := MulAction.exists_smul_eq K sylP1 sylP0
    have hconj_mem : kK * g_conjK * kK⁻¹ ∈ P0 := by
      have hmem : g_conjK ∈ (sylP1 : Subgroup K) := Subgroup.mem_zpowers g_conjK
      have hsmul : kK * g_conjK * kK⁻¹ ∈ ((kK • sylP1 : Sylow p K) : Subgroup K) := by
        change kK * g_conjK * kK⁻¹ ∈ ((kK • sylP1 : Sylow p K) : Set K)
        rw [Sylow.coe_smul]
        exact ⟨g_conjK, hmem, rfl⟩
      rwa [hkK] at hsmul
    obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
    let m : G := kK.1 * hG_el
    have hk_fix : ∀ x : (Sᶜ : Finset (Fin n)), (kK.1 : Perm (Fin n)) x.1 = x.1 := fun x =>
      (mem_fixingSubgroup_iff G).mp kK.2 x.1 (Finset.mem_compl.mp x.2)
    refine ⟨m.1, m.2, fun x => ?_, e, ?_⟩
    · change (kK.1 : Perm (Fin n)) ((hG_el : Perm (Fin n)) x.1) = (σ x).1
      rw [hh_apply x, hk_fix (σ x)]
    · have he' := congrArg (fun z : K => (z.1 : Perm (Fin n))) he
      have hlhs : ((kK * g_conjK * kK⁻¹ : K).1 : Perm (Fin n)) = m.1 * g * m.1⁻¹ := by
        simp [m, g_conjK, g_conj, mul_assoc]
      have hrhs : ((gK ^ e : K).1 : Perm (Fin n)) = g ^ e := by simp [gK]
      rw [hrhs, hlhs] at he'
      exact he'.symm
  -- Step 4: Pick 3 distinct elements in Sᶜ, lift two swaps, take commutator c ∈ C_G(g)
  have h3le : 3 ≤ Fintype.card (Sᶜ : Finset (Fin n)) := by rw [Fintype.card_coe, hScard]; omega
  obtain ⟨e3⟩ := (Function.Embedding.nonempty_iff_card_le.mpr (by simpa using h3le) :
    Nonempty (Fin 3 ↪ (Sᶜ : Finset (Fin n))))
  let x1 := e3 0
  let x2 := e3 1
  let x3 := e3 2
  have hx12 : x1 ≠ x2 := e3.injective.ne (by decide)
  have hx13 : x1 ≠ x3 := e3.injective.ne (by decide)
  have hx23 : x2 ≠ x3 := e3.injective.ne (by decide)
  obtain ⟨m1, hm1G, hm1_act, a_exp, hm1_conj⟩ := hlift (Equiv.swap x1 x2)
  obtain ⟨m2, hm2G, hm2_act, b_exp, hm2_conj⟩ := hlift (Equiv.swap x1 x3)
  let c : Perm (Fin n) := (m2 * m1)⁻¹ * (m1 * m2)
  have hcG : c ∈ G :=
    G.mul_mem (G.inv_mem (G.mul_mem hm2G hm1G)) (G.mul_mem hm1G hm2G)
  have hm1_zpow : ∀ r : ℤ, m1 * g ^ r * m1⁻¹ = g ^ (a_exp * r) := fun r => by
    calc m1 * g ^ r * m1⁻¹ = (m1 * g * m1⁻¹) ^ r := conj_zpow.symm
      _ = (g ^ a_exp) ^ r := by rw [hm1_conj]
      _ = g ^ (a_exp * r) := (zpow_mul g a_exp r).symm
  have hm2_zpow : ∀ r : ℤ, m2 * g ^ r * m2⁻¹ = g ^ (b_exp * r) := fun r => by
    calc m2 * g ^ r * m2⁻¹ = (m2 * g * m2⁻¹) ^ r := conj_zpow.symm
      _ = (g ^ b_exp) ^ r := by rw [hm2_conj]
      _ = g ^ (b_exp * r) := (zpow_mul g b_exp r).symm
  have hc_comm : c * g = g * c := by
    have h1 : (m1 * m2) * g * (m1 * m2)⁻¹ = (m2 * m1) * g * (m2 * m1)⁻¹ := by
      calc (m1 * m2) * g * (m1 * m2)⁻¹ = m1 * (m2 * g * m2⁻¹) * m1⁻¹ := by simp [mul_assoc]
        _ = m1 * g ^ b_exp * m1⁻¹ := by rw [hm2_conj]
        _ = g ^ (a_exp * b_exp) := hm1_zpow b_exp
        _ = g ^ (b_exp * a_exp) := by rw [mul_comm]
        _ = m2 * g ^ a_exp * m2⁻¹ := (hm2_zpow a_exp).symm
        _ = m2 * (m1 * g * m1⁻¹) * m2⁻¹ := by rw [hm1_conj]
        _ = (m2 * m1) * g * (m2 * m1)⁻¹ := by simp [mul_assoc]
    have hconj : c * g * c⁻¹ = g := by
      calc c * g * c⁻¹ = (m2 * m1)⁻¹ * ((m1 * m2) * g * (m1 * m2)⁻¹) * (m2 * m1) := by
            simp [c, mul_assoc]
        _ = (m2 * m1)⁻¹ * ((m2 * m1) * g * (m2 * m1)⁻¹) * (m2 * m1) := by rw [h1]
        _ = g := by simp [mul_assoc]
    calc c * g = (c * g * c⁻¹) * c := by simp [mul_assoc]
      _ = g * c := by rw [hconj]
  -- Action of c on Sᶜ: agrees with the 3-cycle (swap x1 x3 * swap x1 x2)⁻¹ * (swap x1 x2 * swap x1 x3)
  let σ1 : Perm (Sᶜ : Finset (Fin n)) := Equiv.swap x1 x2
  let σ2 : Perm (Sᶜ : Finset (Fin n)) := Equiv.swap x1 x3
  let σc : Perm (Sᶜ : Finset (Fin n)) := (σ2 * σ1)⁻¹ * (σ1 * σ2)
  have hm1_inv_act : ∀ x : (Sᶜ : Finset (Fin n)), m1⁻¹ x.1 = (σ1⁻¹ x).1 := fun x => by
    have h1 := hm1_act (σ1⁻¹ x)
    change m1 (σ1⁻¹ x).1 = (σ1 (σ1⁻¹ x)).1 at h1
    rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
    rw [← h1, Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  have hm2_inv_act : ∀ x : (Sᶜ : Finset (Fin n)), m2⁻¹ x.1 = (σ2⁻¹ x).1 := fun x => by
    have h1 := hm2_act (σ2⁻¹ x)
    change m2 (σ2⁻¹ x).1 = (σ2 (σ2⁻¹ x)).1 at h1
    rw [Perm.inv_def, Equiv.apply_symm_apply] at h1
    rw [← h1, Perm.inv_def, Equiv.symm_apply_apply]
    rfl
  have hc_compl : ∀ x : (Sᶜ : Finset (Fin n)), c x.1 = (σc x).1 := fun x => by
    have hc_eq : c = m1⁻¹ * m2⁻¹ * m1 * m2 := by simp [c, mul_assoc]
    have hσc_eq : σc = σ1⁻¹ * σ2⁻¹ * σ1 * σ2 := by simp [σc, mul_assoc]
    rw [hc_eq, hσc_eq]
    simp only [Perm.mul_apply, hm2_act, hm1_act, hm2_inv_act, hm1_inv_act]
    rfl
  have hσc_x1 : σc x1 = x2 := by
    simp [σc, σ1, σ2, Equiv.swap_apply_def, hx13.symm, hx23.symm]
  have hσc_x2 : σc x2 = x3 := by
    simp [σc, σ1, σ2, Equiv.swap_apply_def, hx23, hx12.symm, hx13.symm, hx23.symm]
  have hσc_x3 : σc x3 = x1 := by
    simp [σc, σ1, σ2, Equiv.swap_apply_def, hx23, hx12.symm]
  have hσc_other : ∀ x : (Sᶜ : Finset (Fin n)), x ≠ x1 → x ≠ x2 → x ≠ x3 → σc x = x := by
    intro x h1 h2 h3
    simp [σc, σ1, σ2, Equiv.swap_apply_of_ne_of_ne, h1, h2, h3]
  -- Step 5: c agrees with g^r on S, so t = (g^r)⁻¹ * c ∈ G is a 3-cycle!
  have hc_S : ∀ x ∈ S, c x ∈ S := by
    intro x hx
    rw [mem_support] at hx ⊢
    intro hfix
    have h2 : c (g x) = c x := by rw [← Perm.mul_apply, hc_comm, Perm.mul_apply, hfix]
    exact hx (c.injective h2)
  obtain ⟨r, hr⟩ := perm_comm_pow_on_cycle hgc hc_comm hc_S
  let t : Perm (Fin n) := (g ^ r)⁻¹ * c
  have htG : t ∈ G := G.mul_mem (G.inv_mem (G.zpow_mem hg r)) hcG
  have ht_S : ∀ x ∈ S, t x = x := by
    intro x hx
    change (g ^ r)⁻¹ (c x) = x
    rw [hr x hx, Perm.inv_def, Equiv.symm_apply_apply]
  have hg_zpow_fix : ∀ (m : ℤ) (x : Fin n), x ∉ S → (g ^ m) x = x := by
    intro m x hx
    have hgx : g x = x := notMem_support.mp hx
    have hnat : ∀ k : ℕ, (g ^ k) x = x := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih, hgx]
    cases m with
    | ofNat k => exact hnat k
    | negSucc k =>
      have h1 : (g ^ (k + 1)) x = x := hnat (k + 1)
      rw [zpow_negSucc]
      conv_lhs => rw [← h1]
      rw [Perm.inv_def, Equiv.symm_apply_apply]
  have ht_compl : ∀ x : (Sᶜ : Finset (Fin n)), t x.1 = (σc x).1 := by
    intro x
    have ht_eq : t = g ^ (-r) * c := by simp [t]
    rw [ht_eq, Perm.mul_apply, hc_compl x]
    exact hg_zpow_fix (-r) (σc x).1 (Finset.mem_compl.mp (σc x).2)
  have ht1 : t x1.1 = x2.1 := by rw [ht_compl x1, hσc_x1]
  have ht2 : t x2.1 = x3.1 := by rw [ht_compl x2, hσc_x2]
  have ht3 : t x3.1 = x1.1 := by rw [ht_compl x3, hσc_x3]
  have h12v : x1.1 ≠ x2.1 := fun h => hx12 (Subtype.ext h)
  have h13v : x1.1 ≠ x3.1 := fun h => hx13 (Subtype.ext h)
  have h23v : x2.1 ≠ x3.1 := fun h => hx23 (Subtype.ext h)
  have ht_supp : t.support = {x1.1, x2.1, x3.1} := by
    ext x
    rw [mem_support]
    by_cases hxS : x ∈ S
    · have h1 : x ≠ x1.1 := fun h => (Finset.mem_compl.mp x1.2) (h ▸ hxS)
      have h2 : x ≠ x2.1 := fun h => (Finset.mem_compl.mp x2.2) (h ▸ hxS)
      have h3 : x ≠ x3.1 := fun h => (Finset.mem_compl.mp x3.2) (h ▸ hxS)
      simp [ht_S x hxS, h1, h2, h3]
    · have hxC : x ∈ (Sᶜ : Finset (Fin n)) := Finset.mem_compl.mpr hxS
      by_cases h1 : x = x1.1
      · subst h1; simp [ht1, h12v.symm]
      · by_cases h2 : x = x2.1
        · subst h2; simp [ht2, h23v.symm]
        · by_cases h3 : x = x3.1
          · subst h3; simp [ht3, h13v]
          · have hne1 : (⟨x, hxC⟩ : (Sᶜ : Finset (Fin n))) ≠ x1 := fun h => h1 (congrArg Subtype.val h)
            have hne2 : (⟨x, hxC⟩ : (Sᶜ : Finset (Fin n))) ≠ x2 := fun h => h2 (congrArg Subtype.val h)
            have hne3 : (⟨x, hxC⟩ : (Sᶜ : Finset (Fin n))) ≠ x3 := fun h => h3 (congrArg Subtype.val h)
            have hfix : t x = x := by
              have := ht_compl ⟨x, hxC⟩
              rw [hσc_other ⟨x, hxC⟩ hne1 hne2 hne3] at this
              exact this
            simp [hfix, h1, h2, h3]
  have ht_card : t.support.card = 3 := by
    rw [ht_supp, Finset.card_insert_of_notMem (by simp [h12v, h13v]),
      Finset.card_insert_of_notMem (by simp [h23v]), Finset.card_singleton]
  have ht_cyc : t.IsCycle := by
    refine ⟨x1.1, by rw [ht1]; exact h12v.symm, fun y hy => ?_⟩
    rw [← mem_support, ht_supp] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [ht1]⟩
    · exact ⟨2, by rw [show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, pow_two, Perm.mul_apply, ht1, ht2]⟩
  have ht_three : t.IsThreeCycle := by rw [IsThreeCycle, ht_cyc.cycleType, ht_card]
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG ht_three htG

end OMA.P_mo_198749_R1_H1

theorem OMA.solution : OMA.R_mo_198749_R1.H1 := OMA.P_mo_198749_R1_H1.jordan_prime_cycle
