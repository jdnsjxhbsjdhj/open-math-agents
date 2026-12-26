import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R3.H1.R1.H3`:
there exists `c ≥ 0` such that for every `n`, there is a family `F` of at most `2^(c n)`
solvable subgroups of `S_n` covering all solvable subgroups of `S_n` up to conjugacy.

Outline:
1. Elementary bound `Nat.card (Subgroup G) ≤ |G|^(Nat.log 2 |G| + 1)` for finite groups `G`.
2. Galois affine embedding: every primitive solvable `T ≤ S_m` (`m ≥ 2`) has `m = p^d` and
   is conjugate to a solvable subgroup of `AGL(d, p)`. Counting all subgroups of `AGL(d, p)`
   gives at most `2^(256 m)` conjugacy classes.
3. Wreath product induction: every imprimitive transitive solvable `T ≤ S_m` preserves a
   maximal proper block system (`a` blocks of size `b`, `a * b = m`, `a ≥ 2`, `b ≥ 2`) with
   primitive quotient action, hence embeds up to conjugacy into `A ≀ B` with `A` transitive
   solvable of degree `b` and `B` primitive solvable of degree `a`. Strong induction gives a
   transitive solvable covering family of size at most `2^(768 m)`.
4. Orbit decomposition via `Composition n` (`Fintype.card (Composition n) = 2^(n - 1)`)
   gives a covering family for all solvable subgroups of `S_n` of size at most `2^(769 n)`.
-/

namespace OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H3

open Finset Subgroup
open scoped Classical commutatorElement BigOperators

/- ### Part 1: Finite subgroup count bound and arithmetic -/

private lemma map_derivedSeries_le_local {G H : Type*} [Group G] [Group H] (φ : G →* H) (n : ℕ) :
    (derivedSeries G n).map φ ≤ derivedSeries H n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih

private lemma isSolvable_pi_fintype {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, Group.IsSolvable (G i)] :
    Group.IsSolvable (∀ i, G i) := by
  have hex : ∀ i : ι, ∃ k : ℕ, derivedSeries (G i) k = ⊥ := fun i => Group.IsSolvable.solvable
  choose k hk using hex
  let K : ℕ := Finset.univ.sup k
  refine ⟨⟨K, ?_⟩⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Subgroup.mem_bot]
  funext i
  have hle : k i ≤ K := Finset.le_sup (Finset.mem_univ i)
  have hmap : (derivedSeries (∀ j, G j) K).map (Pi.evalMonoidHom G i) ≤ derivedSeries (G i) K :=
    map_derivedSeries_le_local (Pi.evalMonoidHom G i) K
  have hanti : derivedSeries (G i) K ≤ derivedSeries (G i) (k i) :=
    derivedSeries_antitone (G := G i) hle
  have hmem : f i ∈ derivedSeries (G i) (k i) := hanti (hmap ⟨f, hf, rfl⟩)
  rw [hk i, Subgroup.mem_bot] at hmem
  exact hmem

private lemma finite_subgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

private lemma exists_gen_list {G : Type*} [Group G] (H : Subgroup G) [Finite H] (k : ℕ) :
    ∃ l : List G, l.length = k ∧ (∀ x ∈ l, x ∈ H) ∧
      (Subgroup.closure {x | x ∈ l} = H ∨ 2 ^ k ≤ Nat.card (Subgroup.closure {x | x ∈ l})) := by
  induction k with
  | zero =>
    refine ⟨[], rfl, by simp, Or.inr ?_⟩
    simp
  | succ k ih =>
    obtain ⟨l, hl, hmem, h⟩ := ih
    have hle : Subgroup.closure {x | x ∈ l} ≤ H :=
      (Subgroup.closure_le H).2 fun x hx => hmem x hx
    by_cases hC : Subgroup.closure {x | x ∈ l} = H
    · refine ⟨1 :: l, by simp [hl], ?_, Or.inl ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact H.one_mem
        · exact hmem x hx
      · apply le_antisymm
        · refine (Subgroup.closure_le H).2 fun x hx => ?_
          rcases List.mem_cons.1 hx with rfl | hx
          · exact H.one_mem
          · exact hmem x hx
        · rw [← hC]
          exact Subgroup.closure_mono fun x hx => List.mem_cons_of_mem _ hx
    · have h2 : 2 ^ k ≤ Nat.card (Subgroup.closure {x | x ∈ l}) := h.resolve_left hC
      obtain ⟨x, hxH, hxC⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle hC)
      have hmem' : ∀ y ∈ x :: l, y ∈ H := by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hxH
        · exact hmem y hy
      have hle' : Subgroup.closure {y | y ∈ x :: l} ≤ H :=
        (Subgroup.closure_le H).2 fun y hy => hmem' y hy
      have hCC : Subgroup.closure {y | y ∈ l} ≤ Subgroup.closure {y | y ∈ x :: l} :=
        Subgroup.closure_mono fun y hy => List.mem_cons_of_mem _ hy
      have : Finite (Subgroup.closure {y | y ∈ x :: l}) :=
        Finite.of_injective (Subgroup.inclusion hle') (Subgroup.inclusion_injective hle')
      refine ⟨x :: l, by simp [hl], hmem', Or.inr ?_⟩
      obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hCC
      have hpos : 0 < Nat.card (Subgroup.closure {y | y ∈ x :: l}) := Nat.card_pos
      have hm2 : 2 ≤ m := by
        rcases Nat.lt_or_ge m 2 with hlt | hge
        · exfalso
          interval_cases m
          · rw [hm, Nat.mul_zero] at hpos; omega
          · have : Subgroup.closure {y | y ∈ l} = Subgroup.closure {y | y ∈ x :: l} :=
              Subgroup.eq_of_le_of_card_ge hCC (by rw [hm]; simp)
            apply hxC
            rw [this]
            exact Subgroup.subset_closure List.mem_cons_self
        · exact hge
      calc 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        _ ≤ Nat.card (Subgroup.closure {y | y ∈ l}) * m := Nat.mul_le_mul h2 hm2
        _ = _ := hm.symm

private lemma card_subgroups_le_pow_log {G : Type*} [Group G] [Finite G] :
    Nat.card (Subgroup G) ≤ (Nat.card G) ^ (Nat.log 2 (Nat.card G) + 1) := by
  let L := Nat.log 2 (Nat.card G) + 1
  have hL : Nat.card G < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (Nat.card G)
  let f : (Fin L → G) → Subgroup G := fun v => Subgroup.closure (Set.range v)
  have hf : Function.Surjective f := by
    intro H
    obtain ⟨l, hl, hmem, h⟩ := exists_gen_list H L
    have hle : Subgroup.closure {x | x ∈ l} ≤ H :=
      (Subgroup.closure_le H).2 fun x hx => hmem x hx
    have hcl : Subgroup.closure {x | x ∈ l} = H := by
      rcases h with h | h
      · exact h
      · exfalso
        have h1 : Nat.card (Subgroup.closure {x | x ∈ l}) ≤ Nat.card G :=
          Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
        omega
    refine ⟨fun i => l.get (i.cast hl.symm), ?_⟩
    dsimp only [f]
    rw [← hcl]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact List.get_mem _ _
    · intro hx
      obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hx
      exact ⟨idx.cast hl, by simp⟩
  have hc := Nat.card_le_card_of_surjective f hf
  simpa only [Nat.card_fun, Nat.card_fin] using hc

private lemma two_mul_pow_four_le (k : ℕ) : 2 * (k + 1) ^ 4 ≤ 256 * 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k by omega) with
      rfl | rfl | rfl | rfl | rfl | hk5
    · decide
    · decide
    · decide
    · decide
    · decide
    · have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
        have h1 : (k + 1) ^ 2 ≥ 36 := by nlinarith
        have h2 : (k + 1) ^ 3 ≥ 216 := by nlinarith
        have h3 : (k + 1) ^ 4 ≥ 6 * (k + 1) ^ 3 := by nlinarith
        nlinarith
      calc 2 * (k + 2) ^ 4 ≤ 2 * (2 * (k + 1) ^ 4) := Nat.mul_le_mul_left 2 hstep
        _ ≤ 2 * (256 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 256 * 2 ^ (k + 1) := by rw [pow_succ']; ring

private lemma prime_pow_unique {p₁ p₂ d₁ d₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hd₁ : 1 ≤ d₁) (_hd₂ : 1 ≤ d₂) (heq : p₁ ^ d₁ = p₂ ^ d₂) : p₁ = p₂ ∧ d₁ = d₂ := by
  have hdvd : p₁ ∣ p₂ ^ d₂ := heq ▸ dvd_pow_self p₁ (by omega)
  have hp12 : p₁ = p₂ := (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp (hp₁.dvd_of_dvd_pow hdvd)
  subst hp12
  exact ⟨rfl, Nat.pow_right_injective hp₁.two_le heq⟩

/- ### Part 2: Primitive solvable covering via AGL(d, p) -/

private lemma exists_normal_elem_abelian {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : Subgroup G),
      N.Normal ∧ N ≠ ⊥ ∧ (∀ x y : N, x * y = y * x) ∧ (∀ x : N, x ^ p = 1) := by
  have hex : ∃ m, derivedSeries G m = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find hex
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hm
    obtain ⟨x, y, hxy⟩ := hG
    have hx : x = 1 := Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top x)
    have hy : y = 1 := Subgroup.mem_bot.mp (hm ▸ Subgroup.mem_top y)
    exact hxy (hx.trans hy.symm)
  let k := m - 1
  have hkm : k + 1 = m := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
  let A : Subgroup G := derivedSeries G k
  have hA_ne : A ≠ ⊥ := Nat.find_min hex (show k < m by omega)
  have hA_norm : A.Normal := derivedSeries_normal G k
  have hA_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    intro x hx y hy
    have hcomm : ⁅x, y⁆ ∈ derivedSeries G (k + 1) := by
      rw [derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hx hy
    rw [hkm, hm, Subgroup.mem_bot] at hcomm
    rw [commutatorElement_def] at hcomm
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = 1 * (y * x) := by rw [hcomm]
      _ = y * x := one_mul _
  have hA_nontriv : Nontrivial A := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    exact hA_ne
  let _ : Fintype A := Fintype.ofFinite A
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcardA)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card (G := A) p hpdvd
  let N : Subgroup G := {
    carrier := {g : G | g ∈ A ∧ g ^ p = 1}
    one_mem' := ⟨A.one_mem, one_pow p⟩
    mul_mem' := fun {x y} hx hy => by
      refine ⟨A.mul_mem hx.1 hy.1, ?_⟩
      rw [(show Commute x y from hA_comm x hx.1 y hy.1).mul_pow, hx.2, hy.2, one_mul]
    inv_mem' := fun {x} hx => ⟨A.inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩
  }
  have hN_norm : N.Normal := {
    conj_mem := fun n hn g => by
      refine ⟨hA_norm.conj_mem n hn.1 g, ?_⟩
      rw [conj_pow, hn.2, mul_one, mul_inv_cancel]
  }
  have hN_ne : N ≠ ⊥ := by
    intro hbot
    have haN : (a : G) ∈ N := by
      refine ⟨a.2, ?_⟩
      have h1 : a ^ p = 1 := by rw [← ha_ord, pow_orderOf_eq_one]
      have h2 := congrArg Subtype.val h1
      simpa using h2
    rw [hbot, Subgroup.mem_bot] at haN
    have ha1 : a = 1 := Subtype.ext haN
    rw [ha1, orderOf_one] at ha_ord
    exact hp.ne_one ha_ord.symm
  refine ⟨p, ⟨hp⟩, N, hN_norm, hN_ne, ?_, ?_⟩
  · intro x y; exact Subtype.ext (hA_comm x.1 x.2.1 y.1 y.2.1)
  · intro x; exact Subtype.ext x.2.2

private def aglSubgroup (p d : ℕ) : Subgroup (Equiv.Perm (Fin d → ZMod p)) where
  carrier := {σ | ∃ (A : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin d → ZMod p)) (b : Fin d → ZMod p),
    ∀ v, σ v = A v + b}
  one_mem' := ⟨LinearEquiv.refl _ _, 0, fun v => by simp⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨A₁, b₁, h₁⟩ ⟨A₂, b₂, h₂⟩
    refine ⟨A₂.trans A₁, A₁ b₂ + b₁, fun v => ?_⟩
    change σ₁ (σ₂ v) = A₁ (A₂ v) + (A₁ b₂ + b₁)
    rw [h₂ v, h₁ (A₂ v + b₂), map_add, add_assoc]
  inv_mem' := by
    rintro σ ⟨A, b, h⟩
    refine ⟨A.symm, -A.symm b, fun v => ?_⟩
    have h1 : σ (σ.symm v) = A (σ⁻¹ v) + b := h (σ⁻¹ v)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : A (σ⁻¹ v) = v - b := eq_sub_of_add_eq h1.symm
    have h3 := congrArg A.symm h2
    rw [LinearEquiv.symm_apply_apply, map_sub] at h3
    simpa [sub_eq_add_neg] using h3

private lemma card_aglSubgroup_le (p d : ℕ) [Fact p.Prime] :
    Nat.card (aglSubgroup p d) ≤ p ^ (d + d * d) := by
  let V := Fin d → ZMod p
  let f : aglSubgroup p d → (V →ₗ[ZMod p] V) × V := fun σ =>
    let A := σ.2.choose
    let b := σ.2.choose_spec.choose
    (A.toLinearMap, b)
  have hf : Function.Injective f := by
    intro σ₁ σ₂ heq
    have hA : σ₁.2.choose.toLinearMap = σ₂.2.choose.toLinearMap := congrArg Prod.fst heq
    have hb : σ₁.2.choose_spec.choose = σ₂.2.choose_spec.choose := congrArg Prod.snd heq
    apply Subtype.ext
    ext v
    have h1 := σ₁.2.choose_spec.choose_spec v
    have h2 := σ₂.2.choose_spec.choose_spec v
    have hAv : σ₁.2.choose v = σ₂.2.choose v := congrArg (fun L => L v) hA
    rw [h1, h2, hAv, hb]
  have hfinL : Finite (V →ₗ[ZMod p] V) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype (V →ₗ[ZMod p] V) := Fintype.ofFinite _
  have hcardL : Nat.card (V →ₗ[ZMod p] V) = p ^ (d * d) := by
    have h1 : Fintype.card (V →ₗ[ZMod p] V) =
        (Fintype.card (ZMod p)) ^ Module.finrank (ZMod p) (V →ₗ[ZMod p] V) :=
      Module.card_eq_pow_finrank
    rw [ZMod.card, Module.finrank_linearMap, Module.finrank_fin_fun] at h1
    rw [Nat.card_eq_fintype_card, h1]
  have hcardV : Nat.card V = p ^ d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc Nat.card (aglSubgroup p d)
      ≤ Nat.card ((V →ₗ[ZMod p] V) × V) := Nat.card_le_card_of_injective f hf
    _ = Nat.card (V →ₗ[ZMod p] V) * Nat.card V := Nat.card_prod _ _
    _ = p ^ (d * d) * p ^ d := by rw [hcardL, hcardV]
    _ = p ^ (d + d * d) := by rw [← pow_add, add_comm]

private def IsPrimSolv (m : ℕ) (T : Subgroup (Equiv.Perm (Fin m))) : Prop :=
  Group.IsSolvable T ∧ MulAction.IsPretransitive T (Fin m) ∧
    ∀ s : Setoid (Fin m),
      (∀ (g : T) (x y : Fin m), s.r x y → s.r (g.1 x) (g.1 y)) →
      (∃ x y : Fin m, x ≠ y ∧ s.r x y) →
      ∀ u v : Fin m, s.r u v

private lemma exists_prim_solv_family (m : ℕ) (hm : 2 ≤ m) :
    ∃ P : Finset (Subgroup (Equiv.Perm (Fin m))),
      P.card ≤ 2 ^ (256 * m) ∧
      (∀ M ∈ P, Group.IsSolvable M) ∧
      ∀ T : Subgroup (Equiv.Perm (Fin m)), IsPrimSolv m T →
        ∃ M ∈ P, ∃ g : Equiv.Perm (Fin m), T ≤ M.map (MulAut.conj g).toMonoidHom := by
  by_cases hpd : ∃ p d : ℕ, p.Prime ∧ 1 ≤ d ∧ m = p ^ d
  · let p := hpd.choose
    let d := hpd.choose_spec.choose
    have hp : p.Prime := hpd.choose_spec.choose_spec.1
    have hd1 : 1 ≤ d := hpd.choose_spec.choose_spec.2.1
    have hmeq : m = p ^ d := hpd.choose_spec.choose_spec.2.2
    haveI : Fact p.Prime := ⟨hp⟩
    let V := Fin d → ZMod p
    have hVcard : Fintype.card V = m := by
      rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, hmeq]
    let eV : V ≃ Fin m := Fintype.equivFinOfCardEq hVcard
    let Afin : Subgroup (Equiv.Perm (Fin m)) :=
      (aglSubgroup p d).map (Equiv.permCongrHom eV).toMonoidHom
    haveI : Finite (Subgroup Afin) := finite_subgroup
    letI : Fintype (Subgroup Afin) := Fintype.ofFinite _
    let P : Finset (Subgroup (Equiv.Perm (Fin m))) :=
      (Finset.univ.filter (fun H : Subgroup Afin => Group.IsSolvable H)).image
        (fun H : Subgroup Afin => H.map Afin.subtype)
    refine ⟨P, ?_, ?_, ?_⟩
    · have hcardA : Nat.card Afin ≤ p ^ (d + d * d) := by
        have h1 : Nat.card Afin = Nat.card (aglSubgroup p d) :=
          Nat.card_congr ((Equiv.permCongrHom eV).subgroupMap (aglSubgroup p d)).symm.toEquiv
        rw [h1]
        exact card_aglSubgroup_le p d
      let L := Nat.log 2 m + 1
      have hd_le_log : d ≤ Nat.log 2 m := by
        apply Nat.le_log_of_pow_le (by decide)
        rw [hmeq]
        exact Nat.pow_le_pow_left hp.two_le d
      have hm_lt : m < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) m
      have hcardA_pow : Nat.card Afin ≤ 2 ^ (L * L) := by
        have h1 : p ^ (d + d * d) = m ^ (d + 1) := by
          rw [hmeq, ← pow_mul]; congr 1; ring
        calc Nat.card Afin ≤ p ^ (d + d * d) := hcardA
          _ = m ^ (d + 1) := h1
          _ ≤ (2 ^ L) ^ (d + 1) := Nat.pow_le_pow_left hm_lt.le _
          _ = 2 ^ (L * (d + 1)) := by rw [← pow_mul]
          _ ≤ 2 ^ (L * L) := Nat.pow_le_pow_right (by decide)
                (Nat.mul_le_mul_left L (by omega))
      have hlogA : Nat.log 2 (Nat.card Afin) + 1 ≤ 2 * (L * L) := by
        have h1 : Nat.log 2 (Nat.card Afin) ≤ L * L := by
          calc Nat.log 2 (Nat.card Afin) ≤ Nat.log 2 (2 ^ (L * L)) :=
                Nat.log_mono_right hcardA_pow
            _ = L * L := Nat.log_pow (by decide) (L * L)
        have hLL : 1 ≤ L * L := by
          have : 1 ≤ L := by omega
          nlinarith
        omega
      have hsub_le : Nat.card (Subgroup Afin) ≤ 2 ^ (2 * L ^ 4) := by
        calc Nat.card (Subgroup Afin)
            ≤ (Nat.card Afin) ^ (Nat.log 2 (Nat.card Afin) + 1) := card_subgroups_le_pow_log
          _ ≤ (2 ^ (L * L)) ^ (2 * (L * L)) := by
                exact (Nat.pow_le_pow_left hcardA_pow _).trans
                  (Nat.pow_le_pow_right (Nat.one_le_two_pow) hlogA)
          _ = 2 ^ (2 * L ^ 4) := by rw [← pow_mul]; congr 1; ring
      have hpow_le : 2 * L ^ 4 ≤ 256 * m := by
        calc 2 * L ^ 4 ≤ 256 * 2 ^ (Nat.log 2 m) := two_mul_pow_four_le (Nat.log 2 m)
          _ ≤ 256 * m := Nat.mul_le_mul_left 256 (Nat.pow_log_le_self 2 (by omega))
      calc P.card ≤ Fintype.card (Subgroup Afin) :=
            (Finset.card_image_le).trans (Finset.card_filter_le _ _)
        _ = Nat.card (Subgroup Afin) := (Nat.card_eq_fintype_card).symm
        _ ≤ 2 ^ (2 * L ^ 4) := hsub_le
        _ ≤ 2 ^ (256 * m) := Nat.pow_le_pow_right (by decide) hpow_le
    · intro M hM
      obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hM
      haveI : Group.IsSolvable H := (Finset.mem_filter.mp hH).2
      let eH : H ≃* H.map Afin.subtype := H.equivMapOfInjective Afin.subtype Afin.subtype_injective
      exact Group.isSolvable_of_surjective (f := eH.toMonoidHom) eH.surjective
    · rintro T ⟨hTsolv, hTtrans, hTprim⟩
      let _ : Group.IsSolvable T := hTsolv
      let x₀ : Fin m := ⟨0, by omega⟩
      let x₁ : Fin m := ⟨1, by omega⟩
      have hTnontriv : Nontrivial T := by
        obtain ⟨g, hg⟩ := hTtrans.exists_smul_eq x₀ x₁
        refine ⟨⟨g, 1, fun h1 => ?_⟩⟩
        rw [h1] at hg
        have : (0 : ℕ) = 1 := congrArg Fin.val hg
        omega
      obtain ⟨p', hp'_fact, N, hN_norm, hN_ne, hN_comm, hN_pow⟩ :=
        exists_normal_elem_abelian (G := T) hTnontriv
      have hp' : p'.Prime := hp'_fact.out
      let sN : Setoid (Fin m) := {
        r := fun x y => ∃ g : N, g.1.1 x = y
        iseqv := {
          refl := fun x => ⟨1, rfl⟩
          symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by
            rw [← hg]; change (g⁻¹ * g).1.1 x = x; simp⟩
          trans := fun {x y z} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
            change g₂.1.1 (g₁.1.1 x) = z; rw [h₁, h₂]⟩
        }
      }
      have hsN_inv : ∀ (g : T) (x y : Fin m), sN.r x y → sN.r (g.1 x) (g.1 y) := by
        intro g x y ⟨a, ha⟩
        refine ⟨⟨g * a.1 * g⁻¹, hN_norm.conj_mem a.1 a.2 g⟩, ?_⟩
        change g.1 (a.1.1 (g⁻¹.1 (g.1 x))) = g.1 y
        have hc : g⁻¹.1 (g.1 x) = x := by change (g⁻¹ * g).1 x = x; simp
        rw [hc, ha]
      have hsN_nondiag : ∃ x y : Fin m, x ≠ y ∧ sN.r x y := by
        have hexN : ∃ g : N, g ≠ 1 := by
          by_contra hall; push Not at hall; apply hN_ne
          rw [Subgroup.eq_bot_iff_forall]
          intro g hg; exact congrArg Subtype.val (hall ⟨g, hg⟩)
        obtain ⟨g, hgne⟩ := hexN
        have hperm_ne : g.1.1 ≠ 1 := fun h1 => hgne (Subtype.ext (Subtype.ext h1))
        have hex_x : ∃ x : Fin m, g.1.1 x ≠ x := by
          by_contra hall; push Not at hall; exact hperm_ne (Equiv.ext hall)
        obtain ⟨x, hx⟩ := hex_x
        exact ⟨x, g.1.1 x, hx.symm, g, rfl⟩
      have hN_trans : ∀ x y : Fin m, ∃ g : N, g.1.1 x = y := hTprim sN hsN_inv hsN_nondiag
      have hN_bij : Function.Bijective (fun g : N => g.1.1 x₀) := by
        refine ⟨?_, fun y => hN_trans x₀ y⟩
        intro g₁ g₂ heq
        dsimp only at heq
        let h : N := g₂⁻¹ * g₁
        have hhx₀ : h.1.1 x₀ = x₀ := by
          change g₂⁻¹.1.1 (g₁.1.1 x₀) = x₀
          rw [heq]; change (g₂⁻¹ * g₂).1.1 x₀ = x₀; simp
        have hh1 : h = 1 := by
          apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro y
          obtain ⟨k, hk⟩ := hN_trans x₀ y
          rw [← hk]
          change (h * k).1.1 x₀ = k.1.1 x₀
          rw [hN_comm h k]
          change k.1.1 (h.1.1 x₀) = k.1.1 x₀
          rw [hhx₀]
        exact (eq_of_inv_mul_eq_one hh1).symm
      let φN : Additive N ≃ Fin m :=
        Additive.toMul.trans (Equiv.ofBijective (fun g : N => g.1.1 x₀) hN_bij)
      let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN_comm }
      let _ : AddCommGroup (Additive N) := inferInstance
      have hAtors : ∀ x : Additive N, p' • x = 0 := fun x => hN_pow (Additive.toMul x)
      let _ : Module (ZMod p') (Additive N) := {
        smul := fun c x => c.val • x
        one_smul := fun x => by
          have h1 : (1 : ZMod p').val = 1 := ZMod.val_one p'
          change (1 : ZMod p').val • x = x; rw [h1, one_nsmul]
        mul_smul := fun c₁ c₂ x => by
          change (c₁ * c₂).val • x = c₁.val • (c₂.val • x)
          rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
          have hmod : c₁.val * c₂.val = p' * (c₁.val * c₂.val / p') + (c₁.val * c₂.val % p') :=
            (Nat.div_add_mod _ _).symm
          conv_rhs => rw [hmod, add_nsmul, mul_comm p', mul_nsmul, hAtors, zero_add]
        smul_zero := fun c => smul_zero c.val
        smul_add := fun c x y => smul_add c.val x y
        add_smul := fun c₁ c₂ x => by
          change (c₁ + c₂).val • x = c₁.val • x + c₂.val • x
          rw [ZMod.val_add, ← add_nsmul]
          have hmod : c₁.val + c₂.val = p' * ((c₁.val + c₂.val) / p') + ((c₁.val + c₂.val) % p') :=
            (Nat.div_add_mod _ _).symm
          conv_rhs => rw [hmod, add_nsmul, mul_comm p', mul_nsmul, hAtors, zero_add]
        zero_smul := fun x => by
          change (0 : ZMod p').val • x = 0; rw [ZMod.val_zero, zero_nsmul]
      }
      let _ : Fintype N := Fintype.ofFinite N
      let _ : Fintype (Additive N) := Fintype.ofFinite (Additive N)
      let d' := Module.finrank (ZMod p') (Additive N)
      have hN_pow_d' : m = p' ^ d' := by
        have h1 : Fintype.card (Additive N) = (Fintype.card (ZMod p')) ^ d' :=
          Module.card_eq_pow_finrank (K := ZMod p') (V := Additive N)
        rw [ZMod.card] at h1
        have h2 : Fintype.card (Additive N) = m := by
          rw [Fintype.card_congr φN, Fintype.card_fin]
        exact h2.symm.trans h1
      have hd'1 : 1 ≤ d' := by
        by_contra h0; have : d' = 0 := by omega
        rw [this, pow_zero] at hN_pow_d'; omega
      obtain ⟨hp_eq, hd_eq⟩ := prime_pow_unique hp hp' hd1 hd'1 (hmeq.symm.trans hN_pow_d')
      subst hp_eq
      let bN := Module.finBasis (ZMod p) (Additive N)
      let eFinDim : (Fin d' → ZMod p) ≃ₗ[ZMod p] V :=
        { toFun := fun f i => f (i.cast hd_eq)
          invFun := fun f i => f (i.cast hd_eq.symm)
          left_inv := fun f => by funext i; simp
          right_inv := fun f => by funext i; simp
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let ψN : Additive N ≃ₗ[ZMod p] V := bN.equivFun.trans eFinDim
      let g : Equiv.Perm (Fin m) := eV.symm.trans (ψN.toEquiv.symm.trans φN)
      have hT_le_conj : T ≤ Afin.map (MulAut.conj g).toMonoidHom := by
        intro σ hσ
        let t : T := ⟨σ, hσ⟩
        obtain ⟨n, hn⟩ := hN_trans x₀ (t.1 x₀)
        let h : T := n.1⁻¹ * t
        have hhx₀ : h.1 x₀ = x₀ := by
          change n.1⁻¹.1 (t.1 x₀) = x₀
          rw [← hn]; change (n.1⁻¹ * n.1).1 x₀ = x₀; simp
        let conjAut : Additive N ≃ₗ[ZMod p] Additive N :=
          LinearEquiv.ofLinear
            { toFun := fun x => Additive.ofMul ⟨h * (Additive.toMul x).1 * h⁻¹,
                hN_norm.conj_mem (Additive.toMul x).1 (Additive.toMul x).2 h⟩
              map_add' := fun x y => by
                apply Additive.toMul.injective; apply Subtype.ext
                change h * ((Additive.toMul x).1 * (Additive.toMul y).1) * h⁻¹ =
                  (h * (Additive.toMul x).1 * h⁻¹) * (h * (Additive.toMul y).1 * h⁻¹)
                group
              map_smul' := fun c x => by
                dsimp
                let fAdd : Additive N →+ Additive N :=
                  { toFun := fun z => Additive.ofMul ⟨h * (Additive.toMul z).1 * h⁻¹,
                      hN_norm.conj_mem (Additive.toMul z).1 (Additive.toMul z).2 h⟩
                    map_zero' := by
                      apply Additive.toMul.injective; apply Subtype.ext
                      change h * 1 * h⁻¹ = 1; group
                    map_add' := fun a b => by
                      apply Additive.toMul.injective; apply Subtype.ext
                      change h * ((Additive.toMul a).1 * (Additive.toMul b).1) * h⁻¹ =
                        (h * (Additive.toMul a).1 * h⁻¹) * (h * (Additive.toMul b).1 * h⁻¹)
                      group }
                exact fAdd.map_nsmul c.val x }
            { toFun := fun x => Additive.ofMul ⟨h⁻¹ * (Additive.toMul x).1 * h,
                by simpa using hN_norm.conj_mem (Additive.toMul x).1 (Additive.toMul x).2 h⁻¹⟩
              map_add' := fun x y => by
                apply Additive.toMul.injective; apply Subtype.ext
                change h⁻¹ * ((Additive.toMul x).1 * (Additive.toMul y).1) * h =
                  (h⁻¹ * (Additive.toMul x).1 * h) * (h⁻¹ * (Additive.toMul y).1 * h)
                group
              map_smul' := fun c x => by
                dsimp
                let fAdd : Additive N →+ Additive N :=
                  { toFun := fun z => Additive.ofMul ⟨h⁻¹ * (Additive.toMul z).1 * h,
                      by simpa using hN_norm.conj_mem (Additive.toMul z).1 (Additive.toMul z).2 h⁻¹⟩
                    map_zero' := by
                      apply Additive.toMul.injective; apply Subtype.ext
                      change h⁻¹ * 1 * h = 1; group
                    map_add' := fun a b => by
                      apply Additive.toMul.injective; apply Subtype.ext
                      change h⁻¹ * ((Additive.toMul a).1 * (Additive.toMul b).1) * h =
                        (h⁻¹ * (Additive.toMul a).1 * h) * (h⁻¹ * (Additive.toMul b).1 * h)
                      group }
                exact fAdd.map_nsmul c.val x }
            (LinearMap.ext fun x => Additive.toMul.injective (Subtype.ext (by dsimp; group)))
            (LinearMap.ext fun x => Additive.toMul.injective (Subtype.ext (by dsimp; group)))
        let A_lin : V ≃ₗ[ZMod p] V := ψN.symm.trans (conjAut.trans ψN)
        let b_vec : V := ψN (Additive.ofMul n)
        let τV : Equiv.Perm V := Equiv.permCongr (ψN.toEquiv.symm.trans φN).symm σ
        have hτV_agl : τV ∈ aglSubgroup p d := by
          refine ⟨A_lin, b_vec, fun v => ?_⟩
          let u : Additive N := ψN.symm v
          have hu : ψN u = v := ψN.apply_symm_apply v
          have hact : σ (φN u) = φN (conjAut u + Additive.ofMul n) := by
            have htn : t = n.1 * h := by dsimp only [h]; group
            have hstep : (n.1 * h) * (Additive.toMul u).1 =
                (n.1 * (h * (Additive.toMul u).1 * h⁻¹)) * h := by group
            change t.1 ((Additive.toMul u).1.1 x₀) = _
            rw [htn]
            change ((n.1 * h) * (Additive.toMul u).1).1 x₀ = _
            rw [hstep]
            change (n.1 * (h * (Additive.toMul u).1 * h⁻¹)).1 (h.1 x₀) = _
            rw [hhx₀]
            have hcomm_eq : (Additive.toMul (conjAut u + Additive.ofMul n)).1 =
                n.1 * (h * (Additive.toMul u).1 * h⁻¹) := by
              have hc := hN_comm ⟨h * (Additive.toMul u).1 * h⁻¹,
                hN_norm.conj_mem (Additive.toMul u).1 (Additive.toMul u).2 h⟩ n
              exact congrArg Subtype.val hc
            change _ = (Additive.toMul (conjAut u + Additive.ofMul n)).1.1 x₀
            rw [hcomm_eq]
          change ψN (φN.symm (σ (φN u))) = ψN (conjAut u) + ψN (Additive.ofMul n)
          rw [hact, Equiv.symm_apply_apply, map_add]
        refine ⟨Equiv.permCongr eV τV, ⟨τV, hτV_agl, rfl⟩, ?_⟩
        apply Equiv.ext
        intro x
        change g ((Equiv.permCongr eV τV) (g⁻¹ x)) = σ x
        simp [g, τV, Equiv.permCongr_apply]
      let H_sub : Subgroup Afin := (T.comap (MulAut.conj g).toMonoidHom).subgroupOf Afin
      have hH_map : H_sub.map Afin.subtype = T.comap (MulAut.conj g).toMonoidHom := by
        rw [Subgroup.subgroupOf_map_subtype, inf_eq_left]
        intro x hx
        have hgx : (MulAut.conj g) x ∈ T := hx
        have hmem := hT_le_conj hgx
        rcases hmem with ⟨y, hy, hyx⟩
        have hxy : y = x := (MulAut.conj g).injective hyx
        exact hxy ▸ hy
      have hH_solv : Group.IsSolvable H_sub := by
        have e1 : H_sub ≃* T.comap (MulAut.conj g).toMonoidHom :=
          (H_sub.equivMapOfInjective Afin.subtype Afin.subtype_injective).trans
            (MulEquiv.subgroupCongr hH_map)
        have e2 : T.comap (MulAut.conj g).toMonoidHom ≃* T :=
          ((MulAut.conj g).subgroupMap (T.comap (MulAut.conj g).toMonoidHom)).trans
            (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective (MulAut.conj g).surjective T))
        exact Group.isSolvable_of_surjective (f := (e1.trans e2).symm.toMonoidHom)
          (e1.trans e2).symm.surjective
      refine ⟨H_sub.map Afin.subtype,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH_solv⟩), g, ?_⟩
      rw [hH_map, Subgroup.map_comap_eq_self_of_surjective (MulAut.conj g).surjective T]
  · refine ⟨∅, by simp, by simp, ?_⟩
    rintro T ⟨hTsolv, hTtrans, hTprim⟩
    exfalso
    apply hpd
    let _ : Group.IsSolvable T := hTsolv
    let x₀ : Fin m := ⟨0, by omega⟩
    let x₁ : Fin m := ⟨1, by omega⟩
    have hTnontriv : Nontrivial T := by
      obtain ⟨g, hg⟩ := hTtrans.exists_smul_eq x₀ x₁
      refine ⟨⟨g, 1, fun h1 => ?_⟩⟩
      rw [h1] at hg; have : (0 : ℕ) = 1 := congrArg Fin.val hg; omega
    obtain ⟨p', hp'_fact, N, hN_norm, hN_ne, hN_comm, hN_pow⟩ :=
      exists_normal_elem_abelian (G := T) hTnontriv
    have hp' : p'.Prime := hp'_fact.out
    let sN : Setoid (Fin m) := {
      r := fun x y => ∃ g : N, g.1.1 x = y
      iseqv := {
        refl := fun x => ⟨1, rfl⟩
        symm := fun {x y} ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg]; change (g⁻¹ * g).1.1 x = x; simp⟩
        trans := fun {x y z} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => ⟨g₂ * g₁, by
          change g₂.1.1 (g₁.1.1 x) = z; rw [h₁, h₂]⟩
      }
    }
    have hsN_inv : ∀ (g : T) (x y : Fin m), sN.r x y → sN.r (g.1 x) (g.1 y) := by
      intro g x y ⟨a, ha⟩
      refine ⟨⟨g * a.1 * g⁻¹, hN_norm.conj_mem a.1 a.2 g⟩, ?_⟩
      change g.1 (a.1.1 (g⁻¹.1 (g.1 x))) = g.1 y
      have hc : g⁻¹.1 (g.1 x) = x := by change (g⁻¹ * g).1 x = x; simp
      rw [hc, ha]
    have hsN_nondiag : ∃ x y : Fin m, x ≠ y ∧ sN.r x y := by
      have hexN : ∃ g : N, g ≠ 1 := by
        by_contra hall; push Not at hall; apply hN_ne
        rw [Subgroup.eq_bot_iff_forall]
        intro g hg; exact congrArg Subtype.val (hall ⟨g, hg⟩)
      obtain ⟨g, hgne⟩ := hexN
      have hperm_ne : g.1.1 ≠ 1 := fun h1 => hgne (Subtype.ext (Subtype.ext h1))
      have hex_x : ∃ x : Fin m, g.1.1 x ≠ x := by
        by_contra hall; push Not at hall; exact hperm_ne (Equiv.ext hall)
      obtain ⟨x, hx⟩ := hex_x
      exact ⟨x, g.1.1 x, hx.symm, g, rfl⟩
    have hN_trans : ∀ x y : Fin m, ∃ g : N, g.1.1 x = y := hTprim sN hsN_inv hsN_nondiag
    have hN_bij : Function.Bijective (fun g : N => g.1.1 x₀) := by
      refine ⟨?_, fun y => hN_trans x₀ y⟩
      intro g₁ g₂ heq
      dsimp only at heq
      let h : N := g₂⁻¹ * g₁
      have hhx₀ : h.1.1 x₀ = x₀ := by
        change g₂⁻¹.1.1 (g₁.1.1 x₀) = x₀
        rw [heq]; change (g₂⁻¹ * g₂).1.1 x₀ = x₀; simp
      have hh1 : h = 1 := by
        apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro y
        obtain ⟨k, hk⟩ := hN_trans x₀ y
        rw [← hk]
        change (h * k).1.1 x₀ = k.1.1 x₀
        rw [hN_comm h k]
        change k.1.1 (h.1.1 x₀) = k.1.1 x₀
        rw [hhx₀]
      exact (eq_of_inv_mul_eq_one hh1).symm
    let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := hN_comm }
    let _ : AddCommGroup (Additive N) := inferInstance
    have hAtors : ∀ x : Additive N, p' • x = 0 := fun x => hN_pow (Additive.toMul x)
    let _ : Module (ZMod p') (Additive N) := {
      smul := fun c x => c.val • x
      one_smul := fun x => by
        have h1 : (1 : ZMod p').val = 1 := ZMod.val_one p'
        change (1 : ZMod p').val • x = x; rw [h1, one_nsmul]
      mul_smul := fun c₁ c₂ x => by
        change (c₁ * c₂).val • x = c₁.val • (c₂.val • x)
        rw [ZMod.val_mul, ← mul_nsmul, mul_comm c₂.val c₁.val]
        have hmod : c₁.val * c₂.val = p' * (c₁.val * c₂.val / p') + (c₁.val * c₂.val % p') :=
          (Nat.div_add_mod _ _).symm
        conv_rhs => rw [hmod, add_nsmul, mul_comm p', mul_nsmul, hAtors, zero_add]
      smul_zero := fun c => smul_zero c.val
      smul_add := fun c x y => smul_add c.val x y
      add_smul := fun c₁ c₂ x => by
        change (c₁ + c₂).val • x = c₁.val • x + c₂.val • x
        rw [ZMod.val_add, ← add_nsmul]
        have hmod : c₁.val + c₂.val = p' * ((c₁.val + c₂.val) / p') + ((c₁.val + c₂.val) % p') :=
          (Nat.div_add_mod _ _).symm
        conv_rhs => rw [hmod, add_nsmul, mul_comm p', mul_nsmul, hAtors, zero_add]
      zero_smul := fun x => by
        change (0 : ZMod p').val • x = 0; rw [ZMod.val_zero, zero_nsmul]
    }
    let _ : Fintype N := Fintype.ofFinite N
    let _ : Fintype (Additive N) := Fintype.ofFinite (Additive N)
    let d' := Module.finrank (ZMod p') (Additive N)
    have hmeq' : m = p' ^ d' := by
      have h1 : Fintype.card (Additive N) = (Fintype.card (ZMod p')) ^ d' :=
        Module.card_eq_pow_finrank (K := ZMod p') (V := Additive N)
      rw [ZMod.card] at h1
      have h2 : Fintype.card (Additive N) = m := by
        rw [Fintype.card_congr (Additive.toMul.trans (Equiv.ofBijective _ hN_bij)), Fintype.card_fin]
      exact h2.symm.trans h1
    have hd'1 : 1 ≤ d' := by
      by_contra h0; have : d' = 0 := by omega
      rw [this, pow_zero] at hmeq'; omega
    exact ⟨p', d', hp', hd'1, hmeq'⟩

/- ### Part 3: Wreath product and transitive solvable covering family -/

private def wreathProdPerm {a b : ℕ} (A : Subgroup (Equiv.Perm (Fin b)))
    (B : Subgroup (Equiv.Perm (Fin a))) : Subgroup (Equiv.Perm (Fin a × Fin b)) where
  carrier := {σ | ∃ (τ : B) (α : Fin a → A), ∀ i y, σ (i, y) = (τ.1 i, (α i).1 y)}
  one_mem' := ⟨1, fun _ => 1, fun _ _ => rfl⟩
  mul_mem' := by
    rintro σ₁ σ₂ ⟨τ₁, α₁, h₁⟩ ⟨τ₂, α₂, h₂⟩
    refine ⟨τ₁ * τ₂, fun i => α₁ (τ₂.1 i) * α₂ i, fun i y => ?_⟩
    change σ₁ (σ₂ (i, y)) = _
    rw [h₂ i y, h₁ (τ₂.1 i) ((α₂ i).1 y)]
    rfl
  inv_mem' := by
    rintro σ ⟨τ, α, h⟩
    refine ⟨τ⁻¹, fun i => (α (τ⁻¹.1 i))⁻¹, fun i y => ?_⟩
    apply σ.injective
    have h1 : σ (σ⁻¹ (i, y)) = (i, y) := σ.apply_symm_apply (i, y)
    rw [h1, h (τ⁻¹.1 i) ((α (τ⁻¹.1 i))⁻¹.1 y)]
    apply Prod.ext
    · change i = (τ * τ⁻¹).1 i; simp
    · change y = (α (τ⁻¹.1 i) * (α (τ⁻¹.1 i))⁻¹).1 y; simp

private lemma wreathProdPerm_isSolvable {a b : ℕ} (hb : 1 ≤ b)
    (A : Subgroup (Equiv.Perm (Fin b))) (B : Subgroup (Equiv.Perm (Fin a)))
    (hA : Group.IsSolvable A) (hB : Group.IsSolvable B) :
    Group.IsSolvable (wreathProdPerm A B) := by
  let _ : Group.IsSolvable A := hA
  let _ : Group.IsSolvable B := hB
  let y₀ : Fin b := ⟨0, by omega⟩
  have hfst : ∀ (σ : wreathProdPerm A B) (i : Fin a),
      (σ.1 (i, y₀)).1 = σ.2.choose.1 i := fun σ i =>
    congrArg Prod.fst (σ.2.choose_spec.choose_spec i y₀)
  let π : wreathProdPerm A B →* B :=
    { toFun := fun σ => σ.2.choose
      map_one' := by
        apply Subtype.ext; apply Equiv.ext; intro i
        exact (hfst 1 i).symm
      map_mul' := fun σ₁ σ₂ => by
        apply Subtype.ext; apply Equiv.ext; intro i
        have h1 := σ₁.2.choose_spec.choose_spec (σ₂.2.choose.1 i)
          ((σ₂.2.choose_spec.choose i).1 y₀)
        have h2 := σ₂.2.choose_spec.choose_spec i y₀
        have h12 := (σ₁ * σ₂).2.choose_spec.choose_spec i y₀
        have hlhs : ((σ₁ * σ₂).1 (i, y₀)).1 = (σ₁.2.choose * σ₂.2.choose).1 i := by
          change (σ₁.1 (σ₂.1 (i, y₀))).1 = _
          rw [h2, h1]; rfl
        have hrhs : ((σ₁ * σ₂).1 (i, y₀)).1 = (σ₁ * σ₂).2.choose.1 i :=
          congrArg Prod.fst h12
        exact hrhs.symm.trans hlhs }
  have hker_solv : Group.IsSolvable π.ker := by
    let emb : π.ker →* (Fin a → A) :=
      { toFun := fun σ i => σ.1.2.choose_spec.choose i
        map_one' := by
          funext i; apply Subtype.ext; apply Equiv.ext; intro y
          have h1 := (1 : wreathProdPerm A B).2.choose_spec.choose_spec i y
          exact (congrArg Prod.snd h1).symm
        map_mul' := fun σ₁ σ₂ => by
          funext i; apply Subtype.ext; apply Equiv.ext; intro y
          have hτ₁ : σ₁.1.2.choose = 1 := σ₁.2
          have hτ₂ : σ₂.1.2.choose = 1 := σ₂.2
          have h1 := σ₁.1.2.choose_spec.choose_spec i ((σ₂.1.2.choose_spec.choose i).1 y)
          have h2 := σ₂.1.2.choose_spec.choose_spec i y
          have h12 := (σ₁.1 * σ₂.1).2.choose_spec.choose_spec i y
          have h2fst : (σ₂.1.1 (i, y)).1 = i :=
            (congrArg Prod.fst h2).trans (by change σ₂.1.2.choose.1 i = i; rw [hτ₂]; rfl)
          have h2snd : (σ₂.1.1 (i, y)).2 = (σ₂.1.2.choose_spec.choose i).1 y := congrArg Prod.snd h2
          have h2eq : σ₂.1.1 (i, y) = (i, (σ₂.1.2.choose_spec.choose i).1 y) :=
            Prod.ext h2fst h2snd
          have hlhs : ((σ₁.1 * σ₂.1).1 (i, y)).2 =
              ((σ₁.1.2.choose_spec.choose i) * (σ₂.1.2.choose_spec.choose i)).1 y := by
            change (σ₁.1.1 (σ₂.1.1 (i, y))).2 = _
            rw [h2eq, h1]; rfl
          have hrhs : ((σ₁.1 * σ₂.1).1 (i, y)).2 =
              ((σ₁.1 * σ₂.1).2.choose_spec.choose i).1 y :=
            congrArg Prod.snd h12
          exact hrhs.symm.trans hlhs }
    have hemb_inj : Function.Injective emb := by
      intro σ₁ σ₂ heq
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; rintro ⟨i, y⟩
      have hτ₁ : σ₁.1.2.choose = 1 := σ₁.2
      have hτ₂ : σ₂.1.2.choose = 1 := σ₂.2
      have h1 := σ₁.1.2.choose_spec.choose_spec i y
      have h2 := σ₂.1.2.choose_spec.choose_spec i y
      have hα : σ₁.1.2.choose_spec.choose i = σ₂.1.2.choose_spec.choose i := congrFun heq i
      apply Prod.ext
      · exact ((congrArg Prod.fst h1).trans (by change σ₁.1.2.choose.1 i = i; rw [hτ₁]; rfl)).trans
          ((congrArg Prod.fst h2).trans (by change σ₂.1.2.choose.1 i = i; rw [hτ₂]; rfl)).symm
      · exact (congrArg Prod.snd h1).trans ((congrArg (fun g : A => g.1 y) hα).trans
          (congrArg Prod.snd h2).symm)
    haveI : Group.IsSolvable (Fin a → A) := isSolvable_pi_fintype
    exact Group.isSolvable_of_isSolvable_injective hemb_inj
  haveI : Group.IsSolvable π.ker := hker_solv
  haveI : Group.IsSolvable (wreathProdPerm A B ⧸ π.ker) :=
    Group.isSolvable_of_surjective
      (f := (QuotientGroup.quotientKerEquivRange π).symm.toMonoidHom)
      (QuotientGroup.quotientKerEquivRange π).symm.surjective
  exact (Group.isSolvable_iff_subgroup_quotient π.ker).mpr ⟨inferInstance, inferInstance⟩

private lemma exists_trans_solv_family :
    ∀ m : ℕ, 1 ≤ m →
      ∃ F : Finset (Subgroup (Equiv.Perm (Fin m))),
        F.card ≤ 2 ^ (768 * m) ∧
        (∀ M ∈ F, Group.IsSolvable M) ∧
        ∀ T : Subgroup (Equiv.Perm (Fin m)),
          Group.IsSolvable T → MulAction.IsPretransitive T (Fin m) →
          ∃ M ∈ F, ∃ g : Equiv.Perm (Fin m), T ≤ M.map (MulAut.conj g).toMonoidHom := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases eq_or_lt_of_le hm with rfl | hm2
    · refine ⟨{⊤}, ?_, ?_, ?_⟩
      · simpa using (Nat.one_le_two_pow (n := 768))
      · intro M hM
        rw [Finset.mem_singleton.mp hM]
        haveI : Subsingleton (Equiv.Perm (Fin 1)) := ⟨fun a b => Equiv.ext fun x =>
          Subsingleton.elim _ _⟩
        exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
      · intro T _ _
        refine ⟨⊤, Finset.mem_singleton_self _, 1, ?_⟩
        intro x _; exact ⟨x, Subgroup.mem_top x, by simp⟩
    · obtain ⟨P, hPcard, hPsolv, hPcov⟩ := exists_prim_solv_family m hm2
      let divs : Finset ℕ := (Finset.Icc 2 (m - 1)).filter (· ∣ m)
      have hdiv_spec (a : ℕ) (ha : a ∈ divs) : 2 ≤ a ∧ 2 ≤ m / a ∧ a * (m / a) = m := by
        simp only [divs, Finset.mem_filter, Finset.mem_Icc] at ha
        rcases ha with ⟨⟨ha2, ham⟩, hdvd⟩
        have hmul : a * (m / a) = m := Nat.mul_div_cancel' hdvd
        have h0 : m / a ≠ 0 := fun h => by rw [h, mul_zero] at hmul; linarith
        have h1 : m / a ≠ 1 := fun h => by rw [h, mul_one] at hmul; omega
        have hb2 : 2 ≤ m / a := by
          cases hq : m / a with
          | zero => exact absurd hq h0
          | succ k =>
            cases k with
            | zero => exact absurd hq h1
            | succ k' => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))
        exact ⟨ha2, hb2, hmul⟩
      have hIH_A : ∀ a : ℕ, 2 ≤ a → a < m → a ∣ m →
          ∃ Fa : Finset (Subgroup (Equiv.Perm (Fin (m / a)))),
            Fa.card ≤ 2 ^ (768 * (m / a)) ∧
            (∀ M ∈ Fa, Group.IsSolvable M) ∧
            ∀ T : Subgroup (Equiv.Perm (Fin (m / a))),
              Group.IsSolvable T → MulAction.IsPretransitive T (Fin (m / a)) →
              ∃ M ∈ Fa, ∃ g : Equiv.Perm (Fin (m / a)), T ≤ M.map (MulAut.conj g).toMonoidHom := by
        intro a ha2 ham hdvd
        have hmul : a * (m / a) = m := Nat.mul_div_cancel' hdvd
        have hblt : m / a < m := Nat.div_lt_self (by omega) ha2
        have h0 : m / a ≠ 0 := fun h => by rw [h, mul_zero] at hmul; linarith
        have hb1 : 1 ≤ m / a := Nat.pos_of_ne_zero h0
        exact ih (m / a) hblt hb1
      have hIH_B : ∀ a : ℕ, 2 ≤ a →
          ∃ Pb : Finset (Subgroup (Equiv.Perm (Fin a))),
            Pb.card ≤ 2 ^ (256 * a) ∧
            (∀ M ∈ Pb, Group.IsSolvable M) ∧
            ∀ T : Subgroup (Equiv.Perm (Fin a)), IsPrimSolv a T →
              ∃ M ∈ Pb, ∃ g : Equiv.Perm (Fin a), T ≤ M.map (MulAut.conj g).toMonoidHom :=
        fun a ha2 => exists_prim_solv_family a ha2
      let Fa (a : ℕ) : Finset (Subgroup (Equiv.Perm (Fin (m / a)))) :=
        if h : a ∈ divs then
          (hIH_A a (hdiv_spec a h).1 (by simp only [divs, Finset.mem_filter, Finset.mem_Icc] at h; omega)
            (Finset.mem_filter.mp h).2).choose
        else ∅
      let Pb (a : ℕ) : Finset (Subgroup (Equiv.Perm (Fin a))) :=
        if h : a ∈ divs then (hIH_B a (hdiv_spec a h).1).choose else ∅
      let eProd (a : ℕ) (h : a ∈ divs) : Fin a × Fin (m / a) ≃ Fin m :=
        Fintype.equivFinOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          (hdiv_spec a h).2.2])
      let piece (a : ℕ) : Finset (Subgroup (Equiv.Perm (Fin m))) :=
        if h : a ∈ divs then
          ((Fa a) ×ˢ (Pb a)).image fun p =>
            (wreathProdPerm p.1 p.2).map (Equiv.permCongrHom (eProd a h)).toMonoidHom
        else ∅
      let F : Finset (Subgroup (Equiv.Perm (Fin m))) := P ∪ divs.biUnion piece
      refine ⟨F, ?_, ?_, ?_⟩
      · have hpiece_card (a : ℕ) (h : a ∈ divs) : (piece a).card ≤ 2 ^ (512 * m) := by
          dsimp only [piece]
          rw [dif_pos h]
          have hspec := hdiv_spec a h
          have hAcard : (Fa a).card ≤ 2 ^ (768 * (m / a)) := by
            dsimp only [Fa]; rw [dif_pos h]
            exact (hIH_A a hspec.1 (by simp only [divs, Finset.mem_filter, Finset.mem_Icc] at h; omega)
              (Finset.mem_filter.mp h).2).choose_spec.1
          have hBcard : (Pb a).card ≤ 2 ^ (256 * a) := by
            dsimp only [Pb]; rw [dif_pos h]
            exact (hIH_B a hspec.1).choose_spec.1
          have ha_half : 2 * a ≤ m := by nlinarith [hspec.2.1, hspec.2.2]
          have hb_half : 2 * (m / a) ≤ m := by nlinarith [hspec.1, hspec.2.2]
          have hexp : 768 * (m / a) + 256 * a ≤ 512 * m := by omega
          calc (((Fa a) ×ˢ (Pb a)).image _).card
              ≤ ((Fa a) ×ˢ (Pb a)).card := Finset.card_image_le
            _ = (Fa a).card * (Pb a).card := Finset.card_product _ _
            _ ≤ 2 ^ (768 * (m / a)) * 2 ^ (256 * a) := Nat.mul_le_mul hAcard hBcard
            _ = 2 ^ (768 * (m / a) + 256 * a) := (pow_add 2 _ _).symm
            _ ≤ 2 ^ (512 * m) := Nat.pow_le_pow_right (by decide) hexp
        have hdivs_card : divs.card ≤ m := by
          calc divs.card ≤ (Finset.Icc 2 (m - 1)).card := Finset.card_filter_le _ _
            _ ≤ m := by rw [Nat.card_Icc]; omega
        have hbiU : (divs.biUnion piece).card ≤ m * 2 ^ (512 * m) := by
          calc (divs.biUnion piece).card ≤ ∑ a ∈ divs, (piece a).card := Finset.card_biUnion_le
            _ ≤ ∑ _a ∈ divs, 2 ^ (512 * m) := Finset.sum_le_sum hpiece_card
            _ = divs.card * 2 ^ (512 * m) := by simp
            _ ≤ m * 2 ^ (512 * m) := Nat.mul_le_mul_right _ hdivs_card
        have hm1_le : m + 1 ≤ 2 ^ m := by
          have : m < 2 ^ m := Nat.lt_two_pow_self; omega
        calc F.card ≤ P.card + (divs.biUnion piece).card := Finset.card_union_le _ _
          _ ≤ 2 ^ (256 * m) + m * 2 ^ (512 * m) := Nat.add_le_add hPcard hbiU
          _ ≤ 1 * 2 ^ (512 * m) + m * 2 ^ (512 * m) := by
              rw [one_mul]
              exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _
          _ = (m + 1) * 2 ^ (512 * m) := by ring
          _ ≤ 2 ^ m * 2 ^ (512 * m) := Nat.mul_le_mul_right _ hm1_le
          _ = 2 ^ (513 * m) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (768 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      · intro M hM
        rcases Finset.mem_union.mp hM with hMP | hMbiU
        · exact hPsolv M hMP
        · obtain ⟨a, ha, hMa⟩ := Finset.mem_biUnion.mp hMbiU
          dsimp only [piece] at hMa
          rw [dif_pos ha] at hMa
          obtain ⟨⟨A, B⟩, hAB, rfl⟩ := Finset.mem_image.mp hMa
          rcases Finset.mem_product.mp hAB with ⟨hA, hB⟩
          have hspec := hdiv_spec a ha
          have hAsolv : Group.IsSolvable A := by
            dsimp only [Fa] at hA; rw [dif_pos ha] at hA
            exact (hIH_A a hspec.1 (by simp only [divs, Finset.mem_filter, Finset.mem_Icc] at ha; omega)
              (Finset.mem_filter.mp ha).2).choose_spec.2.1 A hA
          have hBsolv : Group.IsSolvable B := by
            dsimp only [Pb] at hB; rw [dif_pos ha] at hB
            exact (hIH_B a hspec.1).choose_spec.2.1 B hB
          haveI : Group.IsSolvable (wreathProdPerm A B) :=
            wreathProdPerm_isSolvable (by omega) A B hAsolv hBsolv
          let eW := (Equiv.permCongrHom (eProd a ha)).subgroupMap (wreathProdPerm A B)
          exact Group.isSolvable_of_surjective (f := eW.toMonoidHom) eW.surjective
      · intro T hTsolv hTtrans
        let _ : Group.IsSolvable T := hTsolv
        by_cases hprim : IsPrimSolv m T
        · obtain ⟨M, hMP, g, hg⟩ := hPcov T hprim
          exact ⟨M, Finset.mem_union_left _ hMP, g, hg⟩
        · have himp : ∃ s : Setoid (Fin m),
              (∀ (g : T) (x y : Fin m), s.r x y → s.r (g.1 x) (g.1 y)) ∧
              (∃ x y : Fin m, x ≠ y ∧ s.r x y) ∧
              (∃ u v : Fin m, ¬ s.r u v) := by
            by_contra hnone
            apply hprim
            refine ⟨hTsolv, hTtrans, fun s hinv hnd u v => ?_⟩
            by_contra hnuv
            exact hnone ⟨s, hinv, hnd, u, v, hnuv⟩
          let Good (a : ℕ) : Prop :=
            ∃ s : Setoid (Fin m),
              (∀ (g : T) (x y : Fin m), s.r x y → s.r (g.1 x) (g.1 y)) ∧
              (∃ x y : Fin m, x ≠ y ∧ s.r x y) ∧
              (∃ u v : Fin m, ¬ s.r u v) ∧
              Fintype.card (Quotient s) = a
          have hexGood : ∃ a : ℕ, Good a := by
            obtain ⟨s, h1, h2, h3⟩ := himp
            exact ⟨Fintype.card (Quotient s), s, h1, h2, h3, rfl⟩
          let a := Nat.find hexGood
          obtain ⟨s, hs_inv, ⟨x₁, x₂, hxne, hxs⟩, ⟨u₁, u₂, hu_ns⟩, hQcard⟩ := Nat.find_spec hexGood
          have ha_min : ∀ a' < a, ¬ Good a' := fun a' ha' => Nat.find_min hexGood ha'
          let _ : Setoid (Fin m) := s
          let Q := Quotient s
          have hQcard' : Fintype.card Q = a := hQcard
          have ha2 : 2 ≤ a := by
            rw [← hQcard']
            exact Fintype.one_lt_card_iff.mpr ⟨⟦u₁⟧, ⟦u₂⟧, fun h => hu_ns (Quotient.exact h)⟩
          let eQ : Q ≃ Fin a := Fintype.equivFinOfCardEq hQcard'
          let Blk (q : Q) := {x : Fin m // (⟦x⟧ : Q) = q}
          let b := Fintype.card (Blk ⟦x₁⟧)
          have hBlk_card : ∀ q : Q, Fintype.card (Blk q) = b := by
            intro q
            refine Quotient.inductionOn' q fun y => ?_
            obtain ⟨g, hg⟩ := hTtrans.exists_smul_eq x₁ y
            let e : Blk ⟦x₁⟧ ≃ Blk ⟦y⟧ :=
              { toFun := fun z => ⟨g.1 z.1, Quotient.sound (hg ▸ hs_inv g z.1 x₁ (Quotient.exact z.2))⟩
                invFun := fun z => ⟨g⁻¹.1 z.1, by
                  have hinv : g⁻¹.1 y = x₁ := by
                    rw [← hg]; change (g⁻¹ * g).1 x₁ = x₁; simp
                  exact Quotient.sound (hinv ▸ hs_inv g⁻¹ z.1 y (Quotient.exact z.2))⟩
                left_inv := fun z => Subtype.ext (by change (g⁻¹ * g).1 z.1 = z.1; simp)
                right_inv := fun z => Subtype.ext (by change (g * g⁻¹).1 z.1 = z.1; simp) }
            exact (Fintype.card_congr e).symm
          have hb2 : 2 ≤ b := by
            exact Fintype.one_lt_card_iff.mpr
              ⟨⟨x₁, rfl⟩, ⟨x₂, Quotient.sound (s.symm hxs)⟩, fun h => hxne (congrArg Subtype.val h)⟩
          have hab : a * b = m := by
            have e : Fin m ≃ Σ q : Q, Blk q :=
              { toFun := fun x => ⟨⟦x⟧, ⟨x, rfl⟩⟩
                invFun := fun p => p.2.1
                left_inv := fun _ => rfl
                right_inv := fun ⟨q, ⟨x, hx⟩⟩ => by subst hx; rfl }
            have hc := Fintype.card_congr e
            rw [Fintype.card_fin, Fintype.card_sigma] at hc
            simp only [hBlk_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hc
            rw [hQcard'] at hc
            exact hc.symm
          have ha_mem : a ∈ divs := by
            simp only [divs, Finset.mem_filter, Finset.mem_Icc]
            have halt : a < m := by nlinarith
            exact ⟨⟨ha2, by omega⟩, ⟨b, hab.symm⟩⟩
          have hb_eq : b = m / a := by
            have := (hdiv_spec a ha_mem).2.2
            nlinarith
          let actQ (g : T) : Equiv.Perm Q :=
            { toFun := Quotient.map' g.1 (hs_inv g)
              invFun := Quotient.map' g⁻¹.1 (hs_inv g⁻¹)
              left_inv := fun q => Quotient.inductionOn' q fun x => by
                change ⟦g⁻¹.1 (g.1 x)⟧ = ⟦x⟧
                have : g⁻¹.1 (g.1 x) = x := by change (g⁻¹ * g).1 x = x; simp
                rw [this]
              right_inv := fun q => Quotient.inductionOn' q fun x => by
                change ⟦g.1 (g⁻¹.1 x)⟧ = ⟦x⟧
                have : g.1 (g⁻¹.1 x) = x := by change (g * g⁻¹).1 x = x; simp
                rw [this] }
          let ψQ : T →* Equiv.Perm (Fin a) :=
            (Equiv.permCongrHom eQ).toMonoidHom.comp
              { toFun := actQ
                map_one' := Equiv.ext fun q => Quotient.inductionOn' q fun _ => rfl
                map_mul' := fun _ _ => Equiv.ext fun q => Quotient.inductionOn' q fun _ => rfl }
          let TQ : Subgroup (Equiv.Perm (Fin a)) := ψQ.range
          have hTQ_prim : IsPrimSolv a TQ := by
            refine ⟨Group.isSolvable_of_surjective ψQ.rangeRestrict_surjective, ?_, ?_⟩
            · constructor
              intro i₁ i₂
              obtain ⟨y₁, hy₁⟩ := Quotient.exists_rep (eQ.symm i₁)
              obtain ⟨y₂, hy₂⟩ := Quotient.exists_rep (eQ.symm i₂)
              obtain ⟨g, hg⟩ := hTtrans.exists_smul_eq y₁ y₂
              refine ⟨ψQ.rangeRestrict g, ?_⟩
              change eQ (actQ g (eQ.symm i₁)) = i₂
              rw [← hy₁]
              change eQ ⟦g.1 y₁⟧ = i₂
              change g.1 y₁ = y₂ at hg
              rw [hg, hy₂, Equiv.apply_symm_apply]
            · intro sQ hsQ_inv ⟨i₁, i₂, hine, hi_rel⟩ j₁ j₂
              by_contra hnj
              let s' : Setoid (Fin m) :=
                { r := fun x y => sQ.r (eQ ⟦x⟧) (eQ ⟦y⟧)
                  iseqv := {
                    refl := fun x => sQ.refl _
                    symm := fun h => sQ.symm h
                    trans := fun h₁ h₂ => sQ.trans h₁ h₂
                  } }
              have hs'_inv : ∀ (g : T) (x y : Fin m), s'.r x y → s'.r (g.1 x) (g.1 y) := by
                intro g x y hxy
                have hact := hsQ_inv (ψQ.rangeRestrict g) (eQ ⟦x⟧) (eQ ⟦y⟧) hxy
                have hstep (u : Fin m) : (ψQ.rangeRestrict g).1 (eQ ⟦u⟧) = eQ ⟦g.1 u⟧ := by
                  change (Equiv.permCongr eQ (actQ g)) (eQ ⟦u⟧) = eQ ⟦g.1 u⟧
                  simp [Equiv.permCongr_apply, actQ]
                rw [hstep x, hstep y] at hact
                exact hact
              have hs'_nd : ∃ x y : Fin m, x ≠ y ∧ s'.r x y := by
                refine ⟨x₁, x₂, hxne, ?_⟩
                change sQ.r (eQ ⟦x₁⟧) (eQ ⟦x₂⟧)
                have hq : (⟦x₁⟧ : Q) = ⟦x₂⟧ := Quotient.sound hxs
                rw [hq]
              have hs'_nt : ∃ u v : Fin m, ¬ s'.r u v := by
                obtain ⟨v₁, hv₁⟩ := Quotient.exists_rep (eQ.symm j₁)
                obtain ⟨v₂, hv₂⟩ := Quotient.exists_rep (eQ.symm j₂)
                refine ⟨v₁, v₂, ?_⟩
                change ¬ sQ.r (eQ ⟦v₁⟧) (eQ ⟦v₂⟧)
                rw [hv₁, hv₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                exact hnj
              have hcard_lt : Fintype.card (Quotient s') < a := by
                let qmap : Fin a → Quotient s' := fun i =>
                  Quotient.mk s' (Quotient.exists_rep (eQ.symm i)).choose
                have hqsurj : Function.Surjective qmap := by
                  intro z
                  refine Quotient.inductionOn' z fun x => ?_
                  refine ⟨eQ ⟦x⟧, Quotient.sound ?_⟩
                  change sQ.r (eQ ⟦(Quotient.exists_rep (eQ.symm (eQ ⟦x⟧))).choose⟧) (eQ ⟦x⟧)
                  rw [(Quotient.exists_rep (eQ.symm (eQ ⟦x⟧))).choose_spec,
                    Equiv.symm_apply_apply]
                have hq_not_inj : ¬ Function.Injective qmap := by
                  intro hinj
                  have heq : qmap i₁ = qmap i₂ := by
                    apply Quotient.sound
                    change sQ.r (eQ ⟦(Quotient.exists_rep (eQ.symm i₁)).choose⟧)
                      (eQ ⟦(Quotient.exists_rep (eQ.symm i₂)).choose⟧)
                    rw [(Quotient.exists_rep (eQ.symm i₁)).choose_spec,
                      (Quotient.exists_rep (eQ.symm i₂)).choose_spec,
                      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
                    exact hi_rel
                  exact hine (hinj heq)
                have hle : Fintype.card (Quotient s') ≤ Fintype.card (Fin a) :=
                  Fintype.card_le_of_surjective qmap hqsurj
                have hne : Fintype.card (Quotient s') ≠ Fintype.card (Fin a) := by
                  intro hcard_eq
                  have hbij : Function.Bijective qmap :=
                    (Fintype.bijective_iff_surjective_and_card qmap).mpr ⟨hqsurj, hcard_eq.symm⟩
                  exact hq_not_inj hbij.1
                rw [Fintype.card_fin] at hle hne
                omega
              exact ha_min (Fintype.card (Quotient s')) hcard_lt ⟨s', hs'_inv, hs'_nd, hs'_nt, rfl⟩
          have hBex : ∃ B ∈ Pb a, ∃ gB : Equiv.Perm (Fin a),
              TQ ≤ B.map (MulAut.conj gB).toMonoidHom := by
            have hspec := (hIH_B a ha2).choose_spec
            have hPb_eq : Pb a = (hIH_B a ha2).choose := by dsimp only [Pb]; rw [dif_pos ha_mem]
            obtain ⟨B, hB, gB, hle⟩ := hspec.2.2 TQ hTQ_prim
            exact ⟨B, hPb_eq.symm ▸ hB, gB, hle⟩
          obtain ⟨B, hBP, gB, hTQ_le⟩ := hBex
          let q₀ : Q := ⟦x₁⟧
          let Stab : Subgroup T :=
            { carrier := {g : T | actQ g q₀ = q₀}
              one_mem' := rfl
              mul_mem' := fun {g₁ g₂} h₁ h₂ => by
                change actQ g₁ (actQ g₂ q₀) = q₀; rw [h₂, h₁]
              inv_mem' := fun {g} hg => by
                change actQ g⁻¹ q₀ = q₀
                have h1 := congrArg (actQ g⁻¹) hg
                exact h1.symm.trans ((actQ g).symm_apply_apply q₀) }
          let eB₀ : Blk q₀ ≃ Fin (m / a) := Fintype.equivFinOfCardEq (by rw [← hb_eq])
          have hStab_inv (g : Stab) (z : Blk q₀) : (⟦g.1.1 z.1⟧ : Q) = q₀ := by
            have h1 : actQ g.1 ⟦z.1⟧ = q₀ := by rw [z.2]; exact g.2
            exact h1
          let ρStab : Stab →* Equiv.Perm (Fin (m / a)) :=
            (Equiv.permCongrHom eB₀).toMonoidHom.comp
              { toFun := fun g =>
                  { toFun := fun z => ⟨g.1.1 z.1, hStab_inv g z⟩
                    invFun := fun z => ⟨g⁻¹.1.1 z.1, hStab_inv g⁻¹ z⟩
                    left_inv := fun z => Subtype.ext (by change (g⁻¹ * g).1.1 z.1 = z.1; simp)
                    right_inv := fun z => Subtype.ext (by change (g * g⁻¹).1.1 z.1 = z.1; simp) }
                map_one' := Equiv.ext fun _ => Subtype.ext rfl
                map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
          let TA : Subgroup (Equiv.Perm (Fin (m / a))) := ρStab.range
          have hTA_solv : Group.IsSolvable TA :=
            Group.isSolvable_of_surjective ρStab.rangeRestrict_surjective
          have hTA_trans : MulAction.IsPretransitive TA (Fin (m / a)) := by
            constructor
            intro y₁ y₂
            let z₁ : Blk q₀ := eB₀.symm y₁
            let z₂ : Blk q₀ := eB₀.symm y₂
            obtain ⟨g, hg⟩ := hTtrans.exists_smul_eq z₁.1 z₂.1
            have hgStab : g ∈ Stab := by
              change actQ g q₀ = q₀
              conv_lhs => rw [← z₁.2]
              change ⟦g.1 z₁.1⟧ = q₀
              change g.1 z₁.1 = z₂.1 at hg
              rw [hg]; exact z₂.2
            refine ⟨ρStab.rangeRestrict ⟨g, hgStab⟩, ?_⟩
            change (Equiv.permCongr eB₀ _) y₁ = y₂
            simp only [Equiv.permCongr_apply, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
            have hz : (⟨g.1 z₁.1, hStab_inv ⟨g, hgStab⟩ z₁⟩ : Blk q₀) = z₂ := Subtype.ext hg
            change eB₀ ⟨g.1 z₁.1, hStab_inv ⟨g, hgStab⟩ z₁⟩ = y₂
            rw [hz]
            exact eB₀.apply_symm_apply y₂
          have hAex : ∃ A ∈ Fa a, ∃ gA : Equiv.Perm (Fin (m / a)),
              TA ≤ A.map (MulAut.conj gA).toMonoidHom := by
            have hspec := (hIH_A a ha2 (by simp only [divs, Finset.mem_filter, Finset.mem_Icc] at ha_mem; omega)
              (Finset.mem_filter.mp ha_mem).2).choose_spec
            have hFa_eq : Fa a = (hIH_A a ha2 (by simp only [divs, Finset.mem_filter, Finset.mem_Icc] at ha_mem; omega)
              (Finset.mem_filter.mp ha_mem).2).choose := by dsimp only [Fa]; rw [dif_pos ha_mem]
            obtain ⟨A, hA, gA, hle⟩ := hspec.2.2 TA hTA_solv hTA_trans
            exact ⟨A, hFa_eq.symm ▸ hA, gA, hle⟩
          obtain ⟨A, hAFa, gA, hTA_le⟩ := hAex
          have hrepQ : ∀ i : Fin a, ∃ t : T, actQ t q₀ = eQ.symm (gB i) := by
            intro i
            obtain ⟨y, hy⟩ := Quotient.exists_rep (eQ.symm (gB i))
            obtain ⟨t, ht⟩ := hTtrans.exists_smul_eq x₁ y
            refine ⟨t, ?_⟩
            change ⟦t.1 x₁⟧ = eQ.symm (gB i)
            change t.1 x₁ = y at ht
            rw [ht, hy]
          choose tRep htRep using hrepQ
          let eKK : Fin a × Fin (m / a) ≃ Fin m :=
            { toFun := fun p => (tRep p.1).1 (eB₀.symm (gA p.2)).1
              invFun := fun x =>
                let i : Fin a := gB⁻¹ (eQ ⟦x⟧)
                have hxB : (⟦(tRep i)⁻¹.1 x⟧ : Q) = q₀ := by
                  have h1 : actQ (tRep i) q₀ = ⟦x⟧ := by
                    rw [htRep i]
                    have hgbi : gB i = eQ ⟦x⟧ := gB.apply_symm_apply (eQ ⟦x⟧)
                    rw [hgbi, Equiv.symm_apply_apply]
                  have h2 := congrArg (actQ (tRep i)⁻¹) h1
                  have hcancel : actQ (tRep i)⁻¹ (actQ (tRep i) q₀) = q₀ :=
                    (actQ (tRep i)).symm_apply_apply q₀
                  rw [hcancel] at h2
                  exact h2.symm
                (i, gA⁻¹ (eB₀ ⟨(tRep i)⁻¹.1 x, hxB⟩))
              left_inv := fun ⟨i, y⟩ => by
                dsimp only
                have hq : (⟦(tRep i).1 (eB₀.symm (gA y)).1⟧ : Q) = eQ.symm (gB i) := by
                  have h1 : actQ (tRep i) ⟦(eB₀.symm (gA y)).1⟧ = actQ (tRep i) q₀ := by
                    rw [(eB₀.symm (gA y)).2]
                  exact h1.trans (htRep i)
                have hi : gB⁻¹ (eQ ⟦(tRep i).1 (eB₀.symm (gA y)).1⟧) = i := by
                  rw [hq, Equiv.apply_symm_apply]; exact gB.symm_apply_apply i
                refine Prod.ext hi ?_
                have hsub : ∀ (i' : Fin a) (hii : i' = i) (hB' : (⟦(tRep i')⁻¹.1 ((tRep i).1 (eB₀.symm (gA y)).1)⟧ : Q) = q₀),
                    gA⁻¹ (eB₀ ⟨(tRep i')⁻¹.1 ((tRep i).1 (eB₀.symm (gA y)).1), hB'⟩) = y := by
                  intro i' hii hB'
                  subst hii
                  have hcancel : (tRep i')⁻¹.1 ((tRep i').1 (eB₀.symm (gA y)).1) = (eB₀.symm (gA y)).1 := by
                    change ((tRep i')⁻¹ * tRep i').1 _ = _; simp
                  have hzeq : (⟨(tRep i')⁻¹.1 ((tRep i').1 (eB₀.symm (gA y)).1), hB'⟩ : Blk q₀) =
                      eB₀.symm (gA y) := Subtype.ext hcancel
                  rw [hzeq, Equiv.apply_symm_apply]
                  exact gA.symm_apply_apply y
                exact hsub _ hi _
              right_inv := fun x => by
                dsimp only
                let i : Fin a := gB⁻¹ (eQ ⟦x⟧)
                have hxB : (⟦(tRep i)⁻¹.1 x⟧ : Q) = q₀ := by
                  have h1 : actQ (tRep i) q₀ = ⟦x⟧ := by
                    rw [htRep i]
                    have hgbi : gB i = eQ ⟦x⟧ := gB.apply_symm_apply (eQ ⟦x⟧)
                    rw [hgbi, Equiv.symm_apply_apply]
                  have h2 := congrArg (actQ (tRep i)⁻¹) h1
                  have hcancel : actQ (tRep i)⁻¹ (actQ (tRep i) q₀) = q₀ :=
                    (actQ (tRep i)).symm_apply_apply q₀
                  rw [hcancel] at h2
                  exact h2.symm
                have h1 : gA (gA⁻¹ (eB₀ ⟨(tRep i)⁻¹.1 x, hxB⟩)) = eB₀ ⟨(tRep i)⁻¹.1 x, hxB⟩ :=
                  gA.apply_symm_apply _
                rw [h1, Equiv.symm_apply_apply]
                change (tRep i * (tRep i)⁻¹).1 x = x; simp }
          let M : Subgroup (Equiv.Perm (Fin m)) :=
            (wreathProdPerm A B).map (Equiv.permCongrHom (eProd a ha_mem)).toMonoidHom
          have hMF : M ∈ F := by
            apply Finset.mem_union_right
            apply Finset.mem_biUnion.mpr
            refine ⟨a, ha_mem, ?_⟩
            dsimp only [piece]
            rw [dif_pos ha_mem]
            exact Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨hAFa, hBP⟩, rfl⟩
          let g : Equiv.Perm (Fin m) := (eProd a ha_mem).symm.trans eKK
          refine ⟨M, hMF, g, ?_⟩
          intro σ hσ
          let t : T := ⟨σ, hσ⟩
          have hψ_mem : ψQ t ∈ B.map (MulAut.conj gB).toMonoidHom := hTQ_le ⟨t, rfl⟩
          obtain ⟨τB, hτB, hτB_eq⟩ := hψ_mem
          have hτ_act (i : Fin a) : actQ t (eQ.symm (gB i)) = eQ.symm (gB (τB i)) := by
            have h1 : ψQ t (gB i) = gB (τB i) := by
              rw [← hτB_eq]; change gB (τB (gB⁻¹ (gB i))) = _; simp
            have h2 := congrArg eQ.symm h1
            simpa [ψQ, Equiv.permCongrHom, Equiv.permCongr_apply] using h2
          let s_elem (i : Fin a) : Stab :=
            ⟨(tRep (τB i))⁻¹ * t * tRep i, by
              change actQ ((tRep (τB i))⁻¹ * t * tRep i) q₀ = q₀
              have h1 : actQ (tRep i) q₀ = eQ.symm (gB i) := htRep i
              have h2 : actQ t (eQ.symm (gB i)) = eQ.symm (gB (τB i)) := hτ_act i
              have h3 : actQ (tRep (τB i)) q₀ = eQ.symm (gB (τB i)) := htRep (τB i)
              change actQ (tRep (τB i))⁻¹ (actQ t (actQ (tRep i) q₀)) = q₀
              rw [h1, h2, ← h3]
              exact (actQ (tRep (τB i))).symm_apply_apply q₀⟩
          have hα_mem (i : Fin a) : ρStab (s_elem i) ∈ A.map (MulAut.conj gA).toMonoidHom :=
            hTA_le ⟨s_elem i, rfl⟩
          choose αA hαA hαA_eq using hα_mem
          let τProd : Equiv.Perm (Fin a × Fin (m / a)) := Equiv.permCongr eKK.symm σ
          have hτProd_mem : τProd ∈ wreathProdPerm A B := by
            refine ⟨⟨τB, hτB⟩, fun i => ⟨αA i, hαA i⟩, fun i y => ?_⟩
            apply eKK.injective
            have hτe : eKK (τProd (i, y)) = σ (eKK (i, y)) := by
              dsimp only [τProd]
              rw [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
            rw [hτe]
            have hα_apply : ρStab (s_elem i) (gA y) = gA (αA i y) := by
              rw [← hαA_eq i]; change gA (αA i (gA⁻¹ (gA y))) = _; simp
            have hstep : (s_elem i).1.1 (eB₀.symm (gA y)).1 = (eB₀.symm (gA (αA i y))).1 := by
              have h1 := congrArg eB₀.symm hα_apply
              have h2 : eB₀.symm (ρStab (s_elem i) (gA y)) =
                  ⟨(s_elem i).1.1 (eB₀.symm (gA y)).1, hStab_inv (s_elem i) (eB₀.symm (gA y))⟩ := by
                simp [ρStab, Equiv.permCongrHom, Equiv.permCongr_apply]
              rw [h2] at h1
              exact congrArg Subtype.val h1
            have hmul : (tRep (τB i)).1 ((s_elem i).1.1 (eB₀.symm (gA y)).1) =
                σ ((tRep i).1 (eB₀.symm (gA y)).1) := by
              change (tRep (τB i) * ((tRep (τB i))⁻¹ * t * tRep i)).1 _ = (t * tRep i).1 _
              congr 1; group
            change σ ((tRep i).1 (eB₀.symm (gA y)).1) = (tRep (τB i)).1 (eB₀.symm (gA (αA i y))).1
            rw [← hstep, hmul]
          refine ⟨Equiv.permCongr (eProd a ha_mem) τProd, ⟨τProd, hτProd_mem, rfl⟩, ?_⟩
          apply Equiv.ext
          intro x
          change g ((Equiv.permCongr (eProd a ha_mem) τProd) (g⁻¹ x)) = σ x
          simp [g, τProd, Equiv.permCongr_apply]

/- ### Part 4: All solvable subgroups via Composition n -/

private def sigmaBlockHom {ι : Type*} {d : ι → ℕ} (M : ∀ i : ι, Subgroup (Equiv.Perm (Fin (d i)))) :
    (∀ i : ι, M i) →* Equiv.Perm (Σ i : ι, Fin (d i)) where
  toFun f :=
    { toFun := fun p => ⟨p.1, (f p.1).1 p.2⟩
      invFun := fun p => ⟨p.1, (f p.1)⁻¹.1 p.2⟩
      left_inv := fun ⟨i, k⟩ => by
        dsimp only
        congr 1
        change ((f i)⁻¹ * f i).1 k = k; simp
      right_inv := fun ⟨i, k⟩ => by
        dsimp only
        congr 1
        change (f i * (f i)⁻¹).1 k = k; simp }
  map_one' := Equiv.ext fun ⟨_, _⟩ => rfl
  map_mul' := fun _ _ => Equiv.ext fun ⟨_, _⟩ => rfl

private theorem solvable_covering_family :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1.H3 := by
  refine ⟨769, by norm_num, ?_⟩
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨{⊤}, ?_, ?_, ?_⟩
    · simp
    · intro M hM
      rw [Finset.mem_singleton.mp hM]
      have : Subsingleton (Equiv.Perm (Fin 0)) := ⟨fun a b => Equiv.ext fun x => Fin.elim0 x⟩
      exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
    · intro H _
      refine ⟨⊤, Finset.mem_singleton_self _, 1, ?_⟩
      intro x _; exact ⟨x, Subgroup.mem_top x, by simp⟩
  · have hTF : ∀ m : ℕ, 1 ≤ m →
        ∃ F : Finset (Subgroup (Equiv.Perm (Fin m))),
          F.card ≤ 2 ^ (768 * m) ∧
          (∀ M ∈ F, Group.IsSolvable M) ∧
          ∀ T : Subgroup (Equiv.Perm (Fin m)),
            Group.IsSolvable T → MulAction.IsPretransitive T (Fin m) →
            ∃ M ∈ F, ∃ g : Equiv.Perm (Fin m), T ≤ M.map (MulAut.conj g).toMonoidHom :=
      exists_trans_solv_family
    let TF (m : ℕ) : Finset (Subgroup (Equiv.Perm (Fin m))) :=
      if hm : 1 ≤ m then (hTF m hm).choose else ∅
    have hTF_solv (m : ℕ) (M : Subgroup (Equiv.Perm (Fin m))) (hM : M ∈ TF m) :
        Group.IsSolvable M := by
      dsimp only [TF] at hM
      split_ifs at hM with hm
      · exact (hTF m hm).choose_spec.2.1 M hM
      · exact absurd hM (Finset.notMem_empty _)
    have hbf_pos (c : Composition n) (i : Fin c.length) : 1 ≤ c.blocksFun i :=
      c.blocks_pos (List.get_mem _ _)
    let Dom (c : Composition n) := Σ i : Fin c.length, Fin (c.blocksFun i)
    have hDomCard (c : Composition n) : Fintype.card (Dom c) = n := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact c.sum_blocksFun
    let eDom (c : Composition n) : Dom c ≃ Fin n := Fintype.equivFinOfCardEq (hDomCard c)
    let blockProd (c : Composition n) (Ms : ∀ i : Fin c.length, TF (c.blocksFun i)) :
        Subgroup (Equiv.Perm (Fin n)) :=
      (sigmaBlockHom (fun i => (Ms i).1)).range.map (Equiv.permCongrHom (eDom c)).toMonoidHom
    let piece (c : Composition n) : Finset (Subgroup (Equiv.Perm (Fin n))) :=
      (Finset.univ : Finset (∀ i : Fin c.length, TF (c.blocksFun i))).image (blockProd c)
    let F : Finset (Subgroup (Equiv.Perm (Fin n))) :=
      (Finset.univ : Finset (Composition n)).biUnion piece
    refine ⟨F, ?_, ?_, ?_⟩
    · have hpiece_card (c : Composition n) : (piece c).card ≤ 2 ^ (768 * n) := by
        calc (piece c).card
            ≤ (Finset.univ : Finset (∀ i : Fin c.length, TF (c.blocksFun i))).card :=
                Finset.card_image_le
          _ = Fintype.card (∀ i : Fin c.length, TF (c.blocksFun i)) := Finset.card_univ
          _ = ∏ i : Fin c.length, (TF (c.blocksFun i)).card := by
              rw [Fintype.card_pi]; simp
          _ ≤ ∏ i : Fin c.length, 2 ^ (768 * c.blocksFun i) := by
              apply Finset.prod_le_prod'
              intro i _
              have hi : 1 ≤ c.blocksFun i := hbf_pos c i
              dsimp only [TF]; rw [dif_pos hi]
              exact (hTF (c.blocksFun i) hi).choose_spec.1
          _ = 2 ^ (∑ i : Fin c.length, 768 * c.blocksFun i) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ = 2 ^ (768 * n) := by
              rw [← Finset.mul_sum, c.sum_blocksFun]
      have hFnat : F.card ≤ 2 ^ (769 * n) := by
        calc F.card ≤ ∑ c : Composition n, (piece c).card := Finset.card_biUnion_le
          _ ≤ ∑ _c : Composition n, 2 ^ (768 * n) := Finset.sum_le_sum fun c _ => hpiece_card c
          _ = Fintype.card (Composition n) * 2 ^ (768 * n) := by simp
          _ = 2 ^ (n - 1) * 2 ^ (768 * n) := by rw [composition_card n]
          _ ≤ 2 ^ n * 2 ^ (768 * n) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))
          _ = 2 ^ (769 * n) := by rw [← pow_add]; congr 1; ring
      have hr : (F.card : ℝ) ≤ ((2 ^ (769 * n) : ℕ) : ℝ) := by exact_mod_cast hFnat
      calc (F.card : ℝ) ≤ ((2 ^ (769 * n) : ℕ) : ℝ) := hr
        _ = (2 : ℝ) ^ ((769 * n : ℕ) : ℝ) := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((769 : ℝ) * (n : ℝ)) := by push_cast; rfl
    · intro M hM
      obtain ⟨c, _, hMc⟩ := Finset.mem_biUnion.mp hM
      obtain ⟨Ms, _, rfl⟩ := Finset.mem_image.mp hMc
      dsimp only [blockProd]
      have : ∀ i : Fin c.length, Group.IsSolvable (Ms i).1 := fun i =>
        hTF_solv (c.blocksFun i) (Ms i).1 (Ms i).2
      have : Group.IsSolvable (∀ i : Fin c.length, (Ms i).1) := isSolvable_pi_fintype
      have : Group.IsSolvable (sigmaBlockHom (fun i => (Ms i).1)).range :=
        Group.isSolvable_of_surjective (sigmaBlockHom (fun i => (Ms i).1)).rangeRestrict_surjective
      let eM := (Equiv.permCongrHom (eDom c)).subgroupMap (sigmaBlockHom (fun i => (Ms i).1)).range
      exact Group.isSolvable_of_surjective (f := eM.toMonoidHom) eM.surjective
    · intro H hH
      let _ : Group.IsSolvable H := hH
      let Q := Quotient (MulAction.orbitRel H (Fin n))
      let t := Fintype.card Q
      let eQ : Fin t ≃ Q := (Fintype.equivFin Q).symm
      let Orb (j : Fin t) := {x : Fin n // (⟦x⟧ : Q) = eQ j}
      let d (j : Fin t) : ℕ := Fintype.card (Orb j)
      have hd_pos (j : Fin t) : 0 < d j := by
        obtain ⟨x, hx⟩ := Quotient.exists_rep (eQ j)
        exact Fintype.card_pos_iff.mpr ⟨⟨x, hx⟩⟩
      have hd_sum : ∑ j : Fin t, d j = n := by
        have e : Fin n ≃ Σ j : Fin t, Orb j :=
          { toFun := fun x => ⟨eQ.symm ⟦x⟧, ⟨x, by simp⟩⟩
            invFun := fun p => p.2.1
            left_inv := fun _ => rfl
            right_inv := fun ⟨j, ⟨x, hx⟩⟩ => by
              have hj : eQ.symm ⟦x⟧ = j := by rw [hx, Equiv.symm_apply_apply]
              have hstep : ∀ (j' : Fin t) (hjj : j' = j) (hx' : (⟦x⟧ : Q) = eQ j'),
                  (⟨j', ⟨x, hx'⟩⟩ : Σ k : Fin t, Orb k) = ⟨j, ⟨x, hx⟩⟩ := by
                intro j' hjj hx'; subst hjj; rfl
              exact hstep (eQ.symm ⟦x⟧) hj _ }
        have hc := Fintype.card_congr e
        rw [Fintype.card_fin, Fintype.card_sigma] at hc
        exact hc.symm
      let c : Composition n :=
        { blocks := List.ofFn d
          blocks_pos := fun hk => by
            obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hk
            exact hd_pos j
          blocks_sum := by rw [List.sum_ofFn]; exact hd_sum }
      have hc_len : c.length = t := by simp [c, Composition.length]
      have hc_bf (i : Fin c.length) : c.blocksFun i = d (i.cast hc_len) := by
        change (List.ofFn d)[i.1] = d (i.cast hc_len)
        simp; rfl
      have hOrb_inv (j : Fin t) (h : H) (z : Orb j) : (⟦h.1 z.1⟧ : Q) = eQ j :=
        (Quotient.sound (show (MulAction.orbitRel H (Fin n)).r (h.1 z.1) z.1 from ⟨h, rfl⟩)).trans z.2
      let eOrb (j : Fin t) : Orb j ≃ Fin (d j) := Fintype.equivFin (Orb j)
      let ρ (j : Fin t) : H →* Equiv.Perm (Fin (d j)) :=
        (Equiv.permCongrHom (eOrb j)).toMonoidHom.comp
          { toFun := fun h =>
              { toFun := fun z => ⟨h.1 z.1, hOrb_inv j h z⟩
                invFun := fun z => ⟨h⁻¹.1 z.1, hOrb_inv j h⁻¹ z⟩
                left_inv := fun z => Subtype.ext (by change (h⁻¹ * h).1 z.1 = z.1; simp)
                right_inv := fun z => Subtype.ext (by change (h * h⁻¹).1 z.1 = z.1; simp) }
            map_one' := Equiv.ext fun _ => Subtype.ext rfl
            map_mul' := fun _ _ => Equiv.ext fun _ => Subtype.ext rfl }
      have hTi_cov (i : Fin c.length) :
          ∃ M : TF (c.blocksFun i), ∃ g : Equiv.Perm (Fin (c.blocksFun i)),
            (ρ (i.cast hc_len)).range.map
              (Equiv.permCongrHom (finCongr (hc_bf i).symm)).toMonoidHom ≤
            M.1.map (MulAut.conj g).toMonoidHom := by
        let j := i.cast hc_len
        let Ti : Subgroup (Equiv.Perm (Fin (c.blocksFun i))) :=
          (ρ j).range.map (Equiv.permCongrHom (finCongr (hc_bf i).symm)).toMonoidHom
        have : Group.IsSolvable (ρ j).range :=
          Group.isSolvable_of_surjective (ρ j).rangeRestrict_surjective
        have hTi_solv : Group.IsSolvable Ti := by
          let eT := (Equiv.permCongrHom (finCongr (hc_bf i).symm)).subgroupMap (ρ j).range
          exact Group.isSolvable_of_surjective (f := eT.toMonoidHom) eT.surjective
        have hTi_trans : MulAction.IsPretransitive Ti (Fin (c.blocksFun i)) := by
          constructor
          intro a b
          let za : Orb j := (eOrb j).symm (a.cast (hc_bf i))
          let zb : Orb j := (eOrb j).symm (b.cast (hc_bf i))
          have hrel : (⟦zb.1⟧ : Q) = ⟦za.1⟧ := zb.2.trans za.2.symm
          obtain ⟨h, hh⟩ := Quotient.exact hrel
          refine ⟨⟨Equiv.permCongr (finCongr (hc_bf i).symm) (ρ j h),
            ⟨ρ j h, ⟨h, rfl⟩, rfl⟩⟩, ?_⟩
          change (Equiv.permCongr (finCongr (hc_bf i).symm) (ρ j h)) a = b
          simp only [Equiv.permCongr_apply, ρ, Equiv.permCongrHom, MonoidHom.comp_apply,
            MonoidHom.coe_mk, OneHom.coe_mk, finCongr_symm, finCongr_apply]
          have hza : (⟨h.1 za.1, hOrb_inv j h za⟩ : Orb j) = zb := Subtype.ext hh
          change (eOrb j ⟨h.1 za.1, hOrb_inv j h za⟩).cast (hc_bf i).symm = b
          rw [hza, Equiv.apply_symm_apply]
          simp
        have hi : 1 ≤ c.blocksFun i := hbf_pos c i
        obtain ⟨M, hM, g, hle⟩ := (hTF (c.blocksFun i) hi).choose_spec.2.2 Ti hTi_solv hTi_trans
        have hMTF : M ∈ TF (c.blocksFun i) := by dsimp only [TF]; rw [dif_pos hi]; exact hM
        exact ⟨⟨M, hMTF⟩, g, hle⟩
      choose Ms gOrb hgOrb using hTi_cov
      let eOrbDom : Dom c ≃ Fin n :=
        { toFun := fun ⟨i, k⟩ => ((eOrb (i.cast hc_len)).symm ((gOrb i k).cast (hc_bf i))).1
          invFun := fun x =>
            let j : Fin t := eQ.symm ⟦x⟧
            let i : Fin c.length := j.cast hc_len.symm
            have hxO : (⟦x⟧ : Q) = eQ j := by simp [j]
            ⟨i, (gOrb i)⁻¹ ((eOrb j ⟨x, hxO⟩).cast (hc_bf i).symm)⟩
          left_inv := fun ⟨i, k⟩ => by
            dsimp only
            let z : Orb (i.cast hc_len) := (eOrb (i.cast hc_len)).symm ((gOrb i k).cast (hc_bf i))
            have hqz : (⟦z.1⟧ : Q) = eQ (i.cast hc_len) := z.2
            have hj : eQ.symm ⟦z.1⟧ = i.cast hc_len := by rw [hqz, Equiv.symm_apply_apply]
            have hi : (eQ.symm ⟦z.1⟧).cast hc_len.symm = i := by
              rw [hj]; ext; rfl
            have hcast : ∀ (i' : Fin c.length) (hii : i' = i) (hO : (⟦z.1⟧ : Q) = eQ (i'.cast hc_len)),
                (⟨i', (gOrb i')⁻¹ ((eOrb (i'.cast hc_len) ⟨z.1, hO⟩).cast (hc_bf i').symm)⟩ : Dom c) =
                  ⟨i, k⟩ := by
              intro i' hii hO
              subst hii
              congr 1
              have hzeq : (⟨z.1, hO⟩ : Orb (i'.cast hc_len)) = z := Subtype.ext rfl
              rw [hzeq]
              dsimp only [z]
              rw [Equiv.apply_symm_apply]
              simp
            exact hcast ((eQ.symm ⟦z.1⟧).cast hc_len.symm) hi _
          right_inv := fun x => by
            dsimp only
            let j : Fin t := eQ.symm ⟦x⟧
            let i : Fin c.length := j.cast hc_len.symm
            have hxO : (⟦x⟧ : Q) = eQ j := by simp [j]
            have hij : i.cast hc_len = j := by ext; rfl
            have hstep : ∀ (j' : Fin t) (hjj : j' = j) (hbf : c.blocksFun i = d j'),
                ((eOrb j').symm ((gOrb i ((gOrb i)⁻¹ ((eOrb j ⟨x, hxO⟩).cast (hc_bf i).symm))).cast hbf)).1 = x := by
              intro j' hjj hbf
              subst hjj
              have hga : gOrb i ((gOrb i)⁻¹ ((eOrb j ⟨x, hxO⟩).cast (hc_bf i).symm)) =
                  (eOrb j ⟨x, hxO⟩).cast (hc_bf i).symm := (gOrb i).apply_symm_apply _
              rw [hga]
              simp
            exact hstep (i.cast hc_len) hij (hc_bf i) }
      let g : Equiv.Perm (Fin n) := (eDom c).symm.trans eOrbDom
      refine ⟨blockProd c Ms,
        Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, Finset.mem_image_of_mem _ (Finset.mem_univ Ms)⟩,
        g, ?_⟩
      intro σ hσ
      have hmem_i (i : Fin c.length) :
          Equiv.permCongr (finCongr (hc_bf i).symm) (ρ (i.cast hc_len) ⟨σ, hσ⟩) ∈
            (Ms i).1.map (MulAut.conj (gOrb i)).toMonoidHom :=
        hgOrb i ⟨ρ (i.cast hc_len) ⟨σ, hσ⟩, ⟨⟨σ, hσ⟩, rfl⟩, rfl⟩
      choose f_el hf_el hf_eq using hmem_i
      let f : ∀ i : Fin c.length, (Ms i).1 := fun i => ⟨f_el i, hf_el i⟩
      refine ⟨Equiv.permCongr (eDom c) (sigmaBlockHom (fun i => (Ms i).1) f),
        ⟨sigmaBlockHom (fun i => (Ms i).1) f, ⟨f, rfl⟩, rfl⟩, ?_⟩
      apply Equiv.ext
      intro x
      change g ((Equiv.permCongr (eDom c) (sigmaBlockHom (fun i => (Ms i).1) f)) (g⁻¹ x)) = σ x
      have hgi : g⁻¹ x = eDom c (eOrbDom.symm x) := rfl
      rw [hgi]
      have hstep : (Equiv.permCongr (eDom c) (sigmaBlockHom (fun i => (Ms i).1) f))
          (eDom c (eOrbDom.symm x)) = eDom c (sigmaBlockHom (fun i => (Ms i).1) f (eOrbDom.symm x)) := by
        simp [Equiv.permCongr_apply]
      rw [hstep]
      have hg2 : g (eDom c (sigmaBlockHom (fun i => (Ms i).1) f (eOrbDom.symm x))) =
          eOrbDom (sigmaBlockHom (fun i => (Ms i).1) f (eOrbDom.symm x)) := by
        change eOrbDom ((eDom c).symm (eDom c _)) = _; simp
      rw [hg2]
      obtain ⟨⟨i, k⟩, hx_eq⟩ : ∃ p : Dom c, eOrbDom p = x :=
        ⟨eOrbDom.symm x, eOrbDom.apply_symm_apply x⟩
      subst hx_eq
      rw [Equiv.symm_apply_apply]
      have hf_app : Equiv.permCongr (finCongr (hc_bf i).symm) (ρ (i.cast hc_len) ⟨σ, hσ⟩) (gOrb i k) =
          gOrb i (f_el i k) := by
        rw [← hf_eq i]; change gOrb i (f_el i ((gOrb i)⁻¹ (gOrb i k))) = _; simp
      have h1 := congrArg (fun u : Fin (c.blocksFun i) => ((eOrb (i.cast hc_len)).symm (u.cast (hc_bf i))).1) hf_app
      dsimp only [eOrbDom, Equiv.coe_fn_mk, sigmaBlockHom, MonoidHom.coe_mk, OneHom.coe_mk, f]
      simpa [Equiv.permCongr_apply, ρ, Equiv.permCongrHom] using h1.symm

end OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1.H3 :=
  OMA.P_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R3_H1_R1_H3.solvable_covering_family
