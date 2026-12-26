import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Adapted from @Narden91, open-math-agents #208227 (group-theoretic lemmas,
exceptional cases and interval reduction). The prime search below replaces
the precomputed witness table with a direct kernel computation.

Proof of `Erdos1160.erdos_1160.variants.sum.R3.H1.R2.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H1`:
no odd-order nonabelian simple group with at least three distinct prime divisors and
`(minFac |S|)^3 ∣ |S|` has order in `[26000, 38000)`.

Method:
1. Sylow third theorem, faithful permutation action on `Sylow p S` (`q ≤ n_p` for any prime
   `q ∣ |S|`), and Burnside normal `p`-complement (`MonoidHom.ker_transferSylow_isComplement'`)
   for `e ∈ {1, 2}` eliminate 120 of the 124 candidate orders via a search for prime witnesses.
2. The remaining 4 order(s) (26325, 31941, 33075, 37125) are eliminated by maximal Sylow intersection,
   centralizer swap, and `p`-cycle centralizer order in `S_p`.
-/

namespace OMA.OddSimpleW4H1

private lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

private lemma subgroup_card_lt_card {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (h : H < K) : Nat.card H < Nat.card K := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hsub : (Set.toFinset (H : Set G)) ⊂ (Set.toFinset (K : Set G)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun x hx => Set.mem_toFinset.mpr (h.le (Set.mem_toFinset.mp hx)), fun heq => h.ne ?_⟩
    ext x
    have := Finset.ext_iff.mp heq x
    simpa [Set.mem_toFinset] using this
  have cH : Fintype.card H = (Set.toFinset (H : Set G)).card := (Set.toFinset_card _).symm
  have cK : Fintype.card K = (Set.toFinset (K : Set G)).card := (Set.toFinset_card _).symm
  rw [cH, cK]
  exact Finset.card_lt_card hsub

private lemma subsingleton_of_natCard_le_one {α : Type*} [Finite α] (h : Nat.card α ≤ 1) :
    Subsingleton α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  exact Fintype.card_le_one_iff_subsingleton.mp h

private lemma natCard_le_one_of_subsingleton {α : Type*} [Subsingleton α] :
    Nat.card α ≤ 1 := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance

/-- Any group of order `p ^ 2` (`p` prime) is abelian. -/

private lemma exists_prime_orderOf_dvd_natCard {G : Type*} [Group G] [Finite G] (q : ℕ)
    [Fact q.Prime] (hd : q ∣ Nat.card G) : ∃ g : G, orderOf g = q := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hd
  exact exists_prime_orderOf_dvd_card q hd

private lemma comm_of_card_prime_sq {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) [Fact p.Prime] (hP : Nat.card P = p ^ 2) :
    ∀ a b : P, a * b = b * a := by
  have : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP]; have := hp.two_le; nlinarith)
  have hpg : IsPGroup p P := IsPGroup.of_card hP
  have hbot : ⊥ < Subgroup.center P := hpg.bot_lt_center
  have hZgt : 1 < Nat.card (Subgroup.center P) := by
    have := subgroup_card_lt_card hbot
    simpa [Subgroup.card_bot] using this
  have hZdvd : Nat.card (Subgroup.center P) ∣ p ^ 2 := by
    rw [← hP]; exact Subgroup.card_subgroup_dvd_card _
  rw [Nat.dvd_prime_pow hp] at hZdvd
  obtain ⟨j, hj, hjeq⟩ := hZdvd
  have hj12 : j = 1 ∨ j = 2 := by
    by_contra h
    have : j = 0 := by omega
    subst this; rw [hjeq, pow_zero] at hZgt; omega
  rcases hj12 with rfl | rfl
  · have hQcard : Nat.card (P ⧸ Subgroup.center P) = p := by
      have hm := Subgroup.index_mul_card (Subgroup.center P)
      rw [hP, hjeq, pow_one, Subgroup.index_eq_card] at hm
      exact Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [sq] using hm)
    have hcyc : IsCyclic (P ⧸ Subgroup.center P) :=
      isCyclic_of_prime_card (by simpa using hQcard)
    obtain ⟨gbar, hgbar⟩ := hcyc.exists_generator
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gbar
    have hrep : ∀ a : P, ∃ (k : ℤ) (z : P), z ∈ Subgroup.center P ∧ a = g ^ k * z := by
      intro a
      obtain ⟨k, hk⟩ := hgbar (QuotientGroup.mk a)
      have hq : QuotientGroup.mk (g ^ k) = (QuotientGroup.mk a : P ⧸ Subgroup.center P) := by
        simpa [map_zpow] using hk
      exact ⟨k, (g ^ k)⁻¹ * a, QuotientGroup.eq.mp hq, by group⟩
    intro a b
    obtain ⟨k₁, z₁, hz₁, rfl⟩ := hrep a
    obtain ⟨k₂, z₂, hz₂, rfl⟩ := hrep b
    have c1 : ∀ x : P, z₁ * x = x * z₁ := fun x => (Subgroup.mem_center_iff.mp hz₁ x).symm
    have c2 : ∀ x : P, z₂ * x = x * z₂ := fun x => (Subgroup.mem_center_iff.mp hz₂ x).symm
    calc g ^ k₁ * z₁ * (g ^ k₂ * z₂)
        = g ^ k₁ * (z₁ * g ^ k₂) * z₂ := by group
      _ = g ^ k₁ * (g ^ k₂ * z₁) * z₂ := by rw [c1]
      _ = (g ^ k₁ * g ^ k₂) * (z₁ * z₂) := by group
      _ = (g ^ k₂ * g ^ k₁) * (z₂ * z₁) := by rw [← zpow_add, add_comm, zpow_add, c1]
      _ = g ^ k₂ * (g ^ k₁ * z₂) * z₁ := by group
      _ = g ^ k₂ * (z₂ * g ^ k₁) * z₁ := by rw [c2]
      _ = g ^ k₂ * z₂ * (g ^ k₁ * z₁) := by group
  · have htop : Subgroup.center P = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [hjeq, hP])
    intro a b
    exact Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top b) a

/-- A finite simple group with a proper subgroup `H ≠ ⊤` has order dividing `H.index!`. -/
private lemma card_dvd_index_factorial {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (H : Subgroup S) (hH : H ≠ ⊤) : Nat.card S ∣ H.index.factorial := by
  classical
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker : φ.ker = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker inferInstance with h | h
    · exact h
    · exfalso
      have hex : ∃ g : S, g ∉ H := by
        by_contra hall
        push Not at hall
        exact hH (eq_top_iff.mpr fun g _ => hall g)
      obtain ⟨g, hg⟩ := hex
      have hmem : g ∈ φ.ker := h ▸ Subgroup.mem_top g
      have hfix : g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk (1 : S) :=
        Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hmem) (QuotientGroup.mk (1 : S))
      change QuotientGroup.mk (s := H) (g * 1) = QuotientGroup.mk 1 at hfix
      rw [mul_one, QuotientGroup.eq] at hfix
      exact hg (by simpa using H.inv_mem hfix)
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
  have hdvd : Nat.card S ∣ Nat.card (Equiv.Perm (S ⧸ H)) := by
    have h1 : Nat.card S = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofInjective φ hinj)
    rw [h1]
    exact Subgroup.card_subgroup_dvd_card φ.range
  let _ : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
  have hperm : Nat.card (Equiv.Perm (S ⧸ H)) = H.index.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      ← Subgroup.index_eq_card]
  rwa [hperm] at hdvd

/-- Exact Sylow subgroup cardinality when `|G| = p ^ e * m` with `¬ p ∣ m`. -/
private lemma card_sylow_subgroup {G : Type*} [Group G] [Finite G] {p e m : ℕ}
    (hp : p.Prime) [Fact p.Prime] (hcard : Nat.card G = p ^ e * m) (hndvd : ¬ p ∣ m)
    (P : Sylow p G) : Nat.card (P : Subgroup G) = p ^ e := by
  have hm0 : m ≠ 0 := fun h => hndvd (h ▸ dvd_zero p)
  have hpe0 : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
  have h1 : Nat.card (P : Subgroup G) = p ^ (Nat.card G).factorization p := by
    exact P.card_eq_multiplicity
  rw [h1, hcard, Nat.factorization_mul hpe0 hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]

/-- Orbit-stabilizer relation `n_p * |N_G(P)| = |G|`. -/
private lemma card_sylow_mul_card_normalizer {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) :
    Nat.card (Sylow p G) * Nat.card ((Subgroup.normalizer (SetLike.coe P.toSubgroup))) = Nat.card G := by
  have : Finite (Sylow p G) := finite_sylow G p
  have hst : MulAction.stabilizer G P = (Subgroup.normalizer (SetLike.coe P.toSubgroup)) := by
    ext g
    exact Sylow.smul_eq_iff_mem_normalizer
  have horb : MulAction.orbit G P = Set.univ := by
    ext Q
    simp only [Set.mem_univ, iff_true]
    exact MulAction.exists_smul_eq G P Q
  have hbij : Nat.card (Sylow p G) = (Subgroup.normalizer (SetLike.coe P.toSubgroup)).index := by
    calc Nat.card (Sylow p G)
        = Nat.card (Set.univ : Set (Sylow p G)) := by
            rw [Nat.card_coe_set_eq, Set.ncard_univ]
      _ = Nat.card (MulAction.orbit G P) := by rw [horb]
      _ = Nat.card (G ⧸ MulAction.stabilizer G P) :=
            Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G P)
      _ = Nat.card (G ⧸ (Subgroup.normalizer (SetLike.coe P.toSubgroup))) := by rw [hst]
      _ = (Subgroup.normalizer (SetLike.coe P.toSubgroup)).index := (Subgroup.index_eq_card _).symm
  rw [hbij]
  exact Subgroup.index_mul_card (Subgroup.normalizer (SetLike.coe P.toSubgroup))

/-- Basic Sylow count properties in any finite group of order `p ^ e * m` with `¬ p ∣ m`. -/
private lemma sylow_dvd_and_mod {G : Type*} [Group G] [Finite G] {p e m : ℕ}
    (hp : p.Prime) [Fact p.Prime] (hndvd : ¬ p ∣ m) (hcard : Nat.card G = p ^ e * m)
    (P : Sylow p G) :
    Nat.card (Sylow p G) ∣ m ∧
    Nat.card (Sylow p G) % p = 1 ∧
    Nat.card ((Subgroup.normalizer (SetLike.coe P.toSubgroup))) = p ^ e * (m / Nat.card (Sylow p G)) := by
  have : Finite (Sylow p G) := finite_sylow G p
  set d := Nat.card (Sylow p G)
  have hPcard : Nat.card (P : Subgroup G) = p ^ e := card_sylow_subgroup hp hcard hndvd P
  have hmul : d * Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) = p ^ e * m := by
    rw [← hcard]; exact card_sylow_mul_card_normalizer P
  have hPdvd : p ^ e ∣ Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) := by
    rw [← hPcard]; exact Subgroup.card_dvd_of_le Subgroup.le_normalizer
  obtain ⟨k, hk⟩ := hPdvd
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hdk : d * k = m := by
    apply Nat.eq_of_mul_eq_mul_left hpe_pos
    calc p ^ e * (d * k) = d * (p ^ e * k) := by ring
      _ = d * Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) := by rw [← hk]
      _ = p ^ e * m := hmul
  have hd_dvd : d ∣ m := ⟨k, hdk.symm⟩
  have hd_pos : 0 < d := Nat.card_pos
  have hk_eq : k = m / d := by rw [← hdk, Nat.mul_div_cancel_left _ hd_pos]
  have hd_mod : d % p = 1 := by
    have h := card_sylow_modEq_one p G
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at h
  exact ⟨hd_dvd, hd_mod, by rw [hk, hk_eq]⟩

/-- Basic Sylow count properties in a simple group of order `p ^ e * m` (`e ≥ 1`, `m > 1`, `¬ p ∣ m`). -/
private lemma sylow_props {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p e m : ℕ} (hp : p.Prime) [Fact p.Prime] (he : 1 ≤ e) (hm : 1 < m) (hndvd : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ e * m) (P : Sylow p S) :
    2 ≤ Nat.card (Sylow p S) ∧
    Nat.card (Sylow p S) ∣ m ∧
    Nat.card (Sylow p S) % p = 1 ∧
    Nat.card ((Subgroup.normalizer (SetLike.coe P.toSubgroup))) = p ^ e * (m / Nat.card (Sylow p S)) ∧
    Nat.card S ∣ (Nat.card (Sylow p S)).factorial := by
  have : Finite (Sylow p S) := finite_sylow S p
  set d := Nat.card (Sylow p S)
  obtain ⟨hd_dvd, hd_mod, hnorm_eq⟩ := sylow_dvd_and_mod hp hndvd hcard P
  have hPcard : Nat.card (P : Subgroup S) = p ^ e := card_sylow_subgroup hp hcard hndvd P
  have hmul : d * Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) = p ^ e * m := by
    rw [← hcard]; exact card_sylow_mul_card_normalizer P
  have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
  have hd_gt : 2 ≤ d := by
    by_contra hle
    have hd_pos : 0 < d := Nat.card_pos
    have _ : Subsingleton (Sylow p S) := subsingleton_of_natCard_le_one (by omega)
    have hnorm : P.toSubgroup.Normal := P.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup hnorm with hbot | htop
    · have : p ^ e = 1 := by rw [← hPcard, hbot]; simp
      have : p ≤ p ^ e := Nat.le_self_pow (by omega) p
      have := hp.two_le; omega
    · have : p ^ e = p ^ e * m := by
        calc p ^ e = Nat.card (P : Subgroup S) := hPcard.symm
          _ = Nat.card (⊤ : Subgroup S) := by rw [htop]
          _ = Nat.card S := Subgroup.card_top
          _ = p ^ e * m := hcard
      have : 1 = m := Nat.eq_of_mul_eq_mul_left hpe_pos (by simpa using this)
      omega
  have hN_ne_top : (Subgroup.normalizer (SetLike.coe P.toSubgroup)) ≠ ⊤ := by
    intro htop
    have : Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) = p ^ e * m := by
      rw [htop, Subgroup.card_top, hcard]
    rw [this] at hmul
    have hm_pos : 0 < p ^ e * m := Nat.mul_pos hpe_pos (by omega)
    have : d = 1 := Nat.eq_of_mul_eq_mul_right hm_pos (by simpa using hmul)
    omega
  have hidx_eq : (Subgroup.normalizer (SetLike.coe P.toSubgroup)).index = d := by
    have hi := Subgroup.index_mul_card (Subgroup.normalizer (SetLike.coe P.toSubgroup))
    rw [hcard] at hi
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hi.trans hmul.symm)
  have hfac : Nat.card S ∣ d.factorial := by
    rw [← hidx_eq]
    exact card_dvd_index_factorial (Subgroup.normalizer (SetLike.coe P.toSubgroup)) hN_ne_top
  exact ⟨hd_gt, hd_dvd, hd_mod, hnorm_eq, hfac⟩

/-- A prime-order group acting freely on a finite set `X` has order dividing `|X|`. -/
private lemma prime_dvd_card_of_free_action {H X : Type*} [Group H] [Fintype H] [Fintype X]
    [MulAction H X] {q : ℕ} (hq : q.Prime) (hH : Nat.card H = q)
    (hfree : ∀ x : X, MulAction.stabilizer H x ≠ ⊤) : q ∣ Fintype.card X := by
  classical
  have hsum := MulAction.card_eq_sum_card_group_div_card_stabilizer H X
  rw [hsum]
  apply Finset.dvd_sum
  intro b _
  have hmul := Subgroup.index_mul_card (MulAction.stabilizer H b.out)
  rw [hH] at hmul
  have hdvd : Nat.card (MulAction.stabilizer H b.out) ∣ q := ⟨(MulAction.stabilizer H b.out).index, by linarith⟩
  rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
  · have hF1 : Fintype.card (MulAction.stabilizer H b.out) = 1 := by
      rwa [← Nat.card_eq_fintype_card]
    have hFH : Fintype.card H = q := by rwa [← Nat.card_eq_fintype_card]
    rw [hFH, hF1, Nat.div_one]
  · exfalso
    exact hfree b.out (Subgroup.eq_top_of_card_eq _ (by rw [hq', hH]))

/-- A prime-order automorphism of a group of prime order `p` has order dividing `p - 1`. -/
private lemma prime_dvd_sub_one_of_aut_prime {P : Type*} [Group P] [Finite P]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hP : Nat.card P = p)
    (α : MulAut P) (hα : orderOf α = q) : q ∣ p - 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let H := Subgroup.zpowers α
  have hHcard : Nat.card H = q := by rw [Nat.card_zpowers, hα]
  let X := {x : P // x ≠ 1}
  letI : MulAction H X :=
    { smul := fun g x => ⟨g.1 x.1, fun h => x.2 (g.1.injective (by simpa using h))⟩
      one_smul := fun _ => Subtype.ext rfl
      mul_smul := fun _ _ _ => Subtype.ext rfl }
  have hXcard : Fintype.card X = p - 1 := by
    have h := Fintype.card_subtype_compl (fun x : P => x = 1)
    simp only [Fintype.card_unique] at h
    rw [← Nat.card_eq_fintype_card (α := P), hP] at h
    exact h
  rw [← hXcard]
  apply prime_dvd_card_of_free_action (H := H) hq hHcard
  intro x htop
  have hmem : (⟨α, Subgroup.mem_zpowers α⟩ : H) ∈ MulAction.stabilizer H x :=
    htop ▸ Subgroup.mem_top _
  have hfix : α x.1 = x.1 := congrArg Subtype.val hmem
  have hgen : Subgroup.zpowers x.1 = ⊤ := by
    have hlt : 1 < Nat.card (Subgroup.zpowers x.1) := by
      rw [Nat.card_zpowers]
      exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨(orderOf_pos x.1).ne', (fun ho => x.2 (orderOf_eq_one_iff.mp ho))⟩
    have hd : Nat.card (Subgroup.zpowers x.1) ∣ p := by
      rw [← hP]; exact Subgroup.card_subgroup_dvd_card _
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
    · omega
    · exact Subgroup.eq_top_of_card_eq _ (by rw [hp', hP])
  have hid : α = 1 := by
    ext y
    have hy : y ∈ Subgroup.zpowers x.1 := hgen ▸ Subgroup.mem_top y
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    simp [map_zpow, hfix]
  rw [hid, orderOf_one] at hα
  exact hq.ne_one hα.symm

/-- A prime-order automorphism (`q ≠ p`) of a group of order `p ^ 2` satisfies `q ∣ p ^ 2 - 1`. -/
private lemma prime_dvd_sq_sub_one_of_aut_prime_sq {P : Type*} [Group P] [Finite P]
    {p q : ℕ} (hp : p.Prime) [Fact p.Prime] (hq : q.Prime) (hqp : q ≠ p)
    (hP : Nat.card P = p ^ 2) (α : MulAut P) (hα : orderOf α = q) : q ∣ p ^ 2 - 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hcomm : ∀ a b : P, a * b = b * a := comm_of_card_prime_sq hp hP
  by_cases hfix_ex : ∃ x : P, x ≠ 1 ∧ α x = x
  · obtain ⟨x, hx1, hxfix⟩ := hfix_ex
    let K := Subgroup.zpowers x
    have hKdvd : Nat.card K ∣ p ^ 2 := by rw [← hP]; exact Subgroup.card_subgroup_dvd_card K
    have hKgt : 1 < Nat.card K := by
      rw [Nat.card_zpowers]
      exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨(orderOf_pos x).ne', (fun ho => hx1 (orderOf_eq_one_iff.mp ho))⟩
    rw [Nat.dvd_prime_pow hp] at hKdvd
    obtain ⟨j, hj, hjeq⟩ := hKdvd
    have hj12 : j = 1 ∨ j = 2 := by
      by_contra h
      have : j = 0 := by omega
      subst this; rw [hjeq, pow_zero] at hKgt; omega
    rcases hj12 with rfl | rfl
    · have hKp : Nat.card K = p := by simpa using hjeq
      have hKnorm : K.Normal := ⟨fun n hn g => by
        have : g * n * g⁻¹ = n := by rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]
        rwa [this]⟩
      have hKfix : ∀ n ∈ K, α n = n := by
        intro n hn
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
        rw [map_zpow, hxfix]
      have hKinv_symm : ∀ n ∈ K, α.symm n ∈ K := by
        intro n hn
        have hx' : α.symm x = x := α.injective (by simpa using hxfix.symm)
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
        rw [map_zpow, hx']; exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      let f₁ : P ⧸ K →* P ⧸ K :=
        QuotientGroup.lift K ((QuotientGroup.mk' K).comp α.toMonoidHom) (fun n hn => by
          change QuotientGroup.mk (α n) = (1 : P ⧸ K)
          rw [QuotientGroup.eq_one_iff, hKfix n hn]; exact hn)
      let f₂ : P ⧸ K →* P ⧸ K :=
        QuotientGroup.lift K ((QuotientGroup.mk' K).comp α.symm.toMonoidHom) (fun n hn => by
          change QuotientGroup.mk (α.symm n) = (1 : P ⧸ K)
          rw [QuotientGroup.eq_one_iff]; exact hKinv_symm n hn)
      let β : MulAut (P ⧸ K) :=
        { toFun := f₁
          invFun := f₂
          left_inv := fun qy => by
            induction qy using QuotientGroup.induction_on with
            | H y => change QuotientGroup.mk (α.symm (α y)) = QuotientGroup.mk y; simp
          right_inv := fun qy => by
            induction qy using QuotientGroup.induction_on with
            | H y => change QuotientGroup.mk (α (α.symm y)) = QuotientGroup.mk y; simp
          map_mul' := f₁.map_mul }
      have hβq : β ^ q = 1 := by
        have hpow : ∀ k : ℕ, ∀ y : P,
            (β ^ k) (QuotientGroup.mk y) = QuotientGroup.mk ((α ^ k) y) := by
          intro k
          induction k with
          | zero => intro y; simp
          | succ k ih =>
            intro y
            rw [pow_succ', pow_succ']
            change β ((β ^ k) (QuotientGroup.mk y)) = QuotientGroup.mk (α ((α ^ k) y))
            rw [ih y]; change f₁ (QuotientGroup.mk _) = _; rfl
        ext y
        induction y using QuotientGroup.induction_on with
        | H y =>
          rw [hpow q y, ← hα, pow_orderOf_eq_one]; simp
      have hQcard : Nat.card (P ⧸ K) = p := by
        have hmul := Subgroup.index_mul_card K
        rw [hP, hKp, Subgroup.index_eq_card] at hmul
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [sq] using hmul)
      by_cases hβ1 : β = 1
      · exfalso
        have hex_y : ∃ y : P, y ∉ K := by
          by_contra hall
          push Not at hall
          have htop : K = ⊤ := eq_top_iff.mpr fun y _ => hall y
          rw [htop, Subgroup.card_top, hP] at hKp
          have := hp.two_le; nlinarith
        obtain ⟨y, hy⟩ := hex_y
        have hqeq : QuotientGroup.mk (α y) = (QuotientGroup.mk y : P ⧸ K) := by
          have := congrArg (fun e : MulAut (P ⧸ K) => e (QuotientGroup.mk y)) hβ1
          simpa [β, f₁] using this
        have hmem : y⁻¹ * α y ∈ K := QuotientGroup.eq.mp hqeq.symm
        set h := y⁻¹ * α y
        have hαy : α y = y * h := by dsimp only [h]; group
        have hαh : α h = h := hKfix h hmem
        have hiter : ∀ k : ℕ, (α ^ k) y = y * h ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ']
            change α ((α ^ k) y) = y * h ^ (k + 1)
            rw [ih, map_mul, map_pow, hαy, hαh, pow_succ', mul_assoc]
        have hhq : h ^ q = 1 := by
          have h1 := hiter q
          have hαq : α ^ q = 1 := by rw [← hα]; exact pow_orderOf_eq_one α
          rw [hαq] at h1
          have h2 : y = y * h ^ q := by simpa using h1
          have h3 := congrArg (y⁻¹ * ·) h2.symm; simpa [mul_assoc] using h3
        have hhp : h ^ p = 1 := by
          let _ : Fintype K := Fintype.ofFinite K
          have hc : (⟨h, hmem⟩ : K) ^ p = 1 := by
            have hf : Fintype.card K = p := by rwa [← Nat.card_eq_fintype_card]
            rw [← hf]; exact pow_card_eq_one
          exact congrArg Subtype.val hc
        have hh1 : h = 1 := by
          have hd : orderOf h ∣ Nat.gcd p q :=
            Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hhp) (orderOf_dvd_of_pow_eq_one hhq)
          have hcop : Nat.gcd p q = 1 :=
            hp.coprime_iff_not_dvd.mpr fun hdvd =>
              hqp ((hq.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one).symm
          rw [hcop, Nat.dvd_one] at hd
          exact orderOf_eq_one_iff.mp hd
        have hyfix : α y = y := by rw [hαy, hh1, mul_one]
        let L := K ⊔ Subgroup.zpowers y
        have hKL : K < L := lt_of_le_of_ne le_sup_left fun heq =>
          hy (heq ▸ (le_sup_right : Subgroup.zpowers y ≤ L) (Subgroup.mem_zpowers y))
        have hLtop : L = ⊤ := by
          have hLd : Nat.card L ∣ p ^ 2 := by rw [← hP]; exact Subgroup.card_subgroup_dvd_card L
          have hLgt : p < Nat.card L := hKp ▸ subgroup_card_lt_card hKL
          rw [Nat.dvd_prime_pow hp] at hLd
          obtain ⟨j', hj', hj'eq⟩ := hLd
          have hj'2 : j' = 2 := by
            by_contra h
            have hle1 : j' ≤ 1 := by omega
            have : p ^ j' ≤ p := by
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl
              · simpa using hp.one_le
              · simp
            omega
          subst hj'2
          exact Subgroup.eq_top_of_card_eq L (by rw [hj'eq, hP])
        have hid : α = 1 := by
          ext z
          have hz : z ∈ L := hLtop ▸ Subgroup.mem_top z
          have hfixL : L ≤ α.toMonoidHom.eqLocus (MonoidHom.id P) := by
            refine sup_le (fun n hn => hKfix n hn) ?_
            rw [Subgroup.zpowers_le]; exact hyfix
          exact hfixL hz
        rw [hid, orderOf_one] at hα
        exact hq.ne_one hα.symm
      · have hβord : orderOf β = q :=
          (hq.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hβq)).resolve_left
            ((fun ho => hβ1 (orderOf_eq_one_iff.mp ho)))
        have hd1 : q ∣ p - 1 := prime_dvd_sub_one_of_aut_prime hp hq hQcard β hβord
        have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
          have h1 : 1 ≤ p := hp.one_le
          have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
          zify [h1, h2]; ring
        rw [hfac]; exact dvd_mul_of_dvd_left hd1 (p + 1)
    · exfalso
      have htop : K = ⊤ := Subgroup.eq_top_of_card_eq K (by rw [hjeq, hP])
      have hid : α = 1 := by
        ext y
        have hy : y ∈ K := htop ▸ Subgroup.mem_top y
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        simp [map_zpow, hxfix]
      rw [hid, orderOf_one] at hα
      exact hq.ne_one hα.symm
  · push Not at hfix_ex
    let H := Subgroup.zpowers α
    have hHcard : Nat.card H = q := by rw [Nat.card_zpowers, hα]
    let X := {x : P // x ≠ 1}
    letI : MulAction H X :=
      { smul := fun g x => ⟨g.1 x.1, fun h => x.2 (g.1.injective (by simpa using h))⟩
        one_smul := fun _ => Subtype.ext rfl
        mul_smul := fun _ _ _ => Subtype.ext rfl }
    have hXcard : Fintype.card X = p ^ 2 - 1 := by
      have h := Fintype.card_subtype_compl (fun x : P => x = 1)
      simp only [Fintype.card_unique] at h
      rw [← Nat.card_eq_fintype_card (α := P), hP] at h
      exact h
    rw [← hXcard]
    apply prime_dvd_card_of_free_action (H := H) hq hHcard
    intro x htop
    have hmem : (⟨α, Subgroup.mem_zpowers α⟩ : H) ∈ MulAction.stabilizer H x :=
      htop ▸ Subgroup.mem_top _
    exact hfix_ex x.1 x.2 (congrArg Subtype.val hmem)

/-- Burnside transfer obstruction for `e ∈ {1, 2}`: in a simple group of order `p ^ e * m`
(`¬ p ∣ m`, `1 < m`), `m / n_p` cannot be coprime to `p ^ e - 1`. -/
private lemma not_coprime_of_sylow_simple {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p e m : ℕ} (hp : p.Prime) [Fact p.Prime] (he : e = 1 ∨ e = 2) (hm : 1 < m) (hndvd : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ e * m) (P : Sylow p S) :
    Nat.gcd (m / Nat.card (Sylow p S)) (p ^ e - 1) ≠ 1 := by
  have : Finite (Sylow p S) := finite_sylow S p
  have he1 : 1 ≤ e := by omega
  obtain ⟨_, hdm, _, hnorm_eq, _⟩ := sylow_props hp he1 hm hndvd hcard P
  have hPcard : Nat.card (P : Subgroup S) = p ^ e := card_sylow_subgroup hp hcard hndvd P
  intro hcop
  have hle : (Subgroup.normalizer (SetLike.coe P.toSubgroup)) ≤ Subgroup.centralizer (P.toSubgroup : Set S) := by
    by_contra hnot
    let conjHom : (Subgroup.normalizer (SetLike.coe P.toSubgroup)) →* MulAut P.toSubgroup :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g.1 * x.1 * g.1⁻¹,
              (Subgroup.mem_normalizer_iff.mp g.2 x.1).mp x.2⟩
            invFun := fun x => ⟨g.1⁻¹ * x.1 * g.1, by
              have hinv : g.1⁻¹ ∈ (Subgroup.normalizer (SetLike.coe P.toSubgroup)) := (Subgroup.normalizer (SetLike.coe P.toSubgroup)).inv_mem g.2
              simpa using (Subgroup.mem_normalizer_iff.mp hinv x.1).mp x.2⟩
            left_inv := fun a => Subtype.ext (by change _ * (_ * a.1 * _) * _ = a.1; group)
            right_inv := fun a => Subtype.ext (by change _ * (_ * a.1 * _) * _ = a.1; group)
            map_mul' := fun a b => Subtype.ext (by change _ * (a.1 * b.1) * _ = (_ * a.1 * _) * (_ * b.1 * _); group) }
        map_one' := by ext x; simp
        map_mul' := fun _ _ => by ext x; simp; group }
    have hker_iff : ∀ g : (Subgroup.normalizer (SetLike.coe P.toSubgroup)), g ∈ conjHom.ker ↔
        g.1 ∈ Subgroup.centralizer (P.toSubgroup : Set S) := by
      intro g
      rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
      constructor
      · intro h x hx
        have h1 : g.1 * x * g.1⁻¹ = x :=
          congrArg (fun f : MulAut P.toSubgroup => (f ⟨x, hx⟩).1) h
        calc x * g.1 = (g.1 * x * g.1⁻¹) * g.1 := by rw [h1]
          _ = g.1 * x := by group
      · intro h
        ext ⟨x, hx⟩
        change g.1 * x * g.1⁻¹ = x
        rw [← h x hx]; group
    have hPcomm : ∀ a b : P.toSubgroup, a * b = b * a := by
      rcases he with rfl | rfl
      · have hcyc : IsCyclic P.toSubgroup := isCyclic_of_prime_card (by simpa using hPcard)
        intro a b
        obtain ⟨g, hg⟩ := hcyc.exists_generator
        obtain ⟨i, rfl⟩ := hg a
        obtain ⟨j, rfl⟩ := hg b
        rw [← zpow_add, add_comm, zpow_add]
      · exact comm_of_card_prime_sq hp hPcard
    have hP_in_ker : P.toSubgroup.subgroupOf (Subgroup.normalizer (SetLike.coe P.toSubgroup)) ≤ conjHom.ker := by
      intro g hg
      rw [hker_iff, Subgroup.mem_centralizer_iff]
      intro x hx
      exact congrArg Subtype.val (hPcomm ⟨x, hx⟩ ⟨g.1, hg⟩)
    have hker_ne_top : conjHom.ker ≠ ⊤ := by
      intro htop
      apply hnot
      intro g hg
      exact (hker_iff ⟨g, hg⟩).mp (htop ▸ Subgroup.mem_top _)
    have hrng_eq : Nat.card conjHom.range = conjHom.ker.index := by
      rw [Subgroup.index_eq_card]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange conjHom).toEquiv).symm
    have hquot_gt : 1 < Nat.card conjHom.range := by
      rw [hrng_eq]
      have hi := Subgroup.index_mul_card conjHom.ker
      have hne : conjHom.ker.index ≠ 1 := fun h1 => hker_ne_top (Subgroup.index_eq_one.mp h1)
      have hpos : 0 < conjHom.ker.index :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hi; exact Nat.card_pos.ne' hi.symm
      omega
    obtain ⟨q, hq, hqdvd⟩ := Nat.exists_prime_and_dvd hquot_gt.ne'
    have hPsub_card : Nat.card (P.toSubgroup.subgroupOf (Subgroup.normalizer (SetLike.coe P.toSubgroup))) = p ^ e := by
      have heqv := Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := P.toSubgroup))
      rw [Nat.card_congr heqv.toEquiv, hPcard]
    have hker_mul : Nat.card conjHom.range * Nat.card conjHom.ker =
        p ^ e * (m / Nat.card (Sylow p S)) := by
      rw [← hnorm_eq, hrng_eq]
      exact Subgroup.index_mul_card conjHom.ker
    obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hP_in_ker
    rw [hPsub_card] at hc
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hrng_dvd : Nat.card conjHom.range ∣ m / Nat.card (Sylow p S) := by
      refine ⟨c, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hpe_pos
      calc p ^ e * (m / Nat.card (Sylow p S))
          = Nat.card conjHom.range * Nat.card conjHom.ker := hker_mul.symm
        _ = Nat.card conjHom.range * (p ^ e * c) := by rw [hc]
        _ = p ^ e * (Nat.card conjHom.range * c) := by ring
    have hq_md : q ∣ m / Nat.card (Sylow p S) := hqdvd.trans hrng_dvd
    have hq_ne_p : q ≠ p := by
      intro heq; subst heq
      exact hndvd (hq_md.trans (Nat.div_dvd_of_dvd hdm))
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨⟨α, _⟩, hαord⟩ := exists_prime_orderOf_dvd_natCard q hqdvd
    have hαord' : orderOf α = q := by simpa [Subgroup.orderOf_coe] using hαord
    have hq_pe1 : q ∣ p ^ e - 1 := by
      rcases he with rfl | rfl
      · simpa using prime_dvd_sub_one_of_aut_prime hp hq (by simpa using hPcard) α hαord'
      · exact prime_dvd_sq_sub_one_of_aut_prime_sq hp hq hq_ne_p hPcard α hαord'
    have hqg : q ∣ Nat.gcd (m / Nat.card (Sylow p S)) (p ^ e - 1) := Nat.dvd_gcd hq_md hq_pe1
    rw [hcop, Nat.dvd_one] at hqg
    exact hq.ne_one hqg
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hle
  let K := (MonoidHom.transferSylow P hle).ker
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K inferInstance with hbot | htop
  · have hmul : Nat.card K * Nat.card (P : Subgroup S) = Nat.card S := by
      have hi := Subgroup.index_mul_card (P : Subgroup S)
      rwa [hcomp.index_eq_card] at hi
    rw [hbot, Subgroup.card_bot, one_mul, hPcard, hcard] at hmul
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have : 1 = m := Nat.eq_of_mul_eq_mul_left hpe_pos (by simpa using hmul)
    omega
  · have hnd : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow P hle
    rw [htop, Subgroup.card_top, hcard] at hnd
    exact hnd (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m)

/-- Pure structural-recursion Euclidean coprimality check (fast inside Lean's kernel). -/
private def coprimeFuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, a, b => if b = 0 then decide (a = 1) else coprimeFuel f b (a % b)

private lemma coprimeFuel_sound :
    ∀ f a b : ℕ, coprimeFuel f a b = true → Nat.gcd a b = 1 := by
  intro f
  induction f with
  | zero => intro a b h; simp [coprimeFuel] at h
  | succ f ih =>
    intro a b h
    simp only [coprimeFuel] at h
    split_ifs at h with hb
    · subst hb; simp only [Nat.gcd_zero_right, decide_eq_true_eq] at h ⊢; exact h
    · rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
      exact ih b (a % b) h

/-- Pure structural-recursion odd-divisor primality check (fast inside Lean's kernel). -/
private def noDivFrom (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if p < d * d then true else decide (p % d ≠ 0) && noDivFrom p f (d + 1)

private lemma noDivFrom_sound (p : ℕ) :
    ∀ f d : ℕ, noDivFrom p f d = true → ∀ k : ℕ, d ≤ k → k * k ≤ p → p % k ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [noDivFrom] at h
  | succ f ih =>
    intro d h k hdk hkp
    simp only [noDivFrom] at h
    split_ifs at h with hlt
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases eq_or_lt_of_le hdk with rfl | hlt'
      · exact h.1
      · exact ih (d + 1) h.2 k hlt' hkp

private def isPrimeFast (p : ℕ) : Bool :=
  decide (2 ≤ p) && noDivFrom p 25 2

private lemma isPrimeFast_sound {p : ℕ} (h : isPrimeFast p = true) : p.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_lt']
  refine ⟨h.1, fun m hm2 hmp hdvd => ?_⟩
  by_cases hsq : m * m ≤ p
  · exact noDivFrom_sound p 25 2 h.2 m hm2 hsq (Nat.mod_eq_zero_of_dvd hdvd)
  · set q := p / m
    have hmq : m * q = p := Nat.mul_div_cancel' hdvd
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ p := by nlinarith
    have hqd : p % q = 0 := Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩
    exact noDivFrom_sound p 25 2 h.2 q hq2 hqsq hqd

/-- Pure structural-recursion range universal check (avoids `Finset.Icc` expansion). -/
private def checkRange (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | len + 1, lo => P lo && checkRange P len (lo + 1)

private lemma checkRange_sound (P : ℕ → Bool) :
    ∀ len lo : ℕ, checkRange P len lo = true → ∀ k : ℕ, lo ≤ k → k < lo + len → P k = true := by
  intro len
  induction len with
  | zero => intro lo _ k h1 h2; omega
  | succ len ih =>
    intro lo h k h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 k hlt (by omega)

/-- Fast stepped boolean checker proving `d = ans` is the unique admissible Sylow count. -/
private def uniqueStep (m p pe1 q ans : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
    let d := 1 + (t + 1) * p
    (decide (d = ans) || !(decide (m % d = 0) && decide (q ≤ d) && !coprimeFuel 20 (m / d) pe1)) &&
      uniqueStep m p pe1 q ans t

private lemma uniqueStep_sound (m p pe1 q ans : ℕ) :
    ∀ T : ℕ, uniqueStep m p pe1 q ans T = true →
      ∀ t : ℕ, 1 ≤ t → t ≤ T →
        m % (1 + t * p) = 0 → q ≤ 1 + t * p → Nat.gcd (m / (1 + t * p)) pe1 ≠ 1 →
        1 + t * p = ans := by
  intro T
  induction T with
  | zero => intro _ t h1 h2; omega
  | succ T ih =>
    intro h t h1 h2 hmd hqd hgcd
    simp only [uniqueStep, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
      decide_eq_false_iff_not] at h
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · rcases h.1 with heq | hbad
      · exact heq
      · rcases hbad with (h1' | h2') | h3'
        · exact absurd hmd h1'
        · exact absurd hqd h2'
        · exact absurd (coprimeFuel_sound 20 _ _ h3') hgcd
    · exact ih h.2 t h1 (by omega) hmd hqd hgcd

/-- Even simpler stepped checker without Burnside coprimality (for `e = 3` or subgroup `N_S(D)`). -/
private def uniqueStepPlain (m p ans : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
    let d := 1 + (t + 1) * p
    (decide (d = ans) || !decide (m % d = 0)) && uniqueStepPlain m p ans t

private lemma uniqueStepPlain_sound (m p ans : ℕ) :
    ∀ T : ℕ, uniqueStepPlain m p ans T = true →
      ∀ t : ℕ, 1 ≤ t → t ≤ T → m % (1 + t * p) = 0 → 1 + t * p = ans := by
  intro T
  induction T with
  | zero => intro _ t h1 h2; omega
  | succ T ih =>
    intro h t h1 h2 hmd
    simp only [uniqueStepPlain, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · exact h.1.resolve_right (fun hn => hn hmd)
    · exact ih h.2 t h1 (by omega) hmd

/-- Fast stepped boolean checker for admissible Sylow counts `d = 1 + (t + 1) * p`. -/
private def noBadStep (m p pe1 q : ℕ) : ℕ → Bool
  | 0 => true
  | t + 1 =>
    let d := 1 + (t + 1) * p
    !(decide (m % d = 0) && decide (q ≤ d) && !coprimeFuel 20 (m / d) pe1) && noBadStep m p pe1 q t

private lemma noBadStep_sound (m p pe1 q : ℕ) :
    ∀ T : ℕ, noBadStep m p pe1 q T = true →
      ∀ t : ℕ, 1 ≤ t → t ≤ T →
        m % (1 + t * p) = 0 → q ≤ 1 + t * p → Nat.gcd (m / (1 + t * p)) pe1 = 1 := by
  intro T
  induction T with
  | zero => intro _ t ht1 ht0; omega
  | succ T ih =>
    intro h t ht1 htT hmd hqd
    simp only [noBadStep, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      Bool.not_eq_false', decide_eq_false_iff_not] at h
    rcases eq_or_lt_of_le htT with rfl | hlt
    · rcases h.1 with (h1 | h2) | h3
      · exact absurd hmd h1
      · exact absurd hqd h2
      · exact coprimeFuel_sound 20 _ _ h3
    · exact ih h.2 t ht1 (by omega) hmd hqd

private def checkWitness (n p e q : ℕ) : Bool :=
  isPrimeFast p && isPrimeFast q &&
  (decide (e = 1) || decide (e = 2)) &&
  decide (n % (p ^ e) = 0) && decide ((n / p ^ e) % p ≠ 0) && decide (1 < n / p ^ e) &&
  decide (n % q = 0) &&
  noBadStep (n / p ^ e) p (p ^ e - 1) q ((n / p ^ e) / p)

private lemma false_of_witness {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {n p e q : ℕ} (hcard : Nat.card S = n) (hw : checkWitness n p e q = true) : False := by
  simp only [checkWitness, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨⟨⟨⟨hp_b, hq_b⟩, he⟩, hpedvd⟩, hndvd⟩, hm1⟩, hqdvd⟩, hstep⟩ := hw
  have hp : p.Prime := isPrimeFast_sound hp_b
  have hq : q.Prime := isPrimeFast_sound hq_b
  have : Fact p.Prime := ⟨hp⟩
  set m := n / p ^ e
  have hnm : Nat.card S = p ^ e * m := by
    rw [hcard]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hpedvd)).symm
  have hndvd' : ¬ p ∣ m := fun h => hndvd (Nat.mod_eq_zero_of_dvd h)
  have he1 : 1 ≤ e := by omega
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  obtain ⟨hd2, hdm, hdmod, _, hdfac⟩ := sylow_props hp he1 hm1 hndvd' hnm P
  set d := Nat.card (Sylow p S)
  have hqd : q ≤ d :=
    hq.dvd_factorial.mp ((hcard ▸ Nat.dvd_of_mod_eq_zero hqdvd).trans hdfac)
  have ht_eq : d = 1 + (d / p) * p := by
    have := Nat.mod_add_div d p
    rw [hdmod, mul_comm] at this
    exact this.symm
  have ht1 : 1 ≤ d / p := by
    by_contra h0
    have : d / p = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [this, zero_mul, add_zero] at ht_eq; omega
  have htle : d / p ≤ m / p := Nat.div_le_div_right (Nat.le_of_dvd (by omega) hdm)
  have hcop : Nat.gcd (m / d) (p ^ e - 1) = 1 := by
    have h1 := noBadStep_sound m p (p ^ e - 1) q (m / p) hstep (d / p) ht1 htle
      (ht_eq ▸ Nat.mod_eq_zero_of_dvd hdm) (ht_eq ▸ hqd)
    rwa [← ht_eq] at h1
  exact not_coprime_of_sylow_simple hp he hm1 hndvd' hnm P hcop

/-- Helper turning `uniqueStep` into `Nat.card (Sylow p S) = ans`. -/
private lemma eq_of_uniqueStep {d m p pe1 q ans : ℕ} (hp : 0 < p)
    (hd2 : 2 ≤ d) (hdm : d ∣ m) (hmpos : 0 < m) (hdmod : d % p = 1) (hqd : q ≤ d)
    (hnc : Nat.gcd (m / d) pe1 ≠ 1) (hu : uniqueStep m p pe1 q ans (m / p) = true) :
    d = ans := by
  have ht_eq : d = 1 + (d / p) * p := by
    have := Nat.mod_add_div d p; rw [hdmod, mul_comm] at this; exact this.symm
  have ht1 : 1 ≤ d / p := by
    by_contra h0; have : d / p = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [this, zero_mul, add_zero] at ht_eq; omega
  have htle : d / p ≤ m / p := Nat.div_le_div_right (Nat.le_of_dvd hmpos hdm)
  have h1 := uniqueStep_sound m p pe1 q ans (m / p) hu (d / p) ht1 htle
    (ht_eq ▸ Nat.mod_eq_zero_of_dvd hdm) (ht_eq ▸ hqd) (ht_eq ▸ hnc)
  exact ht_eq.trans h1

private lemma eq_of_uniqueStepPlain {d m p ans B : ℕ}
    (hd2 : 2 ≤ d) (hdm : d ∣ m) (hdle : d ≤ B) (hdmod : d % p = 1)
    (hu : uniqueStepPlain m p ans (B / p) = true) : d = ans := by
  have ht_eq : d = 1 + (d / p) * p := by
    have := Nat.mod_add_div d p; rw [hdmod, mul_comm] at this; exact this.symm
  have ht1 : 1 ≤ d / p := by
    by_contra h0; have : d / p = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [this, zero_mul, add_zero] at ht_eq; omega
  have htle : d / p ≤ B / p := Nat.div_le_div_right hdle
  exact ht_eq.trans (uniqueStepPlain_sound m p ans (B / p) hu (d / p) ht1 htle
    (ht_eq ▸ Nat.mod_eq_zero_of_dvd hdm))

/-- Strip up to `fuel` factors of `p` from `x`. -/
private def stripPow (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if x % p = 0 then stripPow p fuel (x / p) else x

private lemma stripPow_ne_zero {p : ℕ} : ∀ fuel x : ℕ, x ≠ 0 → stripPow p fuel x ≠ 0 := by
  intro fuel
  induction fuel with
  | zero => intro x hx; exact hx
  | succ fuel ih =>
    intro x hx
    simp only [stripPow]
    split_ifs with h
    · apply ih
      intro h0
      have hm := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      rw [h0, mul_zero] at hm
      exact hx hm.symm
    · exact hx

private lemma dvd_stripPow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    ∀ fuel x : ℕ, q ∣ x → q ∣ stripPow p fuel x := by
  intro fuel
  induction fuel with
  | zero => intro x hx; exact hx
  | succ fuel ih =>
    intro x hx
    simp only [stripPow]
    split_ifs with h
    · apply ih
      have hmul : p * (x / p) = x := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
      have hcop : Nat.Coprime q p :=
        hq.coprime_iff_not_dvd.mpr fun hd =>
          hqp ((hp.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one)
      exact hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hx)
    · exact hx

/-- Smallest divisor `≥ d` up to `√u` (structural recursion; returns `u` if none found). -/
private def firstDivFrom (u : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => u
  | f + 1, d => if u < d * d then u else if u % d = 0 then d else firstDivFrom u f (d + 1)

private lemma firstDivFrom_dvd (u : ℕ) :
    ∀ f d : ℕ, firstDivFrom u f d ∣ u := by
  intro f
  induction f with
  | zero => intro d; exact dvd_rfl
  | succ f ih =>
    intro d; simp only [firstDivFrom]
    split_ifs with h1 h2
    · exact dvd_rfl
    · exact Nat.dvd_of_mod_eq_zero h2
    · exact ih (d + 1)

private lemma firstDivFrom_prime {u : ℕ} (hu : 1 < u) (hle : u ≤ 2300) :
    (firstDivFrom u 50 2).Prime := by
  have hge : ∀ f d : ℕ, 2 ≤ d → 2 ≤ firstDivFrom u f d := by
    intro f; induction f with
    | zero => intro d _; change 2 ≤ u; omega
    | succ f ih =>
      intro d hd; simp only [firstDivFrom]
      split_ifs with h1 h2
      · omega
      · exact hd
      · exact ih (d + 1) (by omega)
  have hmin : ∀ f d : ℕ, 2 ≤ d → u < (d + f) * (d + f) →
      ∀ m : ℕ, d ≤ m → m < firstDivFrom u f d → m * m ≤ u → u % m ≠ 0 := by
    intro f; induction f with
    | zero =>
      intro d _ hbig m hdm _ hmsq
      have : (d + 0) * (d + 0) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
      omega
    | succ f ih =>
      intro d hd hbig m hdm hmlt hmsq
      simp only [firstDivFrom] at hmlt
      split_ifs at hmlt with h1 h2
      · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
        omega
      · omega
      · rcases eq_or_lt_of_le hdm with rfl | hgt
        · exact h2
        · exact ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hbig) m hgt hmlt hmsq
  set s := firstDivFrom u 50 2
  have hs2 : 2 ≤ s := hge 50 2 le_rfl
  have hsu : s ∣ u := firstDivFrom_dvd u 50 2
  rw [Nat.prime_def_lt']
  refine ⟨hs2, fun m hm2 hms hdvd => ?_⟩
  have hmu : m ∣ u := hdvd.trans hsu
  have hbig : u < (2 + 50) * (2 + 50) := by omega
  by_cases hmsq : m * m ≤ u
  · exact hmin 50 2 le_rfl hbig m hm2 hms hmsq (Nat.mod_eq_zero_of_dvd hmu)
  · set t := s / m
    have hmt : m * t = s := Nat.mul_div_cancel' hdvd
    have ht2 : 2 ≤ t := by nlinarith
    have hts : t < s := by nlinarith
    have htsq : t * t ≤ u := by
      have hsle : s ≤ u := Nat.le_of_dvd (by omega) hsu
      have : t ≤ m := by nlinarith
      nlinarith
    have htu : t ∣ u := dvd_trans ⟨m, by linarith⟩ hsu
    exact hmin 50 2 le_rfl hbig t ht2 hts htsq (Nat.mod_eq_zero_of_dvd htu)

/-- True if `k` has at least two distinct prime divisors distinct from `p₀` (for `k ≤ 1000`). -/
private def hasTwoPrimesGt (p₀ k : ℕ) : Bool :=
  let u := stripPow p₀ 12 k
  if 1 < u then decide (1 < stripPow (firstDivFrom u 50 2) 12 u) else false

private lemma stripPow_le {p : ℕ} : ∀ fuel x : ℕ, stripPow p fuel x ≤ x := by
  intro fuel; induction fuel with
  | zero => intro x; exact le_rfl
  | succ fuel ih =>
    intro x; simp only [stripPow]
    split_ifs with h
    · exact (ih (x / p)).trans (Nat.div_le_self x p)
    · exact le_rfl

private lemma hasTwoPrimesGt_of_primes {p₀ k q r : ℕ} (hp₀ : p₀.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p₀ < q) (hqr : q < r) (hk0 : k ≠ 0) (hkle : k ≤ 2300)
    (hqk : q ∣ k) (hrk : r ∣ k) :
    hasTwoPrimesGt p₀ k = true := by
  set u := stripPow p₀ 12 k
  have hu0 : u ≠ 0 := stripPow_ne_zero 12 k hk0
  have hule : u ≤ 2300 := (stripPow_le 12 k).trans hkle
  have hqu : q ∣ u := dvd_stripPow hp₀ hq (by omega) 12 k hqk
  have hru : r ∣ u := dvd_stripPow hp₀ hr (by omega) 12 k hrk
  have hu1 : 1 < u := lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hqu)
  set s := firstDivFrom u 50 2
  have hs : s.Prime := firstDivFrom_prime hu1 hule
  have hv0 : stripPow s 12 u ≠ 0 := stripPow_ne_zero 12 u hu0
  have hv1 : 1 < stripPow s 12 u := by
    by_cases hqs : q = s
    · have hrv : r ∣ stripPow s 12 u := dvd_stripPow hs hr (by omega) 12 u hru
      exact lt_of_lt_of_le hr.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hrv)
    · have hqv : q ∣ stripPow s 12 u := dvd_stripPow hs hq hqs 12 u hqu
      exact lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) hqv)
  simp [hasTwoPrimesGt, u, s, hu1, hv1]

/-- Lemma A (Maximal Sylow intersection): if `p ^ e ∥ |S|` (`e ≥ 2`), `S` is simple, `1 < m`,
and `n_p % p ^ 2 ≠ 1`, then there is a subgroup `D` of order `p ^ (e - 1)` with `N_S(D) ≠ ⊤`,
`p ^ e ∣ |N_S(D)|`, and `2 ≤ n_p(N_S(D)) ≤ n_p(S)`, `n_p(N_S(D)) ∣ m`, `n_p(N_S(D)) % p = 1`,
`n_p(N_S(D)) * p ^ e ∣ |N_S(D)|`. -/
private lemma exists_max_sylow_inter {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p e m : ℕ} (hp : p.Prime) [Fact p.Prime] (he : 2 ≤ e) (hm : 1 < m) (hndvd : ¬ p ∣ m)
    (hcard : Nat.card S = p ^ e * m) (hmod : Nat.card (Sylow p S) % p ^ 2 ≠ 1) :
    ∃ D : Subgroup S,
      Nat.card D = p ^ (e - 1) ∧
      (Subgroup.normalizer (SetLike.coe D)) ≠ ⊤ ∧
      p ^ e ∣ Nat.card (Subgroup.normalizer (SetLike.coe D)) ∧
      2 ≤ Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) ∧
      Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) ≤ Nat.card (Sylow p S) ∧
      Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) ∣ m ∧
      Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) % p = 1 ∧
      Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) * p ^ e ∣ Nat.card (Subgroup.normalizer (SetLike.coe D)) := by
  classical
  have : Finite (Sylow p S) := finite_sylow S p
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p S))
  have hPcard : Nat.card (P : Subgroup S) = p ^ e := card_sylow_subgroup hp hcard hndvd P
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype (Sylow p S) := Fintype.ofFinite (Sylow p S)
  let _ : Fintype P.toSubgroup := Fintype.ofFinite P.toSubgroup
  let Y := {Q : Sylow p S // Q ≠ P}
  letI : MulAction P.toSubgroup Y :=
    { smul := fun g Q => ⟨g.1 • Q.1, fun heq => by
        apply Q.2
        have hgP : g.1 • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer g.2)
        exact MulAction.injective g.1 (heq.trans hgP.symm)⟩
      one_smul := fun _ => Subtype.ext (one_smul S _)
      mul_smul := fun g₁ g₂ Q => Subtype.ext (mul_smul g₁.1 g₂.1 Q.1) }
  have hmem_Q : ∀ (Q : Sylow p S) (g : P.toSubgroup),
      g.1 ∈ (Subgroup.normalizer (SetLike.coe Q.toSubgroup)) → g.1 ∈ Q.toSubgroup := by
    intro Q g hgn
    let N := (Subgroup.normalizer (SetLike.coe Q.toSubgroup))
    let Q' : Subgroup N := Q.toSubgroup.subgroupOf N
    have : Q'.Normal := Subgroup.normal_in_normalizer
    have hQ'card : Nat.card Q' = p ^ e := by
      have heqv := Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := Q.toSubgroup))
      rw [Nat.card_congr heqv.toEquiv]
      exact card_sylow_subgroup hp hcard hndvd Q
    obtain ⟨hd_dvd, _, hNcard⟩ := sylow_dvd_and_mod hp hndvd hcard Q
    have hquot_card : Nat.card (N ⧸ Q') = m / Nat.card (Sylow p S) := by
      have hi := Subgroup.index_mul_card Q'
      rw [hQ'card, hNcard, Subgroup.index_eq_card] at hi
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e) (by linarith)
    have hgp : ∃ k : ℕ, g ^ p ^ k = 1 := P.2 g
    obtain ⟨k, hk⟩ := hgp
    have hg1 : g.1 ^ p ^ k = 1 := congrArg Subtype.val hk
    let x : N ⧸ Q' := QuotientGroup.mk ⟨g.1, hgn⟩
    have hx1 : x ^ p ^ k = 1 := by
      change QuotientGroup.mk (⟨g.1, hgn⟩ ^ p ^ k : N) = 1
      have : (⟨g.1, hgn⟩ : N) ^ p ^ k = 1 := Subtype.ext hg1
      rw [this]; rfl
    have hx2 : x ^ (m / Nat.card (Sylow p S)) = 1 := by
      let _ : Fintype (N ⧸ Q') := Fintype.ofFinite (N ⧸ Q')
      have hf : Fintype.card (N ⧸ Q') = m / Nat.card (Sylow p S) := by
        rwa [← Nat.card_eq_fintype_card]
      rw [← hf]; exact pow_card_eq_one
    have hcop : Nat.Coprime (p ^ k) (m / Nat.card (Sylow p S)) :=
      (hp.coprime_iff_not_dvd.mpr fun h => hndvd (h.trans (Nat.div_dvd_of_dvd hd_dvd))).pow_left k
    have hx_one : x = 1 := by
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hx1) (orderOf_dvd_of_pow_eq_one hx2)
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hd
      exact orderOf_eq_one_iff.mp hd
    exact (QuotientGroup.eq_one_iff (N := Q') ⟨g.1, hgn⟩).mp hx_one
  have hstab_eq : ∀ Q : Y,
      Nat.card (MulAction.stabilizer P.toSubgroup Q) =
        Nat.card (P.toSubgroup ⊓ Q.1.toSubgroup : Subgroup S) := by
    intro Q
    refine Nat.card_congr
      { toFun := fun g => ⟨g.1.1, g.1.2, hmem_Q Q.1 g.1 (Sylow.smul_eq_iff_mem_normalizer.mp (congrArg Subtype.val g.2))⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext (Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer x.2.2))⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  have hexQ : ∃ Q : Y, Nat.card (P.toSubgroup ⊓ Q.1.toSubgroup : Subgroup S) = p ^ (e - 1) := by
    by_contra hno
    push Not at hno
    have hdvd_orb : ∀ Q : Y, p ^ 2 ∣ Fintype.card P.toSubgroup / Fintype.card (MulAction.stabilizer P.toSubgroup Q) := by
      intro Q
      set D := (P.toSubgroup ⊓ Q.1.toSubgroup : Subgroup S)
      have hDdvd : Nat.card D ∣ p ^ e := by rw [← hPcard]; exact Subgroup.card_dvd_of_le inf_le_left
      rw [Nat.dvd_prime_pow hp] at hDdvd
      obtain ⟨j, hje, hjeq⟩ := hDdvd
      have hj_ne_e : j ≠ e := by
        intro hjeq1
        have hinfP : D = P.toSubgroup := Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hjeq, hjeq1, hPcard])
        have hPQ : P.toSubgroup ≤ Q.1.toSubgroup := hinfP ▸ inf_le_right
        have hQcard : Nat.card (Q.1 : Subgroup S) = p ^ e := card_sylow_subgroup hp hcard hndvd Q.1
        have heq : P.toSubgroup = Q.1.toSubgroup :=
          Subgroup.eq_of_le_of_card_ge hPQ (by rw [hPcard, hQcard])
        exact Q.2 (Sylow.ext heq.symm)
      have hj_ne_e1 : j ≠ e - 1 := fun h => hno Q (by rw [hjeq, h])
      have hj_le : j + 2 ≤ e := by omega
      have hst : Fintype.card (MulAction.stabilizer P.toSubgroup Q) = p ^ j := by
        rw [← Nat.card_eq_fintype_card, hstab_eq Q, hjeq]
      have hFp : Fintype.card P.toSubgroup = p ^ e := by rwa [← Nat.card_eq_fintype_card]
      rw [hFp, hst, Nat.pow_div (by omega) hp.pos]
      exact pow_dvd_pow p (by omega)
    have hsum := MulAction.card_eq_sum_card_group_div_card_stabilizer P.toSubgroup Y
    have hdiv : p ^ 2 ∣ Fintype.card Y := by
      rw [hsum]
      exact Finset.dvd_sum fun b _ => hdvd_orb b.out
    have hYcard : Fintype.card Y = Nat.card (Sylow p S) - 1 := by
      have h := Fintype.card_subtype_compl (fun Q : Sylow p S => Q = P)
      simp only [Fintype.card_unique] at h
      rw [← Nat.card_eq_fintype_card (α := Sylow p S)] at h; exact h
    have hnp_pos : 1 ≤ Nat.card (Sylow p S) := Nat.card_pos
    rw [hYcard] at hdiv
    obtain ⟨t, ht⟩ := hdiv
    have hnp_eq : Nat.card (Sylow p S) = 1 + p ^ 2 * t := by omega
    have hp2_gt : 1 < p ^ 2 := by have := hp.two_le; nlinarith
    apply hmod
    rw [hnp_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2_gt]
  obtain ⟨⟨Q, hQP⟩, hDcard⟩ := hexQ
  set D := (P.toSubgroup ⊓ Q.toSubgroup : Subgroup S)
  have hQcard : Nat.card (Q : Subgroup S) = p ^ e := card_sylow_subgroup hp hcard hndvd Q
  have hnorm_of_idx_p : ∀ (R : Subgroup S), Nat.card R = p ^ e → D ≤ R → R ≤ (Subgroup.normalizer (SetLike.coe D)) := by
    intro R hRcard hDR
    have : Group.IsNilpotent R := (IsPGroup.of_card hRcard).isNilpotent
    let D' : Subgroup R := D.subgroupOf R
    have hD'card : Nat.card D' = p ^ (e - 1) := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDR).toEquiv, hDcard]
    have hD'lt : D' < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro htop
      rw [htop, Subgroup.card_top, hRcard] at hD'card
      have : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hlt_n := Group.normalizerCondition_of_isNilpotent D' hD'lt
    have hN'top : (Subgroup.normalizer (SetLike.coe D')) = ⊤ := by
      have hd : Nat.card (Subgroup.normalizer (SetLike.coe D')) ∣ p ^ e := by
        rw [← hRcard]; exact Subgroup.card_subgroup_dvd_card _
      have hgt : p ^ (e - 1) < Nat.card (Subgroup.normalizer (SetLike.coe D')) := hD'card ▸ subgroup_card_lt_card hlt_n
      rw [Nat.dvd_prime_pow hp] at hd
      obtain ⟨j, hje, hjeq⟩ := hd
      have hje' : j = e := by
        by_contra hne
        have : p ^ j ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      subst hje'
      exact Subgroup.eq_top_of_card_eq _ (by rw [hjeq, hRcard])
    intro r hr
    rw [Subgroup.mem_normalizer_iff]
    have hrn : (⟨r, hr⟩ : R) ∈ (Subgroup.normalizer (SetLike.coe D')) := hN'top ▸ Subgroup.mem_top _
    intro x
    constructor
    · intro hx
      have h1 := (Subgroup.mem_normalizer_iff.mp hrn ⟨x, hDR hx⟩).mp hx
      simpa [D', Subgroup.mem_subgroupOf] using h1
    · intro hx
      have hx' : r⁻¹ * (r * x * r⁻¹) * r ∈ D := by
        have hrinv : (⟨r⁻¹, R.inv_mem hr⟩ : R) ∈ (Subgroup.normalizer (SetLike.coe D')) := hN'top ▸ Subgroup.mem_top _
        have h1 := (Subgroup.mem_normalizer_iff.mp hrinv ⟨r * x * r⁻¹, hDR hx⟩).mp hx
        simpa [D', Subgroup.mem_subgroupOf] using h1
      simpa [mul_assoc] using hx'
  have hP_le_N : P.toSubgroup ≤ (Subgroup.normalizer (SetLike.coe D)) := hnorm_of_idx_p P.toSubgroup hPcard inf_le_left
  have hQ_le_N : Q.toSubgroup ≤ (Subgroup.normalizer (SetLike.coe D)) := hnorm_of_idx_p Q.toSubgroup hQcard inf_le_right
  have hN_ne_top : (Subgroup.normalizer (SetLike.coe D)) ≠ ⊤ := by
    intro htop
    have hDnorm : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hDnorm with hbot | hDtop
    · rw [hbot, Subgroup.card_bot] at hDcard
      have : p ≤ p ^ (e - 1) := Nat.le_self_pow (by omega) p
      have := hp.two_le; omega
    · rw [hDtop, Subgroup.card_top, hcard] at hDcard
      have : p ^ (e - 1) < p ^ e := Nat.pow_lt_pow_right hp.one_lt (by omega)
      have : p ^ e < p ^ e * m := lt_mul_of_one_lt_right (pow_pos hp.pos e) hm
      omega
  have hpe_dvd_N : p ^ e ∣ Nat.card (Subgroup.normalizer (SetLike.coe D)) := by
    rw [← hPcard]; exact Subgroup.card_dvd_of_le hP_le_N
  obtain ⟨m', hm'⟩ := hpe_dvd_N
  have hm'_dvd_m : m' ∣ m := by
    have hNd : Nat.card (Subgroup.normalizer (SetLike.coe D)) ∣ Nat.card S := Subgroup.card_subgroup_dvd_card _
    rw [hm', hcard] at hNd
    exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos e)).mp hNd
  have hndvd' : ¬ p ∣ m' := fun h => hndvd (h.trans hm'_dvd_m)
  let P' : Sylow p (Subgroup.normalizer (SetLike.coe D)) :=
    { toSubgroup := P.toSubgroup.subgroupOf (Subgroup.normalizer (SetLike.coe D))
      isPGroup' := IsPGroup.of_card (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv, hPcard])
      is_maximal' := fun {R} hR hle => by
        have hRd : Nat.card R ∣ p ^ e * m' := by rw [← hm']; exact Subgroup.card_subgroup_dvd_card R
        obtain ⟨k, hk⟩ := hR.exists_card_eq
        have hkp : p ^ k ∣ p ^ e := by
          have hcop : Nat.Coprime (p ^ k) m' := (hp.coprime_iff_not_dvd.mpr hndvd').pow_left k
          exact hcop.dvd_of_dvd_mul_right (hk ▸ hRd)
        have hP'card : Nat.card (P.toSubgroup.subgroupOf (Subgroup.normalizer (SetLike.coe D))) = p ^ e := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv, hPcard]
        exact (Subgroup.eq_of_le_of_card_ge hle (by
          rw [hP'card, hk]; exact Nat.le_of_dvd (pow_pos hp.pos e) hkp)).symm }
  let Q' : Sylow p (Subgroup.normalizer (SetLike.coe D)) :=
    { toSubgroup := Q.toSubgroup.subgroupOf (Subgroup.normalizer (SetLike.coe D))
      isPGroup' := IsPGroup.of_card (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_N).toEquiv, hQcard])
      is_maximal' := fun {R} hR hle => by
        have hRd : Nat.card R ∣ p ^ e * m' := by rw [← hm']; exact Subgroup.card_subgroup_dvd_card R
        obtain ⟨k, hk⟩ := hR.exists_card_eq
        have hkp : p ^ k ∣ p ^ e := by
          have hcop : Nat.Coprime (p ^ k) m' := (hp.coprime_iff_not_dvd.mpr hndvd').pow_left k
          exact hcop.dvd_of_dvd_mul_right (hk ▸ hRd)
        have hQ'card : Nat.card (Q.toSubgroup.subgroupOf (Subgroup.normalizer (SetLike.coe D))) = p ^ e := by
          rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_N).toEquiv, hQcard]
        exact (Subgroup.eq_of_le_of_card_ge hle (by
          rw [hQ'card, hk]; exact Nat.le_of_dvd (pow_pos hp.pos e) hkp)).symm }
  have hP'neQ' : P' ≠ Q' := by
    intro heq
    apply hQP
    apply Sylow.ext
    ext x
    constructor
    · intro hx
      have : (⟨x, hQ_le_N hx⟩ : (Subgroup.normalizer (SetLike.coe D))) ∈ Q'.toSubgroup := hx
      rw [← heq] at this; exact this
    · intro hx
      have : (⟨x, hP_le_N hx⟩ : (Subgroup.normalizer (SetLike.coe D))) ∈ P'.toSubgroup := hx
      rw [heq] at this; exact this
  have : Finite (Sylow p (Subgroup.normalizer (SetLike.coe D))) := finite_sylow (Subgroup.normalizer (SetLike.coe D)) p
  have hge2 : 2 ≤ Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) := by
    have : Nontrivial (Sylow p (Subgroup.normalizer (SetLike.coe D))) := ⟨⟨P', Q', hP'neQ'⟩⟩
    exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Nat.card_pos.ne', fun h1 => not_subsingleton (Sylow p (Subgroup.normalizer (SetLike.coe D)))
        (subsingleton_of_natCard_le_one h1.le)⟩
  let embed : Sylow p (Subgroup.normalizer (SetLike.coe D)) → Sylow p S := fun R =>
    { toSubgroup := R.toSubgroup.map (Subgroup.normalizer (SetLike.coe D)).subtype
      isPGroup' := IsPGroup.of_card (by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (Subgroup.normalizer (SetLike.coe D)).subtype_injective).toEquiv.symm]
        exact card_sylow_subgroup hp hm' hndvd' R)
      is_maximal' := fun {T} hT hle => by
        have hTd : Nat.card T ∣ p ^ e * m := by rw [← hcard]; exact Subgroup.card_subgroup_dvd_card T
        obtain ⟨k, hk⟩ := hT.exists_card_eq
        have hkp : p ^ k ∣ p ^ e :=
          ((hp.coprime_iff_not_dvd.mpr hndvd).pow_left k).dvd_of_dvd_mul_right (hk ▸ hTd)
        have hRcard : Nat.card (R.toSubgroup.map (Subgroup.normalizer (SetLike.coe D)).subtype) = p ^ e := by
          rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ (Subgroup.normalizer (SetLike.coe D)).subtype_injective).toEquiv.symm]
          exact card_sylow_subgroup hp hm' hndvd' R
        exact (Subgroup.eq_of_le_of_card_ge hle (by
          rw [hRcard, hk]; exact Nat.le_of_dvd (pow_pos hp.pos e) hkp)).symm }
  have hinj : Function.Injective embed := by
    intro R₁ R₂ h
    apply Sylow.ext
    have hmap : R₁.toSubgroup.map (Subgroup.normalizer (SetLike.coe D)).subtype = R₂.toSubgroup.map (Subgroup.normalizer (SetLike.coe D)).subtype :=
      congrArg Sylow.toSubgroup h
    exact Subgroup.map_injective (Subgroup.normalizer (SetLike.coe D)).subtype_injective hmap
  have hle_S : Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) ≤ Nat.card (Sylow p S) :=
    Nat.card_le_card_of_injective embed hinj
  obtain ⟨hd_m', hd_mod', _⟩ := sylow_dvd_and_mod hp hndvd' hm' P'
  have hmul_dvd : Nat.card (Sylow p (Subgroup.normalizer (SetLike.coe D))) * p ^ e ∣ Nat.card (Subgroup.normalizer (SetLike.coe D)) := by
    rw [hm', mul_comm (p ^ e) m']
    exact Nat.mul_dvd_mul_right hd_m' (p ^ e)
  exact ⟨D, hDcard, hN_ne_top, ⟨m', hm'⟩, hge2, hle_S, hd_m'.trans hm'_dvd_m, hd_mod', hmul_dvd⟩

/-- For odd `n < 60000` with `(minFac n)^3 ∣ n` and `≥ 3` distinct prime factors, either
`minFac n ∈ {3, 5}` or `n = 49049 = 7^3 * 11 * 13`. -/
private lemma minFac_eq_three_five_or_49049 {n : ℕ} (hodd : Odd n) (hcube : n.minFac ^ 3 ∣ n)
    (hge : 1 < n) (hlt : n < 60000)
    (hex : ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p ∣ n ∧ q ∣ n ∧ r ∣ n) :
    (n.minFac = 3 ∧ hasTwoPrimesGt 3 (n / 27) = true) ∨
    (n.minFac = 5 ∧ (n / 125) % 3 ≠ 0 ∧ hasTwoPrimesGt 5 (n / 125) = true) ∨
    n = 49049 := by
  obtain ⟨p, q, r, hp, hq, hr, hpq, hqr, hpn, hqn, hrn⟩ := hex
  set p₀ := n.minFac
  have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
  have hp₀_odd : Odd p₀ := hodd.of_dvd_nat (Nat.minFac_dvd n)
  have hq_odd : Odd q := hodd.of_dvd_nat hqn
  have hr_odd : Odd r := hodd.of_dvd_nat hrn
  have hp₀p : p₀ ≤ p := Nat.minFac_le_of_dvd hp.two_le hpn
  have hp₀q : p₀ + 2 ≤ q := by
    obtain ⟨a, ha⟩ := hp₀_odd; obtain ⟨b, hb⟩ := hq_odd; omega
  have hqr2 : q + 2 ≤ r := by
    obtain ⟨a, ha⟩ := hq_odd; obtain ⟨b, hb⟩ := hr_odd; omega
  have hcop1 : Nat.Coprime (p₀ ^ 3) q :=
    (hp₀.coprime_iff_not_dvd.mpr fun h => by
      have := (hq.eq_one_or_self_of_dvd p₀ h).resolve_left hp₀.ne_one; omega).pow_left 3
  have hcop2 : Nat.Coprime (p₀ ^ 3 * q) r := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hp₀.coprime_iff_not_dvd.mpr fun h => by
        have := (hr.eq_one_or_self_of_dvd p₀ h).resolve_left hp₀.ne_one; omega).pow_left 3
    · exact hq.coprime_iff_not_dvd.mpr fun h => by
        have := (hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one; omega
  have hprod_dvd : p₀ ^ 3 * q * r ∣ n :=
    hcop2.mul_dvd_of_dvd_of_dvd (hcop1.mul_dvd_of_dvd_of_dvd hcube hqn) hrn
  have hprod_le : p₀ ^ 3 * q * r ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
  have hp₀_lt11 : p₀ < 11 := by
    by_contra hge11; push Not at hge11
    have h1 : 11 ^ 3 ≤ p₀ ^ 3 := Nat.pow_le_pow_left hge11 3
    have h2 : 11 ^ 3 * 13 ≤ p₀ ^ 3 * q := Nat.mul_le_mul h1 (by omega)
    have : 11 ^ 3 * 13 * 15 ≤ p₀ ^ 3 * q * r := Nat.mul_le_mul h2 (by omega)
    omega
  have hp₀_357 : p₀ = 3 ∨ p₀ = 5 ∨ p₀ = 7 := by
    obtain ⟨a, ha⟩ := hp₀_odd
    have hne9 : p₀ ≠ 9 := fun h => by rw [h] at hp₀; exact absurd hp₀ (by decide)
    have := hp₀.two_le; omega
  rcases hp₀_357 with h3 | h5 | h7
  · left
    refine ⟨h3, ?_⟩
    have h27 : 27 ∣ n := by simpa [p₀, h3] using hcube
    have hmul : 27 * (n / 27) = n := Nat.mul_div_cancel' h27
    have hk0 : n / 27 ≠ 0 := by omega
    have hcq : Nat.Coprime q 27 := (by simpa [p₀, h3] using hcop1 : Nat.Coprime 27 q).symm
    have hcr : Nat.Coprime r 27 :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h => by
        have := (hr.eq_one_or_self_of_dvd 3 h).resolve_left (by decide); omega).pow_left 3).symm
    exact hasTwoPrimesGt_of_primes Nat.prime_three hq hr (by omega) hqr hk0 (by omega)
      (hcq.dvd_of_dvd_mul_left (hmul.symm ▸ hqn))
      (hcr.dvd_of_dvd_mul_left (hmul.symm ▸ hrn))
  · right; left
    have h125 : 125 ∣ n := by simpa [p₀, h5] using hcube
    have hmul : 125 * (n / 125) = n := Nat.mul_div_cancel' h125
    have hnd3 : (n / 125) % 3 ≠ 0 := by
      intro h0
      have h3d : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.div_dvd_of_dvd h125)
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3d
      omega
    have hk0 : n / 125 ≠ 0 := by omega
    have hcq : Nat.Coprime q 125 := (by simpa [p₀, h5] using hcop1 : Nat.Coprime 125 q).symm
    have hcr : Nat.Coprime r 125 :=
      (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
        have := (hr.eq_one_or_self_of_dvd 5 h).resolve_left (by decide); omega).pow_left 3).symm
    exact ⟨h5, hnd3, hasTwoPrimesGt_of_primes (by decide : Nat.Prime 5) hq hr (by omega) hqr hk0 (by omega)
      (hcq.dvd_of_dvd_mul_left (hmul.symm ▸ hqn))
      (hcr.dvd_of_dvd_mul_left (hmul.symm ▸ hrn))⟩
  · right; right
    rw [h7] at hprod_dvd hprod_le hp₀q
    have hq_ne9 : q ≠ 9 := fun h => by rw [h] at hq; exact absurd hq (by decide)
    have hq_ge11 : 11 ≤ q := by obtain ⟨a, ha⟩ := hq_odd; omega
    have hq_eq11 : q = 11 := by
      by_contra hne
      have hq13 : 13 ≤ q := by obtain ⟨a, ha⟩ := hq_odd; omega
      have h1 : 7 ^ 3 * 13 ≤ 7 ^ 3 * q := Nat.mul_le_mul_left _ hq13
      have : 7 ^ 3 * 13 * 15 ≤ 7 ^ 3 * q * r := Nat.mul_le_mul h1 (by omega)
      omega
    rw [hq_eq11] at hprod_dvd hprod_le hqr2
    have hr_ne15 : r ≠ 15 := fun h => by rw [h] at hr; exact absurd hr (by decide)
    have hr_eq13 : r = 13 := by
      by_contra hne
      have hr17 : 17 ≤ r := by obtain ⟨a, ha⟩ := hr_odd; omega
      have : 7 ^ 3 * 11 * 17 ≤ 7 ^ 3 * 11 * r := Nat.mul_le_mul_left _ hr17
      omega
    rw [hr_eq13] at hprod_dvd
    obtain ⟨t, ht⟩ := hprod_dvd
    have ht1 : t = 1 := by omega
    omega

/-- Count elements of prime order `p` when `p ∥ |K|`. -/
private lemma count_prime_elts_ge {K : Type*} [Group K] [Finite K] [Fintype K]
    {p m : ℕ} (hp : p.Prime) [Fact p.Prime] (hnd : ¬ p ∣ m) (hcm : Nat.card K = p ^ 1 * m) :
    Nat.card (Sylow p K) * (p - 1) ≤ (Finset.univ.filter (fun x : K => orderOf x = p)).card := by
  classical
  have : Finite (Sylow p K) := finite_sylow K p
  let _ : Fintype (Sylow p K) := Fintype.ofFinite (Sylow p K)
  let f : (P : Sylow p K) → Finset K := fun P =>
    Finset.univ.filter (fun x : K => x ∈ P.toSubgroup ∧ x ≠ 1)
  have hcard_f : ∀ P : Sylow p K, (f P).card = p - 1 := by
    intro P
    have hP : Nat.card (P : Subgroup K) = p := by
      simpa using card_sylow_subgroup hp hcm hnd P
    have h1 : (Finset.univ.filter (fun x : K => x ∈ P.toSubgroup)).card = p := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := P.toSubgroup)]; exact hP
    have h2 : f P = (Finset.univ.filter (fun x : K => x ∈ P.toSubgroup)).erase 1 := by
      ext x; simp [f, and_comm]
    rw [h2, Finset.card_erase_of_mem (by simp [P.toSubgroup.one_mem]), h1]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow p K)) f := by
    intro P₁ _ P₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    apply hne; apply Sylow.ext
    have hP1 : Nat.card (P₁ : Subgroup K) = p := by simpa using card_sylow_subgroup hp hcm hnd P₁
    have hP2 : Nat.card (P₂ : Subgroup K) = p := by simpa using card_sylow_subgroup hp hcm hnd P₂
    have hz_card : Nat.card (Subgroup.zpowers x) = p := by
      have hd : Nat.card (Subgroup.zpowers x) ∣ p := by
        rw [← hP1]; exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hx₁.1)
      rcases hp.eq_one_or_self_of_dvd _ hd with h1 | hp'
      · exfalso; rw [Nat.card_zpowers, orderOf_eq_one_iff] at h1; exact hx₁.2 h1
      · exact hp'
    exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₁.1) (by rw [hz_card, hP1])).symm.trans
      (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hx₂.1) (by rw [hz_card, hP2]))
  have hsub : Finset.biUnion Finset.univ f ⊆ Finset.univ.filter (fun x : K => orderOf x = p) := by
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f, Finset.mem_filter] at hx ⊢
    obtain ⟨P, hxP, hx1⟩ := hx
    have hP : Nat.card (P : Subgroup K) = p := by simpa using card_sylow_subgroup hp hcm hnd P
    have hd : orderOf x ∣ p := by
      rw [← Nat.card_zpowers, ← hP]; exact Subgroup.card_dvd_of_le (Subgroup.zpowers_le.mpr hxP)
    exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left (fun ho => hx1 (orderOf_eq_one_iff.mp ho))
  calc Nat.card (Sylow p K) * (p - 1)
      = Fintype.card (Sylow p K) * (p - 1) := by rw [Nat.card_eq_fintype_card]
    _ = ∑ P : Sylow p K, (f P).card := by simp only [hcard_f, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (Finset.biUnion Finset.univ f).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ.filter (fun x : K => orderOf x = p)).card := Finset.card_le_card hsub

/-- Lift a normal Sylow `p`-subgroup of `M ◁ G` (when `M` has a unique Sylow `p`-subgroup)
to a normal subgroup of `G` of the same cardinality. -/
private lemma normal_unique_sylow_of_normal {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) [Fact p.Prime] {M : Subgroup G} (hMN : M.Normal)
    {e mM : ℕ} (hnd : ¬ p ∣ mM) (hMc : Nat.card M = p ^ e * mM)
    (h1 : Nat.card (Sylow p M) = 1) :
    ∃ R : Subgroup G, R.Normal ∧ Nat.card R = p ^ e := by
  have : Finite (Sylow p M) := finite_sylow M p
  have hsub : Subsingleton (Sylow p M) := subsingleton_of_natCard_le_one h1.le
  obtain ⟨R₀⟩ := (inferInstance : Nonempty (Sylow p M))
  have hR₀c : Nat.card (R₀ : Subgroup M) = p ^ e := card_sylow_subgroup hp hMc hnd R₀
  let R : Subgroup G := R₀.toSubgroup.map M.subtype
  have hRc : Nat.card R = p ^ e := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ M.subtype_injective).toEquiv.symm, hR₀c]
  have hRN : R.Normal := ⟨fun r hr g => by
    obtain ⟨m, hm, rfl⟩ := hr
    let c : M ≃* M :=
      { toFun := fun z => ⟨g * z.1 * g⁻¹, hMN.conj_mem z.1 z.2 g⟩
        invFun := fun z => ⟨g⁻¹ * z.1 * g, by
          have := hMN.conj_mem z.1 z.2 g⁻¹; simpa [inv_inv] using this⟩
        left_inv := fun z => Subtype.ext (by group)
        right_inv := fun z => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    let R₁ : Sylow p M :=
      { toSubgroup := R₀.toSubgroup.map c.toMonoidHom
        isPGroup' := IsPGroup.of_card (by
          rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ c.injective).toEquiv.symm, hR₀c])
        is_maximal' := fun {T} hT hle => by
          obtain ⟨k, hk⟩ := hT.exists_card_eq
          have hTd : Nat.card T ∣ p ^ e * mM := by rw [← hMc]; exact Subgroup.card_subgroup_dvd_card T
          have hkp : p ^ k ∣ p ^ e :=
            ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k).dvd_of_dvd_mul_right (hk ▸ hTd)
          have hR1c : Nat.card (R₀.toSubgroup.map c.toMonoidHom) = p ^ e := by
            rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ c.injective).toEquiv.symm, hR₀c]
          exact (Subgroup.eq_of_le_of_card_ge hle (by
            rw [hR1c, hk]; exact Nat.le_of_dvd (pow_pos hp.pos e) hkp)).symm }
    have heq : R₁ = R₀ := Subsingleton.elim R₁ R₀
    have hmem : c m ∈ R₀.toSubgroup := by
      rw [← heq]; exact ⟨m, hm, rfl⟩
    exact ⟨c m, hmem, rfl⟩⟩
  exact ⟨R, hRN, hRc⟩

/-- A normal subgroup of order `p ^ e` (where `p ^ e ∥ |G|`) forces `n_p(G) = 1`. -/
private lemma card_sylow_eq_one_of_normal_subgroup {G : Type*} [Group G] [Finite G]
    {p e m : ℕ} (hp : p.Prime) [Fact p.Prime] (hnd : ¬ p ∣ m) (hGc : Nat.card G = p ^ e * m)
    {M : Subgroup G} (hMN : M.Normal) (hMc : Nat.card M = p ^ e) :
    Nat.card (Sylow p G) = 1 := by
  have : Finite (Sylow p G) := finite_sylow G p
  let P : Sylow p G :=
    { toSubgroup := M
      isPGroup' := IsPGroup.of_card hMc
      is_maximal' := fun {R} hR hle => by
        obtain ⟨k, hk⟩ := hR.exists_card_eq
        have hRd : Nat.card R ∣ p ^ e * m := by rw [← hGc]; exact Subgroup.card_subgroup_dvd_card R
        have hkp : p ^ k ∣ p ^ e :=
          ((hp.coprime_iff_not_dvd.mpr hnd).pow_left k).dvd_of_dvd_mul_right (hk ▸ hRd)
        exact (Subgroup.eq_of_le_of_card_ge hle (by
          rw [hMc, hk]; exact Nat.le_of_dvd (pow_pos hp.pos e) hkp)).symm }
  have hsub : Subsingleton (Sylow p G) := ⟨fun R₁ R₂ => by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P R₁
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P R₂
    have hg : g • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr
      ((Subgroup.normalizer_eq_top_iff.mpr hMN) ▸ Subgroup.mem_top g)
    have hh : h • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr
      ((Subgroup.normalizer_eq_top_iff.mpr hMN) ▸ Subgroup.mem_top h)
    rw [hg, hh]⟩
  exact Nat.card_unique

/-- Lift a normal Sylow `q`-subgroup of `K ⧸ P` (order `q`) to a normal subgroup of `K` of order `|P| * q`. -/
private lemma lift_normal_sylow_from_quot {K : Type*} [Group K] [Finite K]
    {P : Subgroup K} [P.Normal] {q mQ pOrd : ℕ} (hq : q.Prime) [Fact q.Prime]
    (hPc : Nat.card P = pOrd) (hQc : Nat.card (K ⧸ P) = q * mQ) (hnd : ¬ q ∣ mQ)
    (hq1 : Nat.card (Sylow q (K ⧸ P)) = 1) :
    ∃ M : Subgroup K, M.Normal ∧ Nat.card M = pOrd * q := by
  have : Finite (Sylow q (K ⧸ P)) := finite_sylow (K ⧸ P) q
  have hsub : Subsingleton (Sylow q (K ⧸ P)) := subsingleton_of_natCard_le_one hq1.le
  obtain ⟨Qbar⟩ := (inferInstance : Nonempty (Sylow q (K ⧸ P)))
  have hQbarN : Qbar.toSubgroup.Normal := Qbar.normal_of_subsingleton
  have hQbarc : Nat.card (Qbar : Subgroup (K ⧸ P)) = q := by
    simpa using card_sylow_subgroup (e := 1) hq (by simpa using hQc) hnd Qbar
  let M : Subgroup K := Qbar.toSubgroup.comap (QuotientGroup.mk' P)
  have hMN : M.Normal := hQbarN.comap (QuotientGroup.mk' P)
  have hMc : Nat.card M = pOrd * q := by
    have hK : Nat.card K = pOrd * (q * mQ) := by
      have hi := Subgroup.index_mul_card P
      rw [Subgroup.index_eq_card, hQc, hPc] at hi
      linarith
    have hidx : M.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective P)
    have h1 := Subgroup.index_mul_card M
    have h2 := Subgroup.index_mul_card Qbar.toSubgroup
    rw [hQc, hQbarc] at h2
    have hmQ_pos : 0 < mQ := by
      have : 0 < Nat.card (K ⧸ P) := Nat.card_pos; nlinarith [hq.pos]
    have hqi : Qbar.toSubgroup.index = mQ := by
      have : Qbar.toSubgroup.index * q = mQ * q := by linarith
      exact Nat.eq_of_mul_eq_mul_right hq.pos this
    rw [hidx, hqi, hK] at h1
    have : mQ * Nat.card M = mQ * (pOrd * q) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hmQ_pos this
  exact ⟨M, hMN, hMc⟩

/-- Every group of order `105 = 3 * 5 * 7` has a normal Sylow `7`-subgroup. -/
private lemma card_105_normal_sylow7 {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 105) : ∃ Q : Subgroup K, Q.Normal ∧ Nat.card Q = 7 := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Finite (Sylow 5 K) := finite_sylow K 5
  have : Finite (Sylow 7 K) := finite_sylow K 7
  let _ : Fintype K := Fintype.ofFinite K
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 5 K))
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 7 K))
  obtain ⟨hd5, hm5, _⟩ := sylow_dvd_and_mod (p := 5) (e := 1) (m := 21) (by decide) (by decide) (by omega) P₀
  obtain ⟨hd7, hm7, _⟩ := sylow_dvd_and_mod (p := 7) (e := 1) (m := 15) (by decide) (by decide) (by omega) Q₀
  by_cases h7_1 : Nat.card (Sylow 7 K) = 1
  · have : Subsingleton (Sylow 7 K) := subsingleton_of_natCard_le_one h7_1.le
    exact ⟨Q₀.toSubgroup, Q₀.normal_of_subsingleton, by
      simpa using card_sylow_subgroup (p := 7) (e := 1) (m := 15) (by decide) (by omega) (by decide) Q₀⟩
  · have h7_15 : Nat.card (Sylow 7 K) = 15 := by
      have : 0 < Nat.card (Sylow 7 K) := Nat.card_pos
      exact eq_of_uniqueStepPlain (by omega) hd7 (Nat.le_of_dvd (by decide) hd7) hm7 (by decide)
    by_cases h5_1 : Nat.card (Sylow 5 K) = 1
    · have : Subsingleton (Sylow 5 K) := subsingleton_of_natCard_le_one h5_1.le
      haveI : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
      have hPc : Nat.card P₀.toSubgroup = 5 := by
        simpa using card_sylow_subgroup (p := 5) (e := 1) (m := 21) (by decide) (by omega) (by decide) P₀
      have hQc : Nat.card (K ⧸ P₀.toSubgroup) = 7 * 3 := by
        have hi := Subgroup.index_mul_card P₀.toSubgroup
        rw [Subgroup.index_eq_card, hPc, hK] at hi; omega
      have : Finite (Sylow 7 (K ⧸ P₀.toSubgroup)) := finite_sylow _ 7
      obtain ⟨Qb⟩ := (inferInstance : Nonempty (Sylow 7 (K ⧸ P₀.toSubgroup)))
      obtain ⟨hd, hm, _⟩ := sylow_dvd_and_mod (p := 7) (e := 1) (m := 3) (by decide) (by decide) (by simpa using hQc) Qb
      have hq1 : Nat.card (Sylow 7 (K ⧸ P₀.toSubgroup)) = 1 := by
        have := Nat.le_of_dvd (by decide) hd; have : 0 < Nat.card (Sylow 7 (K ⧸ P₀.toSubgroup)) := Nat.card_pos; omega
      obtain ⟨M, hMN, hMc⟩ := lift_normal_sylow_from_quot (q := 7) (mQ := 3) (pOrd := 5)
        (by decide) hPc hQc (by decide) hq1
      have : Finite (Sylow 7 M) := finite_sylow M 7
      obtain ⟨Rm⟩ := (inferInstance : Nonempty (Sylow 7 M))
      obtain ⟨hdM, hmM, _⟩ := sylow_dvd_and_mod (p := 7) (e := 1) (m := 5) (by decide) (by decide) (by omega) Rm
      have hm1 : Nat.card (Sylow 7 M) = 1 := by
        have := Nat.le_of_dvd (by decide) hdM; have : 0 < Nat.card (Sylow 7 M) := Nat.card_pos; omega
      obtain ⟨R, hRN, hRc⟩ := normal_unique_sylow_of_normal (p := 7) (e := 1) (mM := 5)
        (by decide) hMN (by decide) (by omega) hm1
      exact ⟨R, hRN, by simpa using hRc⟩
    · exfalso
      have h5_21 : Nat.card (Sylow 5 K) = 21 := by
        have : 0 < Nat.card (Sylow 5 K) := Nat.card_pos
        exact eq_of_uniqueStepPlain (by omega) hd5 (Nat.le_of_dvd (by decide) hd5) hm5 (by decide)
      have c5 : 84 ≤ (Finset.univ.filter (fun x : K => orderOf x = 5)).card := by
        have := count_prime_elts_ge (K := K) (p := 5) (m := 21) (by decide) (by decide) (by omega); omega
      have c7 : 90 ≤ (Finset.univ.filter (fun x : K => orderOf x = 7)).card := by
        have := count_prime_elts_ge (K := K) (p := 7) (m := 15) (by decide) (by decide) (by omega); omega
      have hd57 : Disjoint (Finset.univ.filter (fun x : K => orderOf x = 5))
          (Finset.univ.filter (fun x : K => orderOf x = 7)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_filter] at hx1 hx2; omega
      have htot := Finset.card_le_univ
        (Finset.univ.filter (fun x : K => orderOf x = 5) ∪ Finset.univ.filter (fun x : K => orderOf x = 7))
      rw [Finset.card_union_of_disjoint hd57, ← Nat.card_eq_fintype_card, hK] at htot; omega

/-- Every group of order `315 = 9 * 5 * 7` has a normal Sylow `7`-subgroup. -/
private lemma card_315_normal_sylow7 {K : Type*} [Group K] [Finite K]
    (hK : Nat.card K = 315) : ∃ Q : Subgroup K, Q.Normal ∧ Nat.card Q = 7 := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Finite (Sylow 5 K) := finite_sylow K 5
  have : Finite (Sylow 7 K) := finite_sylow K 7
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (Sylow 5 K) := Fintype.ofFinite (Sylow 5 K)
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 5 K))
  obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 7 K))
  obtain ⟨hd5, hm5, _⟩ := sylow_dvd_and_mod (p := 5) (e := 1) (m := 63) (by decide) (by decide) (by omega) P₀
  obtain ⟨hd7, hm7, _⟩ := sylow_dvd_and_mod (p := 7) (e := 1) (m := 45) (by decide) (by decide) (by omega) Q₀
  by_cases h7_1 : Nat.card (Sylow 7 K) = 1
  · have : Subsingleton (Sylow 7 K) := subsingleton_of_natCard_le_one h7_1.le
    exact ⟨Q₀.toSubgroup, Q₀.normal_of_subsingleton, by
      simpa using card_sylow_subgroup (p := 7) (e := 1) (m := 45) (by decide) (by omega) (by decide) Q₀⟩
  · have h7_15 : Nat.card (Sylow 7 K) = 15 := by
      have : 0 < Nat.card (Sylow 7 K) := Nat.card_pos
      exact eq_of_uniqueStepPlain (by omega) hd7 (Nat.le_of_dvd (by decide) hd7) hm7 (by decide)
    by_cases h5_1 : Nat.card (Sylow 5 K) = 1
    · have : Subsingleton (Sylow 5 K) := subsingleton_of_natCard_le_one h5_1.le
      haveI : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
      have hPc : Nat.card P₀.toSubgroup = 5 := by
        simpa using card_sylow_subgroup (p := 5) (e := 1) (m := 63) (by decide) (by omega) (by decide) P₀
      have hQc : Nat.card (K ⧸ P₀.toSubgroup) = 7 * 9 := by
        have hi := Subgroup.index_mul_card P₀.toSubgroup
        rw [Subgroup.index_eq_card, hPc, hK] at hi; omega
      have : Finite (Sylow 7 (K ⧸ P₀.toSubgroup)) := finite_sylow _ 7
      obtain ⟨Qb⟩ := (inferInstance : Nonempty (Sylow 7 (K ⧸ P₀.toSubgroup)))
      obtain ⟨hd, hm, _⟩ := sylow_dvd_and_mod (p := 7) (e := 1) (m := 9) (by decide) (by decide) (by simpa using hQc) Qb
      have hq1 : Nat.card (Sylow 7 (K ⧸ P₀.toSubgroup)) = 1 := by
        have hle := Nat.le_of_dvd (by decide) hd
        have : 0 < Nat.card (Sylow 7 (K ⧸ P₀.toSubgroup)) := Nat.card_pos
        have hne8 : Nat.card (Sylow 7 (K ⧸ P₀.toSubgroup)) ≠ 8 := fun h => by rw [h] at hd; exact absurd hd (by decide)
        omega
      obtain ⟨M, hMN, hMc⟩ := lift_normal_sylow_from_quot (q := 7) (mQ := 9) (pOrd := 5)
        (by decide) hPc hQc (by decide) hq1
      have : Finite (Sylow 7 M) := finite_sylow M 7
      obtain ⟨Rm⟩ := (inferInstance : Nonempty (Sylow 7 M))
      obtain ⟨hdM, hmM, _⟩ := sylow_dvd_and_mod (p := 7) (e := 1) (m := 5) (by decide) (by decide) (by omega) Rm
      have hm1 : Nat.card (Sylow 7 M) = 1 := by
        have := Nat.le_of_dvd (by decide) hdM; have : 0 < Nat.card (Sylow 7 M) := Nat.card_pos; omega
      obtain ⟨R, hRN, hRc⟩ := normal_unique_sylow_of_normal (p := 7) (e := 1) (mM := 5)
        (by decide) hMN (by decide) (by omega) hm1
      exact ⟨R, hRN, by simpa using hRc⟩
    · exfalso
      have h5_21 : Nat.card (Sylow 5 K) = 21 := by
        have : 0 < Nat.card (Sylow 5 K) := Nat.card_pos
        exact eq_of_uniqueStepPlain (by omega) hd5 (Nat.le_of_dvd (by decide) hd5) hm5 (by decide)
      -- Count elements of order 15: each `N_K(P)` has order 15 and contributes 8 disjoint elements of order 15
      let f15 : Sylow 5 K → Finset K := fun P =>
        Finset.univ.filter (fun x : K => x ∈ Subgroup.normalizer (SetLike.coe P.toSubgroup) ∧ orderOf x = 15)
      have hcard_f15 : ∀ P : Sylow 5 K, 8 ≤ (f15 P).card := by
        intro P
        let N := Subgroup.normalizer (SetLike.coe P.toSubgroup)
        have hNc : Nat.card N = 15 := by
          have hm := card_sylow_mul_card_normalizer P
          change Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) = 15
          rw [h5_21, hK] at hm; omega
        have : Finite (Sylow 3 N) := finite_sylow N 3
        have : Finite (Sylow 5 N) := finite_sylow N 5
        obtain ⟨S3⟩ := (inferInstance : Nonempty (Sylow 3 N))
        obtain ⟨S5⟩ := (inferInstance : Nonempty (Sylow 5 N))
        obtain ⟨hd3N, hm3N, _⟩ := sylow_dvd_and_mod (p := 3) (e := 1) (m := 5) (by decide) (by decide) (by omega) S3
        obtain ⟨hd5N, hm5N, _⟩ := sylow_dvd_and_mod (p := 5) (e := 1) (m := 3) (by decide) (by decide) (by omega) S5
        have h3N1 : Nat.card (Sylow 3 N) = 1 := by
          have := Nat.le_of_dvd (by decide) hd3N; have : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
          have hne4 : Nat.card (Sylow 3 N) ≠ 4 := fun h => by rw [h] at hd3N; exact absurd hd3N (by decide)
          omega
        have h5N1 : Nat.card (Sylow 5 N) = 1 := by
          have := Nat.le_of_dvd (by decide) hd5N; have : 0 < Nat.card (Sylow 5 N) := Nat.card_pos; omega
        haveI : Subsingleton (Sylow 3 N) := subsingleton_of_natCard_le_one h3N1.le
        haveI : Subsingleton (Sylow 5 N) := subsingleton_of_natCard_le_one h5N1.le
        have hS3c : Nat.card S3.toSubgroup = 3 := by
          simpa using card_sylow_subgroup (p := 3) (e := 1) (m := 5) (by decide) (by omega) (by decide) S3
        have hS5c : Nat.card S5.toSubgroup = 5 := by
          simpa using card_sylow_subgroup (p := 5) (e := 1) (m := 3) (by decide) (by omega) (by decide) S5
        let Nf : Finset K := Finset.univ.filter (fun x : K => x ∈ N)
        let A3 : Finset K := Finset.univ.filter (fun x : K => x ∈ S3.toSubgroup.map N.subtype)
        let A5 : Finset K := Finset.univ.filter (fun x : K => x ∈ S5.toSubgroup.map N.subtype)
        have hNfc : Nf.card = 15 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := N)]; exact hNc
        have hA3c : A3.card = 3 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := S3.toSubgroup.map N.subtype),
              Nat.card_congr (Subgroup.equivMapOfInjective _ _ N.subtype_injective).toEquiv.symm, hS3c]
        have hA5c : A5.card = 5 := by
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card (α := S5.toSubgroup.map N.subtype),
              Nat.card_congr (Subgroup.equivMapOfInjective _ _ N.subtype_injective).toEquiv.symm, hS5c]
        have hsub : Nf ⊆ f15 P ∪ (A3 ∪ A5) := by
          intro x hx
          simp only [Nf, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          let xn : N := ⟨x, hx⟩
          have hd : orderOf x ∣ 15 := by
            have := orderOf_dvd_natCard xn
            rw [← Subgroup.orderOf_coe xn, hNc] at this; exact this
          have hcases : orderOf x = 1 ∨ orderOf x = 3 ∨ orderOf x = 5 ∨ orderOf x = 15 := by
            have hle := Nat.le_of_dvd (by decide) hd
            have hpos := orderOf_pos x
            interval_cases (orderOf x) <;> simp_all
          simp only [Finset.mem_union, f15, A3, A5, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hcases with h1 | h3 | h5 | h15
          · right; left; rw [orderOf_eq_one_iff.mp h1]; exact (S3.toSubgroup.map N.subtype).one_mem
          · right; left
            let T : Sylow 3 N :=
              { toSubgroup := Subgroup.zpowers xn
                isPGroup' := IsPGroup.of_card (by
                  rw [Nat.card_zpowers, ← Subgroup.orderOf_coe xn]; exact h3.trans (pow_one 3).symm)
                is_maximal' := fun {R} hR hle => by
                  obtain ⟨j, hj⟩ := hR.exists_card_eq
                  have hRd : Nat.card R ∣ 3 * 5 := by change Nat.card R ∣ 15; rw [← hNc]; exact Subgroup.card_subgroup_dvd_card R
                  have hjp : 3 ^ j ∣ 3 := (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr (by decide)).pow_left j).dvd_of_dvd_mul_right (hj ▸ hRd)
                  exact (Subgroup.eq_of_le_of_card_ge hle (by
                    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe xn, h3, hj]; exact Nat.le_of_dvd (by decide) hjp)).symm }
            have : T = S3 := Subsingleton.elim T S3
            exact ⟨xn, this ▸ Subgroup.mem_zpowers xn, rfl⟩
          · right; right
            let T : Sylow 5 N :=
              { toSubgroup := Subgroup.zpowers xn
                isPGroup' := IsPGroup.of_card (by
                  rw [Nat.card_zpowers, ← Subgroup.orderOf_coe xn]; exact h5.trans (pow_one 5).symm)
                is_maximal' := fun {R} hR hle => by
                  obtain ⟨j, hj⟩ := hR.exists_card_eq
                  have hRd : Nat.card R ∣ 5 * 3 := by change Nat.card R ∣ 15; rw [← hNc]; exact Subgroup.card_subgroup_dvd_card R
                  have hjp : 5 ^ j ∣ 5 := (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by decide)).pow_left j).dvd_of_dvd_mul_right (hj ▸ hRd)
                  exact (Subgroup.eq_of_le_of_card_ge hle (by
                    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe xn, h5, hj]; exact Nat.le_of_dvd (by decide) hjp)).symm }
            have : T = S5 := Subsingleton.elim T S5
            exact ⟨xn, this ▸ Subgroup.mem_zpowers xn, rfl⟩
          · left; exact ⟨hx, h15⟩
        have h1mem : (1 : K) ∈ A3 ∩ A5 :=
          Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S3.toSubgroup.map N.subtype).one_mem⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (S5.toSubgroup.map N.subtype).one_mem⟩⟩
        have hi_pos : 1 ≤ (A3 ∩ A5).card := Finset.card_pos.mpr ⟨1, h1mem⟩
        have hu : (A3 ∪ A5).card ≤ 7 := by
          have := Finset.card_union_add_card_inter A3 A5; omega
        have hle := Finset.card_le_card hsub
        have hu2 := Finset.card_union_le (f15 P) (A3 ∪ A5)
        omega
      have hpow3_mem : ∀ (P : Sylow 5 K) (x : K), x ∈ f15 P → x ^ 3 ∈ P.toSubgroup ∧ x ^ 3 ≠ 1 := by
        intro P x hx
        simp only [f15, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        let N := Subgroup.normalizer (SetLike.coe P.toSubgroup)
        have hNc : Nat.card N = 15 := by
          have hm := card_sylow_mul_card_normalizer P
          change Nat.card (Subgroup.normalizer (SetLike.coe P.toSubgroup)) = 15
          rw [h5_21, hK] at hm; omega
        have ho3 : orderOf (x ^ 3) = 5 := by
          rw [orderOf_pow, hx.2]; decide
        have hne1 : x ^ 3 ≠ 1 := fun h => by rw [h, orderOf_one] at ho3; exact absurd ho3 (by decide)
        have : Finite (Sylow 5 N) := finite_sylow N 5
        obtain ⟨S5⟩ := (inferInstance : Nonempty (Sylow 5 N))
        obtain ⟨hd5N, hm5N, _⟩ := sylow_dvd_and_mod (p := 5) (e := 1) (m := 3) (by decide) (by decide) (by omega) S5
        have h5N1 : Nat.card (Sylow 5 N) = 1 := by
          have := Nat.le_of_dvd (by decide) hd5N; have : 0 < Nat.card (Sylow 5 N) := Nat.card_pos; omega
        haveI : Subsingleton (Sylow 5 N) := subsingleton_of_natCard_le_one h5N1.le
        have hPc : Nat.card P.toSubgroup = 5 := by
          simpa using card_sylow_subgroup (p := 5) (e := 1) (m := 63) (by decide) (by omega) (by decide) P
        let PN : Sylow 5 N :=
          { toSubgroup := P.toSubgroup.subgroupOf N
            isPGroup' := IsPGroup.of_card (by
              have heq := Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := P.toSubgroup))
              rw [Nat.card_congr heq.toEquiv]; exact hPc.trans (pow_one 5).symm)
            is_maximal' := fun {R} hR hle => by
              obtain ⟨j, hj⟩ := hR.exists_card_eq
              have hRd : Nat.card R ∣ 5 * 3 := by change Nat.card R ∣ 15; rw [← hNc]; exact Subgroup.card_subgroup_dvd_card R
              have hjp : 5 ^ j ∣ 5 := (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by decide)).pow_left j).dvd_of_dvd_mul_right (hj ▸ hRd)
              have heq := Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := P.toSubgroup))
              exact (Subgroup.eq_of_le_of_card_ge hle (by
                rw [Nat.card_congr heq.toEquiv, hPc, hj]; exact Nat.le_of_dvd (by decide) hjp)).symm }
        let yN : N := ⟨x ^ 3, N.pow_mem hx.1 3⟩
        let TN : Sylow 5 N :=
          { toSubgroup := Subgroup.zpowers yN
            isPGroup' := IsPGroup.of_card (by
              rw [Nat.card_zpowers, ← Subgroup.orderOf_coe yN]; exact ho3.trans (pow_one 5).symm)
            is_maximal' := fun {R} hR hle => by
              obtain ⟨j, hj⟩ := hR.exists_card_eq
              have hRd : Nat.card R ∣ 5 * 3 := by change Nat.card R ∣ 15; rw [← hNc]; exact Subgroup.card_subgroup_dvd_card R
              have hjp : 5 ^ j ∣ 5 := (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by decide)).pow_left j).dvd_of_dvd_mul_right (hj ▸ hRd)
              exact (Subgroup.eq_of_le_of_card_ge hle (by
                rw [Nat.card_zpowers, ← Subgroup.orderOf_coe yN, ho3, hj]; exact Nat.le_of_dvd (by decide) hjp)).symm }
        have hmem : yN ∈ PN.toSubgroup := (Subsingleton.elim TN PN) ▸ Subgroup.mem_zpowers yN
        exact ⟨hmem, hne1⟩
      have hdisj15 : Set.PairwiseDisjoint (Finset.univ : Finset (Sylow 5 K)) f15 := by
        intro P₁ _ P₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨h1, hne1⟩ := hpow3_mem P₁ x hx1
        obtain ⟨h2, _⟩ := hpow3_mem P₂ x hx2
        have hP1 : Nat.card P₁.toSubgroup = 5 := by
          simpa using card_sylow_subgroup (p := 5) (e := 1) (m := 63) (by decide) (by omega) (by decide) P₁
        have hP2 : Nat.card P₂.toSubgroup = 5 := by
          simpa using card_sylow_subgroup (p := 5) (e := 1) (m := 63) (by decide) (by omega) (by decide) P₂
        have ho : orderOf (x ^ 3) = 5 := by
          simp only [f15, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
          rw [orderOf_pow, hx1.2]; decide
        apply hne; apply Sylow.ext
        exact (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h1) (by rw [Nat.card_zpowers, ho, hP1])).symm.trans
          (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h2) (by rw [Nat.card_zpowers, ho, hP2]))
      have c15 : 168 ≤ (Finset.univ.filter (fun x : K => orderOf x = 15)).card := by
        have hsub : Finset.univ.biUnion f15 ⊆ Finset.univ.filter (fun x : K => orderOf x = 15) := by
          intro x hx; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, f15, Finset.mem_filter] at hx ⊢
          exact hx.choose_spec.2
        calc 168 = Fintype.card (Sylow 5 K) * 8 := by rw [← Nat.card_eq_fintype_card, h5_21]
          _ = ∑ _P : Sylow 5 K, 8 := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ P : Sylow 5 K, (f15 P).card := Finset.sum_le_sum fun P _ => hcard_f15 P
          _ = (Finset.univ.biUnion f15).card := (Finset.card_biUnion hdisj15).symm
          _ ≤ _ := Finset.card_le_card hsub
      have c5 : 84 ≤ (Finset.univ.filter (fun x : K => orderOf x = 5)).card := by
        have := count_prime_elts_ge (K := K) (p := 5) (m := 63) (by decide) (by decide) (by omega); omega
      have c7 : 90 ≤ (Finset.univ.filter (fun x : K => orderOf x = 7)).card := by
        have := count_prime_elts_ge (K := K) (p := 7) (m := 45) (by decide) (by decide) (by omega); omega
      let E5 := Finset.univ.filter (fun x : K => orderOf x = 5)
      let E7 := Finset.univ.filter (fun x : K => orderOf x = 7)
      let E15 := Finset.univ.filter (fun x : K => orderOf x = 15)
      have d57 : Disjoint E5 E7 := Finset.disjoint_left.mpr fun x h1 h2 => by simp [E5, E7] at h1 h2; omega
      have d57_15 : Disjoint (E5 ∪ E7) E15 := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp [E5, E7, E15] at h1 h2; omega
      have htot := Finset.card_le_univ ((E5 ∪ E7) ∪ E15)
      rw [Finset.card_union_of_disjoint d57_15, Finset.card_union_of_disjoint d57,
          ← Nat.card_eq_fintype_card, hK] at htot
      dsimp only [E5, E7, E15] at htot
      omega

set_option maxRecDepth 8192 in
private lemma elim_26325 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hcard : Nat.card S = 26325) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Finite (Sylow 5 S) := finite_sylow S 5
  have : Finite (Sylow 13 S) := finite_sylow S 13
  obtain ⟨P13⟩ := (inferInstance : Nonempty (Sylow 13 S))
  obtain ⟨P5₀⟩ := (inferInstance : Nonempty (Sylow 5 S))
  obtain ⟨h13_2, h13_d, h13_m, hN13, h13_f⟩ := sylow_props (p := 13) (e := 1) (m := 2025)
    (by decide) le_rfl (by decide) (by decide) (by omega) P13
  have h13_nc := not_coprime_of_sylow_simple (p := 13) (e := 1) (m := 2025)
    (by decide) (Or.inl rfl) (by decide) (by decide) (by omega) P13
  have hn13 : Nat.card (Sylow 13 S) = 27 := by
    have h13le : 13 ≤ Nat.card (Sylow 13 S) :=
      (by norm_num : Nat.Prime 13).dvd_factorial.mp ((hcard ▸ (by decide : 13 ∣ 26325)).trans h13_f)
    exact eq_of_uniqueStep (by decide : 0 < 13) h13_2 h13_d (by decide) h13_m h13le (by simpa using h13_nc) (by decide)
  obtain ⟨h5_2, h5_d, h5_m, _, h5_f⟩ := sylow_props (p := 5) (e := 2) (m := 1053)
    (by decide) (by decide) (by decide) (by decide) (by omega) P5₀
  have h5_nc := not_coprime_of_sylow_simple (p := 5) (e := 2) (m := 1053)
    (by decide) (Or.inr rfl) (by decide) (by decide) (by omega) P5₀
  have hn5 : Nat.card (Sylow 5 S) = 351 := by
    have h13le : 13 ≤ Nat.card (Sylow 5 S) :=
      (by norm_num : Nat.Prime 13).dvd_factorial.mp ((hcard ▸ (by decide : 13 ∣ 26325)).trans h5_f)
    exact eq_of_uniqueStep (by decide : 0 < 5) h5_2 h5_d (by decide) h5_m h13le (by simpa using h5_nc) (by decide)
  let N13 := Subgroup.normalizer (SetLike.coe P13.toSubgroup)
  have hN13c : Nat.card N13 = 25 * 39 := by rw [hN13, hn13]; decide
  have : Finite (Sylow 5 N13) := finite_sylow N13 5
  obtain ⟨Q5N⟩ := (inferInstance : Nonempty (Sylow 5 N13))
  have hQ5Nc : Nat.card Q5N.toSubgroup = 25 := by
    simpa using card_sylow_subgroup (p := 5) (e := 2) (m := 39) (by decide) (by simpa using hN13c) (by decide) Q5N
  have hP13c : Nat.card P13.toSubgroup = 13 := by
    simpa using card_sylow_subgroup (p := 13) (e := 1) (m := 2025) (by decide) (by omega) (by decide) P13
  -- Every element of Q5N commutes with P13 because orderOf y | 25 and 5 not | 12
  have hcomm : ∀ (x : S), x ∈ P13.toSubgroup → ∀ (y : N13), y ∈ Q5N.toSubgroup → x * y.1 = y.1 * x := by
    intro x hx y hy
    let α : MulAut P13.toSubgroup :=
      { toFun := fun z => ⟨y.1 * z.1 * y.1⁻¹, (Subgroup.mem_normalizer_iff.mp y.2 z.1).mp z.2⟩
        invFun := fun z => ⟨y.1⁻¹ * z.1 * y.1, by
          have := (Subgroup.mem_normalizer_iff.mp (N13.inv_mem y.2) z.1).mp z.2; simpa using this⟩
        left_inv := fun z => Subtype.ext (by change _ * (_ * z.1 * _) * _ = z.1; group)
        right_inv := fun z => Subtype.ext (by change _ * (_ * z.1 * _) * _ = z.1; group)
        map_mul' := fun a b => Subtype.ext (by change _ * (a.1 * b.1) * _ = (_ * a.1 * _) * (_ * b.1 * _); group) }
    have hpow : ∀ k : ℕ, ∀ z : P13.toSubgroup, ((α ^ k) z).1 = y.1 ^ k * z.1 * (y.1 ^ k)⁻¹ := by
      intro k; induction k with
      | zero => intro z; simp
      | succ k ih => intro z; rw [pow_succ']; change y.1 * ((α ^ k) z).1 * y.1⁻¹ = _; rw [ih, pow_succ']; group
    have hy25 : y.1 ^ 25 = 1 := by
      have hd := orderOf_dvd_natCard (⟨y, hy⟩ : Q5N.toSubgroup)
      rw [hQ5Nc, ← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe] at hd
      exact orderOf_dvd_iff_pow_eq_one.mp hd
    have hα25 : α ^ 25 = 1 := by ext z; change ((α ^ 25) z).1 = z.1; rw [hpow 25 z, hy25]; simp
    have hα1 : α = 1 := by
      by_contra hne
      have hd : orderOf α ∣ 5 ^ 2 := orderOf_dvd_of_pow_eq_one hα25
      rw [Nat.dvd_prime_pow (by decide : Nat.Prime 5)] at hd
      obtain ⟨j, hj, hjeq⟩ := hd
      have hjne0 : j ≠ 0 := fun h => hne (orderOf_eq_one_iff.mp (by rw [hjeq, h, pow_zero]))
      have h5ord : orderOf (α ^ (5 ^ (j - 1))) = 5 := by
        rw [orderOf_pow, hjeq]
        rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl <;> decide
      have h5d12 := prime_dvd_sub_one_of_aut_prime (by decide : Nat.Prime 13) (by decide : Nat.Prime 5)
        hP13c (α ^ (5 ^ (j - 1))) h5ord
      exact absurd h5d12 (by decide)
    have h1 : y.1 * x * y.1⁻¹ = x := congrArg (fun f : MulAut P13.toSubgroup => (f ⟨x, hx⟩).1) hα1
    calc x * y.1 = (y.1 * x * y.1⁻¹) * y.1 := by rw [h1]
      _ = y.1 * x := by group
  let Q5M : Subgroup S := Q5N.toSubgroup.map N13.subtype
  have hQ5Mc : Nat.card Q5M = 25 := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ _ N13.subtype_injective).toEquiv.symm, hQ5Nc]
  let Q5 : Sylow 5 S :=
    { toSubgroup := Q5M
      isPGroup' := IsPGroup.of_card (show Nat.card Q5M = 5 ^ 2 by omega)
      is_maximal' := fun {R} hR hle => by
        obtain ⟨k, hk⟩ := hR.exists_card_eq
        have hRd : Nat.card R ∣ 25 * 1053 := by change Nat.card R ∣ 26325; rw [← hcard]; exact Subgroup.card_subgroup_dvd_card R
        have hkp : 5 ^ k ∣ 25 :=
          (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (by decide)).pow_left k).dvd_of_dvd_mul_right (hk ▸ hRd)
        exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hQ5Mc, hk]; exact Nat.le_of_dvd (by decide) hkp)).symm }
  have hP13_le : P13.toSubgroup ≤ Subgroup.normalizer (SetLike.coe Q5.toSubgroup) := by
    intro x hx; rw [Subgroup.mem_normalizer_iff]; intro z; constructor
    · rintro ⟨y, hy, rfl⟩
      have heq : x * y.1 * x⁻¹ = y.1 := by rw [hcomm x hx y hy]; group
      change x * y.1 * x⁻¹ ∈ Q5M
      rw [heq]; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, hxy⟩
      have hxy' : y.1 = x * z * x⁻¹ := hxy
      have heq : z = y.1 := by
        calc z = x⁻¹ * (x * z * x⁻¹) * x := by group
          _ = x⁻¹ * y.1 * x := by rw [← hxy']
          _ = x⁻¹ * (y.1 * x) := by rw [mul_assoc]
          _ = x⁻¹ * (x * y.1) := by rw [← hcomm x hx y hy]
          _ = y.1 := by group
      rw [heq]; exact ⟨y, hy, rfl⟩
  have h13d : 13 ∣ Nat.card (Subgroup.normalizer (SetLike.coe Q5.toSubgroup)) := by
    rw [← hP13c]; exact Subgroup.card_dvd_of_le hP13_le
  have hmul := card_sylow_mul_card_normalizer Q5
  rw [hn5, hcard] at hmul
  have h75 : Nat.card (Subgroup.normalizer (SetLike.coe Q5.toSubgroup)) = 75 := by omega
  rw [h75] at h13d
  exact absurd h13d (by decide)

private lemma elim_31941 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hcard : Nat.card S = 31941) : False := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Finite (Sylow 13 S) := finite_sylow S 13
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 13 S))
  obtain ⟨hd2, hdvd, hmod, _, _⟩ := sylow_props (p := 13) (e := 2) (m := 189)
    (by decide) (by decide) (by decide) (by decide) (by omega) P
  have hnc := not_coprime_of_sylow_simple (p := 13) (e := 2) (m := 189)
    (by decide) (Or.inr rfl) (by decide) (by decide) (by omega) P
  have hnp : Nat.card (Sylow 13 S) = 27 := by
    exact eq_of_uniqueStep (by decide : 0 < 13) hd2 hdvd (by decide) hmod (by omega : 2 ≤ _)
      (by simpa using hnc) (by decide)
  obtain ⟨D, _, hN_ne_top, _, hge2, hle_np, hd_m, hmod_p, hmul_dvd⟩ :=
    exists_max_sylow_inter (p := 13) (e := 2) (m := 189) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by rw [hnp]; decide)
  rw [hnp] at hle_np
  have hnpN : Nat.card (Sylow 13 (Subgroup.normalizer (SetLike.coe D))) = 27 := by
    exact eq_of_uniqueStepPlain hge2 hd_m hle_np hmod_p (by decide)
  rw [hnpN] at hmul_dvd
  have hsub_dvd : 4563 ∣ Nat.card (Subgroup.normalizer (SetLike.coe D)) := by simpa using hmul_dvd
  have hidx_mul := Subgroup.index_mul_card (Subgroup.normalizer (SetLike.coe D))
  rw [hcard] at hidx_mul
  have hidx_le : (Subgroup.normalizer (SetLike.coe D)).index ≤ 7 := by
    have hpos : 0 < Nat.card (Subgroup.normalizer (SetLike.coe D)) := Nat.card_pos
    have hge : 4563 ≤ Nat.card (Subgroup.normalizer (SetLike.coe D)) := Nat.le_of_dvd hpos hsub_dvd
    nlinarith
  have hfac : 31941 ∣ (7 : ℕ).factorial :=
    (hcard ▸ card_dvd_index_factorial (Subgroup.normalizer (SetLike.coe D)) hN_ne_top).trans (Nat.factorial_dvd_factorial hidx_le)
  norm_num [Nat.factorial] at hfac

set_option maxRecDepth 8192 in
private lemma elim_33075 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hcard : Nat.card S = 33075) : False := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Finite (Sylow 7 S) := finite_sylow S 7
  obtain ⟨P7⟩ := (inferInstance : Nonempty (Sylow 7 S))
  obtain ⟨hd2, hdvd, hmod, _, _⟩ := sylow_props (p := 7) (e := 2) (m := 675)
    (by decide) (by decide) (by decide) (by decide) (by omega) P7
  have hdiv675 : ∀ d : ℕ, 2 ≤ d → d ∣ 675 → d % 7 = 1 → d = 15 ∨ d = 225 := by
    intro d h2 hdv hm
    have hok : checkRange (fun k => !(decide (2 ≤ k) && decide (675 % k = 0) && decide (k % 7 = 1)) ||
        (decide (k = 15) || decide (k = 225))) 676 0 = true := by decide
    have := checkRange_sound _ 676 0 hok d (Nat.zero_le d) (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hdv))
    have hrem : 675 % d = 0 := Nat.mod_eq_zero_of_dvd hdv
    simpa [h2, hrem, hm] using this
  have hmod49 : Nat.card (Sylow 7 S) % 7 ^ 2 ≠ 1 := by
    rcases hdiv675 _ hd2 hdvd hmod with h | h <;> rw [h] <;> decide
  obtain ⟨D, hDcard, hN_ne_top, _, hge2, _, hd_675, hmod7, hmul_dvd⟩ :=
    exists_max_sylow_inter (p := 7) (e := 2) (m := 675) (by decide) (by decide)
      (by decide) (by decide) (by omega) hmod49
  let N := Subgroup.normalizer (SetLike.coe D)
  rcases hdiv675 _ hge2 hd_675 hmod7 with hn15 | hn225
  · rw [hn15] at hmul_dvd
    have h735 : 735 ∣ Nat.card N := by simpa using hmul_dvd
    have him := Subgroup.index_mul_card N
    rw [hcard] at him
    obtain ⟨c, hc⟩ := h735
    have hprod : N.index * c = 45 := by nlinarith
    have hfac := hcard ▸ card_dvd_index_factorial N hN_ne_top
    have hidx_gt9 : 9 < N.index := by
      by_contra hle; push Not at hle
      have : 33075 ∣ (9 : ℕ).factorial := hfac.trans (Nat.factorial_dvd_factorial hle)
      norm_num [Nat.factorial] at this
    have hidx_cases : N.index = 15 ∨ N.index = 45 := by
      have hd45 : N.index ∣ 45 := ⟨c, hprod.symm⟩
      have hle45 : N.index ≤ 45 := Nat.le_of_dvd (by decide) hd45
      interval_cases (N.index) <;> simp_all
    let D' : Subgroup N := D.subgroupOf N
    haveI : D'.Normal := Subgroup.normal_in_normalizer
    have hD'c : Nat.card D' = 7 := by
      have heq := Subgroup.subgroupOfEquivOfLe (Subgroup.le_normalizer (H := D))
      rw [Nat.card_congr heq.toEquiv, hDcard]; simp
    have hQnorm : ∃ Q : Subgroup (N ⧸ D'), Q.Normal ∧ Nat.card Q = 7 := by
      rcases hidx_cases with h15 | h45
      · have hNc : Nat.card N = 2205 := by rw [h15] at him; omega
        have hQc : Nat.card (N ⧸ D') = 315 := by
          have hi := Subgroup.index_mul_card D'; rw [Subgroup.index_eq_card, hD'c, hNc] at hi; omega
        exact card_315_normal_sylow7 hQc
      · have hNc : Nat.card N = 735 := by rw [h45] at him; omega
        have hQc : Nat.card (N ⧸ D') = 105 := by
          have hi := Subgroup.index_mul_card D'; rw [Subgroup.index_eq_card, hD'c, hNc] at hi; omega
        exact card_105_normal_sylow7 hQc
    obtain ⟨Qbar, hQbarN, hQbarc⟩ := hQnorm
    let M : Subgroup N := Qbar.comap (QuotientGroup.mk' D')
    have hMN : M.Normal := hQbarN.comap (QuotientGroup.mk' D')
    have hMc : Nat.card M = 7 ^ 2 := by
      have hidx : M.index = Qbar.index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D')
      have h1 := Subgroup.index_mul_card M
      have h2 := Subgroup.index_mul_card Qbar
      have h3 := Subgroup.index_mul_card D'
      rw [Subgroup.index_eq_card, hD'c] at h3
      rw [hQbarc] at h2
      have hpos : 0 < Qbar.index := by rw [Subgroup.index_eq_card]; exact Nat.card_pos
      rw [hidx] at h1
      nlinarith
    have hn1 : Nat.card (Sylow 7 N) = 1 := by
      rcases hidx_cases with h15 | h45
      · have hNc : Nat.card N = 7 ^ 2 * 45 := by rw [h15] at him; omega
        exact card_sylow_eq_one_of_normal_subgroup (p := 7) (e := 2) (m := 45) (by decide) (by decide) hNc hMN hMc
      · have hNc : Nat.card N = 7 ^ 2 * 15 := by rw [h45] at him; omega
        exact card_sylow_eq_one_of_normal_subgroup (p := 7) (e := 2) (m := 15) (by decide) (by decide) hNc hMN hMc
    change Nat.card (Sylow 7 (Subgroup.normalizer (SetLike.coe D))) = 1 at hn1
    omega
  · rw [hn225] at hmul_dvd
    have hbig : 11025 ∣ Nat.card N := by simpa using hmul_dvd
    have him := Subgroup.index_mul_card N
    rw [hcard] at him
    have hle : N.index ≤ 3 := by
      have hge := Nat.le_of_dvd (Nat.card_pos (α := N)) hbig; nlinarith
    have hfac : 33075 ∣ (3 : ℕ).factorial :=
      (hcard ▸ card_dvd_index_factorial N hN_ne_top).trans (Nat.factorial_dvd_factorial hle)
    norm_num [Nat.factorial] at hfac

private lemma elim_37125 {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hcard : Nat.card S = 37125) : False := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Finite (Sylow 5 S) := finite_sylow S 5
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 5 S))
  obtain ⟨hd2, hdvd, hmod, _, hfac⟩ := sylow_props (p := 5) (e := 3) (m := 297)
    (by decide) (by decide) (by decide) (by decide) (by omega) P
  have hn5 : Nat.card (Sylow 5 S) = 11 :=
    eq_of_uniqueStepPlain hd2 hdvd (Nat.le_of_dvd (by decide) hdvd) hmod (by decide)
  rw [hn5, hcard] at hfac
  norm_num [Nat.factorial] at hfac


private def survivors : List ℕ := [26325, 31941, 33075, 37125]

/- Find the witnesses in the kernel instead of looking up orders in a table.
   Strip the least prime and then at most two more distinct factors. The
   search order is only a heuristic: `checkWitness` verifies every guess. -/
private def trial (n q p : ℕ) : Bool :=
  checkWitness n p (if n % (p*p) = 0 then 2 else 1) q

private def search (n : ℕ) : Bool :=
  let u := stripPow (if n % 3 = 0 then 3 else 5) 12 n
  let a := firstDivFrom u 50 2
  let v := stripPow a 12 u
  let b := firstDivFrom v 50 2
  let q := max b (stripPow b 12 v)
  trial n q q || trial n q b || trial n q a

private lemma search_sound {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    {n : ℕ} (hc : Nat.card S = n) (hs : search n = true) : False := by
  simp only [search, Bool.or_eq_true, trial] at hs
  rcases hs with (h | h) | h <;> exact false_of_witness hc h

private def covered (n : ℕ) : Bool :=
  search n || survivors.any (fun s => s == n)

private def predThree (k : ℕ) : Bool :=
  !(decide (k % 2 = 1) && decide (26000 ≤ 27 * k) && decide (27 * k < 38000) && hasTwoPrimesGt 3 k) ||
    covered (27 * k)

private def predFive (k : ℕ) : Bool :=
  !(decide (k % 2 = 1) && decide (k % 3 ≠ 0) && decide (26000 ≤ 125 * k) && decide (125 * k < 38000) &&
    hasTwoPrimesGt 5 k) || covered (125 * k)

set_option maxRecDepth 8192 in
private lemma cover_three_bool : checkRange predThree 446 962 = true := by decide

set_option maxRecDepth 8192 in
private lemma cover_five_bool : checkRange predFive 96 208 = true := by decide

private lemma cover_three (k : ℕ) (hlo : 962 ≤ k) (hhi : k < 1408)
    (hodd : k % 2 = 1) (h1 : 26000 ≤ 27 * k) (h2 : 27 * k < 38000) (htwo : hasTwoPrimesGt 3 k = true) :
    covered (27 * k) = true := by
  have hp := checkRange_sound predThree 446 962 cover_three_bool k hlo (by omega)
  simpa [predThree, hodd, h1, h2, htwo] using hp

private lemma cover_five (k : ℕ) (hlo : 208 ≤ k) (hhi : k < 304)
    (hodd : k % 2 = 1) (hnd3 : k % 3 ≠ 0) (h1 : 26000 ≤ 125 * k) (h2 : 125 * k < 38000)
    (htwo : hasTwoPrimesGt 5 k = true) : covered (125 * k) = true := by
  have hp := checkRange_sound predFive 96 208 cover_five_bool k hlo (by omega)
  simpa [predFive, hodd, hnd3, h1, h2, htwo] using hp

private lemma main_proof :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 := by
  intro S _ _ _ _ hodd hcube hlo hhi hex
  set n := Nat.card S
  have hcard : Nat.card S = n := rfl
  have hcov : covered n = true := by
    rcases minFac_eq_three_five_or_49049 hodd hcube (by omega) (by omega) hex with
      ⟨h3, htwo⟩ | ⟨h5, hnd3, htwo⟩ | h49
    · have h27 : 27 ∣ n := by simpa [h3] using hcube
      set k := n / 27
      have hnk : 27 * k = n := Nat.mul_div_cancel' h27
      have hkodd : k % 2 = 1 := by
        obtain ⟨t, ht⟩ := hodd; omega
      rw [← hnk]
      exact cover_three k (by omega) (by omega) hkodd (by omega) (by omega) htwo
    · have h125 : 125 ∣ n := by simpa [h5] using hcube
      set k := n / 125
      have hnk : 125 * k = n := Nat.mul_div_cancel' h125
      have hkodd : k % 2 = 1 := by
        obtain ⟨t, ht⟩ := hodd; omega
      rw [← hnk]
      exact cover_five k (by omega) (by omega) hkodd hnd3 (by omega) (by omega) htwo
    · omega
  simp only [covered, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hcov
  rcases hcov with h | ⟨s, hs, hs_eq⟩
  · exact search_sound hcard h
  · rw [hs_eq] at hs
    have hne : n = 26325 ∨ n = 31941 ∨ n = 33075 ∨ n = 37125 := by simpa [survivors] using hs
    rcases hne with h | h | h | h
    · exact elim_26325 (hcard.trans h)
    · exact elim_31941 (hcard.trans h)
    · exact elim_33075 (hcard.trans h)
    · exact elim_37125 (hcard.trans h)

end OMA.OddSimpleW4H1

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1.H1 :=
  OMA.OddSimpleW4H1.main_proof
