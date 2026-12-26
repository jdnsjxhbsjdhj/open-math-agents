import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# Odd order: splitting prime-order complement into Section 12 (Z-group) and Section 13 (prime order)

We reduce `R1.H3` (a nontrivial complement `K` to non-nilpotent `N = M_sigma` with `[N, K] = N`,
rank at most two, and no prime-order element acting freely on `N`, has prime order) into two
clean statements matching Bender and Glauberman Sections 12 and 13:

* `H1` (Section 12): `K` has no elementary abelian subgroup of order `r ^ 2` for any prime `r`.
* `H2` (Section 13): if `K` is a nontrivial `Z`-group complement with `[N, K] = N`, no prime-order
  element acting freely on `N`, and `N_S(R)` not contained in `M` for every Sylow subgroup `R` of
  `M` at primes dividing `|K|`, then `|K|` is prime.

Proved here:
1. Odd-order groups with no elementary abelian subgroup of order `r ^ 2` are `Z`-groups (via
   `zgroup_of`).
2. For every prime `r` dividing `|K|` and every `R : Sylow r M`, `N_S(R)` is not contained in `M`.
3. Uniqueness centralizer exclusion for subgroups `R <= M` with `N_S(R)` not contained in `M`.

Credit: @bigdegenenergy
-/

-- Credit: @bigdegenenergy

open Subgroup
open scoped commutatorElement

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

open OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1 (zgroup_of)

private lemma card_compl_eq_index {M : Type*} [Group M] [Finite M] {N K : Subgroup M}
    [hN : N.Normal] (hsup : N ⊔ K = ⊤) (hinf : N ⊓ K = ⊥) : Nat.card K = N.index := by
  let f : K →* M ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hfinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro k hk
    have hkN : (k : M) ∈ N := (QuotientGroup.eq_one_iff k.1).mp hk
    exact mem_bot.mpr (Subtype.ext (mem_bot.mp (hinf ▸ ⟨hkN, k.2⟩)))
  have hfsurj : Function.Surjective f := by
    intro y
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N y
    have hm : m ∈ N ⊔ K := hsup ▸ mem_top m
    rw [Subgroup.mem_sup_of_normal_left] at hm
    obtain ⟨n, hn, k, hk, rfl⟩ := hm
    refine ⟨⟨k, hk⟩, ?_⟩
    change QuotientGroup.mk' N k = QuotientGroup.mk' N (n * k)
    have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
    rw [map_mul, hn1, one_mul]
  rw [N.index_eq_card]
  exact Nat.card_congr (Equiv.ofBijective f ⟨hfinj, hfsurj⟩)

/-- An odd-order finite group with no elementary abelian subgroup of order `r ^ 2` is a Z-group. -/
private lemma isZGroup_of_no_rank_two {K : Type*} [Group K] [Finite K] (hodd : Odd (Nat.card K))
    (hno2 : ∀ r : ℕ, r.Prime → ¬ ∃ A : Subgroup K,
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧ r ^ 2 ≤ Nat.card A) :
    IsZGroup K := by
  refine zgroup_of hodd fun r hr a b ha hb hab => ?_
  by_contra hba
  let A : Subgroup K := zpowers a ⊔ zpowers b
  have hAcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    have hle : A ≤ centralizer (A : Set K) := by
      refine sup_le ?_ ?_
      · rw [zpowers_le]
        refine mem_centralizer_iff.mpr fun x hx => ?_
        have hmem : x ∈ centralizer {a} := by
          have h1 : A ≤ centralizer {a} := sup_le
            (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
            (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hab.symm))
          exact h1 hx
        exact mem_centralizer_singleton_iff.mp hmem
      · rw [zpowers_le]
        refine mem_centralizer_iff.mpr fun x hx => ?_
        have hmem : x ∈ centralizer {b} := by
          have h1 : A ≤ centralizer {b} := sup_le
            (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr hab))
            (zpowers_le.mpr (mem_centralizer_singleton_iff.mpr rfl))
          exact h1 hx
        exact mem_centralizer_singleton_iff.mp hmem
    intro x hx y hy
    exact mem_centralizer_iff.mp (hle hy) x hx
  have hApow : ∀ x ∈ A, x ^ r = 1 := by
    have hnorm : zpowers b ≤ normalizer (zpowers a : Set K) := by
      rw [zpowers_le, mem_normalizer_iff]
      intro x
      have hx_comm : ∀ y ∈ zpowers a, b * y * b⁻¹ = y := by
        rintro _ ⟨n, rfl⟩
        have hc : Commute b (a ^ n) := (show Commute b a from hab.symm).zpow_right n
        rw [hc.eq]; group
      constructor
      · intro hx; rw [hx_comm x hx]; exact hx
      · intro hx
        have hc : Commute b (b * x * b⁻¹) := by
          have h1 := hx_comm (b * x * b⁻¹) hx
          have h2 : b * (b * x * b⁻¹) * b⁻¹ = b * x * b⁻¹ := h1
          calc b * (b * x * b⁻¹) = (b * (b * x * b⁻¹) * b⁻¹) * b := by group
            _ = (b * x * b⁻¹) * b := by rw [h2]
        have hbx : b * x * b⁻¹ = x := by
          calc b * x * b⁻¹ = b⁻¹ * (b * (b * x * b⁻¹)) := by group
            _ = b⁻¹ * ((b * x * b⁻¹) * b) := by rw [hc.eq]
            _ = x := by group
        rwa [← hbx]
    intro x hx
    have hx' : x ∈ ((zpowers a ⊔ zpowers b : Subgroup K) : Set K) := hx
    rw [coe_mul_of_right_le_normalizer_left (zpowers a) (zpowers b) hnorm] at hx'
    obtain ⟨u, hu, v, hv, rfl⟩ := hx'
    have huv : Commute u v := hAcomm u (mem_sup_left hu) v (mem_sup_right hv)
    rw [huv.mul_pow]
    obtain ⟨m, rfl⟩ := hu
    obtain ⟨n, rfl⟩ := hv
    have hu1 : (a ^ m) ^ r = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha, pow_orderOf_eq_one,
        one_zpow]
    have hv1 : (b ^ n) ^ r = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hb, one_zpow]
    rw [hu1, hv1, mul_one]
  have hza_card : Nat.card (zpowers a : Subgroup K) = r := by rw [Nat.card_zpowers, ha]
  have hb1 : b ≠ 1 := fun h => hba (h ▸ (zpowers a).one_mem)
  have hzb_card : Nat.card (zpowers b : Subgroup K) = r := by
    rw [Nat.card_zpowers]
    rcases (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hb) with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hb1
    · exact h2
  have hdisj : zpowers a ⊓ zpowers b = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxa, hxb⟩
    by_contra hx1
    have hzx : zpowers x = zpowers b := by
      have hle : zpowers x ≤ zpowers b := zpowers_le.mpr hxb
      have hdvd : Nat.card (zpowers x : Subgroup K) ∣ r := hzb_card ▸ card_dvd_of_le hle
      rcases (Nat.dvd_prime hr).mp hdvd with h1 | h2
      · exact absurd (mem_bot.mp (card_eq_one.mp h1 ▸ mem_zpowers x)) hx1
      · have hcard : Nat.card (zpowers b : Subgroup K) ≤ Nat.card (zpowers x : Subgroup K) := by
          rw [hzb_card, h2]
        classical
        have : Fintype K := Fintype.ofFinite K
        have : Fintype (zpowers x : Subgroup K) := Fintype.ofFinite _
        have : Fintype (zpowers b : Subgroup K) := Fintype.ofFinite _
        have hsub : ((zpowers x : Subgroup K) : Set K).toFinset ⊆
            ((zpowers b : Subgroup K) : Set K).toFinset := fun y hy => by
          simp only [Set.mem_toFinset, SetLike.mem_coe] at hy ⊢; exact hle hy
        have hcle : ((zpowers b : Subgroup K) : Set K).toFinset.card ≤
            ((zpowers x : Subgroup K) : Set K).toFinset.card := by
          rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card,
            ← Nat.card_eq_fintype_card]
          exact hcard
        have heq := Finset.eq_of_subset_of_card_le hsub hcle
        ext y
        simpa only [Set.mem_toFinset, SetLike.mem_coe] using Finset.ext_iff.mp heq y
    have hble : zpowers b ≤ zpowers a := hzx ▸ zpowers_le.mpr hxa
    exact hba (hble (mem_zpowers b))
  have hAcard : Nat.card A = r ^ 2 := by
    have hnorm : zpowers b ≤ normalizer (zpowers a : Set K) := by
      rw [zpowers_le, mem_normalizer_iff]
      intro x
      have hx_comm : ∀ y ∈ zpowers a, b * y * b⁻¹ = y := by
        rintro _ ⟨n, rfl⟩
        have hc : Commute b (a ^ n) := (show Commute b a from hab.symm).zpow_right n
        rw [hc.eq]; group
      constructor
      · intro hx; rw [hx_comm x hx]; exact hx
      · intro hx
        have h1 := hx_comm (b * x * b⁻¹) hx
        have hbx : b * x * b⁻¹ = x := by
          calc b * x * b⁻¹ = b⁻¹ * (b * (b * x * b⁻¹) * b⁻¹) * b := by group
            _ = b⁻¹ * (b * x * b⁻¹) * b := by rw [h1]
            _ = x := by group
        rwa [← hbx]
    have hmul : Nat.card A = Nat.card (zpowers a : Subgroup K) * Nat.card (zpowers b : Subgroup K) := by
      let Za : Subgroup K := zpowers a
      let Zb : Subgroup K := zpowers b
      change Nat.card A = Nat.card Za * Nat.card Zb
      rw [← Nat.card_prod]
      refine (Nat.card_congr (Equiv.ofBijective
        (fun p : Za × Zb =>
          (⟨p.1.1 * p.2.1, mul_mem (mem_sup_left p.1.2) (mem_sup_right p.2.2)⟩ : A)) ⟨?_, ?_⟩)).symm
      · intro p q h
        exact mul_injective_of_disjoint (disjoint_iff.mpr hdisj) (congrArg Subtype.val h)
      · rintro ⟨x, hx⟩
        have hx' : x ∈ ((Za ⊔ Zb : Subgroup K) : Set K) := hx
        rw [coe_mul_of_right_le_normalizer_left Za Zb hnorm] at hx'
        obtain ⟨u, hu, v, hv, rfl⟩ := hx'
        exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
    rw [hmul, hza_card, hzb_card, sq]
  exact hno2 r hr ⟨A, hAcomm, hApow, hAcard.ge⟩

/-- For every prime dividing `|K|`, no Sylow subgroup of `M` has its ambient normalizer in `M`. -/
private lemma sylow_normalizer_not_le {S : Type} [Group S] [Finite S]
    {M : Subgroup S} {N K : Subgroup M} [N.Normal]
    (hNcop : (Nat.card N).Coprime N.index)
    (hNchar : ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
      normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M))
    (hNKsup : N ⊔ K = ⊤) (hNKinf : N ⊓ K = ⊥) :
    ∀ r : ℕ, r.Prime → r ∣ Nat.card K → ∀ R : Sylow r M,
      ¬ normalizer (((R : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M := by
  intro r hr hrK R hle
  have hKcard : Nat.card K = N.index := card_compl_eq_index hNKsup hNKinf
  have hrM : r ∣ Nat.card M := hrK.trans (card_subgroup_dvd_card K)
  have hrN : r ∣ Nat.card N := (hNchar r hr).2 ⟨hrM, R, hle⟩
  exact hr.one_lt.ne' (Nat.dvd_one.mp ((hKcard ▸ hNcop) ▸ Nat.dvd_gcd hrN hrK))

/-- **Section 12 (rank-one complement).** A nontrivial complement `K` to the non-nilpotent normal
sigma-Hall subgroup `N = M_sigma` with `[N, K] = N`, rank at most two, and no prime-order element
acting freely on `N`, has no elementary abelian subgroup of order `r ^ 2` for any prime `r`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
    (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
    (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
    (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
    ∀ M : Subgroup S, IsCoatom M → ∀ N : Subgroup M,
      (N.Normal ∧ (Nat.card N).Coprime N.index ∧
        ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
          normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)) →
      N ≠ ⊥ → ¬ Group.IsNilpotent N →
      ∀ K : Subgroup M, N ⊔ K = ⊤ → N ⊓ K = ⊥ → K ≠ ⊥ → ⁅N, K⁆ = N →
        (∀ k ∈ K, (orderOf k).Prime → N ⊓ centralizer {k} ≠ ⊥) →
        (∀ r : ℕ, r.Prime → ¬ ∃ A : Subgroup K,
          (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A) →
        ∀ r : ℕ, r.Prime → ¬ ∃ A : Subgroup K,
          (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧ r ^ 2 ≤ Nat.card A

/-- **Section 13 (prime-order Z-group complement).** A nontrivial Z-group complement `K` to the
non-nilpotent normal sigma-Hall subgroup `N = M_sigma` with `[N, K] = N`, no prime-order element
acting freely on `N`, and `N_S(R)` not contained in `M` for all Sylow subgroups `R` of `M` at
primes dividing `|K|`, has prime order. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
    (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
    (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
    (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
    ∀ M : Subgroup S, IsCoatom M → ∀ N : Subgroup M,
      (N.Normal ∧ (Nat.card N).Coprime N.index ∧
        ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
          normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)) →
      N ≠ ⊥ → ¬ Group.IsNilpotent N →
      ∀ K : Subgroup M, N ⊔ K = ⊤ → N ⊓ K = ⊥ → K ≠ ⊥ → ⁅N, K⁆ = N →
        (∀ k ∈ K, (orderOf k).Prime → N ⊓ centralizer {k} ≠ ⊥) →
        IsZGroup K →
        (∀ r : ℕ, r.Prime → r ∣ Nat.card K → ∀ R : Sylow r M,
          ¬ normalizer (((R : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M) →
        (Nat.card K).Prime

theorem main : H1 → H2 →
    OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 S _ _ _ hS M hM N hN hNne hNnotnil K hNKsup hNKinf hKne hcommNK hKfix hKrank
  have := hN.1
  have hKodd : Odd (Nat.card K) :=
    (hS.1.of_dvd_nat (card_subgroup_dvd_card M)).of_dvd_nat (card_subgroup_dvd_card K)
  have hno2 := h1 S hS M hM N hN hNne hNnotnil K hNKsup hNKinf hKne hcommNK hKfix hKrank
  have hZ : IsZGroup K := isZGroup_of_no_rank_two hKodd hno2
  have hnoNorm := sylow_normalizer_not_le hN.2.1 hN.2.2 hNKsup hNKinf
  exact h2 S hS M hM N hN hNne hNnotnil K hNKsup hNKinf hKne hcommNK hKfix hZ hnoNorm

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
