import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# Odd order: Type P1 complement (Bender and Glauberman, Sections 11 to 14)

We reduce `H3` (existence of a nontrivial complement `K` to the non-nilpotent normal sigma-Hall
subgroup `N = M_sigma` acting semiprimely on `N` with `|C_N(K)|` prime) to four clean statements:

* `H1`: `N <= commutator M` (transfer containment, Bender and Glauberman Theorem 10.2).
* `H2`: Thompson prime-order fixed-point-free automorphism theorem for odd-order solvable groups.
* `H3`: Prime-order complement (Sections 12 to 13): a nontrivial complement `K` to non-nilpotent
  `N = M_sigma` with `[N, K] = N`, rank at most two, and no prime-order element acting freely on
  `N`, has prime order.
* `H4`: Prime centralizer (Section 14): if a complement `K` to non-nilpotent `N = M_sigma` has
  prime order, `[N, K] = N`, nontrivial `C_N(K)`, and `N_S(K)` not contained in `M`, then
  `|C_N(K)|` is prime.

Proved here:
1. Schur-Zassenhaus existence of a complement `K` to `N` in `M` with `|K| = N.index`.
2. `K != bot` and `[N, K] = N` from `H1` (`N <= commutator M`).
3. Sylow normalizer non-containment for primes dividing `|K|` and rank-at-most-two bound for `K`
   from the uniqueness theorem.
4. Uniqueness centralizer exclusion for subgroups `R <= M` with `N_S(R)` not contained in `M`.
5. Semiprime action of `K` on `N` and `N_S(K)` not contained in `M` once `|K|` is prime.

Credit: @bigdegenenergy
-/

-- Credit: @bigdegenenergy

open Subgroup
open scoped commutatorElement

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

private lemma eq_of_le_of_card_ge {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) : H = K := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype H := Fintype.ofFinite H
  have : Fintype K := Fintype.ofFinite K
  have hsub : (H : Set G).toFinset ⊆ (K : Set G).toFinset := by
    intro x hx
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hx ⊢
    exact hle hx
  have hcle : (K : Set G).toFinset.card ≤ (H : Set G).toFinset.card := by
    rw [Set.toFinset_card, Set.toFinset_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcard
  have heq := Finset.eq_of_subset_of_card_le hsub hcle
  ext x
  have := Finset.ext_iff.mp heq x
  simpa only [Set.mem_toFinset, SetLike.mem_coe] using this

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

/-- Schur-Zassenhaus existence of a complement to a normal Hall subgroup. -/
private lemma exists_compl {M : Type*} [Group M] [Finite M] {N : Subgroup M}
    [N.Normal] (hcop : (Nat.card N).Coprime N.index) :
    ∃ K : Subgroup M, N ⊔ K = ⊤ ∧ N ⊓ K = ⊥ ∧ Nat.card K = N.index := by
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  refine ⟨K, hK.sup_eq_top, hK.disjoint.eq_bot, card_compl_eq_index hK.sup_eq_top hK.disjoint.eq_bot⟩

/-- `[N, K] = N` when `N` is a normal Hall subgroup of solvable `M = N ⋊ K` with `N <= M'`. -/
private lemma commutator_eq_self {M : Type*} [Group M] [Finite M] [Group.IsSolvable M]
    {N K : Subgroup M} [hNnorm : N.Normal] (hNcop : (Nat.card N).Coprime N.index)
    (hNKsup : N ⊔ K = ⊤) (hNKinf : N ⊓ K = ⊥) (hNcomm : N ≤ commutator M) :
    ⁅N, K⁆ = N := by
  let L : Subgroup M := ⁅N, K⁆
  have hLN : L ≤ N := by
    rw [Subgroup.commutator_le]
    intro n hn k _
    change n * k * n⁻¹ * k⁻¹ ∈ N
    have h1 : k * n⁻¹ * k⁻¹ ∈ N := hNnorm.conj_mem n⁻¹ (N.inv_mem hn) k
    have h2 : n * (k * n⁻¹ * k⁻¹) ∈ N := N.mul_mem hn h1
    simpa [mul_assoc] using h2
  have hLnorm : L.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hNKsup]
    refine sup_le ?_ ?_
    · intro a ha
      rw [mem_normalizer_iff_map_conj_eq]
      refine eq_of_le_of_card_ge ?_ (by rw [card_map_of_injective (MulAut.conj a).injective])
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro n hn k hk
      change a * ⁅n, k⁆ * a⁻¹ ∈ L
      have heq : a * ⁅n, k⁆ * a⁻¹ = ⁅a * n, k⁆ * ⁅a, k⁆⁻¹ := by
        simp only [commutatorElement_def]; group
      rw [heq]
      exact L.mul_mem (Subgroup.commutator_mem_commutator (N.mul_mem ha hn) hk)
        (L.inv_mem (Subgroup.commutator_mem_commutator ha hk))
    · intro b hb
      rw [mem_normalizer_iff_map_conj_eq]
      refine eq_of_le_of_card_ge ?_ (by rw [card_map_of_injective (MulAut.conj b).injective])
      rw [Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
      intro n hn k hk
      change b * ⁅n, k⁆ * b⁻¹ ∈ L
      have heq : b * ⁅n, k⁆ * b⁻¹ = ⁅b * n * b⁻¹, b * k * b⁻¹⁆ := by
        simp only [commutatorElement_def]; group
      rw [heq]
      exact Subgroup.commutator_mem_commutator (hNnorm.conj_mem n hn b)
        (K.mul_mem (K.mul_mem hb hk) (K.inv_mem hb))
  have := hLnorm
  let π := QuotientGroup.mk' L
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective L
  let Nbar : Subgroup (M ⧸ L) := N.map π
  let Kbar : Subgroup (M ⧸ L) := K.map π
  have hNKbar_sup : Nbar ⊔ Kbar = ⊤ := by
    rw [← Subgroup.map_sup, hNKsup, Subgroup.map_top_of_surjective π hπsurj]
  have hKcard : Nat.card K = N.index := card_compl_eq_index hNKsup hNKinf
  have hcop_NK : (Nat.card N).Coprime (Nat.card K) := hKcard ▸ hNcop
  have hcop_bar : (Nat.card Nbar).Coprime (Nat.card Kbar) :=
    hcop_NK.coprime_dvd_left (N.card_map_dvd π) |>.coprime_dvd_right (K.card_map_dvd π)
  have hNKbar_inf : Nbar ⊓ Kbar = ⊥ := (disjoint_of_coprime_natCard hcop_bar).eq_bot
  have hcomm_bar : ∀ x ∈ Nbar, ∀ y ∈ Kbar, x * y = y * x := by
    rintro _ ⟨n, hn, rfl⟩ _ ⟨k, hk, rfl⟩
    have h1 : π (⁅n, k⁆) = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator hn hk)
    simp only [commutatorElement_def, map_mul, map_inv] at h1
    calc π n * π k = (π n * π k * (π n)⁻¹ * (π k)⁻¹) * (π k * π n) := by group
      _ = 1 * (π k * π n) := by rw [h1]
      _ = π k * π n := one_mul _
  have hKbar_norm : Kbar.Normal := by
    rw [← normalizer_eq_top_iff, eq_top_iff, ← hNKbar_sup]
    refine sup_le ?_ le_normalizer
    intro x hx
    rw [mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      have hc := hcomm_bar x hx y hy
      have : x * y * x⁻¹ = y := by rw [hc]; group
      rwa [this]
    · intro hy
      have hc := hcomm_bar x hx (x * y * x⁻¹) hy
      have : x * y * x⁻¹ = y := by
        calc x * y * x⁻¹ = x⁻¹ * (x * (x * y * x⁻¹)) := by group
          _ = x⁻¹ * ((x * y * x⁻¹) * x) := by rw [hc]
          _ = y := by group
      rwa [← this]
  have := hKbar_norm
  let Q := (M ⧸ L) ⧸ Kbar
  let ψ : M →* Abelianization Q :=
    (Abelianization.of (G := Q)).comp ((QuotientGroup.mk' Kbar).comp π)
  have hN_ker : N ≤ ψ.ker := by
    refine hNcomm.trans ?_
    change ⁅(⊤ : Subgroup M), ⊤⁆ ≤ ψ.ker
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker]
    simp [commutatorElement_def, map_mul, map_inv]
  have hQ_ab : ∀ q : Q, Abelianization.of q = 1 := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Kbar q
    have hy : y ∈ Nbar ⊔ Kbar := hNKbar_sup ▸ mem_top y
    rw [Subgroup.mem_sup_of_normal_right] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨n, hn, rfl⟩ := ha
    have hbk : QuotientGroup.mk' Kbar b = 1 := (QuotientGroup.eq_one_iff b).mpr hb
    have h1 : QuotientGroup.mk' Kbar (π n * b) = QuotientGroup.mk' Kbar (π n) := by
      rw [map_mul, hbk, mul_one]
    rw [h1]
    exact hN_ker hn
  have hQ_comm : commutator Q = ⊤ := by
    rw [eq_top_iff]
    intro q _
    exact (QuotientGroup.eq_one_iff q).mp (hQ_ab q)
  have hQ_bot : (⊤ : Subgroup Q) = ⊥ := by
    by_contra hne
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot hne
    rw [← _root_.commutator_def, hQ_comm] at hlt
    exact lt_irrefl ⊤ hlt
  have hKbar_top : Kbar = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have h1 : QuotientGroup.mk' Kbar y = 1 := by
      have : QuotientGroup.mk' Kbar y ∈ (⊥ : Subgroup Q) := hQ_bot ▸ mem_top _
      exact mem_bot.mp this
    exact (QuotientGroup.eq_one_iff y).mp h1
  have hNbar_bot : Nbar = ⊥ := by
    rw [← inf_top_eq Nbar, ← hKbar_top, hNKbar_inf]
  refine le_antisymm hLN ?_
  intro n hn
  have h1 : π n = 1 := mem_bot.mp (hNbar_bot ▸ mem_map_of_mem π hn)
  exact (QuotientGroup.eq_one_iff n).mp h1

private lemma normalizer_self_of_isCoatom {S : Type*} [Group S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : IsCoatom M) (hMne : M ≠ ⊥) : normalizer (M : Set S) = M := by
  refine (hM.le_iff_eq ?_).mp le_normalizer
  intro htop
  exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal M (normalizer_eq_top_iff.mp htop)).elim
    hMne hM.ne_top

/-- A nontrivial maximal subgroup of a nonabelian simple group cannot contain a complement `K`
having an elementary abelian subgroup of order `r ^ 3` when `r` does not divide `|N|`. -/
private lemma complement_no_rank_three {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (huniq : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    {M : Subgroup S} (hM : IsCoatom M) (hMne : M ≠ ⊥)
    {N K : Subgroup M} [N.Normal] (hNcop : (Nat.card N).Coprime N.index)
    (hNchar : ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
      normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M))
    (hNKsup : N ⊔ K = ⊤) (hNKinf : N ⊓ K = ⊥) :
    ∀ r : ℕ, r.Prime → ¬ ∃ A : Subgroup K,
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A := by
  intro r hr ⟨A, hAcomm, hApow, hAcard⟩
  have : Fact r.Prime := ⟨hr⟩
  have hAp : IsPGroup r A := by
    intro a
    exact ⟨1, Subtype.ext (by simpa using hApow a a.2)⟩
  have hrA : r ∣ Nat.card A := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAp
    cases k with
    | zero =>
      rw [hk, pow_zero] at hAcard
      have := one_lt_pow₀ hr.one_lt (by decide : 3 ≠ 0)
      omega
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _
  have hKcard : Nat.card K = N.index := card_compl_eq_index hNKsup hNKinf
  have hrK : r ∣ Nat.card K := hrA.trans (card_subgroup_dvd_card A)
  have hrM : r ∣ Nat.card M := hrK.trans (card_subgroup_dvd_card K)
  have hrnotN : ¬ r ∣ Nat.card N := fun h =>
    hr.one_lt.ne' (Nat.dvd_one.mp ((hKcard ▸ hNcop) ▸ Nat.dvd_gcd h hrK))
  let AM : Subgroup M := A.map K.subtype
  have hAMp : IsPGroup r AM := hAp.map K.subtype
  obtain ⟨R, hAMR⟩ := hAMp.exists_le_sylow
  let B : Subgroup S := AM.map M.subtype
  let RS : Subgroup S := (R : Subgroup M).map M.subtype
  have hBRS : B ≤ RS := map_mono hAMR
  have hRSM : RS ≤ M := map_subtype_le _
  have hBcard : Nat.card B = Nat.card A := by
    rw [card_map_of_injective M.subtype_injective, card_map_of_injective K.subtype_injective]
  have hBcomm : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact congrArg Subtype.val (congrArg Subtype.val (hAcomm a ha b hb))
  have hBpow : ∀ a ∈ B, a ^ r = 1 := by
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact congrArg Subtype.val (congrArg Subtype.val (hApow a ha))
  have hB3 : r ^ 3 ≤ Nat.card B := hBcard ▸ hAcard
  have hB2 : r ^ 2 ≤ Nat.card B :=
    (Nat.pow_le_pow_right hr.pos (by decide : 2 ≤ 3)).trans hB3
  have hBcent : B ≤ centralizer (B : Set S) :=
    fun a ha => mem_centralizer_iff.mpr fun b hb => hBcomm b hb a ha
  obtain ⟨L, _, hL⟩ := huniq r r B B hr hr hBcomm hBpow hB3 hBcomm hBpow hB2 hBcent
  have hLM := hL M ⟨hM, hBRS.trans hRSM⟩
  have hSelf : normalizer (M : Set S) = M := normalizer_self_of_isCoatom hM hMne
  have hNRS : normalizer (RS : Set S) ≤ M := by
    intro g hg
    have hconj := mem_normalizer_iff_map_conj_eq.mp hg
    have hRSconj : RS ≤ M.map (MulAut.conj g) := by
      rw [← hconj]
      exact map_mono hRSM
    have hMconj : IsCoatom (M.map (MulAut.conj g).toMonoidHom) :=
      ((MulAut.conj g).mapSubgroup.isCoatom_iff M).mpr hM
    have heq := (hL _ ⟨hMconj, hBRS.trans hRSconj⟩).trans hLM.symm
    exact hSelf ▸ mem_normalizer_iff_map_conj_eq.mpr heq
  exact hrnotN ((hNchar r hr).2 ⟨hrM, R, hNRS⟩)

/-- A subgroup of prime order is generated by every nontrivial element, so every nontrivial
element has the same centralizer as the whole subgroup. -/
private lemma semiprime_of_card_prime {M : Type*} [Group M] [Finite M] {N K : Subgroup M}
    (hKprime : (Nat.card K).Prime) :
    ∀ k ∈ K, k ≠ 1 → N ⊓ centralizer {k} = N ⊓ centralizer (K : Set M) := by
  intro k hk hk1
  have hzle : zpowers k ≤ K := zpowers_le.mpr hk
  have hzcard : Nat.card (zpowers k : Subgroup M) = Nat.card K := by
    have hdvd : Nat.card (zpowers k : Subgroup M) ∣ Nat.card K := card_dvd_of_le hzle
    rcases (Nat.dvd_prime hKprime).mp hdvd with h1 | h2
    · exfalso
      exact hk1 (mem_bot.mp (card_eq_one.mp h1 ▸ mem_zpowers k))
    · exact h2
  have hzeq : zpowers k = K := eq_of_le_of_card_ge hzle hzcard.ge
  ext x
  simp only [mem_inf, mem_centralizer_iff]
  constructor
  · rintro ⟨hxN, hxk⟩
    refine ⟨hxN, fun y hyK => ?_⟩
    rw [← hzeq] at hyK
    obtain ⟨n, rfl⟩ := hyK
    exact ((show Commute k x from hxk k rfl).zpow_left n).eq
  · rintro ⟨hxN, hxK⟩
    refine ⟨hxN, fun h hh => ?_⟩
    rw [Set.mem_singleton_iff.mp hh]
    exact hxK k hk

/-- **Transfer containment (Theorem 10.2).** The normal sigma-Hall subgroup `N` of a maximal
subgroup `M` lies in the commutator subgroup of `M`. -/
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
      N ≤ commutator M

/-- **Thompson's theorem (odd-order solvable case).** An element of prime order acting coprimely on
a non-nilpotent normal subgroup `N` of a finite odd-order solvable group fixes a nontrivial element
of `N`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ (N : Subgroup G), N.Normal → ¬ Group.IsNilpotent N →
    ∀ (k : G), (orderOf k).Prime → ¬ orderOf k ∣ Nat.card N →
    N ⊓ centralizer {k} ≠ ⊥

/-- **Prime-order complement (Sections 12 to 13).** A nontrivial complement `K` to the non-nilpotent
normal sigma-Hall subgroup `N = M_sigma` with `[N, K] = N`, rank at most two at every prime, and no
prime-order element acting freely on `N`, has prime order. -/
def H3 : Prop :=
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
        (Nat.card K).Prime

/-- **Prime centralizer (Section 14).** If a complement `K` to the non-nilpotent normal sigma-Hall
subgroup `N = M_sigma` has prime order, `[N, K] = N`, nontrivial `C_N(K)`, and `N_S(K)` not
contained in `M`, then `|C_N(K)|` is prime. -/
def H4 : Prop :=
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
      ∀ K : Subgroup M, N ⊔ K = ⊤ → N ⊓ K = ⊥ → (Nat.card K).Prime →
        ⁅N, K⁆ = N → N ⊓ centralizer (K : Set M) ≠ ⊥ →
        ¬ normalizer ((K.map M.subtype : Subgroup S) : Set S) ≤ M →
        (Nat.card (N ⊓ centralizer (K : Set M) : Subgroup M)).Prime

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 S _ _ _ hS M hM N hN hNne hNnotnil
  have hodd : Odd (Nat.card S) := hS.1
  have hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K := hS.2.1
  have huniq := hS.2.2.2.2
  have hMsol : Group.IsSolvable M := hsol M hM.ne_top
  have hModd : Odd (Nat.card M) := hodd.of_dvd_nat (card_subgroup_dvd_card M)
  have hNnorm : N.Normal := hN.1
  have hNcop : (Nat.card N).Coprime N.index := hN.2.1
  have hNchar := hN.2.2
  have := hNnorm
  -- M is nontrivial since N != bot
  have hMne : M ≠ ⊥ := by
    intro hbot
    apply hNne
    ext x
    simp only [mem_bot]
    exact ⟨fun _ => Subtype.ext (mem_bot.mp (hbot ▸ x.2)), fun h => h ▸ N.one_mem⟩
  -- Step 1: Schur-Zassenhaus complement K
  obtain ⟨K, hNKsup, hNKinf, hKcard⟩ := exists_compl hNcop
  have hcopNK : (Nat.card N).Coprime (Nat.card K) := hKcard ▸ hNcop
  -- Step 2: N <= commutator M from H1 gives K != bot and [N, K] = N
  have hNcomm : N ≤ commutator M := h1 S hS M hM N hN
  have hKne : K ≠ ⊥ := by
    intro hKbot
    have hNtop : N = ⊤ := by simpa [hKbot] using hNKsup
    have hcommtop : commutator M = ⊤ := eq_top_iff.mpr (hNtop ▸ hNcomm)
    have hMtop_ne_bot : (⊤ : Subgroup M) ≠ ⊥ := fun h => hNne (hNtop.trans h)
    have hlt := Group.IsSolvable.commutator_lt_of_ne_bot (G := M) hMtop_ne_bot
    rw [← _root_.commutator_def, hcommtop] at hlt
    exact lt_irrefl ⊤ hlt
  have hcommNK : ⁅N, K⁆ = N := commutator_eq_self hNcop hNKsup hNKinf hNcomm
  -- Step 3: Prime-order elements of K fix nontrivial elements of N (from H2)
  have hKfix : ∀ k ∈ K, (orderOf k).Prime → N ⊓ centralizer {k} ≠ ⊥ := by
    intro k hk hkp
    have hkK : orderOf k ∣ Nat.card K := Subgroup.orderOf_dvd_natCard K hk
    have hknotN : ¬ orderOf k ∣ Nat.card N := fun h =>
      hkp.one_lt.ne' (Nat.dvd_one.mp (hcopNK ▸ Nat.dvd_gcd h hkK))
    exact h2 M hModd hMsol N hNnorm hNnotnil k hkp hknotN
  -- Step 4: Rank of K is at most two at every prime
  have hKrank : ∀ r : ℕ, r.Prime → ¬ ∃ A : Subgroup K,
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A :=
    complement_no_rank_three huniq hM hMne hNcop hNchar hNKsup hNKinf
  -- Step 5: K has prime order (from H3), hence acts semiprimely on N
  have hKprime : (Nat.card K).Prime :=
    h3 S hS M hM N hN hNne hNnotnil K hNKsup hNKinf hKne hcommNK hKfix hKrank
  have hsemi : ∀ k ∈ K, k ≠ 1 → N ⊓ centralizer {k} = N ⊓ centralizer (K : Set M) :=
    semiprime_of_card_prime hKprime
  -- Step 6: C_N(K) != bot and N_S(K) is not contained in M
  have hCNKne : N ⊓ centralizer (K : Set M) ≠ ⊥ := by
    have hKnt : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp hKprime.one_lt
    obtain ⟨k0, hk0⟩ := exists_ne (1 : K)
    have hk1 : (k0 : M) ≠ 1 := fun h => hk0 (Subtype.ext h)
    have hkord : orderOf (k0 : M) = Nat.card K := by
      have hdvd : orderOf (k0 : M) ∣ Nat.card K := Subgroup.orderOf_dvd_natCard K k0.2
      rcases (Nat.dvd_prime hKprime).mp hdvd with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hk1
      · exact h2
    rw [← hsemi k0.1 k0.2 hk1]
    exact hKfix k0.1 k0.2 (hkord ▸ hKprime)
  have hNK_not_le : ¬ normalizer ((K.map M.subtype : Subgroup S) : Set S) ≤ M := by
    intro hle
    set r : ℕ := Nat.card K
    have hr : r.Prime := hKprime
    have : Fact r.Prime := ⟨hr⟩
    have hrM : r ∣ Nat.card M := card_subgroup_dvd_card K
    have hrnotN : ¬ r ∣ Nat.card N := fun h =>
      hr.one_lt.ne' (Nat.dvd_one.mp (hcopNK ▸ Nat.dvd_gcd h dvd_rfl))
    have hKp : IsPGroup r K := IsPGroup.of_card (n := 1) (by rw [pow_one])
    obtain ⟨R, hKR⟩ := hKp.exists_le_sylow
    have hRle : R ≤ K := by
      -- Since r is prime and does not divide |N|, r^2 does not divide |M| = |N| * r
      have hMcard : Nat.card M = Nat.card N * r := by
        rw [hKcard, mul_comm, N.index_mul_card]
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp R.isPGroup'
      have ha_le : a ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ a := by omega
        have hd2 : r ^ 2 ∣ Nat.card M :=
          (Nat.pow_dvd_pow r h2).trans (ha ▸ card_subgroup_dvd_card (R : Subgroup M))
        rw [hMcard, sq] at hd2
        exact hrnotN ((Nat.mul_dvd_mul_iff_right hr.pos).mp (by rwa [mul_comm] at hd2))
      have hRcard : Nat.card (R : Subgroup M) ≤ Nat.card K := by
        rw [ha]
        calc r ^ a ≤ r ^ 1 := Nat.pow_le_pow_right hr.pos ha_le
          _ = r := pow_one r
      exact (eq_of_le_of_card_ge hKR hRcard).ge
    have hReq : (R : Subgroup M) = K := le_antisymm hRle hKR
    exact hrnotN ((hNchar r hr).2 ⟨hrM, R, hReq ▸ hle⟩)
  -- Step 7: |C_N(K)| is prime (from H4)
  have hCprime : (Nat.card (N ⊓ centralizer (K : Set M) : Subgroup M)).Prime :=
    h4 S hS M hM N hN hNne hNnotnil K hNKsup hNKinf hKprime hcommNK hCNKne hNK_not_le
  exact ⟨K, hNKsup, hNKinf, hKne, hsemi, hCprime⟩

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
