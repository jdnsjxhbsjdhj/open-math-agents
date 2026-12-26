import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: mixed rank-three case split by nilpotency of the rank-three Hall subgroup

Let `M` be a maximal subgroup of a minimal simple group `S` of odd order, with a nilpotent normal
subgroup of rank at least three at `p` and a nontrivial normal `q`-subgroup (`q ≠ p`). We split
into two standard inputs of Bender and Glauberman, *Local Analysis for the Odd Order Theorem*:

* `H1`: Theorem 10.2 (a). `M` has a normal Hall subgroup `N` whose prime divisors are the primes
  at which `M` has an elementary abelian subgroup of order `r ^ 3`.
* `H2`: Theorem 15.2 (c). If `N` is nontrivial and not nilpotent, then `M` has a nontrivial normal
  nilpotent Hall subgroup `K`.

Proved here: any nontrivial normal nilpotent Hall subgroup of `M` contains a nontrivial normal
Sylow subgroup of `M`, which lifts via `up` to a Sylow subgroup of `S` normalized by `M`. This
closes both the case where `N` is nilpotent and the reduction from `H2`.

-- Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-- **Theorem 10.2 (a).** A maximal subgroup `M` has a normal Hall subgroup `N`, and the primes of `N`
are the primes at which `M` has an elementary abelian subgroup of order `r ^ 3`. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ M : Subgroup S, IsCoatom M → ∃ N ≤ M, M ≤ normalizer (N : Set S) ∧
    (Nat.card N).Coprime (N.relIndex M) ∧
    (∀ r, r.Prime → r ∣ Nat.card N → ∃ A ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A) ∧
    ∀ r, r.Prime → ∀ A ≤ M, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ r = 1) →
      r ^ 3 ≤ Nat.card A → r ∣ Nat.card N

/-- **Theorem 15.2 (c).** If the rank-three normal Hall subgroup `N` of `M` is nontrivial and not
nilpotent, then `M` has a nontrivial normal nilpotent Hall subgroup. -/
def H2 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ M N : Subgroup S, IsCoatom M → N ≤ M → M ≤ normalizer (N : Set S) →
    (Nat.card N).Coprime (N.relIndex M) →
    (∀ r, r.Prime → r ∣ Nat.card N → ∃ A ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ a ∈ A, a ^ r = 1) ∧ r ^ 3 ≤ Nat.card A) →
    (∀ r, r.Prime → ∀ A ≤ M, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ r = 1) →
      r ^ 3 ≤ Nat.card A → r ∣ Nat.card N) →
    N ≠ ⊥ → ¬ Group.IsNilpotent N →
    ∃ K ≤ M, K ≠ ⊥ ∧ M ≤ normalizer (K : Set S) ∧ Group.IsNilpotent K ∧
      (Nat.card K).Coprime (K.relIndex M)

/-- A nontrivial normal nilpotent Hall subgroup of a maximal subgroup `M` yields a Sylow subgroup
of `S` normalized by `M`. -/
theorem normal_sylow_of_nilpotent_hall {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    {M K : Subgroup S} (hM : IsCoatom M) (hKM : K ≤ M) (hK0 : K ≠ ⊥)
    (hMK : M ≤ normalizer (K : Set S)) (hKn : Group.IsNilpotent K)
    (hcop : (Nat.card K).Coprime (K.relIndex M)) :
    ∃ r, r.Prime ∧ r ∣ Nat.card S ∧ ∃ Q : Sylow r S, M ≤ normalizer (Q : Set S) := by
  have hKnt : Nontrivial K := (nontrivial_iff_ne_bot K).mpr hK0
  obtain ⟨r, hr, hrK⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := K)).ne'
  have : Fact r.Prime := ⟨hr⟩
  have : Group.IsNilpotent K := hKn
  let R₀ : Sylow r K := default
  have hR₀n : (R₀ : Subgroup K).Normal := inferInstance
  have hR₀c : (R₀ : Subgroup K).Characteristic := R₀.characteristic_of_normal hR₀n
  let R : Subgroup S := (R₀ : Subgroup K).map K.subtype
  have hRK : R ≤ K := map_subtype_le _
  have hRM : R ≤ M := hRK.trans hKM
  have hMR : M ≤ normalizer (R : Set S) := by
    intro g hg
    have hg1 := hMK hg
    let f : MulAut K := normalizerMonoidHom K ⟨g, hg1⟩
    have hf : (R₀ : Subgroup K).map f.toMonoidHom = R₀ :=
      characteristic_iff_map_eq.mp hR₀c f
    rw [mem_normalizer_iff]
    have h1 : ∀ t ∈ R, g * t * g⁻¹ ∈ R := by
      rintro _ ⟨c, hc, rfl⟩
      exact ⟨f c, hf ▸ mem_map_of_mem _ hc, rfl⟩
    refine fun t => ⟨h1 t, fun ht => ?_⟩
    obtain ⟨c, hc, hct⟩ := ht
    rw [← hf] at hc
    obtain ⟨d, hd, hdc⟩ := hc
    have h2 : g * (d : S) * g⁻¹ = g * t * g⁻¹ := by
      rw [← hct, ← hdc]; rfl
    have h3 : (d : S) = t := mul_left_cancel (mul_right_cancel h2)
    exact ⟨d, hd, h3⟩
  have hRp : IsPGroup r (R.subgroupOf M) :=
    (R₀.isPGroup'.map K.subtype).comap_of_injective _ M.subtype_injective
  have hRn : (R.subgroupOf M).Normal := (normal_subgroupOf_iff_le_normalizer hRM).mpr hMR
  have hRcard : Nat.card R = Nat.card R₀ := card_map_of_injective K.subtype_injective
  have hRcardM : Nat.card (R.subgroupOf M) = Nat.card R :=
    Nat.card_congr (subgroupOfEquivOfLe hRM).toEquiv
  have hri : ¬ r ∣ (R.subgroupOf M).index := by
    intro h
    have e1 : (R.subgroupOf M).index * Nat.card (R.subgroupOf M) = Nat.card M :=
      (R.subgroupOf M).index_mul_card
    have e2 : K.relIndex M * Nat.card K = Nat.card M := by
      rw [← Nat.card_congr (subgroupOfEquivOfLe hKM).toEquiv]
      exact (K.subgroupOf M).index_mul_card
    have e3 : (R₀ : Subgroup K).index * Nat.card R₀ = Nat.card K :=
      (R₀ : Subgroup K).index_mul_card
    have hmul : (R.subgroupOf M).index = K.relIndex M * (R₀ : Subgroup K).index := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := R₀))
      rw [← hRcard, ← hRcardM, e1, ← e2, mul_assoc, hRcardM, hRcard, e3]
    rw [hmul, hr.dvd_mul] at h
    rcases h with h | h
    · exact hr.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hrK h))
    · exact R₀.not_dvd_index h
  have hrM : r ∣ Nat.card M := hrK.trans (card_dvd_of_le hKM)
  let Q₀ : Sylow r M := hRp.toSylow hri
  have hQ₀n : (Q₀ : Subgroup M).Normal := hRn
  obtain ⟨hrS, Q, hQ⟩ :=
    OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.up
      hM hr hrM Q₀ hQ₀n
  exact ⟨r, hr, hrS, Q, hQ⟩

theorem main : H1 → H2 →
    OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 S _ _ _ hodd hsol hloc hx huniq M L E p P hM hp l1 l2 l3 e1 e2 e3 e4 hEP hNP
    q D hq hqp d1 d2 d3 d4
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := h1 S hodd hsol hloc hx huniq M hM
  have hpN : p ∣ Nat.card N := n5 p hp E (e1.trans l1) e2 e3 e4
  have hN0 : N ≠ ⊥ := by
    rintro rfl
    rw [card_bot] at hpN
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpN)
  by_cases hNn : Group.IsNilpotent N
  · exact normal_sylow_of_nilpotent_hall hM n1 hN0 n2 hNn n3
  · obtain ⟨K, k1, k0, k2, k3, k4⟩ :=
      h2 S hodd hsol hloc hx huniq M N hM n1 n2 n3 n4 n5 hN0 hNn
    exact normal_sylow_of_nilpotent_hall hM k1 k0 k2 k3 k4

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
