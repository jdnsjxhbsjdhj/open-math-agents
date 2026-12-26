import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: a maximal subgroup without normal `p'`-subgroups has a normal Sylow `p`-subgroup

`M` is a maximal subgroup of a minimal simple group `S` of odd order, `M` has rank at least three at
`p`, and no nontrivial normal subgroup of `M` has order prime to `p`. The claim is that the Sylow
`p`-subgroup is normal in `M`. This is Theorem 10.6 of Bender and Glauberman, *Local Analysis for the
Odd Order Theorem* (each maximal subgroup has `p`-length one). It is split as in the book.

* `H1`: Theorem 10.2 (a). `M` has a normal Hall subgroup `N` for the primes at which `M` has rank at
  least three.
* `H2`: Theorem 10.2 (c). A Sylow subgroup of `M` whose normalizer is in `M` is in the commutator
  subgroup of `M`.
* `H3`: Theorem 3.6, on solvable groups only. If an element of prime order in a complement of `N` has
  a centralizer in `N` with cyclic Sylow subgroups, `N` has `p`-length one.
* `H4`: Lemma 10.3, on finite groups only (coprime action).

Proved here: `N` is in the commutator subgroup of `M`, and Lemma 10.4 (b): a complement of `N` has an
element of prime order whose centralizer in `N` has cyclic Sylow subgroups. For this, take a prime `q`
that divides `|M : M'|`, a Sylow `q`-subgroup `Q` of the complement, and `g` in `N(Q)` and not in `M`.
If the claim is false for a central element `z` of `Q` and for its conjugate by `g`, then the
uniqueness theorem gives `C(z) ≤ M` and `g ∈ M`.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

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

/-- **Theorem 10.2 (c).** If a Sylow subgroup `Q` of a maximal subgroup `M` has its normalizer in `M`,
then `Q` is in the commutator subgroup of `M`. -/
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
  ∀ (M Q : Subgroup S) (q : ℕ), IsCoatom M → q.Prime → Q ≤ M → IsPGroup q Q →
    ¬ q ∣ Q.relIndex M → normalizer (Q : Set S) ≤ M → Q ≤ ⁅M, M⁆

/-- **Theorem 3.6.** Let `N` be a normal Hall subgroup of a solvable group `G` of odd order, in the
commutator subgroup of `G`, and let `K` be a complement. If `K` has an element `x` of prime order such
that the Sylow subgroups of the centralizer of `x` in `N` are cyclic, then `N` has `p`-length one for
each prime `p`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → Odd (Nat.card G) →
  ∀ (N K : Subgroup G) (x : G), N.Normal → (Nat.card N).Coprime N.index → N.IsComplement' K →
    N ≤ commutator G → x ∈ K → (orderOf x).Prime →
    (∀ r, r.Prime → ∀ a ∈ N, ∀ b ∈ N, a ^ r = 1 → b ^ r = 1 → a * b = b * a → x * a = a * x →
      x * b = b * x → a ≠ 1 → b ∈ zpowers a) →
    ∀ p, p.Prime → ∃ A B : Subgroup G, A.Normal ∧ B.Normal ∧ A ≤ B ∧ B ≤ N ∧
      ¬ p ∣ Nat.card A ∧ (∃ n, A.relIndex B = p ^ n) ∧ ¬ p ∣ B.relIndex N

/-- **Lemma 10.3.** Let `x` be an element of prime order of a finite group of odd order that normalizes
a subgroup `N` of order prime to the order of `x`. If `x` centralizes a noncyclic subgroup of order
`r ^ 2` of `N`, and `N` has an elementary abelian subgroup of order `r ^ 3`, then there are elementary
abelian subgroups `A`, `B` of `N` of order at least `r ^ 3` and `r ^ 2` that commute, and `x`
centralizes `B`. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → ∀ (N : Subgroup G) (x a b : G) (r : ℕ),
    x ∈ normalizer (N : Set G) → (orderOf x).Prime → (orderOf x).Coprime (Nat.card N) → r.Prime →
    a ∈ N → b ∈ N → a ^ r = 1 → b ^ r = 1 → a * b = b * a → x * a = a * x → x * b = b * x → a ≠ 1 →
    b ∉ zpowers a → (∃ A ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧
      r ^ 3 ≤ Nat.card A) →
    ∃ A ≤ N, ∃ B ≤ N, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ r = 1) ∧
      r ^ 3 ≤ Nat.card A ∧ (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ (∀ a ∈ B, a ^ r = 1) ∧
      r ^ 2 ≤ Nat.card B ∧ A ≤ centralizer (B : Set G) ∧ ∀ b ∈ B, x * b = b * x

theorem main : H1 → H2 → H3 → H4 → 
    OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 S _ _ _ hodd hsol hloc hx huniq M L E p P hM hp l1 l2 l3 e1 e2 e3 e4 hEP hNP hD
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := h1 S hodd hsol hloc hx huniq M hM
  have hpN : p ∣ Nat.card N := n5 p hp E (e1.trans l1) e2 e3 e4
  -- the uniqueness theorem for subgroups of `M`
  have unq : ∀ r, r.Prime → ∀ A B : Subgroup S, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      (∀ a ∈ A, a ^ r = 1) → r ^ 3 ≤ Nat.card A → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) →
      (∀ a ∈ B, a ^ r = 1) → r ^ 2 ≤ Nat.card B → A ≤ centralizer (B : Set S) → B ≤ M →
      ∀ M', IsCoatom M' → B ≤ M' → M' = M := by
    intro r hr A B a1 a2 a3 b1 b2 b3 hAB hBM M' hM' hBM'
    obtain ⟨M₀, -, hu⟩ := huniq r r A B hr hr a1 a2 a3 b1 b2 b3 hAB
    exact (hu M' ⟨hM', hBM'⟩).trans (hu M ⟨hM, hBM⟩).symm
  have ntop : ∀ (r : ℕ) (R : Subgroup S), r.Prime → IsPGroup r R → R ≠ ⊥ →
      normalizer (R : Set S) ≠ ⊤ := by
    intro r R hr hR h0 h
    have : Fact r.Prime := ⟨hr⟩
    have hn : R.Normal := normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h4 | h4
    · exact h0 h4
    · obtain ⟨x, -, hxn⟩ := hx
      have h5 : IsPGroup r (centralizer {x}) := hR.to_le (h4 ▸ le_top)
      exact hxn h5.isNilpotent
  have cM : ∀ T : Subgroup S, T ≤ M → (T.subgroupOf M).index = T.relIndex M := fun T _ => rfl
  have hMs : Group.IsSolvable M := hsol M hM.1
  have hMn : Nontrivial M := by
    rw [nontrivial_iff_ne_bot]
    rintro rfl
    have h5 : N = ⊥ := le_bot_iff.mp n1
    rw [h5, card_bot] at hpN
    exact hp.one_lt.ne' (Nat.dvd_one.mp hpN)
  have hcm : (commutator M).map M.subtype = ⁅M, M⁆ := map_subtype_commutator M
  have inD : ∀ (q : ℕ) (Q : Subgroup S), q.Prime → Q ≤ M → IsPGroup q Q → ¬ q ∣ Q.relIndex M →
      normalizer (Q : Set S) ≤ M → ¬ q ∣ (commutator M).index := by
    intro q Q hq hQM hQ hd hn h
    have h5 := h2 S hodd hsol hloc hx huniq M Q q hM hq hQM hQ hd hn
    have h6 : Q.subgroupOf M ≤ commutator M := by
      intro y hy
      have h7 : (y : S) ∈ (commutator M).map M.subtype := hcm ▸ h5 hy
      obtain ⟨w, hw, hwy⟩ := h7
      exact (Subtype.ext hwy : w = y) ▸ hw
    exact hd (h.trans (index_dvd_of_le h6))
  have pg : ∀ (r : ℕ) (A : Subgroup S), (∀ a ∈ A, a ^ r = 1) → IsPGroup r A := fun r A h a =>
    ⟨1, by apply Subtype.ext; rw [pow_one]; exact h a a.2⟩
  -- the primes of `N` do not divide `|M : M'|`
  have c1 : ∀ r, r.Prime → r ∣ Nat.card N → ¬ r ∣ (commutator M).index := by
    intro r hr hrN
    have : Fact r.Prime := ⟨hr⟩
    obtain ⟨A, a0, a1, a2, a3⟩ := n4 r hr hrN
    obtain ⟨R, hR⟩ := (pg r A a2).exists_le_sylow
    have hA0 : (R : Subgroup S) ≠ ⊥ := by
      intro h
      have h5 : A = ⊥ := le_bot_iff.mp (h ▸ hR)
      rw [h5, card_bot] at a3
      exact absurd a3 (not_le.mpr (Nat.one_lt_pow (by norm_num) hr.one_lt))
    have hRM : normalizer (R : Set S) ≤ M := by
      obtain ⟨M', hM', hle⟩ := (eq_top_or_exists_le_coatom (normalizer (R : Set S))).resolve_left
        (ntop r R hr R.isPGroup' hA0)
      have h5 := unq r hr A A a1 a2 a3 a1 a2
        ((Nat.pow_le_pow_right hr.pos (by norm_num)).trans a3)
        (fun a ha => mem_centralizer_iff.mpr fun b hb => a1 b hb a ha) (a0.trans n1) M' hM'
        ((hR.trans le_normalizer).trans hle)
      exact h5 ▸ hle
    exact inD r R hr (le_normalizer.trans hRM) R.isPGroup'
      (fun h => R.not_dvd_index (h.trans (relIndex_dvd_index_of_le (le_normalizer.trans hRM)))) hRM
  -- `N` as a subgroup of `M`
  let N₀ : Subgroup M := N.subgroupOf M
  have hN₀n : N₀.Normal := normal_subgroupOf_of_le_normalizer n2
  have hcN : Nat.card N₀ = Nat.card N := Nat.card_congr (subgroupOfEquivOfLe n1).toEquiv
  have hcop : (Nat.card N₀).Coprime N₀.index := by rw [hcN]; exact n3
  have hND : N₀ ≤ commutator M := by
    have h5 : Nat.card (N₀.map (QuotientGroup.mk' (commutator M))) = 1 := by
      by_contra h
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h
      have h6 : r ∣ Nat.card N := hcN ▸ hd.trans (card_map_dvd _ _)
      exact c1 r hr h6 (hd.trans (card_subgroup_dvd_card _))
    have h6 := card_eq_one.mp h5
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h6
    exact h6
  -- the prime `q` and the complement `K`
  have hDt : (commutator M).index ≠ 1 := fun h =>
    (Group.IsSolvable.commutator_lt_top_of_nontrivial (G := M)).ne (index_eq_one.mp h)
  obtain ⟨q, hq, hqD⟩ := Nat.exists_prime_and_dvd hDt
  have : Fact q.Prime := ⟨hq⟩
  have hqN : ¬ q ∣ Nat.card N := fun h => c1 q hq h hqD
  obtain ⟨K, hK⟩ := exists_right_complement'_of_coprime hcop
  let Q₀ : Sylow q K := default
  let Q₁ : Subgroup M := (Q₀ : Subgroup K).map K.subtype
  have hQ₁K : Q₁ ≤ K := map_subtype_le _
  have hQ₁i : ¬ q ∣ Q₁.index := by
    rw [← relIndex_mul_index hQ₁K, hq.dvd_mul]
    rintro (h | h)
    · have h5 : Q₁.subgroupOf K = Q₀ := comap_map_eq_self_of_injective K.subtype_injective _
      have h6 : Q₁.relIndex K = (Q₀ : Subgroup K).index := by rw [relIndex, h5]
      exact Q₀.not_dvd_index (h6 ▸ h)
    · rw [hK.index_eq_card, hcN] at h
      exact hqN h
  let Q : Subgroup S := Q₁.map M.subtype
  have hQM : Q ≤ M := map_subtype_le _
  have hQs : Q.subgroupOf M = Q₁ := comap_map_eq_self_of_injective M.subtype_injective _
  have hQp : IsPGroup q Q := (Q₀.isPGroup'.map _).map _
  have hQi : ¬ q ∣ Q.relIndex M := by rw [relIndex, hQs]; exact hQ₁i
  have hQK : ∀ y : M, (y : S) ∈ Q → y ∈ K := fun y hy =>
    hQ₁K (hQs ▸ (mem_subgroupOf.mpr hy : y ∈ Q.subgroupOf M))
  have hNQ : ¬ normalizer (Q : Set S) ≤ M := fun h => inD q Q hq hQM hQp hQi h hqD
  obtain ⟨g, hgQ, hgM⟩ := SetLike.not_le_iff_exists.mp hNQ
  -- a central element of order `q` in `Q`
  have hQd : q ∣ Nat.card Q := by
    have h5 : Nat.card Q = Nat.card Q₁ := card_map_of_injective M.subtype_injective
    have h6 : q ∣ Nat.card Q₁ * Q₁.index := by
      rw [card_mul_index]; exact hqD.trans (index_dvd_card _)
    rw [h5]
    exact (hq.dvd_mul.mp h6).resolve_right hQ₁i
  have : Nontrivial Q := by
    rw [← Finite.one_lt_card_iff_nontrivial]
    exact hq.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hQd)
  obtain ⟨z, hzQ, hzo, hzc⟩ : ∃ z ∈ Q, orderOf z = q ∧ ∀ y ∈ Q, z * y = y * z := by
    have h5 := hQp.center_nontrivial
    have h6 : q ∣ Nat.card (center Q) := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hQp.to_subgroup (center Q))
      have h7 := Finite.one_lt_card_iff_nontrivial.mpr h5
      rcases n with _ | n
      · rw [hn, pow_zero] at h7; exact absurd h7 (lt_irrefl 1)
      · exact hn ▸ dvd_pow_self q n.succ_ne_zero
    obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' q h6
    refine ⟨((w : Q) : S), (w : Q).2, ?_, fun y hy => ?_⟩
    · rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hw]
    · exact congrArg Subtype.val (mem_center_iff.mp w.2 ⟨y, hy⟩).symm
  -- an element of order `q` that does not have the property
  have bad : ∀ x ∈ Q, orderOf x = q → (¬ ∀ r, r.Prime → ∀ a ∈ N, ∀ b ∈ N, a ^ r = 1 → b ^ r = 1 →
      a * b = b * a → x * a = a * x → x * b = b * x → a ≠ 1 → b ∈ zpowers a) →
      ∃ B ≤ M, (∀ b ∈ B, x * b = b * x) ∧ ∀ M', IsCoatom M' → B ≤ M' → M' = M := by
    intro x hxQ hxo hn
    push Not at hn
    obtain ⟨r, hr, a, ha, b, hb, a1, a2, a3, a4, a5, a6, a7⟩ := hn
    have hrN : r ∣ Nat.card N := by
      have h5 : orderOf (⟨a, ha⟩ : N) = r := by
        rw [← Subgroup.orderOf_coe]
        exact orderOf_eq_prime a1 a6 (hp := ⟨hr⟩)
      exact h5 ▸ orderOf_dvd_natCard _
    obtain ⟨A, A0, B, B0, A1, A2, A3, B1, B2, B3, hAB, hxB⟩ := h4 S hodd N x a b r (n2 (hQM hxQ))
      (hxo ▸ hq) (hxo ▸ (hq.coprime_iff_not_dvd.mpr hqN)) hr ha hb a1 a2 a3 a4 a5 a6 a7 (n4 r hr hrN)
    exact ⟨B, B0.trans n1, hxB, unq r hr A B A1 A2 A3 B1 B2 B3 hAB (B0.trans n1)⟩
  -- the element of Lemma 10.4 (b)
  obtain ⟨x, hxQ, hxo, hxZ⟩ : ∃ x ∈ Q, orderOf x = q ∧ ∀ r, r.Prime → ∀ a ∈ N, ∀ b ∈ N, a ^ r = 1 →
      b ^ r = 1 → a * b = b * a → x * a = a * x → x * b = b * x → a ≠ 1 → b ∈ zpowers a := by
    by_contra hno
    push Not at hno
    have hz'Q : g * z * g⁻¹ ∈ Q := (mem_normalizer_iff.mp hgQ z).mp hzQ
    have hz'o : orderOf (g * z * g⁻¹) = q := by
      rw [← hzo]; exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective z
    obtain ⟨B, b1, b2, b3⟩ := bad z hzQ hzo (by push Not; exact hno z hzQ hzo)
    obtain ⟨B', c1', c2, c3⟩ := bad _ hz'Q hz'o (by push Not; exact hno _ hz'Q hz'o)
    -- the centralizer of the conjugate is in `M`
    have hCt : centralizer {g * z * g⁻¹} ≠ (⊤ : Subgroup S) := by
      intro h
      have h5 : g * z * g⁻¹ ∈ center S := by
        rw [mem_center_iff]
        intro y
        exact mem_centralizer_singleton_iff.mp (h ▸ mem_top y)
      rcases (inferInstance : (center S).Normal).eq_bot_or_eq_top with h6 | h6
      · rw [h6, mem_bot] at h5
        rw [h5, orderOf_one] at hz'o
        exact hq.one_lt.ne hz'o
      · exact hgM (by
          have h7 : z ∈ center S := h6 ▸ mem_top z
          have h8 : M.Normal := ⟨fun m hm y => by
            have : y * m * y⁻¹ = m := by
              rw [(mem_center_iff.mp (h6 ▸ mem_top m : m ∈ center S) y), mul_inv_cancel_right]
            rwa [this]⟩
          rcases h8.eq_bot_or_eq_top with h9 | h9
          · exact absurd h9 ((nontrivial_iff_ne_bot M).mp hMn)
          · exact absurd h9 hM.1)
    have hCM : centralizer {g * z * g⁻¹} ≤ M := by
      obtain ⟨M', hM', hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hCt
      have h5 := c3 M' hM' (fun b hb => hle (mem_centralizer_singleton_iff.mpr (c2 b hb).symm))
      exact h5 ▸ hle
    -- the conjugate of `M` contains `B`
    let c : S ≃* S := MulAut.conj g
    have hMc : M.comap c.toMonoidHom = M := by
      refine b3 _ ?_ ?_
      · have h5 := (OrderIso.isCoatom_iff (MulEquiv.comapSubgroup c) M).mpr hM
        exact h5
      · intro b hb
        refine hCM (mem_centralizer_singleton_iff.mpr ?_)
        change g * b * g⁻¹ * (g * z * g⁻¹) = g * z * g⁻¹ * (g * b * g⁻¹)
        have h5 := b2 b hb
        calc g * b * g⁻¹ * (g * z * g⁻¹) = g * (b * z) * g⁻¹ := by group
          _ = g * (z * b) * g⁻¹ := by rw [h5]
          _ = _ := by group
    have hgn : g ∈ normalizer (M : Set S) := by
      rw [mem_normalizer_iff]
      intro m
      have h5 : m ∈ M.comap c.toMonoidHom ↔ m ∈ M := by rw [hMc]
      exact h5.symm
    rcases hM.le_iff.mp (le_normalizer (H := M)) with h5 | h5
    · have h6 : M.Normal := normalizer_eq_top_iff.mp h5
      rcases h6.eq_bot_or_eq_top with h9 | h9
      · exact absurd h9 ((nontrivial_iff_ne_bot M).mp hMn)
      · exact absurd h9 hM.1
    · exact hgM (h5 ▸ hgn)
  -- `N` has `p`-length one
  have hoM : Odd (Nat.card M) := hodd.of_dvd_nat (card_subgroup_dvd_card M)
  have hxM : x ∈ M := hQM hxQ
  obtain ⟨A, B, A1, B1, hAB, hBN, A2, ⟨n, hn⟩, B2⟩ := h3 M hMs hoM N₀ K ⟨x, hxM⟩ hN₀n hcop hK hND
    (hQK ⟨x, hxM⟩ hxQ) (by rw [← Subgroup.orderOf_coe]; exact hxo ▸ hq) (by
      intro r hr a ha b hb a1 a2 a3 a4 a5 a6
      have h5 := hxZ r hr a ha b hb (by exact_mod_cast congrArg Subtype.val a1)
        (by exact_mod_cast congrArg Subtype.val a2) (congrArg Subtype.val a3)
        (congrArg Subtype.val a4) (congrArg Subtype.val a5) (fun h => a6 (Subtype.ext h))
      obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h5
      exact mem_zpowers_iff.mpr ⟨k, Subtype.ext (by rw [← hk]; rfl)⟩) p hp
  have nmap : ∀ T : Subgroup M, T.Normal → M ≤ normalizer (T.map M.subtype : Set S) := by
    intro T hT m hm
    rw [mem_normalizer_iff]
    intro y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨m, hm⟩ * t * ⟨m, hm⟩⁻¹, hT.conj_mem t ht _, rfl⟩
    · rintro ⟨t, ht, h⟩
      refine ⟨⟨m, hm⟩⁻¹ * t * ⟨m, hm⟩, by simpa using hT.conj_mem t ht (⟨m, hm⟩⁻¹), ?_⟩
      have h' : (t : S) = m * y * m⁻¹ := h
      change m⁻¹ * (t : S) * m = y
      rw [h']; group
  have hAb : A = ⊥ := by
    have h5 := hD (A.map M.subtype) (map_subtype_le _) (nmap A A1)
      (by rwa [card_map_of_injective M.subtype_injective])
    rwa [map_eq_bot_iff_of_injective _ M.subtype_injective] at h5
  rw [hAb, relIndex_bot_left] at hn
  have hBp : IsPGroup p B := IsPGroup.of_card hn
  have hBi : ¬ p ∣ B.index := by
    rw [← relIndex_mul_index hBN, hp.dvd_mul]
    rintro (h | h)
    · exact B2 h
    · have h5 : p ∣ Nat.card N₀ := hcN ▸ hpN
      exact hp.one_lt.ne' (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd h5 h))
  have hPM : (P : Subgroup S) ≤ M := le_normalizer.trans hNP
  have hPB : (P : Subgroup S).subgroupOf M ≤ B := by
    have h5 : IsPGroup p (B ⊔ (P : Subgroup S).subgroupOf M : Subgroup M) :=
      IsPGroup.to_sup_of_normal_left hBp P.isPGroup'.comap_subtype
    have h6 := (hBp.toSylow hBi).is_maximal' h5 le_sup_left
    have h7 : (B ⊔ (P : Subgroup S).subgroupOf M : Subgroup M) = B := h6
    exact le_sup_right.trans h7.le
  have hPB' : (P : Subgroup S) = B.map M.subtype := by
    refine (P.is_maximal' (hBp.map _) fun y hy => ?_).symm
    exact ⟨⟨y, hPM hy⟩, hPB (mem_subgroupOf.mpr hy), rfl⟩
  have h8 := nmap B B1
  rw [← hPB'] at h8
  exact h8

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
