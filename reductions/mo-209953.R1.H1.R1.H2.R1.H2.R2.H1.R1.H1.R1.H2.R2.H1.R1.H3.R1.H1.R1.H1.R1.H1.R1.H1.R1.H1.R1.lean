import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: a normal Sylow subgroup of a maximal subgroup, by rank

The claim is that each maximal subgroup `M` of a minimal simple group of odd order is the normalizer
of a nontrivial Sylow subgroup of `S`. It is split by the rank of the nilpotent normal subgroups of
`M`.

* `H1`: a theorem on solvable groups only (rank at most two at each prime).
* `H2`: rank at least three at `p`, and `M` has no nontrivial normal subgroup of order prime to `p`.
* `H3`: rank at least three at `p`, and `M` has a nontrivial normal `q`-subgroup, `q ≠ p`.

Proved here:

* `up`: a normal Sylow subgroup of `M` is a Sylow subgroup of `S`.
* With the uniqueness theorem, `M` contains the normalizer of a Sylow `p`-subgroup of `S`.
* `minl`: a nontrivial normal subgroup of order prime to `p` of a solvable `M` gives a nontrivial
  normal `q`-subgroup with `q ≠ p`.

Credit: @bigdegenenergy
-/

open Subgroup

namespace OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- **Rank at most two.** A nontrivial solvable group of odd order has a nontrivial normal Sylow
subgroup, if no nilpotent normal subgroup has an elementary abelian subgroup of order `p ^ 3`
(Bender and Glauberman, Section 4 and Theorem 5.7). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → Odd (Nat.card G) → Nontrivial G →
  (∀ (p : ℕ) (L E : Subgroup G), p.Prime → L.Normal → Group.IsNilpotent L → E ≤ L →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
  ∃ q : ℕ, q.Prime ∧ q ∣ Nat.card G ∧ ∃ Q : Sylow q G, (Q : Subgroup G).Normal

/-- **Rank at least three, characteristic `p`.** The maximal subgroup `M` has a nilpotent normal
subgroup with an elementary abelian subgroup of order `p ^ 3`, so `M` contains the normalizer of a
Sylow `p`-subgroup `P` of `S`. If `M` has no nontrivial normal subgroup of order prime to `p`, then
`P` is normal in `M`. -/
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
  ∀ (M L E : Subgroup S) (p : ℕ) (P : Sylow p S), IsCoatom M → p.Prime → L ≤ M →
    M ≤ normalizer (L : Set S) → Group.IsNilpotent L → E ≤ L → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
    (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E → E ≤ P → normalizer (P : Set S) ≤ M →
    (∀ D ≤ M, M ≤ normalizer (D : Set S) → ¬ p ∣ Nat.card D → D = ⊥) →
    M ≤ normalizer (P : Set S)

/-- **Rank at least three, mixed case.** The same configuration, but `M` has a nontrivial normal
subgroup `D` of prime power order, for a prime `q ≠ p`. Then a nontrivial Sylow subgroup of `S` is
normalized by `M`. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], Odd (Nat.card S) →
  (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
  (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
    (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) →
  (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) →
  (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
    (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
    A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M) →
  ∀ (M L E : Subgroup S) (p : ℕ) (P : Sylow p S), IsCoatom M → p.Prime → L ≤ M →
    M ≤ normalizer (L : Set S) → Group.IsNilpotent L → E ≤ L → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
    (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E → E ≤ P → normalizer (P : Set S) ≤ M →
    ∀ (q : ℕ) (D : Subgroup S), q.Prime → q ≠ p → D ≤ M → D ≠ ⊥ → M ≤ normalizer (D : Set S) →
    IsPGroup q D → ∃ r, r.Prime ∧ r ∣ Nat.card S ∧ ∃ Q : Sylow r S, M ≤ normalizer (Q : Set S)

/-- A normal Sylow subgroup of a maximal subgroup of a simple group is a Sylow subgroup. -/
theorem up {S : Type} [Group S] [Finite S] [IsSimpleGroup S] {M : Subgroup S} (hM : IsCoatom M)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ Nat.card M) (Q : Sylow q M) (hQ : (Q : Subgroup M).Normal) :
    q ∣ Nat.card S ∧ ∃ P : Sylow q S, M ≤ normalizer (P : Set S) := by
  have : Fact q.Prime := ⟨hq⟩
  have hqS : q ∣ Nat.card S := hd.trans (card_subgroup_dvd_card M)
  refine ⟨hqS, ?_⟩
  let T : Subgroup S := (Q : Subgroup M).map M.subtype
  have hTM : T ≤ M := map_subtype_le _
  have hTQ : T.subgroupOf M = Q := by
    exact comap_map_eq_self_of_injective M.subtype_injective _
  have hMT : M ≤ normalizer (T : Set S) := by
    have : (T.subgroupOf M).Normal := hTQ ▸ hQ
    exact normal_subgroupOf_iff_le_normalizer hTM |>.mp this
  have hcT : Nat.card T = Nat.card Q := card_map_of_injective M.subtype_injective
  have hT0 : T ≠ ⊥ := by
    intro h
    rw [h, card_bot] at hcT
    exact hq.one_lt.ne' (Nat.dvd_one.mp (hcT ▸ Q.dvd_card_of_dvd_card hd))
  have hN : normalizer (T : Set S) = M := by
    refine ((hM.le_iff.mp hMT).resolve_left fun h => ?_)
    have : T.Normal := normalizer_eq_top_iff.mp h
    rcases this.eq_bot_or_eq_top with h1 | h1
    · exact hT0 h1
    · exact hM.1 (top_le_iff.mp (h1 ▸ hTM))
  have hTp : IsPGroup q T := Q.isPGroup'.map _
  obtain ⟨P, hP⟩ := hTp.exists_le_sylow
  have hPT : T = P := by
    by_contra hne
    have hlt : T < P := lt_of_le_of_ne hP hne
    -- the normalizer condition in the `q`-group `P`
    have hnil : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have h1 : T.subgroupOf P < ⊤ := by
      rw [lt_top_iff_ne_top, Ne, subgroupOf_eq_top]
      exact fun h => hne (le_antisymm hP h)
    obtain ⟨x, hx1, hx2⟩ := SetLike.exists_of_lt
      (Group.normalizerCondition_of_isNilpotent _ h1)
    have hxN : (x : S) ∈ normalizer (T : Set S) := by
      rw [mem_normalizer_iff] at hx1 ⊢
      intro t
      constructor
      · intro ht
        exact (hx1 ⟨t, hP ht⟩).mp ht
      · intro ht
        have h3 : t ∈ (P : Subgroup S) := by
          have := mul_mem (mul_mem (inv_mem x.2) (hP ht)) x.2
          convert this using 1; group
        exact (hx1 ⟨t, h3⟩).mpr ht
    have hxM : (x : S) ∈ M := hN ▸ hxN
    -- `P ⊓ M` is a `q`-subgroup of `M` over `Q`
    have h4 : IsPGroup q ((P : Subgroup S).subgroupOf M) :=
      P.isPGroup'.comap_of_injective _ M.subtype_injective
    have h5 : (Q : Subgroup M) ≤ (P : Subgroup S).subgroupOf M := by
      rw [← hTQ]; exact fun y hy => hP hy
    have h6 := Q.is_maximal' h4 h5
    have h7 : (⟨x, hxM⟩ : M) ∈ (Q : Subgroup M) := h6 ▸ (mem_subgroupOf.mpr x.2)
    rw [← hTQ] at h7
    exact hx2 h7
  exact ⟨P, by rw [hPT] at hMT; exact hMT⟩

open scoped commutatorElement in
/-- A nontrivial solvable normal subgroup of order prime to `p` gives a nontrivial normal
`q`-subgroup for a prime `q ≠ p`. -/
theorem minl {S : Type} [Group S] [Finite S] {M D : Subgroup S} {p : ℕ} (hD : D ≤ M) (h0 : D ≠ ⊥)
    (hn : M ≤ normalizer (D : Set S)) (hs : Group.IsSolvable D) (hp : ¬ p ∣ Nat.card D) :
    ∃ (q : ℕ) (R : Subgroup S), q.Prime ∧ q ≠ p ∧ R ≤ M ∧ R ≠ ⊥ ∧ M ≤ normalizer (R : Set S) ∧
      IsPGroup q R := by
  classical
  -- a smallest nontrivial normal subgroup of `M` in `D`
  obtain ⟨A, ⟨a1, a2, a3⟩, amin⟩ := Set.exists_min_image
    {A : Subgroup S | A ≤ D ∧ A ≠ ⊥ ∧ M ≤ normalizer (A : Set S)} (fun A => Nat.card A)
    (Set.toFinite _) ⟨D, le_rfl, h0, hn⟩
  have key : ∀ B ≤ A, B ≠ ⊥ → M ≤ normalizer (B : Set S) → B = A := fun B h1 h2 h3 =>
    eq_of_le_of_card_ge h1 (amin B ⟨h1.trans a1, h2, h3⟩)
  have chr : ∀ C : Subgroup A, C.Characteristic → M ≤ normalizer (C.map A.subtype : Set S) := by
    intro C hC g hg
    have hg1 := a3 hg
    let f : MulAut A := normalizerMonoidHom A ⟨g, hg1⟩
    have hf : C.map f.toMonoidHom = C := characteristic_iff_map_eq.mp hC f
    rw [mem_normalizer_iff]
    have h1 : ∀ t ∈ C.map A.subtype, g * t * g⁻¹ ∈ C.map A.subtype := by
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
  have hAs : Group.IsSolvable A := Group.isSolvable_of_isSolvable_injective (inclusion_injective a1)
  have hAnt : Nontrivial A := (nontrivial_iff_ne_bot A).mpr a2
  -- `A` is commutative
  have hcomm : ∀ x y : A, x * y = y * x := by
    have h1 : (commutator A).map A.subtype = ⊥ := by
      by_contra h
      have h2 : (commutator A).map A.subtype = A := key _ (map_subtype_le _) h (chr _ inferInstance)
      have h3 : commutator A = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have h4 : (x : S) ∈ (commutator A).map A.subtype := by rw [h2]; exact x.2
        obtain ⟨y, hy, hyx⟩ := h4
        rwa [Subtype.ext hyx] at hy
      exact (Group.IsSolvable.commutator_lt_top_of_nontrivial A).ne h3
    have h2 : commutator A = ⊥ := (map_eq_bot_iff_of_injective _ A.subtype_injective).mp h1
    intro x y
    have h3 : ⁅x, y⁆ ∈ commutator A := commutator_mem_commutator (mem_top _) (mem_top _)
    rw [h2, mem_bot] at h3
    exact commutatorElement_eq_one_iff_mul_comm.mp h3
  obtain ⟨q, hq, hqA⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := A)).ne'
  have : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q A := default
  have hQn : (Q : Subgroup A).Normal := ⟨fun n hn g => by rw [hcomm g n]; simpa using hn⟩
  have hQ0 : (Q : Subgroup A).map A.subtype ≠ ⊥ := by
    intro h
    have h1 := (map_eq_bot_iff_of_injective _ A.subtype_injective).mp h
    have h2 := Q.dvd_card_of_dvd_card hqA
    rw [h1, card_bot] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  refine ⟨q, _, hq, ?_, (map_subtype_le _).trans (a1.trans hD), hQ0,
    chr _ (Q.characteristic_of_normal hQn), Q.isPGroup'.map _⟩
  rintro rfl
  exact hp (hqA.trans (card_dvd_of_le a1))

theorem main : H1 → H2 → H3 → OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 S _ _ _ hodd hsol hloc hx huniq M hM
  obtain ⟨x, hxp, hxn⟩ := hx
  have hx1 : x ≠ 1 := by rintro rfl; exact hxp.ne_one orderOf_one
  have hx' : ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x}) := ⟨x, hxp, hxn⟩
  -- it is sufficient to find a nontrivial Sylow subgroup that `M` normalizes
  have ntop : ∀ (r : ℕ), r.Prime → r ∣ Nat.card S → ∀ P : Sylow r S,
      normalizer (P : Set S) ≠ ⊤ := by
    intro r hr hd P h
    have : Fact r.Prime := ⟨hr⟩
    have hn : (P : Subgroup S).Normal := normalizer_eq_top_iff.mp h
    rcases hn.eq_bot_or_eq_top with h4 | h4
    · have h5 := P.dvd_card_of_dvd_card hd
      rw [h4, card_bot] at h5
      exact hr.one_lt.ne' (Nat.dvd_one.mp h5)
    · have h5 : IsPGroup r (centralizer {x}) := P.isPGroup'.to_le (h4 ▸ le_top)
      exact hxn h5.isNilpotent
  have fin : (∃ r, r.Prime ∧ r ∣ Nat.card S ∧ ∃ Q : Sylow r S, M ≤ normalizer (Q : Set S)) →
      ∃ p, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S, M = normalizer (P : Set S) := by
    rintro ⟨r, hr, hd, Q, hQ⟩
    exact ⟨r, hr, hd, Q, ((hM.le_iff.mp hQ).resolve_left (ntop r hr hd Q)).symm⟩
  apply fin
  have hMs : Group.IsSolvable M := hsol M hM.1
  by_cases hc : ∃ (p : ℕ) (L E : Subgroup S), p.Prime ∧ L ≤ M ∧ M ≤ normalizer (L : Set S) ∧
      Group.IsNilpotent L ∧ E ≤ L ∧ (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ p = 1) ∧
      p ^ 3 ≤ Nat.card E
  · obtain ⟨p, L, E, hp, l1, l2, l3, e1, e2, e3, e4⟩ := hc
    have : Fact p.Prime := ⟨hp⟩
    have hEp : IsPGroup p E := fun a => ⟨1, by
      apply Subtype.ext; rw [pow_one]; exact e3 a a.2⟩
    obtain ⟨P, hP⟩ := hEp.exists_le_sylow
    have hpE : p ∣ Nat.card E := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hEp
      rcases n with _ | n
      · rw [hn, pow_zero] at e4
        exact absurd e4 (not_le.mpr (Nat.one_lt_pow (by norm_num) hp.one_lt))
      · exact hn ▸ dvd_pow_self p n.succ_ne_zero
    have hpS : p ∣ Nat.card S := hpE.trans (card_subgroup_dvd_card E)
    have hNP : normalizer (P : Set S) ≤ M := by
      obtain ⟨M', hM', hle⟩ := (eq_top_or_exists_le_coatom (normalizer (P : Set S))).resolve_left
        (ntop p hp hpS P)
      obtain ⟨M₀, -, hu⟩ := huniq p p E E hp hp e2 e3 e4 e2 e3
        ((Nat.pow_le_pow_right hp.pos (by norm_num)).trans e4)
        (fun a ha => mem_centralizer_iff.mpr fun b hb => e2 b hb a ha)
      have h5 : M' = M := (hu M' ⟨hM', (hP.trans le_normalizer).trans hle⟩).trans
        (hu M ⟨hM, e1.trans l1⟩).symm
      exact h5 ▸ hle
    by_cases hD : ∀ D ≤ M, M ≤ normalizer (D : Set S) → ¬ p ∣ Nat.card D → D = ⊥
    · exact ⟨p, hp, hpS, P, h2 S hodd hsol hloc hx' huniq M L E p P hM hp l1 l2 l3 e1 e2 e3 e4 hP
        hNP hD⟩
    · push Not at hD
      obtain ⟨D, d1, d2, d3, d4⟩ := hD
      obtain ⟨q, R, hq, hqp, r1, r2, r3, r4⟩ := minl d1 d4 d2
        (hsol D fun h => hM.1 (top_le_iff.mp (h ▸ d1))) d3
      exact h3 S hodd hsol hloc hx' huniq M L E p P hM hp l1 l2 l3 e1 e2 e3 e4 hP hNP q R hq hqp
        r1 r2 r3 r4
  · have hMnt : Nontrivial M := by
      rw [nontrivial_iff_ne_bot]
      rintro rfl
      have h4 : zpowers x = ⊤ := (hM.le_iff.mp bot_le).resolve_right (by simpa using hx1)
      have h5 : ∀ a b : centralizer {x}, a * b = b * a := by
        intro a b
        obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (h4 ▸ mem_top (a : S) : (a : S) ∈ zpowers x)
        obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (h4 ▸ mem_top (b : S) : (b : S) ∈ zpowers x)
        apply Subtype.ext
        change (a : S) * b = b * a
        rw [← hi, ← hj, ← zpow_add, ← zpow_add, add_comm]
      let : CommGroup (centralizer {x}) := { (inferInstance : Group (centralizer {x})) with
        mul_comm := h5 }
      exact hxn CommGroup.isNilpotent
    obtain ⟨q, hq, hd, Q, hQ⟩ := h1 M hMs (hodd.of_dvd_nat (card_subgroup_dvd_card M)) hMnt (by
      intro p L E hp hL hLn hEL ha hb
      by_contra hcard
      refine hc ⟨p, L.map M.subtype, E.map M.subtype, hp, map_subtype_le _, ?_, ?_, map_mono hEL,
        ?_, ?_, ?_⟩
      · refine (normal_subgroupOf_iff_le_normalizer (map_subtype_le _)).mp ?_
        have h7 : (L.map M.subtype).subgroupOf M = L :=
          comap_map_eq_self_of_injective M.subtype_injective _
        rw [h7]; exact hL
      · exact Group.nilpotent_of_mulEquiv (L.equivMapOfInjective _ M.subtype_injective)
      · rintro _ ⟨a, ha', rfl⟩ _ ⟨b, hb', rfl⟩
        exact congrArg Subtype.val (ha a ha' b hb')
      · rintro _ ⟨a, ha', rfl⟩
        exact congrArg Subtype.val (hb a ha')
      · rw [card_map_of_injective M.subtype_injective]; exact not_lt.mp hcard)
    obtain ⟨h4, P, hP⟩ := up hM hq hd Q hQ
    exact ⟨q, hq, h4, P, hP⟩

end OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
