import OMAReductions.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd order: rank at least three, characteristic `p`, reduced via `O_p(M)` and `GL(2, q)`

Under the characteristic-`p` hypotheses (`O_{p'}(M) = 1`, `N_S(P) ≤ M`, `m_p(O_p(M)) ≥ 3`),
we take `O = O_p(M)` (the largest normal `p`-subgroup of `M`) and assume for contradiction
that `O < P`. In the solvable odd-order quotient `M / O`, the Fitting subgroup `F` is a
nontrivial `p'`-group not centralized by `P / O`, so some Sylow `q`-subgroup `Q_bar` of `F`
(`q ≠ p`) is normal in `M / O` and not centralized by `P / O`.

The target is split into three hypotheses:

* `H1`: `M` has no normal subgroup of index `p` (Glauberman's ZJ-theorem and control of transfer).
* `H2`: a pure solvable odd-order group theorem: if a `p`-subgroup does not centralize a normal
  `q`-subgroup `Q` (`q ≠ p`) of rank at most two, then the group has a normal subgroup of index `p`.
* `H3`: the remaining rank at least three mixed-core case inside `M`, where `O_p(M) Q` is normal
  in `M`, `Q` has an elementary abelian subgroup `B` of order at least `q ^ 3`, `N_S(R) ≤ M` for
  a Sylow `q`-subgroup `R` containing `Q`, `P` does not centralize `Q` modulo `O_p(M)`, and `M`
  has no normal subgroup of index `p`.

Credit: @bigdegenenergy
-/

open Subgroup
open scoped Pointwise

namespace OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-- **No quotient of order `p`.** Under the characteristic-`p` hypotheses (`O_{p'}(M) = 1`,
`N_S(P) ≤ M`), `M` has no normal subgroup of index `p`. -/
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
  ∀ (M L E : Subgroup S) (p : ℕ) (P : Sylow p S), IsCoatom M → p.Prime → L ≤ M →
    M ≤ normalizer (L : Set S) → Group.IsNilpotent L → E ≤ L → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
    (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E → E ≤ P → normalizer (P : Set S) ≤ M →
    (∀ D ≤ M, M ≤ normalizer (D : Set S) → ¬ p ∣ Nat.card D → D = ⊥) →
    ∀ N : Subgroup M, N.Normal → N.index ≠ p

/-- **Rank at most two obstruction.** In a finite solvable group `G` of odd order, if a `p`-subgroup
does not centralize a normal `q`-subgroup `Q` (`q ≠ p`) that has no elementary abelian subgroup of
order `q ^ 3`, then `G` has a normal subgroup of index `p`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → Odd (Nat.card G) →
  ∀ (p q : ℕ) (P Q : Subgroup G), p.Prime → q.Prime → q ≠ p →
    Q.Normal → IsPGroup q Q → IsPGroup p P →
    (∀ A ≤ Q, (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ q = 1) → Nat.card A < q ^ 3) →
    (∃ x ∈ P, ∃ y ∈ Q, x * y ≠ y * x) →
    ∃ N : Subgroup G, N.Normal ∧ N.index = p

/-- **Rank at least three two-prime obstruction.** In a minimal simple group `S` of odd order,
a maximal subgroup `M` with `O_{p'}(M) = 1`, `O = O_p(M) < P`, `C_M(O) ≤ O`, and `O^p(M) = M`
cannot have a normal subgroup `O ⊔ Q` where `Q` is a `q`-group (`q ≠ p`) of rank at least three
not centralized by `P` modulo `O`, with `N_S(R) ≤ M` for a Sylow `q`-subgroup `R` containing `Q`. -/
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
  ∀ (M O E Q B : Subgroup S) (p q : ℕ) (P : Sylow p S) (R : Sylow q S),
    IsCoatom M → p.Prime → q.Prime → q ≠ p →
    O ≤ M → M ≤ normalizer (O : Set S) → IsPGroup p O →
    E ≤ O → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    O < P → normalizer (P : Set S) ≤ M → centralizer (O : Set S) ⊓ M ≤ O →
    (∀ D ≤ M, M ≤ normalizer (D : Set S) → ¬ p ∣ Nat.card D → D = ⊥) →
    (∀ N : Subgroup M, N.Normal → N.index ≠ p) →
    Q ≤ M → IsPGroup q Q → M ≤ normalizer ((O ⊔ Q : Subgroup S) : Set S) →
    B ≤ Q → (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ q = 1) → q ^ 3 ≤ Nat.card B →
    Q ≤ R → normalizer (R : Set S) ≤ M →
    (∃ x ∈ (P : Subgroup S), ∃ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∉ O) →
    False

open scoped commutatorElement in
/-- If `F < A ≤ F ⊔ centralizer F` with `F, A` normal in `G` and `⁅A, A⁆ ≤ F`, then `A` is
nilpotent whenever `F` is nilpotent. -/
private theorem nilpotent_of_commutator_le_sup_centralizer {G : Type*} [Group G]
    {F A : Subgroup G} (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hAFC : A ≤ F ⊔ centralizer (F : Set G)) (hcommF : ⁅A, A⁆ ≤ F) :
    Group.IsNilpotent A := by
  have hlc : ∀ k, A.lowerCentralSeries (k + 1) ≤ F.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => simpa using hcommF
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ, commutator_le]
      intro x hx a ha
      have hxFk : x ∈ F.lowerCentralSeries k := ih hx
      have hxF : x ∈ F := Subgroup.lowerCentralSeries_le_self F k hxFk
      obtain ⟨f, hf, c, hc, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp (hAFC ha)
      have h1 : x * c = c * x := mem_centralizer_iff.mp hc x hxF
      have h2 : c * x⁻¹ = x⁻¹ * c := by
        calc c * x⁻¹ = x⁻¹ * (x * c) * x⁻¹ := by group
          _ = x⁻¹ * (c * x) * x⁻¹ := by rw [h1]
          _ = x⁻¹ * c := by group
      have hcomm_eq : ⁅x, f * c⁆ = ⁅x, f⁆ := by
        change x * (f * c) * x⁻¹ * (f * c)⁻¹ = x * f * x⁻¹ * f⁻¹
        calc x * (f * c) * x⁻¹ * (f * c)⁻¹ = x * f * (c * x⁻¹) * c⁻¹ * f⁻¹ := by group
          _ = x * f * (x⁻¹ * c) * c⁻¹ * f⁻¹ := by rw [h2]
          _ = x * f * x⁻¹ * f⁻¹ := by group
      rw [hcomm_eq]
      exact commutator_mem_commutator hxFk hf
  refine Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n := Group.nilpotencyClass F + 1) ?_
  rw [eq_bot_iff]
  exact (hlc _).trans (Subgroup.lowerCentralSeries_eq_bot_of_nilpotencyClass_le le_rfl).le

open scoped commutatorElement in
/-- In a finite solvable group, if `F < A` are normal subgroups, then `⁅A, A⁆ ⊔ F < A`. -/
private theorem commutator_sup_lt_of_solvable {G : Type*} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) {F A : Subgroup G} (hFn : F.Normal)
    (hFA : F < A) : ⁅A, A⁆ ⊔ F ≠ A := by
  intro hBAeq
  let FA : Subgroup A := F.subgroupOf A
  have hFAn : FA.Normal := normal_subgroupOf_of_le_normalizer (fun a _ =>
    mem_normalizer_iff.mpr fun x => ⟨fun hx => hFn.conj_mem x hx a, fun hx => by
      have h1 := hFn.conj_mem' (a * x * a⁻¹) hx a
      simpa [mul_assoc] using h1⟩)
  have hAnt : Nontrivial (A ⧸ FA) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact hFA.ne (le_antisymm hFA.le fun x hx => by
      have h1 : (QuotientGroup.mk' FA) ⟨x, hx⟩ = 1 := Subsingleton.elim _ _
      have h2 : (⟨x, hx⟩ : A) ∈ FA := (QuotientGroup.eq_one_iff (N := FA) _).mp h1
      exact mem_subgroupOf.mp h2)
  have hAsol : Group.IsSolvable A := Group.isSolvable_of_isSolvable_injective A.subtype_injective
  have hQsol : Group.IsSolvable (A ⧸ FA) := inferInstance
  have hct : commutator (A ⧸ FA) < ⊤ :=
    Group.IsSolvable.commutator_lt_top_of_nontrivial (A ⧸ FA)
  apply hct.ne
  rw [eq_top_iff]
  intro q _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective FA q
  have haB : (a : G) ∈ (⁅A, A⁆ : Subgroup G) ⊔ F := by rw [hBAeq]; exact a.2
  have hFAle : (⁅A, A⁆ : Subgroup G) ≤ A := commutator_le.mpr fun x hx y hy => by
    change x * y * x⁻¹ * y⁻¹ ∈ A
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  obtain ⟨u, hu, f, hf, huf⟩ := Subgroup.mem_sup_of_normal_right.mp haB
  have hfa : f ∈ A := hFA.le hf
  have hua : u ∈ A := hFAle hu
  have hqeq : QuotientGroup.mk' FA a = QuotientGroup.mk' FA ⟨u, hua⟩ := by
    have haeq : a = ⟨u, hua⟩ * ⟨f, hfa⟩ := Subtype.ext huf.symm
    have hff : QuotientGroup.mk' FA ⟨f, hfa⟩ = 1 :=
      (QuotientGroup.eq_one_iff (N := FA) ⟨f, hfa⟩).mpr (mem_subgroupOf.mpr hf)
    rw [haeq, map_mul, hff, mul_one]
  rw [hqeq]
  let K : Subgroup G := ((commutator (A ⧸ FA)).comap (QuotientGroup.mk' FA)).map A.subtype
  have hleK : (⁅A, A⁆ : Subgroup G) ≤ K := by
    rw [commutator_le]
    intro x hx y hy
    refine ⟨⁅(⟨x, hx⟩ : A), (⟨y, hy⟩ : A)⁆, ?_, rfl⟩
    change QuotientGroup.mk' FA ⁅(⟨x, hx⟩ : A), (⟨y, hy⟩ : A)⁆ ∈ commutator (A ⧸ FA)
    rw [map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  obtain ⟨v, hv, hvu⟩ := hleK hu
  have hveq : v = ⟨u, hua⟩ := Subtype.ext hvu
  exact hveq ▸ hv

open scoped commutatorElement in
/-- If `H` and `K` are normal subgroups, then `H ⊔ K` is normal. -/
private theorem normal_sup_of_normal {G : Type*} [Group G] {H K : Subgroup G}
    (hHn : H.Normal) (hKn : K.Normal) : (H ⊔ K).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨h, hh, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have h1 : g * (h * k) * g⁻¹ = (g * h * g⁻¹) * (g * k * g⁻¹) := by group
  rw [h1]
  exact mul_mem (mem_sup_left (hHn.conj_mem h hh g)) (mem_sup_right (hKn.conj_mem k hk g))

open scoped commutatorElement in
/-- If `A` is a normal subgroup, then `⁅A, A⁆` is normal. -/
private theorem normal_commutator_of_normal {G : Type*} [Group G] {A : Subgroup G}
    (hAn : A.Normal) : (⁅A, A⁆ : Subgroup G).Normal := by
  refine ⟨fun x hx g => ?_⟩
  let L : Subgroup G := (⁅A, A⁆ : Subgroup G).comap (MulAut.conj g).toMonoidHom
  have hle : (⁅A, A⁆ : Subgroup G) ≤ L := by
    rw [commutator_le]
    intro a ha b hb
    change g * ⁅a, b⁆ * g⁻¹ ∈ (⁅A, A⁆ : Subgroup G)
    have h1 : g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact commutator_mem_commutator (hAn.conj_mem a ha g) (hAn.conj_mem b hb g)
  exact hle hx

open scoped commutatorElement in
/-- In a finite solvable group, a normal nilpotent subgroup of maximal order contains its
centralizer. -/
private theorem centralizer_le_of_max_nilpotent {G : Type*} [Group G] [Finite G]
    (hsol : Group.IsSolvable G) (F : Subgroup G) (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hFmax : ∀ K : Subgroup G, K.Normal → Group.IsNilpotent K → Nat.card K ≤ Nat.card F) :
    centralizer (F : Set G) ≤ F := by
  let C : Subgroup G := centralizer (F : Set G)
  have hCn : C.Normal := @Subgroup.normal_centralizer G _ F hFn
  have hno : ∀ n : ℕ, ∀ A : Subgroup G, Nat.card A = n → F < A → A ≤ F ⊔ C → A.Normal → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hAn_card hFA hAFC hAn
      let B : Subgroup G := ⁅A, A⁆ ⊔ F
      have hBn : B.Normal := normal_sup_of_normal (normal_commutator_of_normal hAn) hFn
      have hFB : F ≤ B := le_sup_right
      have hBA : B ≤ A := sup_le (commutator_le.mpr fun x hx y hy => by
        change x * y * x⁻¹ * y⁻¹ ∈ A
        exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)) hFA.le
      have hBne : B ≠ A := commutator_sup_lt_of_solvable hsol hFn hFA
      by_cases hBF : B = F
      · have hcommF : ⁅A, A⁆ ≤ F := le_sup_left.trans hBF.le
        have hAnil : Group.IsNilpotent A :=
          nilpotent_of_commutator_le_sup_centralizer hFn hFnil hAFC hcommF
        exact hFA.ne (eq_of_le_of_card_ge hFA.le (hFmax A hAn hAnil))
      · have hBlt : Nat.card B < n := by
          rw [← hAn_card]
          exact lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hBA)) fun h =>
            hBne (eq_of_le_of_card_ge hBA h.ge)
        exact ih (Nat.card B) hBlt B rfl (lt_of_le_of_ne hFB (Ne.symm hBF)) (hBA.trans hAFC) hBn
  by_contra hnot
  have hltFC : F < F ⊔ C := lt_of_le_of_ne le_sup_left fun h => hnot (le_sup_right.trans h.symm.le)
  exact hno (Nat.card (F ⊔ C : Subgroup G)) (F ⊔ C) rfl hltFC le_rfl (normal_sup_of_normal hFn hCn)

/-- A finite nilpotent group has a unique normal Sylow `p`-subgroup for every prime `p`; if `p`
does not divide the order of any nontrivial normal `p`-subgroup of `G` and `F` is normal nilpotent
in `G`, then `p` does not divide `Nat.card F`. -/
private theorem not_dvd_of_no_normal_pgroup {G : Type*} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    (hOp : ∀ K : Subgroup G, K.Normal → IsPGroup p K → K = ⊥)
    {F : Subgroup G} (hFn : F.Normal) (hFnil : Group.IsNilpotent F) : ¬ p ∣ Nat.card F := by
  have : Fact p.Prime := ⟨hp⟩
  intro hd
  let P : Sylow p F := default
  have hPn : (P : Subgroup F).Normal := inferInstance
  have hPch : (P : Subgroup F).Characteristic := P.characteristic_of_normal hPn
  have hPmN : ((P : Subgroup F).map F.subtype).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    let φ : MulAut F :=
      { toFun := fun z => ⟨g * z * g⁻¹, hFn.conj_mem z z.2 g⟩
        invFun := fun z => ⟨g⁻¹ * z * g, hFn.conj_mem' z z.2 g⟩
        left_inv := fun z => Subtype.ext (by group)
        right_inv := fun z => Subtype.ext (by group)
        map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hmap : (P : Subgroup F).map φ.toMonoidHom = P :=
      characteristic_iff_map_eq.mp hPch φ
    have hmem : φ y ∈ (P : Subgroup F) := hmap ▸ mem_map_of_mem _ hy
    exact ⟨φ y, hmem, rfl⟩
  have hPeq := hOp _ hPmN (P.isPGroup'.map _)
  have hPb : (P : Subgroup F) = ⊥ := (map_eq_bot_iff_of_injective _ F.subtype_injective).mp hPeq
  have hdP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hd
  rw [hPb, card_bot] at hdP
  exact hp.one_lt.ne' (Nat.dvd_one.mp hdP)

/-- If a subgroup `P` does not centralize a finite nilpotent normal subgroup `F`, then `P` fails to
centralize the normal Sylow `q`-subgroup of `F` for some prime `q ∣ Nat.card F`. -/
private theorem exists_sylow_not_commute {G : Type*} [Group G] [Finite G]
    {F P : Subgroup G} (hFn : F.Normal) (hFnil : Group.IsNilpotent F)
    (hnc : ∃ x ∈ P, ∃ y ∈ F, x * y ≠ y * x) :
    ∃ (q : ℕ) (Q : Subgroup G), q.Prime ∧ q ∣ Nat.card F ∧ Q ≤ F ∧ Q.Normal ∧ IsPGroup q Q ∧
      ∃ x ∈ P, ∃ y ∈ Q, x * y ≠ y * x := by
  classical
  obtain ⟨x, hxP, y0, hy0F, hxy0⟩ := hnc
  -- First find a prime `q ∣ Nat.card F` and an element `y ∈ F` of `q`-power order with `x * y ≠ y * x`
  have hex_pp : ∀ n : ℕ, ∀ y ∈ F, orderOf y = n → x * y ≠ y * x →
      ∃ (q : ℕ) (y' : G), q.Prime ∧ y' ∈ F ∧ (∃ k, orderOf y' = q ^ k) ∧ x * y' ≠ y' * x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro y hyF hord hxy
      have hn1 : n ≠ 1 := by
        intro h1
        have hy1 : y = 1 := orderOf_eq_one_iff.mp (hord.trans h1)
        exact hxy (by rw [hy1, mul_one, one_mul])
      obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hn1
      let a := q ^ n.factorization q
      let b := n / a
      have ha_dvd : a ∣ n := Nat.ordProj_dvd n q
      have hab : a * b = n := Nat.mul_div_cancel' ha_dvd
      have hn0 : n ≠ 0 := hord ▸ (orderOf_pos y).ne'
      have ha_gt1 : 1 < a := by
        have hpos : 0 < n.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hq hn0 hqn
        exact Nat.one_lt_pow hpos.ne' hq.one_lt
      by_cases hb1 : b = 1
      · refine ⟨q, y, hq, hyF, ⟨n.factorization q, ?_⟩, hxy⟩
        have hna : n = a := by rw [← hab, hb1, mul_one]
        exact hord.trans hna
      · have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hab.symm ▸ (hord ▸ orderOf_pos y))
        have ha_pos : 0 < a := by omega
        have hb_gt1 : 1 < b := by omega
        have hcop : a.Coprime b := by
          refine Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_)
          have h1 : a * q ∣ n := by rw [← hab]; exact mul_dvd_mul_left a hd
          have h1' : q ^ (n.factorization q + 1) ∣ n := by
            rwa [pow_succ]
          have h2 := (hq.pow_dvd_iff_le_factorization hn0).mp h1'
          omega
        have hbez := Nat.gcd_eq_gcd_ab a b
        rw [hcop] at hbez
        have h1 : x * y ^ a ≠ y ^ a * x ∨ x * y ^ b ≠ y ^ b * x := by
          by_contra hboth
          push Not at hboth
          apply hxy
          have hya : Commute x (y ^ a) := hboth.1
          have hyb : Commute x (y ^ b) := hboth.2
          have hy_eq : y = (y ^ a) ^ Nat.gcdA a b * (y ^ b) ^ Nat.gcdB a b := by
            rw [← zpow_natCast y a, ← zpow_natCast y b, ← zpow_mul, ← zpow_mul, ← zpow_add]
            have hcast : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
              simpa using hbez.symm
            rw [hcast, zpow_one]
          rw [hy_eq]
          exact ((hya.zpow_right _).mul_right (hyb.zpow_right _)).eq
        rcases h1 with h1 | h1
        · have horda : orderOf (y ^ a) = b := by
            rw [orderOf_pow_of_dvd ha_pos.ne' (hord.symm ▸ ha_dvd), hord]
          have hblt : b < n := by rw [← hab]; exact lt_mul_of_one_lt_left hb_pos ha_gt1
          exact ih b hblt (y ^ a) (pow_mem hyF a) horda h1
        · have hordb : orderOf (y ^ b) = a := by
            rw [orderOf_pow_of_dvd hb_pos.ne' (hord.symm ▸ ⟨a, by rw [← hab, mul_comm]⟩), hord,
              ← hab, Nat.mul_div_cancel a hb_pos]
          have halt : a < n := by rw [← hab]; exact lt_mul_of_one_lt_right ha_pos hb_gt1
          exact ih a halt (y ^ b) (pow_mem hyF b) hordb h1
  obtain ⟨q, y, hq, hyF, ⟨k, hk⟩, hxy⟩ := hex_pp (orderOf y0) y0 hy0F rfl hxy0
  have : Fact q.Prime := ⟨hq⟩
  have hqdvd : q ∣ Nat.card F := by
    have hk0 : k ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hk
      exact hxy (by rw [orderOf_eq_one_iff.mp hk, mul_one, one_mul])
    exact (dvd_pow_self q hk0).trans (hk ▸ Subgroup.orderOf_dvd_natCard F hyF)
  have hzp : IsPGroup q (zpowers (⟨y, hyF⟩ : F)) := by
    rw [IsPGroup.iff_card, Nat.card_zpowers, ← Subgroup.orderOf_coe]
    exact ⟨k, hk⟩
  obtain ⟨Q, hQle⟩ := hzp.exists_le_sylow
  have hQn : (Q : Subgroup F).Normal := inferInstance
  have hQch : (Q : Subgroup F).Characteristic := Q.characteristic_of_normal hQn
  refine ⟨q, (Q : Subgroup F).map F.subtype, hq, hqdvd, map_subtype_le _, ?_, Q.isPGroup'.map _,
    x, hxP, y, ⟨⟨y, hyF⟩, hQle (mem_zpowers _), rfl⟩, hxy⟩
  refine ⟨fun u hu g => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hu
  let φ : MulAut F :=
    { toFun := fun w => ⟨g * w * g⁻¹, hFn.conj_mem w w.2 g⟩
      invFun := fun w => ⟨g⁻¹ * w * g, hFn.conj_mem' w w.2 g⟩
      left_inv := fun w => Subtype.ext (by group)
      right_inv := fun w => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hmap : (Q : Subgroup F).map φ.toMonoidHom = Q := characteristic_iff_map_eq.mp hQch φ
  exact ⟨φ v, hmap ▸ mem_map_of_mem _ hv, rfl⟩

/-- The largest normal `p`-subgroup `O_p(M)` of `M` inside `S`. -/
private theorem exists_max_normal_pgroup {S : Type*} [Group S] [Finite S]
    {M : Subgroup S} {p : ℕ} (hp : p.Prime) :
    ∃ O : Subgroup S, O ≤ M ∧ M ≤ normalizer (O : Set S) ∧ IsPGroup p O ∧
      ∀ K : Subgroup S, K ≤ M → M ≤ normalizer (K : Set S) → IsPGroup p K → K ≤ O := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let Pset : Set (Subgroup S) := {K | K ≤ M ∧ M ≤ normalizer (K : Set S) ∧ IsPGroup p K}
  obtain ⟨O, ⟨hOM, hOn, hOp⟩, hOmax⟩ := Set.exists_max_image Pset (fun K => Nat.card K)
    (Set.toFinite _) ⟨⊥, bot_le, fun g _ => by rw [mem_normalizer_iff]; simp, IsPGroup.of_bot⟩
  refine ⟨O, hOM, hOn, hOp, fun K hKM hKn hKp => ?_⟩
  have hsupM : O ⊔ K ≤ M := sup_le hOM hKM
  have hdir : ∀ g ∈ M, ∀ x ∈ O ⊔ K, g * x * g⁻¹ ∈ O ⊔ K := by
    intro g hg x hx
    have hO := mem_normalizer_iff.mp (hOn hg)
    have hK := mem_normalizer_iff.mp (hKn hg)
    rw [Subgroup.sup_eq_closure] at hx
    refine Subgroup.closure_induction (p := fun x _ => g * x * g⁻¹ ∈ O ⊔ K) ?_ ?_ ?_ ?_ hx
    · rintro y (hy | hy)
      · exact mem_sup_left ((hO y).mp hy)
      · exact mem_sup_right ((hK y).mp hy)
    · simp
    · intro a b _ _ iha ihb
      have hmul : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [hmul]; exact mul_mem iha ihb
    · intro a _ iha
      have hinv : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [hinv]; exact inv_mem iha
  have hsupN : M ≤ normalizer ((O ⊔ K : Subgroup S) : Set S) := by
    intro g hg
    rw [mem_normalizer_iff]
    intro x
    refine ⟨hdir g hg x, fun hx => ?_⟩
    have h1 := hdir g⁻¹ (inv_mem hg) (g * x * g⁻¹) hx
    have h2 : g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ = x := by group
    rwa [h2] at h1
  have hsupP : IsPGroup p (O ⊔ K : Subgroup S) := by
    have h1 : ((O.subgroupOf M) ⊔ (K.subgroupOf M)).map M.subtype = O ⊔ K := by
      rw [Subgroup.map_sup, map_subgroupOf_eq_of_le hOM, map_subgroupOf_eq_of_le hKM]
    rw [← h1]
    have : (O.subgroupOf M).Normal := normal_subgroupOf_of_le_normalizer hOn
    have hOsubP : IsPGroup p (O.subgroupOf M) := hOp.comap_of_injective _ M.subtype_injective
    have hKsubP : IsPGroup p (K.subgroupOf M) := hKp.comap_of_injective _ M.subtype_injective
    exact (IsPGroup.to_sup_of_normal_left hOsubP hKsubP).map _
  have hcard : Nat.card (O ⊔ K : Subgroup S) ≤ Nat.card O := hOmax _ ⟨hsupM, hsupN, hsupP⟩
  have heq : O ⊔ K = O := (eq_of_le_of_card_ge le_sup_left hcard).symm
  exact le_sup_right.trans heq.le

theorem main : H1 → H2 → H3 →
    OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 S _ _ _ hodd hsol hloc hx huniq M L E p P hM hp hLM hLn hLnil hEL hEc hEe hEcard
    hEP hNP hD
  have : Fact p.Prime := ⟨hp⟩
  have hMsol : Group.IsSolvable M := hsol M hM.1
  have hModd : Odd (Nat.card M) := hodd.of_dvd_nat (card_subgroup_dvd_card M)
  have hPM : (P : Subgroup S) ≤ M := le_normalizer.trans hNP
  have hnoP : ∀ N : Subgroup M, N.Normal → N.index ≠ p :=
    h1 S hodd hsol hloc hx huniq M L E p P hM hp hLM hLn hLnil hEL hEc hEe hEcard hEP hNP hD
  -- Let `O = O_p(M)` be the largest normal `p`-subgroup of `M`.
  obtain ⟨O, hOM, hOn, hOp, hOmax⟩ := exists_max_normal_pgroup (M := M) hp
  -- `O ≤ P`
  have hOP : O ≤ P := by
    have h1 : (O.subgroupOf M).Normal := normal_subgroupOf_of_le_normalizer hOn
    have h2 : IsPGroup p (O.subgroupOf M) := hOp.comap_of_injective _ M.subtype_injective
    have hPsub : IsPGroup p ((P : Subgroup S).subgroupOf M) :=
      P.isPGroup'.comap_of_injective _ M.subtype_injective
    let PM : Sylow p M :=
      { toSubgroup := (P : Subgroup S).subgroupOf M
        isPGroup' := hPsub
        is_maximal' := fun {Q} hQp hPQ => by
          have hQm : IsPGroup p (Q.map M.subtype) := hQp.map _
          have hPle : (P : Subgroup S) ≤ Q.map M.subtype := by
            intro x hx
            exact ⟨⟨x, hPM hx⟩, hPQ (mem_subgroupOf.mpr hx), rfl⟩
          have heq := P.is_maximal' hQm hPle
          ext ⟨x, hxM⟩
          constructor
          · intro hxQ
            have hxP : x ∈ (P : Subgroup S) := heq ▸ ⟨⟨x, hxM⟩, hxQ, rfl⟩
            exact mem_subgroupOf.mpr hxP
          · intro hxP
            exact hPQ hxP }
    have hle : O.subgroupOf M ≤ PM := h2.le_sylow_of_normal PM
    intro x hxO
    have hxOM : (⟨x, hOM hxO⟩ : M) ∈ O.subgroupOf M := mem_subgroupOf.mpr hxO
    exact mem_subgroupOf.mp (hle hxOM)
  -- Helper: any positive integer whose only prime divisor is `p` is a power of `p`
  have hpow_of_only_prime : ∀ n : ℕ, 0 < n → (∀ q, q.Prime → q ∣ n → q = p) → ∃ k, n = p ^ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn honly
      by_cases h1 : n = 1
      · exact ⟨0, by simp [h1]⟩
      · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd h1
        have hqp : q = p := honly q hq hqn
        rw [hqp] at hqn
        obtain ⟨m, rfl⟩ := hqn
        have hm0 : 0 < m := Nat.pos_of_mul_pos_left hn
        have hmlt : m < p * m := lt_mul_of_one_lt_left hm0 hp.one_lt
        obtain ⟨k, rfl⟩ := ih m hmlt hm0 fun r hr hrm => honly r hr (hrm.trans (dvd_mul_left m p))
        exact ⟨k + 1, by rw [pow_succ']⟩
  -- `L ≤ O` (hence `E ≤ O`), since `L` is nilpotent normal in `M` and `O_{p'}(M) = 1`
  have hLO : L ≤ O := by
    refine hOmax L hLM hLn ?_
    rw [IsPGroup.iff_card]
    refine hpow_of_only_prime (Nat.card L) Nat.card_pos fun q hq hqL => ?_
    by_contra hqp
    have : Fact q.Prime := ⟨hq⟩
    let Q : Sylow q L := default
    have hQn : (Q : Subgroup L).Normal := inferInstance
    have hQch : (Q : Subgroup L).Characteristic := Q.characteristic_of_normal hQn
    let D : Subgroup S := (Q : Subgroup L).map L.subtype
    have hDM : D ≤ M := (map_subtype_le _).trans hLM
    have hDn : M ≤ normalizer (D : Set S) := by
      intro g hg
      have hgL := hLn hg
      let φ : MulAut L := normalizerMonoidHom L ⟨g, hgL⟩
      have hmap : (Q : Subgroup L).map φ.toMonoidHom = Q := characteristic_iff_map_eq.mp hQch φ
      rw [mem_normalizer_iff]
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨φ y, hmap ▸ mem_map_of_mem _ hy, rfl⟩
      · rintro ⟨y, hy, hyx⟩
        rw [← hmap] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        have hzx : (z : S) = x := by
          have : g * (z : S) * g⁻¹ = g * x * g⁻¹ := hyx
          exact mul_left_cancel (mul_right_cancel this)
        exact ⟨z, hz, hzx⟩
    have hDp : ¬ p ∣ Nat.card D := by
      have hcard : Nat.card D = Nat.card Q := card_map_of_injective L.subtype_injective
      rw [hcard]
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
      rw [hk]
      intro hd
      exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm
    have hDbot : D = ⊥ := hD D hDM hDn hDp
    have hQbot : (Q : Subgroup L) = ⊥ :=
      (map_eq_bot_iff_of_injective _ L.subtype_injective).mp hDbot
    have hqQ : q ∣ Nat.card Q := Q.dvd_card_of_dvd_card hqL
    rw [hQbot, card_bot] at hqQ
    exact hq.one_lt.ne' (Nat.dvd_one.mp hqQ)
  have hEO : E ≤ O := hEL.trans hLO
  -- `O` is a normal nilpotent subgroup of `M` of maximal order, hence `C_M(O) ≤ O`
  have hOnM : (O.subgroupOf M).Normal := normal_subgroupOf_of_le_normalizer hOn
  have hOnil : Group.IsNilpotent (O.subgroupOf M) :=
    (hOp.comap_of_injective _ M.subtype_injective).isNilpotent
  have hOmaxM : ∀ K : Subgroup M, K.Normal → Group.IsNilpotent K →
      Nat.card K ≤ Nat.card (O.subgroupOf M) := by
    intro K hKn hKnil
    have hKM : K.map M.subtype ≤ M := map_subtype_le K
    have hKMn : M ≤ normalizer ((K.map M.subtype : Subgroup S) : Set S) := by
      refine (normal_subgroupOf_iff_le_normalizer hKM).mp ?_
      change (comap M.subtype (map M.subtype K)).Normal
      rwa [comap_map_eq_self_of_injective M.subtype_injective]
    have hKnilS : Group.IsNilpotent (K.map M.subtype) :=
      Group.nilpotent_of_mulEquiv (K.equivMapOfInjective _ M.subtype_injective)
    have hKp : IsPGroup p (K.map M.subtype) := by
      rw [IsPGroup.iff_card]
      refine hpow_of_only_prime (Nat.card (K.map M.subtype)) Nat.card_pos fun q hq hqK => ?_
      by_contra hqp
      have : Fact q.Prime := ⟨hq⟩
      let Q : Sylow q (K.map M.subtype) := default
      have hQn : (Q : Subgroup (K.map M.subtype)).Normal := inferInstance
      have hQch : (Q : Subgroup (K.map M.subtype)).Characteristic := Q.characteristic_of_normal hQn
      let D : Subgroup S := (Q : Subgroup (K.map M.subtype)).map (K.map M.subtype).subtype
      have hDM : D ≤ M := (map_subtype_le _).trans hKM
      have hDn : M ≤ normalizer (D : Set S) := by
        intro g hg
        let φ : MulAut (K.map M.subtype) := normalizerMonoidHom (K.map M.subtype) ⟨g, hKMn hg⟩
        have hmap : (Q : Subgroup (K.map M.subtype)).map φ.toMonoidHom = Q :=
          characteristic_iff_map_eq.mp hQch φ
        rw [mem_normalizer_iff]
        intro x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨φ y, hmap ▸ mem_map_of_mem _ hy, rfl⟩
        · rintro ⟨y, hy, hyx⟩
          rw [← hmap] at hy
          obtain ⟨z, hz, rfl⟩ := hy
          have hzx : (z : S) = x := mul_left_cancel (mul_right_cancel hyx)
          exact ⟨z, hz, hzx⟩
      have hDp : ¬ p ∣ Nat.card D := by
        rw [card_map_of_injective (K.map M.subtype).subtype_injective]
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp Q.isPGroup'
        rw [hk]
        intro hd
        exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)).symm
      have hDbot : D = ⊥ := hD D hDM hDn hDp
      have hQbot : (Q : Subgroup (K.map M.subtype)) = ⊥ :=
        (map_eq_bot_iff_of_injective _ (K.map M.subtype).subtype_injective).mp hDbot
      have hqQ : q ∣ Nat.card Q := Q.dvd_card_of_dvd_card hqK
      rw [hQbot, card_bot] at hqQ
      exact hq.one_lt.ne' (Nat.dvd_one.mp hqQ)
    have hle : K.map M.subtype ≤ O := hOmax _ hKM hKMn hKp
    have h1 : Nat.card K = Nat.card (K.map M.subtype) := card_map_of_injective M.subtype_injective |>.symm
    have h2 : Nat.card (O.subgroupOf M) = Nat.card O :=
      Nat.card_congr (subgroupOfEquivOfLe hOM).toEquiv
    rw [h1, h2]
    exact Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hle)
  have hCMO : centralizer (O : Set S) ⊓ M ≤ O := by
    have hcent := centralizer_le_of_max_nilpotent hMsol (O.subgroupOf M) hOnM hOnil hOmaxM
    rintro x ⟨hxC, hxM⟩
    have hxmem : (⟨x, hxM⟩ : M) ∈ centralizer ((O.subgroupOf M : Subgroup M) : Set M) := by
      rw [mem_centralizer_iff]
      intro y hy
      apply Subtype.ext
      exact mem_centralizer_iff.mp hxC y (mem_subgroupOf.mp hy)
    exact mem_subgroupOf.mp (hcent hxmem)
  -- If `O = P`, then `M ≤ normalizer P`. Otherwise `O < P` and we derive `False`.
  by_cases hOeqP : O = (P : Subgroup S)
  · change M ≤ normalizer ((P : Subgroup S) : Set S)
    rw [← hOeqP]
    exact hOn
  exfalso
  have hOltP : O < (P : Subgroup S) := lt_of_le_of_ne hOP hOeqP
  -- Pass to the quotient `G = M ⧸ (O.subgroupOf M)`
  let OM : Subgroup M := O.subgroupOf M
  let G := M ⧸ OM
  let π : M →* G := QuotientGroup.mk' OM
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective OM
  have hGsol : Group.IsSolvable G := inferInstance
  have hGodd : Odd (Nat.card G) := hModd.of_dvd_nat (by
    have := Subgroup.index_mul_card OM
    rw [Subgroup.index_eq_card] at this
    exact ⟨Nat.card OM, by linarith⟩)
  -- `G` has no nontrivial normal `p`-subgroup
  have hGOp : ∀ K : Subgroup G, K.Normal → IsPGroup p K → K = ⊥ := by
    intro K hKn hKp
    let Kpre : Subgroup M := K.comap π
    have hKpreN : Kpre.Normal := hKn.comap π
    have hKpreP : IsPGroup p Kpre := by
      rw [IsPGroup.iff_card]
      have hcard : Nat.card Kpre = Nat.card K * Nat.card OM := by
        have h1 : OM ≤ Kpre := by
          intro x hx
          change π x ∈ K
          have hpi : π x = 1 := (QuotientGroup.eq_one_iff (N := OM) x).mpr hx
          rw [hpi]
          exact K.one_mem
        have h4 : (OM.subgroupOf Kpre).index * Nat.card (OM.subgroupOf Kpre) = Nat.card Kpre :=
          (OM.subgroupOf Kpre).index_mul_card
        have h3 : (OM.subgroupOf Kpre).index = Nat.card K := by
          rw [Subgroup.index_eq_card]
          have hker : (π.comp Kpre.subtype).ker = OM.subgroupOf Kpre := by
            ext x
            simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, coe_subtype, mem_subgroupOf]
            exact QuotientGroup.eq_one_iff (N := OM) (x : M)
          have hrange : (π.comp Kpre.subtype).range = K := by
            ext g
            constructor
            · rintro ⟨x, rfl⟩; exact x.2
            · intro hg
              obtain ⟨m, rfl⟩ := hπsurj g
              exact ⟨⟨m, hg⟩, rfl⟩
          have heq := (QuotientGroup.quotientKerEquivRange (π.comp Kpre.subtype)).toEquiv
          rw [hker, hrange] at heq
          exact Nat.card_congr heq
        rw [Nat.card_congr (subgroupOfEquivOfLe h1).toEquiv, h3] at h4
        exact h4.symm
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hKp
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hOp.comap_of_injective _ M.subtype_injective)
      change Nat.card OM = p ^ b at hb
      exact ⟨a + b, by rw [hcard, ha, hb, pow_add]⟩
    have hKleO : Kpre.map M.subtype ≤ O := by
      refine hOmax _ (map_subtype_le _) ?_ (hKpreP.map _)
      refine (normal_subgroupOf_iff_le_normalizer (map_subtype_le _)).mp ?_
      change (comap M.subtype (map M.subtype Kpre)).Normal
      rwa [comap_map_eq_self_of_injective M.subtype_injective]
    rw [eq_bot_iff]
    intro g hg
    obtain ⟨m, rfl⟩ := hπsurj g
    have hmO : (m : S) ∈ O := hKleO ⟨m, hg, rfl⟩
    exact mem_bot.mpr ((QuotientGroup.eq_one_iff (N := OM) m).mpr (mem_subgroupOf.mpr hmO))
  -- Take a maximal normal nilpotent subgroup `F` of `G`
  let Fset : Set (Subgroup G) := {K | K.Normal ∧ Group.IsNilpotent K}
  obtain ⟨F, ⟨hFn, hFnil⟩, hFmax⟩ := Set.exists_max_image Fset (fun K => Nat.card K)
    (Set.toFinite _) ⟨⊥, inferInstance, inferInstance⟩
  have hFcent : centralizer (F : Set G) ≤ F :=
    centralizer_le_of_max_nilpotent hGsol F hFn hFnil fun K hKn hKnil => hFmax K ⟨hKn, hKnil⟩
  have hpF : ¬ p ∣ Nat.card F := not_dvd_of_no_normal_pgroup hp hGOp hFn hFnil
  -- Image `Pbar` of `P` in `G` is a nontrivial `p`-subgroup, hence does not centralize `F`
  let Pbar : Subgroup G := ((P : Subgroup S).subgroupOf M).map π
  have hPbarP : IsPGroup p Pbar :=
    (P.isPGroup'.comap_of_injective _ M.subtype_injective).map π
  have hPbarNe : Pbar ≠ ⊥ := by
    intro hbot
    apply hOltP.ne
    refine le_antisymm hOP fun x hxP => ?_
    have h1 : π ⟨x, hPM hxP⟩ ∈ Pbar := ⟨⟨x, hPM hxP⟩, mem_subgroupOf.mpr hxP, rfl⟩
    rw [hbot, mem_bot] at h1
    exact mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (N := OM) _).mp h1)
  have hPbarNC : ∃ x ∈ Pbar, ∃ y ∈ F, x * y ≠ y * x := by
    by_contra hall
    push Not at hall
    have hleC : Pbar ≤ centralizer (F : Set G) := fun x hx =>
      mem_centralizer_iff.mpr fun y hy => (hall x hx y hy).symm
    have hleF : Pbar ≤ F := hleC.trans hFcent
    have hpPbar : p ∣ Nat.card Pbar := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hPbarP
      rcases k with _ | k
      · rw [pow_zero] at hk
        exact absurd (eq_bot_of_card_eq _ hk) hPbarNe
      · exact hk ▸ dvd_pow_self p k.succ_ne_zero
    exact hpF (hpPbar.trans (card_dvd_of_le hleF))
  -- Find a prime `q ≠ p` and a normal `q`-subgroup `Qbar ≤ F` not centralized by `Pbar`
  obtain ⟨q, Qbar, hq, hqF, hQbarF, hQbarN, hQbarP, xbar, hxbar, ybar, hybar, hxybar⟩ :=
    exists_sylow_not_commute hFn hFnil hPbarNC
  have hqp : q ≠ p := fun h => hpF (h ▸ hqF)
  have : Fact q.Prime := ⟨hq⟩
  -- `G` has no normal subgroup of index `p` (from `H1`)
  have hGnoP : ∀ N : Subgroup G, N.Normal → N.index ≠ p := by
    intro N hNn hNi
    have hcomN : (N.comap π).Normal := hNn.comap π
    have hcomI : (N.comap π).index = p := by
      rw [Subgroup.index_comap_of_surjective N hπsurj, hNi]
    exact hnoP (N.comap π) hcomN hcomI
  -- By `H2`, `Qbar` must contain an elementary abelian subgroup `Bbar` of order `≥ q ^ 3`
  have hBbarEx : ∃ Bbar ≤ Qbar, (∀ a ∈ Bbar, ∀ b ∈ Bbar, a * b = b * a) ∧
      (∀ a ∈ Bbar, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card Bbar := by
    by_contra hno
    push Not at hno
    obtain ⟨N, hNn, hNi⟩ := h2 G hGsol hGodd p q Pbar Qbar hp hq hqp hQbarN hQbarP hPbarP
      hno ⟨xbar, hxbar, ybar, hybar, hxybar⟩
    exact hGnoP N hNn hNi
  obtain ⟨Bbar, hBbarQ, hBbarC, hBbarE, hBbarCard⟩ := hBbarEx
  -- Lift `Qbar` to `K = O ⊔ Q ≤ M` where `Q` is a Sylow `q`-subgroup of `K`
  let KM : Subgroup M := Qbar.comap π
  let K : Subgroup S := KM.map M.subtype
  have hKM : K ≤ M := map_subtype_le KM
  have hKn : M ≤ normalizer (K : Set S) := by
    refine (normal_subgroupOf_iff_le_normalizer hKM).mp ?_
    change (comap M.subtype (map M.subtype KM)).Normal
    rw [comap_map_eq_self_of_injective M.subtype_injective]
    exact hQbarN.comap π
  have hOK : O ≤ K := by
    intro x hxO
    refine ⟨⟨x, hOM hxO⟩, ?_, rfl⟩
    change π ⟨x, hOM hxO⟩ ∈ Qbar
    have hpi : π ⟨x, hOM hxO⟩ = 1 :=
      (QuotientGroup.eq_one_iff (N := OM) ⟨x, hOM hxO⟩).mpr (mem_subgroupOf.mpr hxO)
    rw [hpi]
    exact Qbar.one_mem
  have hKcard : Nat.card K = Nat.card Qbar * Nat.card O := by
    rw [card_map_of_injective M.subtype_injective]
    have h1 : OM ≤ KM := fun m hm => by
      change π m ∈ Qbar
      have hpi : π m = 1 := (QuotientGroup.eq_one_iff (N := OM) m).mpr hm
      rw [hpi]
      exact Qbar.one_mem
    have h2 : (OM.subgroupOf KM).index * Nat.card (OM.subgroupOf KM) = Nat.card KM :=
      (OM.subgroupOf KM).index_mul_card
    have h3 : Nat.card (OM.subgroupOf KM) = Nat.card O :=
      (Nat.card_congr (subgroupOfEquivOfLe h1).toEquiv).trans
        (Nat.card_congr (subgroupOfEquivOfLe hOM).toEquiv)
    have h4 : (OM.subgroupOf KM).index = Nat.card Qbar := by
      rw [Subgroup.index_eq_card]
      have hker : (π.comp KM.subtype).ker = OM.subgroupOf KM := by
        ext m
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, coe_subtype, mem_subgroupOf]
        exact QuotientGroup.eq_one_iff (N := OM) (m : M)
      have hrange : (π.comp KM.subtype).range = Qbar := by
        ext g
        constructor
        · rintro ⟨m, rfl⟩; exact m.2
        · intro hg
          obtain ⟨m, rfl⟩ := hπsurj g
          exact ⟨⟨m, hg⟩, rfl⟩
      have heq := (QuotientGroup.quotientKerEquivRange (π.comp KM.subtype)).toEquiv
      rw [hker, hrange] at heq
      exact Nat.card_congr heq
    rw [← h2, h3, h4]
  let QK : Sylow q K := default
  let Q : Subgroup S := (QK : Subgroup K).map K.subtype
  have hQK : Q ≤ K := map_subtype_le _
  have hQM : Q ≤ M := hQK.trans hKM
  have hQp : IsPGroup q Q := QK.isPGroup'.map _
  have hOcopQ : (Nat.card O).Coprime q := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hOp
    rw [hk]
    exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun h =>
      hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).symm
  have hQcard : Nat.card Q = Nat.card Qbar := by
    rw [card_map_of_injective K.subtype_injective]
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQbarP
    have hKcard' : Nat.card K = q ^ a * Nat.card O := by rw [hKcard, ha]
    have hQKcard := QK.card_eq_multiplicity
    rw [hKcard', Nat.factorization_mul (pow_ne_zero a hq.ne_zero) Nat.card_pos.ne',
      Finsupp.add_apply, Nat.factorization_pow_self hq,
      Nat.factorization_eq_zero_of_not_dvd (fun hd => hq.one_lt.ne' (Nat.dvd_one.mp
        (hOcopQ ▸ Nat.dvd_gcd hd dvd_rfl))), add_zero] at hQKcard
    rw [hQKcard, ha]
  -- `O ⊔ Q = K`
  have hOQeqK : O ⊔ Q = K := by
    have hle : O ⊔ Q ≤ K := sup_le hOK hQK
    have hdisj : O ⊓ Q = ⊥ := by
      have hcop : (Nat.card O).Coprime (Nat.card Q) := by
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQp
        rw [ha]
        exact hOcopQ.pow_right a
      exact (disjoint_of_coprime_natCard hcop).eq_bot
    have hcardSup : Nat.card (O ⊔ Q : Subgroup S) = Nat.card O * Nat.card Q := by
      rw [← Nat.card_prod]
      refine (Nat.card_congr (Equiv.ofBijective (fun z : O × Q =>
        (⟨z.1 * z.2, mul_mem (mem_sup_left z.1.2) (mem_sup_right z.2.2)⟩ : ↥(O ⊔ Q))) ⟨?_, ?_⟩)).symm
      · intro a b hab
        exact mul_injective_of_disjoint (disjoint_iff.mpr hdisj) (congrArg Subtype.val hab)
      · rintro ⟨z, hz⟩
        have h1 : z ∈ ((O : Set S) * (Q : Set S)) := by
          rw [← coe_mul_of_right_le_normalizer_left O Q (hQM.trans hOn)]
          exact hz
        obtain ⟨u, hu, v, hv, rfl⟩ := h1
        exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
    refine eq_of_le_of_card_ge hle ?_
    rw [hcardSup, hQcard, hKcard, mul_comm]
  -- `π` restricts to an isomorphism `Q ≃* Qbar`
  let φ : Q →* Qbar :=
    { toFun := fun z => ⟨π ⟨z.1, hQM z.2⟩, by
        have hzK : z.1 ∈ K := hQK z.2
        obtain ⟨m, hm, hmval⟩ := hzK
        have hmeq : (⟨z.1, hQM z.2⟩ : M) = m := Subtype.ext hmval.symm
        rw [hmeq]; exact hm⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun a b => Subtype.ext (by
        change π (⟨a.1, hQM a.2⟩ * ⟨b.1, hQM b.2⟩) = π ⟨a.1, hQM a.2⟩ * π ⟨b.1, hQM b.2⟩
        exact map_mul π _ _) }
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro z hz
    have h1 : π ⟨z.1, hQM z.2⟩ = 1 := congrArg Subtype.val hz
    have h2 : z.1 ∈ O := mem_subgroupOf.mp ((QuotientGroup.eq_one_iff (N := OM) ⟨z.1, hQM z.2⟩).mp h1)
    have hcop : (Nat.card O).Coprime (Nat.card Q) := by
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQp
      rw [ha]; exact hOcopQ.pow_right a
    have h3 : z.1 ∈ O ⊓ Q := ⟨h2, z.2⟩
    rw [(disjoint_of_coprime_natCard hcop).eq_bot, mem_bot] at h3
    exact Subtype.ext h3
  have hφbij : Function.Bijective φ := by
    let : Fintype Q := Fintype.ofFinite _
    let : Fintype Qbar := Fintype.ofFinite _
    exact (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφinj, by simpa [Nat.card_eq_fintype_card] using hQcard⟩
  let eQ : Q ≃* Qbar := MulEquiv.ofBijective φ hφbij
  -- Pull back `Bbar ≤ Qbar` to `B ≤ Q`
  let B : Subgroup S := ((Bbar.subgroupOf Qbar).comap eQ.toMonoidHom).map Q.subtype
  have hBQ : B ≤ Q := map_subtype_le _
  have hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 : eQ (a * b) = eQ (b * a) := by
      rw [map_mul, map_mul]
      exact Subtype.ext (hBbarC (eQ a).1 ha (eQ b).1 hb)
    exact congrArg Subtype.val (eQ.injective h1)
  have hBe : ∀ a ∈ B, a ^ q = 1 := by
    rintro _ ⟨a, ha, rfl⟩
    have h1 : eQ (a ^ q) = eQ 1 := by
      rw [map_pow, map_one]
      exact Subtype.ext (hBbarE (eQ a).1 ha)
    exact congrArg Subtype.val (eQ.injective h1)
  have hBcard : q ^ 3 ≤ Nat.card B := by
    have h1 : Nat.card B = Nat.card Bbar := by
      rw [card_map_of_injective Q.subtype_injective]
      have h3 : Nat.card ((Bbar.subgroupOf Qbar).comap eQ.toMonoidHom) =
          Nat.card (Bbar.subgroupOf Qbar) := by
        refine Nat.card_congr
          { toFun := fun z => ⟨eQ z.1, z.2⟩
            invFun := fun z => ⟨eQ.symm z.1, by simp [z.2]⟩
            left_inv := fun z => Subtype.ext (eQ.symm_apply_apply z.1)
            right_inv := fun z => Subtype.ext (eQ.apply_symm_apply z.1) }
      rw [h3]
      exact Nat.card_congr (subgroupOfEquivOfLe hBbarQ).toEquiv
    omega
  -- Find `R : Sylow q S` with `Q ≤ R` and `normalizer R ≤ M` using `huniq`
  obtain ⟨R, hQR⟩ := hQp.exists_le_sylow
  have hqS : q ∣ Nat.card S := by
    have hqB : q ∣ Nat.card B := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hQp.to_le hBQ)
      rcases k with _ | k
      · rw [hk, pow_zero] at hBcard
        exact absurd hBcard (not_le.mpr (Nat.one_lt_pow (by norm_num) hq.one_lt))
      · exact hk ▸ dvd_pow_self q k.succ_ne_zero
    exact hqB.trans (card_subgroup_dvd_card B)
  have hNRtop : normalizer (R : Set S) ≠ ⊤ := by
    intro htop
    have hRn : (R : Subgroup S).Normal := normalizer_eq_top_iff.mp htop
    rcases hRn.eq_bot_or_eq_top with hbot | htopR
    · have h1 := R.dvd_card_of_dvd_card hqS
      rw [hbot, card_bot] at h1
      exact hq.one_lt.ne' (Nat.dvd_one.mp h1)
    · obtain ⟨x0, -, hx0n⟩ := hx
      exact hx0n (R.isPGroup'.to_le (htopR ▸ le_top)).isNilpotent
  have hNR : normalizer (R : Set S) ≤ M := by
    obtain ⟨M', hM', hle⟩ := (eq_top_or_exists_le_coatom (normalizer (R : Set S))).resolve_left hNRtop
    obtain ⟨M0, -, hu⟩ := huniq q q B B hq hq hBc hBe hBcard hBc hBe
      ((Nat.pow_le_pow_right hq.pos (by norm_num)).trans hBcard)
      (fun a ha => mem_centralizer_iff.mpr fun b hb => hBc b hb a ha)
    have hMeq : M' = M := (hu M' ⟨hM', ((hBQ.trans hQR).trans le_normalizer).trans hle⟩).trans
      (hu M ⟨hM, hBQ.trans hQM⟩).symm
    exact hMeq ▸ hle
  -- Lift `xbar ∈ Pbar`, `ybar ∈ Qbar` with `xbar * ybar ≠ ybar * xbar` to `x ∈ P`, `y ∈ Q`
  have hncPQ : ∃ x ∈ (P : Subgroup S), ∃ y ∈ Q, x * y * x⁻¹ * y⁻¹ ∉ O := by
    obtain ⟨xm, hxmP, rfl⟩ := hxbar
    let yQ : Q := eQ.symm ⟨ybar, hybar⟩
    refine ⟨xm.1, mem_subgroupOf.mp hxmP, yQ.1, yQ.2, fun hmem => hxybar ?_⟩
    have hyQeq : π ⟨yQ.1, hQM yQ.2⟩ = ybar := by
      have := congrArg Subtype.val (eQ.apply_symm_apply ⟨ybar, hybar⟩)
      exact this
    have h1 : π (xm * ⟨yQ.1, hQM yQ.2⟩ * xm⁻¹ * (⟨yQ.1, hQM yQ.2⟩ : M)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff (N := OM) _).mpr (mem_subgroupOf.mpr hmem)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hyQeq] at h1
    calc π xm * ybar = (π xm * ybar * (π xm)⁻¹ * ybar⁻¹) * (ybar * π xm) := by group
      _ = 1 * (ybar * π xm) := by rw [h1]
      _ = ybar * π xm := one_mul _
  exact h3 S hodd hsol hloc hx huniq M O E Q B p q P R hM hp hq hqp hOM hOn hOp hEO hEc hEe
    hEcard hOltP hNP hCMO hD hnoP hQM hQp (hOQeqK ▸ hKn) hBQ hBc hBe hBcard hQR hNR hncPQ

end OMA.R_Green5_green_5_variants_kedlaya_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
