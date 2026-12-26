import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1
import Mathlib

/-!
Reduction of `Kourovka.1.74.kourovka_1_74.variants.tarski_monster.R1.H1.R1.H1.R1.H3`, after Klyachko,
Olshanskii and Osin, On topologizable and non-topologizable groups (arXiv:1210.7895), Lemma 4.7.
Credit: @bigdegenenergy

The construction is a list of specifications with one solution:
- `dc K A x y`: `y` is in the double coset of `x` for the cyclic subgroup of `A`, modulo `K`;
- `per K i A`: `A` is a period of rank `i` over the group with kernel `K` (it has length `i`, it is
  not conjugate to a power of a shorter word, and it has the least code in its class);
- `sec K i`: the relators `a A^n T A^(n+2) ... T A^(n+2h-2)` of the second type of rank `i`, where
  `T` is the shortest word of its double coset (least code for ties) and `|T| ≤ d |A|`;
- `rel J i`: the kernel of `F₂ → G(i, J)`; the supremum over `i` is the kernel of `F₂ → G(∞, J)`.

- `H1`: a word of length at most `h (d + n + 2 h) (i + 1)` that is trivial in `G(∞, J)`, where
  `J` has no rank above `i`, is trivial in `G(i, J)` (relators `A ^ p` of rank above `i` are too
  long; Olshanskii, Lemma 23.16).
- `H2`: independence, a relator of the second type of rank `i + 1` is not trivial in `G(i, J)`
  (Olshanskii, Corollary 25.1).
- `H3`: there are periods of arbitrarily large rank (source: Lemma 4.4).
- `main` proves the rest: `G(∞, J)` is infinite, the first generator is not in the cyclic subgroup
  of a period of large rank, there is an admissible word `T`, and the relator is short.
-/

namespace OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1

open Filter FreeGroup OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1

/-- Length bound for diagrams without relators of the second type of rank above `i`. -/
def H1 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
      ∀ (J : Finset ℕ) (i : ℕ), (∀ j ∈ J, j ≤ i) → ∀ x : FreeGroup (Fin 2),
        x.norm ≤ h * (d + n + 2 * h) * (i + 1) →
        x ∈ (⨆ k, rel (J : Set ℕ) k) → x ∈ rel (J : Set ℕ) i

/-- Independence of the relators of the second type. -/
def H2 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
      ∀ (J : Finset ℕ) (i : ℕ), ∀ w ∈ sec (rel (J : Set ℕ) i) (i + 1), w ∉ rel (J : Set ℕ) i

/-- Periods of arbitrarily large rank. -/
def H3 : Prop :=
  ∀ᶠ h in atTop, ∀ᶠ d in atTop, ∀ᶠ n in atTop, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ (dc : Subgroup (FreeGroup (Fin 2)) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → FreeGroup (Fin 2) → Prop)
      (per : Subgroup (FreeGroup (Fin 2)) → ℕ → FreeGroup (Fin 2) → Prop)
      (sec : Subgroup (FreeGroup (Fin 2)) → ℕ → Set (FreeGroup (Fin 2)))
      (rel : Set ℕ → ℕ → Subgroup (FreeGroup (Fin 2))),
      (∀ K A x y, dc K A x y ↔ ∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) →
      (∀ K i A, per K i A ↔ A.norm = i ∧
        (∀ B, B.norm < i → ∀ k : ℤ, ¬ ∃ g, g * A * g⁻¹ * (B ^ k)⁻¹ ∈ K) ∧
        ∀ B, B.norm = i →
          ((∃ g, g * A * g⁻¹ * B⁻¹ ∈ K) ∨ ∃ g, g * A * g⁻¹ * B⁻¹⁻¹ ∈ K) →
          Encodable.encode A.toWord ≤ Encodable.encode B.toWord) →
      (∀ K i, sec K i = {w | ∃ A T, per K i A ∧
        (T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S, dc K A T S → T.norm < S.norm ∨
          (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord)) ∧
        (((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 0 ∈ K) ∧ ¬ dc K A (of 0) T ∧ w = of 0 * A ^ n *
            ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod) ∨
          ((¬ ∃ k : ℤ, (A ^ k)⁻¹ * of 1 ∈ K) ∧ ¬ dc K A (of 0) (of 1) ∧ ¬ dc K A (of 1) T ∧
            w = of 1 * A ^ (n + 1) *
              ((List.range (h - 1)).map (fun k => T * A ^ (n + 1 + 2 * (k + 1)))).prod))}) →
      (∀ J, rel J 0 = ⊥) →
      (∀ J i, rel J (i + 1) = Subgroup.normalClosure ((rel J i : Set (FreeGroup (Fin 2))) ∪
        {w | ∃ A, per (rel J i) (i + 1) A ∧ w = A ^ p} ∪
        {w | i + 1 ∈ J ∧ w ∈ sec (rel J i) (i + 1)})) →
      ∀ (J : Finset ℕ) (r : ℕ), ∃ i : ℕ, r ≤ i ∧
        ∃ A : FreeGroup (Fin 2), per (rel (J : Set ℕ) i) (i + 1) A

lemma inDC_iff (K : Subgroup (FreeGroup (Fin 2))) [K.Normal] (A x y : FreeGroup (Fin 2)) :
    (∃ k l : ℤ, (A ^ k * x * A ^ l)⁻¹ * y ∈ K) ↔ ∃ k l : ℤ, (y : FreeGroup (Fin 2) ⧸ K) =
      (A : FreeGroup (Fin 2) ⧸ K) ^ k * (x : FreeGroup (Fin 2) ⧸ K) *
        (A : FreeGroup (Fin 2) ⧸ K) ^ l := by
  refine exists_congr fun k => exists_congr fun l => ?_
  rw [← QuotientGroup.eq]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow]
  exact eq_comm

lemma norm_pow_le (A : FreeGroup (Fin 2)) (m : ℕ) : (A ^ m).norm ≤ m * A.norm := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (FreeGroup.norm_mul_le _ _).trans (by omega)

lemma norm_block_le {h d m : ℕ} (hh : 1 ≤ h) {A T : FreeGroup (Fin 2)} (c : Fin 2)
    (hA : 1 ≤ A.norm) (hT : T.norm ≤ d * A.norm) :
    (FreeGroup.of c * A ^ m *
      ((List.range (h - 1)).map (fun k => T * A ^ (m + 2 * (k + 1)))).prod).norm ≤ h * (d + m + 2 * h) * A.norm := by
  have h1 : ∀ q : ℕ, q ≤ h - 1 →
      (((List.range q).map (fun k => T * A ^ (m + 2 * (k + 1)))).prod).norm
        ≤ q * ((d + m + 2 * h) * A.norm) := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      rw [List.range_succ, List.map_append, List.prod_append]
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      have h2 := ih (by omega)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h3 := FreeGroup.norm_mul_le T (A ^ (m + 2 * (q + 1)))
      have h4 := norm_pow_le A (m + 2 * (q + 1))
      have h5 : (m + 2 * (q + 1)) * A.norm ≤ (m + 2 * h) * A.norm :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
  have h2 := h1 (h - 1) le_rfl
  have h3 := norm_pow_le A m
  have h4 : (FreeGroup.of c * A ^ m).norm ≤ 1 + (A ^ m).norm := by
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [FreeGroup.norm_of]
  have h5 := FreeGroup.norm_mul_le (FreeGroup.of c * A ^ m)
    ((List.range (h - 1)).map (fun k => T * A ^ (m + 2 * (k + 1)))).prod
  obtain ⟨q, rfl⟩ : ∃ q, h = q + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h2 h5
  simp only [Nat.add_sub_cancel]
  nlinarith

lemma zpow_eq_fin {G : Type} [Group G] {p : ℕ} (hp : 0 < p) {a : G} (ha : a ^ p = 1) (k : ℤ) :
    ∃ m : Fin p, a ^ k = a ^ (m : ℕ) := by
  have h0 : (0 : ℤ) < p := by exact_mod_cast hp
  have h1 := Int.emod_nonneg k h0.ne'
  have h2 := Int.emod_lt_of_pos k h0
  refine ⟨⟨(k % p).toNat, by omega⟩, ?_⟩
  have h3 : a ^ k = a ^ (k % (p : ℤ)) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k p, zpow_add, zpow_mul, zpow_natCast a p, ha, one_zpow,
      mul_one]
  rw [h3, ← zpow_natCast]
  congr 1
  simp only
  omega

theorem main : H1 → H2 → H3 →
    OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1.H3 := by
  classical
  intro h1 h2 h3
  unfold OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1.H3
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with h h1 h2 h3 hh
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with d h1 h2 h3 hd
  filter_upwards [h1, h2, h3] with n h1 h2 h3
  filter_upwards [h1, h2, h3] with p h1 h2 h3
  intro hp dc per sec rel hD hP hS h0 hR J r
  replace h1 := h1 hp dc per sec rel hD hP hS h0 hR J
  replace h2 := h2 hp dc per sec rel hD hP hS h0 hR J
  replace h3 := h3 hp dc per sec rel hD hP hS h0 hR J
  have hN : ((⨆ k, rel (J : Set ℕ) k)).Normal := lim_normal h0 hR _
  let N : Subgroup (FreeGroup (Fin 2)) := (⨆ k, rel (J : Set ℕ) k)
  let G := FreeGroup (Fin 2) ⧸ N
  have hexp : ∀ x : FreeGroup (Fin 2), (x : G) ^ p = 1 := by
    intro x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact pow_mem_lim hP h0 hR _ x
  have hJs : ∀ i, J.sup id ≤ i → ∀ j ∈ J, j ≤ i := fun i hi j hj =>
    (Finset.le_sup (f := id) hj).trans hi
  have hc : 2 ≤ h * (d + n + 2 * h) := by nlinarith
  -- a period of large rank is not a short power in the limit
  have hshort : ∀ i, J.sup id ≤ i → ∀ A, per (rel (J : Set ℕ) i) (i + 1) A →
      ∀ B : FreeGroup (Fin 2), ∀ k : ℕ, B.norm ≤ i → (B ^ k).norm ≤ i + 1 →
        (A : G) ≠ (B : G) ^ k := by
    intro i hi A hA B k hB hBk hAB
    rw [hP] at hA
    have h4 : A * (B ^ k)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_pow, mul_inv_eq_one]
      exact hAB
    have h5 : (A * (B ^ k)⁻¹).norm ≤ h * (d + n + 2 * h) * (i + 1) := by
      refine (FreeGroup.norm_mul_le _ _).trans ?_
      rw [FreeGroup.norm_inv_eq, hA.1]
      nlinarith
    have h6 := h1 i (hJs i hi) _ h5 h4
    exact hA.2.1 B (by omega) k ⟨1, by simpa using h6⟩
  -- the limit is infinite
  have hinf : Infinite G := by
    by_contra hfin
    have : Finite G := not_infinite_iff_finite.mp hfin
    letI : Fintype G := Fintype.ofFinite G
    let M : ℕ := Finset.univ.sup (fun g : G => (Quotient.out g).norm)
    obtain ⟨i, hi, A, hA⟩ := h3 (max (J.sup id) M)
    have hM : (Quotient.out (A : G)).norm ≤ M :=
      Finset.le_sup (f := fun g : G => (Quotient.out g).norm) (Finset.mem_univ (A : G))
    refine hshort i (by omega) A hA (Quotient.out (A : G)) 1 (by omega)
      (by rw [pow_one]; omega) ?_
    rw [pow_one]
    exact (QuotientGroup.out_eq' _).symm
  -- the first generator is nontrivial in the limit
  have ha1 : ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) ≠ 1 := by
    intro h0
    have htop : ∀ g : G, g ∈ Subgroup.zpowers ((FreeGroup.of 1 : FreeGroup (Fin 2)) : G) := by
      intro g
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
      have h4 : (⊤ : Subgroup (FreeGroup (Fin 2))) ≤ (Subgroup.zpowers
          ((FreeGroup.of 1 : FreeGroup (Fin 2)) : G)).comap (QuotientGroup.mk' N) := by
        rw [← FreeGroup.closure_range_of (Fin 2), Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · refine Subgroup.mem_comap.mpr ?_
          have h5 : QuotientGroup.mk' N (FreeGroup.of 0) = 1 := h0
          exact h5 ▸ one_mem _
        · exact Subgroup.mem_zpowers _
      exact h4 (Subgroup.mem_top x)
    have hfin : Finite G := by
      refine Finite.of_surjective
        (fun m : Fin p => ((FreeGroup.of 1 : FreeGroup (Fin 2)) : G) ^ (m : ℕ)) ?_
      intro g
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (htop g)
      obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp (FreeGroup.of 1)) k
      exact ⟨m, by rw [← hk, hm]⟩
    exact not_finite G
  -- a finite set of elements that no pair of double cosets covers
  obtain ⟨E, hE⟩ := Infinite.exists_subset_card_eq G (2 * (p * p) + 1)
  let M : ℕ := E.sup (fun g : G => (Quotient.out g).norm)
  obtain ⟨i, hi, A, hA⟩ := h3 (max (max r (J.sup id)) (max M p))
  have hir : r ≤ i := by omega
  have hAn : A.norm = i + 1 := ((hP _ _ _).mp hA).1
  have hiJ : J.sup id ≤ i := by omega
  have hiM : M ≤ i := by omega
  have hip : p ≤ i := by omega
  have hK : (rel (J : Set ℕ) i).Normal := rel_normal h0 hR _ _
  have hKN : rel (J : Set ℕ) i ≤ N := le_iSup (rel (J : Set ℕ)) i
  let D : Finset G := Finset.univ.image (fun q : Bool × Fin p × Fin p =>
    (A : G) ^ (q.2.1 : ℕ) * (if q.1 then ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) else 1) *
      (A : G) ^ (q.2.2 : ℕ))
  have hDc : D.card ≤ 2 * (p * p) := by
    refine Finset.card_image_le.trans ?_
    simp [Fintype.card_prod]
  obtain ⟨g, hgE, hgD⟩ : ∃ g ∈ E, g ∉ D := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card (fun g hg => hall g hg : E ⊆ D)
    omega
  have hD1 : ∀ k l : ℤ, g ≠ (A : G) ^ k * (A : G) ^ l := by
    rintro k l rfl
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp A) k
    obtain ⟨m', hm'⟩ := zpow_eq_fin hp.pos (hexp A) l
    exact hgD (Finset.mem_image.mpr ⟨(false, m, m'), Finset.mem_univ _, by simp [hm, hm']⟩)
  have hD2 : ∀ k l : ℤ, g ≠ (A : G) ^ k * ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) *
      (A : G) ^ l := by
    rintro k l rfl
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp A) k
    obtain ⟨m', hm'⟩ := zpow_eq_fin hp.pos (hexp A) l
    exact hgD (Finset.mem_image.mpr ⟨(true, m, m'), Finset.mem_univ _, by simp [hm, hm']⟩)
  -- the double coset relation passes to the limit
  have hpass : ∀ x y : FreeGroup (Fin 2), dc (rel (J : Set ℕ) i) A x y →
      ∃ k l : ℤ, (y : G) = (A : G) ^ k * (x : G) * (A : G) ^ l := by
    intro x y hxy
    obtain ⟨k, l, hkl⟩ := (hD _ _ _ _).mp hxy
    exact (inDC_iff N A x y).mp ⟨k, l, hKN hkl⟩
  let T₀ : FreeGroup (Fin 2) := Quotient.out g
  have hT₀g : (T₀ : G) = g := QuotientGroup.out_eq' g
  have hT₀ : T₀.norm ≤ i :=
    (Finset.le_sup (f := fun g : G => (Quotient.out g).norm) hgE).trans hiM
  let f : FreeGroup (Fin 2) → ℕ ×ₗ ℕ := fun x => toLex (x.norm, Encodable.encode x.toWord)
  obtain ⟨T, hT, hTmin⟩ := (InvImage.wf f wellFounded_lt).has_min
    {x | dc (rel (J : Set ℕ) i) A T₀ x} ⟨T₀, (hD _ _ _ _).mpr ⟨0, 0, by simp⟩⟩
  have hTmin' : ∀ S : FreeGroup (Fin 2), dc (rel (J : Set ℕ) i) A T₀ S →
      T.norm < S.norm ∨ (T.norm = S.norm ∧ Encodable.encode T.toWord ≤ Encodable.encode S.toWord) := by
    intro S hS
    have h4 := hTmin S hS
    simp only [InvImage, f, Prod.Lex.toLex_lt_toLex] at h4
    omega
  obtain ⟨k₀, l₀, hT₀T⟩ := hpass _ _ hT
  rw [hT₀g] at hT₀T
  have hgT : g = (A : G) ^ (-k₀) * (T : G) * (A : G) ^ (-l₀) := by
    rw [hT₀T]
    group
  have hY : T ≠ 1 ∧ T.norm ≤ d * A.norm ∧ ∀ S : FreeGroup (Fin 2),
      dc (rel (J : Set ℕ) i) A T S → T.norm < S.norm ∨ (T.norm = S.norm ∧
        Encodable.encode T.toWord ≤ Encodable.encode S.toWord) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hT1
      apply hD1 (-k₀) (-l₀)
      rw [hgT, hT1]
      simp
    · have h4 := hTmin' T₀ ((hD _ _ _ _).mpr ⟨0, 0, by simp⟩)
      rw [hAn]
      have h5 : 1 * (i + 1) ≤ d * (i + 1) := Nat.mul_le_mul_right _ hd
      omega
    · intro S hS
      apply hTmin'
      obtain ⟨k, l, hkl⟩ := ((hD _ _ _ _).trans (inDC_iff _ _ _ _)).mp hT
      obtain ⟨k', l', hkl'⟩ := ((hD _ _ _ _).trans (inDC_iff _ _ _ _)).mp hS
      rw [hD, inDC_iff]
      refine ⟨k' + k, l + l', ?_⟩
      rw [hkl', hkl, zpow_add, zpow_add]
      group
  have hcyc : ¬ ∃ k : ℤ, (A ^ k)⁻¹ * FreeGroup.of 0 ∈ rel (J : Set ℕ) i := by
    rintro ⟨k, hk⟩
    have h4 : ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) = (A : G) ^ k := by
      have := QuotientGroup.eq.mpr (hKN hk)
      rw [← this, QuotientGroup.mk_zpow]
    have hndvd : ¬ (p : ℤ) ∣ k := by
      rintro ⟨q, rfl⟩
      apply ha1
      rw [h4, zpow_mul, zpow_natCast, hexp, one_zpow]
    have hcop : IsCoprime (p : ℤ) k := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
    obtain ⟨s, t, hst⟩ := hcop
    have h5 : (A : G) = ((FreeGroup.of 0 : FreeGroup (Fin 2)) : G) ^ t := by
      calc (A : G) = (A : G) ^ (s * p + t * k) := by rw [hst, zpow_one]
        _ = ((A : G) ^ (p : ℤ)) ^ s * ((A : G) ^ k) ^ t := by
          rw [zpow_add, mul_comm s, mul_comm t, zpow_mul, zpow_mul]
        _ = _ := by rw [zpow_natCast, hexp, one_zpow, one_mul, h4]
    obtain ⟨m, hm⟩ := zpow_eq_fin hp.pos (hexp (FreeGroup.of 0)) t
    refine hshort i hiJ A hA (FreeGroup.of 0) m ?_ ?_ (h5.trans hm)
    · rw [FreeGroup.norm_of]
      have := hp.two_le
      omega
    · refine (norm_pow_le _ _).trans ?_
      rw [FreeGroup.norm_of]
      have := m.2
      omega
  have hdc : ¬ dc (rel (J : Set ℕ) i) A (FreeGroup.of 0) T := by
    intro h4
    obtain ⟨k, l, hkl⟩ := hpass _ _ h4
    apply hD2 (-k₀ + k) (l + -l₀)
    rw [hgT, hkl, zpow_add, zpow_add]
    group
  have hw : FreeGroup.of 0 * A ^ n *
      ((List.range (h - 1)).map (fun k => T * A ^ (n + 2 * (k + 1)))).prod ∈
        sec (rel (J : Set ℕ) i) (i + 1) := by
    rw [hS]
    exact ⟨A, T, hA, hY, Or.inl ⟨hcyc, hdc, rfl⟩⟩
  refine ⟨i + 1, by omega, fun heq => ?_⟩
  refine h2 i _ hw (h1 i (hJs i hiJ) _ ?_ ?_)
  · have h4 := norm_block_le (m := n) hh 0 (by rw [hAn]; omega) hY.2.1
    rwa [hAn] at h4
  · rw [← heq]
    refine le_iSup (rel (insert (i + 1) (J : Set ℕ))) (i + 1) ?_
    have h4 : rel (insert (i + 1) (J : Set ℕ)) i = rel (J : Set ℕ) i := by
      refine rel_congr h0 hR (r := i) (fun j hj => ?_) i le_rfl
      simp only [Set.mem_insert_iff]
      constructor
      · rintro (h5 | h5)
        · omega
        · exact h5
      · exact Or.inr
    rw [hR, h4]
    exact Subgroup.subset_normalClosure (Or.inr ⟨Set.mem_insert _ _, hw⟩)

end OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H3_R1
