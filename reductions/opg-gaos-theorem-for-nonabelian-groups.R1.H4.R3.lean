import OMAReductions.R_opg_gaos_theorem_for_nonabelian_groups_R1

/-!
Reduction `opg-gaos-theorem-for-nonabelian-groups.R1.H4.R3` of DeVos's / Zhuang-Gao's conjecture
for finite nonabelian groups.

We prove unconditionally for every finite group `G`:
1. The nonabelian Scherk / Kemperman unique-product inequality: if `1 ∈ A ∩ B` and `1` has a
   unique representation in `A * B`, then `|A| + |B| ≤ |A * B| + 1`.
2. Nonabelian multiplicity growth: if a subset `X` has no nonempty product-one word of length
   at most `ρ` and every element has multiplicity at most `ρ` in `X`, then `|X| < |G|`.
3. Element-order multiplicity bound: if `X` has no nonempty product-one word of length at most
   `ρ`, then every `g : G` with `orderOf g ≤ ρ` has multiplicity strictly less than `orderOf g`
   in `X`.
4. Sequence-central translation, maximal full-interval absorption, DeVos's nonabelian key lemma,
   and the exponent discharge: whenever a sequence-central element occurs, every case with
   `|U| ≥ |G|`, `|U| + 1 ≥ s G`, `|U| + 1 ≥ max_g orderOf g`, or globally modal central element
   is completely discharged.
5. Even-full block discharge: whenever `|G|` is even and a no-central sequence admits an
   even-full subset of size at least `|G|`, it is completely discharged.

This reduces `H4` to three strictly sharper, sound hypotheses `H1`, `H2`, `H3` (each implied by
the full conjecture).
-/

namespace OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1_H4_R3

open OMA.S_opg_gaos_theorem_for_nonabelian_groups
open Finset
open scoped Pointwise Classical

/-- A product-one list of distinct indices gives `HasProdOneSubseq`. -/
private lemma hasProdOneSubseq_of_word {G : Type*} [Group G] {m k : ℕ}
    (a : Fin m → G) (w : List (Fin m)) (hw : w.Nodup) (hlen : w.length = k)
    (hprod : (w.map a).prod = 1) : HasProdOneSubseq a k := by
  subst hlen
  refine ⟨w.get, fun _ _ h => hw.get_inj_iff.mp h, ?_⟩
  change (List.ofFn (a ∘ w.get)).prod = 1
  rw [← List.map_ofFn, List.ofFn_get, hprod]

/-- Concatenating two disjoint product-one words yields a product-one word of the combined length. -/
private lemma join_words {G : Type*} [Group G] {m k₁ k₂ : ℕ} {a : Fin m → G}
    {U V : Finset (Fin m)} (hdisj : Disjoint U V)
    (h₁ : ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ U) ∧ w.length = k₁ ∧ (w.map a).prod = 1)
    (h₂ : ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ V) ∧ w.length = k₂ ∧ (w.map a).prod = 1) :
    ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ U ∪ V) ∧
      w.length = k₁ + k₂ ∧ (w.map a).prod = 1 := by
  obtain ⟨w₁, hw₁, hU₁, hl₁, hp₁⟩ := h₁
  obtain ⟨w₂, hw₂, hV₂, hl₂, hp₂⟩ := h₂
  refine ⟨w₁ ++ w₂, List.nodup_append.mpr ⟨hw₁, hw₂, fun x hx₁ y hy₂ hxy => ?_⟩, ?_, ?_, ?_⟩
  · subst hxy
    exact Finset.disjoint_left.mp hdisj (hU₁ x hx₁) (hV₂ x hy₂)
  · intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact mem_union_left _ (hU₁ i hi)
    · exact mem_union_right _ (hV₂ i hi)
  · rw [List.length_append, hl₁, hl₂]
  · rw [List.map_append, List.prod_append, hp₁, hp₂, mul_one]

/-- Every finite group has `1 ≤ s G` and a nonempty Davenport admissible set. -/
private lemma s_set_nonempty (G : Type*) [Group G] [Fintype G] :
    {r : ℕ | ∀ b : Fin r → G, ∃ k, 0 < k ∧ HasProdOneSubseq b k}.Nonempty := by
  let n := Fintype.card G
  refine ⟨n * n + 1, fun b => ?_⟩
  obtain ⟨x, hx⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card b (n := n)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hx.le
  refine ⟨n, Fintype.card_pos, T.orderEmbOfFin ht, (T.orderEmbOfFin ht).injective, ?_⟩
  have hv (i : Fin n) : b (T.orderEmbOfFin ht i) = x :=
    (mem_filter.mp (hT (T.orderEmbOfFin_mem ht i))).2
  simp only [hv, List.ofFn_const, List.prod_replicate]
  exact pow_card_eq_one

private lemma one_le_s (G : Type*) [Group G] [Fintype G] : 1 ≤ s G := by
  have hmem : ∀ b : Fin (s G) → G, ∃ k, 0 < k ∧ HasProdOneSubseq b k :=
    Nat.sInf_mem (s_set_nonempty G)
  by_contra hlt
  have h0 : s G = 0 := by omega
  obtain ⟨k, hk, j, _, _⟩ := hmem (fun i => False.elim (by have := i.isLt; omega))
  have := (j ⟨0, hk⟩).isLt
  omega

/-- Davenport property on a subset `X` of indices. -/
private lemma davenport_word {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (a : Fin m → G) (X : Finset (Fin m)) (hX : s G ≤ X.card) :
    ∃ k, 0 < k ∧ k ≤ s G ∧ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
      w.length = k ∧ (w.map a).prod = 1 := by
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq hX
  let e := T.orderEmbOfFin ht
  have hd : ∀ b : Fin (s G) → G, ∃ k, 0 < k ∧ HasProdOneSubseq b k :=
    Nat.sInf_mem (s_set_nonempty G)
  obtain ⟨k, hk, j, hj, hp⟩ := hd (fun i => a (e i))
  refine ⟨k, hk, by simpa using Fintype.card_le_of_injective j hj,
    List.ofFn (e ∘ j), List.nodup_ofFn.mpr (e.injective.comp hj), ?_, List.length_ofFn, ?_⟩
  · intro i hi
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hi
    exact hT (T.orderEmbOfFin_mem ht _)
  · rw [List.map_ofFn]
    exact hp

/-- Nonabelian Scherk / Kemperman unique-product inequality via the nonabelian `e`-transform. -/
private lemma unique_prod {G : Type*} [Group G] [Fintype G]
    (A B : Finset G) (hA : (1 : G) ∈ A) (hB : (1 : G) ∈ B)
    (huniq : ∀ x ∈ A, ∀ y ∈ B, x * y = 1 → x = 1) :
    A.card + B.card ≤ (A * B).card + 1 := by
  let N := Fintype.card G
  suffices ∀ M : ℕ, ∀ A B : Finset G,
      (2 * N - (A.card + B.card)) * (N + 1) + A.card = M →
      (1 : G) ∈ A → (1 : G) ∈ B →
      (∀ x ∈ A, ∀ y ∈ B, x * y = 1 → x = 1) →
      A.card + B.card ≤ (A * B).card + 1 from
    this _ A B rfl hA hB huniq
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro A B hM hA hB huniq
    by_cases hinter : ∀ e ∈ A ∩ B, e = 1
    · have hsub : A ∪ B ⊆ A * B := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_mul.mpr ⟨x, hx, 1, hB, mul_one x⟩
        · exact mem_mul.mpr ⟨1, hA, x, hx, one_mul x⟩
      have hsmall : A ∩ B ⊆ {1} := fun x hx => mem_singleton.mpr (hinter x hx)
      have h1 := card_le_card hsmall
      rw [card_singleton] at h1
      have h2 := card_le_card hsub
      have h3 := card_union_add_card_inter A B
      omega
    push Not at hinter
    obtain ⟨e, he, he1⟩ := hinter
    obtain ⟨heA, heB⟩ := mem_inter.mp he
    have heinvA : e⁻¹ ∉ A := fun h => he1 (inv_eq_one.mp (huniq e⁻¹ h e heB (inv_mul_cancel e)))
    have heinvB : e⁻¹ ∉ B := fun h => he1 (huniq e heA e⁻¹ h (mul_inv_cancel e))
    let C := A.filter (fun x => x * e ∈ A)
    let D := B.filter (fun y => e * y ∈ B)
    let P := A ∪ A.image (· * e)
    let Q := B ∪ B.image (e * ·)
    have h1C : (1 : G) ∈ C := mem_filter.mpr ⟨hA, by simpa using heA⟩
    have h1D : (1 : G) ∈ D := mem_filter.mpr ⟨hB, by simpa using heB⟩
    have h1P : (1 : G) ∈ P := mem_union_left _ hA
    have h1Q : (1 : G) ∈ Q := mem_union_left _ hB
    have hClt : C.card < A.card := by
      refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
      have hpow : ∀ n : ℕ, e ^ n ∈ A := by
        intro n
        induction n with
        | zero => simpa using hA
        | succ n ihn =>
          rw [pow_succ]
          exact (mem_filter.mp (hsub ihn)).2
      have hpos : 0 < orderOf e := orderOf_pos e
      have hlast : e ^ (orderOf e - 1) ∈ A := hpow (orderOf e - 1)
      have hmul1 : e ^ (orderOf e - 1) * e = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      have h1eq := huniq _ hlast e heB hmul1
      rw [h1eq, one_mul] at hmul1
      exact he1 hmul1
    have hPC : P.card + C.card = A.card + A.card := by
      have himg : (A.image (· * e)).card = A.card :=
        card_image_of_injective A (mul_left_injective e)
      have hint : A ∩ A.image (· * e) = C.image (· * e) := by
        ext y
        simp only [mem_inter, mem_image, C, mem_filter]
        constructor
        · rintro ⟨hyA, x, hxA, rfl⟩
          exact ⟨x, ⟨hxA, hyA⟩, rfl⟩
        · rintro ⟨x, ⟨hxA, hxeA⟩, rfl⟩
          exact ⟨hxeA, x, hxA, rfl⟩
      have hci : (A ∩ A.image (· * e)).card = C.card := by
        rw [hint, card_image_of_injective C (mul_left_injective e)]
      have hu := card_union_add_card_inter A (A.image (· * e))
      dsimp only [P]
      omega
    have hQD : Q.card + D.card = B.card + B.card := by
      have himg : (B.image (e * ·)).card = B.card :=
        card_image_of_injective B (mul_right_injective e)
      have hint : B ∩ B.image (e * ·) = D.image (e * ·) := by
        ext y
        simp only [mem_inter, mem_image, D, mem_filter]
        constructor
        · rintro ⟨hyB, x, hxB, rfl⟩
          exact ⟨x, ⟨hxB, hyB⟩, rfl⟩
        · rintro ⟨x, ⟨hxB, hexB⟩, rfl⟩
          exact ⟨hexB, x, hxB, rfl⟩
      have hdi : (B ∩ B.image (e * ·)).card = D.card := by
        rw [hint, card_image_of_injective D (mul_right_injective e)]
      have hu := card_union_add_card_inter B (B.image (e * ·))
      dsimp only [Q]
      omega
    have hCQsub : C * Q ⊆ A * B := by
      intro z hz
      obtain ⟨x, hxC, y, hyQ, rfl⟩ := mem_mul.mp hz
      obtain ⟨hxA, hxeA⟩ := mem_filter.mp hxC
      rcases mem_union.mp hyQ with hyB | hyImg
      · exact mem_mul.mpr ⟨x, hxA, y, hyB, rfl⟩
      · obtain ⟨b, hbB, rfl⟩ := mem_image.mp hyImg
        exact mem_mul.mpr ⟨x * e, hxeA, b, hbB, mul_assoc x e b⟩
    have hPDsub : P * D ⊆ A * B := by
      intro z hz
      obtain ⟨x, hxP, y, hyD, rfl⟩ := mem_mul.mp hz
      obtain ⟨hyB, heyB⟩ := mem_filter.mp hyD
      rcases mem_union.mp hxP with hxA | hxImg
      · exact mem_mul.mpr ⟨x, hxA, y, hyB, rfl⟩
      · obtain ⟨a, haA, rfl⟩ := mem_image.mp hxImg
        exact mem_mul.mpr ⟨a, haA, e * y, heyB, (mul_assoc a e y).symm⟩
    have hCQuniq : ∀ x ∈ C, ∀ y ∈ Q, x * y = 1 → x = 1 := by
      intro x hxC y hyQ hxy
      obtain ⟨hxA, hxeA⟩ := mem_filter.mp hxC
      rcases mem_union.mp hyQ with hyB | hyImg
      · exact huniq x hxA y hyB hxy
      · obtain ⟨b, hbB, rfl⟩ := mem_image.mp hyImg
        have hxe1 : x * e = 1 := huniq (x * e) hxeA b hbB (by rw [mul_assoc]; exact hxy)
        have : x = e⁻¹ := eq_inv_of_mul_eq_one_left hxe1
        exact absurd (this ▸ hxA) heinvA
    have hPDuniq : ∀ x ∈ P, ∀ y ∈ D, x * y = 1 → x = 1 := by
      intro x hxP y hyD hxy
      obtain ⟨hyB, heyB⟩ := mem_filter.mp hyD
      rcases mem_union.mp hxP with hxA | hxImg
      · exact huniq x hxA y hyB hxy
      · obtain ⟨a, haA, rfl⟩ := mem_image.mp hxImg
        have ha1 : a = 1 := huniq a haA (e * y) heyB (by rw [← mul_assoc]; exact hxy)
        have hey1 : e * y = 1 := by rw [ha1, one_mul] at hxy; exact hxy
        have : y = e⁻¹ := eq_inv_of_mul_eq_one_right hey1
        exact absurd (this ▸ hyB) heinvB
    have hAle : A.card ≤ N := card_le_univ A
    have hBle : B.card ≤ N := card_le_univ B
    have hCle : C.card ≤ N := card_le_univ C
    have hDle : D.card ≤ N := card_le_univ D
    have hPle : P.card ≤ N := card_le_univ P
    have hQle : Q.card ≤ N := card_le_univ Q
    by_cases hgt : A.card + B.card < P.card + D.card
    · have hMlt : (2 * N - (P.card + D.card)) * (N + 1) + P.card < M := by
        rw [← hM]
        have h1 : 2 * N - (P.card + D.card) + 1 ≤ 2 * N - (A.card + B.card) := by omega
        have h2 : (2 * N - (P.card + D.card) + 1) * (N + 1) ≤ (2 * N - (A.card + B.card)) * (N + 1) :=
          Nat.mul_le_mul_right (N + 1) h1
        rw [Nat.add_mul, one_mul] at h2
        omega
      have hres := ih _ hMlt P D rfl h1P h1D hPDuniq
      have hsubc := card_le_card hPDsub
      omega
    · have hCQge : A.card + B.card ≤ C.card + Q.card := by omega
      have hMlt : (2 * N - (C.card + Q.card)) * (N + 1) + C.card < M := by
        rw [← hM]
        by_cases heq : A.card + B.card = C.card + Q.card
        · rw [heq]; omega
        · have h1 : 2 * N - (C.card + Q.card) + 1 ≤ 2 * N - (A.card + B.card) := by omega
          have h2 : (2 * N - (C.card + Q.card) + 1) * (N + 1) ≤ (2 * N - (A.card + B.card)) * (N + 1) :=
            Nat.mul_le_mul_right (N + 1) h1
          rw [Nat.add_mul, one_mul] at h2
          omega
      have hres := ih _ hMlt C Q rfl h1C h1Q hCQuniq
      have hsubc := card_le_card hCQsub
      omega

/-- Nonabelian multiplicity growth: if `X` has no nonempty product-one word of length `≤ ρ`
and every element occurs at most `ρ` times in `X`, then `X.card < |G|`. -/
private lemma growth {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (a : Fin m → G) (X : Finset (Fin m)) (ρ : ℕ)
    (hmult : ∀ g : G, (X.filter (fun i => a i = g)).card ≤ ρ)
    (hfree : ∀ k, 0 < k → k ≤ ρ →
      ¬ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧ w.length = k ∧ (w.map a).prod = 1) :
    ∃ A : Finset G, (1 : G) ∈ A ∧ X.card + 1 ≤ A.card ∧
      ∀ x ∈ A, ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
        w.length ≤ ρ ∧ (w.map a).prod = x := by
  induction ρ generalizing X with
  | zero =>
    have hX : X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have h1 := hmult (a i)
      have h2 : 0 < (X.filter (fun j => a j = a i)).card :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩
      omega
    subst hX
    refine ⟨{1}, mem_singleton_self 1, by simp, ?_⟩
    intro x hx
    rw [mem_singleton.mp hx]
    exact ⟨[], by simp⟩
  | succ ρ ih =>
    let row := X.filter (fun i => ∀ j ∈ X, j < i → a j ≠ a i)
    have hrowX : row ⊆ X := filter_subset _ _
    let X2 := X \ row
    have hX2X : X2 ⊆ X := sdiff_subset
    have hcard : X2.card + row.card = X.card := card_sdiff_add_card_eq_card hrowX
    have hinj : Set.InjOn a (row : Set (Fin m)) := by
      intro i hi i' hi' hii
      have hi1 := mem_filter.mp hi
      have hi2 := mem_filter.mp hi'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact hi2.2 i hi1.1 hlt hii
      · exact hi1.2 i' hi2.1 hlt hii.symm
    have himg : (row.image a).card = row.card := card_image_of_injOn hinj
    have h1not : (1 : G) ∉ row.image a := by
      intro h1
      obtain ⟨r, hr, hr1⟩ := mem_image.mp h1
      exact hfree 1 (by omega) (by omega) ⟨[r], by simp, fun i hi => by
        rw [List.mem_singleton.mp hi]; exact hrowX hr, rfl, by simp [hr1]⟩
    let B : Finset G := insert 1 (row.image a)
    have hB1 : (1 : G) ∈ B := mem_insert_self 1 _
    have hBcard : B.card = row.card + 1 := by
      rw [card_insert_of_notMem h1not, himg]
    have hmult2 : ∀ g : G, (X2.filter (fun i => a i = g)).card ≤ ρ := by
      intro g
      by_cases hne : (X.filter (fun i => a i = g)).Nonempty
      · let i0 := (X.filter (fun i => a i = g)).min' hne
        have hi0m : i0 ∈ X.filter (fun i => a i = g) := min'_mem _ _
        have hi0row : i0 ∈ row := by
          refine mem_filter.mpr ⟨(mem_filter.mp hi0m).1, fun j hj hjlt hjeq => ?_⟩
          have hjm : j ∈ X.filter (fun i => a i = g) :=
            mem_filter.mpr ⟨hj, hjeq.trans (mem_filter.mp hi0m).2⟩
          have := min'_le _ _ hjm
          omega
        have hsub : X2.filter (fun i => a i = g) ⊆ (X.filter (fun i => a i = g)).erase i0 := by
          intro i hi
          have h1 := mem_filter.mp hi
          have h2 := mem_sdiff.mp h1.1
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨h2.1, h1.2⟩⟩
          rintro rfl
          exact h2.2 hi0row
        have hle := card_le_card hsub
        rw [card_erase_of_mem hi0m] at hle
        have := hmult g
        omega
      · rw [not_nonempty_iff_eq_empty] at hne
        have : X2.filter (fun i => a i = g) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro i hi
          have h1 := mem_filter.mp hi
          have hm : i ∈ X.filter (fun i => a i = g) := mem_filter.mpr ⟨hX2X h1.1, h1.2⟩
          rw [hne] at hm
          simp at hm
        rw [this]
        simp
    have hfree2 : ∀ k, 0 < k → k ≤ ρ →
        ¬ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X2) ∧ w.length = k ∧ (w.map a).prod = 1 := by
      rintro k hk1 hk2 ⟨w, hw, hwX2, hwl, hwp⟩
      exact hfree k hk1 (by omega) ⟨w, hw, fun i hi => hX2X (hwX2 i hi), hwl, hwp⟩
    obtain ⟨A, hA1, hAcard, hArep⟩ := ih X2 hmult2 hfree2
    have huniq : ∀ x ∈ A, ∀ y ∈ B, x * y = 1 → x = 1 := by
      intro x hx y hy hxy
      rcases mem_insert.mp hy with rfl | hyImg
      · simpa using hxy
      · exfalso
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hyImg
        obtain ⟨w, hw, hwX2, hwl, hwp⟩ := hArep x hx
        have hrnot : r ∉ w := fun hrw => (mem_sdiff.mp (hwX2 r hrw)).2 hr
        have hnodup : (w ++ [r]).Nodup :=
          List.nodup_append.mpr ⟨hw, by simp, fun u hu v hv huv => by
            rw [List.mem_singleton.mp hv] at huv; subst huv; exact hrnot hu⟩
        refine hfree (w.length + 1) (by omega) (by omega) ⟨w ++ [r], hnodup, ?_, by simp, ?_⟩
        · intro i hi
          rcases List.mem_append.mp hi with hi | hi
          · exact hX2X (hwX2 i hi)
          · rw [List.mem_singleton.mp hi]; exact hrowX hr
        · rw [List.map_append, List.prod_append, hwp, List.map_singleton, List.prod_singleton]
          exact hxy
    have hsch := unique_prod A B hA1 hB1 huniq
    refine ⟨A * B, mem_mul.mpr ⟨1, hA1, 1, hB1, mul_one 1⟩, by omega, ?_⟩
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hz
    obtain ⟨w, hw, hwX2, hwl, hwp⟩ := hArep x hx
    rcases mem_insert.mp hy with rfl | hyImg
    · exact ⟨w, hw, fun i hi => hX2X (hwX2 i hi), by omega, by simpa using hwp⟩
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hyImg
      have hrnot : r ∉ w := fun hrw => (mem_sdiff.mp (hwX2 r hrw)).2 hr
      have hnodup : (w ++ [r]).Nodup :=
        List.nodup_append.mpr ⟨hw, by simp, fun u hu v hv huv => by
          rw [List.mem_singleton.mp hv] at huv; subst huv; exact hrnot hu⟩
      refine ⟨w ++ [r], hnodup, ?_, by simp; omega, ?_⟩
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact hX2X (hwX2 i hi)
        · rw [List.mem_singleton.mp hi]; exact hrowX hr
      · rw [List.map_append, List.prod_append, hwp, List.map_singleton, List.prod_singleton]

/-- Element-order multiplicity bound: if `X` has no nonempty product-one word of length `≤ ρ`,
then any `g : G` of order `≤ ρ` appears strictly fewer than `orderOf g` times in `X`. -/
private lemma order_bound {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (a : Fin m → G) (X : Finset (Fin m)) (ρ : ℕ)
    (hfree : ∀ k, 0 < k → k ≤ ρ →
      ¬ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧ w.length = k ∧ (w.map a).prod = 1)
    (g : G) (hord : orderOf g ≤ ρ) :
    (X.filter (fun i => a i = g)).card < orderOf g := by
  by_contra! hge
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hge
  have hlen : T.toList.length = orderOf g := by simp [hTc]
  have hmem : ∀ i ∈ T.toList, i ∈ X := fun i hi => (mem_filter.mp (hT (mem_toList.mp hi))).1
  have hrep : T.toList.map a = List.replicate (orderOf g) g := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hlen], fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact (mem_filter.mp (hT (mem_toList.mp hi))).2
  have hprod : (T.toList.map a).prod = 1 := by
    rw [hrep, List.prod_replicate, pow_orderOf_eq_one]
  exact hfree (orderOf g) (orderOf_pos g) hord ⟨T.toList, T.nodup_toList, hmem, hlen, hprod⟩

/-- Hypothesis H1: sequences with no sequence-central element and no inverse pair.
By nonabelian Scherk at `ρ = 2` and the element-order bound, such a sequence must contain
a non-central element of order at least `3` with multiplicity at least `3`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x * y ≠ y * x) →
    ∀ a : Fin (s G + Fintype.card G - 1) → G,
      (∀ i, ∃ j, a i * a j ≠ a j * a i) →
      (∀ i j, i ≠ j → a i * a j ≠ 1) →
      (∃ g : G, (∃ y : G, g * y ≠ y * g) ∧ 3 ≤ orderOf g ∧
        3 ≤ (univ.filter (fun i => a i = g)).card) →
      HasProdOneSubseq a (Fintype.card G)

/-- Hypothesis H2: sequences with no sequence-central element and at least one inverse pair,
after discharging all even-order cases that admit an even-full subset of size at least `|G|`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x * y ≠ y * x) →
    ∀ a : Fin (s G + Fintype.card G - 1) → G,
      (∀ i, ∃ j, a i * a j ≠ a j * a i) →
      (∃ i j, i ≠ j ∧ a i * a j = 1) →
      (Even (Fintype.card G) →
        ∀ W : Finset (Fin (s G + Fintype.card G - 1)),
          (Even W.card ∧ ∀ r ≤ W.card, Even r →
            ∃ w : List (Fin (s G + Fintype.card G - 1)), w.Nodup ∧ (∀ i ∈ w, i ∈ W) ∧
              w.length = r ∧ (w.map a).prod = 1) →
          W.card < Fintype.card G) →
      HasProdOneSubseq a (Fintype.card G)

/-- Hypothesis H3: the post-translation, post-Scherk, post-order-bound core when a
sequence-central element exists. After stripping a maximal full set `U` of size `u > 0`,
every central element has multiplicity `≤ u`, every element of order `≤ u + 1` has
multiplicity `< orderOf g`, and some non-central element `g` satisfies both
`u + 2 ≤ orderOf g` and `u + 2 ≤ mult_X(g)`. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], (∃ x y : G, x * y ≠ y * x) →
    ∀ (m u : ℕ) (a : Fin m → G) (X : Finset (Fin m)),
      0 < u → u + 1 < s G → u < Fintype.card G →
      X.card + u = s G + Fintype.card G - 1 →
      (∀ k, 0 < k → k ≤ u + 1 →
        ¬ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
          w.length = k ∧ (w.map a).prod = 1) →
      (∀ g : G, (∀ y : G, g * y = y * g) → (X.filter (fun i => a i = g)).card ≤ u) →
      (∀ g : G, orderOf g ≤ u + 1 → (X.filter (fun i => a i = g)).card < orderOf g) →
      (∃ g : G, (∃ y : G, g * y ≠ y * g) ∧ u + 2 ≤ orderOf g ∧
        u + 2 ≤ (X.filter (fun i => a i = g)).card) →
      ∃ k, k ≤ Fintype.card G ∧ Fintype.card G ≤ k + u ∧
        ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ X) ∧
          w.length = k ∧ (w.map a).prod = 1

theorem main : H1 → H2 → H3 → OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1.H4 := by
  intro h1 h2 h3 G _ _ hnoncomm
  apply Nat.sInf_le
  intro a
  let m := s G + Fintype.card G - 1
  have hs1 : 1 ≤ s G := one_le_s G
  have hcard_le_m : Fintype.card G ≤ m := by dsimp only [m]; omega
  let I := univ.filter (fun i : Fin m => ∀ j : Fin m, a i * a j = a j * a i)
  by_cases hI : I.Nonempty
  · -- Branch 1: some term commutes with every term of `a`. Translate by the most frequent one.
    obtain ⟨i0, hi0, hbest⟩ := exists_max_image I
      (fun i => (univ.filter (fun j => a j = a i)).card) hI
    let c := a i0
    have hc : ∀ j, Commute c (a j) := (mem_filter.mp hi0).2
    let b : Fin m → G := fun j => a j * c⁻¹
    have hb0 : b i0 = 1 := by simp [b, c]
    have hfreq (g : G) : univ.filter (fun j => b j = g) = univ.filter (fun j => a j = g * c) := by
      ext j
      simp only [mem_filter, b, mul_inv_eq_iff_eq_mul]
    have hmodal : ∀ g : G, (∀ j, g * b j = b j * g) →
        (univ.filter (fun j => b j = g)).card ≤ (univ.filter (fun j => b j = 1)).card := by
      intro g hg
      rw [hfreq, hfreq, one_mul]
      by_cases hex : ∃ t, a t = g * c
      · obtain ⟨t, ht⟩ := hex
        have hc' (j : Fin m) : Commute c (b j) :=
          (hc j).mul_right (Commute.refl c).inv_right
        have hbt : b t = g := by simp [b, ht]
        have htI : t ∈ I := by
          refine mem_filter.mpr ⟨mem_univ _, fun j => ?_⟩
          have hgj : Commute g (b j) := hg j
          have hgc : Commute g c := hbt ▸ (hc' t).symm
          have hcomm : Commute (g * c) (b j * c) :=
            (hgj.mul_left (hc' j)).mul_right (hgc.mul_left (Commute.refl c))
          rw [ht]
          simpa [Commute, SemiconjBy, b] using hcomm
        rw [← ht]
        exact hbest t htI
      · have hem : univ.filter (fun j => a j = g * c) = ∅ :=
          eq_empty_of_forall_notMem fun j hj => hex ⟨j, (mem_filter.mp hj).2⟩
        simp [hem]
    -- Maximize a full subset `U` for `b`
    let Full := fun (U : Finset (Fin m)) => ∀ k ≤ U.card,
      ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ U) ∧ w.length = k ∧ (w.map b).prod = 1
    let Z := univ.filter (fun i => b i = 1)
    have hZfull : Full Z := by
      intro k hk
      obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hk
      refine ⟨T.toList, T.nodup_toList, fun i hi => hT (mem_toList.mp hi), by simp [hTc], ?_⟩
      apply List.prod_eq_one
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact (mem_filter.mp (hT (mem_toList.mp hi))).2
    obtain ⟨U, hUmem, hUmax⟩ := exists_max_image (univ.filter Full) Finset.card
      ⟨Z, mem_filter.mpr ⟨mem_univ _, hZfull⟩⟩
    have hUfull : Full U := (mem_filter.mp hUmem).2
    have hUtop : ∀ V, Full V → V.card ≤ U.card :=
      fun V hV => hUmax V (mem_filter.mpr ⟨mem_univ _, hV⟩)
    have hZU : Z.card ≤ U.card := hUtop Z hZfull
    have hZpos : 0 < Z.card := card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, hb0⟩⟩
    -- Obtain a product-one word of length `|G|` for `b`, then undo the translation by `c⁻¹`.
    have hb_res : ∃ w : List (Fin m), w.Nodup ∧ w.length = Fintype.card G ∧ (w.map b).prod = 1 := by
      by_cases hUbig : Fintype.card G ≤ U.card
      · obtain ⟨w, hw, _, hwl, hwp⟩ := hUfull (Fintype.card G) hUbig
        exact ⟨w, hw, hwl, hwp⟩
      have hfree : ∀ k, 0 < k → k ≤ U.card + 1 →
          ¬ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ Uᶜ) ∧
            w.length = k ∧ (w.map b).prod = 1 := by
        rintro k hk1 hk2 ⟨w, hw, hwX, hwl, hwp⟩
        let S := w.toFinset
        have hScard : S.card = k := by rw [List.toFinset_card_of_nodup hw, hwl]
        have hSsub : S ⊆ Uᶜ := fun i hi => hwX i (List.mem_toFinset.mp hi)
        have hdisj : Disjoint U S := disjoint_compl_right.mono_right hSsub
        have hUSfull : Full (U ∪ S) := by
          intro r hr
          rw [card_union_of_disjoint hdisj, hScard] at hr
          by_cases hru : r ≤ U.card
          · obtain ⟨w', hw', hU', hl', hp'⟩ := hUfull r hru
            exact ⟨w', hw', fun i hi => mem_union_left _ (hU' i hi), hl', hp'⟩
          · have h1 := join_words (a := b) hdisj (hUfull (r - k) (by omega))
              ⟨w, hw, fun i hi => List.mem_toFinset.mpr hi, hwl, hwp⟩
            rwa [Nat.sub_add_cancel (by omega)] at h1
        have hle := hUtop (U ∪ S) hUSfull
        rw [card_union_of_disjoint hdisj, hScard] at hle
        omega
      have htotal : Uᶜ.card + U.card = m := by
        rw [card_compl, Fintype.card_fin, Nat.sub_add_cancel]
        simpa using card_le_univ U
      have hUsmall : U.card + 1 < s G := by
        by_contra! hge
        obtain ⟨k, hk1, hk2, hw⟩ := davenport_word b Uᶜ (by dsimp only [m] at htotal; omega)
        exact hfree k hk1 (hk2.trans hge) hw
      have hcentral : ∀ g : G, (∀ y : G, g * y = y * g) →
          (Uᶜ.filter (fun i => b i = g)).card ≤ U.card := fun g hg =>
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans
          ((hmodal g (fun i => hg (b i))).trans hZU)
      have hord_bd : ∀ g : G, orderOf g ≤ U.card + 1 →
          (Uᶜ.filter (fun i => b i = g)).card < orderOf g :=
        fun g hg => order_bound b Uᶜ (U.card + 1) hfree g hg
      have hheavy_raw : ∃ g : G, U.card + 2 ≤ (Uᶜ.filter (fun i => b i = g)).card := by
        by_contra! hsmall
        obtain ⟨A, _, hAcard, _⟩ := growth b Uᶜ (U.card + 1)
          (fun g => by have := hsmall g; omega) hfree
        have hAle := card_le_univ A
        dsimp only [m] at htotal
        omega
      have hheavy : ∃ g : G, (∃ y : G, g * y ≠ y * g) ∧ U.card + 2 ≤ orderOf g ∧
          U.card + 2 ≤ (Uᶜ.filter (fun i => b i = g)).card := by
        obtain ⟨g, hg⟩ := hheavy_raw
        refine ⟨g, ?_, ?_, hg⟩
        · by_contra! hcomm
          have := hcentral g hcomm
          omega
        · by_contra! hlt
          have := hord_bd g (by omega)
          omega
      obtain ⟨k, hk1, hk2, hw⟩ := h3 G hnoncomm m U.card b Uᶜ
        (by omega) hUsmall (by omega) htotal hfree hcentral hord_bd hheavy
      obtain ⟨w, hw', _, hwl, hwp⟩ :=
        join_words (a := b) disjoint_compl_right (hUfull (Fintype.card G - k) (by omega)) hw
      rw [Nat.sub_add_cancel hk1] at hwl
      exact ⟨w, hw', hwl, hwp⟩
    obtain ⟨w, hw, hwl, hwp⟩ := hb_res
    have undo : ∀ L : List (Fin m), (L.map b).prod = (L.map a).prod * (c⁻¹) ^ L.length := by
      intro L
      induction L with
      | nil => simp
      | cons j L ih =>
        have hcomm : Commute c⁻¹ (L.map a).prod := by
          apply Commute.list_prod_right
          intro x hx
          obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
          exact (hc t).inv_left
        simp only [List.map_cons, List.prod_cons, List.length_cons, ih, b, pow_succ']
        simp only [mul_assoc, ← hcomm.left_comm]
    rw [undo, hwl, pow_card_eq_one, mul_one] at hwp
    exact hasProdOneSubseq_of_word a w hw hwl hwp
  · -- Branch 2: no term of `a` commutes with all terms of `a`.
    have hnoc : ∀ i, ∃ j, a i * a j ≠ a j * a i := by
      intro i
      by_contra! hcomm
      exact hI ⟨i, mem_filter.mpr ⟨mem_univ _, hcomm⟩⟩
    by_cases hpair : ∃ i j : Fin m, i ≠ j ∧ a i * a j = 1
    · -- Subcase 2a: an inverse pair exists; discharge when `|G|` is even and some even-full `W` has `|W| ≥ |G|`.
      by_cases hev : Even (Fintype.card G) ∧
          ∃ W : Finset (Fin m),
            (Even W.card ∧ ∀ r ≤ W.card, Even r →
              ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ W) ∧
                w.length = r ∧ (w.map a).prod = 1) ∧
            Fintype.card G ≤ W.card
      · obtain ⟨hGeven, W, ⟨_, hWfull⟩, hWcard⟩ := hev
        obtain ⟨w, hw, _, hwl, hwp⟩ := hWfull (Fintype.card G) hWcard hGeven
        exact hasProdOneSubseq_of_word a w hw hwl hwp
      · refine h2 G hnoncomm a hnoc hpair ?_
        intro hGeven W hWfull
        by_contra! hge
        exact hev ⟨hGeven, W, hWfull, hge⟩
    · -- Subcase 2b: no inverse pair exists; apply nonabelian Scherk at `ρ = 2` and `order_bound`.
      push Not at hpair
      have hne1 : ∀ i : Fin m, a i ≠ 1 := by
        intro i hi
        obtain ⟨j, hj⟩ := hnoc i
        rw [hi, one_mul, mul_one] at hj
        exact hj rfl
      have hfree2 : ∀ k, 0 < k → k ≤ 2 →
          ¬ ∃ w : List (Fin m), w.Nodup ∧ (∀ i ∈ w, i ∈ (univ : Finset (Fin m))) ∧
            w.length = k ∧ (w.map a).prod = 1 := by
        rintro k hk1 hk2 ⟨w, hw, _, hwl, hwp⟩
        have hkcases : k = 1 ∨ k = 2 := by omega
        rcases hkcases with rfl | rfl
        · rcases w with _ | ⟨i, _ | _⟩ <;> simp at hwl
          simp at hwp
          exact hne1 i hwp
        · rcases w with _ | ⟨i, _ | ⟨j, _ | _⟩⟩ <;> simp at hwl
          have hij : i ≠ j := by
            have := List.nodup_cons.mp hw
            intro h
            exact this.1 (by simp [h])
          simp at hwp
          exact hpair i j hij hwp
      have hheavy3_raw : ∃ g : G, 3 ≤ (univ.filter (fun i => a i = g)).card := by
        by_contra! hsmall
        obtain ⟨A, _, hAcard, _⟩ := growth a univ 2 (fun g => by have := hsmall g; omega) hfree2
        have hAle := card_le_univ A
        have huc : (univ : Finset (Fin m)).card = m := by simp
        omega
      have hheavy3 : ∃ g : G, (∃ y : G, g * y ≠ y * g) ∧ 3 ≤ orderOf g ∧
          3 ≤ (univ.filter (fun i => a i = g)).card := by
        obtain ⟨g, hg⟩ := hheavy3_raw
        obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < (univ.filter (fun i => a i = g)).card)
        have hgi : a i = g := (mem_filter.mp hi).2
        obtain ⟨j, hj⟩ := hnoc i
        refine ⟨g, ⟨a j, hgi ▸ hj⟩, ?_, hg⟩
        by_contra! hlt
        have := order_bound a univ 2 hfree2 g (by omega)
        omega
      exact h1 G hnoncomm a hnoc hpair hheavy3

end OMA.R_opg_gaos_theorem_for_nonabelian_groups_R1_H4_R3
