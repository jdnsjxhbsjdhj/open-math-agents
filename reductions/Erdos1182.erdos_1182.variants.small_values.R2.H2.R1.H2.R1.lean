import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1
import Mathlib

/-! Sub-reduction of the order-9 and order-10 BBH masks by independence number regimes.
Eliminates alpha >= n - 1 via the 4-hole star argument and normalizes alpha = n - 2. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private lemma embed_of_indep {n N mask : ℕ} (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (hcard : n ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin N))) :
    ({ Adj := fun i j => i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
       loopless := ⟨by simp⟩ } : SimpleGraph (Fin n)) ⊑ Cᶜ := by
  obtain ⟨A, hAS, hAn⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n ≃ A := Fintype.equivOfCardEq (by simp [hAn])
  let f : Fin n ↪ Fin N := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro i j hij
  exact ⟨f.injective.ne hij.1, fun hadj => hind (hAS (e i).2) (hAS (e j).2) hadj.ne hadj⟩

private def holes {n : ℕ} (mask : ℕ) (p : Fin n) : Finset {i : Fin n // i ≠ p} :=
  Finset.univ.filter fun i => mask.testBit ((min p i.1).val * n + (max p i.1).val)

private lemma embed_star {n N mask : ℕ} (p : Fin n) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (hS : S.card + 1 = n) (hind : C.IsIndepSet (S : Set (Fin N)))
    (y : Fin N) (hy : y ∉ S) (hfew : (S.filter (C.Adj y)).card ≤ (holes mask p).card) :
    ({ Adj := fun i j => i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
       loopless := ⟨by simp⟩ } : SimpleGraph (Fin n)) ⊑ Cᶜ := by
  let A := {i : Fin n // i ≠ p}
  let e : A ≃ S := Fintype.equivOfCardEq (by
    change Fintype.card {i : Fin n // ¬ i = p} = _
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    simp; omega)
  let contacts : Finset A := Finset.univ.filter fun i => C.Adj y (e i).1
  have hbound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : A => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2, (Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨sel, hsel_sub, hsel_card⟩ := Finset.exists_subset_card_eq (hbound.trans hfew)
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq contacts sel hsel_card.symm
  let put : Fin n → Fin N := fun i => if h : i = p then y else (e (perm.symm ⟨i, h⟩)).1
  have hinj : Function.Injective put := by
    intro i j hij
    by_cases hi : i = p <;> by_cases hj : j = p
    · exact hi.trans hj.symm
    · simp only [put, dif_pos hi, dif_neg hj] at hij
      exact (hy (hij ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_pos hj] at hij
      exact (hy (hij.symm ▸ (e _).2)).elim
    · simp only [put, dif_neg hi, dif_neg hj] at hij
      exact congrArg Subtype.val (perm.symm.injective (e.injective (Subtype.ext hij)))
  have hallow : ∀ k : A, C.Adj y (e (perm.symm k)).1 →
      mask.testBit ((min p k.1).val * n + (max p k.1).val) = true := by
    intro k hk
    have hmc : perm.symm k ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have hms : k ∈ sel := hperm ▸ Finset.mem_map.mpr ⟨perm.symm k, hmc, perm.apply_symm_apply k⟩
    exact (Finset.mem_filter.mp (hsel_sub hms)).2
  refine ⟨⟨⟨put, ?_⟩, hinj⟩⟩
  intro i j hij
  refine ⟨hinj.ne hij.1, fun hadj => ?_⟩
  by_cases hi : i = p
  · subst i
    have hj : j ≠ p := hij.1.symm
    simp only [put, dif_pos rfl, dif_neg hj] at hadj
    exact Bool.noConfusion (hij.2.symm.trans (hallow ⟨j, hj⟩ hadj))
  · by_cases hj : j = p
    · subst j
      simp only [put, dif_neg hi, dif_pos rfl] at hadj
      have h1 := hallow ⟨i, hi⟩ hadj.symm
      rw [min_comm, max_comm] at h1
      exact Bool.noConfusion (hij.2.symm.trans h1)
    · simp only [put, dif_neg hi, dif_neg hj] at hadj
      exact hind (e _).2 (e _).2 hadj.ne hadj

private lemma elim_indep_pred {n mask : ℕ} (p : Fin n) (hthr : n ≤ 2 * (holes mask p).card + 2)
    (C : SimpleGraph (Fin (2 * n - 1))) (ht : C.CliqueFree 3)
    (S : Finset (Fin (2 * n - 1))) (hS : n - 1 ≤ S.card) (hind : C.IsIndepSet (S : Set (Fin (2 * n - 1)))) :
    ({ Adj := fun i j => i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
       loopless := ⟨by simp⟩ } : SimpleGraph (Fin n)) ⊑ Cᶜ := by
  by_cases hbig : n ≤ S.card
  · exact embed_of_indep C S hbig hind
  · have hexact : S.card + 1 = n := by omega
    by_cases hstar : ∃ y ∉ S, (S.filter (C.Adj y)).card ≤ (holes mask p).card
    · obtain ⟨y, hy, hfew⟩ := hstar
      exact embed_star p C S hexact hind y hy hfew
    · push Not at hstar
      have hcompl : C.IsIndepSet ((Sᶜ : Finset (Fin (2 * n - 1))) : Set (Fin (2 * n - 1))) := by
        intro x hx y hy hne hadj
        have hdis : Disjoint (S.filter (C.Adj x)) (S.filter (C.Adj y)) :=
          Finset.disjoint_left.mpr fun z hzx hzy =>
            C.isIndepSet_neighborSet_of_triangleFree ht z
              (Finset.mem_filter.mp hzx).2.symm (Finset.mem_filter.mp hzy).2.symm hne hadj
        have hsum := Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset (C.Adj x) S) (Finset.filter_subset (C.Adj y) S))
        rw [Finset.card_union_of_disjoint hdis] at hsum
        have hx1 := hstar x (Finset.mem_compl.mp hx)
        have hy1 := hstar y (Finset.mem_compl.mp hy)
        omega
      apply embed_of_indep C Sᶜ _ hcompl
      rw [Finset.card_compl, Fintype.card_fin]
      omega

private lemma perm_from_set {N a : ℕ} (ha : a ≤ N) (A : Finset (Fin N)) (hA : A.card = a) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, i.val < a → σ i ∈ A := by
  let P : Finset (Fin N) := Finset.univ.filter fun i : Fin N => i.val < a
  have hP : P.card = a := by
    let emb : Fin a ↪ Fin N :=
      ⟨fun k => ⟨k.val, by omega⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have heq : P = Finset.univ.map emb := by
      ext x
      simp only [P, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hx => ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.isLt⟩
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let Pc : Finset (Fin N) := Pᶜ
  let Ac : Finset (Fin N) := Aᶜ
  have hPc : Pc.card = Ac.card := by simp only [Pc, Ac, Finset.card_compl, hP, hA]
  let e1 : P ≃ A := Fintype.equivOfCardEq (by simp [hP, hA])
  let e2 : Pc ≃ Ac := Fintype.equivOfCardEq (by simp [hPc])
  let f : Fin N → Fin N := fun x => if hx : x ∈ P then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1
  have hinj : Function.Injective f := by
    intro x y hxy
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P
    · simp only [f, dif_pos hx, dif_pos hy] at hxy
      exact congrArg Subtype.val (e1.injective (Subtype.ext hxy))
    · simp only [f, dif_pos hx, dif_neg hy] at hxy
      exact (Finset.mem_compl.mp (show (e2 _).1 ∈ Aᶜ from (e2 _).2) (hxy ▸ (e1 _).2)).elim
    · simp only [f, dif_neg hx, dif_pos hy] at hxy
      exact (Finset.mem_compl.mp (show (e2 _).1 ∈ Aᶜ from (e2 _).2) (hxy.symm ▸ (e1 _).2)).elim
    · simp only [f, dif_neg hx, dif_neg hy] at hxy
      exact congrArg Subtype.val (e2.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun i hi => ?_⟩
  have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  change f i ∈ A
  simp only [f, dif_pos hmem]
  exact (e1 _).2

private lemma comap_cliqueFree {N : ℕ} {C : SimpleGraph (Fin N)} (ht : C.CliqueFree 3)
    (σ : Equiv.Perm (Fin N)) : (C.comap σ).CliqueFree 3 := by
  intro S hS
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hS
  exact C.isIndepSet_neighborSet_of_triangleFree ht (σ a) hab hac
    (σ.injective.ne (SimpleGraph.Adj.ne hbc)) hbc

private lemma comap_no_indep {N k : ℕ} {C : SimpleGraph (Fin N)}
    (hno : ∀ I : Finset (Fin N), k < I.card → ¬ C.IsIndepSet (I : Set (Fin N)))
    (σ : Equiv.Perm (Fin N)) :
    ∀ I : Finset (Fin N), k < I.card → ¬ (C.comap σ).IsIndepSet (I : Set (Fin N)) := by
  intro I hI hind
  apply hno (I.map σ.toEmbedding) (by rwa [Finset.card_map])
  intro x hx y hy hne hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
  exact hind hu hw (fun h => hne (congrArg σ h)) hadj

private lemma copy_of_comap {n N mask : ℕ} {C : SimpleGraph (Fin N)} (σ : Equiv.Perm (Fin N))
    (h : ({ Adj := fun i j => i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
            symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
            loopless := ⟨by simp⟩ } : SimpleGraph (Fin n)) ⊑ (C.comap σ)ᶜ) :
    ({ Adj := fun i j => i ≠ j ∧ mask.testBit ((min i j).val * n + (max i j).val) = false
       symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
       loopless := ⟨by simp⟩ } : SimpleGraph (Fin n)) ⊑ Cᶜ := by
  obtain ⟨f⟩ := h
  refine ⟨⟨⟨fun i => σ (f i), ?_⟩, σ.injective.comp f.injective⟩⟩
  intro i j hij
  exact ⟨(σ.injective.comp f.injective).ne hij.1, fun hadj => (f.toHom.map_rel' hij).2 hadj⟩

/-- Order 9 (m = 2251801971660822) in the normalized alpha = 7 and alpha <= 5 regimes. -/
def H1 : Prop :=
  (∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ I : Finset (Fin 17), 7 < I.card → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    let G : SimpleGraph (Fin 9) :=
      { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
        symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ) ∧
  (∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ I : Finset (Fin 17), 5 < I.card → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    let G : SimpleGraph (Fin 9) :=
      { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
        symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ)

/-- Order 9 (m = 2251801971660822) in the alpha = 6 regime. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∃ I : Finset (Fin 17), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ I : Finset (Fin 17), 6 < I.card → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    let G : SimpleGraph (Fin 9) :=
      { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
        symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
        loopless := ⟨by simp⟩ }
    G ⊑ Cᶜ

/-- Order 10 (both masks) in the normalized alpha = 8 regime. -/
def H3 : Prop :=
  ∀ m ∈ ([618970019714747783169716278, 72057645653176374] : List ℕ),
    ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
      (∀ i j : Fin 19, i.val < 8 → j.val < 8 → ¬ C.Adj i j) →
      (∀ I : Finset (Fin 19), 8 < I.card → ¬ C.IsIndepSet (I : Set (Fin 19))) →
      let G : SimpleGraph (Fin 10) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val * 10 + (max i j).val) = false
          symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ

/-- Order 10 (both masks) in the alpha <= 7 regime. -/
def H4 : Prop :=
  ∀ m ∈ ([618970019714747783169716278, 72057645653176374] : List ℕ),
    ∀ C : SimpleGraph (Fin 19), C.CliqueFree 3 →
      (∀ I : Finset (Fin 19), 7 < I.card → ¬ C.IsIndepSet (I : Set (Fin 19))) →
      let G : SimpleGraph (Fin 10) :=
        { Adj := fun i j => i ≠ j ∧ m.testBit ((min i j).val * 10 + (max i j).val) = false
          symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
          loopless := ⟨by simp⟩ }
      G ⊑ Cᶜ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4
  constructor
  · intro m hm C ht
    have hmEq : m = 2251801971660822 := by simpa using hm
    subst hmEq
    by_cases h8 : ∃ I : Finset (Fin 17), 7 < I.card ∧ C.IsIndepSet (I : Set (Fin 17))
    · obtain ⟨I, hI8, hIind⟩ := h8
      exact elim_indep_pred (n := 9) (mask := 2251801971660822) 2 (by decide) C ht I (by omega) hIind
    · push Not at h8
      by_cases h7 : ∃ I : Finset (Fin 17), I.card = 7 ∧ C.IsIndepSet (I : Set (Fin 17))
      · obtain ⟨I, hI7, hIind⟩ := h7
        obtain ⟨σ, hσ⟩ := perm_from_set (by decide : 7 ≤ 17) I hI7
        exact copy_of_comap σ (h1.1 (C.comap σ) (comap_cliqueFree ht σ)
          (fun i j hi hj hadj => hIind (hσ i hi) (hσ j hj) (σ.injective.ne hadj.ne) hadj)
          (comap_no_indep h8 σ))
      · push Not at h7
        have hle6 : ∀ I : Finset (Fin 17), 6 < I.card → ¬ C.IsIndepSet (I : Set (Fin 17)) := by
          intro I hI
          by_cases h7eq : I.card = 7
          · exact h7 I h7eq
          · exact h8 I (by omega)
        by_cases h6 : ∃ I : Finset (Fin 17), I.card = 6 ∧ C.IsIndepSet (I : Set (Fin 17))
        · exact h2 C ht h6 hle6
        · push Not at h6
          exact h1.2 C ht (fun I hI5 => by
            by_cases h6eq : I.card = 6
            · exact h6 I h6eq
            · exact hle6 I (by omega))
  · intro m hm C ht
    by_cases h9 : ∃ I : Finset (Fin 19), 8 < I.card ∧ C.IsIndepSet (I : Set (Fin 19))
    · obtain ⟨I, hI9, hIind⟩ := h9
      have hthr : 10 ≤ 2 * (holes m (0 : Fin 10)).card + 2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl <;> decide
      exact elim_indep_pred (n := 10) (mask := m) 0 hthr C ht I (by omega) hIind
    · push Not at h9
      by_cases h8 : ∃ I : Finset (Fin 19), I.card = 8 ∧ C.IsIndepSet (I : Set (Fin 19))
      · obtain ⟨I, hI8, hIind⟩ := h8
        obtain ⟨σ, hσ⟩ := perm_from_set (by decide : 8 ≤ 19) I hI8
        exact copy_of_comap σ (h3 m hm (C.comap σ) (comap_cliqueFree ht σ)
          (fun i j hi hj hadj => hIind (hσ i hi) (hσ j hj) (σ.injective.ne hadj.ne) hadj)
          (comap_no_indep h9 σ))
      · push Not at h8
        exact h4 m hm C ht (fun I hI7 => by
          by_cases h8eq : I.card = 8
          · exact h8 I h8eq
          · exact h9 I (by omega))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R1
