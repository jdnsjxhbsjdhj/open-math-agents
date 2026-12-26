import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_289562

namespace OMA.P_mo_289562_R1_H2_R1_H4_R1_H3

private lemma hasKrullDevLe_of_orderMap {L₁ L₂ : Type} [PartialOrder L₁] [PartialOrder L₂] :
    ∀ (k : ℕ) {S₁ : Set L₁} {S₂ : Set L₂} (f : L₁ → L₂),
      (∀ x ∈ S₁, f x ∈ S₂) →
      (∀ x ∈ S₁, ∀ y ∈ S₁, f x ≤ f y ↔ x ≤ y) →
      HasKrullDevLe k S₂ → HasKrullDevLe k S₁
  | 0, _, _, f, hmem, hiff, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => (hiff _ (ha (i + 1)) _ (ha i)).mpr (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => le_antisymm (hanti i) ?_⟩
      exact (hiff _ (ha i) _ (ha (i + 1))).mp (le_of_eq (hN i hi).symm)
  | k + 1, _, _, f, hmem, hiff, hS₂ => fun a ha hanti => by
      have hb_mem : ∀ i, f (a i) ∈ _ := fun i => hmem (a i) (ha i)
      have hb_anti : ∀ i, f (a (i + 1)) ≤ f (a i) :=
        fun i => (hiff _ (ha (i + 1)) _ (ha i)).mpr (hanti i)
      obtain ⟨N, hN⟩ := hS₂ (fun i => f (a i)) hb_mem hb_anti
      refine ⟨N, fun i hi => ?_⟩
      refine hasKrullDevLe_of_orderMap k f ?_ ?_ (hN i hi)
      · rintro x ⟨hxS, hlo, hhi⟩
        exact ⟨hmem x hxS,
          (hiff _ (ha (i + 1)) _ hxS).mpr hlo,
          (hiff _ hxS _ (ha i)).mpr hhi⟩
      · intro x hx y hy
        exact hiff x hx.1 y hy.1

private lemma hasKrullDevLe_succ {L : Type} [PartialOrder L] :
    ∀ {k : ℕ} {S : Set L}, HasKrullDevLe k S → HasKrullDevLe (k + 1) S
  | 0, _, hS => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS a ha hanti
      refine ⟨N, fun i hi b hb _ => ⟨0, fun j _ => ?_⟩⟩
      have heq : a (i + 1) = a i := hN i hi
      have hb1 : b (j + 1) = a i := le_antisymm (hb (j + 1)).2.2 (heq ▸ (hb (j + 1)).2.1)
      have hb0 : b j = a i := le_antisymm (hb j).2.2 (heq ▸ (hb j).2.1)
      exact hb1.trans hb0.symm
  | k + 1, _, hS => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hS a ha hanti
      exact ⟨N, fun i hi => hasKrullDevLe_succ (hN i hi)⟩

private lemma hasKrullDevLe_of_le {L : Type} [PartialOrder L] {k₁ k₂ : ℕ} {S : Set L}
    (hle : k₁ ≤ k₂) (h : HasKrullDevLe k₁ S) : HasKrullDevLe k₂ S := by
  induction hle with
  | refl => exact h
  | step _ ih => exact hasKrullDevLe_succ ih

private lemma mul_pow_mem_of_regL {R : Type} [Ring R] (P : Submodule R R) (c : R)
    (hcregL : ∀ x : R, x * c ∈ P → x ∈ P) :
    ∀ (m : ℕ) (x : R), x * c ^ m ∈ P → x ∈ P
  | 0, x, hx => by simpa using hx
  | m + 1, x, hx => by
      apply mul_pow_mem_of_regL P c hcregL m x
      apply hcregL
      simpa [pow_succ, mul_assoc] using hx

private def mulRightMap {R : Type} [Ring R] (d : R) : R →ₗ[R] R where
  toFun r := r * d
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := mul_assoc _ _ _

private lemma hasKrullDevLe_regular_drop {R : Type} [Ring R]
    (P : Submodule R R) (c : R) (hcregL : ∀ x : R, x * c ∈ P → x ∈ P)
    (k : ℕ) (hk : HasKrullDevLe (k + 1) {I : Submodule R R | P ≤ I}) :
    HasKrullDevLe k {I : Submodule R R | P ≤ I ∧ c ∈ I} := by
  let a : ℕ → Submodule R R := fun i => P ⊔ Submodule.span R {c ^ i}
  have ha_mem : ∀ i, a i ∈ {I : Submodule R R | P ≤ I} := fun i => (le_sup_left : P ≤ a i)
  have ha_anti : ∀ i, a (i + 1) ≤ a i := fun i => by
    refine sup_le le_sup_left ?_
    rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_sup_right ?_
    rw [pow_succ']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hk a ha_mem ha_anti
  have hInt := hN N le_rfl
  let f : Submodule R R → Submodule R R := fun I => P ⊔ I.map (mulRightMap (c ^ N))
  refine hasKrullDevLe_of_orderMap k f ?_ ?_ hInt
  · rintro I ⟨hPI, hcI⟩
    refine ⟨(le_sup_left : P ≤ f I), ?_, ?_⟩
    · refine sup_le le_sup_left ?_
      rw [Submodule.span_singleton_le_iff_mem]
      refine Submodule.mem_sup_right ⟨c, hcI, ?_⟩
      change c * c ^ N = c ^ (N + 1)
      rw [← pow_succ']
    · refine sup_le le_sup_left ?_
      rintro _ ⟨r, _, rfl⟩
      refine Submodule.mem_sup_right ?_
      change r * c ^ N ∈ Submodule.span R {c ^ N}
      exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  · rintro I ⟨hPI, _⟩ J ⟨hPJ, _⟩
    constructor
    · intro hle r hrI
      have hmem : r * c ^ N ∈ f J := hle (Submodule.mem_sup_right ⟨r, hrI, rfl⟩)
      rcases Submodule.mem_sup.mp hmem with ⟨p, hpP, _, ⟨s, hsJ, rfl⟩, heq⟩
      have hsub : (r - s) * c ^ N ∈ P := by
        have h1 : (r - s) * c ^ N = p := by
          rw [sub_mul, sub_eq_iff_eq_add]
          simpa [mulRightMap, add_comm] using heq.symm
        rw [h1]
        exact hpP
      have hrs : r - s ∈ P := mul_pow_mem_of_regL P c hcregL N (r - s) hsub
      have hrsJ : r - s ∈ J := hPJ hrs
      simpa using J.add_mem hrsJ hsJ
    · intro hIJ
      exact sup_le_sup_left (Submodule.map_mono hIJ) P

end OMA.P_mo_289562_R1_H2_R1_H4_R1_H3

open OMA.P_mo_289562_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1_H4_R1.H3 := by
  intro R _ _ _ n hn P _ _ _ hk1 c hcregL _
  have h0 : HasKrullDevLe 0 {I : Submodule R R | P ≤ I ∧ c ∈ I} :=
    hasKrullDevLe_regular_drop P c hcregL 0 hk1
  exact hasKrullDevLe_of_le (Nat.zero_le (n - 1)) h0
