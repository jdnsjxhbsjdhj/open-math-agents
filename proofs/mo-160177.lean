import OMAStatements.S_mo_160177
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_160177

def S {n : ℕ} (v : Fin n → ℤ) (i : Fin (n+1)) : ℤ := if h : i.val < n then v ⟨i.val, h⟩ else 0
def C {n : ℕ} (v : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0
def d {n : ℕ} (v : Fin n → ℤ) (i : Fin (n+1)) : ℤ := S v i - C v i

@[simp] lemma S_cs {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : S v i.castSucc = v i := by simp [S]
@[simp] lemma S_last {n : ℕ} (v : Fin n → ℤ) : S v (Fin.last n) = 0 := by simp [S]
@[simp] lemma C_succ {n : ℕ} (v : Fin n → ℤ) (i : Fin n) : C v i.succ = v i := by simp [C]
@[simp] lemma C_zero {n : ℕ} (v : Fin n → ℤ) : C v 0 = 0 := by simp [C]

lemma hop {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    ∑ j : Fin n, (if j.val + 1 = i.val then v i * v j else 0) = v i * C v i.castSucc := by
  by_cases h : 0 < i.val
  · rw [Finset.sum_eq_single (⟨i.val - 1, by omega⟩ : Fin n)]
    · have : i.val - 1 + 1 = i.val := by omega
      simp [C, h, this]
    · intro b _ hb
      rw [if_neg]
      intro h2
      apply hb
      ext
      simp only
      omega
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [C, h]
    · intro j _
      rw [if_neg (by omega)]

lemma inter_eq {n : ℕ} (v : Fin n → ℤ) :
    inter v v = 2 * (∑ j, v j * C v j.castSucc - ∑ k, v k * v k) := by
  have h : ∀ i j : Fin n, v i * v j * (if i = j then -2 else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0)
      = -2 * (if i = j then v i * v j else 0) + (if i.val + 1 = j.val then v j * v i else 0)
        + (if j.val + 1 = i.val then v i * v j else 0) := by
    intro i j
    by_cases h1 : i = j
    · subst h1; simp; ring
    · by_cases h2 : i.val + 1 = j.val
      · have : ¬ (j.val + 1 = i.val) := by omega
        simp [h1, h2, this]; ring
      · simp [h1, h2]
  unfold inter
  simp only [h, Finset.sum_add_distrib, hop, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j : Fin n => if i.val + 1 = j.val then v j * v i else 0)]
  simp only [hop]
  simp
  ring

lemma inter_d {n : ℕ} (v : Fin n → ℤ) : inter v v = - ∑ i, d v i ^ 2 := by
  have h1 : ∑ i, S v i * S v i = ∑ k, v k * v k := by simp [Fin.sum_univ_castSucc]
  have h2 : ∑ i, C v i * C v i = ∑ k, v k * v k := by simp [Fin.sum_univ_succ]
  have h3 : ∑ i, S v i * C v i = ∑ j, v j * C v j.castSucc := by simp [Fin.sum_univ_castSucc]
  have h4 : ∑ i, d v i ^ 2 = ∑ i, S v i * S v i - 2 * ∑ i, S v i * C v i + ∑ i, C v i * C v i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold d; ring
  rw [inter_eq, h4, h1, h2, h3]; ring

lemma sum_d {n : ℕ} (v : Fin n → ℤ) : ∑ i, d v i = 0 := by
  have h1 : ∑ i, S v i = ∑ k, v k := by simp [Fin.sum_univ_castSucc]
  have h2 : ∑ i, C v i = ∑ k, v k := by simp [Fin.sum_univ_succ]
  simp only [d, Finset.sum_sub_distrib, h1, h2, sub_self]

lemma area_d {n : ℕ} (a : Fin (n+1) → ℝ) (v : Fin n → ℤ) : area a v = ∑ i, (d v i : ℝ) * a i := by
  have h1 : ∑ i, (S v i : ℝ) * a i = ∑ k : Fin n, (v k : ℝ) * a k.castSucc := by
    simp [Fin.sum_univ_castSucc]
  have h2 : ∑ i, (C v i : ℝ) * a i = ∑ k : Fin n, (v k : ℝ) * a k.succ := by
    simp [Fin.sum_univ_succ]
  simp only [d, area, Int.cast_sub, sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2]

lemma d_inj {n : ℕ} {v w : Fin n → ℤ} (h : d v = d w) : v = w := by
  have key : ∀ k : ℕ, ∀ hk : k < n, v ⟨k, hk⟩ = w ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have := congrFun h ⟨0, by omega⟩
      simpa [d, S, C, hk] using this
    | succ k ih =>
      intro hk
      have := congrFun h ⟨k+1, by omega⟩
      simpa [d, S, C, hk, ih (by omega)] using this
  funext k
  exact key k.val k.isLt

lemma d_chain {n : ℕ} (i j k : Fin (n+1)) :
    d (chain i j) k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  have := i.isLt
  have := j.isLt
  have := k.isLt
  simp only [d, S, C, chain, Fin.ext_iff]
  split_ifs <;> omega

lemma chain_sq {n : ℕ} {i j : Fin (n+1)} (h : i ≠ j) : inter (chain i j) (chain i j) = -2 := by
  have : ∀ k, d (chain i j) k ^ 2 = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    intro k
    rw [d_chain]
    by_cases h1 : k = i
    · simp [h1, h]
    · by_cases h2 : k = j
      · simp [h2, h.symm]
      · simp [h1, h2]
  rw [inter_d]
  simp [this, Finset.sum_add_distrib]

lemma exists_chain {n : ℕ} (v : Fin n → ℤ) (hv : inter v v = -2) :
    ∃ i j, i ≠ j ∧ v = chain i j := by
  rw [inter_d] at hv
  have hs := sum_d v
  have hne : ∃ i ∈ Finset.univ, d v i ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [Finset.sum_eq_zero (fun i hi => by rw [hc i hi]; rfl)] at hv
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero _ hs hne
  obtain ⟨j, -, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero (s := Finset.univ) (fun i => - d v i)
    (by simp [hs]) (by simpa using hne)
  have hij : i ≠ j := by rintro rfl; omega
  have e1 := Finset.add_sum_erase Finset.univ (fun i => d v i ^ 2) (Finset.mem_univ i)
  have e2 := Finset.add_sum_erase (Finset.univ.erase i) (fun i => d v i ^ 2)
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)
  have hp : ∀ k ∈ (Finset.univ.erase i).erase j, 0 ≤ d v k ^ 2 := fun k _ => sq_nonneg _
  have e3 := Finset.sum_nonneg hp
  have hi1 : d v i = 1 := by nlinarith
  have hj1 : d v j = -1 := by nlinarith
  rw [hi1] at e1
  rw [hj1] at e2
  have e4 := (Finset.sum_eq_zero_iff_of_nonneg hp).1 (by linarith)
  refine ⟨i, j, hij, d_inj ?_⟩
  funext k
  rw [d_chain]
  by_cases h1 : k = i
  · subst h1; simp [hi1, hij]
  · by_cases h2 : k = j
    · subst h2; simp [hj1, h1]
    · have := e4 k (by simp [h1, h2])
      simpa [h1, h2] using this

lemma chain_iff {n : ℕ} (v : Fin n → ℤ) : inter v v = -2 ↔ ∃ i j, i ≠ j ∧ v = chain i j :=
  ⟨exists_chain v, by rintro ⟨i, j, h, rfl⟩; exact chain_sq h⟩

lemma card_roots (n : ℕ) : {v : Fin n → ℤ | inter v v = -2}.ncard = n * (n + 1) := by
  have h : {v : Fin n → ℤ | inter v v = -2} =
      (fun p : Fin (n+1) × Fin (n+1) => (chain p.1 p.2 : Fin n → ℤ)) ''
        ((Finset.univ : Finset (Fin (n+1))).offDiag : Set _) := by
    ext v
    simp only [Set.mem_setOf_eq, chain_iff, Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨i, j, h, rfl⟩; exact ⟨i, j, by simpa using h, rfl⟩
    · rintro ⟨i, j, h, rfl⟩; exact ⟨i, j, by simpa using h, rfl⟩
  rw [h, Set.ncard_image_of_injOn, Set.ncard_coe_finset, Finset.offDiag_card]
  · simp only [Finset.card_univ, Fintype.card_fin]
    rw [Nat.sub_eq_of_eq_add]; ring
  · rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 h3
    have hij : i ≠ j := by simpa using h1
    have hij' : i' ≠ j' := by simpa using h2
    have h4 : ∀ k, d (chain i j : Fin n → ℤ) k = d (chain i' j') k := fun k => by
      simp only at h3
      rw [h3]
    simp only [d_chain] at h4
    have h5 := h4 i
    have h6 := h4 j
    simp only [if_true, if_neg hij, if_neg hij.symm] at h5 h6
    have a1 : i = i' := by by_contra hc; rw [if_neg hc] at h5; split_ifs at h5 <;> omega
    have a2 : j = j' := by by_contra hc; rw [if_neg hc] at h6; split_ifs at h6 <;> omega
    rw [a1, a2]

lemma finrank_sl (n : ℕ) :
    Module.finrank ℂ (LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℂ) + 1 = (n+1) * (n+1) := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin (n+1)) ℂ ℂ)
  have hr : LinearMap.range (Matrix.traceLinearMap (Fin (n+1)) ℂ ℂ) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨Matrix.single 0 0 c, by simp⟩
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_matrix] at h
  simp only [Fintype.card_fin, Module.finrank_self, mul_one] at h
  rw [← h, add_comm]
  rfl

lemma area_chain {n : ℕ} (a : Fin (n+1) → ℝ) (i j : Fin (n+1)) : area a (chain i j) = a i - a j := by
  rw [area_d]
  simp [d_chain, sub_mul, Finset.sum_sub_distrib]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_160177.main := by
  intro n
  refine ⟨fun v hv => ⟨?_, ?_⟩, chain_iff, card_roots n, ?_, area_chain, ?_⟩
  · rw [inter_d, neg_lt_zero]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => sq_nonneg _) fun h => hv ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (d v k))).1 h.symm
    apply d_inj
    funext k
    have := h0 k (Finset.mem_univ k)
    have h1 : d v k = 0 := by simpa using this
    rw [h1]
    simp [d, S, C]
  · rw [inter_eq]; exact even_two_mul _
  · have := finrank_sl n
    rw [card_roots]
    nlinarith
  · intro a ha v hv
    obtain ⟨i, j, hij, rfl⟩ := (chain_iff v).1 hv
    rw [area_chain, sub_ne_zero]
    have : StrictAnti a := Fin.strictAnti_iff_succ_lt.2 fun k => by linarith [ha k]
    exact this.injective.ne hij
