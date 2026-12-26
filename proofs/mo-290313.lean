import OMAStatements.S_mo_290313
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_290313

lemma card_lt {n : ℕ} (J : Finset (Fin (n + 1))) {i j : Fin (n + 1)} (hj : j ∈ J)
    (h : j < i) : (J.filter (· < i)).card = ((J.erase j).filter (· < i)).card + 1 := by
  rw [Finset.filter_erase, Finset.card_erase_add_one]
  simp [hj, h]

lemma card_gt {n : ℕ} (J : Finset (Fin (n + 1))) {i j : Fin (n + 1)}
    (h : j < i) : ((J.erase i).filter (· < j)).card = (J.filter (· < j)).card := by
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp [h.le]

lemma pair {n : ℕ} {M : Type*} [AddCommGroup M] (c : Finset (Fin (n + 1)) → M)
    (J : Finset (Fin (n + 1))) {i j : Fin (n + 1)} (hj : j ∈ J) (h : j < i) :
    (-1 : ℤ) ^ (J.filter (· < j)).card •
      ((-1 : ℤ) ^ ((J.erase j).filter (· < i)).card • c ((J.erase j).erase i)) +
    (-1 : ℤ) ^ (J.filter (· < i)).card •
      ((-1 : ℤ) ^ ((J.erase i).filter (· < j)).card • c ((J.erase i).erase j)) = 0 := by
  rw [card_gt J h, card_lt J hj h, Finset.erase_right_comm (a := i), smul_smul, smul_smul,
    ← add_smul]
  convert zero_smul ℤ _ using 2
  ring

lemma dd {n : ℕ} {M : Type*} [AddCommGroup M] (c : Finset (Fin (n + 1)) → M)
    (J : Finset (Fin (n + 1))) : delta (delta c) J = 0 := by
  unfold delta
  simp only [Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    obtain ⟨hj, hne, hi⟩ := hx
    rcases lt_or_gt_of_ne hne with h | h
    · rw [add_comm]; exact pair c J hi h
    · exact pair c J hj h
  · rintro ⟨j, i⟩ hx _ he
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx
    exact hx.2.1 (congrArg Sigma.fst he)
  · rintro ⟨j, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_erase] at hx ⊢
    exact ⟨hx.2.2, hx.2.1.symm, hx.1⟩
  · rintro ⟨j, i⟩ hx
    rfl

lemma delta_zero_mem {n : ℕ} {M : Type*} [AddCommGroup M] (c : Finset (Fin (n + 1)) → M)
    (hc : ∀ K, 0 ∈ K → c K = 0) (I : Finset (Fin (n + 1))) (h0 : 0 ∈ I) :
    delta c I = c (I.erase 0) := by
  unfold delta
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · simp
  · intro j _ hj
    rw [hc _ (Finset.mem_erase.2 ⟨hj.symm, h0⟩), smul_zero]

lemma homotopy {n : ℕ} {M : Type*} [AddCommGroup M] (c : Finset (Fin (n + 1)) → M)
    (I : Finset (Fin (n + 1))) (hc : 0 ∉ I → delta c (insert 0 I) = 0) :
    c I = delta (fun K => if 0 ∈ K then 0 else c (insert 0 K)) I := by
  by_cases h0 : 0 ∈ I
  · rw [delta_zero_mem _ (fun K hK => if_pos hK) I h0]
    simp [Finset.insert_erase h0]
  · have h := hc h0
    unfold delta at h ⊢
    rw [Finset.sum_insert h0, Finset.erase_insert h0] at h
    simp only [Fin.not_lt_zero, Finset.filter_false, Finset.card_empty, pow_zero, one_smul] at h
    rw [eq_neg_of_add_eq_zero_left h, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : (0 : Fin (n + 1)) ≠ j := fun e => h0 (e ▸ hj)
    have h1 : 0 ∉ I.erase j := fun e => h0 (Finset.mem_of_mem_erase e)
    beta_reduce
    rw [if_neg h1, card_lt (insert 0 I) (Finset.mem_insert_self 0 I) (Fin.pos_of_ne_zero hj0.symm),
      Finset.erase_insert h0, Finset.erase_insert_of_ne hj0, pow_succ, mul_neg_one, neg_smul,
      neg_neg]

end OMA_Helpers

open OMA.S_mo_290313 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_290313.main := by
  intro n M _
  refine ⟨dd, ?_, ?_, ?_⟩
  · intro p _ c hc
    refine ⟨_, fun I hI => homotopy c I fun h0 => hc _ ?_⟩
    rw [Finset.card_insert_of_notMem h0, hI]
  · intro c
    constructor
    · rintro ⟨b, hb⟩
      rw [← dd b Finset.univ]
      unfold delta
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hb _ (by simp)]
      rfl
    · intro hc
      refine ⟨_, fun I hI => homotopy c I fun h0 => ?_⟩
      have : insert 0 I = Finset.univ := by
        rw [← Finset.card_eq_iff_eq_univ, Finset.card_insert_of_notMem h0, hI, Fintype.card_fin]
      rw [this, hc]
  · intro m
    refine ⟨fun K => if 0 ∈ K then 0 else m, ?_⟩
    rw [delta_zero_mem _ (fun K hK => if_pos hK) _ (Finset.mem_univ 0)]
    simp
