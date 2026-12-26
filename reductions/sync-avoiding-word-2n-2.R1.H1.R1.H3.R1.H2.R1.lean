import OMAReductions.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# Excluding rank four in the seven-state double-fibre branch

Credit: @yizhizhangxiu with Codex. The four-state image compression
lemma is due to @Qwert-ly (#353853). We use it for n = 7. The rank-four
THEOREM of that proof requires n >= 8 and is not invoked.

Given the parent cost table, take every permitted map as a letter.
Any rank-four image has two distinct expensive triples. Their common
pair has cost three. A three-step word avoiding that pair gives two
disjoint geodesics to q, filling the entire machine. This pins down
the image of every rank-four letter and all moving fibres. Exactly
four triples must attain costs six through nine. Two optimal letters
label the layers and force a forward invariant proper five-set,
contradicting strong connectivity. This leaves minima five and six.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1

open OMA.S_sync_avoiding_word_2n_2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/383b53aa66943d03f268b96450923e3e4f43fa3e/proofs/sync-avoiding-word-2n-2.R1.H2.lean (via LTS Wiki)
-- @Qwert-ly. Word action, linear rank argument, and quad compression.
-- The local abbreviation for the image has been expanded.
private lemma act_nil {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [] p = p :=
  rfl

private lemma act_cons {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (w : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (a :: w) p =
      OMA.S_sync_avoiding_word_2n_2.act δ w (δ p a) :=
  rfl

private lemma act_append {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (u ++ v) p =
      OMA.S_sync_avoiding_word_2n_2.act δ v (OMA.S_sync_avoiding_word_2n_2.act δ u p) := by
  simp [OMA.S_sync_avoiding_word_2n_2.act, List.foldl_append]

private lemma act_singleton {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [a] p = δ p a :=
  rfl
private lemma row_sum_eq_card {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) (w : List (Fin k)) :
    ∑ j : Fin n, ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      (S.card : ℚ) := by
  classical
  have hnat : ∑ j : Fin n, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card = S.card := by
    calc
      ∑ j : Fin n, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card
          = ∑ j : Fin n, ∑ p ∈ S, if OMA.S_sync_avoiding_word_2n_2.act δ w p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_filter]
      _ = ∑ p ∈ S, ∑ j : Fin n, if OMA.S_sync_avoiding_word_2n_2.act δ w p = j then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _p ∈ S, 1 := by
            refine Finset.sum_congr rfl fun p _ => by simp
      _ = S.card := by simp
  exact_mod_cast hnat

private lemma row_eq_indicator_of_card_image {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (S : Finset (Fin n)) (w : List (Fin k))
    (hcard : (S.image (act δ w)).card = S.card) (j : Fin n) :
    ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      if j ∈ S.image (act δ w) then 1 else 0 := by
  classical
  have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act δ w) (S : Set (Fin n)) :=
    Finset.card_image_iff.mp hcard
  by_cases hj : j ∈ S.image (act δ w)
  · rw [if_pos hj]
    rcases Finset.mem_image.mp hj with ⟨p0, hp0, hp0j⟩
    have hfilt : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j) = {p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpj⟩
        exact hinj hp hp0 (hpj.trans hp0j.symm)
      · rintro rfl
        exact ⟨hp0, hp0j⟩
    rw [hfilt]
    simp
  · rw [if_neg hj]
    have hfilt : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hj (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [hfilt]
    simp

private lemma row_span_finrank_bound {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) (hS_pos : 0 < S.card)
    (H : Submodule ℚ (Fin n → ℚ))
    (w_out : List (Fin k))
    (hout : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_out p = j)).card : ℚ)) ∉ H)
    (t : ℕ)
    (hHt : ∀ w : List (Fin k), w.length ≤ t →
      (fun j : Fin n =>
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)) ∈ H) :
    t + 1 ≤ Module.finrank ℚ H := by
  classical
  let row : List (Fin k) → (Fin n → ℚ) :=
    fun w j => ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)
  let T : Fin k → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := fun a =>
    { toFun := fun v j => ∑ x : Fin n, if δ x a = j then v x else 0
      map_add' := fun v1 v2 => by
        ext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring }
  have hTrow : ∀ (w : List (Fin k)) (a : Fin k), T a (row w) = row (w ++ [a]) := by
    intro w a
    ext j
    change ∑ x : Fin n, (if δ x a = j then
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) else 0) =
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card : ℚ)
    have hnat : ∑ x : Fin n, (if δ x a = j then
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0) =
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card := by
      calc
        ∑ x : Fin n, (if δ x a = j then
            (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0)
            = ∑ x : Fin n, ∑ p ∈ S,
                if δ x a = j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : δ x a = j
                · rw [if_pos hx, Finset.card_filter]
                  refine Finset.sum_congr rfl fun p _ => by simp [hx]
                · simp [hx]
        _ = ∑ p ∈ S, ∑ x : Fin n,
                if δ x a = j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ S,
                if OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [act_append, act_singleton]
              by_cases hpa : δ (OMA.S_sync_avoiding_word_2n_2.act δ w p) a = j
              · rw [if_pos hpa]
                rw [Finset.sum_eq_single (OMA.S_sync_avoiding_word_2n_2.act δ w p)]
                · simp [hpa]
                · intro x _ hne
                  simp [hne.symm]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ _))
              · rw [if_neg hpa]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxeq : OMA.S_sync_avoiding_word_2n_2.act δ w p = x
                · subst hxeq; simp [hpa]
                · simp [hxeq]
        _ = (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card := by
              rw [Finset.card_filter]
    calc
      ∑ x : Fin n, (if δ x a = j then
          ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) else 0)
          = ((∑ x : Fin n, if δ x a = j then
              (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0 : ℕ) : ℚ) := by
              push_cast
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
      _ = ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card : ℚ) := by
              exact_mod_cast hnat
  let L : ℕ → Submodule ℚ (Fin n → ℚ) :=
    fun i => Submodule.span ℚ { v : Fin n → ℚ | ∃ w : List (Fin k), w.length ≤ i ∧ v = row w }
  have hL_mono : ∀ i j : ℕ, i ≤ j → L i ≤ L j := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro v ⟨w, hw, rfl⟩
    exact ⟨w, le_trans hw hij, rfl⟩
  have hL_le_H : L t ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨w, hw, rfl⟩
    exact hHt w hw
  have hrow0_ne : row [] ≠ 0 := by
    intro hzero
    have hsum := row_sum_eq_card δ S []
    have hsum0 : ∑ j : Fin n, row [] j = 0 := by simp [hzero]
    have hcard0 : (S.card : ℚ) = 0 := by rw [← hsum]; exact hsum0
    have hS0 : S.card = 0 := by exact_mod_cast hcard0
    omega
  have hL0 : 1 ≤ Module.finrank ℚ (L 0) := by
    have hmem : row [] ∈ L 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
    have hle : Submodule.span ℚ {row []} ≤ L 0 := Submodule.span_le.mpr (by simp [hmem])
    have h1 : Module.finrank ℚ (Submodule.span ℚ {row []}) = 1 :=
      finrank_span_singleton hrow0_ne
    have hm := Submodule.finrank_mono hle
    omega
  have hstrict : ∀ i : ℕ, i < t → L i < L (i + 1) := by
    intro i hi
    apply lt_of_le_of_ne (hL_mono i (i + 1) (Nat.le_succ i))
    intro heq
    have hinv : ∀ a : Fin k, Submodule.map (T a) (L i) ≤ L i := by
      intro a
      have hstep : Submodule.map (T a) (L i) ≤ L (i + 1) := by
        rw [Submodule.map_le_iff_le_comap]
        refine Submodule.span_le.mpr ?_
        rintro v ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, hTrow w a]
        refine Submodule.subset_span ⟨w ++ [a], ?_, rfl⟩
        simp only [List.length_append, List.length_singleton]
        omega
      rwa [← heq] at hstep
    have hall : ∀ u : List (Fin k), row u ∈ L i := by
      intro u
      induction u using List.reverseRecOn with
      | nil => exact Submodule.subset_span ⟨[], Nat.zero_le i, rfl⟩
      | append_singleton u a ih =>
        rw [← hTrow u a]
        exact hinv a (Submodule.mem_map_of_mem ih)
    exact hout (hL_le_H (hL_mono i t (le_of_lt hi) (hall w_out)))
  have hgrow : ∀ i : ℕ, i ≤ t → i + 1 ≤ Module.finrank ℚ (L i) := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hfl := Submodule.finrank_lt_finrank_of_lt (hstrict i (by omega))
      have hprev := ih (by omega)
      omega
  exact le_trans (hgrow t le_rfl) (Submodule.finrank_mono hL_le_H)

private lemma quad_exists_proper_subset {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (hn : 4 ≤ n)
    (hreset : ∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w)
    (a : Fin k) (ha4 : (Finset.univ.image (fun p : Fin n => δ p a)).card = 4) :
    ∃ w : List (Fin k), w.length ≤ n - 3 ∧
      ((Finset.univ.image (fun p : Fin n => δ p a)).image (act δ (w ++ [a]))).card ≤ 3 := by
  classical
  let S := Finset.univ.image (fun p : Fin n => δ p a)
  have hS4 : S.card = 4 := ha4
  have hex_four : ∃ s0 s1 s2 s3 : Fin n,
      s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 ∧ S = {s0, s1, s2, s3} := by
    have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases h1 with ⟨s0, hs0⟩
    have hc1 : (S.erase s0).card = 3 := by rw [Finset.card_erase_of_mem hs0]; omega
    rcases Finset.card_pos.mp (by omega : 0 < (S.erase s0).card) with ⟨s1, hs1⟩
    have hs10 : s1 ≠ s0 := (Finset.mem_erase.mp hs1).1
    have hs1S : s1 ∈ S := (Finset.mem_erase.mp hs1).2
    have hc2 : ((S.erase s0).erase s1).card = 2 := by rw [Finset.card_erase_of_mem hs1]; omega
    rcases Finset.card_pos.mp (by omega : 0 < ((S.erase s0).erase s1).card) with ⟨s2, hs2⟩
    have hs21 : s2 ≠ s1 := (Finset.mem_erase.mp hs2).1
    have hs20 : s2 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2).2).1
    have hs2S : s2 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hs2).2).2
    have hc3 : (((S.erase s0).erase s1).erase s2).card = 1 := by
      rw [Finset.card_erase_of_mem hs2]; omega
    rcases Finset.card_eq_one.mp hc3 with ⟨s3, hs3eq⟩
    have hs3 : s3 ∈ ((S.erase s0).erase s1).erase s2 := by rw [hs3eq]; exact Finset.mem_singleton_self s3
    have hs32 : s3 ≠ s2 := (Finset.mem_erase.mp hs3).1
    have hs31 : s3 ≠ s1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs3).2).1
    have hs30 : s3 ≠ s0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs3).2).2).1
    have hs3S : s3 ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hs3).2).2).2
    refine ⟨s0, s1, s2, s3, hs10.symm, hs20.symm, hs30.symm, hs21.symm, hs31.symm, hs32.symm, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h0 : x = s0
      · exact Or.inl h0
      · by_cases h1' : x = s1
        · exact Or.inr (Or.inl h1')
        · by_cases h2' : x = s2
          · exact Or.inr (Or.inr (Or.inl h2'))
          · have hmem : x ∈ ((S.erase s0).erase s1).erase s2 :=
              Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_erase.mpr ⟨h0, hx⟩⟩⟩
            rw [hs3eq, Finset.mem_singleton] at hmem
            exact Or.inr (Or.inr (Or.inr hmem))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  rcases hex_four with ⟨s0, s1, s2, s3, h01, h02, h03, h12, h13, h23, hSeq⟩
  let F : Fin n → Finset (Fin n) := fun s => Finset.univ.filter (fun p => δ p a = s)
  have hF_ne : ∀ s ∈ S, (F s).Nonempty := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, rfl⟩⟩
  rcases hF_ne s1 (by rw [hSeq]; simp) with ⟨p1, hp1⟩
  rcases hF_ne s2 (by rw [hSeq]; simp) with ⟨p2, hp2⟩
  rcases hF_ne s3 (by rw [hSeq]; simp) with ⟨p3, hp3⟩
  let H1 : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ p ∈ F s1, v p = ∑ p ∈ F s0, v p }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv] }
  let H2 : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ p ∈ F s1, v p = ∑ p ∈ F s0, v p ∧
        ∑ p ∈ F s2, v p = ∑ p ∈ F s0, v p }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        exact ⟨by rw [hv.1], by rw [hv.2]⟩ }
  let H3 : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ p ∈ F s1, v p = ∑ p ∈ F s0, v p ∧
        ∑ p ∈ F s2, v p = ∑ p ∈ F s0, v p ∧
        ∑ p ∈ F s3, v p = ∑ p ∈ F s0, v p }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2.1, hv.2.1], by linarith [hu.2.2, hv.2.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        exact ⟨by rw [hv.1], by rw [hv.2.1], by rw [hv.2.2]⟩ }
  have hsingle : ∀ (s t : Fin n) (p : Fin n), p ∈ F s →
      ∑ x ∈ F t, (Pi.single p (1 : ℚ) : Fin n → ℚ) x = if s = t then 1 else 0 := by
    intro s t p hp
    have hpa : δ p a = s := (Finset.mem_filter.mp hp).2
    by_cases hst : s = t
    · subst hst
      rw [if_pos rfl, Finset.sum_eq_single p]
      · simp
      · intro x _ hne; simp [hne]
      · intro hnot; exact False.elim (hnot hp)
    · rw [if_neg hst]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxa : δ x a = t := (Finset.mem_filter.mp hx).2
      have hne : x ≠ p := fun h => hst (by rw [← hpa, ← h, hxa])
      simp [hne]
  have hH1_lt : H1 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (Pi.single p1 (1 : ℚ) : Fin n → ℚ) ∈ H1 := by rw [htop]; trivial
    have heq : ∑ x ∈ F s1, (Pi.single p1 (1 : ℚ) : Fin n → ℚ) x =
        ∑ x ∈ F s0, (Pi.single p1 (1 : ℚ) : Fin n → ℚ) x := hmem
    rw [hsingle s1 s1 p1 hp1, hsingle s1 s0 p1 hp1, if_pos rfl, if_neg h01.symm] at heq
    norm_num at heq
  have hH2_lt : H2 < H1 := by
    apply lt_of_le_of_ne (fun _ hv => hv.1)
    intro heq
    have hmem1 : (Pi.single p2 (1 : ℚ) : Fin n → ℚ) ∈ H1 := by
      change ∑ x ∈ F s1, (Pi.single p2 (1 : ℚ) : Fin n → ℚ) x =
        ∑ x ∈ F s0, (Pi.single p2 (1 : ℚ) : Fin n → ℚ) x
      rw [hsingle s2 s1 p2 hp2, hsingle s2 s0 p2 hp2, if_neg h12.symm, if_neg h02.symm]
    have hmem2 : (Pi.single p2 (1 : ℚ) : Fin n → ℚ) ∈ H2 := by rw [heq]; exact hmem1
    have h2 : ∑ x ∈ F s2, (Pi.single p2 (1 : ℚ) : Fin n → ℚ) x =
        ∑ x ∈ F s0, (Pi.single p2 (1 : ℚ) : Fin n → ℚ) x := hmem2.2
    rw [hsingle s2 s2 p2 hp2, hsingle s2 s0 p2 hp2, if_pos rfl, if_neg h02.symm] at h2
    norm_num at h2
  have hH3_lt : H3 < H2 := by
    apply lt_of_le_of_ne (fun _ hv => ⟨hv.1, hv.2.1⟩)
    intro heq
    have hmem2 : (Pi.single p3 (1 : ℚ) : Fin n → ℚ) ∈ H2 := by
      refine ⟨?_, ?_⟩
      · change ∑ x ∈ F s1, (Pi.single p3 (1 : ℚ) : Fin n → ℚ) x =
          ∑ x ∈ F s0, (Pi.single p3 (1 : ℚ) : Fin n → ℚ) x
        rw [hsingle s3 s1 p3 hp3, hsingle s3 s0 p3 hp3, if_neg h13.symm, if_neg h03.symm]
      · change ∑ x ∈ F s2, (Pi.single p3 (1 : ℚ) : Fin n → ℚ) x =
          ∑ x ∈ F s0, (Pi.single p3 (1 : ℚ) : Fin n → ℚ) x
        rw [hsingle s3 s2 p3 hp3, hsingle s3 s0 p3 hp3, if_neg h23.symm, if_neg h03.symm]
    have hmem3 : (Pi.single p3 (1 : ℚ) : Fin n → ℚ) ∈ H3 := by rw [heq]; exact hmem2
    have h3 : ∑ x ∈ F s3, (Pi.single p3 (1 : ℚ) : Fin n → ℚ) x =
        ∑ x ∈ F s0, (Pi.single p3 (1 : ℚ) : Fin n → ℚ) x := hmem3.2.2
    rw [hsingle s3 s3 p3 hp3, hsingle s3 s0 p3 hp3, if_pos rfl, if_neg h03.symm] at h3
    norm_num at h3
  have hfin3 : Module.finrank ℚ H3 ≤ n - 3 := by
    have f3 := Submodule.finrank_lt_finrank_of_lt hH3_lt
    have f2 := Submodule.finrank_lt_finrank_of_lt hH2_lt
    have f1 : Module.finrank ℚ H1 < n := by
      simpa [finrank_top, Module.finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt hH1_lt
    omega
  rcases hreset with ⟨wr, r, hr⟩
  have hwr_out : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ wr p = j)).card : ℚ)) ∉ H3 := by
    intro hmem
    have hrow_r : ∀ j : Fin n,
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ wr p = j)).card : ℚ) =
        if r = j then 4 else 0 := by
      intro j
      by_cases hj : r = j
      · subst hj
        rw [if_pos rfl]
        have hf : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ wr p = r) = S := by
          rw [Finset.filter_eq_self]
          intro p _; exact hr p
        rw [hf, hS4]
        norm_num
      · rw [if_neg hj]
        have hf : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ wr p = j) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro p _; rw [hr p]; exact hj
        rw [hf]; simp
    have hsumF : ∀ s : Fin n,
        ∑ x ∈ F s, ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ wr p = x)).card : ℚ) =
        if δ r a = s then 4 else 0 := by
      intro s
      have hconv : ∑ x ∈ F s, ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ wr p = x)).card : ℚ) =
          ∑ x ∈ F s, if r = x then (4 : ℚ) else 0 :=
        Finset.sum_congr rfl fun x _ => hrow_r x
      rw [hconv]
      by_cases hrs : δ r a = s
      · rw [if_pos hrs, Finset.sum_eq_single r]
        · simp
        · intro x _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrs⟩))
      · rw [if_neg hrs]
        refine Finset.sum_eq_zero fun x hx => ?_
        have hne : r ≠ x := fun h => hrs (by rw [h]; exact (Finset.mem_filter.mp hx).2)
        simp [hne]
    have hmemS : δ r a ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    rw [hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmemS
    have e1 := hmem.1
    have e2 := hmem.2.1
    have e3 := hmem.2.2
    rw [hsumF s1, hsumF s0] at e1
    rw [hsumF s2, hsumF s0] at e2
    rw [hsumF s3, hsumF s0] at e3
    rcases hmemS with h0 | h1 | h2 | h3
    · rw [h0, if_pos rfl, if_neg h01] at e1; norm_num at e1
    · rw [h1, if_pos rfl, if_neg h01.symm] at e1; norm_num at e1
    · rw [h2, if_pos rfl, if_neg h02.symm] at e2; norm_num at e2
    · rw [h3, if_pos rfl, if_neg h03.symm] at e3; norm_num at e3
  have hex_w : ∃ w : List (Fin k), w.length ≤ n - 3 ∧
      (fun j : Fin n =>
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)) ∉ H3 := by
    by_contra hall
    push Not at hall
    have hbound := row_span_finrank_bound δ S (by omega) H3 wr hwr_out (n - 3) hall
    omega
  rcases hex_w with ⟨w, hwlen, hwout⟩
  refine ⟨w, hwlen, ?_⟩
  by_contra hge4
  have hcard4 : (S.image (act δ (w ++ [a]))).card = 4 := by
    have hle : (S.image (act δ (w ++ [a]))).card ≤ S.card := Finset.card_image_le
    dsimp only [S] at hle hS4 ⊢
    omega
  have himg_eq : S.image (act δ (w ++ [a])) = S := by
    have hsub : S.image (act δ (w ++ [a])) ⊆ S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      rw [act_append, act_singleton]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hfib_one : ∀ s ∈ S,
      ∑ x ∈ F s, ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) = 1 := by
    intro s hs
    have hfib_nat : ∑ x ∈ F s, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card =
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = s)).card := by
      calc
        ∑ x ∈ F s, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card
            = ∑ x ∈ F s, ∑ p ∈ S, if OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => Finset.card_filter _ _
        _ = ∑ p ∈ S, ∑ x ∈ F s, if OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ S, if OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = s then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [act_append, act_singleton]
              by_cases hpa : δ (OMA.S_sync_avoiding_word_2n_2.act δ w p) a = s
              · rw [if_pos hpa, Finset.sum_eq_single (OMA.S_sync_avoiding_word_2n_2.act δ w p)]
                · simp
                · intro x _ hne; simp [hne.symm]
                · intro hnot
                  exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa⟩))
              · rw [if_neg hpa]
                refine Finset.sum_eq_zero fun x hx => ?_
                have hne : OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ x :=
                  fun h => hpa (by rw [h]; exact (Finset.mem_filter.mp hx).2)
                simp [hne]
        _ = (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = s)).card := by
              rw [Finset.card_filter]
    have h1 := row_eq_indicator_of_card_image δ S (w ++ [a]) (by omega) s
    rw [himg_eq, if_pos hs] at h1
    rw [← Nat.cast_sum, hfib_nat, h1]
  apply hwout
  refine ⟨?_, ?_, ?_⟩
  · change ∑ x ∈ F s1, _ = ∑ x ∈ F s0, _
    rw [hfib_one s1 (by rw [hSeq]; simp), hfib_one s0 (by rw [hSeq]; simp)]
  · change ∑ x ∈ F s2, _ = ∑ x ∈ F s0, _
    rw [hfib_one s2 (by rw [hSeq]; simp), hfib_one s0 (by rw [hSeq]; simp)]
  · change ∑ x ∈ F s3, _ = ∑ x ∈ F s0, _
    rw [hfib_one s3 (by rw [hSeq]; simp), hfib_one s0 (by rw [hSeq]; simp)]



-- End of adapted rank-four lemmas.

private lemma collect {k : ℕ} (δ : Aut 7 k) (r : Fin 7)
    (join : ∀ x y, ∃ w, act δ w x = r ∧ act δ w y = r)
    (S : Finset (Fin 7)) : ∃ w, ∀ x ∈ S, act δ w x = r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | @insert x S _ ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨v,hv,h⟩ := join (act δ u x) r
    refine ⟨u ++ v,fun y hy => ?_⟩
    rw [act_append]
    rcases Finset.mem_insert.mp hy with rfl|mem
    · exact hv
    rw [hu y mem]
    exact h

-- Enumerate all legal letters. Escape of off-diagonal cuts makes
-- every pair jointly routable to every diagonal.
private lemma realize (G : (Fin 7 → Fin 7) → Prop)
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, G f ∧ (f p.1, f p.2) ∉ C) :
    ∃ (k : ℕ) (δ : Aut 7 k), Strong δ ∧ (∃ v, Reset δ v) ∧
      ∀ f, G f ↔ ∃ a, f = fun x => δ x a := by
  classical
  let k := Fintype.card {f // G f}
  let e : {f // G f} ≃ Fin k := Fintype.equivFin _
  let δ : Aut 7 k := fun x a => (e.symm a).val x
  have mem (f) : G f ↔ ∃ a, f = fun x => δ x a := by
    constructor
    · intro h
      exact ⟨e ⟨f,h⟩,by simp [δ]⟩
    rintro ⟨a,rfl⟩
    exact (e.symm a).property
  have go (r x y : Fin 7) : ∃ w, act δ w x = r ∧ act δ w y = r := by
    let C := Finset.univ.filter (fun p : Fin 7 × Fin 7 =>
      ∃ w, act δ w x = p.1 ∧ act δ w y = p.2)
    have ne : C.Nonempty :=
      ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,[],rfl,rfl⟩⟩
    suffices h : (r,r) ∈ C from (Finset.mem_filter.mp h).2
    by_contra no
    obtain ⟨p,hp,f,hf,out⟩ := cuts r C ne no
    obtain ⟨w,wx,wy⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨a,rfl⟩ := (mem _).1 hf
    exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w ++ [a],
      by rw [act_append,wx];rfl,by rw [act_append,wy];rfl⟩)
  obtain ⟨v,hv⟩ := collect δ 0 (go 0) Finset.univ
  refine ⟨k,δ,?_,⟨v,0,fun x => hv x (Finset.mem_univ _)⟩,mem⟩
  intro x y
  obtain ⟨w,h,_⟩ := go y x x
  exact ⟨w,h⟩

section Seven
variable {k : ℕ} (δ : Aut 7 k) (d : Finset (Fin 7) → ℕ)

private lemma steps (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (w : List (Fin k)) (X : Finset (Fin 7)) :
    d X ≤ w.length + d (X.image (act δ w)) := by
  induction w generalizing X with
  | nil =>
    change d X ≤ 0 + d (X.image id)
    simp
  | cons a w ih =>
    have h := ih (X.image (fun p => δ p a))
    rw [Finset.image_image] at h
    change d (X.image (fun p => δ p a)) ≤ w.length + d (X.image (act δ (a::w))) at h
    have := step a X
    rw [List.length_cons]
    omega

-- A strongly connected graph grows any nonempty reachable ball by
-- at least one point per step, until all seven points are reached.
private lemma grow (hs : Strong δ) (X : Finset (Fin 7)) (ne : X.Nonempty)
    (r : ℕ) (Y : Finset (Fin 7))
    (inside : ∀ x ∈ X, ∀ w : List (Fin k), w.length ≤ r → act δ w x ∈ Y) :
    min 7 (X.card + r) ≤ Y.card := by
  classical
  induction r generalizing Y with
  | zero =>
    rw [Nat.add_zero]
    exact le_trans (min_le_right _ _) (Finset.card_le_card fun x h => inside x h [] le_rfl)
  | succ r ih =>
    by_cases top : Y = Finset.univ
    · rw [top,Finset.card_univ,Fintype.card_fin]
      exact min_le_left _ _
    let Z := Y.filter (fun p => ∀ a, δ p a ∈ Y)
    have lt : Z.card < Y.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _,?_⟩
      intro sub
      obtain ⟨x,hx⟩ := ne
      have inv (w : List (Fin k)) (y) (hy : y ∈ Y) : act δ w y ∈ Y := by
        induction w generalizing y with
        | nil => exact hy
        | cons a w rec => exact rec _ ((Finset.mem_filter.mp (sub hy)).2 a)
      apply top
      apply Finset.eq_univ_of_forall
      intro y
      obtain ⟨w,hw⟩ := hs x y
      rw [← hw]
      exact inv w x (inside x hx [] (Nat.zero_le _))
    have lo := ih Z (by
      intro x hx w hw
      refine Finset.mem_filter.mpr ⟨inside x hx w (by omega),fun a => ?_⟩
      have h := inside x hx (w ++ [a]) (by simp;omega)
      rw [act_append,act_singleton] at h
      exact h)
    omega

private lemma two_triples (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (a : Fin k) (S : Finset (Fin 7)) (e : S = Finset.univ.image (fun p => δ p a))
    (size : S.card = 4) :
    ∃ C C' : Finset (Fin 7), C ⊆ S ∧ C' ⊆ S ∧ C.card = 3 ∧ C'.card = 3 ∧
      C ≠ C' ∧ 7 ≤ d C ∧ 4 ≤ d C' := by
  classical
  have high : 12 ≤ d S := by
    have h := step a Finset.univ
    rw [← e] at h
    omega
  let f := fun x => δ x a
  let ret := fun (X : Finset (Fin 7)) (w : List (Fin k)) =>
    (X.image (act δ w)).image f
  have ret_in (X w) : ret X w ⊆ S := by
    rw [e]
    exact Finset.image_mono f (Finset.subset_univ _)
  have cost (X w) : d X ≤ w.length + 1 + d (ret X w) := by
    have h := steps δ d step w X
    have h' : d (X.image (act δ w)) ≤ 1 + d (ret X w) := step a _
    omega
  have pick (X) (_inc : X ⊆ S) (lt : X.card ≤ 3) (rich : 4 ≤ d X) :
      X.card = 3 := by
    by_contra bad
    have := pair X (by omega)
    omega
  obtain ⟨w,hw,small⟩ := quad_exists_proper_subset δ (by decide) hr a (e ▸ size)
  let C := ret S w
  have card : C.card ≤ 3 := by
    unfold C ret
    rw [Finset.image_image]
    have ee : act δ (w ++ [a]) = f ∘ act δ w := by
      funext x;rw [act_append];rfl
    rw [← ee,e]
    exact small
  have cs : C ⊆ S := ret_in _ _
  have dc : 7 ≤ d C := by
    have h : d S ≤ w.length + 1 + d C := cost _ _
    omega
  have cc := pick _ cs card (by omega)
  by_contra nope
  have unique (X) (inc : X ⊆ S) (lt : X.card ≤ 3) (rich : 4 ≤ d X) : X = C := by
    by_contra ne
    exact nope ⟨C,X,cs,inc,cc,pick X inc lt rich,Ne.symm ne,dc,rich⟩
  have back (v : List (Fin k)) (lv : v.length + 5 ≤ d C) : ret C v = C := by
    apply unique _ (ret_in _ _)
    · exact le_trans Finset.card_image_le (le_trans Finset.card_image_le cc.le)
    have := cost C v
    omega
  let Y := Finset.univ.filter (fun x => f x ∈ C)
  have cy (r) (le : r + 5 ≤ d C) : min 7 (C.card+r) ≤ Y.card := by
    apply grow δ hs C (Finset.card_pos.mp (by omega))
    intro x hx v lv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have mem : f (act δ v x) ∈ ret C v :=
      Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx)
    rwa [back v (by omega)] at mem
  obtain ⟨z,zs,zc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show C.card < S.card by omega)
  have eq : insert z C = S :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset zs cs)
      (by rw [Finset.card_insert_of_notMem zc,cc,size])
  let Z := Finset.univ.filter (fun x => f x = z)
  have sum : Y.card + Z.card ≤ 7 := by
    have dis : Disjoint Y Z := by
      apply Finset.disjoint_left.mpr
      intro x yx zx
      have h := (Finset.mem_filter.mp yx).2
      rw [(Finset.mem_filter.mp zx).2] at h
      exact zc h
    rw [← Finset.card_union_of_disjoint dis]
    exact (Finset.card_le_univ _).trans (by simp)
  have c8 : d C ≤ 8 := by
    by_contra! big
    have h := cy 4 (by omega)
    have mem : z ∈ Finset.univ.image f := e ▸ zs
    obtain ⟨p,hp,hz⟩ := Finset.mem_image.mp mem
    have : 0 < Z.card := Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hz⟩⟩
    omega
  have z3 : 3 ≤ Z.card := by
    have h := grow δ hs {z} (Finset.singleton_nonempty _) 2 Z (by
      intro p hp v lv
      rw [Finset.mem_singleton.mp hp]
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      have full : ret S v = S := by
        by_contra ne
        have lt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨ret_in S v,ne⟩)
        have hv := cost S v
        have := unique _ (ret_in S v) (by omega) (by omega)
        rw [this] at hv
        omega
      have backC := back v (by omega)
      have expand : ret S v = insert (f (act δ v z)) (ret C v) := by
        unfold ret
        rw [← eq,Finset.image_insert,Finset.image_insert]
      rw [full,backC] at expand
      have mem : z ∈ insert (f (act δ v z)) C := expand ▸ zs
      exact ((Finset.mem_insert.mp mem).resolve_right zc).symm)
    simpa using h
  have := cy 2 (by omega)
  omega

variable (q : Fin 7)

private lemma routing (hs : Strong δ) :
    ∃ ρ : Fin 7 → ℕ,
      (∀ x w, act δ w x = q → ρ x ≤ List.length w) ∧
      (∀ x, ∃ w, act δ w x = q ∧ w.length = ρ x) := by
  classical
  have ex (x : Fin 7) : ∃ l : ℕ, ∃ w, act δ w x = q ∧ w.length = l := by
    obtain ⟨w,hw⟩ := hs x q
    exact ⟨_,w,hw,rfl⟩
  exact ⟨fun x => Nat.find (ex x),
    fun x w e => Nat.find_min' (ex x) ⟨w,e,rfl⟩,fun x => Nat.find_spec (ex x)⟩

private lemma escape (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (X) (small : d X < 13) :
    ∃ w, w.length = d X ∧ q ∉ X.image (act δ w) := by
  generalize h : d X = l at *
  induction l generalizing X with
  | zero =>
    refine ⟨[],rfl,?_⟩
    change q ∉ X.image id
    rw [Finset.image_id]
    exact (zero X).1 h
  | succ l ih =>
    obtain ⟨a,e⟩ := drop X (by omega) (by omega)
    obtain ⟨w,hw,out⟩ := ih _ (show d (X.image (fun p => δ p a)) = l by omega) (by omega)
    rw [Finset.image_image] at out
    exact ⟨a :: w,by rw [List.length_cons,hw],out⟩

-- A rank-four full image S has two expensive triples, which meet
-- in a pair needing exactly three steps. A shortest such word
-- sends the two remaining points to q along disjoint geodesics.
private lemma rigid (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (ρ : Fin 7 → ℕ)
    (least : ∀ x w, act δ w x = q → ρ x ≤ List.length w)
    (reach : ∀ x, ∃ w, act δ w x = q ∧ w.length = ρ x)
    (a : Fin k) (S : Finset (Fin 7)) (e : S = Finset.univ.image (fun p => δ p a))
    (size : S.card = 4) :
    (∃ x y z : Fin 7, x ≠ q ∧ y ≠ z ∧ S = {q,x,y,z} ∧
      d {q,x} = 3 ∧ ρ y = 3 ∧ ρ z = 3) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      ∃ u v : Fin 7, u ≠ v ∧ ρ u = i ∧ ρ v = i) ∧
    ∃ T : Finset (Fin 7), T.card = 3 ∧ d T = 9 := by
  classical
  obtain ⟨C,D,cs,ds,cc,dc,cd,rich,dear⟩ :=
    two_triples δ d hs hr step top pair a S e size
  have high : 12 ≤ d S := by
    have h := step a Finset.univ
    rw [← e] at h
    omega
  have inj (w : List (Fin k)) (le : w.length ≤ 2) : Set.InjOn (act δ w) (S : Set (Fin 7)) := by
    apply Finset.card_image_iff.mp
    have h := steps δ d step w S
    have l : (S.image (act δ w)).card ≤ S.card := Finset.card_image_le
    by_contra ne
    have := tri (S.image (act δ w)) (by omega)
    omega
  have ex (X : Finset (Fin 7)) (sub : X ⊆ S) (card : X.card = 3) :
      ∃ p ∈ S, p ∉ X ∧ S = insert p X := by
    obtain ⟨p,hp,hp'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show X.card < S.card by omega)
    exact ⟨p,hp,hp',(Finset.eq_of_subset_of_card_le (Finset.insert_subset hp sub)
      (by rw [Finset.card_insert_of_notMem hp',card,size])).symm⟩
  obtain ⟨z,zs,zc,ez⟩ := ex C cs cc
  obtain ⟨y,ys,yd,ey⟩ := ex D ds dc
  have yz : y ≠ z := by
    intro eq
    apply cd
    subst y
    exact (show S.erase z = C by rw [ez,Finset.erase_insert zc]).symm.trans
      (by rw [ey,Finset.erase_insert yd])
  have yc : y ∈ C := (Finset.mem_insert.mp (ez ▸ ys : y ∈ insert z C)).resolve_left yz
  have zd : z ∈ D := (Finset.mem_insert.mp (ey ▸ zs : z ∈ insert y D)).resolve_left yz.symm
  let P := C.erase y
  have pc : P.card = 2 := by rw [show P = C.erase y from rfl,Finset.card_erase_of_mem yc,cc]
  have cy : C = insert y P := (Finset.insert_erase yc).symm
  have dz : D = insert z P := by
    have eq := congrArg (fun U : Finset (Fin 7) => U.erase y) (ey.symm.trans ez)
    change (insert y D).erase y = (insert z C).erase y at eq
    rwa [Finset.erase_insert yd,Finset.erase_insert_of_ne yz.symm] at eq
  have ps : P ⊆ S := (Finset.erase_subset _ _).trans cs
  have yn : y ∉ P := Finset.notMem_erase _ _
  have zn : z ∉ P := fun h => zc (Finset.mem_of_mem_erase h)
  have pp := pair P pc.le
  obtain ⟨w,wl,miss⟩ := escape δ d q zero drop P (by omega)
  have hit (p : Fin 7) (hp : 4 ≤ d (insert p P)) : act δ w p = q := by
    have bound := steps δ d step w (insert p P)
    have has : q ∈ (insert p P).image (act δ w) := by
      by_contra no
      have := (zero _).2 no
      omega
    rw [Finset.image_insert] at has
    exact ((Finset.mem_insert.mp has).resolve_right miss).symm
  have hy := hit y (by rw [← cy];omega)
  have hz := hit z (by rw [← dz];omega)
  have eq3 : d P = 3 := by
    by_contra low
    exact yz (inj w (by omega) ys zs (hy.trans hz.symm))
  have far (p : Fin 7) (pS : p ∈ S) (out : p ∉ P) (hp : act δ w p = q) :
      ρ p = 3 := by
    have h := least p w hp
    by_contra ne
    obtain ⟨v,hv,lv⟩ := reach p
    have seen : q ∈ P.image (act δ v) := by
      by_contra no
      have := (zero _).2 no
      have := steps δ d step v P
      omega
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp seen
    exact out ((inj v (by omega) (ps hi) pS (eq.trans hv.symm)) ▸ hi)
  have ry := far y ys yn hy
  have rz := far z zs zn hz
  have qp : q ∈ P := by
    by_contra missP
    have := (zero _).2 missP
    omega
  obtain ⟨x,xx⟩ := Finset.card_eq_one.mp (show (P.erase q).card = 1 by
    rw [Finset.card_erase_of_mem qp,pc])
  have pe : P = {q,x} := by rw [← xx,Finset.insert_erase qp]
  have xq : x ≠ q := by
    intro eq
    rw [pe,eq] at pc
    simp at pc
  refine ⟨⟨x,y,z,xq,yz,?_,pe ▸ eq3,ry,rz⟩,?_,?_⟩
  · rw [ez,cy,pe]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  · intro i lo hi
    let v := w.take (3-i)
    have len : v.length = 3-i := by unfold v;rw [List.length_take];omega
    have rho (p) (h : ρ p = 3) (eq : act δ w p = q) : ρ (act δ v p) = i := by
      have up := least _ (w.drop (3-i)) (show act δ (w.drop (3-i)) (act δ v p) = q by
        rw [← act_append];unfold v;rw [List.take_append_drop,eq])
      rw [List.length_drop] at up
      obtain ⟨b,bq,bl⟩ := reach (act δ v p)
      have low := least p (v ++ b) (by rw [act_append,bq])
      rw [List.length_append] at low
      omega
    exact ⟨_,_,fun h => yz (inj v (by omega) ys zs h),rho y ry hy,rho z rz hz⟩
  · let T := S.image (act δ w)
    have le : T.card ≤ 3 := by
      unfold T
      rw [ez,cy,Finset.image_insert,Finset.image_insert,hy,hz,Finset.insert_idem]
      have h : (P.image (act δ w)).card ≤ P.card := Finset.card_image_le
      have := Finset.card_insert_le q (P.image (act δ w))
      omega
    have c : d S ≤ w.length + d T := steps δ d step w S
    have := tri T le
    have three : T.card = 3 := by
      by_contra ne
      have := pair T (by omega)
      omega
    exact ⟨T,three,by omega⟩


private lemma layers (ρ : Fin 7 → ℕ) (rq : ρ q = 0)
    (many : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      ∃ u v : Fin 7, u ≠ v ∧ ρ u = i ∧ ρ v = i) :
    (∀ i : ℕ, 1 ≤ i → i ≤ 3 → (Finset.univ.filter (fun p => ρ p = i)).card = 2) ∧
    (∀ p, ρ p ≤ 3) := by
  let L := fun i => Finset.univ.filter (fun p => ρ p = i)
  have ge (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3) : 2 ≤ (L i).card := by
    obtain ⟨x,y,ne,hx,hy⟩ := many i lo hi
    have sub : ({x,y} : Finset (Fin 7)) ⊆ L i :=
      Finset.insert_subset (by simp [L,hx]) (Finset.singleton_subset_iff.mpr (by simp [L,hy]))
    exact (Finset.card_pair ne).symm.le.trans (Finset.card_le_card sub)
  have dis (i j : ℕ) (ne : i ≠ j) : Disjoint (L i) (L j) := by
    apply Finset.disjoint_left.mpr
    intro p h g
    exact ne ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp g).2)
  have g1 := ge 1 (by decide) (by decide)
  have g2 := ge 2 (by decide) (by decide)
  have g3 := ge 3 (by decide) (by decide)
  let U := insert q (L 1 ∪ L 2 ∪ L 3)
  have card : U.card = (L 1).card + (L 2).card + (L 3).card + 1 := by
    unfold U
    rw [Finset.card_insert_of_notMem (by simp [L,rq]),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨dis 1 3 (by decide),dis 2 3 (by decide)⟩),
      Finset.card_union_of_disjoint (dis 1 2 (by decide))]
  have ub : U.card ≤ 7 := (Finset.card_le_univ _).trans (by simp)
  constructor
  · intro i lo hi
    change (L i).card = 2
    rcases (show i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl <;> omega
  · have full : U = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        rw [Finset.card_univ,Fintype.card_fin]; omega)
    intro p
    have hp : p ∈ U := full.symm ▸ Finset.mem_univ p
    simp only [U,L,Finset.mem_insert,Finset.mem_union,Finset.mem_filter,
      Finset.mem_univ,true_and] at hp
    rcases hp with rfl|((h|h)|h) <;> omega

private lemma summary4
    (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (moves : ∀ a, δ q a ≠ q → (Finset.univ.filter (fun p => δ p a ≠ q)).card ≤ 5)
    (move : ∃ a, δ q a ≠ q)
    (letter : ∃ a, (Finset.univ.image (fun p => δ p a)).card = 4) :
    ∃ (ρ : Fin 7 → ℕ) (x t : Fin 7),
      (∀ p, ρ p = 0 ↔ p = q) ∧ (∀ p, ρ p ≤ 3) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ 3 → (Finset.univ.filter (fun p => ρ p = i)).card = 2) ∧
      (∀ p, ρ p = 1 ↔ p = x ∨ p = t) ∧
      d {q,x} = 3 ∧ d {q,t} = 2 ∧
      (∃ T : Finset (Fin 7), T.card = 3 ∧ d T = 9) ∧
      (∀ x w, act δ w x = q → ρ x ≤ List.length w) ∧
      (∀ x, ∃ w, act δ w x = q ∧ w.length = ρ x) ∧
      (∀ a p, ρ p ≤ 1 + ρ (δ p a)) ∧
      (∀ a, δ q a ≠ q → ∀ p, δ p a = q ↔ ρ p = 1) ∧
      (∀ a, (Finset.univ.image (fun p => δ p a)).card = 4 →
        Finset.univ.image (fun p => δ p a) =
          insert q (insert x (Finset.univ.filter (fun p => ρ p = 3)))) := by
  classical
  obtain ⟨ρ,least,reach⟩ := routing δ q hs
  have rq : ρ q = 0 := Nat.eq_zero_of_le_zero (least q [] rfl)
  have rz (p) : ρ p = 0 ↔ p = q := by
    constructor
    · intro e
      obtain ⟨w,h,l⟩ := reach p
      rw [List.length_eq_zero_iff.mp (l.trans e)] at h
      exact h
    rintro rfl;exact rq
  have edge (a p) : ρ p ≤ 1 + ρ (δ p a) := by
    obtain ⟨w,h,l⟩ := reach (δ p a)
    have le := least p (a :: w) h
    rw [List.length_cons,l,add_comm] at le
    exact le
  obtain ⟨a,sz⟩ := letter
  have form := rigid δ d q hs hr step top zero pair tri drop ρ least reach
  obtain ⟨⟨x,y,z,xq,yz,_,dx,_,_⟩,many,T⟩ := form a _ rfl sz
  obtain ⟨counts,cap⟩ := layers q ρ rq many
  have fibers (b) (mv : δ q b ≠ q) (p) : δ p b = q ↔ ρ p = 1 := by
    let B := Finset.univ.filter (fun i => δ i b = q)
    let L := Finset.univ.filter (fun i => ρ i = 1)
    have sub : B ⊆ L := by
      intro i hi
      have e := (Finset.mem_filter.mp hi).2
      have ne : i ≠ q := fun h => mv (h ▸ e)
      have h := edge b i
      rw [e,rq] at h
      have := mt (rz i).mp ne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have ce : Bᶜ = Finset.univ.filter (fun i => δ i b ≠ q) := by ext; simp [B]
    have lo : 2 ≤ B.card := by
      have h := moves b mv
      rw [← ce,Finset.card_compl,Fintype.card_fin] at h
      omega
    have eq := Finset.eq_of_subset_of_card_le sub
      ((counts 1 (by decide) (by decide)).le.trans lo)
    have := Finset.ext_iff.mp eq p
    simpa [B,L] using this
  obtain ⟨m,mq⟩ := move
  have seen (X : Finset (Fin 7)) (h : 2 ≤ d X) : q ∈ X.image (fun p => δ p m) := by
    by_contra no
    have := (zero _).2 no
    have := step m X
    omega
  have first (p) (h : 2 ≤ d {q,p}) : ρ p = 1 := by
    apply (fibers m mq _).mp
    have mem := seen _ h
    rw [Finset.image_insert,Finset.image_singleton,Finset.mem_insert,
      Finset.mem_singleton] at mem
    exact (mem.resolve_left mq.symm).symm
  obtain ⟨b,db⟩ := drop {q,x} (by omega) (by omega)
  let X := ({q,x} : Finset (Fin 7)).image (fun p => δ p b)
  have dX : d X = 2 := by unfold X; omega
  have qX : q ∈ X := by
    by_contra no
    have := (zero _).2 no
    omega
  obtain ⟨t,ht,et⟩ := Finset.mem_image.mp (seen X (by omega))
  have tq : t ≠ q := fun e => mq (e ▸ et)
  have eq : ({q,t} : Finset (Fin 7)) = X := by
    apply Finset.eq_of_subset_of_card_le
      (Finset.insert_subset qX (Finset.singleton_subset_iff.mpr ht))
    rw [Finset.card_pair tq.symm]
    exact Finset.card_image_le.trans (Finset.card_pair xq.symm).le
  have dt : d {q,t} = 2 := eq ▸ dX
  have xt : x ≠ t := by intro e;rw [e] at dx;omega
  have one (p) : ρ p = 1 ↔ p = x ∨ p = t := by
    have e : ({x,t} : Finset (Fin 7)) = Finset.univ.filter (fun i => ρ i = 1) := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first x (by omega)⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,first t dt.ge⟩))
      rw [Finset.card_pair xt,counts 1 (by decide) (by decide)]
    simpa using (Finset.ext_iff.mp e.symm p)
  refine ⟨ρ,x,t,rz,cap,counts,one,dx,dt,T,least,reach,edge,fibers,?_⟩
  intro i si
  obtain ⟨⟨p,v,w,_,vw,E,dp,rv,rw'⟩,_⟩ := form i _ rfl si
  have px : p = x := by
    rcases (one p).mp (first p (by omega)) with h|h
    · exact h
    rw [h] at dp
    omega
  have level : ({v,w} : Finset (Fin 7)) = Finset.univ.filter (fun j => ρ j = 3) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (by simp [rv]) (Finset.singleton_subset_iff.mpr (by simp [rw']))
    rw [Finset.card_pair vw,counts 3 (by decide) (by decide)]
  rw [E,px,← level]

end Seven


section Price
variable {k : ℕ} (δ : Aut 7 k) (d : Finset (Fin 7) → ℕ) (q : Fin 7)
  (ρ : Fin 7 → ℕ) (x t : Fin 7)

-- For a triple of cost at least five its outer point can reach q
-- before or at the cost of avoiding the inner pair. At cost six
-- even strict inequality is impossible.
private lemma tripleShape
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (move : ∃ a, δ q a ≠ q)
    (rz : ∀ p, ρ p = 0 ↔ p = q)
    (least : ∀ p w, act δ w p = q → ρ p ≤ List.length w)
    (reach : ∀ p, ∃ w, act δ w p = q ∧ w.length = ρ p)
    (fib : ∀ a, δ q a ≠ q → ∀ p, δ p a = q ↔ ρ p = 1)
    (X : Finset (Fin 7)) (size : X.card ≤ 3) (rich : 5 ≤ d X) :
    ∃ p z, X = {q,p,z} ∧ ρ p = 1 ∧ 2 ≤ ρ z ∧ ρ z ≤ d {q,p} ∧
      (6 ≤ d X → ρ z = d {q,p}) := by
  obtain ⟨m,mq⟩ := move
  have qX : q ∈ X := by
    by_contra h
    have := (zero X).mpr h
    omega
  have see : q ∈ X.image (fun p => δ p m) := by
    by_contra h
    have := (zero _).mpr h
    have := step m X
    omega
  obtain ⟨p,hp,pm⟩ := Finset.mem_image.mp see
  have rp := (fib m mq p).mp pm
  have pq : p ≠ q := fun e => mq (e ▸ pm)
  let P : Finset (Fin 7) := {q,p}
  have ps : P ⊆ X := Finset.insert_subset qX (Finset.singleton_subset_iff.mpr hp)
  have pc : P.card = 2 := Finset.card_pair pq.symm
  have large : 2 < X.card := by
    by_contra! h
    have := pair X h
    omega
  obtain ⟨z,hz,zo⟩ := Finset.exists_mem_notMem_of_card_lt_card (show P.card < X.card by omega)
  have e : X = insert z P := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hz ps)
    rw [Finset.card_insert_of_notMem zo,pc]
    exact size
  have cheap (g : Fin 7 → Fin 7) (hit : g z ∈ P.image g) : d (X.image g) ≤ 3 := by
    rw [e,Finset.image_insert,Finset.insert_eq_of_mem hit]
    exact pair _ (Finset.card_image_le.trans pc.le)
  have lo : 2 ≤ ρ z := by
    have nq : ρ z ≠ 0 := fun h => zo (by simp [P,(rz z).mp h])
    by_contra! h
    have eq := (fib m mq z).mpr (by omega)
    have := cheap (fun i => δ i m) (Finset.mem_image.mpr ⟨p,by simp [P],pm.trans eq.symm⟩)
    have := step m X
    omega
  have bound := pair P pc.le
  have hi : ρ z ≤ d P := by
    obtain ⟨w,l,out⟩ := escape δ d q zero drop P (by omega)
    have hit : q ∈ X.image (act δ w) := by
      by_contra h
      have := (zero _).mpr h
      have := steps δ d step w X
      omega
    rw [e,Finset.image_insert,Finset.mem_insert] at hit
    exact (least z w (hit.resolve_right out).symm).trans l.le
  have eq : X = {q,p,z} := by
    rw [e]
    ext; simp [P]; tauto
  refine ⟨p,z,eq,rp,lo,hi,?_⟩
  intro h
  change ρ z = d P
  by_contra no
  obtain ⟨w,hit,l⟩ := reach z
  have still : q ∈ P.image (act δ w) := by
    by_contra miss
    have := (zero _).mpr miss
    have := steps δ d step w P
    omega
  have := cheap (act δ w) (hit.symm ▸ still)
  have := steps δ d step w X
  omega

private lemma levels (drop : ∀ X, 0 < d X → d X < 13 →
    ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (nine : ∃ T : Finset (Fin 7), T.card = 3 ∧ d T = 9)
    (j : ℕ) (lo : 6 ≤ j) (hi : j ≤ 9) :
    ∃ X : Finset (Fin 7), X.card ≤ 3 ∧ d X = j := by
  obtain ⟨T,tc,te⟩ := nine
  have go : ∀ l : ℕ, l ≤ 3 → ∃ X : Finset (Fin 7), X.card ≤ 3 ∧ d X + l = 9 := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨T,tc.le,te⟩
    | succ l ih =>
      intro h
      obtain ⟨X,xc,xe⟩ := ih (by omega)
      obtain ⟨a,ha⟩ := drop X (by omega) (by omega)
      exact ⟨X.image (fun p => δ p a),Finset.card_image_le.trans xc,by omega⟩
  obtain ⟨X,xc,xe⟩ := go (9-j) (by omega)
  exact ⟨X,xc,by omega⟩

private lemma layerPair (counts : ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
    (Finset.univ.filter (fun p => ρ p = i)).card = 2)
    (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 3)
    (u v : Fin 7) (ne : u ≠ v) (hu : ρ u = i) (hv : ρ v = i)
    (p : Fin 7) (hp : ρ p = i) : p = u ∨ p = v := by
  have e : ({u,v} : Finset (Fin 7)) = Finset.univ.filter (fun p => ρ p = i) := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset (by simp [hu]) (Finset.singleton_subset_iff.mpr (by simp [hv]))
    rw [Finset.card_pair ne,counts i lo hi]
  have : p ∈ ({u,v} : Finset (Fin 7)) := by rw [e]; simp [hp]
  simpa using this

private lemma spectrum
    (one : ∀ p, ρ p = 1 ↔ p = x ∨ p = t)
    (dx : d {q,x} = 3) (dt : d {q,t} = 2)
    (shape : ∀ X : Finset (Fin 7), X.card ≤ 3 → 5 ≤ d X →
      ∃ p z, X = {q,p,z} ∧ ρ p = 1 ∧ 2 ≤ ρ z ∧ ρ z ≤ d {q,p} ∧
        (6 ≤ d X → ρ z = d {q,p}))
    (all : ∀ j : ℕ, 6 ≤ j → j ≤ 9 → ∃ X : Finset (Fin 7), X.card ≤ 3 ∧ d X = j)
    (u v a b : Fin 7)
    (two : ∀ p, ρ p = 2 → p = u ∨ p = v)
    (three : ∀ p, ρ p = 3 → p = a ∨ p = b) :
    ∀ j : ℕ, 6 ≤ j → j ≤ 9 →
      d {q,t,u} = j ∨ d {q,t,v} = j ∨ d {q,x,a} = j ∨ d {q,x,b} = j := by
  intro j lo hi
  obtain ⟨X,cx,ex⟩ := all j lo hi
  obtain ⟨p,z,rfl,rp,_,_,hz⟩ := shape X cx (by omega)
  have l := hz (by omega)
  rcases (one p).mp rp with rfl|rfl
  · rcases three z (by omega) with rfl|rfl <;> tauto
  · rcases two z (by omega) with rfl|rfl <;> tauto

private lemma positions
    (rz : ∀ p, ρ p = 0 ↔ p = q)
    (shape : ∀ X : Finset (Fin 7), X.card ≤ 3 → 5 ≤ d X →
      ∃ p z, X = {q,p,z} ∧ ρ p = 1 ∧ 2 ≤ ρ z ∧ ρ z ≤ d {q,p} ∧
        (6 ≤ d X → ρ z = d {q,p}))
    (p z : Fin 7) (rich : 5 ≤ d {q,p,z}) :
    (ρ p = 1 ∧ 2 ≤ ρ z ∧ ρ z ≤ d {q,p} ∧ (6 ≤ d {q,p,z} → ρ z = d {q,p})) ∨
    (ρ z = 1 ∧ 2 ≤ ρ p ∧ ρ p ≤ d {q,z} ∧ (6 ≤ d {q,p,z} → ρ p = d {q,z})) := by
  have c : ({q,p,z} : Finset (Fin 7)).card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_le_two) _)
  obtain ⟨i,j,e,ri,rj,le,eq⟩ := shape _ c rich
  have mi : i ∈ ({q,p,z} : Finset (Fin 7)) := by rw [e]; simp
  have mj : j ∈ ({q,p,z} : Finset (Fin 7)) := by rw [e]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at mi mj
  have rq := (rz q).mpr rfl
  rcases mi with rfl|rfl|rfl <;> rcases mj with rfl|rfl|rfl <;> omega

end Price


private lemma fourCosts (U V A B : ℕ)
    (all : ∀ j : ℕ, 6 ≤ j → j ≤ 9 → U = j ∨ V = j ∨ A = j ∨ B = j) :
    (6 ≤ U ∧ 6 ≤ V ∧ 6 ≤ A ∧ 6 ≤ B) ∧
      (U ≤ 6 → A ≤ 1 + U → U = 6 ∧ A = 7 ∧
        ((V = 8 ∧ B = 9) ∨ (V = 9 ∧ B = 8))) := by
  have := all 6 (by decide) (by decide)
  have := all 7 (by decide) (by decide)
  have := all 8 (by decide) (by decide)
  have := all 9 (by decide) (by decide)
  omega

-- We now need only single letters. A fixed-q letter must respect
-- the two inner vertices. Two optimal letters label the outer layers.
set_option maxHeartbeats 2400000 in
private lemma impossible (G : (Fin 7 → Fin 7) → Prop)
    (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (ρ : Fin 7 → ℕ) (x t : Fin 7)
    (step : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (move : ∃ m, G m ∧ m q ≠ q)
    (leave : ∀ W : Finset (Fin 7), q ∈ W → (∀ f, G f → ∀ p ∈ W, f p ∈ W) → W = Finset.univ)
    (rz : ∀ p, ρ p = 0 ↔ p = q)
    (counts : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (Finset.univ.filter (fun p => ρ p = i)).card = 2)
    (one : ∀ p, ρ p = 1 ↔ p = x ∨ p = t)
    (dx : d {q,x} = 3) (dt : d {q,t} = 2)
    (fib : ∀ f, G f → f q ≠ q → ∀ p, f p = q ↔ ρ p = 1)
    (price : 12 ≤ d (insert q (insert x (Finset.univ.filter (fun p => ρ p = 3)))))
    (shape : ∀ X : Finset (Fin 7), X.card ≤ 3 → 5 ≤ d X →
      ∃ p z, X = {q,p,z} ∧ ρ p = 1 ∧ 2 ≤ ρ z ∧ ρ z ≤ d {q,p} ∧
        (6 ≤ d X → ρ z = d {q,p}))
    (all : ∀ j : ℕ, 6 ≤ j → j ≤ 9 → ∃ X : Finset (Fin 7), X.card ≤ 3 ∧ d X = j) :
    False := by
  classical
  have rq := (rz q).mpr rfl
  have rx := (one x).mpr (.inl rfl)
  have rt := (one t).mpr (.inr rfl)
  have xt : x ≠ t := by intro e; rw [e] at dx; omega
  have pos := positions d q ρ rz shape
  have twoBound (p) : d {q,p} ≤ 3 := pair _ Finset.card_le_two
  have threeBound (p z) : d {q,p,z} ≤ 9 :=
    tri _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two _))
  have inner (p : Fin 7) (h : 2 ≤ d {q,p}) : ρ p = 1 := by
    obtain ⟨m,gm,mq⟩ := move
    by_contra no
    have miss : q ∉ ({q,p} : Finset (Fin 7)).image m := by
      simp [Ne.symm mq,Ne.symm (mt (fib m gm mq p).mp no)]
    have := step m gm {q,p}
    have := (zero _).mpr miss
    omega
  have first (f) (gf : G f) (fix : f q = q) : ρ (f x) = 1 := by
    apply inner
    have := step f gf {q,x}
    rw [Finset.image_insert,Finset.image_singleton,fix] at this
    omega
  have p3 (f) (gf : G f) (p z) : d {q,p,z} ≤ 1 + d {f q,f p,f z} := by
    simpa only [Finset.image_insert,Finset.image_singleton] using step f gf {q,p,z}
  have p4 (f) (gf : G f) (p z w) : d {q,p,z,w} ≤ 1 + d {f q,f p,f z,f w} := by
    simpa only [Finset.image_insert,Finset.image_singleton] using step f gf {q,p,z,w}
  have prices (u v a b) (uv : u ≠ v) (hu : ρ u = 2) (hv : ρ v = 2)
      (ab : a ≠ b) (ha : ρ a = 3) (hb : ρ b = 3) :=
    fourCosts _ _ _ _ (spectrum d q ρ x t one dx dt shape all u v a b
      (layerPair ρ counts 2 (by decide) (by decide) u v uv hu hv)
      (layerPair ρ counts 3 (by decide) (by decide) a b ab ha hb))
  obtain ⟨i,j,ij,e2⟩ := Finset.card_eq_two.mp (counts 2 (by decide) (by decide))
  obtain ⟨y,z,yz,e3⟩ := Finset.card_eq_two.mp (counts 3 (by decide) (by decide))
  have hi : ρ i = 2 := (Finset.mem_filter.mp (show i ∈ _ from e2.symm ▸
    (show i ∈ ({i,j} : Finset (Fin 7)) by simp))).2
  have hj : ρ j = 2 := (Finset.mem_filter.mp (show j ∈ _ from e2.symm ▸
    (show j ∈ ({i,j} : Finset (Fin 7)) by simp))).2
  have hy : ρ y = 3 := (Finset.mem_filter.mp (show y ∈ _ from e3.symm ▸
    (show y ∈ ({y,z} : Finset (Fin 7)) by simp))).2
  have hz : ρ z = 3 := (Finset.mem_filter.mp (show z ∈ _ from e3.symm ▸
    (show z ∈ ({y,z} : Finset (Fin 7)) by simp))).2
  rw [e3] at price
  have ⟨li,lj,ly,lz⟩ := (prices i j y z ij hi hj yz hy hz).1
  have high2 (p) (hp : ρ p = 2) : 6 ≤ d {q,t,p} := by
    rcases layerPair ρ counts 2 (by decide) (by decide) i j ij hi hj p hp with rfl|rfl <;> assumption
  obtain ⟨h,gh,dh⟩ := drop {q,x} (by omega) (by omega)
  have hx : ({q,x} : Finset (Fin 7)).image h = {q,t} := by
    rw [Finset.image_insert,Finset.image_singleton] at dh ⊢
    by_cases fix : h q = q
    · rw [fix] at dh ⊢
      rcases (one (h x)).mp (first h gh fix) with e|e
      · rw [e] at dh; omega
      rw [e]
    have e := (fib h gh fix x).mpr rx
    rw [e,Finset.pair_comm (h q) q] at dh ⊢
    rcases (one (h q)).mp (inner _ (by omega)) with g|g
    · rw [g] at dh; omega
    rw [g]
  have hp (p) : d {q,x,p} ≤ 1 + d {q,t,h p} := by
    have a := step h gh (insert p {q,x})
    rw [Finset.image_insert,hx] at a
    rw [Finset.insert_comm p q,Finset.pair_comm p x,
      Finset.insert_comm (h p) q,Finset.pair_comm (h p) t] at a
    exact a
  have hp2 (p) (l : 6 ≤ d {q,x,p}) : ρ (h p) = 2 := by
    have := hp p
    have := pos t (h p) (by omega)
    omega
  have high : 11 ≤ d {q,t,h y,h z} := by
    have a := step h gh (insert y (insert z {q,x}))
    rw [Finset.image_insert,Finset.image_insert,hx] at a
    rw [Finset.insert_comm z q,Finset.pair_comm z x,Finset.insert_comm y q,
      Finset.insert_comm y x,Finset.insert_comm (h z) q,Finset.pair_comm (h z) t,
      Finset.insert_comm (h y) q,Finset.insert_comm (h y) t] at a
    omega
  obtain ⟨k,gk,dk⟩ := drop {q,t} (by omega) (by omega)
  have kq : k q = q := by
    by_contra no
    have b := step k gk {q,x}
    rw [Finset.image_insert,Finset.image_singleton,(fib k gk no x).mpr rx] at b
    rw [Finset.image_insert,Finset.image_singleton,(fib k gk no t).mpr rt] at dk
    omega
  have kt : 2 ≤ ρ (k t) := by
    rw [Finset.image_insert,Finset.image_singleton,kq] at dk
    have ne : k t ≠ q := by
      intro e
      have a := p4 k gk t (h y) (h z)
      rw [kq,e,Finset.insert_idem] at a
      have := threeBound (k (h y)) (k (h z))
      omega
    have n := mt (rz _).mp ne
    by_contra! low
    rcases (one (k t)).mp (by omega) with e|e <;> rw [e] at dk <;> omega
  have kp (p) : d {q,t,p} ≤ 1 + d {q,k p,k t} := by
    have a := p3 k gk t p
    rw [kq,Finset.pair_comm (k t)] at a
    exact a
  have kp1 (p) (rp : ρ p = 2) : ρ (k p) = 1 := by
    have := high2 p rp
    have := kp p
    have := pos (k p) (k t) (by omega)
    omega
  have hy' := hp2 y ly
  have hz' := hp2 z lz
  have high' : 10 ≤ d {q,k t,k (h y),k (h z)} := by
    have a := p4 k gk t (h y) (h z)
    rw [kq] at a
    omega
  have diff : k (h y) ≠ k (h z) := by
    intro e
    rw [e,Finset.pair_eq_singleton] at high'
    have := threeBound (k t) (k (h z))
    omega
  have orient : ∃ a b, a ≠ b ∧ ρ a = 3 ∧ ρ b = 3 ∧
      ρ (h a) = 2 ∧ ρ (h b) = 2 ∧ k (h a) = x ∧ k (h b) = t ∧
      12 ≤ d {q,x,a,b} ∧ 10 ≤ d {q,k t,x,t} := by
    rcases (one _).mp (kp1 _ hy') with e|e <;> rcases (one _).mp (kp1 _ hz') with g|g
    · exact (diff (e.trans g.symm)).elim
    · rw [e,g] at high'
      exact ⟨y,z,yz,hy,hz,hy',hz',e,g,price,high'⟩
    · rw [e,g,Finset.pair_comm t x] at high'
      rw [Finset.pair_comm y z] at price
      exact ⟨z,y,yz.symm,hz,hy,hz',hy',g,e,price,high'⟩
    exact (diff (e.trans g.symm)).elim

  obtain ⟨a,b,ab,ra,rb,ru,rv,ku,kv,base,high4⟩ := orient
  let u := h a
  let v := h b
  change ρ u = 2 at ru
  change ρ v = 2 at rv
  change k u = x at ku
  change k v = t at kv
  have uv : u ≠ v := by intro e; rw [e,kv] at ku; exact xt ku.symm
  have two := layerPair ρ counts 2 (by decide) (by decide) u v uv ru rv
  have three := layerPair ρ counts 3 (by decide) (by decide) a b ab ra rb
  obtain ⟨⟨lu,lv,la,lb⟩,assign⟩ := prices u v a b uv ru rv ab ra rb
  have up := kp u
  have vp := kp v
  rw [ku] at up
  rw [kv] at vp
  have h2 := pos t (k t) (by omega)
  have ck : ρ (k t) = 2 := by omega
  have low5 : d {q,x,k t} = 5 := by
    have := pos x (k t) (by omega)
    omega
  obtain ⟨U,A,rest⟩ := assign (by omega) (hp a)
  have ktv : k t = v := by
    rcases two _ ck with e|e
    · rw [e] at vp; omega
    exact e
  rw [ktv] at low5
  rw [ktv,Finset.insert_comm v x,Finset.pair_comm v t] at high4
  have four : 4 ≤ d {q,x,t} := by
    have s := p3 k gk x v
    rw [kq,kv] at s
    rcases (one _).mp (first k gk kq) with e|e
    · rw [e] at s; omega
    rw [e,Finset.pair_eq_singleton] at s
    omega
  -- Every moving letter sends q to x, and v to the unique outer
  -- vertex at cost nine.
  have forceX (f) (gf : G f) (mv : f q ≠ q) : f q = x := by
    have s := p3 f gf x t
    rw [(fib f gf mv x).mpr rx,(fib f gf mv t).mpr rt,
      Finset.pair_eq_singleton,Finset.pair_comm (f q) q] at s
    rcases (one _).mp (inner (f q) (by omega)) with e|e
    · exact e
    rw [e] at s; omega
  have xb (p) (cost : 8 ≤ d {q,x,p}) : p = b := by
    have := pos x p (by omega)
    rcases three p (by omega) with e|e
    · rw [e] at cost; omega
    exact e
  have forceV (f) (gf : G f) (mv : f q ≠ q) : 9 ≤ d {q,x,f v} := by
    have s := p4 f gf x t v
    rw [forceX f gf mv,(fib f gf mv x).mpr rx,(fib f gf mv t).mpr rt,
      Finset.insert_idem,Finset.insert_comm x q] at s
    omega
  obtain ⟨m,gm,mq⟩ := move
  have nine := forceV m gm mq
  rw [xb (m v) (by omega)] at nine
  have V : d {q,t,v} = 8 := by omega
  have forceB (f) (gf : G f) (mv : f q ≠ q) : f b = b := by
    have s := p3 f gf x b
    rw [forceX f gf mv,(fib f gf mv x).mpr rx,Finset.insert_comm x q] at s
    exact xb _ (by omega)
  have mx := (fib m gm mq x).mpr rx
  have mt' := (fib m gm mq t).mpr rt
  have ma : m a = a := by
    have s := p3 m gm x a
    rw [forceX m gm mq,mx,Finset.insert_comm x q] at s
    have := pos x (m a) (by omega)
    rcases three (m a) (by omega) with e|e
    · exact e
    have r := p4 m gm x a b
    rw [forceX m gm mq,mx,e,forceB m gm mq,Finset.pair_eq_singleton,
      Finset.insert_comm x q] at r
    have := threeBound x b
    omega
  let W : Finset (Fin 7) := {q,x,t,v,b}
  have in1 (p) (h : ρ p = 1) : p ∈ W := by
    rcases (one p).mp h with rfl|rfl <;> simp [W]
  have neq : W ≠ Finset.univ := by
    intro e
    have : a ∈ W := e.symm ▸ Finset.mem_univ a
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at this
    rcases this with rfl|rfl|rfl|rfl|rfl <;> omega
  apply neq
  apply leave W (by simp [W])
  intro f gf p hpW
  simp only [W,Finset.mem_insert,Finset.mem_singleton] at hpW
  by_cases fix : f q = q
  · have fx := first f gf fix
    have fb : f b ∈ W := by
      have s := p3 f gf x b
      rw [fix] at s
      have l := pos (f x) (f b) (by omega)
      rcases (one _).mp fx with e|e
      · rw [e] at s
        simp [W,xb (f b) (by omega)]
      rw [e] at s l
      rcases two (f b) (by omega) with g|g
      · rw [g] at s;omega
      simp [W,g]
    have big := p3 f gf t v
    rw [fix] at big
    have both := pos (f t) (f v) (by omega)
    have outer (r s : Fin 7) (rs : ρ s = 1) (rr : 2 ≤ ρ r)
        (cost : 7 ≤ d {q,s,r}) (highS : 9 ≤ d {q,f x,s,r}) : r ∈ W := by
      have := pos s r (by omega)
      rcases (one _).mp rs with e|e
      · rw [e] at cost this
        rcases three r (by omega) with g|g
        · have l := p4 m gm (f x) s r
          rw [forceX m gm mq,(fib m gm mq _).mpr fx,(fib m gm mq _).mpr rs,g,ma,
            Finset.insert_idem,Finset.insert_comm x q] at l
          rw [g] at highS
          omega
        simp [W,g]
      rw [e] at cost this
      rcases two r (by omega) with g|g
      · rw [g] at cost; omega
      simp [W,g]
    have s := p4 f gf x t v
    rw [fix] at s
    have ftv : f t ∈ W ∧ f v ∈ W := by
      rcases both with ⟨r,l,_⟩|⟨r,l,_⟩
      · exact ⟨in1 _ r,outer _ _ r l (by omega) (by omega)⟩
      rw [Finset.pair_comm (f t) (f v)] at big s
      exact ⟨outer _ _ r l (by omega) (by omega),in1 _ r⟩
    rcases hpW with rfl|rfl|rfl|rfl|rfl
    · simp [W,fix]
    · exact in1 _ fx
    · exact ftv.1
    · exact ftv.2
    · exact fb
  have fv := xb (f v) (le_trans (by decide) (forceV f gf fix))
  have e1 := (fib f gf fix x).mpr rx
  have e2 := (fib f gf fix t).mpr rt
  rcases hpW with rfl|rfl|rfl|rfl|rfl <;>
    simp [W,forceX f gf fix,e1,e2,forceB f gf fix,fv]


-- Apply the obstruction to the alphabet of all allowed maps.
private lemma noFour (q : Fin 7) (d : Finset (Fin 7) → ℕ)
    (G : (Fin 7 → Fin 7) → Prop)
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (tri : ∀ X, X.card ≤ 3 → d X ≤ 9)
    (step : ∀ f, G f → ∀ X, d X ≤ 1 + d (X.image f))
    (moves : ∀ f, G f → f q ≠ q → (Finset.univ.filter (fun p => f p ≠ q)).card ≤ 5)
    (move : ∃ m, G m ∧ m q ≠ q)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, G f ∧ (f p.1, f p.2) ∉ C)
    (f) (gf : G f) (sz : (Finset.univ.image f).card = 4) : False := by
  obtain ⟨k,δ,hs,hr,mem⟩ := realize G cuts
  have good (a) : G (fun p => δ p a) := (mem _).mpr ⟨a,rfl⟩
  have letter : ∃ a, (Finset.univ.image (fun p => δ p a)).card = 4 := by
    obtain ⟨a,rfl⟩ := (mem _).mp gf
    exact ⟨a,sz⟩
  have mv : ∃ a, δ q a ≠ q := by
    obtain ⟨m,gm,mq⟩ := move
    obtain ⟨a,rfl⟩ := (mem _).mp gm
    exact ⟨a,mq⟩
  have down (X) (lo : 0 < d X) (hi : d X < 13) :
      ∃ a, d X = 1 + d (X.image (fun p => δ p a)) := by
    obtain ⟨g,hg,e⟩ := drop X lo hi
    obtain ⟨a,rfl⟩ := (mem _).mp hg
    exact ⟨a,e⟩
  have cost (a) := step _ (good a)
  obtain ⟨ρ,x,t,rz,_,counts,one,dx,dt,nine,least,reach,_,fib,common⟩ :=
    summary4 δ d q hs hr cost top zero pair tri down (fun a => moves _ (good a)) mv letter
  refine impossible G d q ρ x t step zero pair tri drop move ?_ rz counts one dx dt ?_ ?_
    (tripleShape δ d q ρ cost zero pair down mv rz least reach fib)
    (levels δ d down nine)
  · intro W hq closed
    apply Finset.eq_univ_of_forall
    intro z
    obtain ⟨w,hw⟩ := hs q z
    have keep (v : List (Fin k)) (p : Fin 7) (hp : p ∈ W) : act δ v p ∈ W := by
      induction v generalizing p with
      | nil => exact hp
      | cons a v ih => exact ih _ (closed _ (good a) p hp)
    exact hw ▸ keep w q hq
  · intro g hg
    obtain ⟨a,rfl⟩ := (mem _).mp hg
    exact fib a
  obtain ⟨a,h⟩ := letter
  have s := cost a Finset.univ
  rw [common a h] at s
  omega

-- The two remaining minimum letter ranks are five and six.
def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 5) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 3) →
    (∀ X, X.card ≤ 3 → d X ≤ 9) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 5) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    (∃ f, ok f ∧ (Finset.univ.image f).card = 5) → False

def H2 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      6 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card = 5) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 3) →
    (∀ X, X.card ≤ 3 → d X ≤ 9) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 5) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) → False

theorem main : H1 → H2 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1.H2 := by
  classical
  intro five six q d ok top mono zero pair tri count move drop cuts
  obtain ⟨m,gm,mq,cm⟩ := move
  have bound (f) (gf : ok f) : 5 ≤ (Finset.univ.image f).card := by
    have := gf.1
    by_contra! h
    exact noFour q d ok top zero pair tri (fun _ h => h.2.2)
      (fun _ h e => (Finset.mem_Icc.mp (h.2.1 e)).2) ⟨m,gm,mq⟩ drop cuts f gf (by omega)
  by_cases hit : ∃ f, ok f ∧ (Finset.univ.image f).card = 5
  · apply five q d top mono zero pair tri count
    · exact ⟨m,⟨bound m gm,gm.2⟩,mq,cm⟩
    · intro X lo hi
      obtain ⟨f,gf,e⟩ := drop X lo hi
      exact ⟨f,⟨bound f gf,gf.2⟩,e⟩
    · intro r C ne out
      obtain ⟨p,hp,f,gf,e⟩ := cuts r C ne out
      exact ⟨p,hp,f,⟨bound f gf,gf.2⟩,e⟩
    obtain ⟨f,gf,e⟩ := hit
    exact ⟨f,⟨bound f gf,gf.2⟩,e⟩
  have strong (f) (gf : ok f) : 6 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card = 5) ∧
      ∀ X, d X ≤ 1 + d (X.image f) := by
    have low : 6 ≤ (Finset.univ.image f).card := by
      have := bound f gf
      by_contra! h
      exact hit ⟨f,gf,by omega⟩
    refine ⟨low,fun neq => ?_,gf.2.2⟩
    let B := Finset.univ.filter (fun p => f p ≠ q)
    have sub : Finset.univ.image f ⊆ insert q (B.image f) := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      by_cases e : f z = q
      · simp [e]
      exact Finset.mem_insert.mpr (.inr (Finset.mem_image.mpr
        ⟨z,Finset.mem_filter.mpr ⟨hz,e⟩,rfl⟩))
    have lim : 6 ≤ B.card + 1 := low.trans ((Finset.card_le_card sub).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)))
    have up : B.card ≤ 5 := (Finset.mem_Icc.mp (gf.2.1 neq)).2
    change B.card = 5
    omega
  apply six q d top mono zero pair tri count
  · exact ⟨m,strong m gm,mq,cm⟩
  · intro X lo hi
    obtain ⟨f,gf,e⟩ := drop X lo hi
    exact ⟨f,strong f gf,e⟩
  intro r C ne out
  obtain ⟨p,hp,f,gf,e⟩ := cuts r C ne out
  exact ⟨p,hp,f,strong f gf,e⟩

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H2_R1
