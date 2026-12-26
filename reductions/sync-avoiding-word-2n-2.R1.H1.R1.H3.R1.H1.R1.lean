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
# A two-step return law for the seven-state three-preimage case

Credit: @yizhizhangxiu with Codex. In any table in H1 of #356291,
every moving letter sends q into the common fibre of every moving
letter. We prove this via a block bound, then short returns on a
four- or five-point image. The block bound allows unused cells.
The two remaining cases concern the maximum cost of a pair. Word action and the row-growth lemma are from @Qwert-ly.
-/

namespace OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1

open OMA.S_sync_avoiding_word_2n_2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/383b53aa66943d03f268b96450923e3e4f43fa3e/proofs/sync-avoiding-word-2n-2.R1.H2.lean (via LTS Wiki)
-- @Qwert-ly. Word action and linear rank argument.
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

-- Avoid-or-compress argument from my parent #356291 (following @Qwert-ly).
private lemma avoid_or_compress {n k r : ℕ} (pos : 0 < r)
    (δ : Aut n k) (q : Fin n)
    (S : Finset (Fin n)) (hS : S.card = r)
    (havoid : ∃ w : List (Fin k), ∀ p ∈ S, act δ w p ≠ q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      (q ∉ S.image (act δ w) ∨
        (S.image (act δ w)).card < r) := by
  classical
  by_contra hno
  push Not at hno
  let H : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = (r : ℚ) * v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv]
        ring }
  rcases havoid with ⟨w_av, hwav⟩
  have hout : (fun j : Fin n =>
      ((S.filter (fun p => act δ w_av p = j)).card : ℚ)) ∉ H := by
    intro hmem
    have hsum := row_sum_eq_card δ S w_av
    have hfq : S.filter (fun p => act δ w_av p = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      exact hwav p hp
    have heq : ∑ j : Fin n,
        ((S.filter (fun p => act δ w_av p = j)).card : ℚ) =
        (r : ℚ) * ((S.filter (fun p => act δ w_av p = q)).card : ℚ) := hmem
    rw [hsum, hS, hfq] at heq
    have nz : (r : ℚ) ≠ 0 := by positivity
    simp [nz] at heq
  have hHt : ∀ w : List (Fin k), w.length ≤ n - 1 →
      (fun j : Fin n =>
        ((S.filter (fun p => act δ w p = j)).card : ℚ)) ∈ H := by
    intro w hw
    rcases hno w hw with ⟨hqw, hcw⟩
    have hce : (S.image (act δ w)).card = S.card := by
      have hle : (S.image (act δ w)).card ≤ S.card :=
        Finset.card_image_le
      omega
    have hq1 := row_eq_indicator_of_card_image δ S w hce q
    rw [if_pos hqw] at hq1
    have hsum := row_sum_eq_card δ S w
    change ∑ j : Fin n,
      ((S.filter (fun p => act δ w p = j)).card : ℚ) =
      (r : ℚ) * ((S.filter (fun p => act δ w p = q)).card : ℚ)
    rw [hsum, hS, hq1]
    norm_num
  have hbound : (n - 1) + 1 ≤ Module.finrank ℚ H :=
    row_span_finrank_bound δ S (by omega) H w_av hout (n - 1) hHt
  have hH_lt : H < (⊤ : Submodule ℚ (Fin n → ℚ)) := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hout
    rw [htop]
    trivial
  have hH_fin : Module.finrank ℚ H < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    simpa [finrank_top, Module.finrank_fin_fun] using hlt
  omega

end Seven

-- The labels outside I add zero-sum constraints.
set_option maxHeartbeats 1000000 in
private lemma blocks {k : ℕ} (δ : Aut 7 k) (hs : Strong δ) (hr : ∃ v, Reset δ v)
    (d : Finset (Fin 7) → ℕ)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (π : Fin 7 → Fin 7) (I R : Finset (Fin 7)) (a : ℕ)
    (two : 2 ≤ I.card) (ir : I ⊆ R)
    (onto : R ⊆ Finset.univ.image π)
    (need : ∀ X : Finset (Fin 7), X.card ≤ I.card → a ≤ d X → I ⊆ X.image π)
    (S : Finset (Fin 7)) (small : S.card ≤ I.card) :
    d S ≤ a + (7 - R.card) := by
  classical
  by_contra! big
  have thick := need S small (by omega)
  have cs : S.card = I.card :=
    Nat.le_antisymm small ((Finset.card_le_card thick).trans Finset.card_image_le)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have br := ir hb
  let F := fun y => Finset.univ.filter (fun p => π p = y)
  let H := fun L : Finset (Fin 7) => (show Submodule ℚ (Fin 7 → ℚ) from
    { carrier := {v | ∀ y ∈ L, (∑ i ∈ F y, v i) = if y ∈ I then ∑ i ∈ F b, v i else 0}
      add_mem' := by
        intro u v hu hv y hy
        simp only [Pi.add_apply,Finset.sum_add_distrib,hu y hy,hv y hy]
        split <;> simp
      zero_mem' := by intro y _; simp
      smul_mem' := by
        intro c v hv y hy
        simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hv y hy]
        split <;> simp })
  have rank (L : Finset (Fin 7)) (sub : L ⊆ R.erase b) :
      Module.finrank ℚ (H L) + L.card ≤ 7 := by
    induction L using Finset.induction_on with
    | empty =>
      have h := Submodule.finrank_le (H ∅)
      simpa [Module.finrank_fin_fun] using h
    | @insert y L hy ih =>
      obtain ⟨ne,yr⟩ := Finset.mem_erase.mp (sub (Finset.mem_insert_self y L))
      obtain ⟨p,_,ep⟩ := Finset.mem_image.mp (onto yr)
      let v : Fin 7 → ℚ := Pi.single p 1
      have s (z) : (∑ i ∈ F z, v i) = if y = z then 1 else 0 := by
        by_cases eq : y = z
        · rw [if_pos eq,Finset.sum_eq_single p]
          · simp [v]
          · intro i _ h; simp [v,h]
          · intro no; exact (no (by simp [F,ep,eq])).elim
        rw [if_neg eq]
        refine Finset.sum_eq_zero (fun i hi => ?_)
        have h : i ≠ p := by intro e;subst i;exact eq (ep.symm.trans (Finset.mem_filter.mp hi).2)
        simp [v,h]
      have lt : H (insert y L) < H L := by
        apply lt_of_le_of_ne
        · intro u hu z hz
          exact hu z (Finset.mem_insert_of_mem hz)
        intro eq
        have mem : v ∈ H (insert y L) := by
          rw [eq]
          intro z hz
          rw [s z,s b,if_neg ne,if_neg (show y ≠ z by rintro rfl; contradiction)]
          simp
        have hh := mem y (Finset.mem_insert_self y L)
        rw [s y,s b,if_neg ne,if_pos rfl] at hh
        simp at hh
      have := Submodule.finrank_lt_finrank_of_lt lt
      have := ih ((Finset.subset_insert _ _).trans sub)
      rw [Finset.card_insert_of_notMem hy]
      omega
  have rk := rank (R.erase b) (Finset.Subset.refl _)
  rw [Finset.card_erase_of_mem br] at rk
  let row := fun (w : List (Fin k)) (i : Fin 7) =>
    ((S.filter (fun p => act δ w p = i)).card : ℚ)
  have inside (w : List (Fin k)) (hl : w.length ≤ 8 - R.card) :
      row w ∈ H (R.erase b) := by
    let X := S.image (act δ w)
    have xc : X.card ≤ S.card := Finset.card_image_le
    have high : a ≤ d X := by
      have := steps δ d step w S
      unfold X
      omega
    have sub := need X (xc.trans small) high
    have card : (X.image π).card ≤ X.card := Finset.card_image_le
    have same := Finset.eq_of_subset_of_card_le sub (card.trans (xc.trans small))
    have lo := Finset.card_le_card sub
    have inj := Finset.card_image_iff.mp (show (X.image π).card = X.card by omega)
    have sums (z) : (∑ i ∈ F z, row w i) = if z ∈ I then 1 else 0 := by
      have val (i) : row w i = if i ∈ X then 1 else 0 :=
        row_eq_indicator_of_card_image δ S w (show X.card = S.card by omega) i
      by_cases hz : z ∈ I
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (sub hz)
        rw [if_pos hz,Finset.sum_eq_single p]
        · rw [val,if_pos hp]
        · intro i hi ne
          rw [val,if_neg]
          exact fun h => ne (inj h hp (((Finset.mem_filter.mp hi).2).trans e.symm))
        intro no
        exact (no (by simp [F,e])).elim
      rw [if_neg hz]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [val,if_neg]
      exact fun h => hz (same.symm ▸ Finset.mem_image.mpr ⟨i,h,(Finset.mem_filter.mp hi).2⟩)
    intro y _
    rw [sums y,sums b,if_pos hb]
  obtain ⟨p,_,ep⟩ := Finset.mem_image.mp (onto br)
  obtain ⟨u,r,hu⟩ := hr
  obtain ⟨v,hv⟩ := hs r p
  let w := u ++ v
  have hw (i) : act δ w i = p := by unfold w;rw [act_append,hu,hv]
  have out : row w ∉ H (R.erase b) := by
    intro mem
    have s (z) : (∑ i ∈ F z, row w i) = if b = z then (S.card : ℚ) else 0 := by
      have val (i) (ne : i ≠ p) : row w i = 0 := by simp [row,hw,ne.symm]
      by_cases e : b = z
      · rw [if_pos e,Finset.sum_eq_single p]
        · simp [row,hw]
        · exact fun i _ h => val i h
        intro no; exact (no (by simp [F,ep,e])).elim
      rw [if_neg e]
      refine Finset.sum_eq_zero fun i hi => val i ?_
      intro eq
      subst i
      exact e (ep.symm.trans (Finset.mem_filter.mp hi).2)
    have positive : (S.card : ℚ) ≠ 0 := by exact_mod_cast (show S.card ≠ 0 by omega)
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (I.erase b).card by
      rw [Finset.card_erase_of_mem hb];omega)
    obtain ⟨ne,hi⟩ := Finset.mem_erase.mp hy
    have l := mem y (Finset.mem_erase.mpr ⟨ne,ir hi⟩)
    rw [s,s,if_neg ne.symm,if_pos hi,if_pos rfl] at l
    exact positive l.symm
  have := row_span_finrank_bound δ S (by omega) _ w out (8 - R.card) inside
  have := Finset.card_le_card ir
  omega


-- At most two points lie outside the mandatory triple P in the
-- returned image S. Their f-preimages are unique. No nonempty
-- subset of them can be closed under all short returns.
private lemma returns (G : (Fin 7 → Fin 7) → Prop)
    (escape : ∀ K : Finset (Fin 7), K.Nonempty → K ≠ Finset.univ →
      ∃ p ∈ K, ∃ g, G g ∧ g p ∉ K)
    (f : Fin 7 → Fin 7) (V : Finset (Fin 7)) (cv : V.card ≤ 2)
    (uniq : ∀ i j, f i ∈ V → f i = f j → i = j)
    (K : Finset (Fin 7)) (ne : K.Nonempty) (sub : K ⊆ V) :
    ∃ p ∈ K, ∃ g, (G g ∨ g = id) ∧ f (g p) ∉ K := by
  classical
  by_contra! closed
  have stay (p) (hp : p ∈ K) : f p ∈ K := closed p hp id (.inr rfl)
  have perm : K.image f = K := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr stay)
    exact (Finset.card_image_iff.mpr (fun i hi j _ h => uniq i j (sub (stay i hi)) h)).ge
  have proper : K ≠ Finset.univ := by
    have := Finset.card_le_card sub
    intro e
    rw [e,Finset.card_univ,Fintype.card_fin] at this
    omega
  obtain ⟨p,hp,g,hg,out⟩ := escape K ne proper
  have h := closed p hp g (.inl hg)
  obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp (show f (g p) ∈ K.image f by rw [perm];exact h)
  exact out ((uniq _ _ (sub (stay z hz)) eq) ▸ hz)

private lemma twoReturns (V : Finset (Fin 7)) (cv : V.card ≤ 2)
    (J : (Fin 7 → Fin 7) → Prop) (f : Fin 7 → Fin 7)
    (exit : ∀ K : Finset (Fin 7), K.Nonempty → K ⊆ V →
      ∃ p ∈ K, ∃ g, J g ∧ f (g p) ∉ K)
    (z) (hz : z ∈ V)
    (first : ∀ g, J g → f (g z) ∈ V)
    (second : ∀ g, J g → ∀ h, J h → f (h (f (g z))) ∈ V) : False := by
  obtain ⟨x,hx,g,hg,out⟩ := exit {z} (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.mpr hz)
  rw [Finset.mem_singleton.mp hx,Finset.mem_singleton] at out
  have eq : ({z,f (g z)} : Finset (Fin 7)) = V := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hz
      (Finset.singleton_subset_iff.mpr (first g hg)))
    rw [Finset.card_pair (Ne.symm out)]
    exact cv
  obtain ⟨p,hp,h,hh,ho⟩ := exit V ⟨z,hz⟩ (Finset.Subset.refl _)
  rw [← eq,Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl|rfl
  · exact ho (first h hh)
  exact ho (second g hg h hh)


set_option maxHeartbeats 1000000 in
private lemma returnBound
    (d : Finset (Fin 7) → ℕ) (G : (Fin 7 → Fin 7) → Prop)
    (cost : ∀ g, G g → ∀ X, d X ≤ 1 + d (X.image g))
    (escape : ∀ K : Finset (Fin 7), K.Nonempty → K ≠ Finset.univ →
      ∃ p ∈ K, ∃ g, G g ∧ g p ∉ K)
    (f : Fin 7 → Fin 7) (c : ℕ) (c1 : 1 ≤ c) (c2 : c ≤ 2)
    (fc : ∀ X, d X ≤ c + d (X.image f))
    (S P : Finset (Fin 7)) (eq : Finset.univ.image f = S)
    (slow : 13 ≤ c + d S) (size : S.card + c = 6)
    (ps : P ⊆ S) (cp : P.card = 3) (price : d P ≤ 4 + c)
    (uniq : ∀ i j, f i ∈ S \ P → f i = f j → i = j)
    (hit : ∀ X, 3 ≤ d X → P ⊆ X.image f)
    (four : d P ≤ 3 → ∀ X : Finset (Fin 7), X.card ≤ 4 → d X ≤ 7 + c)
    (last : c = 1 → (∀ X : Finset (Fin 7), X.card ≤ 4 → d X ≤ 7) → False) : False := by
  classical
  let V := S \ P
  have cv : V.card + c = 3 := by
    unfold V
    rw [Finset.card_sdiff_of_subset ps]
    omega
  let J := fun g => G g ∨ g = id
  let R := fun (g : Fin 7 → Fin 7) => f ∘ g
  have bound (g) (hg : J g) (X : Finset (Fin 7)) : d X ≤ 1 + d (X.image g) := by
    rcases hg with h|rfl
    · exact cost _ h _
    simp
  have rate (g) (hg : J g) (X) : d X ≤ 1 + c + d (X.image (R g)) := by
    have a := bound g hg X
    have b := fc (X.image g)
    rw [Finset.image_image] at b
    unfold R
    omega
  have into (g p) : R g p ∈ S := by
    rw [← eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have covers (g) (hg : J g) (X) (l : 4 ≤ d X) : P ⊆ X.image (R g) := by
    have := bound g hg X
    have a := hit (X.image g) (by omega)
    rw [Finset.image_image] at a
    exact a
  have exit := returns G escape f V (by omega) uniq
  have short := twoReturns V (by omega) J f exit
  have low : d P ≤ 3 := by
    by_contra! high
    have fixed (g) (hg : J g) : P.image (R g) = P :=
      (Finset.eq_of_subset_of_card_le (covers g hg _ high) Finset.card_image_le).symm
    have leaves (g) (hg : J g) (i) (hi : R g i ∉ V) :
        (insert i P).image (R g) = P := by
      rw [Finset.image_insert,fixed g hg]
      exact Finset.insert_eq_of_mem (by
        by_contra no
        exact hi (Finset.mem_sdiff.mpr ⟨into g i,no⟩))
    obtain ⟨x,hx,g,hg,no⟩ := exit V (Finset.card_pos.mp (by omega)) (Finset.Subset.refl _)
    have inP : R g x ∈ P := by
      by_contra h
      exact no (Finset.mem_sdiff.mpr ⟨into g x,h⟩)
    have leftover : ∃ y ∈ V, y ≠ x := by
      by_contra! none
      have sub : S.image (R g) ⊆ P := by
        apply Finset.image_subset_iff.mpr
        intro z hz
        by_cases zp : z ∈ P
        · rw [← fixed g hg]
          exact Finset.mem_image_of_mem _ zp
        rw [none z (Finset.mem_sdiff.mpr ⟨hz,zp⟩)]
        exact inP
      have e := Finset.Subset.antisymm sub (covers g hg S (by omega))
      have a := rate g hg S
      rw [e] at a
      omega
    obtain ⟨y,hy,ne⟩ := leftover
    have pair : ({x,y} : Finset (Fin 7)) = V := by
      apply Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy))
      rw [Finset.card_pair ne.symm]
      omega
    have one : c = 1 := by rw [← pair,Finset.card_pair ne.symm] at cv;omega
    have se : S = insert y (insert x P) := by
      ext i
      have e := Finset.ext_iff.mp pair i
      simp only [V,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at e ⊢
      have := @ps i
      tauto
    let z := R g y
    have heavy : 10 ≤ d (insert z P) := by
      have a := rate g hg S
      have e : S.image (R g) = insert z P := by
        rw [se,Finset.image_insert,leaves g hg x no]
      rw [e] at a
      omega
    have outside (i) (hi : i ∈ S) (hi' : 6 ≤ d (insert i P)) : i ∈ V := by
      refine Finset.mem_sdiff.mpr ⟨hi,?_⟩
      intro ip
      rw [Finset.insert_eq_of_mem ip] at hi'
      omega
    have deep (u) (hu : J u) (i) (hi : 8 ≤ d (insert i P)) :
        R u i ∈ V := by
      by_contra h
      have a := rate u hu (insert i P)
      rw [leaves u hu i h] at a
      omega
    refine short z (outside z (into g y) (by omega)) (fun u hu => deep u hu z (by omega)) ?_
    intro u hu v hv
    apply deep v hv (R u z)
    have a := rate u hu (insert z P)
    rw [Finset.image_insert,fixed u hu] at a
    omega
  have one : c = 1 := by
    by_contra h
    have := four low S (by omega)
    omega
  have perm (g) (hg : J g) : Set.InjOn (R g) (S : Set (Fin 7)) := by
    apply Finset.card_image_iff.mp
    apply Nat.le_antisymm Finset.card_image_le
    by_contra! h
    have := four low (S.image (R g)) (by omega)
    have := rate g hg S
    omega
  apply last one
  intro X cx
  by_contra! high
  let Y := X.image f
  have ys : Y ⊆ S := by rw [← eq];exact Finset.image_mono f (Finset.subset_univ X)
  have ysmall : Y.card < S.card :=
    lt_of_le_of_lt (Finset.card_image_le.trans cx) (by omega)
  obtain ⟨z,zs,zy⟩ := Finset.exists_mem_notMem_of_card_lt_card ysmall
  have zv : z ∈ V := Finset.mem_sdiff.mpr ⟨zs,fun h => zy (hit X (by omega) h)⟩
  have cheap : 7 ≤ d Y := by have := fc X; unfold Y; omega
  have omits (g) (hg : J g) (T : Finset (Fin 7)) (ts : T ⊆ S)
      (p) (hp : p ∈ S) (ho : p ∉ T) : R g p ∉ T.image (R g) := by
    intro he
    obtain ⟨i,hi,e⟩ := Finset.mem_image.mp he
    exact ho ((perm g hg (ts hi) hp e) ▸ hi)
  refine short z zv ?_ ?_
  · intro g hg
    exact Finset.mem_sdiff.mpr ⟨into g z,fun h =>
      omits g hg Y ys z zs zy (covers g hg Y (by omega) h)⟩
  intro g hg u hu
  have r := rate g hg Y
  have sub : Y.image (R g) ⊆ S := Finset.image_subset_iff.mpr fun i _ => into g i
  exact Finset.mem_sdiff.mpr ⟨into u (R g z),fun h =>
    omits u hu _ sub _ (into g z) (omits g hg Y ys z zs zy)
      (covers u hu (Y.image (R g)) (by omega) h)⟩


-- A bad ordered pair would give three disjoint compulsory blocks:
-- the target, its one-step preimage, and its two-step preimage.
set_option maxHeartbeats 2000000 in
private lemma bounce (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (G : (Fin 7 → Fin 7) → Prop)
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (cost : ∀ g, G g → ∀ X, d X ≤ 1 + d (X.image g))
    (cuts : ∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, G f ∧ (f p.1, f p.2) ∉ C)
    (m n) (gm : G m) (gn : G n) (mq : m q ≠ q) (nq : n q ≠ q)
    (cm : (Finset.univ.filter fun p => m p ≠ q).card = 4) :
    n (m q) = q := by
  classical
  by_contra no
  obtain ⟨k,δ,hs,hr,mem⟩ := realize G cuts
  have rank := blocks δ hs hr d (fun a => cost _ ((mem _).mpr ⟨a,rfl⟩))
  have escape (K : Finset (Fin 7)) (ne : K.Nonempty) (proper : K ≠ Finset.univ) :
      ∃ p ∈ K, ∃ g, G g ∧ g p ∉ K := by
    obtain ⟨r,ro⟩ := not_forall.mp (show ¬∀ r, r ∈ K from
      fun e => proper (Finset.eq_univ_of_forall e))
    let D := K.image (fun p => (p,p))
    have out : (r,r) ∉ D := by simp [D,ro]
    obtain ⟨z,hz,g,hg,away⟩ := cuts r D (ne.image _) out
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨p,hp,g,hg,fun h => away (Finset.mem_image.mpr ⟨g p,h,rfl⟩)⟩
  let h := n ∘ m
  have hc (X) : d X ≤ 2 + d (X.image h) := by
    have a := cost m gm X
    have b := cost n gn (X.image m)
    rw [Finset.image_image] at b
    unfold h
    omega
  let E := Finset.univ.filter (fun i => m i = q)
  let F := Finset.univ.filter (fun i => h i = q)
  let W := (insert q (E ∪ F))ᶜ
  have eiff (i) : i ∈ E ↔ m i = q := by simp [E]
  have fiff (i) : i ∈ F ↔ h i = q := by simp [F]
  have qe : q ∉ E := mt (eiff q).mp mq
  have qf : q ∉ F := mt (fiff q).mp no
  have sep (i) (hi : i ∈ E) : i ∉ F := by
    rw [fiff,show h i = n q by simp [h,(eiff i).mp hi]]
    exact nq
  have ce : E.card = 3 := by
    have e : Eᶜ = Finset.univ.filter (fun i => m i ≠ q) := by ext; simp [E]
    rw [← e,Finset.card_compl,Fintype.card_fin] at cm
    omega
  have tot : W.card + F.card = 3 := by
    have dc : Disjoint E F := Finset.disjoint_left.mpr fun i hi => sep i hi
    have u : q ∉ E ∪ F := by simp [qe,qf]
    have s := Finset.card_le_univ (insert q (E ∪ F))
    rw [Finset.card_insert_of_notMem u,Finset.card_union_of_disjoint dc,
      Fintype.card_fin] at s
    unfold W
    rw [Finset.card_compl,Finset.card_insert_of_notMem u,Finset.card_union_of_disjoint dc,
      Fintype.card_fin]
    omega
  have compulsory (X) (a : 3 ≤ d X) : q ∈ X ∧ (∃ i ∈ X, i ∈ E) ∧ ∃ i ∈ X, i ∈ F := by
    have hit (Y) (b : 0 < d Y) : q ∈ Y := by
      by_contra o
      have := (zero Y).mpr o
      omega
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp (hit (X.image m) (by have := cost m gm X;omega))
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp (hit (X.image h) (by have := hc X;omega))
    exact ⟨hit X (by omega),⟨i,hi,(eiff i).mpr ei⟩,j,hj,(fiff j).mpr ej⟩
  obtain ⟨_,⟨e,_,he⟩,t,_,ht⟩ := compulsory Finset.univ (by omega)
  have cf : 1 ≤ F.card := Finset.card_pos.mpr ⟨t,ht⟩
  have qt : q ≠ t := fun a => qf (a.symm ▸ ht)
  have et : e ≠ t := fun a => sep e he (a.symm ▸ ht)
  have qne : q ≠ e := fun a => qe (a.symm ▸ he)
  let I : Finset (Fin 7) := {q,e,t}
  let L := I ∪ W
  let π := fun i => if i ∈ E then e else if i ∈ F then t else i
  have ei (i) (hi : i ∈ E) : π i = e := by simp [π,hi]
  have fi (i) (hi : i ∈ F) : π i = t := by
    have ni : i ∉ E := fun v => sep i v hi
    simp [π,ni,hi]
  have ci : I.card = 3 := by
    unfold I
    rw [Finset.card_insert_of_notMem (by simp [qt,qne]),Finset.card_pair et]
  have dis : Disjoint I W := by
    apply Finset.disjoint_left.mpr
    intro i hi
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp [W,he,ht]
  have cl : L.card = 3 + W.card := by unfold L;rw [Finset.card_union_of_disjoint dis,ci]
  have qpi : π q = q := by simp [π,qe,qf]
  have wi (i) (hi : i ∈ W) : π i = i := by
    have a := Finset.mem_compl.mp hi
    simp only [Finset.mem_insert,Finset.mem_union,not_or] at a
    simp [π,a.2.1,a.2.2]
  have piL (i) : π i ∈ L := by
    by_cases a : i ∈ E
    · simp [ei i a,L,I]
    by_cases b : i ∈ F
    · simp [fi i b,L,I]
    by_cases c : i = q
    · simp [c,qpi,L,I]
    have w : i ∈ W := by simp [W,c,a,b]
    rw [wi i w]
    exact Finset.mem_union_right _ w
  have onto : L ⊆ Finset.univ.image π := by
    intro i hi
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hi with a|a
    · simp only [I,Finset.mem_insert,Finset.mem_singleton] at a
      rcases a with rfl|rfl|rfl
      · exact qpi
      · exact ei _ he
      · exact fi _ ht
    exact wi _ a
  have need (X) (a : 3 ≤ d X) : I ⊆ X.image π := by
    obtain ⟨b,⟨i,hi,ie⟩,j,hj,jf⟩ := compulsory X a
    exact Finset.insert_subset (Finset.mem_image.mpr ⟨q,b,qpi⟩)
      (Finset.insert_subset (Finset.mem_image.mpr ⟨i,hi,ei i ie⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨j,hj,fi j jf⟩)))
  have tri (X : Finset (Fin 7)) (cx : X.card ≤ 3) : d X ≤ 4 + F.card := by
    have := rank π I L 3 (by omega) Finset.subset_union_left onto (fun T _ => need T)
      X (by omega)
    omega

  let c := F.card
  let f := if c = 1 then m else h
  have factor (i) : f (π i) = f i := by
    by_cases a : i ∈ E
    · rw [ei i a]
      unfold f h
      split <;> simp [(eiff i).mp a,(eiff e).mp he]
    by_cases b : i ∈ F
    · rw [fi i b]
      by_cases l : c = 1
      · have eq : ({t} : Finset (Fin 7)) = F :=
          Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr ht)
            (by rw [Finset.card_singleton];exact l.le)
        rw [← eq,Finset.mem_singleton] at b
        rw [b]
      simp [f,l,(fiff t).mp ht,(fiff i).mp b]
    simp [π,a,b]
  let S := Finset.univ.image f
  let P := I.image f
  have ps : P ⊆ S := Finset.image_mono f (Finset.subset_univ _)
  have p3 : P.card ≤ 3 := Finset.card_image_le.trans ci.le
  have price : d P ≤ 4 + c := tri P p3
  have ls : L.image f = S := by
    apply Finset.Subset.antisymm (Finset.image_mono f (Finset.subset_univ _))
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨π i,piL i,factor i⟩
  have sc : S.card ≤ L.card := by rw [← ls]; exact Finset.card_image_le
  have big : 11 ≤ d S := by
    unfold S f
    split
    · have := cost m gm Finset.univ
      omega
    have := hc Finset.univ
    omega
  have four : 4 ≤ S.card := by
    by_contra! l
    have := tri S (by omega)
    omega
  have c1 : 1 ≤ c := cf
  have c2 : c ≤ 2 := by unfold c;omega
  have fc (X) : d X ≤ c + d (X.image f) := by
    unfold f
    split
    · exact (cost m gm X).trans (Nat.add_le_add_right c1 _)
    have e : c = 2 := by omega
    rw [e]
    exact hc X
  have slow : 13 ≤ c + d S := top ▸ fc Finset.univ
  have hit (X) (a : 3 ≤ d X) : P ⊆ X.image f := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (need X a hp)
    exact Finset.mem_image.mpr ⟨i,hi,(factor i).symm⟩
  -- Collapse the unused points into a fourth block. At sufficiently
  -- high cost it too becomes compulsory.
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  have wo : w ∉ I := fun x => Finset.disjoint_left.mp dis x hw
  let U := insert w I
  let κ := fun i => if π i ∈ I then π i else w
  have u4 : U.card = 4 := by unfold U;rw [Finset.card_insert_of_notMem wo,ci]
  have retain (X : Finset (Fin 7)) (l : I ⊆ X.image π) : I ⊆ X.image κ := by
    intro y hy
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp (l hy)
    exact Finset.mem_image.mpr ⟨i,hi,by simp [κ,eq,hy]⟩
  have onto4 : U ⊆ Finset.univ.image κ := by
    apply Finset.insert_subset
    · exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,by simp [κ,wi _ hw,wo]⟩
    exact retain _ (need _ (by omega))
  have grid (l : ℕ) (pos : 1 ≤ l) (base : d P ≤ l) (X : Finset (Fin 7)) (cx : X.card ≤ 4) :
      d X ≤ 1 + c + l + 3 := by
    have required (Y : Finset (Fin 7)) (_ : Y.card ≤ U.card) (a : 1 + c + l ≤ d Y) :
        U ⊆ Y.image κ := by
      have ge : 3 ≤ d Y := by omega
      refine Finset.insert_subset ?_ (retain _ (need Y ge))
      by_contra miss
      have sub : Y.image f ⊆ P := by
        intro y hy
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
        have left : π i ∈ I := by
          by_contra out
          exact miss (Finset.mem_image.mpr ⟨i,hi,by simp [κ,out]⟩)
        exact Finset.mem_image.mpr ⟨π i,left,factor i⟩
      have eq := Finset.Subset.antisymm sub (hit Y ge)
      have := fc Y
      rw [eq] at this
      omega
    have := rank κ U U (1+c+l) (by omega) (Finset.Subset.refl _) onto4 required X (by omega)
    omega
  have card : S.card = L.card := by
    by_contra ne
    have cn : c = 1 := by unfold c;omega
    have := grid (4+c) (by omega) price S (by omega)
    omega
  have size : S.card + c = 6 := by unfold c;omega
  have inject : Set.InjOn f (L : Set (Fin 7)) :=
    Finset.card_image_iff.mp (by rw [ls,card])
  have cp : P.card = 3 := by
    unfold P
    rw [Finset.card_image_iff.mpr (inject.mono (show (I : Set (Fin 7)) ⊆ (L : Set (Fin 7))
      from fun _ h => Finset.mem_union_left _ h)),ci]
  have uniq (i j) (hi : f i ∈ S \ P) (eij : f i = f j) : i = j := by
    have ev : π i = π j := inject (piL i) (piL j)
      ((factor i).trans (eij.trans (factor j).symm))
    have ni : π i ∉ I := fun a => (Finset.mem_sdiff.mp hi).2
      (Finset.mem_image.mpr ⟨π i,a,factor i⟩)
    have self (p) (a : π p ∉ I) : π p = p := by
      by_cases u : p ∈ E
      · exact (a (by simp [ei p u,I])).elim
      by_cases v : p ∈ F
      · exact (a (by simp [fi p v,I])).elim
      simp [π,u,v]
    exact (self i ni).symm.trans (ev.trans (self j (ev ▸ ni)))
  refine returnBound d G cost escape f c c1 c2 fc S P rfl slow size ps cp price uniq hit
    (fun lp X cx => by have := grid 3 (by omega) lp X cx;omega) ?_
  intro one cheap
  have forced (X : Finset (Fin 7)) (_ : X.card ≤ S.card) (a : 9 ≤ d X) :
      S ⊆ X.image f := by
    have live : 5 ≤ (X.image f).card := by
      by_contra! l
      have := cheap (X.image f) (by omega)
      have := fc X
      omega
    exact (Finset.eq_of_subset_of_card_le (show X.image f ⊆ S from
      Finset.image_mono f (Finset.subset_univ _)) (by omega)).symm.subset
  have := rank f S S 9 (by omega) (Finset.Subset.refl _) (Finset.Subset.refl _) forced S le_rfl
  omega


section Tight
variable {k : ℕ} (δ : Aut 7 k) (d : Finset (Fin 7) → ℕ)

-- My seven-state rigidity argument from #358186. Here the three
-- preimages immediately contradict the first layer size. Use blocks
-- for the initial compression, with no assumption on the other letters.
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
  have sub (X : Finset (Fin 7)) : X.image f ⊆ S := by
    rw [e]
    exact Finset.image_mono f (Finset.subset_univ _)
  have found : ∃ X : Finset (Fin 7), X.card ≤ 4 ∧ 8 ≤ d X ∧ ¬ S ⊆ X.image f := by
    by_contra! none
    have l := blocks δ hs hr d step f S S 8 (by omega) (Finset.Subset.refl _)
      e.subset (fun X h => none X (h.trans size.le)) S le_rfl
    omega
  obtain ⟨X,_,richX,miss⟩ := found
  let C := X.image f
  have cs : C ⊆ S := sub X
  have card : C.card ≤ 3 := by
    by_contra! bad
    exact miss (Finset.eq_of_subset_of_card_le cs (by omega)).symm.subset
  have dc : 7 ≤ d C := by
    have h : d X ≤ 1 + d C := step a X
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


private lemma lowPairs (hs : Strong δ) (hr : ∃ w, Reset δ w)
    (step : ∀ a X, d X ≤ 1 + d (X.image (fun p => δ p a)))
    (top : d Finset.univ = 13)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (pair : ∀ X, X.card ≤ 2 → d X ≤ 3)
    (drop : ∀ X, 0 < d X → d X < 13 → ∃ a, d X = 1 + d (X.image (fun p => δ p a)))
    (m : Fin k) (mq : δ q m ≠ q)
    (cm : (Finset.univ.filter fun p => δ p m ≠ q).card = 4) :
    (∀ X, X.card ≤ 3 → d X ≤ 9) ∧
      (∀ a, (Finset.univ.image (fun p => δ p a)).card ≠ 4) := by
  classical
  obtain ⟨r,ne⟩ := exists_ne q
  obtain ⟨v,x,hv⟩ := hr
  obtain ⟨u,hu⟩ := hs x r
  have tri (X : Finset (Fin 7)) (h : X.card ≤ 3) : d X ≤ 9 := by
    by_cases s : X.card ≤ 2
    · have := pair _ s
      omega
    have av : ∃ w : List (Fin k), ∀ p ∈ X, act δ w p ≠ q := by
      refine ⟨v ++ u,fun p _ => ?_⟩
      rw [act_append,hv,hu]
      exact ne
    obtain ⟨w,l,o⟩ := avoid_or_compress (r:=3) (by decide) δ q X (by omega) av
    have := steps δ d step w X
    rcases o with miss|small
    · have := (zero _).mpr miss
      omega
    have := pair (X.image (act δ w)) (by omega)
    omega
  refine ⟨tri,?_⟩
  intro a ha
  obtain ⟨ρ,least,reach⟩ := routing δ q hs
  have rq : ρ q = 0 := Nat.eq_zero_of_le_zero (least q [] rfl)
  obtain ⟨_,many,_⟩ := rigid δ d q hs ⟨v,x,hv⟩ step top zero pair tri drop ρ least reach a _ rfl ha
  have count := (layers q ρ rq many).1 1 (by decide) (by decide)
  let B := Finset.univ.filter (fun p => δ p m = q)
  have sub : B ⊆ Finset.univ.filter (fun p => ρ p = 1) := by
    intro p hp
    have e := (Finset.mem_filter.mp hp).2
    have up := least p [m] e
    rw [List.length_singleton] at up
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_contra h
    obtain ⟨w,hw,lw⟩ := reach p
    rw [List.length_eq_zero_iff.mp (show w.length = 0 by omega)] at hw
    change p = q at hw
    exact mq (hw ▸ e)
  have ce : Bᶜ = Finset.univ.filter (fun p => δ p m ≠ q) := by ext; simp [B]
  rw [← ce,Finset.card_compl,Fintype.card_fin] at cm
  have := Finset.card_le_card sub
  omega

end Tight


-- A pair is expensive precisely when its second point belongs
-- to every moving fibre. If a pair has cost four, three successive
-- cost levels determine those fibres exactly.
private lemma pairSupport (G : (Fin 7 → Fin 7) → Prop)
    (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (bound : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (step : ∀ g, G g → ∀ X, d X ≤ 1 + d (X.image g))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f)) :
    ∀ p, 2 ≤ d {q,p} ↔ ∀ g, G g → g q ≠ q → g p = q := by
  intro p
  constructor
  · intro rich g hg move
    by_contra no
    have miss : q ∉ ({q,p} : Finset (Fin 7)).image g := by simp [Ne.symm move,Ne.symm no]
    have := (zero _).mpr miss
    have := step g hg {q,p}
    omega
  intro h
  have nz : d {q,p} ≠ 0 := fun e => (zero _).mp e (by simp)
  have := bound {q,p} Finset.card_le_two
  obtain ⟨g,hg,e⟩ := down {q,p} (by omega) (by omega)
  by_contra! small
  have miss := (zero _).mp (show d (({q,p} : Finset (Fin 7)).image g) = 0 by omega)
  by_cases gq : g q = q
  · exact miss (Finset.mem_image.mpr ⟨q,by simp,gq⟩)
  exact miss (Finset.mem_image.mpr ⟨p,by simp,h g hg gq⟩)

set_option maxHeartbeats 650000 in
private lemma highPairs (G : (Fin 7 → Fin 7) → Prop)
    (d : Finset (Fin 7) → ℕ) (q : Fin 7)
    (zero : ∀ X, d X = 0 ↔ q ∉ X)
    (bound : ∀ X, X.card ≤ 2 → d X ≤ 4)
    (step : ∀ g, G g → ∀ X, d X ≤ 1 + d (X.image g))
    (down : ∀ X, 0 < d X → d X < 13 → ∃ f, G f ∧ d X = 1 + d (X.image f))
    (size : ∀ f, G f → f q ≠ q → (Finset.univ.filter (fun i => f i ≠ q)).card = 4)
    (move : ∃ f, G f ∧ f q ≠ q)
    (large : ¬∀ X, X.card ≤ 2 → d X ≤ 3) :
    ∃ x y z : Fin 7, d {q,x} = 4 ∧ d {q,y} = 3 ∧ d {q,z} = 2 ∧
      (∀ f, G f → f q ≠ q → (f q = x ∨ f q = y) ∧
        (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z)) ∧
      (∀ f, G f → f q = q → (f x = x ∨ f x = y) ∧
        (f y = x ∨ f y = y ∨ f y = z)) := by
  classical
  have iffP := pairSupport G d q zero bound step down
  obtain ⟨m,gm,mq⟩ := move
  have extract (X : Finset (Fin 7)) (c : X.card ≤ 2) (h : 2 ≤ d X) :
      ∃ p, d {q,p} = d X := by
    have qx : q ∈ X := by
      by_contra o
      have := (zero X).mpr o
      omega
    have hit : q ∈ X.image m := by
      by_contra o
      have := (zero _).mpr o
      have := step m gm X
      omega
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hit
    have ne : q ≠ p := fun l => mq (l.symm ▸ e)
    have eq : ({q,p} : Finset (Fin 7)) = X :=
      Finset.eq_of_subset_of_card_le (Finset.insert_subset qx (Finset.singleton_subset_iff.mpr hp))
        (by rw [Finset.card_pair ne];exact c)
    exact ⟨p,congrArg d eq⟩
  have next (p : Fin 7) (h : 3 ≤ d {q,p}) :
      ∃ r, d {q,p} = 1 + d {q,r} := by
    have := bound _ (show ({q,p} : Finset (Fin 7)).card ≤ 2 from Finset.card_le_two)
    obtain ⟨f,_,e⟩ := down {q,p} (by omega) (by omega)
    obtain ⟨r,er⟩ := extract (({q,p} : Finset (Fin 7)).image f)
      (Finset.card_image_le.trans Finset.card_le_two) (by omega)
    exact ⟨r,by omega⟩
  push Not at large
  obtain ⟨X,c,h⟩ := large
  have := bound X c
  obtain ⟨x,hx⟩ := extract X c (by omega)
  obtain ⟨y,hy⟩ := next x (by omega)
  obtain ⟨z,hz⟩ := next y (by omega)
  have xy : x ≠ y := by intro e;subst x;omega
  have xz : x ≠ z := by intro e;subst x;omega
  have yz : y ≠ z := by intro e;subst y;omega
  have fibre (f) (gf : G f) (ne : f q ≠ q) (p) : f p = q ↔ p = x ∨ p = y ∨ p = z := by
    let B := Finset.univ.filter (fun i => f i = q)
    have cb : B.card = 3 := by
      have ce : Bᶜ = Finset.univ.filter (fun i => f i ≠ q) := by ext;simp [B]
      have s := size f gf ne
      rw [← ce,Finset.card_compl,Fintype.card_fin] at s
      omega
    have includeP (r) (hr : 2 ≤ d {q,r}) : r ∈ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(iffP r).mp hr f gf ne⟩
    have eq : ({x,y,z} : Finset (Fin 7)) = B := by
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset (includeP x (by omega))
          (Finset.insert_subset (includeP y (by omega))
            (Finset.singleton_subset_iff.mpr (includeP z (by omega))))
      rw [Finset.card_insert_of_notMem (by simp [xy,xz]),Finset.card_pair yz,cb]
    simpa [B] using Finset.ext_iff.mp eq.symm p
  have cls (p) (hp : 2 ≤ d {q,p}) : p = x ∨ p = y ∨ p = z :=
    (fibre m gm mq p).mp ((iffP p).mp hp m gm mq)
  have first (p) (hp : 3 ≤ d {q,p}) : p = x ∨ p = y := by
    rcases cls p (by omega) with a|a|a
    · exact .inl a
    · exact .inr a
    rw [a] at hp
    omega
  refine ⟨x,y,z,by omega,by omega,by omega,?_,?_⟩
  · intro f gf ne
    have s := step f gf {q,x}
    rw [Finset.image_insert,Finset.image_singleton,(fibre f gf ne x).mpr (.inl rfl),
      Finset.pair_comm (f q) q] at s
    exact ⟨first _ (by omega),fibre f gf ne⟩
  intro f gf fix
  have u := step f gf {q,x}
  have v := step f gf {q,y}
  rw [Finset.image_insert,Finset.image_singleton,fix] at u v
  exact ⟨first _ (by omega),cls _ (by omega)⟩


-- No four-point image is possible below the pair threshold.
def H1 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 3) →
    (∀ X, X.card ≤ 3 → d X ≤ 9) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    (∀ m, ok m → m q ≠ q → ∀ n, ok n → n q ≠ q → n (m q) = q) →
    (∀ p, 2 ≤ d {q,p} ↔ ∀ g, ok g → g q ≠ q → g p = q) → False

-- A cost-four pair determines the common fibre and its order.
def H2 : Prop :=
  ∀ (q : Fin 7) (d : Finset (Fin 7) → ℕ),
    let ok := fun (f : Fin 7 → Fin 7) =>
      4 ≤ (Finset.univ.image f).card ∧
      (f q ≠ q → (Finset.univ.filter fun p => f p ≠ q).card ∈
        Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image f)
    d Finset.univ = 13 →
    (∀ X Y, X ⊆ Y → d X ≤ d Y) →
    (∀ X, d X = 0 ↔ q ∉ X) →
    (∀ X, X.card ≤ 2 → d X ≤ 4) →
    (∀ X, X.card ≤ 3 → d X ≤ 10) →
    (∀ i, 13 - i ≤ 2 ^ (7 - (Finset.univ.filter fun x => d (Finset.univ.erase x) ≤ i).card)) →
    (∃ m, ok m ∧ m q ≠ q ∧ (Finset.univ.filter fun p => m p ≠ q).card = 4) →
    (∀ X, 0 < d X → d X < 13 → ∃ f, ok f ∧ d X = 1 + d (X.image f)) →
    (∀ r, ∀ C : Finset (Fin 7 × Fin 7), C.Nonempty → (r,r) ∉ C →
      ∃ p ∈ C, ∃ f, ok f ∧ (f p.1, f p.2) ∉ C) →
    ∀ x y z : Fin 7, d {q,x} = 4 → d {q,y} = 3 → d {q,z} = 2 →
    (∀ f, ok f → f q ≠ q → (f q = x ∨ f q = y) ∧
      (∀ p, f p = q ↔ p = x ∨ p = y ∨ p = z)) →
    (∀ f, ok f → f q = q → (f x = x ∨ f x = y) ∧
      (f y = x ∨ f y = y ∨ f y = z)) → False

theorem main : H1 → H2 → OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1.H1 := by
  classical
  intro low high q d ok top mono zero pair tri count move drop cuts
  have cost (f) (gf : ok f) := gf.2.2
  have size (f) (gf : ok f) (mv : f q ≠ q) :
      (Finset.univ.filter fun i => f i ≠ q).card = 4 := by
    have := Finset.mem_Icc.mp (gf.2.1 mv)
    omega
  have law (m) (gm : ok m) (mq : m q ≠ q) (n) (gn : ok n) (nq : n q ≠ q) :
      n (m q) = q :=
    bounce d q ok top zero cost cuts m n gm gn mq nq (size m gm mq)
  obtain ⟨m,gm,mq,cm⟩ := move
  by_cases small : ∀ X : Finset (Fin 7), X.card ≤ 2 → d X ≤ 3
  · obtain ⟨k,δ,hs,hr,mem⟩ := realize ok cuts
    have good (a) : ok (fun p => δ p a) := (mem _).mpr ⟨a,rfl⟩
    have down (X) (lo : 0 < d X) (hi : d X < 13) :
        ∃ a, d X = 1 + d (X.image (fun p => δ p a)) := by
      obtain ⟨g,hg,e⟩ := drop X lo hi
      obtain ⟨a,rfl⟩ := (mem _).mp hg
      exact ⟨a,e⟩
    obtain ⟨a,em⟩ := (mem m).mp gm
    have mv : δ q a ≠ q := by simpa only [em] using mq
    have c4 := size _ (good a) mv
    obtain ⟨three,avoid⟩ := lowPairs δ d q hs hr (fun i => cost _ (good i))
      top zero small down a mv c4
    let stronger := fun (g : Fin 7 → Fin 7) =>
      5 ≤ (Finset.univ.image g).card ∧
      (g q ≠ q → (Finset.univ.filter fun p => g p ≠ q).card ∈ Finset.Icc 4 4) ∧
      ∀ X, d X ≤ 1 + d (X.image g)
    have convert (g) (h : ok g) : stronger g := by
      refine ⟨?_,h.2⟩
      obtain ⟨i,rfl⟩ := (mem _).mp h
      have := avoid i
      have := h.1
      omega
    have back (g) (h : stronger g) : ok g :=
      ⟨le_trans (by decide : 4 ≤ 5) h.1,h.2⟩
    apply low q d top mono zero small three count
    · exact ⟨m,convert m gm,mq,cm⟩
    · intro X lo hi
      obtain ⟨g,hg,e⟩ := drop X lo hi
      exact ⟨g,convert g hg,e⟩
    · intro r C ne out
      obtain ⟨p,hp,g,hg,e⟩ := cuts r C ne out
      exact ⟨p,hp,g,convert g hg,e⟩
    · exact fun f gf mf g gg mg => law f (back _ gf) mf g (back _ gg) mg
    intro p
    rw [pairSupport ok d q zero pair cost drop p]
    exact ⟨fun h f gf => h f (back _ gf),fun h f gf => h f (convert _ gf)⟩
  obtain ⟨x,y,z,hx,hy,hz,fib,fix⟩ := highPairs ok d q zero pair cost drop size ⟨m,gm,mq⟩ small
  exact high q d top mono zero pair tri count ⟨m,gm,mq,cm⟩ drop cuts x y z hx hy hz fib fix

end OMA.R_sync_avoiding_word_2n_2_R1_H1_R1_H3_R1_H1_R1
