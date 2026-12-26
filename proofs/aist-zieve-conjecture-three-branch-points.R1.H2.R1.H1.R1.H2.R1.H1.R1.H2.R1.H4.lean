import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @pokemonlover1234

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_sub_replicate_one {m : Multiset ℕ} {k : ℕ} (hk : k ≤ m.count 1) :
    ∃ r : Multiset ℕ, m = Multiset.replicate k 1 + r := by
  induction k generalizing m with
  | zero => exact ⟨m, by simp⟩
  | succ k ih =>
    have h1m : 1 ∈ m := Multiset.count_pos.mp (by omega)
    have hk' : k ≤ (m.erase 1).count 1 := by
      rw [Multiset.count_erase_self]; omega
    rcases ih hk' with ⟨r, hr⟩
    refine ⟨r, ?_⟩
    rw [Multiset.replicate_succ, Multiset.cons_add, ← hr, Multiset.cons_erase h1m]

private lemma multiset_gcd_eq_one_of_mem_two_odd {m : Multiset ℕ}
    (h2 : 2 ∈ m) {u : ℕ} (hu : u ∈ m) (hodd : Odd u) : m.gcd = 1 := by
  have hd2 : m.gcd ∣ 2 := Multiset.gcd_dvd h2
  have hdu : m.gcd ∣ u := Multiset.gcd_dvd hu
  have hle2 : m.gcd ≤ 2 := Nat.le_of_dvd (by decide) hd2
  have hne0 : m.gcd ≠ 0 := by
    intro h0; rw [h0] at hd2; exact absurd (zero_dvd_iff.mp hd2) (by decide)
  have hne2 : m.gcd ≠ 2 := by
    intro h2eq; rw [h2eq] at hdu
    rcases hodd with ⟨t, rfl⟩
    rcases hdu with ⟨r, hr⟩
    omega
  omega

/-- If every element of `m` equals `k`, then `m = Multiset.replicate m.card k`. -/
private lemma multiset_eq_replicate_of_all_eq {m : Multiset ℕ} {k : ℕ}
    (h : ∀ x ∈ m, x = k) : m = Multiset.replicate m.card k :=
  Multiset.eq_replicate_card.mpr h

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private lemma list_sum_le_length_mul {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, x ≤ a) :
    L.sum ≤ L.length * a := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

/-- First index in `[lo, hi]` satisfying a decidable predicate `P` that holds at `hi`. -/
private lemma exists_first_in_range (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
    (hlo : lo ≤ hi) (hhi : P hi) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P k ∧ (lo < k → ¬ P (k - 1)) := by
  induction hi with
  | zero => exact ⟨0, by omega, le_rfl, hhi, by omega⟩
  | succ m ih =>
    by_cases hlt : lo ≤ m
    · by_cases hm : P m
      · rcases ih hlt hm with ⟨k, h1, h2, h3, h4⟩
        exact ⟨k, h1, by omega, h3, h4⟩
      · exact ⟨m + 1, by omega, le_rfl, hhi, fun _ => by simpa using hm⟩
    · exact ⟨m + 1, by omega, le_rfl, hhi, by omega⟩

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

/-- Any sorted ascending list `L` of positive integers with `∀ x ∈ L, x ≤ M` has consecutive gap `≤ M - 1`. -/
private lemma maxGapOk_of_pos_le {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {M : ℕ}
    (hle : ∀ x ∈ L, x ≤ M) : maxGapOk (M - 1) L := by
  intro i hi
  have h1 : 1 ≤ L[i] := hpos _ (List.getElem_mem (by omega))
  have h2 : L[i + 1] ≤ M := hle _ (List.getElem_mem hi)
  omega

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma minSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : minSum L j ≤ minSum L k := by
  rw [minSum, minSum]
  have h : (L.take k).take j = L.take j := by rw [List.take_take, Nat.min_eq_left hjk]
  rw [← h]
  have := congrArg List.sum (List.take_append_drop j (L.take k))
  rw [List.sum_append] at this; omega

private lemma maxSum_mono (L : List ℕ) {j k : ℕ} (hjk : j ≤ k) : maxSum L j ≤ maxSum L k := by
  rw [maxSum, maxSum]
  have h : (L.drop (L.length - k)).drop (L.length - j - (L.length - k)) = L.drop (L.length - j) := by
    rw [List.drop_drop]; congr 1; omega
  rw [← h]
  have := congrArg List.sum (List.take_append_drop (L.length - j - (L.length - k)) (L.drop (L.length - k)))
  rw [List.sum_append] at this; omega

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

private lemma minSum_ge_k {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    k ≤ minSum L k := by
  have h := list_sum_ge_len_of_pos (L := L.take k) (fun x hx => hpos x (List.mem_of_mem_take hx))
  rw [List.length_take, Nat.min_eq_left hk] at h; exact h

private lemma maxSum_ge_k {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    k ≤ maxSum L k := by
  have h := list_sum_ge_len_of_pos (L := L.drop (L.length - k))
    (fun x hx => hpos x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at h; rw [maxSum]; omega

private lemma mul_minSum_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    L.length * minSum L k ≤ k * L.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · by_cases hkl : k = L.length
    · subst hkl; simp [minSum]
    · set A := L.take k
      set B := L.drop k
      have hAlen : A.length = k := by simp [A, List.length_take, Nat.min_eq_left hk]
      have hBlen : B.length = L.length - k := by simp [B, List.length_drop]
      have hAB : A.sum + B.sum = L.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
        intro a ha b hb
        rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
        have h1 : A[i] = L[i]'(by omega) := List.getElem_take
        have h2 : B[j] = L[k + j]'(by omega) := List.getElem_drop
        rw [h1, h2]
        exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
      have hmid : L[k - 1]'(by omega) ∈ A ∧ (∀ a ∈ A, a ≤ L[k - 1]'(by omega)) ∧
          (∀ b ∈ B, L[k - 1]'(by omega) ≤ b) := by
        refine ⟨?_, ?_, ?_⟩
        · have : A[k - 1]'(by omega) = L[k - 1]'(by omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem (by omega)
        · intro a ha
          rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
        · intro b hb
          rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
          rw [List.getElem_drop]
          exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
      have hlist_le : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → l.sum ≤ l.length * m := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
      have hlist_ge : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, m ≤ x) → l.length * m ≤ l.sum := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
      have hA_le := hlist_le A (L[k - 1]'(by omega)) hmid.2.1
      have hB_ge := hlist_ge B (L[k - 1]'(by omega)) hmid.2.2
      rw [hAlen] at hA_le; rw [hBlen] at hB_ge
      have hcross : (L.length - k) * A.sum ≤ k * B.sum := by
        calc (L.length - k) * A.sum
            ≤ (L.length - k) * (k * L[k - 1]'(by omega)) := Nat.mul_le_mul_left _ hA_le
          _ = k * ((L.length - k) * L[k - 1]'(by omega)) := by ring
          _ ≤ k * B.sum := Nat.mul_le_mul_left _ hB_ge
      have hlen : L.length = (L.length - k) + k := by omega
      change L.length * A.sum ≤ k * L.sum
      calc L.length * A.sum
          = (L.length - k + k) * A.sum := by rw [← hlen]
        _ = (L.length - k) * A.sum + k * A.sum := Nat.add_mul _ _ _
        _ ≤ k * B.sum + k * A.sum := Nat.add_le_add_right hcross _
        _ = k * (A.sum + B.sum) := by ring
        _ = k * L.sum := by rw [hAB]

private lemma mul_maxSum_ge {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    k * L.sum ≤ L.length * maxSum L k := by
  have h1 := mul_minSum_le hsort (show L.length - k ≤ L.length by omega)
  have h2 := minSum_add_maxSum_compl L (show L.length - k ≤ L.length by omega)
  rw [show L.length - (L.length - k) = k by omega] at h2
  have hlen : L.length = (L.length - k) + k := by omega
  nlinarith only [h1, h2, hlen]

/-- Weak upper bound on `minSum L r`: either `minSum L r ≤ r`, or every element in the top
    `L.length - r` entries is `≥ 2`, giving `minSum L r + 2 * (L.length - r) ≤ L.sum`. -/
private lemma minSum_upper_weak {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) {r : ℕ} (hr : r ≤ L.length) :
    minSum L r ≤ r ∨ minSum L r + 2 * (L.length - r) ≤ L.sum := by
  by_cases hrl : r = L.length
  · subst hrl; right; rw [minSum, List.take_length]; omega
  have hrlt : r < L.length := by omega
  by_cases hLr : L[r]'hrlt = 1
  · left
    have htake : ∀ x ∈ L.take r, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_take, Nat.min_eq_left hr] at hi
      rw [List.getElem_take]
      have := list_getElem_mono_of_pairwise hsort (show i ≤ r by omega) hrlt
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le (L.take r) htake
    rw [List.length_take, Nat.min_eq_left hr] at this
    exact this
  · right
    have hLr2 : 2 ≤ L[r]'hrlt := by
      have := hpos _ (List.getElem_mem hrlt); omega
    have hdrop2 : ∀ x ∈ L.drop r, 2 ≤ x := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_drop] at hi
      rw [List.getElem_drop]
      have := list_getElem_mono_of_pairwise hsort (show r ≤ r + i by omega) (by omega)
      omega
    have hsum2 : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have hge := hsum2 (L.drop r) hdrop2
    rw [List.length_drop] at hge
    have hsplit := congrArg List.sum (List.take_append_drop r L)
    rw [List.sum_append] at hsplit
    rw [minSum]; omega

/-- 1D Helly theorem for 3 upward-closed predicates `P₁, P₂, P₃` and 3 downward-closed predicates
    `Q₁, Q₂, Q₃` on `[lo, hi]`. -/
private lemma helly_1d_3x3 {lo hi : ℕ} (hlohi : lo ≤ hi)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
    (hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi)
    (hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo)
    (hnojump : ∀ k, lo ≤ k → k < hi →
      (¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1))) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
  classical
  let P : ℕ → Prop := fun k => P₁ k ∧ P₂ k ∧ P₃ k
  have hex : ∃ n, n ≤ hi - lo ∧ P (lo + n) := ⟨hi - lo, le_rfl, by rwa [Nat.add_sub_of_le hlohi]⟩
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ hi - lo ∧ P (lo + n₀) := Nat.find_spec hex
  have hk_hi : lo + n₀ ≤ hi := by omega
  by_cases hn0 : n₀ = 0
  · refine ⟨lo, le_rfl, hlohi, ?_, ?_, ?_, hQ_lo.1, hQ_lo.2.1, hQ_lo.2.2⟩
    · have := hn₀_spec.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.2; rwa [hn0, Nat.add_zero] at this
  · have hlt : n₀ - 1 < n₀ := by omega
    have hnot : ¬ (n₀ - 1 ≤ hi - lo ∧ P (lo + (n₀ - 1))) := Nat.find_min hex hlt
    have hnotP : ¬ P (lo + (n₀ - 1)) := fun h => hnot ⟨by omega, h⟩
    have hkm : lo + (n₀ - 1) + 1 = lo + n₀ := by omega
    have hnj := hnojump (lo + (n₀ - 1)) (by omega) (by omega)
    have hQ : Q₁ (lo + n₀) ∧ Q₂ (lo + n₀) ∧ Q₃ (lo + n₀) := by
      rw [← hkm]
      by_cases h1 : P₁ (lo + (n₀ - 1))
      · by_cases h2 : P₂ (lo + (n₀ - 1))
        · exact hnj.2.2 (fun h3 => hnotP ⟨h1, h2, h3⟩)
        · exact hnj.2.1 h2
      · exact hnj.1 h1
    exact ⟨lo + n₀, by omega, hk_hi, hn₀_spec.2.1, hn₀_spec.2.2.1, hn₀_spec.2.2.2,
      hQ.1, hQ.2.1, hQ.2.2⟩

private lemma exists_max_below {P : ℕ → Prop} [DecidablePred P] {a b : ℕ}
    (hab : a ≤ b) (ha : P a) :
    ∃ k, a ≤ k ∧ k ≤ b ∧ P k ∧ (k < b → ¬ P (k + 1)) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact ⟨0, le_rfl, le_rfl, ha, by omega⟩
  | succ b ih =>
    by_cases hPb : P (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hPb, by omega⟩
    · by_cases heq : a = b + 1
      · subst heq; exact absurd ha hPb
      · rcases ih (by omega) with ⟨k, hak, hkb, hPk, hnext⟩
        refine ⟨k, hak, by omega, hPk, fun hlt => ?_⟩
        by_cases hkb' : k = b
        · subst hkb'; exact hPb
        · exact hnext (by omega)

/-- Head Golden Crossing for any sorted ascending list `L` bounded above by `w`. -/
private lemma minSum_succ_le_maxSum_add_max {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k w : ℕ} (hk : k < L.length) (hle : ∀ x ∈ L, x ≤ w) :
    minSum L (k + 1) ≤ maxSum L k + w := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    have ha : a ≤ w := hle a (by simp)
    have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmin : minSum (a :: t) (k + 1) = a + minSum t k := by simp [minSum]
    have hmax : maxSum (a :: t) k = maxSum t k := by
      rw [maxSum, maxSum, List.length_cons]
      have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
      rw [hpos, List.drop_succ_cons]
    rw [hmin, hmax]
    have := minSum_le_maxSum ht_sort hk'
    omega

/-- Lower bound `2 * k ≤ maxSum L k` when every element of `L` is `≥ 2`. -/
private lemma maxSum_ge_two_mul {L : List ℕ} (h2 : ∀ x ∈ L, 2 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    2 * k ≤ maxSum L k := by
  have haux : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.length_cons, List.sum_cons]
      have ha := hl a (by simp)
      have ht := ih (fun x hx => hl x (by simp [hx]))
      omega
  have hdrop := haux (L.drop (L.length - k)) (fun x hx => h2 x (List.mem_of_mem_drop hx))
  rw [List.length_drop, show L.length - (L.length - k) = k by omega] at hdrop
  exact hdrop

/-- Pointwise comparison of equal-length lists implies sum comparison. -/
private lemma list_sum_le_of_getElem_le {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i (hi : i < A.length), A[i]'hi ≤ B[i]'(hAB ▸ hi)) : A.sum ≤ B.sum := by
  induction A generalizing B with
  | nil => cases B <;> simp_all
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.sum_cons]
      have h0 : a ≤ b := hle 0 (Nat.zero_lt_succ _)
      have htl : as.sum ≤ bs.sum := ih (Nat.succ.inj hAB) (fun i hi => hle (i + 1) (Nat.succ_lt_succ hi))
      omega

/-- Head Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma head_golden_crossing {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  have htake : L.take (k + 1) = L[0]'(by omega) :: (L.tail).take k := by
    cases L with
    | nil => simp at hk
    | cons a t => simp
  rw [minSum, htake, List.sum_cons, maxSum]
  suffices h : ((L.tail).take k).sum ≤ (L.drop (L.length - k)).sum by omega
  have hlen1 : ((L.tail).take k).length = k := by
    rw [List.length_take, List.length_tail]; omega
  have hlen2 : (L.drop (L.length - k)).length = k := by
    rw [List.length_drop]; omega
  apply list_sum_le_of_getElem_le (by omega)
  intro i hi
  rw [hlen1] at hi
  rw [List.getElem_take, List.getElem_tail, List.getElem_drop]
  exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

/-- Extract `a = p ::ₘ q ::ₘ replicate s 1` with `4 ≤ p ≤ q, 2 ≤ s`. -/
private lemma shape_a_ge4 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) (h2na : 2 ∉ a) (h3na : 3 ∉ a) :
    ∃ p q s : ℕ, 4 ≤ p ∧ p ≤ q ∧ 2 ≤ s ∧ a = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      p + q + s = d ∧ a.card = s + 2 := by
  have hne : a.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases Multiset.exists_mem_of_ne_zero hne with ⟨u, huf⟩
  have her_card : ((a.filter (2 ≤ ·)).erase u).card = 1 := by
    rw [Multiset.card_erase_of_mem huf, hr2]; rfl
  rcases Multiset.card_eq_one.mp her_card with ⟨v, hv_eq⟩
  have hvf : v ∈ a.filter (2 ≤ ·) :=
    Multiset.mem_of_mem_erase (hv_eq ▸ Multiset.mem_singleton_self v)
  have hu4 : 4 ≤ u := by
    have hua := (Multiset.mem_filter.mp huf).1
    have hu2 := (Multiset.mem_filter.mp huf).2
    have h2 : u ≠ 2 := fun h => h2na (h ▸ hua)
    have h3 : u ≠ 3 := fun h => h3na (h ▸ hua)
    omega
  have hv4 : 4 ≤ v := by
    have hva := (Multiset.mem_filter.mp hvf).1
    have hv2 := (Multiset.mem_filter.mp hvf).2
    have h2 : v ≠ 2 := fun h => h2na (h ▸ hva)
    have h3 : v ≠ 3 := fun h => h3na (h ▸ hva)
    omega
  have hf_eq : a.filter (2 ≤ ·) = u ::ₘ {v} := by rw [← Multiset.cons_erase huf, hv_eq]
  have h1_eq : a.filter (fun x => ¬ 2 ≤ x) =
      Multiset.replicate (a.filter (fun x => ¬ 2 ≤ x)).card 1 := by
    rw [Multiset.eq_replicate_card]
    intro x hx
    have hxa := (Multiset.mem_filter.mp hx).1
    have hxn := (Multiset.mem_filter.mp hx).2
    have := ha.1 x hxa; omega
  set s := (a.filter (fun x => ¬ 2 ≤ x)).card
  have ha_uv : a = u ::ₘ v ::ₘ Multiset.replicate s 1 := by
    have hpart := (Multiset.filter_add_not (2 ≤ ·) a).symm
    rw [hf_eq, h1_eq] at hpart
    simpa [Multiset.cons_add] using hpart
  by_cases huv : u ≤ v
  · refine ⟨u, v, s, hu4, huv, ?_, ha_uv, ?_, ?_⟩
    · have := congrArg Multiset.card ha_uv; simp at this; omega
    · have := congrArg Multiset.sum ha_uv; rw [ha.2.1] at this; simp at this; omega
    · have := congrArg Multiset.card ha_uv; simp at this; omega
  · have ha_vu : a = v ::ₘ u ::ₘ Multiset.replicate s 1 := by
      rw [ha_uv, Multiset.cons_swap]
    refine ⟨v, u, s, hv4, by omega, ?_, ha_vu, ?_, ?_⟩
    · have := congrArg Multiset.card ha_vu; simp at this; omega
    · have := congrArg Multiset.sum ha_vu; rw [ha.2.1] at this; simp at this; omega
    · have := congrArg Multiset.card ha_vu; simp at this; omega

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- 2-vertex edge gluing of two multi-trees with marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Lift a multi-tree on `d - 1` darts to a marked `(1, v)` edge on `d` darts via `lift_opB`. -/
private lemma multiTree_to_edge_1v {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem)) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  rcases lift_opB hxyz₀ htr₀ u₁ with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Symmetric lift of a multi-tree on `d - 1` darts to a marked `(w, 1)` edge on `d` darts. -/
private lemma multiTree_to_edge_w1 {d w : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hd1 : 1 ≤ d) (hle : b_rem.card + c_rem.card + 1 ≤ d)
    (hmt : HasMultiTree (d - 1) ((w - 1) ::ₘ b_rem) c_rem) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (1 ::ₘ c_rem) w 1 :=
  edgeAt_symm (multiTree_to_edge_1v hw2 hd1 (by omega) (multiTree_symm hmt))

/-- Induction helper for `multiTree_edge_22_of_odd_twos`: constructs a marked `(2, 2)` edge
    together with a disjoint white `(2m + 1)`-cycle incident to the big face. -/
private lemma multiTree_edge_22_odd_aux :
    ∀ (m : ℕ) {d : ℕ} {b_rem c_rem : Multiset ℕ},
    c_rem ≠ 0 →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    2 + (2 * m + 1) + b_rem.sum = d →
    2 + 2 * m + c_rem.sum = d →
    b_rem.card + c_rem.card + 2 * m + 2 ≤ d →
    ∃ (x y z : Perm (Fin d)) (u_edge v_odd : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (b_rem.card + c_rem.card + m + 2) ::ₘ
        Multiset.replicate (d - (b_rem.card + c_rem.card + m + 2)) 1 ∧
      fullCycleType y = 2 ::ₘ (2 * m + 1) ::ₘ b_rem ∧
      fullCycleType z = 2 ::ₘ (Multiset.replicate m 2 + c_rem) ∧
      oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
      oL y v_odd = 2 * m + 1 ∧ oL x (y v_odd) = b_rem.card + c_rem.card + m + 2 ∧
      ¬ y.SameCycle v_odd u_edge := by
  intro m
  induction m with
  | zero =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hcr_card : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
    have hmt := universal_multiTree_edgeAt d (w := 2) (v := 2) (b_rem := 1 ::ₘ b_rem) (c_rem := c_rem)
      (by simp only [Multiset.card_cons]; omega) (by omega) (by omega) (by omega)
      (fun x hx => by rcases Multiset.mem_cons.mp hx with rfl | hxb; exact Nat.one_pos; exact hbr_pos x hxb)
      hcr_pos
      (by simp only [Multiset.sum_cons]; omega)
      (by omega)
      (by simp only [Multiset.card_cons]; omega)
      (Or.inl (Multiset.mem_cons_self 1 b_rem))
    rcases hmt with ⟨x, y, z, u_edge, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
    have hcard_eq : (2 ::ₘ 1 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 =
        b_rem.card + c_rem.card + 0 + 2 := by
      simp only [Multiset.card_cons]; omega
    rw [hcard_eq] at hfx
    rcases exists_mem_oL_of_mem_fullCycleType
      (hfy ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 b_rem)) with ⟨v_odd, hv_oL⟩
    have hv_fix : y v_odd = v_odd := (oL_eq_one_iff y v_odd).mp hv_oL
    have hv_ne_x : x v_odd ≠ v_odd := by
      intro hxfix
      have hzfix : z v_odd = v_odd := by
        have h1 : (x * y * z) v_odd = v_odd := by rw [hxyz]; rfl
        simp only [Perm.mul_apply] at h1
        exact y.injective (x.injective (by rw [hv_fix, hxfix]; exact h1))
      have hne_u : u_edge ≠ v_odd := by
        intro h; subst h; omega
      let K : Subgroup (Perm (Fin d)) := {
        carrier := { g | g v_odd = v_odd }
        mul_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, Perm.mul_apply]; rw [hb, ha]
        one_mem' := rfl
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          calc a⁻¹ v_odd = a⁻¹ (a v_odd) := by rw [ha]
            _ = v_odd := perm_inv_apply a v_odd
      }
      have hK : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤ K := by
        rw [Subgroup.closure_le]
        intro g hg
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with hg | hg | hg <;> rw [hg] <;> assumption
      rcases htr v_odd u_edge with ⟨g, hg, hgu⟩
      have : g v_odd = v_odd := hK hg
      exact hne_u (hgu.symm.trans this)
    have hxv_oL : oL x (y v_odd) = b_rem.card + c_rem.card + 0 + 2 := by
      rw [hv_fix]
      have hmem := oL_mem_fullCycleType x v_odd
      rw [hfx] at hmem
      rcases Multiset.mem_cons.mp hmem with heq | hrep
      · exact heq
      · have h1 : oL x v_odd = 1 := (Multiset.mem_replicate.mp hrep).2
        exact absurd ((oL_eq_one_iff x v_odd).mp h1) hv_ne_x
    have hnot_sc : ¬ y.SameCycle v_odd u_edge := by
      intro hsc; have := oL_of_sameCycle hsc; rw [hv_oL, hyu] at this; omega
    refine ⟨x, y, z, u_edge, v_odd, hxyz, htr, hfx, hfy, ?_, hyu, hzu, hv_oL, hxv_oL, hnot_sc⟩
    simpa using hfz
  | succ m ih =>
    intro d b_rem c_rem hcr_ne hbr_pos hcr_pos hbsum hcsum hle
    have hd2 : 2 ≤ d := by omega
    rcases ih (d := d - 2) hcr_ne hbr_pos hcr_pos (by omega) (by omega) (by omega) with
      ⟨x₀, y₀, z₀, u_edge, v_odd, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀, hv_oL₀, hxv_oL₀, hnot_y₀⟩
    set f₀ := b_rem.card + c_rem.card + m + 2
    rcases lift_opW hxyz₀ htr₀ v_odd with
      ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, hy1_other, _, hz1_pres⟩
    let x₁ := ext0 x₀ * swap (y₀ v_odd).succ 0
    let y₁ := ext0 y₀ * swap v_odd.succ 0
    let z₁ := ext0 z₀
    have hfx₁_eq : fullCycleType x₁ = (f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1 := by
      change fullCycleType x₁ + {oL x₀ (y₀ v_odd)} = fullCycleType x₀ + {oL x₀ (y₀ v_odd) + 1} at hfx₁
      rw [hxv_oL₀, hfx₀] at hfx₁
      have hrep : d - 2 - f₀ = d - 1 - (f₀ + 1) := by omega
      rw [hrep] at hfx₁
      have hcancel : fullCycleType x₁ + {f₀} =
          ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} := by
        calc fullCycleType x₁ + {f₀}
            = (f₀ ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀ + 1} := hfx₁
          _ = ((f₀ + 1) ::ₘ Multiset.replicate (d - 1 - (f₀ + 1)) 1) + {f₀} :=
              multiset_cons_add_singleton _ _ _
      exact add_right_cancel hcancel
    have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ (2 * m + 2) ::ₘ b_rem := by
      change fullCycleType y₁ + {oL y₀ v_odd} = fullCycleType y₀ + {oL y₀ v_odd + 1} at hfy₁
      rw [hv_oL₀, hfy₀] at hfy₁
      have hcancel : fullCycleType y₁ + {2 * m + 1} = (2 ::ₘ (2 * m + 2) ::ₘ b_rem) + {2 * m + 1} := by
        rw [hfy₁, show 2 * m + 1 + 1 = 2 * m + 2 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ 2 ::ₘ (Multiset.replicate m 2 + c_rem) := by
      change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
      rw [hfz₁, hfz₀, multiset_add_singleton]
    have hy1_apply0 : y₁ 0 = (y₀ v_odd).succ := by
      simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ]
    have hx1_y10 : oL x₁ (y₁ 0) = f₀ + 1 := by
      rw [hy1_apply0]
      simp only [x₁]
      rw [oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ (y₀ v_odd)),
        ext0_oL_succ, ext0_oL_zero, hxv_oL₀]
    have hy1_u : oL y₁ u_edge.succ = 2 := by
      rw [(hy1_other u_edge hnot_y₀).1, hyu₀]
    have hz1_u : oL z₁ u_edge.succ = 2 := by
      rw [(hz1_pres u_edge).1, hzu₀]
    have hnot_y1 : ¬ y₁.SameCycle 0 u_edge.succ := by
      intro hsc
      have hsc_v : y₁.SameCycle v_odd.succ 0 :=
        (sameCycle_mul_swap (ext0 y₀) (ext0_not_sameCycle_zero y₀ v_odd) 0).mpr
          (Or.inr (SameCycle.refl _ _))
      have hsc_vu : y₁.SameCycle v_odd.succ u_edge.succ := hsc_v.trans hsc
      have hsc_orig : y₀.SameCycle v_odd u_edge :=
        (sameCycle_mul_swap_zero_iff y₀ v_odd v_odd u_edge).mp hsc_vu
      exact hnot_y₀ hsc_orig
    have hnot_z1 : ¬ z₁.SameCycle 0 u_edge.succ := by
      intro hsc
      exact ext0_not_sameCycle_zero z₀ u_edge hsc.symm
    rcases lift_opA hxyz₁ htr₁ 0 with
      ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hy2_other, hy2_same, hz2_other, _⟩
    let t := swap (0 : Fin (d - 2 + 1)).succ (0 : Fin (d - 2 + 1 + 1))
    let x₂ := t * ext0 x₁ * t
    let y₂ := t * ext0 y₁
    let z₂ := ext0 z₁ * t
    have hfx₂_eq : fullCycleType x₂ = (f₀ + 1) ::ₘ Multiset.replicate (d - (f₀ + 1)) 1 := by
      change fullCycleType x₂ = fullCycleType x₁ + {1} at hfx₂
      rw [hfx₂, hfx₁_eq, Multiset.cons_add]
      have hrep : Multiset.replicate (d - 1 - (f₀ + 1)) 1 + {1} =
          Multiset.replicate (d - (f₀ + 1)) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [hrep]
    have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem := by
      change fullCycleType y₂ + {oL y₁ 0} = fullCycleType y₁ + {oL y₁ 0 + 1} at hfy₂
      rw [hy1_0, hv_oL₀, hfy₁_eq] at hfy₂
      have hcancel : fullCycleType y₂ + {2 * m + 2} =
          (2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem) + {2 * m + 2} := by
        rw [hfy₂, show 2 * m + 1 + 1 + 1 = 2 * (m + 1) + 1 by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) := by
      change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
      rw [hz1_0, hfz₁_eq] at hfz₂
      have hcancel : fullCycleType z₂ + {1} =
          (2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem)) + {1} := by
        rw [hfz₂, Multiset.replicate_succ]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel hcancel
    have hy2_u : oL y₂ u_edge.succ.succ = 2 := by
      rw [(hy2_other u_edge.succ hnot_y1).1, hy1_u]
    have hz2_u : oL z₂ u_edge.succ.succ = 2 := by
      rw [(hz2_other u_edge.succ hnot_z1).1, hz1_u]
    have hy2_v : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 * (m + 1) + 1 := by
      rw [(hy2_same 0 (SameCycle.refl _ _)).1, hy1_0, hv_oL₀]; omega
    have hnot_y2 : ¬ y₂.SameCycle (0 : Fin (d - 2 + 1)).succ u_edge.succ.succ := by
      intro hsc
      exact hnot_y1 ((sameCycle_swap_zero_mul_iff y₁ 0 0 u_edge.succ).mp hsc)
    have hx2_v : oL x₂ (y₂ (0 : Fin (d - 2 + 1)).succ) = f₀ + 1 := by
      have hy10_ne0 : y₁ 0 ≠ 0 := by rw [hy1_apply0]; exact Fin.succ_ne_zero _
      have hy2_val : y₂ (0 : Fin (d - 2 + 1)).succ = (y₁ 0).succ := by
        show t (ext0 y₁ (0 : Fin (d - 2 + 1)).succ) = (y₁ 0).succ
        rw [ext0_succ]
        exact swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [hy2_val]
      have hconj : x₂ = t * ext0 x₁ * t⁻¹ := by simp [x₂, t]
      have hcard : (orbSet x₂ (y₁ 0).succ).card = (orbSet (ext0 x₁) (t (y₁ 0).succ)).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha
          rw [mem_orbSet] at ha ⊢
          rcases ha with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply] at hk
          have h2 := congrArg t hk
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti] at h2
          simpa [t] using h2
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb
          rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet]
          rcases hb with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [hconj, conj_zpow, Perm.mul_apply, Perm.mul_apply]
          have hti : t⁻¹ (y₁ 0).succ = t (y₁ 0).succ := by simp [t]
          rw [hti, hk]
      have ht_fix : t (y₁ 0).succ = (y₁ 0).succ :=
        swap_apply_of_ne_of_ne (fun h => hy10_ne0 (Fin.succ_inj.mp h)) (Fin.succ_ne_zero _)
      rw [oL, hcard, ht_fix, ← oL, ext0_oL_succ, hx1_y10]
    have hdim : d - 2 + 1 + 1 = d := by omega
    have hf1_eq : b_rem.card + c_rem.card + (m + 1) + 2 = f₀ + 1 := by omega
    have hres : ∃ (x y z : Perm (Fin (d - 2 + 1 + 1))) (u_edge v_odd : Fin (d - 2 + 1 + 1)),
        x * y * z = 1 ∧ Transitive x y z ∧
        fullCycleType x = (b_rem.card + c_rem.card + (m + 1) + 2) ::ₘ
          Multiset.replicate ((d - 2 + 1 + 1) - (b_rem.card + c_rem.card + (m + 1) + 2)) 1 ∧
        fullCycleType y = 2 ::ₘ (2 * (m + 1) + 1) ::ₘ b_rem ∧
        fullCycleType z = 2 ::ₘ (Multiset.replicate (m + 1) 2 + c_rem) ∧
        oL y u_edge = 2 ∧ oL z u_edge = 2 ∧
        oL y v_odd = 2 * (m + 1) + 1 ∧
        oL x (y v_odd) = b_rem.card + c_rem.card + (m + 1) + 2 ∧
        ¬ y.SameCycle v_odd u_edge := by
      refine ⟨x₂, y₂, z₂, u_edge.succ.succ, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂,
        ?_, hfy₂_eq, hfz₂_eq, hy2_u, hz2_u, hy2_v, ?_, hnot_y2⟩
      · rw [hf1_eq, show d - 2 + 1 + 1 - (f₀ + 1) = d - (f₀ + 1) by omega]; exact hfx₂_eq
      · rw [hf1_eq]; exact hx2_v
    exact hdim ▸ hres

/-- Marked `(2, 2)` multi-tree edge whenever `b` contains an odd `2m + 1` and `c` contains
    at least `m` copies of `2`. -/
private lemma multiTree_edge_22_of_odd_twos {d m : ℕ} {b_rem c_rem : Multiset ℕ}
    (hcr_ne : c_rem ≠ 0)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + (2 * m + 1) + b_rem.sum = d)
    (hcsum : 2 + 2 * m + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 2 * m + 2 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ (2 * m + 1) ::ₘ b_rem) (2 ::ₘ (Multiset.replicate m 2 + c_rem)) 2 2 := by
  rcases multiTree_edge_22_odd_aux m hcr_ne hbr_pos hcr_pos hbsum hcsum hle with
    ⟨x, y, z, u_edge, _, hxyz, htr, hfx, hfy, hfz, hyu, hzu, _, _, _⟩
  refine ⟨x, y, z, u_edge, hxyz, htr, ?_, hfy, hfz, hyu, hzu⟩
  have hcard : (2 ::ₘ (2 * m + 1) ::ₘ b_rem).card +
      (2 ::ₘ (Multiset.replicate m 2 + c_rem)).card - 1 = b_rem.card + c_rem.card + m + 2 := by
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]; omega
  rw [hcard]; exact hfx

private def formPermProd {d : ℕ} : List (List (Fin d)) → Perm (Fin d)
  | [] => 1
  | l :: ls => l.formPerm * formPermProd ls

private lemma formPermProd_apply_ne {d : ℕ} (L : List (List (Fin d))) (x : Fin d)
    (hne : formPermProd L x ≠ x) : ∃ l ∈ L, x ∈ l := by
  induction L with
  | nil => simp [formPermProd] at hne
  | cons l ls ih =>
    by_cases hls : formPermProd ls x = x
    · refine ⟨l, by simp, ?_⟩
      by_contra hnot
      have hl : l.formPerm x ≠ x := by
        simpa [formPermProd, Perm.mul_apply, hls] using hne
      exact hl (List.formPerm_apply_of_notMem hnot)
    · rcases ih hls with ⟨l', hl', hxl'⟩
      exact ⟨l', List.mem_cons_of_mem _ hl', hxl'⟩

private lemma cycleType_formPermProd {d : ℕ} (L : List (List (Fin d)))
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    (formPermProd L).cycleType = (L.map List.length : Multiset ℕ) := by
  induction L with
  | nil => simp [formPermProd]
  | cons l ls ih =>
    rw [List.pairwise_cons] at hdisj
    have hl_nd : l.Nodup := hnodup l (by simp)
    have hl_len : 2 ≤ l.length := hlen l (by simp)
    have hdisj_perm : Equiv.Perm.Disjoint l.formPerm (formPermProd ls) := by
      intro x
      by_cases hx : x ∈ l
      · right; by_contra hne
        rcases formPermProd_apply_ne ls x hne with ⟨l', hl', hxl'⟩
        exact hdisj.1 l' hl' x hx hxl'
      · left; exact List.formPerm_apply_of_notMem hx
    have hcyc : l.formPerm.cycleType = {l.length} := by
      have hc := (List.isCycle_formPerm hl_nd hl_len).cycleType
      have hcard : l.formPerm.support.card = l.length := by
        rw [List.support_formPerm_of_nodup l hl_nd
          (by intro x hx; have := congrArg List.length hx; simp at this; omega)]
        exact List.toFinset_card_of_nodup hl_nd
      rw [hc, hcard]
    have hih := ih (fun l' hl' => hnodup l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl')) hdisj.2
    simp only [formPermProd, hdisj_perm.cycleType_mul, hcyc, hih, List.map_cons,
      Multiset.singleton_add]
    rfl

private def applyPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Perm (Fin d)
  | [] => 1
  | false :: ps => y * applyPath y z ps
  | true :: ps => z * applyPath y z ps

private def evalPath {d : ℕ} (y z : Perm (Fin d)) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => y (evalPath y z ps v)
  | true :: ps, v => z (evalPath y z ps v)

private lemma applyPath_eq_evalPath {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) (v : Fin d) :
    applyPath y z ps v = evalPath y z ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [applyPath, evalPath, ih]

private lemma applyPath_mem {d : ℕ} (y z : Perm (Fin d)) (ps : List Bool) :
    applyPath y z ps ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
  induction ps with
  | nil => exact Subgroup.one_mem _
  | cons b ps ih =>
    cases b
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) ih

private def evalPathFun {d : ℕ} (fy fz : Fin d → Fin d) : List Bool → Fin d → Fin d
  | [], v => v
  | false :: ps, v => fy (evalPathFun fy fz ps v)
  | true :: ps, v => fz (evalPathFun fy fz ps v)

private lemma evalPath_eq_evalPathFun {d : ℕ} (y z : Perm (Fin d)) (fy fz : Fin d → Fin d)
    (hy : ∀ v, y v = fy v) (hz : ∀ v, z v = fz v) (ps : List Bool) (v : Fin d) :
    evalPath y z ps v = evalPathFun fy fz ps v := by
  induction ps with
  | nil => rfl
  | cons b ps ih => cases b <;> simp [evalPath, evalPathFun, hy, hz, ih]

private lemma fullCycleType_of_formPermProd {d : ℕ} (p : Perm (Fin d))
    (L : List (List (Fin d))) (hp : p = formPermProd L)
    (hnodup : ∀ l ∈ L, l.Nodup) (hlen : ∀ l ∈ L, 2 ≤ l.length)
    (hdisj : L.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2)) :
    fullCycleType p = (L.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (L.map List.length).sum) 1 := by
  subst hp
  simp only [fullCycleType, cycleType_formPermProd L hnodup hlen hdisj, Multiset.sum_coe]

private def HasFaceB1 (d q p s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = q ::ₘ p ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = 1 ∧ oL x (y u) = p

private def HasTwoFaceB1 (d p q s : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u₁ u₂ : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u₁ = 1 ∧ oL y u₂ = 1 ∧ u₁ ≠ u₂ ∧
    oL x (y u₁) = p ∧ oL x (y u₂) = q ∧ ¬ x.SameCycle (y u₁) (y u₂)

private lemma HasFaceB1.toRealizable {d q p s : ℕ} {b c : Multiset ℕ}
    (h : HasFaceB1 d q p s b c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, hxyz, htr, hfx, hfy, hfz, _, _⟩; exact ⟨x, y, z, by rw [hfx, Multiset.cons_swap], hfy, hfz, hxyz, htr⟩

private lemma glue_twoFaceB1_to_face {d₁ d₂ p₁ q₁ s₁ w₂ k₂ : ℕ}
    {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
    (h1 : HasTwoFaceB1 d₁ p₁ q₁ s₁ (1 ::ₘ 1 ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
    HasFaceB1 (d₁ + d₂) (q₁ + k₂) p₁ (s₁ + (d₂ - k₂))
      (1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) (c₁ + c₂) := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, u₂, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁,
    hyu₁, hyu₂, hne_u, hxu₁, hxu₂, hnx_u⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂; have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩; rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₂)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₂))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₂ v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₂ v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₂ v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₂) (y₂ v₂)
  have hfy' : fullCycleType y' = 1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y; rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₂, hyv₂] at h
    have h2 : fullCycleType y' + ({1} + {w₂}) =
        (1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
      calc fullCycleType y' + ({1} + {w₂})
          = fullCycleType y' + {1, w₂} := by rfl
        _ = (1 ::ₘ 1 ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {1 + w₂} := h
        _ = (1 ::ₘ (w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
          rw [show 1 + w₂ = w₂ + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = (q₁ + k₂) ::ₘ p₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x; rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₂, hxv₂] at h
    have h2 : fullCycleType x' + ({q₁} + {k₂}) =
        ((q₁ + k₂) ::ₘ p₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1) + ({q₁} + {k₂}) := by
      calc fullCycleType x' + ({q₁} + {k₂})
          = fullCycleType x' + {q₁, k₂} := by rfl
        _ = (p₁ ::ₘ q₁ ::ₘ Multiset.replicate s₁ 1) +
            (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {q₁ + k₂} := h
        _ = ((q₁ + k₂) ::ₘ p₁ ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1) + ({q₁} + {k₂}) := by
          rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  let u' : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  have hyu₁_fix : y₁ u₁ = u₁ := (oL_eq_one_iff y₁ u₁).mp hyu₁; have hyu₂_fix : y₁ u₂ = u₂ := (oL_eq_one_iff y₁ u₂).mp hyu₂
  have hny1 : ¬ (permSum y₁ y₂).SameCycle i₁ u' := by
    rw [permSum_sameCycle_inl]; intro hsc; obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hfix : ∀ m : ℕ, (y₁ ^ m) u₂ = u₂ := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', Perm.mul_apply, ih, hyu₂_fix]
    rw [hfix n] at hn; exact hne_u hn.symm
  have hny2 : ¬ (permSum y₁ y₂).SameCycle i₂ u' := fun h =>
    permSum_not_sameCycle_lr y₁ y₂ u₁ v₂ h.symm
  have hyu' : oL y' u' = 1 := by
    rw [oL_mul_swap_other (permSum y₁ y₂) hny1 hny2, permSum_oL_inl, hyu₁]
  have hy'_u' : y' u' = finSumFinEquiv (Sum.inl (y₁ u₁)) := by
    have hne1 : u' ≠ i₁ := fun h => hny1 (h ▸ SameCycle.refl _ _); have hne2 : u' ≠ i₂ := fun h => hny2 (h ▸ SameCycle.refl _ _)
    change permSum y₁ y₂ (swap i₁ i₂ u') = finSumFinEquiv (Sum.inl (y₁ u₁))
    rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
  have hnx1 : ¬ (permSum x₁ x₂).SameCycle j₁ (y' u') := by
    rw [hy'_u', permSum_sameCycle_inl]; exact fun h => hnx_u h.symm
  have hnx2 : ¬ (permSum x₁ x₂).SameCycle j₂ (y' u') := by
    rw [hy'_u']; exact fun h => permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v₂) h.symm
  have hxu' : oL x' (y' u') = p₁ := by
    rw [oL_mul_swap_other (permSum x₁ x₂) hnx1 hnx2, hy'_u', permSum_oL_inl, hxu₁]
  exact ⟨x', y', z', u', hxyz', htr', hfx', hfy', hfz', hyu', hxu'⟩

private lemma glue_face_to_realizable {d₁ d₂ q₁ p₁ s₁ w₂ k₂ : ℕ}
    {b₁_rem b₂_rem c₁ c₂ : Multiset ℕ}
    (hk₂ : b₂_rem.card + 1 + c₂.card - 1 = k₂)
    (h1 : HasFaceB1 d₁ q₁ p₁ s₁ (1 ::ₘ b₁_rem) c₁)
    (h2 : HasMultiTree d₂ (w₂ ::ₘ b₂_rem) c₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x = q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1 ∧
      fullCycleType y = (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) ∧
      fullCycleType z = c₁ + c₂ ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h1 with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hxu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  have hk2_eq : (w₂ ::ₘ b₂_rem).card + c₂.card - 1 = k₂ := by simpa using hk₂
  rw [hk2_eq] at hgoL₂ hfx₂; have hw2_mem : w₂ ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hw2_mem with ⟨v₂0, hv₂0⟩; rcases hyf₂ v₂0 with ⟨v₂, hyv₂_sc, hxv₂_sc⟩
  have hyv₂ : oL y₂ v₂ = w₂ := by rw [← oL_of_sameCycle hyv₂_sc, hv₂0]
  have hxv₂ : oL x₂ (y₂ v₂) = k₂ := by rw [← oL_of_sameCycle hxv₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr v₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ v₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ v₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ v₂
  have hnot_y : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ v₂
  have hnot_x : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ v₂)
  have hfy' : fullCycleType y' = (w₂ + 1) ::ₘ (b₁_rem + b₂_rem) := by
    have h := fullCycleType_mul_swap (permSum y₁ y₂) hnot_y; rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyv₂] at h
    have h2 : fullCycleType y' + ({1} + {w₂}) =
        ((w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
      calc fullCycleType y' + ({1} + {w₂})
          = fullCycleType y' + {1, w₂} := by rfl
        _ = (1 ::ₘ b₁_rem) + (w₂ ::ₘ b₂_rem) + {1 + w₂} := h
        _ = ((w₂ + 1) ::ₘ (b₁_rem + b₂_rem)) + ({1} + {w₂}) := by
          rw [show 1 + w₂ = w₂ + 1 by omega]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  have hfz' : fullCycleType z' = c₁ + c₂ := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂]
  have hfx' : fullCycleType x' = q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1 := by
    have h := fullCycleType_mul_swap (permSum x₁ x₂) hnot_x; rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxv₂] at h
    have h2 : fullCycleType x' + ({p₁} + {k₂}) =
        (q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1) + ({p₁} + {k₂}) := by
      calc fullCycleType x' + ({p₁} + {k₂})
          = fullCycleType x' + {p₁, k₂} := by rfl
        _ = (q₁ ::ₘ p₁ ::ₘ Multiset.replicate s₁ 1) +
            (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {p₁ + k₂} := h
        _ = (q₁ ::ₘ (p₁ + k₂) ::ₘ Multiset.replicate (s₁ + (d₂ - k₂)) 1) + ({p₁} + {k₂}) := by
          rw [Multiset.replicate_add]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h2
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

private lemma mkBaseOrbit {d : ℕ} (x : Perm (Fin d)) (fx : Fin d → Fin d)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (u : Fin d) (r : ℕ) (hr : 0 < r)
    (hcyc : (fx^[r]) u = u)
    (hmin : ∀ k : Fin r, 0 < k.val → (fx^[k.val]) u ≠ u) :
    oL x u = r ∧ orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hcyc' : (x^[r]) u = u := by rw [hfx_iter]; exact hcyc
  have hmin' : ∀ k : Fin r, 0 < k.val → (x^[k.val]) u ≠ u := fun k hk => by rw [hfx_iter]; exact hmin k hk
  have hinj : Function.Injective (fun k : Fin r => (x^[k.val]) u) := by
    intro a b hab
    by_contra hne
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 : (x^[b.val - a.val]) ((x^[a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab.symm
      have h2 : (x^[a.val]) ((x^[b.val - a.val]) u) = (x^[a.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨b.val - a.val, by omega⟩ (show 0 < b.val - a.val by omega)
        ((x.bijective.iterate a.val).1 h2)
    · have h1 : (x^[a.val - b.val]) ((x^[b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]; exact hab
      have h2 : (x^[b.val]) ((x^[a.val - b.val]) u) = (x^[b.val]) u := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]; exact h1
      exact hmin' ⟨a.val - b.val, by omega⟩ (show 0 < a.val - b.val by omega)
        ((x.bijective.iterate b.val).1 h2)
  have horb : orbSet x u = Finset.univ.image (fun k : Fin r => (x^[k.val]) u) := by
    ext v; simp only [mem_orbSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hv
      obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq; refine ⟨⟨n % r, Nat.mod_lt n hr⟩, ?_⟩
      have hper : ∀ m : ℕ, (x ^ (r * m)) u = u := by
        have hrpow : (x ^ r) u = u := by rw [Equiv.Perm.coe_pow]; exact hcyc'
        intro m; induction m with
        | zero => simp
        | succ k ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, hrpow, ih]
      have hdiv : n = n % r + r * (n / r) := (Nat.mod_add_div n r).symm
      conv_rhs => rw [hdiv, pow_add, Perm.mul_apply, hper]
      rw [Equiv.Perm.coe_pow]
    · rintro ⟨k, rfl⟩
      exact ⟨(k.val : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩
  exact ⟨by rw [oL, horb, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], horb⟩

private lemma mkBaseTrans {d : ℕ} (hd : 0 < d) (x y z : Perm (Fin d))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (hfy_val : ∀ v : Fin d, y v = fy v)
    (hfz_val : ∀ v : Fin d, z v = fz v)
    (hfx_val : ∀ v : Fin d, x v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, hd⟩ = v) :
    x * y * z = 1 ∧ Transitive x y z := by
  have hmul_yzx : (y * z) * x = 1 := Equiv.ext fun v => by
    change y (z (x v)) = v
    rw [hfx_val, hfz_val, hfy_val]; exact hx_eq v
  have hxyz : x * y * z = 1 := by
    have hx_inv : x = (y * z)⁻¹ := eq_inv_of_mul_eq_one_right hmul_yzx; rw [hx_inv, mul_assoc, inv_mul_cancel]
  refine ⟨hxyz, ?_⟩; rw [transitive_iff_yz hxyz]
  let u₀ : Fin d := ⟨0, hd⟩
  intro i j
  have hgi : applyPath y z (paths i) u₀ = i := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths i
  have hgj : applyPath y z (paths j) u₀ = j := by
    rw [applyPath_eq_evalPath, evalPath_eq_evalPathFun y z fy fz hfy_val hfz_val]; exact hpaths j
  refine ⟨applyPath y z (paths j) * (applyPath y z (paths i))⁻¹,
    Subgroup.mul_mem _ (applyPath_mem y z (paths j))
      (Subgroup.inv_mem _ (applyPath_mem y z (paths i))), ?_⟩
  change applyPath y z (paths j) ((applyPath y z (paths i))⁻¹ i) = j
  have hinv : (applyPath y z (paths i))⁻¹ i = u₀ :=
    ((applyPath y z (paths i)).symm_apply_eq).mpr hgi.symm
  rw [hinv, hgj]

private lemma mkTwoFaceB1 {d p q s : ℕ} (hd : 1 < d) (hp : 0 < p) (hq : 0 < q)
    (Ly Lz Lx : List (List (Fin d)))
    (fy fz fx : Fin d → Fin d) (paths : Fin d → List Bool)
    (b c : Multiset ℕ)
    (hLy : (∀ l ∈ Ly, l.Nodup) ∧ (∀ l ∈ Ly, 2 ≤ l.length) ∧
      Ly.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLz : (∀ l ∈ Lz, l.Nodup) ∧ (∀ l ∈ Lz, 2 ≤ l.length) ∧
      Lz.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hLx : (∀ l ∈ Lx, l.Nodup) ∧ (∀ l ∈ Lx, 2 ≤ l.length) ∧
      Lx.Pairwise (fun l1 l2 => ∀ x ∈ l1, x ∉ l2))
    (hfy_val : ∀ v : Fin d, formPermProd Ly v = fy v)
    (hfz_val : ∀ v : Fin d, formPermProd Lz v = fz v)
    (hfx_val : ∀ v : Fin d, formPermProd Lx v = fx v)
    (hx_eq : ∀ v : Fin d, fy (fz (fx v)) = v)
    (hpaths : ∀ v : Fin d, evalPathFun fy fz (paths v) ⟨0, by omega⟩ = v)
    (hfx : (Lx.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lx.map List.length).sum) 1 = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hfy : (Ly.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Ly.map List.length).sum) 1 = b)
    (hfz : (Lz.map List.length : Multiset ℕ) +
      Multiset.replicate (d - (Lz.map List.length).sum) 1 = c)
    (hy0 : fy ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hy1 : fy ⟨1, hd⟩ = ⟨1, hd⟩)
    (hxp_cyc : (fx^[p]) ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hxp_min : ∀ k : Fin p, 0 < k.val → (fx^[k.val]) ⟨0, by omega⟩ ≠ ⟨0, by omega⟩)
    (hxq_cyc : (fx^[q]) ⟨1, hd⟩ = ⟨1, hd⟩)
    (hxq_min : ∀ k : Fin q, 0 < k.val → (fx^[k.val]) ⟨1, hd⟩ ≠ ⟨1, hd⟩)
    (hnx : ∀ k : Fin p, (fx^[k.val]) ⟨0, by omega⟩ ≠ ⟨1, hd⟩) :
    HasTwoFaceB1 d p q s b c := by
  let y := formPermProd Ly; let z := formPermProd Lz; let x := formPermProd Lx
  let u₁ : Fin d := ⟨0, by omega⟩; let u₂ : Fin d := ⟨1, hd⟩
  have htr := mkBaseTrans (by omega) x y z fy fz fx paths hfy_val hfz_val hfx_val hx_eq hpaths
  have hy_u₁ : y u₁ = u₁ := by rw [hfy_val]; exact hy0
  have hy_u₂ : y u₂ = u₂ := by rw [hfy_val]; exact hy1
  have h1 := mkBaseOrbit x fx hfx_val u₁ p hp hxp_cyc hxp_min
  have h2 := mkBaseOrbit x fx hfx_val u₂ q hq hxq_cyc hxq_min
  have hfx_iter : ∀ n v, (x^[n]) v = (fx^[n]) v := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih => intro v; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]; exact hfx_val _
  have hnx_sc : ¬ x.SameCycle (y u₁) (y u₂) := by
    rw [hy_u₁, hy_u₂]; intro hsc; have hmem : u₂ ∈ orbSet x u₁ := mem_orbSet.mpr hsc
    rw [h1.2, Finset.mem_image] at hmem; rcases hmem with ⟨k, _, hk⟩; rw [hfx_iter] at hk; exact hnx k hk
  refine ⟨x, y, z, u₁, u₂, htr.1, htr.2, ?_, ?_, ?_,
    (oL_eq_one_iff y u₁).mpr hy_u₁, (oL_eq_one_iff y u₂).mpr hy_u₂,
    by simp [u₁, u₂], by rw [hy_u₁]; exact h1.1, by rw [hy_u₂]; exact h2.1, hnx_sc⟩
  · rw [fullCycleType_of_formPermProd x Lx rfl hLx.1 hLx.2.1 hLx.2.2, hfx]
  · rw [fullCycleType_of_formPermProd y Ly rfl hLy.1 hLy.2.1 hLy.2.2, hfy]
  · rw [fullCycleType_of_formPermProd z Lz rfl hLz.1 hLz.2.1 hLz.2.2, hfz]

/-! ## Section 1: Exact 2-Edge Gluing Driver & `b = (w^r, 1^{b₁})` Boundary Hits -/

/-- Exact `s₁ ∈ [0, s]` existence for 2-edge gluing with `b_off = 1, c_off = 0` avoiding
    only the two degenerate corners `(w₁, v₁) = (1, 1)` and `(w - 1, v - 1)`. -/
private lemma h4_choose_s1_exact {f₁ s w v sb sc : ℕ}
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (h1 : f₁ ≤ sc + v - 1) (h2 : sc + 1 ≤ f₁ + s)
    (h3 : f₁ ≤ sb + w) (h4 : sb + 2 ≤ f₁ + s)
    (h5 : sc + 1 ≤ sb + w) (h6 : sb + 3 ≤ sc + v)
    (hnot_lo : ¬ (f₁ = sb + w ∧ f₁ = sc + v - 1))
    (hnot_hi : ¬ (f₁ + s = sb + 2 ∧ f₁ + s = sc + 1)) :
    ∃ s₁ : ℕ, s₁ ≤ s ∧
      sb + 2 ≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sb + w ∧
      sc + 1 ≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sc + v - 1 ∧
      sb + sc + 4 ≤ 2 * (f₁ + s₁) ∧
      2 * (f₁ + s₁) + 3 ≤ sb + sc + w + v + 1 := by
  let lo := max f₁ (max (sb + 2) (sc + 1))
  let hi := min (f₁ + s) (min (sb + w) (sc + v - 1))
  have hlohi : lo ≤ hi := by simp only [lo, hi]; omega
  by_cases h_eq : lo = hi
  · refine ⟨lo - f₁, by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
      by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
      by simp only [lo, hi] at *; omega, ?_, ?_⟩
    · simp only [lo, hi] at *; omega
    · simp only [lo, hi] at *; omega
  · by_cases h_lo_ok : sb + sc + 4 ≤ 2 * lo ∧ 2 * lo + 3 ≤ sb + sc + w + v + 1
    · refine ⟨lo - f₁, by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
        by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
        by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
        by simp only [lo, hi] at *; omega⟩
    · refine ⟨lo + 1 - f₁, by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
        by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
        by simp only [lo, hi] at *; omega, by simp only [lo, hi] at *; omega,
        by simp only [lo, hi] at *; omega⟩

/-- Build `Realizable d a b c` from an explicit split `Lb = B₁ + B₂`, `Lc = C₁ + C₂`
    and `s₁ ∈ [0, s]` via `glue_2edge_multiTree` with `b_off₁ = b_off₂ = 1`. -/
private lemma h4_glue_of_split {d p q s w v f₁ s₁ : ℕ}
    {a b c B₁ B₂ C₁ C₂ : Multiset ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hf1 : f₁ = q ∨ f₁ = p)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (B₁ + B₂))
    (hc_eq : c = v ::ₘ (C₁ + C₂))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : B₁.card + B₂.card + C₁.card + C₂.card = p + q - 4)
    (hcard1 : B₁.card + C₁.card = f₁ - 2)
    (hs1 : s₁ ≤ s)
    (hlo_b : B₁.sum + 2 ≤ f₁ + s₁) (hhi_b : f₁ + s₁ ≤ B₁.sum + w)
    (hlo_c : C₁.sum + 1 ≤ f₁ + s₁) (hhi_c : f₁ + s₁ ≤ C₁.sum + v - 1)
    (hsum_lo : B₁.sum + C₁.sum + 4 ≤ 2 * (f₁ + s₁))
    (hsum_hi : 2 * (f₁ + s₁) + 3 ≤ B₁.sum + C₁.sum + w + v + 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let f₂ := p + q - f₁
  let d₁ := f₁ + s₁
  let d₂ := f₂ + (s - s₁)
  let w₁ := d₁ - (B₁.sum + 1)
  let w₂ := w - w₁
  let v₁ := d₁ - C₁.sum
  let v₂ := v - v₁
  have hb_sum_eq : w + 2 + B₁.sum + B₂.sum = d := by
    have := congrArg Multiset.sum hb_eq
    simp only [Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hc_sum_eq : v + C₁.sum + C₂.sum = d := by
    have := congrArg Multiset.sum hc_eq
    simp only [Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hd_split : d₁ + d₂ = d := by omega
  have hB1_pos : ∀ x ∈ B₁, 0 < x := fun x hx =>
    hbpos x (by rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))))
  have hB2_pos : ∀ x ∈ B₂, 0 < x := fun x hx =>
    hbpos x (by rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))))
  have hC1_pos : ∀ y ∈ C₁, 0 < y := fun y hy =>
    hcpos y (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_pos : ∀ y ∈ C₂, 0 < y := fun y hy =>
    hcpos y (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ (1 ::ₘ B₁)) (v₁ ::ₘ C₁) w₁ v₁ := by
    apply universal_multiTree_edgeAt d₁
    · simp only [Multiset.card_cons]; omega
    · omega
    · omega
    · omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact hB1_pos x hx
    · exact hC1_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B₁)
  have ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ (1 ::ₘ B₂)) (v₂ ::ₘ C₂) w₂ v₂ := by
    apply universal_multiTree_edgeAt d₂
    · simp only [Multiset.card_cons]; omega
    · omega
    · omega
    · omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact hB2_pos x hx
    · exact hC2_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 B₂)
  rcases glue_2edge_multiTree ht₁ ht₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast hd_split
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha]
    have h1 : (1 ::ₘ B₁).card + C₁.card + 1 = f₁ := by simp only [Multiset.card_cons]; omega
    have h2 : (1 ::ₘ B₂).card + C₂.card + 1 = f₂ := by simp only [Multiset.card_cons]; omega
    have h3 : d₁ - f₁ = s₁ := by omega
    have h4 : d₂ - f₂ = s - s₁ := by omega
    rw [h1, h2, h3, h4]
    have hrep : Multiset.replicate s₁ 1 + Multiset.replicate (s - s₁) 1 =
        Multiset.replicate s 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le hs1]
    rcases hf1 with rfl | rfl
    · have hf2_eq : f₂ = p := by omega
      rw [hf2_eq, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap, hrep]
    · have hf2_eq : f₂ = q := by omega
      rw [hf2_eq, Multiset.cons_add, Multiset.add_cons, hrep]
  · rw [hfy, hb_eq]
    have hw_eq : w₁ + w₂ = w := by omega
    rw [hw_eq, Multiset.cons_add, Multiset.add_cons]
  · rw [hfz, hc_eq]
    have hv_eq : v₁ + v₂ = v := by omega
    rw [hv_eq]

/-- Split a sorted ascending list `L` whose elements are in `{1, w}` (`3 ≤ w`) into
    replicates of `1` and `w`, and extract a `k`-submultiset with exact sum in `[A, B]`
    whenever `B - A = w - 3` and `(B + 1 - minSum L k) % (w - 1) ≠ 0`. -/
private lemma sorted_1w_split_in_range {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {w k A B : ℕ} (hw3 : 3 ≤ w) (h1w : ∀ x ∈ L, x = 1 ∨ x = w)
    (hk : k ≤ L.length) (hBA : B = A + (w - 3))
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hmod : (B + 1 - minSum L k) % (w - 1) ≠ 0) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  let M : Multiset ℕ := (L : Multiset ℕ)
  let n1 := M.count 1
  let nw := M.count w
  have hM_eq : M = Multiset.replicate n1 1 + Multiset.replicate nw w := by
    apply Multiset.ext.mpr; intro x
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1
      have hne : w ≠ 1 := by omega
      simp [n1, hne]
    · by_cases hxw : x = w
      · rw [hxw]
        have hne : (1 : ℕ) ≠ w := by omega
        simp [nw, hne]
      · have h0 : M.count x = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases h1w x (Multiset.mem_coe.mp h) with rfl | rfl <;> contradiction)
        simp [h0, Ne.symm hx1, Ne.symm hxw]
  have hcardM : n1 + nw = L.length := by
    have := congrArg Multiset.card hM_eq
    simp only [M, Multiset.coe_card, Multiset.card_add, Multiset.card_replicate] at this
    omega
  have hL_eq : L = List.replicate n1 1 ++ List.replicate nw w := by
    have hperm : L.Perm (List.replicate n1 1 ++ List.replicate nw w) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
      exact hM_eq
    have hsort2 : (List.replicate n1 1 ++ List.replicate nw w).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
        List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      intro a ha b hb
      rw [List.mem_replicate.mp ha |>.2, List.mem_replicate.mp hb |>.2]; omega
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsort hsort2
  have hmin_eq : minSum L k = k + (k - n1) * (w - 1) := by
    rw [minSum, hL_eq, List.take_append, List.sum_append,
      List.take_replicate, List.take_replicate, List.sum_replicate, List.sum_replicate]
    simp only [List.length_replicate, smul_eq_mul, mul_one]
    rw [Nat.min_eq_left (by omega : k - n1 ≤ nw)]
    have hw_eq : (k - n1) * w = (k - n1) + (k - n1) * (w - 1) := by
      have h := Nat.mul_add (k - n1) 1 (w - 1)
      rw [mul_one, show 1 + (w - 1) = w by omega] at h; exact h
    omega
  have hmax_eq : maxSum L k = k + min k nw * (w - 1) := by
    have hmin_c : minSum L (L.length - k) = (L.length - k) + (L.length - k - n1) * (w - 1) := by
      set r := L.length - k
      rw [minSum, hL_eq, List.take_append, List.sum_append,
        List.take_replicate, List.take_replicate, List.sum_replicate, List.sum_replicate]
      simp only [List.length_replicate, smul_eq_mul, mul_one]
      rw [Nat.min_eq_left (by omega : r - n1 ≤ nw)]
      have hw_eq : (r - n1) * w = (r - n1) + (r - n1) * (w - 1) := by
        have h := Nat.mul_add (r - n1) 1 (w - 1)
        rw [mul_one, show 1 + (w - 1) = w by omega] at h; exact h
      omega
    have hsumL : L.sum = n1 + nw * w := by
      rw [hL_eq, List.sum_append, List.sum_replicate, List.sum_replicate]
      simp [smul_eq_mul]
    have hcompl : minSum L (L.length - k) + maxSum L k = L.sum := by
      have h := minSum_add_maxSum_compl L (by omega : L.length - k ≤ L.length)
      rwa [Nat.sub_sub_self hk] at h
    have haux : (L.length - k - n1) + min k nw = nw := by omega
    have hw_nw : nw * w = nw + nw * (w - 1) := by
      have h := Nat.mul_add nw 1 (w - 1)
      rw [mul_one, show 1 + (w - 1) = w by omega] at h; exact h
    have hmul_add : (L.length - k - n1) * (w - 1) + min k nw * (w - 1) = nw * (w - 1) := by
      rw [← Nat.add_mul, haux]
    omega
  let q_step := (B - minSum L k) / (w - 1)
  let r_step := (B - minSum L k) % (w - 1)
  have hqr : q_step * (w - 1) + r_step = B - minSum L k := by
    dsimp only [q_step, r_step]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hr_lt : r_step < w - 1 := Nat.mod_lt _ (by omega)
  have hr_ne : r_step ≠ w - 2 := by
    intro heq
    have hmul : (q_step + 1) * (w - 1) = q_step * (w - 1) + (w - 1) := by
      rw [Nat.add_mul, one_mul]
    have : B + 1 - minSum L k = (q_step + 1) * (w - 1) := by omega
    rw [this, Nat.mul_mod_left] at hmod; exact hmod rfl
  have hr_le : r_step ≤ w - 3 := by omega
  let t := (k - n1) + q_step
  have ht_sum : k + t * (w - 1) = B - r_step := by
    have : t * (w - 1) = (k - n1) * (w - 1) + q_step * (w - 1) := Nat.add_mul _ _ _
    omega
  have ht_le_min : t ≤ min k nw := by
    by_contra hgt
    have hgt' : min k nw + 1 ≤ t := by omega
    have : maxSum L k + (w - 1) ≤ k + t * (w - 1) := by
      rw [hmax_eq]
      have h1 := Nat.mul_le_mul_right (w - 1) hgt'
      rw [Nat.add_mul, one_mul] at h1
      omega
    omega
  have ht_le_k : t ≤ k := le_trans ht_le_min (Nat.min_le_left _ _)
  have ht_le_nw : t ≤ nw := le_trans ht_le_min (Nat.min_le_right _ _)
  have hkt_le_n1 : k - t ≤ n1 := by
    have hkn : k - n1 ≤ t := Nat.le_add_right _ _
    omega
  refine ⟨Multiset.replicate (k - t) 1 + Multiset.replicate t w,
    Multiset.replicate (n1 - (k - t)) 1 + Multiset.replicate (nw - t) w, ?_, ?_, ?_, ?_⟩
  · change M = _
    rw [hM_eq]
    have h1 : Multiset.replicate (k - t) 1 + Multiset.replicate (n1 - (k - t)) 1 =
        Multiset.replicate n1 1 := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le hkt_le_n1]
    have h2 : Multiset.replicate t w + Multiset.replicate (nw - t) w =
        Multiset.replicate nw w := by
      rw [← Multiset.replicate_add, Nat.add_sub_of_le ht_le_nw]
    rw [← h1, ← h2]; ac_rfl
  · simp only [Multiset.card_add, Multiset.card_replicate]; omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have : (k - t) + t * w = k + t * (w - 1) := by
      have h : t * w = t + t * (w - 1) := by
        have h1 := Nat.mul_add t 1 (w - 1); rw [mul_one, show 1 + (w - 1) = w by omega] at h1
        exact h1
      omega
    omega
  · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have : (k - t) + t * w = k + t * (w - 1) := by
      have h : t * w = t + t * (w - 1) := by
        have h1 := Nat.mul_add t 1 (w - 1); rw [mul_one, show 1 + (w - 1) = w by omega] at h1
        exact h1
      omega
    omega

/-- Either `L` has consecutive gap `≤ w - 2`, or every element of `L` is `1` or `w`. -/
private lemma maxGapOk_w_sub2_or_1w {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {w : ℕ} (hw3 : 3 ≤ w) (hlo : ∀ x ∈ L, 1 ≤ x) (hhi : ∀ x ∈ L, x ≤ w) :
    maxGapOk (w - 2) L ∨ (∀ x ∈ L, x = 1 ∨ x = w) := by
  by_cases hgap : maxGapOk (w - 2) L
  · exact Or.inl hgap
  · right
    unfold maxGapOk at hgap
    push Not at hgap
    rcases hgap with ⟨i, hi, hlt⟩
    have hi_len : i < L.length := by omega
    have hLi1 : L[i]'hi_len = 1 := by
      have h1 := hlo L[i] (List.getElem_mem hi_len)
      have h2 := hhi L[i + 1] (List.getElem_mem hi)
      omega
    have hLi2 : L[i + 1]'hi = w := by
      have h1 := hlo L[i] (List.getElem_mem hi_len)
      have h2 := hhi L[i + 1] (List.getElem_mem hi)
      omega
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
    by_cases hji : j ≤ i
    · left
      have h1 := hlo L[j] (List.getElem_mem hj)
      have h2 := list_getElem_mono_of_pairwise hsort hji hi_len
      omega
    · right
      have h1 := list_getElem_mono_of_pairwise hsort (by omega : i + 1 ≤ j) hj
      have h2 := hhi L[j] (List.getElem_mem hj)
      omega

/-- Exact `minSum L k % (w - 1) = k % (w - 1)` for a sorted list supported on `{1, w}`. -/
private lemma minSum_mod_of_1w {L : List ℕ} {w : ℕ} (hw3 : 3 ≤ w)
    (h1w : ∀ x ∈ L, x = 1 ∨ x = w) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k % (w - 1) = k % (w - 1) := by
  have hsub : ∀ (M : List ℕ), (∀ x ∈ M, x = 1 ∨ x = w) → M.sum % (w - 1) = M.length % (w - 1) := by
    intro M hM
    induction M with
    | nil => simp
    | cons a t ih =>
      have ha := hM a (List.mem_cons_self)
      have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons, List.length_cons]
      rcases ha with ha | ha
      · rw [ha, Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
      · have hw' : (w + t.sum) % (w - 1) = (1 + t.sum) % (w - 1) := by
          have h1 : w + t.sum = (w - 1) + (1 + t.sum) := by omega
          rw [h1, Nat.add_mod_left]
        rw [ha, hw', Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
  rw [minSum]
  have htake : ∀ x ∈ L.take k, x = 1 ∨ x = w := fun x hx => h1w x (List.mem_of_mem_take hx)
  rw [hsub (L.take k) htake, List.length_take, Nat.min_eq_left hk]

/-- Safe-interior realization: given `k` satisfying the 6 exact inequalities on `f₁ = q`
    plus `q ≤ Mc + v - 2` and `mc + 2 ≤ q + s`, construct a realization via Discrete IVT. -/
private lemma h4_realizable_safe_interior {d p q s w v k : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hk_le : k ≤ Lb.length) (hj_le : q - 2 - k ≤ Lc.length) (hk_q : k ≤ q - 2)
    (hL1 : q ≤ maxSum Lb k + w) (hU1 : minSum Lb k + 2 ≤ q + s)
    (hL2_int : minSum Lc (q - 2 - k) + 2 ≤ q + s)
    (hU2_int : q ≤ maxSum Lc (q - 2 - k) + v - 2)
    (hL3 : minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w)
    (hU3 : minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let j := q - 2 - k
  let L_sc := max (q + 2 - v) (minSum Lb k + 3 - v)
  let R_sc := min (q + s - 2) (maxSum Lb k + w - 1)
  have hgap_c : maxGapOk (v - 2) Lc := by
    intro i hi
    have h1 := hLc_lo Lc[i] (List.getElem_mem (by omega))
    have h2 := hLc_hi Lc[i + 1] (List.getElem_mem hi)
    omega
  have hmbM := minSum_le_maxSum hLb_sort hk_le
  have hLR_c : L_sc ≤ R_sc := by
    dsimp only [L_sc, R_sc]
    exact max_le
      (le_min (by clear * - hs2 hv3; omega) (by clear * - hw3 hv3 hwv7 hL1; omega))
      (le_min (by clear * - hU1 hv3; omega) (by clear * - hw3 hv3 hwv7 hmbM; omega))
  have hmin_c : minSum Lc j ≤ R_sc := by
    dsimp only [R_sc, j]
    exact le_min (by clear * - hL2_int; omega) (by clear * - hL3; omega)
  have hmax_c : L_sc ≤ maxSum Lc j := by
    dsimp only [L_sc, j]
    exact max_le (by clear * - hU2_int hv3; omega) (by clear * - hU3 hv3; omega)
  have hstep_c : L_sc ≤ minSum Lc j ∨ maxSum Lc j ≤ R_sc ∨ v - 2 ≤ R_sc - L_sc + 1 := by
    by_cases hL0 : L_sc = 0
    · exact Or.inl (by rw [hL0]; exact Nat.zero_le _)
    · right; right
      rcases max_choice (q + 2 - v) (minSum Lb k + 3 - v) with hL_eq | hL_eq <;>
      rcases min_choice (q + s - 2) (maxSum Lb k + w - 1) with hR_eq | hR_eq
      · change L_sc = q + 2 - v at hL_eq; change R_sc = q + s - 2 at hR_eq
        rw [hL_eq, hR_eq]; rw [hL_eq] at hL0; clear * - hL0 hs2 hv3; omega
      · change L_sc = q + 2 - v at hL_eq; change R_sc = maxSum Lb k + w - 1 at hR_eq
        rw [hL_eq, hR_eq]; rw [hL_eq] at hL0; clear * - hL0 hw3 hv3 hL1; omega
      · change L_sc = minSum Lb k + 3 - v at hL_eq; change R_sc = q + s - 2 at hR_eq
        rw [hL_eq, hR_eq]; rw [hL_eq] at hL0; clear * - hL0 hv3 hU1; omega
      · change L_sc = minSum Lb k + 3 - v at hL_eq; change R_sc = maxSum Lb k + w - 1 at hR_eq
        rw [hL_eq, hR_eq]; rw [hL_eq] at hL0; clear * - hL0 hw3 hv3 hmbM; omega
  rcases discrete_ivt_sorted hLc_sort hgap_c hj_le hLR_c hmin_c hmax_c hstep_c with
    ⟨C₁, C₂, hC_split, hC_card, hC_lo, hC_hi⟩
  have hC1_lo1 : q + 2 - v ≤ C₁.sum := le_trans (le_max_left _ _) hC_lo
  have hC1_lo2 : minSum Lb k + 3 - v ≤ C₁.sum := le_trans (le_max_right _ _) hC_lo
  have hC1_hi1 : C₁.sum ≤ q + s - 2 := le_trans hC_hi (min_le_left _ _)
  have hC1_hi2 : C₁.sum ≤ maxSum Lb k + w - 1 := le_trans hC_hi (min_le_right _ _)
  let A_b := max (q - w) (C₁.sum + 1 - w)
  let B_b := min (q + s - 2) (C₁.sum + v - 3)
  have hgap_b : maxGapOk (w - 1) Lb := maxGapOk_of_pos_le hLb_lo hLb_hi
  have hAB_b : A_b ≤ B_b := by
    dsimp only [A_b, B_b]
    exact max_le
      (le_min (by clear * - hs2 hw3; omega) (by clear * - hw3 hv3 hwv7 hC1_lo1; omega))
      (le_min (by clear * - hw3 hC1_hi1; omega) (by clear * - hw3 hv3 hwv7; omega))
  have hmin_b : minSum Lb k ≤ B_b := by
    dsimp only [B_b]
    exact le_min (by clear * - hU1; omega) (by clear * - hC1_lo2 hv3; omega)
  have hmax_b : A_b ≤ maxSum Lb k := by
    dsimp only [A_b]
    exact max_le (by clear * - hL1; omega) (by clear * - hC1_hi2 hw3; omega)
  have hstep_b : A_b ≤ minSum Lb k ∨ maxSum Lb k ≤ B_b ∨ w - 1 ≤ B_b - A_b + 1 := by
    by_cases hA0 : A_b = 0
    · exact Or.inl (by rw [hA0]; exact Nat.zero_le _)
    · right; right
      rcases max_choice (q - w) (C₁.sum + 1 - w) with hA_eq | hA_eq <;>
      rcases min_choice (q + s - 2) (C₁.sum + v - 3) with hB_eq | hB_eq
      · change A_b = q - w at hA_eq; change B_b = q + s - 2 at hB_eq
        rw [hA_eq, hB_eq]; rw [hA_eq] at hA0; clear * - hA0 hs2 hw3; omega
      · change A_b = q - w at hA_eq; change B_b = C₁.sum + v - 3 at hB_eq
        rw [hA_eq, hB_eq]; rw [hA_eq] at hA0; clear * - hA0 hw3 hv3 hC1_lo1; omega
      · change A_b = C₁.sum + 1 - w at hA_eq; change B_b = q + s - 2 at hB_eq
        rw [hA_eq, hB_eq]; rw [hA_eq] at hA0; clear * - hA0 hw3 hC1_hi1; omega
      · change A_b = C₁.sum + 1 - w at hA_eq; change B_b = C₁.sum + v - 3 at hB_eq
        rw [hA_eq, hB_eq]; rw [hA_eq] at hA0; clear * - hA0 hw3 hv3; omega
  rcases discrete_ivt_sorted hLb_sort hgap_b hk_le hAB_b hmin_b hmax_b hstep_b with
    ⟨B₁, B₂, hB_split, hB_card, hB_lo, hB_hi⟩
  have hB1_lo1 : q - w ≤ B₁.sum := le_trans (le_max_left _ _) hB_lo
  have hB1_lo2 : C₁.sum + 1 - w ≤ B₁.sum := le_trans (le_max_right _ _) hB_lo
  have hB1_hi1 : B₁.sum ≤ q + s - 2 := le_trans hB_hi (min_le_left _ _)
  have hB1_hi2 : B₁.sum ≤ C₁.sum + v - 3 := le_trans hB_hi (min_le_right _ _)
  rcases h4_choose_s1_exact (f₁ := q) (s := s) (sb := B₁.sum) (sc := C₁.sum) hw3 hv3 hwv7
      (by clear * - hp4 hpq hv3 hC1_lo1; omega)
      (by clear * - hp4 hpq hs2 hC1_hi1; omega)
      (by clear * - hw3 hB1_lo1; omega)
      (by clear * - hp4 hpq hs2 hB1_hi1; omega)
      (by clear * - hw3 hB1_lo2; omega)
      (by clear * - hv3 hB1_hi2; omega)
      (by clear * - hp4 hpq hv3 hC1_lo1; omega)
      (by clear * - hp4 hpq hs2 hC1_hi1; omega) with
    ⟨s₁, hs1, hsb_lo, hsb_hi, hsc_lo, hsc_hi, hsum_lo, hsum_hi⟩
  have hb_eq' : b = w ::ₘ 1 ::ₘ 1 ::ₘ (B₁ + B₂) := by rw [hb_eq, hB_split]
  have hc_eq' : c = v ::ₘ (C₁ + C₂) := by rw [hc_eq, hC_split]
  have hBC' : B₁.card + B₂.card + C₁.card + C₂.card = p + q - 4 := by
    have h1 := congrArg Multiset.card hB_split
    have h2 := congrArg Multiset.card hC_split
    simp only [Multiset.coe_card, Multiset.card_add] at h1 h2
    clear * - h1 h2 hBC; omega
  exact h4_glue_of_split ha hp4 hpq hs2 hd (Or.inl rfl) hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
    (by clear * - hB_card hC_card hk_q; omega)
    hs1 hsb_lo hsb_hi hsc_lo hsc_hi hsum_lo hsum_hi

/-- Boundary-low realization (`Mc(j) = q - v + 1`, `s₁ = 0`, `sc = Mc(j)`): succeeds whenever
    `Lb` admits a `k`-submultiset with sum in `[q - w + 1, q - 2]`. -/
private lemma h4_realizable_bdry_lo {d p q s w v k : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (_hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (_hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (_hLb_sort : Lb.Pairwise (· ≤ ·))
    (_hk_le : k ≤ Lb.length) (hj_le : q - 2 - k ≤ Lc.length) (hk_q : k ≤ q - 2)
    (hMc_eq : maxSum Lc (q - 2 - k) + v = q + 1)
    (hB_hit : ∃ B₁ B₂ : Multiset ℕ, (Lb : Multiset ℕ) = B₁ + B₂ ∧
      B₁.card = k ∧ q - w + 1 ≤ B₁.sum ∧ B₁.sum ≤ q - 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let j := q - 2 - k
  let S_c := Finset.univ.filter (fun i : Fin Lc.length => Lc.length - j ≤ i.val)
  rcases multiset_split_of_finset S_c with ⟨C₁, C₂, hC_split, hC_card, hC_sum⟩
  rw [finset_card_drop hj_le] at hC_card
  rw [sum_finset_drop hj_le] at hC_sum
  rcases hB_hit with ⟨B₁, B₂, hB_split, hB_card, hB_lo, hB_hi⟩
  have hb_eq' : b = w ::ₘ 1 ::ₘ 1 ::ₘ (B₁ + B₂) := by rw [hb_eq, hB_split]
  have hc_eq' : c = v ::ₘ (C₁ + C₂) := by rw [hc_eq, hC_split]
  have hBC' : B₁.card + B₂.card + C₁.card + C₂.card = p + q - 4 := by
    have h1 := congrArg Multiset.card hB_split
    have h2 := congrArg Multiset.card hC_split
    simp only [Multiset.coe_card, Multiset.card_add] at h1 h2; omega
  exact h4_glue_of_split ha hp4 hpq hs2 hd (Or.inl rfl) hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
    (by omega) (Nat.zero_le s)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Boundary-high realization (`mc(j) = q + s - 1`, `s₁ = s`, `sc = mc(j)`): succeeds whenever
    `Lb` admits a `k`-submultiset with sum in `[q + s - w, q + s - 3]`. -/
private lemma h4_realizable_bdry_hi {d p q s w v k : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (_hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (_hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (_hk_le : k ≤ Lb.length) (hj_le : q - 2 - k ≤ Lc.length) (hk_q : k ≤ q - 2)
    (hmc_eq : minSum Lc (q - 2 - k) + 1 = q + s)
    (hB_hit : ∃ B₁ B₂ : Multiset ℕ, (Lb : Multiset ℕ) = B₁ + B₂ ∧
      B₁.card = k ∧ q + s - w ≤ B₁.sum ∧ B₁.sum ≤ q + s - 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let j := q - 2 - k
  let S_c := Finset.univ.filter (fun i : Fin Lc.length => i.val < j)
  rcases multiset_split_of_finset S_c with ⟨C₁, C₂, hC_split, hC_card, hC_sum⟩
  rw [finset_card_take hj_le] at hC_card
  rw [sum_finset_take hj_le] at hC_sum
  rcases hB_hit with ⟨B₁, B₂, hB_split, hB_card, hB_lo, hB_hi⟩
  have hb_eq' : b = w ::ₘ 1 ::ₘ 1 ::ₘ (B₁ + B₂) := by rw [hb_eq, hB_split]
  have hc_eq' : c = v ::ₘ (C₁ + C₂) := by rw [hc_eq, hC_split]
  have hBC' : B₁.card + B₂.card + C₁.card + C₂.card = p + q - 4 := by
    have h1 := congrArg Multiset.card hB_split
    have h2 := congrArg Multiset.card hC_split
    simp only [Multiset.coe_card, Multiset.card_add] at h1 h2; omega
  exact h4_glue_of_split ha hp4 hpq hs2 hd (Or.inl rfl) hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
    (by omega) le_rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ## Section 2: Concrete Base Maps & Infinite Families E1 and E2 -/

/-- Concrete base map `base_E1_10`: `d = 10, a = {4, 4, 1, 1}, b = {4, 4, 1, 1}, c = {4, 2, 2, 2}`. -/
private lemma base_E1_10 :
    HasTwoFaceB1 10 4 4 2 (4 ::ₘ 4 ::ₘ 1 ::ₘ {1}) (2 ::ₘ 2 ::ₘ 4 ::ₘ {2}) :=
  mkTwoFaceB1 (d := 10) (p := 4) (q := 4) (s := 2) (by decide) (by decide) (by decide)
    [[2, 4, 6, 8], [3, 9, 5, 7]]
    [[0, 2], [1, 5], [3, 8, 6, 9], [4, 7]]
    [[0, 2, 3, 4], [1, 5, 6, 7]]
    ![0, 1, 4, 9, 6, 7, 8, 3, 2, 5]
    ![2, 5, 0, 8, 7, 1, 9, 4, 6, 3]
    ![2, 5, 3, 4, 0, 6, 7, 1, 8, 9]
    ![[], [true, false, true, false, false, true], [true], [false, true, false, true],
      [false, true], [false, true, false, false, true], [false, false, true],
      [true, false, true], [false, false, false, true], [true, false, false, true]]
    (4 ::ₘ 4 ::ₘ 1 ::ₘ {1}) (2 ::ₘ 2 ::ₘ 4 ::ₘ {2})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Helper multi-tree for Family E1: `d = 4t, f = 3t, s = t, b = {3, 1, 4^{t-1}}, c = {2^{2t}}`. -/
private lemma h4_E1_tree (t : ℕ) (ht : 1 ≤ t) :
    HasMultiTree (4 * t) (3 ::ₘ (1 ::ₘ Multiset.replicate (t - 1) 4)) (Multiset.replicate (2 * t) 2) := by
  apply universal_multiTree (3 * t + 1)
  · simp only [Multiset.card_cons, Multiset.card_replicate]; omega
  · exact Multiset.cons_ne_zero
  · intro h; have := congrArg Multiset.card h; simp at this; omega
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · rw [(Multiset.mem_replicate.mp hx).2]; omega
  · intro y hy; rw [(Multiset.mem_replicate.mp hy).2]; omega
  · simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
  · simp only [Multiset.sum_replicate, smul_eq_mul]; omega
  · have hg : ((3 ::ₘ (1 ::ₘ Multiset.replicate (t - 1) 4)) + Multiset.replicate (2 * t) 2).gcd = 1 :=
      multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl
        (Multiset.mem_cons_of_mem (Multiset.mem_cons_self 1 _))))
    rw [hg, one_mul]
    simp only [Multiset.card_cons, Multiset.card_replicate]; omega

/-- Family E1: `p = 3t₁ + 4, q = 3t₂ + 4, s = t₁ + t₂ + 2, b = {4^{s}, 1, 1}, c = {4, 2^{2s-1}}`. -/
private lemma realizable_E1 (t₁ t₂ : ℕ) :
    ∃ x y z : Perm (Fin (4 * (t₁ + t₂ + 2) + 2)),
      fullCycleType x = (3 * t₁ + 4) ::ₘ (3 * t₂ + 4) ::ₘ Multiset.replicate (t₁ + t₂ + 2) 1 ∧
      fullCycleType y = 1 ::ₘ 1 ::ₘ Multiset.replicate (t₁ + t₂ + 2) 4 ∧
      fullCycleType z = 4 ::ₘ Multiset.replicate (2 * (t₁ + t₂ + 2) - 1) 2 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbase : HasTwoFaceB1 10 4 4 2 (1 ::ₘ 1 ::ₘ Multiset.replicate 2 4)
      (4 ::ₘ Multiset.replicate 3 2) := by
    have hb := base_E1_10
    have h1 : (4 ::ₘ 4 ::ₘ 1 ::ₘ {1} : Multiset ℕ) = 1 ::ₘ 1 ::ₘ Multiset.replicate 2 4 := by decide
    have h2 : (2 ::ₘ 2 ::ₘ 4 ::ₘ {2} : Multiset ℕ) = 4 ::ₘ Multiset.replicate 3 2 := by decide
    rwa [h1, h2] at hb
  have hstep1 : HasFaceB1 (10 + 4 * t₂) (4 + 3 * t₂) 4 (2 + t₂)
      (1 ::ₘ Multiset.replicate (t₂ + 2) 4 + {1}) (4 ::ₘ Multiset.replicate (3 + 2 * t₂) 2) := by
    by_cases ht2 : t₂ = 0
    · subst ht2
      rcases hbase with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, _, _, hx1, _, _⟩
      refine ⟨x, y, z, u₁, hxyz, htr, ?_, ?_, ?_, hy1, hx1⟩
      · simpa using hfx
      · rw [hfy, multiset_add_singleton]
      · simpa using hfz
    · have ht2_ge : 1 ≤ t₂ := by omega
      have hmt := h4_E1_tree t₂ ht2_ge
      have hk2 : (1 ::ₘ Multiset.replicate (t₂ - 1) 4).card + 1 +
          (Multiset.replicate (2 * t₂) 2).card - 1 = 3 * t₂ := by
        simp only [Multiset.card_cons, Multiset.card_replicate]; omega
      have hgl := glue_twoFaceB1_to_face hk2 hbase hmt
      have hsub : 4 * t₂ - 3 * t₂ = t₂ := by omega
      rw [hsub] at hgl
      have hby : (1 ::ₘ (3 + 1) ::ₘ (Multiset.replicate 2 4 + (1 ::ₘ Multiset.replicate (t₂ - 1) 4))) =
          1 ::ₘ Multiset.replicate (t₂ + 2) 4 + {1} := by
        rw [multiset_add_singleton]
        have hrep : (4 : ℕ) ::ₘ (Multiset.replicate 2 4 + Multiset.replicate (t₂ - 1) 4) =
            Multiset.replicate (t₂ + 2) 4 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_succ]
          congr 1; omega
        rw [show (3 + 1 : ℕ) = 4 from rfl, ← hrep]
        simp only [← Multiset.singleton_add]; ac_rfl
      have hcz : (4 ::ₘ Multiset.replicate 3 2) + Multiset.replicate (2 * t₂) 2 =
          4 ::ₘ Multiset.replicate (3 + 2 * t₂) 2 := by
        rw [Multiset.cons_add, ← Multiset.replicate_add]
      rwa [hby, hcz] at hgl
  have hstep1' : HasFaceB1 (10 + 4 * t₂) (3 * t₂ + 4) 4 (2 + t₂)
      (1 ::ₘ (1 ::ₘ Multiset.replicate (t₂ + 2) 4)) (4 ::ₘ Multiset.replicate (3 + 2 * t₂) 2) := by
    have h1 : 1 ::ₘ Multiset.replicate (t₂ + 2) 4 + {1} =
        1 ::ₘ (1 ::ₘ Multiset.replicate (t₂ + 2) 4) := by
      rw [multiset_add_singleton, Multiset.cons_swap]
    have h2 : 4 + 3 * t₂ = 3 * t₂ + 4 := by omega
    rwa [h1, h2] at hstep1
  by_cases ht1 : t₁ = 0
  · subst ht1
    rcases hstep1'.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    apply realizable_cast (by omega : 10 + 4 * t₂ = 4 * (0 + t₂ + 2) + 2)
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, show (3 * 0 + 4 : ℕ) = 4 by omega, show 0 + t₂ + 2 = 2 + t₂ by omega]
    · rw [hfy, show 0 + t₂ + 2 = t₂ + 2 by omega]
    · rw [hfz, show 2 * (0 + t₂ + 2) - 1 = 3 + 2 * t₂ by omega]
  · have ht1_ge : 1 ≤ t₁ := by omega
    have hmt := h4_E1_tree t₁ ht1_ge
    have hk2 : (1 ::ₘ Multiset.replicate (t₁ - 1) 4).card + 1 +
        (Multiset.replicate (2 * t₁) 2).card - 1 = 3 * t₁ := by
      simp only [Multiset.card_cons, Multiset.card_replicate]; omega
    have hgl := glue_face_to_realizable hk2 hstep1' hmt
    rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    apply realizable_cast (by omega : 10 + 4 * t₂ + 4 * t₁ = 4 * (t₁ + t₂ + 2) + 2)
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, Multiset.cons_swap]
      have h1 : 4 + 3 * t₁ = 3 * t₁ + 4 := by omega
      have h2 : 2 + t₂ + (4 * t₁ - 3 * t₁) = t₁ + t₂ + 2 := by omega
      rw [h1, h2]
    · rw [hfy]
      have hrep : (4 : ℕ) ::ₘ (Multiset.replicate (t₂ + 2) 4 + Multiset.replicate (t₁ - 1) 4) =
          Multiset.replicate (t₁ + t₂ + 2) 4 := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap (3 + 1) 1,
        Multiset.cons_swap (3 + 1) 1]
      simpa [show 3 + 1 = 4 from rfl] using congrArg (1 ::ₘ 1 ::ₘ ·) hrep
    · rw [hfz, Multiset.cons_add, ← Multiset.replicate_add]
      congr 1; congr 1; omega

/-- Predicate for the Family E2 base map of black degree `v ≥ 3` (`d = 4v`, `a = {2v-1, 2v-1, 1, 1}`,
    `b = {3, 3, 3, 1^{4v-9}}`, `c = {v, v, v, v}`): carries two white leaves on distinct faces
    and four darts in pairwise-distinct `z`-cycles whose `y`-images lie 2-and-2 on the two faces. -/
private def HasE2Base (v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin (4 * v))) (u₁ u₂ e₁ e₂ e₃ e₄ : Fin (4 * v)),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (2 * v - 1) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1 ∧
    fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate (4 * v - 9) 1 ∧
    fullCycleType z = Multiset.replicate 4 v ∧
    oL y u₁ = 1 ∧ oL y u₂ = 1 ∧ u₁ ≠ u₂ ∧
    oL x (y u₁) = 2 * v - 1 ∧ oL x (y u₂) = 2 * v - 1 ∧ ¬ x.SameCycle (y u₁) (y u₂) ∧
    x.SameCycle (y u₁) (y e₁) ∧ x.SameCycle (y u₁) (y e₂) ∧
    x.SameCycle (y u₂) (y e₃) ∧ x.SameCycle (y u₂) (y e₄) ∧
    ¬ z.SameCycle e₁ e₂ ∧ ¬ z.SameCycle e₁ e₃ ∧ ¬ z.SameCycle e₁ e₄ ∧
    ¬ z.SameCycle e₂ e₃ ∧ ¬ z.SameCycle e₂ e₄ ∧ ¬ z.SameCycle e₃ e₄

/-- Single `lift_opB` helper tracking `oL x` and `x.SameCycle` on old darts. -/
private lemma lift_opB_x_props {m : ℕ} {x y z : Perm (Fin m)} (_hxyz : x * y * z = 1)
    (_htr : Transitive x y z) (u : Fin m) :
    let x' := ext0 x * swap (y u).succ (0 : Fin (m + 1))
    (∀ a b : Fin m, x'.SameCycle a.succ b.succ ↔ x.SameCycle a b) ∧
    (∀ e : Fin m, x.SameCycle (y u) e → oL x' e.succ = oL x e + 1) ∧
    (∀ e : Fin m, ¬ x.SameCycle (y u) e → oL x' e.succ = oL x e) := by
  intro x'
  have hdisj : ¬ (ext0 x).SameCycle (y u).succ (0 : Fin (m + 1)) := ext0_not_sameCycle_zero x (y u)
  refine ⟨fun a b => sameCycle_mul_swap_zero_iff x (y u) a b, ?_, ?_⟩
  · intro e he
    have hsc : x'.SameCycle (y u).succ e.succ :=
      (sameCycle_mul_swap_zero_iff x (y u) (y u) e).mpr he
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 x) hdisj, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle he]
  · intro e hne
    have h1 : ¬ (ext0 x).SameCycle (y u).succ e.succ := by
      rwa [ext0_sameCycle_iff]
    have h2 : ¬ (ext0 x).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero x e h.symm
    rw [oL_mul_swap_other (ext0 x) h1 h2, ext0_oL_succ]

/-- One step of the Family E2 base-map induction: `HasE2Base v → HasE2Base (v + 1)` via 4 `lift_opB`s. -/
private lemma hasE2Base_step {v : ℕ} (hv3 : 3 ≤ v) (hb : HasE2Base v) : HasE2Base (v + 1) := by
  rcases hb with ⟨x, y, z, u₁, u₂, e₁, e₂, e₃, e₄,
    hxyz, htr, hfx, hfy, hfz, hy1, hy2, hu12, hx1, hx2, hnx12,
    hxe1, hxe2, hxe3, hxe4, hz12, hz13, hz14, hz23, hz24, hz34⟩
  have hze : ∀ e : Fin (4 * v), oL z e = v := fun e => by
    have hm := oL_mem_fullCycleType z e; rw [hfz] at hm; exact (Multiset.mem_replicate.mp hm).2
  -- Step 1: lift_opB at e₁ (increments f1: 2v-1 -> 2v, z(e₁): v -> v+1)
  have hL1 := lift_opB hxyz htr e₁
  have hX1 := lift_opB_x_props hxyz htr e₁
  let x₁ := ext0 x * swap (y e₁).succ 0
  let y₁ := ext0 y
  let z₁ := swap e₁.succ 0 * ext0 z
  have hfx1 : fullCycleType x₁ = (2 * v) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1 := by
    have h1 := hL1.2.2.1
    rw [← oL_of_sameCycle hxe1, hx1, hfx] at h1
    have h2 : (2 * v - 1) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1 + {2 * v - 1 + 1} =
        ((2 * v) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1) + {2 * v - 1} := by
      rw [multiset_add_singleton, multiset_add_singleton, show 2 * v - 1 + 1 = 2 * v by omega]
      rw [Multiset.cons_swap]
    rw [h2] at h1; exact add_right_cancel h1
  have hfz1 : fullCycleType z₁ = (v + 1) ::ₘ Multiset.replicate 3 v := by
    have h1 := hL1.2.2.2.2.1
    rw [hze e₁, hfz] at h1
    have h2 : Multiset.replicate 4 v + {v + 1} = ((v + 1) ::ₘ Multiset.replicate 3 v) + {v} := by
      rw [multiset_add_singleton, multiset_add_singleton, show (4 : ℕ) = 3 + 1 from rfl,
        Multiset.replicate_succ, Multiset.cons_swap]
    rw [h2] at h1; exact add_right_cancel h1
  -- Step 2: lift_opB at e₂.succ (increments f1: 2v -> 2v+1, z(e₂): v -> v+1)
  have hL2 := lift_opB hL1.1 hL1.2.1 e₂.succ
  have hX2 := lift_opB_x_props hL1.1 hL1.2.1 e₂.succ
  let x₂ := ext0 x₁ * swap (y₁ e₂.succ).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap e₂.succ.succ 0 * ext0 z₁
  have hye1_eq : ∀ a : Fin (4 * v), y₁ a.succ = (y a).succ := fun a => ext0_succ y a
  have hx1_e2 : oL x₁ (y₁ e₂.succ) = 2 * v := by
    rw [hye1_eq, hX1.2.1 (y e₂) (hxe1.symm.trans hxe2), ← oL_of_sameCycle hxe2, hx1]; omega
  have hz1_e2 : oL z₁ e₂.succ = v := by
    rw [(hL1.2.2.2.2.2.2.2.2.1 e₂ hz12).1, hze e₂]
  have hfx2 : fullCycleType x₂ = (2 * v + 1) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1 := by
    have h1 := hL2.2.2.1
    rw [hx1_e2, hfx1] at h1
    have h2 : (2 * v) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1 + {2 * v + 1} =
        ((2 * v + 1) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1) + {2 * v} := by
      rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]
    rw [h2] at h1; exact add_right_cancel h1
  have hfz2 : fullCycleType z₂ = (v + 1) ::ₘ (v + 1) ::ₘ Multiset.replicate 2 v := by
    have h1 := hL2.2.2.2.2.1
    rw [hz1_e2, hfz1] at h1
    have h2 : (v + 1) ::ₘ Multiset.replicate 3 v + {v + 1} =
        ((v + 1) ::ₘ (v + 1) ::ₘ Multiset.replicate 2 v) + {v} := by
      rw [multiset_add_singleton, multiset_add_singleton, show (3 : ℕ) = 2 + 1 from rfl,
        Multiset.replicate_succ]
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [h2] at h1; exact add_right_cancel h1
  -- Step 3: lift_opB at e₃.succ.succ (increments f2: 2v-1 -> 2v, z(e₃): v -> v+1)
  have hL3 := lift_opB hL2.1 hL2.2.1 e₃.succ.succ
  have hX3 := lift_opB_x_props hL2.1 hL2.2.1 e₃.succ.succ
  let x₃ := ext0 x₂ * swap (y₂ e₃.succ.succ).succ 0
  let y₃ := ext0 y₂
  let z₃ := swap e₃.succ.succ.succ 0 * ext0 z₂
  have hye2_eq : ∀ a : Fin (4 * v), y₂ a.succ.succ = (y a).succ.succ := fun a => by
    simp only [y₂, y₁, ext0_succ]
  have hnx_e1_e3 : ¬ x.SameCycle (y e₁) (y e₃) := fun h =>
    hnx12 (hxe1.trans (h.trans hxe3.symm))
  have hnx_e2_e3 : ¬ x.SameCycle (y e₂) (y e₃) := fun h =>
    hnx12 (hxe2.trans (h.trans hxe3.symm))
  have hx2_e3 : oL x₂ (y₂ e₃.succ.succ) = 2 * v - 1 := by
    rw [hye2_eq]
    have hne2 : ¬ x₁.SameCycle (y₁ e₂.succ) (y e₃).succ := by
      rw [hye1_eq, hX1.1]; exact hnx_e2_e3
    rw [hX2.2.2 (y e₃).succ hne2, hX1.2.2 (y e₃) hnx_e1_e3, ← oL_of_sameCycle hxe3, hx2]
  have hz2_e3 : oL z₂ e₃.succ.succ = v := by
    have hnz23' : ¬ z₁.SameCycle e₂.succ e₃.succ := by
      have h := sameCycle_swap_zero_mul_iff z e₁ e₂ e₃
      exact fun hsc => hz23 (h.mp hsc)
    rw [(hL2.2.2.2.2.2.2.2.2.1 e₃.succ hnz23').1, (hL1.2.2.2.2.2.2.2.2.1 e₃ hz13).1, hze e₃]
  have hfx3 : fullCycleType x₃ = (2 * v + 1) ::ₘ (2 * v) ::ₘ Multiset.replicate 2 1 := by
    have h1 := hL3.2.2.1
    rw [hx2_e3, hfx2] at h1
    have h2 : (2 * v + 1) ::ₘ (2 * v - 1) ::ₘ Multiset.replicate 2 1 + {2 * v - 1 + 1} =
        ((2 * v + 1) ::ₘ (2 * v) ::ₘ Multiset.replicate 2 1) + {2 * v - 1} := by
      rw [multiset_add_singleton, multiset_add_singleton, show 2 * v - 1 + 1 = 2 * v by omega]
      rw [Multiset.cons_swap (2 * v) (2 * v + 1), Multiset.cons_swap (2 * v - 1) (2 * v + 1),
        Multiset.cons_swap (2 * v) (2 * v - 1)]
    rw [h2] at h1; exact add_right_cancel h1
  have hfz3 : fullCycleType z₃ = (v + 1) ::ₘ (v + 1) ::ₘ (v + 1) ::ₘ {v} := by
    have h1 := hL3.2.2.2.2.1
    rw [hz2_e3, hfz2] at h1
    have h2 : (v + 1) ::ₘ (v + 1) ::ₘ Multiset.replicate 2 v + {v + 1} =
        ((v + 1) ::ₘ (v + 1) ::ₘ (v + 1) ::ₘ {v}) + {v} := by
      rw [multiset_add_singleton, multiset_add_singleton,
        show Multiset.replicate 2 v = v ::ₘ {v} from rfl]
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [h2] at h1; exact add_right_cancel h1
  -- Step 4: lift_opB at e₄.succ.succ.succ (increments f2: 2v -> 2v+1, z(e₄): v -> v+1)
  have hL4 := lift_opB hL3.1 hL3.2.1 e₄.succ.succ.succ
  have hX4 := lift_opB_x_props hL3.1 hL3.2.1 e₄.succ.succ.succ
  let x₄ := ext0 x₃ * swap (y₃ e₄.succ.succ.succ).succ 0
  let y₄ := ext0 y₃
  let z₄ := swap e₄.succ.succ.succ.succ 0 * ext0 z₃
  have hye3_eq : ∀ a : Fin (4 * v), y₃ a.succ.succ.succ = (y a).succ.succ.succ := fun a => by
    simp only [y₃, y₂, y₁, ext0_succ]
  have hye4_eq : ∀ a : Fin (4 * v), y₄ a.succ.succ.succ.succ = (y a).succ.succ.succ.succ := fun a => by
    simp only [y₄, y₃, y₂, y₁, ext0_succ]
  have hnx_e1_e4 : ¬ x.SameCycle (y e₁) (y e₄) := fun h => hnx12 (hxe1.trans (h.trans hxe4.symm))
  have hnx_e2_e4 : ¬ x.SameCycle (y e₂) (y e₄) := fun h => hnx12 (hxe2.trans (h.trans hxe4.symm))
  have hx3_e4 : oL x₃ (y₃ e₄.succ.succ.succ) = 2 * v := by
    rw [hye3_eq]
    have hsc34 : x₂.SameCycle (y₂ e₃.succ.succ) (y e₄).succ.succ := by
      rw [hye2_eq, hX2.1, hX1.1]; exact hxe3.symm.trans hxe4
    rw [hX3.2.1 (y e₄).succ.succ hsc34]
    have hne2 : ¬ x₁.SameCycle (y₁ e₂.succ) (y e₄).succ := by
      rw [hye1_eq, hX1.1]; exact hnx_e2_e4
    rw [hX2.2.2 (y e₄).succ hne2, hX1.2.2 (y e₄) hnx_e1_e4, ← oL_of_sameCycle hxe4, hx2]; omega
  have hz3_e4 : oL z₃ e₄.succ.succ.succ = v := by
    have hnz34' : ¬ z₂.SameCycle e₃.succ.succ e₄.succ.succ := fun h =>
      hz34 ((sameCycle_swap_zero_mul_iff z e₁ e₃ e₄).mp
        ((sameCycle_swap_zero_mul_iff z₁ e₂.succ e₃.succ e₄.succ).mp h))
    have hnz24' : ¬ z₁.SameCycle e₂.succ e₄.succ := fun h =>
      hz24 ((sameCycle_swap_zero_mul_iff z e₁ e₂ e₄).mp h)
    rw [(hL3.2.2.2.2.2.2.2.2.1 e₄.succ.succ hnz34').1,
      (hL2.2.2.2.2.2.2.2.2.1 e₄.succ hnz24').1, (hL1.2.2.2.2.2.2.2.2.1 e₄ hz14).1, hze e₄]
  have hfx4 : fullCycleType x₄ = (2 * (v + 1) - 1) ::ₘ (2 * (v + 1) - 1) ::ₘ Multiset.replicate 2 1 := by
    have h1 := hL4.2.2.1
    rw [hx3_e4, hfx3] at h1
    have h2 : (2 * v + 1) ::ₘ (2 * v) ::ₘ Multiset.replicate 2 1 + {2 * v + 1} =
        ((2 * v + 1) ::ₘ (2 * v + 1) ::ₘ Multiset.replicate 2 1) + {2 * v} := by
      rw [multiset_add_singleton, multiset_add_singleton]
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [h2] at h1
    have h3 := add_right_cancel h1
    simpa [show 2 * (v + 1) - 1 = 2 * v + 1 by omega] using h3
  have hfy4 : fullCycleType y₄ = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate (4 * (v + 1) - 9) 1 := by
    rw [hL4.2.2.2.1, hL3.2.2.2.1, hL2.2.2.2.1, hL1.2.2.2.1, hfy]
    have hrep : Multiset.replicate (4 * v - 9) 1 + {1} + {1} + {1} + {1} =
        Multiset.replicate (4 * (v + 1) - 9) 1 := by
      simp only [multiset_add_singleton, ← Multiset.replicate_succ]; congr 1; omega
    simp only [Multiset.cons_add, hrep]
  have hfz4 : fullCycleType z₄ = Multiset.replicate 4 (v + 1) := by
    have h1 := hL4.2.2.2.2.1
    rw [hz3_e4, hfz3] at h1
    have h2 : (v + 1) ::ₘ (v + 1) ::ₘ (v + 1) ::ₘ {v} + {v + 1} =
        Multiset.replicate 4 (v + 1) + {v} := by
      rw [multiset_add_singleton, multiset_add_singleton,
        show Multiset.replicate 4 (v + 1) = (v + 1) ::ₘ (v + 1) ::ₘ (v + 1) ::ₘ {v + 1} from rfl]
      simp only [← Multiset.singleton_add]; ac_rfl
    rw [h2] at h1; exact add_right_cancel h1
  -- SameCycle preservation across all 4 steps
  have hx4_sc : ∀ a b : Fin (4 * v),
      x₄.SameCycle a.succ.succ.succ.succ b.succ.succ.succ.succ ↔ x.SameCycle a b := fun a b => by
    rw [hX4.1, hX3.1, hX2.1, hX1.1]
  have hz4_sc : ∀ a b : Fin (4 * v),
      z₄.SameCycle a.succ.succ.succ.succ b.succ.succ.succ.succ ↔ z.SameCycle a b := fun a b => by
    rw [sameCycle_swap_zero_mul_iff, sameCycle_swap_zero_mul_iff,
      sameCycle_swap_zero_mul_iff, sameCycle_swap_zero_mul_iff]
  have hoLy4 : ∀ a : Fin (4 * v), oL y₄ a.succ.succ.succ.succ = oL y a := fun a => by
    simp only [y₄, y₃, y₂, y₁, ext0_oL_succ]
  have hx4_u1 : oL x₄ (y₄ u₁.succ.succ.succ.succ) = 2 * (v + 1) - 1 := by
    rw [hye4_eq]
    have hne4 : ¬ x₃.SameCycle (y₃ e₄.succ.succ.succ) (y u₁).succ.succ.succ := by
      rw [hye3_eq, hX3.1, hX2.1, hX1.1]; exact fun h => hnx12 (hxe4.trans h).symm
    have hne3 : ¬ x₂.SameCycle (y₂ e₃.succ.succ) (y u₁).succ.succ := by
      rw [hye2_eq, hX2.1, hX1.1]; exact fun h => hnx12 (hxe3.trans h).symm
    have hsc2 : x₁.SameCycle (y₁ e₂.succ) (y u₁).succ := by
      rw [hye1_eq, hX1.1]; exact hxe2.symm
    rw [hX4.2.2 _ hne4, hX3.2.2 _ hne3, hX2.2.1 _ hsc2, hX1.2.1 _ hxe1.symm, hx1]; omega
  have hx4_u2 : oL x₄ (y₄ u₂.succ.succ.succ.succ) = 2 * (v + 1) - 1 := by
    rw [hye4_eq]
    have hsc4 : x₃.SameCycle (y₃ e₄.succ.succ.succ) (y u₂).succ.succ.succ := by
      rw [hye3_eq, hX3.1, hX2.1, hX1.1]; exact hxe4.symm
    have hsc3 : x₂.SameCycle (y₂ e₃.succ.succ) (y u₂).succ.succ := by
      rw [hye2_eq, hX2.1, hX1.1]; exact hxe3.symm
    have hne2 : ¬ x₁.SameCycle (y₁ e₂.succ) (y u₂).succ := by
      rw [hye1_eq, hX1.1]; exact fun h => hnx12 (hxe2.trans h)
    have hne1 : ¬ x.SameCycle (y e₁) (y u₂) := fun h => hnx12 (hxe1.trans h)
    rw [hX4.2.1 _ hsc4, hX3.2.1 _ hsc3, hX2.2.2 _ hne2, hX1.2.2 _ hne1, hx2]; omega
  have hcast_eq : 4 * v + 1 + 1 + 1 + 1 = 4 * (v + 1) := by omega
  have htr4 := hL4.2.1
  have hxyz4 := hL4.1
  have hsc_e1 : x₄.SameCycle (y₄ u₁.succ.succ.succ.succ) (y₄ e₁.succ.succ.succ.succ) := by
    rw [hye4_eq, hye4_eq, hx4_sc]; exact hxe1
  have hsc_e2 : x₄.SameCycle (y₄ u₁.succ.succ.succ.succ) (y₄ e₂.succ.succ.succ.succ) := by
    rw [hye4_eq, hye4_eq, hx4_sc]; exact hxe2
  have hsc_e3 : x₄.SameCycle (y₄ u₂.succ.succ.succ.succ) (y₄ e₃.succ.succ.succ.succ) := by
    rw [hye4_eq, hye4_eq, hx4_sc]; exact hxe3
  have hsc_e4 : x₄.SameCycle (y₄ u₂.succ.succ.succ.succ) (y₄ e₄.succ.succ.succ.succ) := by
    rw [hye4_eq, hye4_eq, hx4_sc]; exact hxe4
  have hnx4_12 : ¬ x₄.SameCycle (y₄ u₁.succ.succ.succ.succ) (y₄ u₂.succ.succ.succ.succ) := by
    rw [hye4_eq, hye4_eq, hx4_sc]; exact hnx12
  have hy4_u1 : oL y₄ u₁.succ.succ.succ.succ = 1 := by rw [hoLy4]; exact hy1
  have hy4_u2 : oL y₄ u₂.succ.succ.succ.succ = 1 := by rw [hoLy4]; exact hy2
  have hu4_ne : u₁.succ.succ.succ.succ ≠ u₂.succ.succ.succ.succ := fun h =>
    hu12 (Fin.succ_inj.mp (Fin.succ_inj.mp (Fin.succ_inj.mp (Fin.succ_inj.mp h))))
  have hz4_12 : ¬ z₄.SameCycle e₁.succ.succ.succ.succ e₂.succ.succ.succ.succ := by rw [hz4_sc]; exact hz12
  have hz4_13 : ¬ z₄.SameCycle e₁.succ.succ.succ.succ e₃.succ.succ.succ.succ := by rw [hz4_sc]; exact hz13
  have hz4_14 : ¬ z₄.SameCycle e₁.succ.succ.succ.succ e₄.succ.succ.succ.succ := by rw [hz4_sc]; exact hz14
  have hz4_23 : ¬ z₄.SameCycle e₂.succ.succ.succ.succ e₃.succ.succ.succ.succ := by rw [hz4_sc]; exact hz23
  have hz4_24 : ¬ z₄.SameCycle e₂.succ.succ.succ.succ e₄.succ.succ.succ.succ := by rw [hz4_sc]; exact hz24
  have hz4_34 : ¬ z₄.SameCycle e₃.succ.succ.succ.succ e₄.succ.succ.succ.succ := by rw [hz4_sc]; exact hz34
  have hcast : ∀ {m n : ℕ} (hm : m = n) (P : ℕ → Prop), P m → P n := fun hm _ h => hm ▸ h
  refine hcast hcast_eq (fun d =>
    ∃ (x y z : Perm (Fin d)) (u₁ u₂ e₁ e₂ e₃ e₄ : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      fullCycleType x = (2 * (v + 1) - 1) ::ₘ (2 * (v + 1) - 1) ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate (4 * (v + 1) - 9) 1 ∧
      fullCycleType z = Multiset.replicate 4 (v + 1) ∧
      oL y u₁ = 1 ∧ oL y u₂ = 1 ∧ u₁ ≠ u₂ ∧
      oL x (y u₁) = 2 * (v + 1) - 1 ∧ oL x (y u₂) = 2 * (v + 1) - 1 ∧
      ¬ x.SameCycle (y u₁) (y u₂) ∧
      x.SameCycle (y u₁) (y e₁) ∧ x.SameCycle (y u₁) (y e₂) ∧
      x.SameCycle (y u₂) (y e₃) ∧ x.SameCycle (y u₂) (y e₄) ∧
      ¬ z.SameCycle e₁ e₂ ∧ ¬ z.SameCycle e₁ e₃ ∧ ¬ z.SameCycle e₁ e₄ ∧
      ¬ z.SameCycle e₂ e₃ ∧ ¬ z.SameCycle e₂ e₄ ∧ ¬ z.SameCycle e₃ e₄)
    ⟨x₄, y₄, z₄, u₁.succ.succ.succ.succ, u₂.succ.succ.succ.succ,
      e₁.succ.succ.succ.succ, e₂.succ.succ.succ.succ, e₃.succ.succ.succ.succ, e₄.succ.succ.succ.succ,
      hxyz4, htr4, hfx4, hfy4, hfz4, hy4_u1, hy4_u2, hu4_ne, hx4_u1, hx4_u2, hnx4_12,
      hsc_e1, hsc_e2, hsc_e3, hsc_e4, hz4_12, hz4_13, hz4_14, hz4_23, hz4_24, hz4_34⟩

/-- Concrete `d = 12` base map for Family E2 (`v = 3`). -/
private lemma base_E2_12 : HasE2Base 3 := by
  let Ly : List (List (Fin 12)) := [[2, 4, 8], [3, 11, 7], [6, 10, 9]]
  let Lz : List (List (Fin 12)) := [[0, 2, 1], [3, 8, 11], [4, 7, 9], [5, 10, 6]]
  let Lx : List (List (Fin 12)) := [[0, 1, 2, 3, 4], [5, 6, 7, 8, 9]]
  let fy : Fin 12 → Fin 12 := ![0, 1, 4, 11, 8, 5, 10, 3, 2, 6, 9, 7]
  let fz : Fin 12 → Fin 12 := ![2, 0, 1, 8, 7, 10, 5, 9, 11, 4, 6, 3]
  let fx : Fin 12 → Fin 12 := ![1, 2, 3, 4, 0, 6, 7, 8, 9, 5, 10, 11]
  let paths : Fin 12 → List Bool :=
    ![[], [true, true], [true], [false, true, false, true], [false, true],
      [true, false, true, true, false, true], [false, true, true, false, true],
      [true, false, true], [false, false, true], [true, true, false, true],
      [false, false, true, true, false, true], [true, false, false, true]]
  let y := formPermProd Ly
  let z := formPermProd Lz
  let x := formPermProd Lx
  have hfy_v : ∀ i : Fin 12, y i = fy i := by decide
  have hfz_v : ∀ i : Fin 12, z i = fz i := by decide
  have hfx_v : ∀ i : Fin 12, x i = fx i := by decide
  have hmt := mkBaseTrans (by decide : 0 < 12) x y z fy fz fx paths hfy_v hfz_v hfx_v
    (by decide) (by decide)
  have hfx_ct : fullCycleType x = 5 ::ₘ 5 ::ₘ Multiset.replicate 2 1 := by
    rw [fullCycleType_of_formPermProd x Lx rfl (by decide) (by decide) (by decide)]; decide
  have hfy_ct : fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 3 1 := by
    rw [fullCycleType_of_formPermProd y Ly rfl (by decide) (by decide) (by decide)]; decide
  have hfz_ct : fullCycleType z = Multiset.replicate 4 3 := by
    rw [fullCycleType_of_formPermProd z Lz rfl (by decide) (by decide) (by decide)]; decide
  have ho_x0 := mkBaseOrbit x fx hfx_v (0 : Fin 12) 5 (by decide) (by decide) (by decide)
  have ho_x5 := mkBaseOrbit x fx hfx_v (5 : Fin 12) 5 (by decide) (by decide) (by decide)
  have ho_z0 := mkBaseOrbit z fz hfz_v (0 : Fin 12) 3 (by decide) (by decide) (by decide)
  have ho_z8 := mkBaseOrbit z fz hfz_v (8 : Fin 12) 3 (by decide) (by decide) (by decide)
  have ho_z4 := mkBaseOrbit z fz hfz_v (4 : Fin 12) 3 (by decide) (by decide) (by decide)
  have hpow_eq : ∀ (p : Perm (Fin 12)) (fp : Fin 12 → Fin 12), (∀ i, p i = fp i) →
      ∀ (k : ℕ) (a : Fin 12), (p^[k]) a = (fp^[k]) a := by
    intro p fp hp k
    induction k with
    | zero => intro a; rfl
    | succ k ih => intro a; simp only [Function.iterate_succ_apply', ih, hp]
  have hnot_sc : ∀ (p : Perm (Fin 12)) (fp : Fin 12 → Fin 12) (a b : Fin 12) (r : ℕ),
      (∀ i, p i = fp i) →
      orbSet p a = Finset.univ.image (fun k : Fin r => (p^[k.val]) a) →
      (∀ k : Fin r, (fp^[k.val]) a ≠ b) → ¬ p.SameCycle a b := by
    intro p fp a b r hp horb hne hsc
    have hmem : b ∈ orbSet p a := mem_orbSet.mpr hsc
    rw [horb, Finset.mem_image] at hmem
    rcases hmem with ⟨k, _, hk⟩
    rw [hpow_eq p fp hp] at hk
    exact hne k hk
  have hsc_pow : ∀ (p : Perm (Fin 12)) (fp : Fin 12 → Fin 12) (a b : Fin 12) (k : ℕ),
      (∀ i, p i = fp i) → (fp^[k]) a = b → p.SameCycle a b := by
    intro p fp a b k hp hk
    apply sameCycle_of_nat_pow (k := k)
    have h1 : ∀ n : ℕ, (p ^ n) a = (p^[n]) a := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, Function.iterate_succ_apply']
    rw [h1 k, hpow_eq p fp hp, hk]
  refine ⟨x, y, z, 0, 5, 0, 8, 4, 5, hmt.1, hmt.2, hfx_ct, hfy_ct, hfz_ct,
    (oL_eq_one_iff y 0).mpr (by rw [hfy_v]; decide),
    (oL_eq_one_iff y 5).mpr (by rw [hfy_v]; decide),
    by decide,
    by rw [hfy_v]; exact ho_x0.1,
    by rw [hfy_v]; exact ho_x5.1,
    by rw [hfy_v, hfy_v]; exact hnot_sc x fx 0 5 5 hfx_v ho_x0.2 (by decide),
    Perm.SameCycle.refl _ _,
    by rw [hfy_v, hfy_v]; exact hsc_pow x fx 0 2 2 hfx_v (by decide),
    by rw [hfy_v, hfy_v]; exact hsc_pow x fx 5 8 3 hfx_v (by decide),
    Perm.SameCycle.refl _ _,
    hnot_sc z fz 0 8 3 hfz_v ho_z0.2 (by decide),
    hnot_sc z fz 0 4 3 hfz_v ho_z0.2 (by decide),
    hnot_sc z fz 0 5 3 hfz_v ho_z0.2 (by decide),
    hnot_sc z fz 8 4 3 hfz_v ho_z8.2 (by decide),
    hnot_sc z fz 8 5 3 hfz_v ho_z8.2 (by decide),
    hnot_sc z fz 4 5 3 hfz_v ho_z4.2 (by decide)⟩

/-- Induction producing `HasE2Base v` for all `v ≥ 3`. -/
private lemma hasE2Base_all {v : ℕ} (hv3 : 3 ≤ v) : HasE2Base v := by
  induction v, hv3 using Nat.le_induction with
  | base => exact base_E2_12
  | succ k hk ih => exact hasE2Base_step hk ih

/-- Multi-tree for Family E2 gluing: `d = 2tv, f = 2tv, s = 0, b = {2, 3^{t-1}, 1^{2tv-3t+1}}, c = {v^{2t}}`. -/
private lemma h4_E2_tree {v t : ℕ} (hv4 : 4 ≤ v) (ht1 : 1 ≤ t) :
    HasMultiTree (2 * t * v)
      (2 ::ₘ (Multiset.replicate (t - 1) 3 + Multiset.replicate (2 * t * v - 3 * t + 1) 1))
      (Multiset.replicate (2 * t) v) := by
  apply universal_multiTree (2 * t * v + 1)
  · simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    have : 3 * t ≤ 2 * t * v := by nlinarith only [hv4, ht1]
    omega
  · exact Multiset.cons_ne_zero
  · intro h; have := congrArg Multiset.card h; simp at this; omega
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · omega
    · rcases Multiset.mem_add.mp hx with hx | hx
      · rw [(Multiset.mem_replicate.mp hx).2]; omega
      · rw [(Multiset.mem_replicate.mp hx).2]; omega
  · intro y hy; rw [(Multiset.mem_replicate.mp hy).2]; omega
  · simp only [Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have : 3 * t ≤ 2 * t * v := by nlinarith only [hv4, ht1]
    omega
  · simp only [Multiset.sum_replicate, smul_eq_mul]
  · have h1m : 1 ∈ (2 ::ₘ (Multiset.replicate (t - 1) 3 + Multiset.replicate (2 * t * v - 3 * t + 1) 1)) +
        Multiset.replicate (2 * t) v :=
      Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr
        (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))))
    rw [multiset_gcd_eq_one_of_mem_one h1m, one_mul]
    simp only [Multiset.card_cons, Multiset.card_add, Multiset.card_replicate]
    have : 3 * t ≤ 2 * t * v := by nlinarith only [hv4, ht1]
    omega

/-- Family E2: `p = 2r₁v - 1, q = 2r₂v - 1, s = 2, b = {3^{r₁+r₂+1}, 1^*}, c = {v^{2(r₁+r₂)}}`. -/
private lemma realizable_E2 {v r₁ r₂ : ℕ} (hv4 : 4 ≤ v) (hr1 : 1 ≤ r₁) (hr2 : 1 ≤ r₂) :
    ∃ x y z : Perm (Fin (2 * (r₁ + r₂) * v)),
      fullCycleType x = (2 * r₁ * v - 1) ::ₘ (2 * r₂ * v - 1) ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = Multiset.replicate (r₁ + r₂ + 1) 3 +
        Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1)) 1 ∧
      fullCycleType z = Multiset.replicate (2 * (r₁ + r₂)) v ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbase : HasTwoFaceB1 (4 * v) (2 * v - 1) (2 * v - 1) 2
      (1 ::ₘ 1 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate (4 * v - 11) 1))
      (Multiset.replicate 4 v) := by
    rcases hasE2Base_all (by omega : 3 ≤ v) with
      ⟨x, y, z, u₁, u₂, _, _, _, _, hxyz, htr, hfx, hfy, hfz, hy1, hy2, hu12, hx1, hx2, hnx12, _⟩
    refine ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, ?_, hfz, hy1, hy2, hu12, hx1, hx2, hnx12⟩
    rw [hfy]
    have hrep1 : Multiset.replicate (4 * v - 9) 1 = 1 ::ₘ 1 ::ₘ Multiset.replicate (4 * v - 11) 1 := by
      rw [← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1; omega
    rw [hrep1, show Multiset.replicate 3 3 = 3 ::ₘ 3 ::ₘ {3} from rfl]
    simp only [Multiset.cons_add, Multiset.singleton_add]
    rw [Multiset.cons_swap 3 1, Multiset.cons_swap 3 1, Multiset.cons_swap 3 1,
      Multiset.cons_swap 3 1, Multiset.cons_swap 3 1, Multiset.cons_swap 3 1]
  let t₁ := r₁ - 1
  let t₂ := r₂ - 1
  have hstep1 : HasFaceB1 (4 * v + 2 * t₂ * v) (2 * r₂ * v - 1) (2 * v - 1) 2
      (1 ::ₘ (Multiset.replicate (t₂ + 3) 3 + Multiset.replicate (4 * v + 2 * t₂ * v - 3 * (t₂ + 3) - 1) 1))
      (Multiset.replicate (4 + 2 * t₂) v) := by
    by_cases ht2 : t₂ = 0
    · have hr2_eq : r₂ = 1 := by omega
      subst hr2_eq
      simp only [ht2, mul_zero, zero_mul, add_zero, zero_add]
      rcases hbase with ⟨x, y, z, u₁, u₂, hxyz, htr, hfx, hfy, hfz, hy1, _, _, hx1, _, _⟩
      refine ⟨x, y, z, u₁, hxyz, htr, ?_, ?_, ?_, hy1, hx1⟩
      · simpa using hfx
      · rw [hfy]
        have hrep : 1 ::ₘ (Multiset.replicate 3 3 + Multiset.replicate (4 * v - 11) 1) =
            Multiset.replicate 3 3 + Multiset.replicate (4 * v - 3 * 3 - 1) 1 := by
          rw [← Multiset.add_cons, ← Multiset.replicate_succ]; congr 2; omega
        rw [hrep]
      · simpa using hfz
    · have ht2_ge : 1 ≤ t₂ := by omega
      have hmt := h4_E2_tree hv4 ht2_ge
      have hk2 : (Multiset.replicate (t₂ - 1) 3 + Multiset.replicate (2 * t₂ * v - 3 * t₂ + 1) 1).card + 1 +
          (Multiset.replicate (2 * t₂) v).card - 1 = 2 * t₂ * v := by
        simp only [Multiset.card_add, Multiset.card_replicate]
        have : 3 * t₂ ≤ 2 * t₂ * v := by nlinarith only [hv4, ht2_ge]
        omega
      have hgl := glue_twoFaceB1_to_face hk2 hbase hmt
      have hsub0 : 2 * t₂ * v - 2 * t₂ * v = 0 := Nat.sub_self _
      have hf2_eq : 2 * v - 1 + 2 * t₂ * v = 2 * r₂ * v - 1 := by
        have h : r₂ = t₂ + 1 := by omega
        have hmul : 2 * v + 2 * t₂ * v = 2 * r₂ * v := by rw [h]; ring
        omega
      have hcz : Multiset.replicate 4 v + Multiset.replicate (2 * t₂) v =
          Multiset.replicate (4 + 2 * t₂) v := (Multiset.replicate_add _ _ _).symm
      have hby : (1 ::ₘ (2 + 1) ::ₘ
          ((Multiset.replicate 3 3 + Multiset.replicate (4 * v - 11) 1) +
           (Multiset.replicate (t₂ - 1) 3 + Multiset.replicate (2 * t₂ * v - 3 * t₂ + 1) 1))) =
          1 ::ₘ (Multiset.replicate (t₂ + 3) 3 +
            Multiset.replicate (4 * v + 2 * t₂ * v - 3 * (t₂ + 3) - 1) 1) := by
        congr 1
        have h3 : (3 : ℕ) ::ₘ (Multiset.replicate 3 3 + Multiset.replicate (t₂ - 1) 3) =
            Multiset.replicate (t₂ + 3) 3 := by
          rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; omega
        have h1 : Multiset.replicate (4 * v - 11) 1 + Multiset.replicate (2 * t₂ * v - 3 * t₂ + 1) 1 =
            Multiset.replicate (4 * v + 2 * t₂ * v - 3 * (t₂ + 3) - 1) 1 := by
          rw [← Multiset.replicate_add]; congr 1
          have : 3 * t₂ ≤ 2 * t₂ * v := by nlinarith only [hv4, ht2_ge]
          omega
        rw [show 2 + 1 = 3 from rfl, ← h3, ← h1, Multiset.cons_add]; ac_rfl
      rw [hsub0, add_zero, hf2_eq, hcz, hby] at hgl
      exact hgl
  by_cases ht1 : t₁ = 0
  · have hr1_eq : r₁ = 1 := by omega
    subst hr1_eq
    rcases hstep1.toRealizable with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    have hd_eq : 4 * v + 2 * t₂ * v = 2 * (1 + r₂) * v := by
      have : r₂ = t₂ + 1 := by omega
      rw [this]; ring
    apply realizable_cast hd_eq
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]
    · rw [hfy]
      have h3 : t₂ + 3 = 1 + r₂ + 1 := by omega
      rw [h3, ← Multiset.add_cons, ← Multiset.replicate_succ]
      congr 1; congr 1
      have hge1 : 3 * (1 + r₂ + 1) + 1 ≤ 2 * (1 + r₂) * v := by nlinarith only [hv4, hr2]
      rw [hd_eq]; omega
    · rw [hfz]; congr 1; omega
  · have ht1_ge : 1 ≤ t₁ := by omega
    have hmt := h4_E2_tree hv4 ht1_ge
    have hk2 : (Multiset.replicate (t₁ - 1) 3 + Multiset.replicate (2 * t₁ * v - 3 * t₁ + 1) 1).card + 1 +
        (Multiset.replicate (2 * t₁) v).card - 1 = 2 * t₁ * v := by
      simp only [Multiset.card_add, Multiset.card_replicate]
      have : 3 * t₁ ≤ 2 * t₁ * v := by nlinarith only [hv4, ht1_ge]
      omega
    have hgl := glue_face_to_realizable hk2 hstep1 hmt
    rcases hgl with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    have hd_eq : 4 * v + 2 * t₂ * v + 2 * t₁ * v = 2 * (r₁ + r₂) * v := by
      have h1 : r₁ = t₁ + 1 := by omega
      have h2 : r₂ = t₂ + 1 := by omega
      rw [h1, h2]; ring
    apply realizable_cast hd_eq
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx, Multiset.cons_swap]
      have hsub0 : 2 * t₁ * v - 2 * t₁ * v = 0 := Nat.sub_self _
      have hf1_eq : 2 * v - 1 + 2 * t₁ * v = 2 * r₁ * v - 1 := by
        have h : r₁ = t₁ + 1 := by omega
        have hmul : 2 * v + 2 * t₁ * v = 2 * r₁ * v := by rw [h]; ring
        omega
      rw [hsub0, add_zero, hf1_eq]
    · rw [hfy]
      have h3 : (3 : ℕ) ::ₘ (Multiset.replicate (t₂ + 3) 3 + Multiset.replicate (t₁ - 1) 3) =
          Multiset.replicate (r₁ + r₂ + 1) 3 := by
        rw [← Multiset.replicate_add, ← Multiset.replicate_succ]; congr 1; omega
      have h1 : Multiset.replicate (4 * v + 2 * t₂ * v - 3 * (t₂ + 3) - 1) 1 +
          Multiset.replicate (2 * t₁ * v - 3 * t₁ + 1) 1 =
          Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1)) 1 := by
        rw [← Multiset.replicate_add]; congr 1
        have ha1 : 3 * (t₂ + 3) + 1 ≤ 4 * v + 2 * t₂ * v := by nlinarith only [hv4]
        have ha2 : 3 * t₁ ≤ 2 * t₁ * v := by nlinarith only [hv4, ht1_ge]
        omega
      rw [show 2 + 1 = 3 from rfl, ← h3, ← h1, Multiset.cons_add]; ac_rfl
    · rw [hfz, ← Multiset.replicate_add]; congr 1; omega

/-! ## Section 3: Exact 3-Interval 1D Helly on `f₁ = q` -/

/-- Endpoint `k_lo` satisfies `U₁ ∧ U₂ ∧ U₃` unconditionally. -/
private lemma h4_end_lo {p q s w v : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) :
    let k := max 0 (q - 2 - Lc.length)
    minSum Lb k + 2 ≤ q + s ∧
    q ≤ maxSum Lc (q - 2 - k) + v - 1 ∧
    minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v := by
  intro k
  have hk_le : k ≤ Lb.length := by simp only [k]; omega
  by_cases h0 : q - 2 ≤ Lc.length
  · have hk0 : k = 0 := by simp only [k]; omega
    have hj_eq : q - 2 - k = q - 2 := by omega
    have hmc0 : minSum Lb k = 0 := by rw [hk0, minSum]; simp
    have hMc : 2 * (q - 2) ≤ maxSum Lc (q - 2) := maxSum_ge_two_mul hLc_lo h0
    rw [hj_eq, hmc0]; omega
  · have hj_eq : q - 2 - k = Lc.length := by simp only [k]; omega
    have hMc : maxSum Lc Lc.length = Lc.sum := by rw [maxSum, Nat.sub_self, List.drop_zero]
    have hcompl := minSum_add_maxSum_compl Lb hk_le
    have htail : Lb.length - k ≤ maxSum Lb (Lb.length - k) :=
      maxSum_ge_k hLb_lo (Nat.sub_le _ _)
    have hdiff : Lb.length - k = p - 2 := by simp only [k]; omega
    rw [hj_eq, hMc]; omega

/-- Endpoint `k_hi` satisfies `L₁ ∧ L₂ ∧ L₃` unconditionally. -/
private lemma h4_end_hi {p q s w v : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) :
    let k := min Lb.length (q - 2)
    q ≤ maxSum Lb k + w ∧
    minSum Lc (q - 2 - k) + 1 ≤ q + s ∧
    minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w := by
  intro k
  by_cases h0 : q - 2 ≤ Lb.length
  · have hk_eq : k = q - 2 := by simp only [k]; omega
    have hj0 : q - 2 - k = 0 := by omega
    have hmc0 : minSum Lc 0 = 0 := by rw [minSum]; simp
    have hMb : q - 2 ≤ maxSum Lb (q - 2) := maxSum_ge_k hLb_lo h0
    rw [hj0, hmc0, hk_eq]; omega
  · have hk_eq : k = Lb.length := by simp only [k]; omega
    have hj_le : q - 2 - k ≤ Lc.length := by omega
    have hMb : maxSum Lb Lb.length = Lb.sum := by rw [maxSum, Nat.sub_self, List.drop_zero]
    have hcompl := minSum_add_maxSum_compl Lc hj_le
    have htail : 2 * (Lc.length - (q - 2 - k)) ≤ maxSum Lc (Lc.length - (q - 2 - k)) :=
      maxSum_ge_two_mul hLc_lo (Nat.sub_le _ _)
    have hdiff : Lc.length - (q - 2 - k) = p - 2 := by omega
    rw [hk_eq] at hcompl htail hdiff ⊢
    rw [hMb]; omega

/-- Impossibility of jumps `(1, 2)` and `(1, 3)` on `f₁ = q`. -/
private lemma h4_nojump_12_13 {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y)
    (hkB : k < Lb.length) (hj1 : 1 ≤ q - 2 - k) (hjC : q - 2 - k ≤ Lc.length)
    (_hB_ge : s - 1 ≤ Lb.length) (_hC_ge : s + 1 ≤ Lc.length)
    (hMb : maxSum Lb k + w < q) (hMc : maxSum Lc (q - 2 - k - 1) + v ≤ q + 1) : False := by
  let j1 := q - 2 - k - 1
  change maxSum Lc j1 + v ≤ q + 1 at hMc
  have hj1_le : j1 ≤ Lc.length := by omega
  have h1 := mul_maxSum_ge hLb_sort (by omega : k ≤ Lb.length)
  have h2 := mul_maxSum_ge hLc_sort hj1_le
  have hB1 : (k : ℤ) * ((p : ℤ) + 1) ≤ ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 4) := by
    have ha : (k : ℤ) * (Lb.sum : ℤ) ≤ (Lb.length : ℤ) * (maxSum Lb k : ℤ) := by
      exact_mod_cast h1
    have hb : (Lb.length : ℤ) = (k : ℤ) + ((Lb.length - k : ℕ) : ℤ) := by omega
    have hc : (p : ℤ) + 1 ≤ (Lb.sum : ℤ) - (maxSum Lb k : ℤ) := by omega
    have hd : (maxSum Lb k : ℤ) ≤ (q : ℤ) - 4 := by omega
    have hnn1 : (0 : ℤ) ≤ k := by omega
    have hnn2 : (0 : ℤ) ≤ ((Lb.length - k : ℕ) : ℤ) := by omega
    nlinarith only [ha, hb, hc, hd, hnn1, hnn2]
  have hC1 : (j1 : ℤ) * ((p : ℤ) + 1) ≤ ((Lc.length - j1 : ℕ) : ℤ) * ((q : ℤ) - 2) := by
    have ha : (j1 : ℤ) * (Lc.sum : ℤ) ≤ (Lc.length : ℤ) * (maxSum Lc j1 : ℤ) := by
      exact_mod_cast h2
    have hb : (Lc.length : ℤ) = (j1 : ℤ) + ((Lc.length - j1 : ℕ) : ℤ) := by omega
    have hc : (p : ℤ) + 1 ≤ (Lc.sum : ℤ) - (maxSum Lc j1 : ℤ) := by omega
    have hd : (maxSum Lc j1 : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hnn1 : (0 : ℤ) ≤ j1 := by omega
    have hnn2 : (0 : ℤ) ≤ ((Lc.length - j1 : ℕ) : ℤ) := by omega
    nlinarith only [ha, hb, hc, hd, hnn1, hnn2]
  have hsum_kj : (k : ℤ) + (j1 : ℤ) = (q : ℤ) - 3 := by omega
  have hsum_rem : ((Lb.length - k : ℕ) : ℤ) + ((Lc.length - j1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hnn_rem : (0 : ℤ) ≤ ((Lb.length - k : ℕ) : ℤ) := by omega
  have hp4_z : (4 : ℤ) ≤ p := by omega
  have hpq_z : (p : ℤ) ≤ q := by omega
  have hadd : ((q : ℤ) - 3) * ((p : ℤ) + 1) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 2) := by
    nlinarith only [hB1, hC1, hsum_kj, hsum_rem, hnn_rem]
  have hq5 : q ≤ 5 := by
    have : (q : ℤ) ≤ 5 := by nlinarith only [hadd, hp4_z, hpq_z]
    omega
  have hMc_ge : 2 * j1 ≤ maxSum Lc j1 := maxSum_ge_two_mul hLc_lo hj1_le
  by_cases hq4 : q = 4
  · have hp4_eq : p = 4 := by omega
    have hMb0 : maxSum Lb k = 0 := by omega
    have hk0 : k = 0 := by
      by_contra hne
      have h1z : (5 : ℤ) ≤ (k : ℤ) * ((p : ℤ) + 1) := by
        have hk1 : (1 : ℤ) ≤ k := by omega
        have hp_eq : (p : ℤ) = 4 := by omega
        nlinarith only [hk1, hp_eq]
      have h2z : ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 4) = 0 := by rw [hq4]; ring
      nlinarith only [hB1, h1z, h2z]
    have hj1_eq : j1 = 1 := by omega
    have hv3_eq : v = 3 := by omega
    have hMc2 : maxSum Lc 1 ≤ 2 := by rw [← hj1_eq]; omega
    have hSC_ge : Lc.sum ≥ 7 := by omega
    have hmul : 1 * Lc.sum ≤ Lc.length * maxSum Lc 1 := by simpa [hj1_eq] using h2
    have hC3 : Lc.length ≤ 3 := by omega
    nlinarith only [hmul, hMc2, hSC_ge, hC3]
  · have hq5_eq : q = 5 := by omega
    have hp5_eq : p = 5 := by
      have hqz : (q : ℤ) = 5 := by omega
      have : (p : ℤ) = 5 := by nlinarith only [hadd, hqz, hp4_z, hpq_z]
      omega
    have hk0 : k = 0 := by
      have hrem_le : ((Lb.length - k : ℕ) : ℤ) ≤ 4 := by omega
      have hpz : (p : ℤ) = 5 := by omega
      have hqz : (q : ℤ) = 5 := by omega
      by_contra hne
      have hk1 : (1 : ℤ) ≤ k := by omega
      nlinarith only [hB1, hrem_le, hpz, hqz, hk1]
    have hj1_eq : j1 = 2 := by omega
    omega

/-- Impossibility of jump `(3, 2)` on `f₁ = q`. -/
private lemma h4_nojump_32 {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hkB : k < Lb.length) (hj1 : 1 ≤ q - 2 - k) (hjC : q - 2 - k ≤ Lc.length)
    (hMb : maxSum Lb k + w ≤ q) (hMc : maxSum Lc (q - 2 - k - 1) + v ≤ q) : False := by
  let j1 := q - 2 - k - 1
  change maxSum Lc j1 + v ≤ q at hMc
  have h1 := mul_maxSum_ge hLb_sort (by omega : k ≤ Lb.length)
  have h2 := mul_maxSum_ge hLc_sort (by omega : j1 ≤ Lc.length)
  have hB1 : (k : ℤ) * (p : ℤ) ≤ ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 3) := by
    have ha : (k : ℤ) * (Lb.sum : ℤ) ≤ (Lb.length : ℤ) * (maxSum Lb k : ℤ) := by exact_mod_cast h1
    have hb : (Lb.length : ℤ) = (k : ℤ) + ((Lb.length - k : ℕ) : ℤ) := by omega
    have hc : (p : ℤ) ≤ (Lb.sum : ℤ) - (maxSum Lb k : ℤ) := by omega
    have hd : (maxSum Lb k : ℤ) ≤ (q : ℤ) - 3 := by omega
    have hnn1 : (0 : ℤ) ≤ k := by omega
    have hnn2 : (0 : ℤ) ≤ ((Lb.length - k : ℕ) : ℤ) := by omega
    nlinarith only [ha, hb, hc, hd, hnn1, hnn2]
  have hC1 : (j1 : ℤ) * (p : ℤ) ≤ ((Lc.length - j1 : ℕ) : ℤ) * ((q : ℤ) - 3) := by
    have ha : (j1 : ℤ) * (Lc.sum : ℤ) ≤ (Lc.length : ℤ) * (maxSum Lc j1 : ℤ) := by exact_mod_cast h2
    have hb : (Lc.length : ℤ) = (j1 : ℤ) + ((Lc.length - j1 : ℕ) : ℤ) := by omega
    have hc : (p : ℤ) ≤ (Lc.sum : ℤ) - (maxSum Lc j1 : ℤ) := by omega
    have hd : (maxSum Lc j1 : ℤ) ≤ (q : ℤ) - 3 := by omega
    have hnn1 : (0 : ℤ) ≤ j1 := by omega
    have hnn2 : (0 : ℤ) ≤ ((Lc.length - j1 : ℕ) : ℤ) := by omega
    nlinarith only [ha, hb, hc, hd, hnn1, hnn2]
  have hsum_kj : (k : ℤ) + (j1 : ℤ) = (q : ℤ) - 3 := by omega
  have hsum_rem : ((Lb.length - k : ℕ) : ℤ) + ((Lc.length - j1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  have hq4 : (4 : ℤ) ≤ q := by omega
  have hp4_z : (4 : ℤ) ≤ p := by omega
  nlinarith only [hB1, hC1, hsum_kj, hsum_rem, hq4, hp4_z]

/-- Impossibility of jumps `(2, 1)`, `(2, 3)`, and `(3, 1)` on `f₁ = q`. -/
private lemma h4_nojump_21_23_31 {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hs2 : 2 ≤ s) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLc_lo : ∀ y ∈ Lc, 2 ≤ y)
    (hkB : k < Lb.length) (hj1 : 1 ≤ q - 2 - k) (hjC : q - 2 - k ≤ Lc.length)
    (hmb : q + s ≤ minSum Lb (k + 1) + 2)
    (hsum : 2 * (q + s) ≤ minSum Lb (k + 1) + minSum Lc (q - 2 - k) + 2) : False := by
  let j := q - 2 - k
  change j ≤ Lc.length at hjC
  change 2 * (q + s) ≤ minSum Lb (k + 1) + minSum Lc j + 2 at hsum
  have hk1_le : k + 1 ≤ Lb.length := by omega
  have hb_tail : minSum Lb (k + 1) + 2 * (Lb.length - (k + 1)) ≤ Lb.sum := by
    rcases minSum_upper_weak hLb_sort hLb_lo hk1_le with h1 | h2
    · omega
    · exact h2
  have hc_tail : minSum Lc j + 2 * (Lc.length - j) ≤ Lc.sum := by
    have hcompl := minSum_add_maxSum_compl Lc hjC
    have h2 := maxSum_ge_two_mul hLc_lo (Nat.sub_le Lc.length j)
    omega
  omega

/-- Exact 3-interval 1D Helly dichotomy on `f₁ = q`: either some `k ∈ [k_lo, k_hi]`
    satisfies all 6 exact inequalities, or a pure `(3, 3)` jump occurs at some `k`. -/
private lemma h4_helly_dichotomy {p q s w v : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hB_ge : s - 1 ≤ Lb.length) (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v) :
    let lo := max 0 (q - 2 - Lc.length)
    let hi := min Lb.length (q - 2)
    (∃ k, lo ≤ k ∧ k ≤ hi ∧
      q ≤ maxSum Lb k + w ∧ minSum Lb k + 2 ≤ q + s ∧
      minSum Lc (q - 2 - k) + 1 ≤ q + s ∧ q ≤ maxSum Lc (q - 2 - k) + v - 1 ∧
      minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w ∧
      minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v) ∨
    (∃ k, lo ≤ k ∧ k < hi ∧
      minSum Lb (k + 1) + 2 ≤ q + s ∧ q ≤ maxSum Lc (q - 2 - (k + 1)) + v - 1 ∧
      maxSum Lb k + w < minSum Lc (q - 2 - k) + 1 ∧
      maxSum Lc (q - 2 - (k + 1)) + v < minSum Lb (k + 1) + 3) := by
  intro lo hi
  have hlohi : lo ≤ hi := by simp only [lo, hi]; omega
  let P₁ := fun k => q ≤ maxSum Lb k + w
  let P₂ := fun k => minSum Lc (q - 2 - k) + 1 ≤ q + s
  let P₃ := fun k => minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w
  let Q₁ := fun k => minSum Lb k + 2 ≤ q + s
  let Q₂ := fun k => q ≤ maxSum Lc (q - 2 - k) + v - 1
  let Q₃ := fun k => minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v
  by_cases hjump33 : ∃ k, lo ≤ k ∧ k < hi ∧ Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ ¬ P₃ k ∧ ¬ Q₃ (k + 1)
  · right
    rcases hjump33 with ⟨k, hklo, hkhi, hQ1, hQ2, hP3, hQ3⟩
    exact ⟨k, hklo, hkhi, hQ1, hQ2, Nat.lt_of_not_le hP3, Nat.lt_of_not_le hQ3⟩
  · left
    push Not at hjump33
    have hP_hi := h4_end_hi hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_lo hLc_lo
    have hQ_lo := h4_end_lo hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_lo hLc_lo
    have hres : ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
      refine helly_1d_3x3 hlohi P₁ P₂ P₃ Q₁ Q₂ Q₃ hP_hi hQ_lo ?_
      intro k hklo hkhi
      have hkB : k < Lb.length := by simp only [hi] at hkhi; omega
      have hj1 : 1 ≤ q - 2 - k := by simp only [hi] at hkhi; omega
      have hjC : q - 2 - k ≤ Lc.length := by simp only [lo] at hklo; omega
      have hgc_b : minSum Lb (k + 1) ≤ maxSum Lb k + w :=
        minSum_succ_le_maxSum_add_max hLb_sort hkB hLb_hi
      have hgc_c : minSum Lc (q - 2 - k) ≤ maxSum Lc (q - 2 - k - 1) + v := by
        have h1 := minSum_succ_le_maxSum_add_max hLc_sort (by omega : q - 2 - k - 1 < Lc.length) hLc_hi
        rwa [show q - 2 - k - 1 + 1 = q - 2 - k by omega] at h1
      have hsub_eq : q - 2 - (k + 1) = q - 2 - k - 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro hnp1
        have hMb : maxSum Lb k + w < q := Nat.lt_of_not_le hnp1
        refine ⟨by omega, ?_, ?_⟩
        · by_contra hnq2
          exact h4_nojump_12_13 hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort hLc_lo
            hkB hj1 hjC hB_ge hC_ge hMb (by rw [← hsub_eq]; omega)
        · by_contra hnq3
          exact h4_nojump_12_13 hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort hLc_lo
            hkB hj1 hjC hB_ge hC_ge hMb (by rw [← hsub_eq]; omega)
      · intro hnp2
        have hmc : q + s ≤ minSum Lc (q - 2 - k) := by
          have := Nat.lt_of_not_le hnp2; omega
        refine ⟨?_, ?_, ?_⟩
        · by_contra hnq1
          exact h4_nojump_21_23_31 hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
            (by omega) (by omega)
        · by_contra hnq2
          dsimp only [Q₂] at hnq2; rw [hsub_eq] at hnq2; omega
        · by_contra hnq3
          dsimp only [Q₃] at hnq3; rw [hsub_eq] at hnq3
          exact h4_nojump_21_23_31 hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
            (by omega) (by omega)
      · intro hnp3
        have hP3' : maxSum Lb k + w < minSum Lc (q - 2 - k) + 1 := Nat.lt_of_not_le hnp3
        have hQ1' : Q₁ (k + 1) := by
          by_contra hnq1
          exact h4_nojump_21_23_31 hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
            (by omega) (by omega)
        have hQ2' : Q₂ (k + 1) := by
          by_contra hnq2
          dsimp only [Q₂] at hnq2; rw [hsub_eq] at hnq2
          exact h4_nojump_32 hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_sort hLc_sort hkB hj1 hjC
            (by omega) (by omega)
        exact ⟨hQ1', hQ2', hjump33 k hklo hkhi hQ1' hQ2' hnp3⟩
    rcases hres with ⟨k, h1, h2, hp1, hp2, hp3, hq1, hq2, hq3⟩
    exact ⟨k, h1, h2, hp1, hq1, hp2, hq2, hp3, hq3⟩

/-! ## Section 4: Valid-Interval Resolution (Main Bulk + Boundary to Family E2) -/

/-- Impossibility of the corner `Mb(k) = q - w` with `Mc(j) = q - v + 1`. -/
private lemma h4_no_corner_lo {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hkB : k ≤ Lb.length) (hjC : q - 2 - k ≤ Lc.length) (hkq : k ≤ q - 2)
    (hMb : maxSum Lb k + w = q) (hMc : maxSum Lc (q - 2 - k) + v = q + 1) : False := by
  let j := q - 2 - k
  change j ≤ Lc.length at hjC
  change maxSum Lc j + v = q + 1 at hMc
  have h1 := mul_maxSum_ge hLb_sort hkB
  have h2 := mul_maxSum_ge hLc_sort hjC
  have hB1 : (k : ℤ) * (p : ℤ) ≤ ((Lb.length - k : ℕ) : ℤ) * ((q : ℤ) - 2) := by
    have ha : (k : ℤ) * (Lb.sum : ℤ) ≤ (Lb.length : ℤ) * (maxSum Lb k : ℤ) := by exact_mod_cast h1
    have hb : (Lb.length : ℤ) = (k : ℤ) + ((Lb.length - k : ℕ) : ℤ) := by omega
    have hc : (p : ℤ) ≤ (Lb.sum : ℤ) - (maxSum Lb k : ℤ) := by omega
    have hd : (maxSum Lb k : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hnn1 : (0 : ℤ) ≤ k := by omega
    have hnn2 : (0 : ℤ) ≤ ((Lb.length - k : ℕ) : ℤ) := by omega
    nlinarith only [ha, hb, hc, hd, hnn1, hnn2]
  have hC1 : (j : ℤ) * (p : ℤ) ≤ ((Lc.length - j : ℕ) : ℤ) * ((q : ℤ) - 2) := by
    have ha : (j : ℤ) * (Lc.sum : ℤ) ≤ (Lc.length : ℤ) * (maxSum Lc j : ℤ) := by exact_mod_cast h2
    have hb : (Lc.length : ℤ) = (j : ℤ) + ((Lc.length - j : ℕ) : ℤ) := by omega
    have hc : (p : ℤ) ≤ (Lc.sum : ℤ) - (maxSum Lc j : ℤ) := by omega
    have hd : (maxSum Lc j : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hnn1 : (0 : ℤ) ≤ j := by omega
    have hnn2 : (0 : ℤ) ≤ ((Lc.length - j : ℕ) : ℤ) := by omega
    nlinarith only [ha, hb, hc, hd, hnn1, hnn2]
  have hsum_kj : (k : ℤ) + (j : ℤ) = (q : ℤ) - 2 := by omega
  have hsum_rem : ((Lb.length - k : ℕ) : ℤ) + ((Lc.length - j : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  have hq4 : (4 : ℤ) ≤ q := by omega
  nlinarith only [hB1, hC1, hsum_kj, hsum_rem, hq4]

/-- Impossibility of the corner `mb(k) = q + s - 2` with `mc(j) = q + s - 1`. -/
private lemma h4_no_corner_hi {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hs2 : 2 ≤ s) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLc_lo : ∀ y ∈ Lc, 2 ≤ y)
    (hkB : k ≤ Lb.length) (hjC : q - 2 - k ≤ Lc.length) (hkq : k ≤ q - 2)
    (hmb : minSum Lb k + 2 = q + s) (hmc : minSum Lc (q - 2 - k) + 1 = q + s) : False := by
  let j := q - 2 - k
  change j ≤ Lc.length at hjC
  change minSum Lc j + 1 = q + s at hmc
  have hq2 : 2 ≤ q := by
    by_contra hlt
    have hj0 : j = 0 := by omega
    rw [hj0, minSum] at hmc; simp at hmc; omega
  have hb_tail : minSum Lb k + 2 * (Lb.length - k) ≤ Lb.sum := by
    rcases minSum_upper_weak hLb_sort hLb_lo hkB with h1 | h2
    · omega
    · exact h2
  have hc_tail : minSum Lc j + 2 * (Lc.length - j) ≤ Lc.sum := by
    have hcompl := minSum_add_maxSum_compl Lc hjC
    have h2 := maxSum_ge_two_mul hLc_lo (Nat.sub_le Lc.length j)
    omega
  omega

/-- Auxiliary: `minSum L (k + 1) ≥ minSum L k + 2` when `∀ x ∈ L, 2 ≤ x`. -/
private lemma minSum_succ_ge_add_two {L : List ℕ} {k : ℕ} (hk : k < L.length)
    (hlo : ∀ x ∈ L, 2 ≤ x) : minSum L k + 2 ≤ minSum L (k + 1) := by
  have htake : minSum L (k + 1) = minSum L k + L[k]'hk := by
    simp only [minSum, List.take_succ_eq_append_getElem hk, List.sum_append, List.sum_singleton]
  have hLk : 2 ≤ L[k]'hk := hlo L[k] (List.getElem_mem hk)
  omega

/-- Auxiliary: `maxSum L (k + 1) ≥ maxSum L k + 2` when `∀ x ∈ L, 2 ≤ x`. -/
private lemma maxSum_succ_ge_add_two {L : List ℕ} {k : ℕ} (hk : k < L.length)
    (hlo : ∀ x ∈ L, 2 ≤ x) : maxSum L k + 2 ≤ maxSum L (k + 1) := by
  have h1 := minSum_add_maxSum_compl L (by omega : L.length - (k + 1) ≤ L.length)
  have h2 := minSum_add_maxSum_compl L (by omega : L.length - k ≤ L.length)
  rw [Nat.sub_sub_self (by omega : k + 1 ≤ L.length)] at h1
  rw [Nat.sub_sub_self (by omega : k ≤ L.length)] at h2
  let i := L.length - (k + 1)
  change minSum L i + maxSum L (k + 1) = L.sum at h1
  have hi : i < L.length := by omega
  have htake : minSum L (i + 1) = minSum L i + L[i]'hi := by
    simp only [minSum, List.take_succ_eq_append_getElem hi, List.sum_append, List.sum_singleton]
  have hlen_eq : L.length - k = i + 1 := by omega
  have hLi : 2 ≤ L[i]'hi := hlo L[i] (List.getElem_mem hi)
  rw [hlen_eq, htake] at h2; omega

/-- Exact `maxSum L k % (w - 1) = k % (w - 1)` for a sorted list supported on `{1, w}`. -/
private lemma maxSum_mod_of_1w {L : List ℕ} {w : ℕ} (hw3 : 3 ≤ w)
    (h1w : ∀ x ∈ L, x = 1 ∨ x = w) {k : ℕ} (hk : k ≤ L.length) :
    maxSum L k % (w - 1) = k % (w - 1) := by
  have hsub : ∀ (M : List ℕ), (∀ x ∈ M, x = 1 ∨ x = w) → M.sum % (w - 1) = M.length % (w - 1) := by
    intro M hM
    induction M with
    | nil => simp
    | cons a t ih =>
      have ha := hM a List.mem_cons_self
      have ht := ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
      simp only [List.sum_cons, List.length_cons]
      rcases ha with ha | ha
      · rw [ha, Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
      · have hw' : (w + t.sum) % (w - 1) = (1 + t.sum) % (w - 1) := by
          have h1 : w + t.sum = (w - 1) + (1 + t.sum) := by omega
          rw [h1, Nat.add_mod_left]
        rw [ha, hw', Nat.add_mod, ht, ← Nat.add_mod, Nat.add_comm 1]
  rw [maxSum]
  have hdrop : ∀ x ∈ L.drop (L.length - k), x = 1 ∨ x = w :=
    fun x hx => h1w x (List.mem_of_mem_drop hx)
  rw [hsub (L.drop (L.length - k)) hdrop, List.length_drop, Nat.sub_sub_self hk]

private lemma mod_eq_of_sub_mod_zero {a b m : ℕ} (hab : a ≤ b) (h : (b - a) % m = 0) :
    a % m = b % m := by
  have hb : b = a + (b - a) := by omega
  rw [hb, Nat.add_mod, h, add_zero, Nat.mod_mod]

private lemma dvd_sub_of_mod_eq {a b m : ℕ} (hab : a ≤ b) (h : a % m = b % m) :
    m ∣ (b - a) := by
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod b m
  refine ⟨b / m - a / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private lemma h4_kmin_arith_contra {q v k j : ℕ} (hv4 : 4 ≤ v)
    (hq_eq : q + 1 = (j + 1) * v) (h3k : 3 * k = q + 1) (hjk : k + j = q - 2) : False := by
  have h3j : 2 * (q + 1) = 3 * (j + 1) + 6 := by omega
  have hv2 : 3 ≤ 2 * v := by omega
  have hq_z : (q : ℤ) + 1 = ((j : ℤ) + 1) * (v : ℤ) := by exact_mod_cast hq_eq
  have h3j_z : 2 * ((q : ℤ) + 1) = 3 * ((j : ℤ) + 1) + 6 := by exact_mod_cast h3j
  have hprod_z : ((j : ℤ) + 1) * (2 * (v : ℤ) - 3) = 6 := by nlinarith only [hq_z, h3j_z]
  have hprod : (j + 1) * (2 * v - 3) = 6 := by zify [hv2]; exact hprod_z
  have hj1_ge : 1 ≤ j + 1 := by omega
  have h2v3_ge : 5 ≤ 2 * v - 3 := by omega
  have hj1_le1 : j + 1 ≤ 1 := by nlinarith only [hprod, hj1_ge, h2v3_ge]
  have hj0 : j = 0 := by omega
  rw [hj0] at hprod; omega

private lemma h4_kmax_arith_contra {p v x_rem y_rem : ℕ} (hp4 : 4 ≤ p) (hv4 : 4 ≤ v)
    (h3x : 3 * x_rem = p - 2) (hvy : v * (y_rem + 1) = p + 1) (hxy : x_rem + y_rem = p - 3) :
    False := by
  have h3y : 3 * y_rem = 2 * p - 7 := by omega
  have h3y1 : 3 * (y_rem + 1) = 2 * p - 4 := by omega
  have hprod : v * (2 * p - 4) = 3 * p + 3 := by
    have h1 : v * (3 * (y_rem + 1)) = 3 * (v * (y_rem + 1)) := by ring
    rw [h3y1, hvy] at h1; omega
  have hp4_le : 2 * p - 4 + 4 = 2 * p := by omega
  nlinarith only [hprod, hv4, hp4, hp4_le]

private lemma add_mod_ne_self {a d m : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) :
    (a + d) % m ≠ a % m := by
  intro heq
  rw [Nat.add_mod] at heq
  have hdm' : d % m = d := Nat.mod_eq_of_lt hdm
  rw [hdm'] at heq
  have ha : a % m < m := Nat.mod_lt a (by omega)
  by_cases hlt : a % m + d < m
  · rw [Nat.mod_eq_of_lt hlt] at heq; omega
  · have hsub : a % m + d = (a % m + d - m) + m := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega

/-- If `k_min` has `Mc(j) = q - v + 1`, `b = (w^r, 1^{b₁})`, and `lo_ok` fails, then `k_min - 1`
    also satisfies all 6 exact inequalities, contradicting minimality of `k_min`. -/
private lemma h4_kmin_not_bdry_lo {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hB_ge : s - 1 ≤ Lb.length) (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (h1w : ∀ x ∈ Lb, x = 1 ∨ x = w)
    (hk_lo : max 0 (q - 2 - Lc.length) ≤ k) (hk_hi : k ≤ min Lb.length (q - 2))
    (hU1 : minSum Lb k + 2 ≤ q + s)
    (hU3 : minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v)
    (hMc_eq : maxSum Lc (q - 2 - k) + v = q + 1)
    (hMb_gt : q - 2 < maxSum Lb k)
    (hmod : (q - 1 - minSum Lb k) % (w - 1) = 0)
    (hmin_valid : max 0 (q - 2 - Lc.length) < k →
      ¬ (q ≤ maxSum Lb (k - 1) + w ∧ minSum Lb (k - 1) + 2 ≤ q + s ∧
         minSum Lc (q - 2 - (k - 1)) + 1 ≤ q + s ∧ q ≤ maxSum Lc (q - 2 - (k - 1)) + v - 1 ∧
         minSum Lc (q - 2 - (k - 1)) + 1 ≤ maxSum Lb (k - 1) + w ∧
         minSum Lb (k - 1) + 3 ≤ maxSum Lc (q - 2 - (k - 1)) + v)) : False := by
  let j := q - 2 - k
  change minSum Lb k + 3 ≤ maxSum Lc j + v at hU3
  change maxSum Lc j + v = q + 1 at hMc_eq
  have hk_gt_lo : max 0 (q - 2 - Lc.length) < k := by
    by_contra hle
    have hkeq : k = max 0 (q - 2 - Lc.length) := by omega
    by_cases h0 : q - 2 ≤ Lc.length
    · have hk0 : k = 0 := by omega
      have hj_eq : j = q - 2 := by omega
      have h2 := maxSum_ge_two_mul hLc_lo h0
      rw [hj_eq] at hMc_eq; omega
    · have hj_eq : j = Lc.length := by omega
      have hMcC : maxSum Lc Lc.length = Lc.sum := by rw [maxSum, Nat.sub_self, List.drop_zero]
      rw [hj_eq, hMcC] at hMc_eq; omega
  have hkm1_le : k - 1 < Lb.length := by omega
  have hk_le : k ≤ Lb.length := by omega
  have hj_lt : j < Lc.length := by omega
  have hj_succ : q - 2 - (k - 1) = j + 1 := by omega
  have hgc_c : minSum Lc (j + 1) ≤ maxSum Lc j + Lc[0]'(by omega) :=
    head_golden_crossing hLc_sort hj_lt
  have hLc0 : Lc[0]'(by omega) ≤ v := hLc_hi _ (List.getElem_mem (by omega))
  have hL1_prev : q ≤ maxSum Lb (k - 1) + w := by
    by_contra hlt
    have hlt' : maxSum Lb (k - 1) + w < q := Nat.lt_of_not_le hlt
    exact h4_nojump_12_13 hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort hLc_lo
      hkm1_le (by omega) (by omega) hB_ge hC_ge hlt' (by
        have : q - 2 - (k - 1) - 1 = j := by omega
        rw [this]; omega)
  have hL2_prev : minSum Lc (j + 1) + 1 ≤ q + s := by omega
  have hU1_prev : minSum Lb (k - 1) + 2 ≤ q + s := by
    have := minSum_mono Lb (by omega : k - 1 ≤ k); omega
  have hMc_mono : maxSum Lc j ≤ maxSum Lc (j + 1) := maxSum_mono Lc (by omega)
  have hU2_prev : q ≤ maxSum Lc (j + 1) + v - 1 := by omega
  have hU3_prev : minSum Lb (k - 1) + 3 ≤ maxSum Lc (j + 1) + v := by
    have h1 := minSum_mono Lb (by omega : k - 1 ≤ k); omega
  have hL3_prev : minSum Lc (j + 1) + 1 ≤ maxSum Lb (k - 1) + w := by
    have hMb_mod := maxSum_mod_of_1w hw3 h1w hk_le
    have hmb_mod := minSum_mod_of_1w hw3 h1w hk_le
    have hmod_Mb : maxSum Lb k % (w - 1) = (q - 1) % (w - 1) := by
      have hmin_le_q : minSum Lb k ≤ q - 1 := by omega
      exact hMb_mod.trans (hmb_mod.symm.trans (mod_eq_of_sub_mod_zero hmin_le_q hmod))
    let idx := Lb.length - k
    have hidx : idx < Lb.length := by omega
    have hstep_eq : maxSum Lb k = maxSum Lb (k - 1) + Lb[idx]'hidx := by
      have h1 := minSum_add_maxSum_compl Lb (by omega : idx ≤ Lb.length)
      have h2 := minSum_add_maxSum_compl Lb (by omega : idx + 1 ≤ Lb.length)
      rw [show Lb.length - idx = k by omega] at h1
      rw [show Lb.length - (idx + 1) = k - 1 by omega] at h2
      have htake : minSum Lb (idx + 1) = minSum Lb idx + Lb[idx]'hidx := by
        simp only [minSum, List.take_succ_eq_append_getElem hidx, List.sum_append, List.sum_singleton]
      omega
    rcases h1w (Lb[idx]'hidx) (List.getElem_mem hidx) with hidx1 | hidxw
    · by_cases hbig : q + 2 ≤ maxSum Lb (k - 1) + w
      · omega
      · have hw3_eq : w = 3 := by omega
        have hMb_eq : maxSum Lb k = q - 1 := by omega
        have hmin_idx : minSum Lb idx = idx := by
          have hle1 : ∀ x ∈ Lb.take idx, x ≤ 1 := fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
            have ht' : t < idx := by rw [List.length_take] at ht; omega
            have hget : (Lb.take idx)[t]'ht = Lb[t]'(by omega) := List.getElem_take
            rw [hget]
            have := list_getElem_mono_of_pairwise hLb_sort (by omega : t ≤ idx) hidx
            omega
          have hsum_le : (Lb.take idx).sum ≤ (Lb.take idx).length * 1 := list_sum_le_length_mul hle1
          have hsum_ge := minSum_ge_k hLb_lo (by omega : idx ≤ Lb.length)
          rw [List.length_take, Nat.min_eq_left (by omega)] at hsum_le
          rw [minSum] at hsum_ge ⊢; omega
        have hcompl := minSum_add_maxSum_compl Lb (by omega : idx ≤ Lb.length)
        rw [show Lb.length - idx = k by omega, hmin_idx, hMb_eq] at hcompl
        omega
    · have hprev_eq : maxSum Lb (k - 1) + w = maxSum Lb k := by omega
      by_cases hbig : q + 2 ≤ maxSum Lb k
      · omega
      · have hne_qm1 : maxSum Lb k ≠ q - 1 := by omega
        have hne_q : maxSum Lb k ≠ q := by
          intro hEq
          have h1 : (q - 1 + 1) % (w - 1) = (q - 1) % (w - 1) := by
            conv_lhs => rw [show q - 1 + 1 = q by omega, ← hEq]
            exact hmod_Mb
          exact add_mod_ne_self (by omega : 1 ≤ 1) (by omega : 1 < w - 1) h1
        have hMb_eq : maxSum Lb k = q + 1 := by omega
        have hw3_eq : w = 3 := by
          by_contra hne3
          have h1 : (q - 1 + 2) % (w - 1) = (q - 1) % (w - 1) := by
            conv_lhs => rw [show q - 1 + 2 = q + 1 by omega, ← hMb_eq]
            exact hmod_Mb
          exact add_mod_ne_self (by omega : 1 ≤ 2) (by omega : 2 < w - 1) h1
        by_cases hok : minSum Lc (j + 1) + 1 ≤ maxSum Lb k
        · omega
        · have hmc_eq : minSum Lc (j + 1) = q + 1 := by omega
          have hLc0_eq : Lc[0]'(by omega) = v := by omega
          have hLc_all_v : ∀ y ∈ Lc, y = v := fun y hy => by
            rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
            have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
            have h2 := hLc_hi Lc[t] (List.getElem_mem ht)
            omega
          have hMc_eq_mul : maxSum Lc j = j * v := by
            rw [maxSum]
            have hge : (Lc.drop (Lc.length - j)).length * v ≤ (Lc.drop (Lc.length - j)).sum :=
              list_length_mul_le_sum (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
            have hle : (Lc.drop (Lc.length - j)).sum ≤ (Lc.drop (Lc.length - j)).length * v :=
              list_sum_le_length_mul (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
            rw [List.length_drop, Nat.sub_sub_self (by omega)] at hge hle
            omega
          have hMb_eq_mul : maxSum Lb k = k * 3 := by
            rw [maxSum]
            have hidx_eq : Lb.length - k = idx := rfl
            rw [hidx_eq]
            have hall3 : ∀ x ∈ Lb.drop idx, x = 3 := fun x hx => by
              rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
              have hlt_len : idx + t < Lb.length := by rw [List.length_drop] at ht; omega
              have hget : (Lb.drop idx)[t]'ht = Lb[idx + t]'hlt_len := List.getElem_drop
              rw [hget]
              have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.le_add_right idx t) hlt_len
              have h2 := hLb_hi _ (List.getElem_mem hlt_len)
              omega
            have hge := list_length_mul_le_sum (L := Lb.drop idx) (a := 3) (fun x hx => by rw [hall3 x hx])
            have hle := list_sum_le_length_mul (L := Lb.drop idx) (a := 3) (fun x hx => by rw [hall3 x hx])
            rw [List.length_drop, show Lb.length - idx = k by omega] at hge hle
            omega
          have hv4 : 4 ≤ v := by clear * - hw3_eq hwv7; omega
          have hq_eq : q + 1 = (j + 1) * v := by
            have : maxSum Lc j + v = (j + 1) * v := by rw [hMc_eq_mul]; ring
            clear * - this hMc_eq; omega
          have h3k : 3 * k = q + 1 := by clear * - hMb_eq hMb_eq_mul; omega
          have hjk : k + j = q - 2 := by dsimp only [j]; clear * - hk_hi; omega
          exact absurd (h4_kmin_arith_contra hv4 hq_eq h3k hjk) id
  exact hmin_valid hk_gt_lo ⟨hL1_prev, hU1_prev, by rwa [hj_succ], by rwa [hj_succ],
    by rwa [hj_succ], by rwa [hj_succ]⟩

/-- If `k_max` has `mc(j) = q + s - 1`, `b = (w^r, 1^{b₁})`, and `hi_ok` fails, then `k_max + 1`
    also satisfies all 6 exact inequalities, contradicting maximality of `k_max`. -/
private lemma h4_kmax_not_bdry_hi {p q s w v k : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (h1w : ∀ x ∈ Lb, x = 1 ∨ x = w)
    (hk_lo : max 0 (q - 2 - Lc.length) ≤ k) (hk_hi : k ≤ min Lb.length (q - 2))
    (hL1 : q ≤ maxSum Lb k + w)
    (hL3 : minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w)
    (hmc_eq : minSum Lc (q - 2 - k) + 1 = q + s)
    (hmb_lt : minSum Lb k < q + s - w)
    (hmod : (q + s - 2 - minSum Lb k) % (w - 1) = 0)
    (hmax_valid : k < min Lb.length (q - 2) →
      ¬ (q ≤ maxSum Lb (k + 1) + w ∧ minSum Lb (k + 1) + 2 ≤ q + s ∧
         minSum Lc (q - 2 - (k + 1)) + 1 ≤ q + s ∧ q ≤ maxSum Lc (q - 2 - (k + 1)) + v - 1 ∧
         minSum Lc (q - 2 - (k + 1)) + 1 ≤ maxSum Lb (k + 1) + w ∧
         minSum Lb (k + 1) + 3 ≤ maxSum Lc (q - 2 - (k + 1)) + v)) : False := by
  let j := q - 2 - k
  change minSum Lc j + 1 ≤ maxSum Lb k + w at hL3
  change minSum Lc j + 1 = q + s at hmc_eq
  have hk_lt_hi : k < min Lb.length (q - 2) := by
    by_contra hge
    have hkeq : k = min Lb.length (q - 2) := by omega
    by_cases h0 : q - 2 ≤ Lb.length
    · have hk_eq : k = q - 2 := by omega
      have hj0 : j = 0 := by omega
      have hmc0 : minSum Lc 0 = 0 := by rw [minSum]; simp
      rw [hj0, hmc0] at hmc_eq; omega
    · have hk_eq : k = Lb.length := by omega
      have hj_le : j ≤ Lc.length := by omega
      have hcompl := minSum_add_maxSum_compl Lc hj_le
      have htail := maxSum_ge_two_mul hLc_lo (Nat.sub_le Lc.length j)
      have hdiff : Lc.length - j = p - 2 := by omega
      omega
  have hkB : k < Lb.length := by omega
  have hj1 : 1 ≤ j := by omega
  have hjC : j ≤ Lc.length := by omega
  have hj_pred : q - 2 - (k + 1) = j - 1 := by omega
  have hgc_c : minSum Lc j ≤ maxSum Lc (j - 1) + Lc[0]'(by omega) := by
    have h := head_golden_crossing hLc_sort (by omega : j - 1 < Lc.length)
    rwa [show j - 1 + 1 = j by omega] at h
  have hLc0 : Lc[0]'(by omega) ≤ v := hLc_hi _ (List.getElem_mem (by omega))
  have hL1_next : q ≤ maxSum Lb (k + 1) + w := by
    have := maxSum_mono Lb (by omega : k ≤ k + 1); omega
  have hL2_next : minSum Lc (j - 1) + 1 ≤ q + s := by
    have := minSum_mono Lc (by omega : j - 1 ≤ j); omega
  have hL3_next : minSum Lc (j - 1) + 1 ≤ maxSum Lb (k + 1) + w := by
    have h1 := minSum_mono Lc (by omega : j - 1 ≤ j)
    have h2 := maxSum_mono Lb (by omega : k ≤ k + 1)
    omega
  have hU2_next : q ≤ maxSum Lc (j - 1) + v - 1 := by omega
  have htake_k : minSum Lb (k + 1) = minSum Lb k + Lb[k]'hkB := by
    simp only [minSum, List.take_succ_eq_append_getElem hkB, List.sum_append, List.sum_singleton]
  have hU1_next : minSum Lb (k + 1) + 2 ≤ q + s := by
    by_contra hgt
    have hLk : Lb[k]'hkB ≤ w := hLb_hi _ (List.getElem_mem hkB)
    exact h4_nojump_21_23_31 hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hkB hj1 hjC
      (by omega) (by change 2 * (q + s) ≤ minSum Lb (k + 1) + minSum Lc j + 2; omega)
  have hU3_next : minSum Lb (k + 1) + 3 ≤ maxSum Lc (j - 1) + v := by
    by_contra hlt
    rcases h1w (Lb[k]'hkB) (List.getElem_mem hkB) with hk1 | hkw
    · have hw3_eq : w = 3 := by omega
      have hmb_eq : minSum Lb k = q + s - 4 := by omega
      have hle1 : ∀ x ∈ Lb.take k, x ≤ 1 := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        have ht' : t < k := by rw [List.length_take] at ht; omega
        have hget : (Lb.take k)[t]'ht = Lb[t]'(by omega) := List.getElem_take
        rw [hget]
        have := list_getElem_mono_of_pairwise hLb_sort (by omega : t ≤ k) hkB
        omega
      have hsum_le := list_sum_le_length_mul hle1
      rw [List.length_take, Nat.min_eq_left (by omega)] at hsum_le
      have hmin_le_k : minSum Lb k ≤ k := by rw [minSum]; omega
      have hs2_eq : s = 2 := by omega
      have hk_eq : k = q - 2 := by omega
      omega
    · by_cases hbig : q + s ≤ minSum Lb (k + 1) + 2
      · have hsub : q + s - 2 - minSum Lb k = w := by rw [hkw] at htake_k; omega
        rw [hsub] at hmod
        have h1 : (w - 1 + 1) % (w - 1) = 0 := by rwa [show w - 1 + 1 = w by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < w - 1)] at h1
        omega
      · have hmb1_eq : minSum Lb (k + 1) = q + s - 3 := by omega
        have hmb_eq : minSum Lb k + w = q + s - 3 := by rw [hkw] at htake_k; omega
        have hw3_eq : w = 3 := by
          have hsub : q + s - 2 - minSum Lb k = w + 1 := by omega
          rw [hsub] at hmod
          have : w + 1 = (w - 1) + 2 := by omega
          rw [this, Nat.add_mod_left] at hmod
          by_contra hne3
          have hw4 : 4 ≤ w := by omega
          rw [Nat.mod_eq_of_lt (by omega : 2 < w - 1)] at hmod; omega
        have hMc_eq : maxSum Lc (j - 1) + v = q + s - 1 := by omega
        have hLc0_eq : Lc[0]'(by omega) = v := by omega
        have hLc_all_v : ∀ y ∈ Lc, y = v := fun y hy => by
          rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
          have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
          have h2 := hLc_hi _ (List.getElem_mem ht)
          omega
        have hLb_tail3 : ∀ x ∈ Lb.drop (k + 1), x = 3 := fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
          have hlt_len : k + 1 + t < Lb.length := by rw [List.length_drop] at ht; omega
          have hget : (Lb.drop (k + 1))[t]'ht = Lb[k + 1 + t]'hlt_len := List.getElem_drop
          rw [hget]
          have h1 := list_getElem_mono_of_pairwise hLb_sort (by omega : k ≤ k + 1 + t) hlt_len
          have h2 := hLb_hi _ (List.getElem_mem hlt_len)
          omega
        have hcompl_b := minSum_add_maxSum_compl Lb (by omega : k + 1 ≤ Lb.length)
        have hMb_tail : maxSum Lb (Lb.length - (k + 1)) = (Lb.length - (k + 1)) * 3 := by
          rw [maxSum, Nat.sub_sub_self (by omega : k + 1 ≤ Lb.length)]
          have hge := list_length_mul_le_sum (L := Lb.drop (k + 1)) (a := 3)
            (fun x hx => by rw [hLb_tail3 x hx])
          have hle := list_sum_le_length_mul (L := Lb.drop (k + 1)) (a := 3)
            (fun x hx => by rw [hLb_tail3 x hx])
          rw [List.length_drop] at hge hle; omega
        have hcompl_c := minSum_add_maxSum_compl Lc hjC
        have hMc_tail : maxSum Lc (Lc.length - j) = (Lc.length - j) * v := by
          rw [maxSum, Nat.sub_sub_self hjC]
          have hge := list_length_mul_le_sum (L := Lc.drop j) (a := v)
            (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
          have hle := list_sum_le_length_mul (L := Lc.drop j) (a := v)
            (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
          rw [List.length_drop] at hge hle; omega
        let x_rem := Lb.length - (k + 1)
        let y_rem := Lc.length - j
        change minSum Lc j + maxSum Lc y_rem = Lc.sum at hcompl_c
        change maxSum Lc y_rem = y_rem * v at hMc_tail
        have h3x : 3 * x_rem = p - 2 := by
          dsimp only [x_rem]; clear * - hp4 hpq hs2 hkB hcompl_b hMb_tail hmb1_eq hSB hw3_eq; omega
        have hvy : v * (y_rem + 1) = p + 1 := by
          have : y_rem * v + v = p + 1 := by clear * - hcompl_c hMc_tail hmc_eq hSC; omega
          linarith only [this]
        have hxy : x_rem + y_rem = p - 3 := by
          dsimp only [x_rem, y_rem, j]; clear * - hBC hkB hj1 hjC hk_hi; omega
        have hv4 : 4 ≤ v := by clear * - hw3_eq hwv7; omega
        exact h4_kmax_arith_contra hp4 hv4 h3x hvy hxy
  exact hmax_valid hk_lt_hi ⟨hL1_next, hU1_next, by rwa [hj_pred], by rwa [hj_pred],
    by rwa [hj_pred], by rwa [hj_pred]⟩

/-- Try realizing at a single valid index `k` (via safe interior, boundary-low, or boundary-high);
    if all three fail, deduce the exact boundary obstruction (`b ⊆ {1, w}` + congruence). -/
private lemma h4_try_valid_k {d p q s w v k : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hk_le : k ≤ Lb.length) (hj_le : q - 2 - k ≤ Lc.length) (hk_q : k ≤ q - 2)
    (hL1 : q ≤ maxSum Lb k + w) (hU1 : minSum Lb k + 2 ≤ q + s)
    (hL2 : minSum Lc (q - 2 - k) + 1 ≤ q + s) (hU2 : q ≤ maxSum Lc (q - 2 - k) + v - 1)
    (hL3 : minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w)
    (hU3 : minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v) :
    (∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) ∨
    ((∀ x ∈ Lb, x = 1 ∨ x = w) ∧
      ((maxSum Lc (q - 2 - k) + v = q + 1 ∧ q - 2 < maxSum Lb k ∧
          (q - 1 - minSum Lb k) % (w - 1) = 0) ∨
       (minSum Lc (q - 2 - k) + 1 = q + s ∧ minSum Lb k < q + s - w ∧
          (q + s - 2 - minSum Lb k) % (w - 1) = 0))) := by
  by_cases hint : q ≤ maxSum Lc (q - 2 - k) + v - 2 ∧ minSum Lc (q - 2 - k) + 2 ≤ q + s
  · exact Or.inl (h4_realizable_safe_interior ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
      hcpos hbsum hcsum hBC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi hk_le hj_le hk_q
      hL1 hU1 hint.2 hint.1 hL3 hU3)
  · by_cases hlo : maxSum Lc (q - 2 - k) + v = q + 1
    · have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have h2 := maxSum_ge_two_mul hLc_lo hj_le
        rw [hk0, Nat.sub_zero] at h2 hlo; omega
      have hmb1 : 1 ≤ minSum Lb k := by have := minSum_ge_k hLb_lo hk_le; omega
      have hMb1 : 1 ≤ maxSum Lb k := by have := maxSum_ge_k hLb_lo hk_le; omega
      have hMb_gt_lo : q - w + 1 ≤ maxSum Lb k := by
        by_contra hle
        have hMb_eq : maxSum Lb k + w = q := by omega
        exact h4_no_corner_lo hp4 hpq hs2 hw3 hv3 hBC hSB hSC hLb_sort hLc_sort hk_le hj_le hk_q
          hMb_eq hlo
      have hmb_le_hi : minSum Lb k ≤ q - 2 := by omega
      by_cases hgap_or_end : q - w + 1 ≤ minSum Lb k ∨ maxSum Lb k ≤ q - 2 ∨ maxGapOk (w - 2) Lb
      · have hhit : ∃ B₁ B₂ : Multiset ℕ, (Lb : Multiset ℕ) = B₁ + B₂ ∧
            B₁.card = k ∧ q - w + 1 ≤ B₁.sum ∧ B₁.sum ≤ q - 2 := by
          by_cases h1 : q - w + 1 ≤ minSum Lb k
          · exact discrete_ivt_sorted hLb_sort (maxGapOk_of_pos_le hLb_lo hLb_hi) hk_le
              (by omega) hmb_le_hi hMb_gt_lo (Or.inl h1)
          · by_cases h2 : maxSum Lb k ≤ q - 2
            · exact discrete_ivt_sorted hLb_sort (maxGapOk_of_pos_le hLb_lo hLb_hi) hk_le
                (by omega) hmb_le_hi hMb_gt_lo (Or.inr (Or.inl h2))
            · have hg : maxGapOk (w - 2) Lb := by
                rcases hgap_or_end with h | h | h
                · exact absurd h h1
                · exact absurd h h2
                · exact h
              exact discrete_ivt_sorted hLb_sort hg hk_le (by omega) hmb_le_hi hMb_gt_lo
                (Or.inr (Or.inr (by omega)))
        exact Or.inl (h4_realizable_bdry_lo ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
          hcpos hbsum hcsum hBC hLb_sort hk_le hj_le hk_q hlo hhit)
      · push Not at hgap_or_end
        have h1w : ∀ x ∈ Lb, x = 1 ∨ x = w := by
          rcases maxGapOk_w_sub2_or_1w hLb_sort hw3 hLb_lo hLb_hi with hg | h1w
          · exact absurd hg hgap_or_end.2.2
          · exact h1w
        by_cases hmod : (q - 1 - minSum Lb k) % (w - 1) = 0
        · exact Or.inr ⟨h1w, Or.inl ⟨hlo, hgap_or_end.2.1, hmod⟩⟩
        · have hhit := sorted_1w_split_in_range hLb_sort hw3 h1w hk_le
            (by omega : q - 2 = (q - w + 1) + (w - 3)) hmb_le_hi hMb_gt_lo
            (by rwa [show q - 2 + 1 = q - 1 by omega])
          exact Or.inl (h4_realizable_bdry_lo ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
            hcpos hbsum hcsum hBC hLb_sort hk_le hj_le hk_q hlo hhit)
    · have hhi : minSum Lc (q - 2 - k) + 1 = q + s := by omega
      have hmb_le_hi : minSum Lb k ≤ q + s - 3 := by
        by_contra hgt
        have hmb_eq : minSum Lb k + 2 = q + s := by omega
        exact h4_no_corner_hi hs2 hwv7 hBC hSB hSC hLb_sort hLb_lo hLc_lo hk_le hj_le hk_q
          hmb_eq hhi
      have hMb_ge_lo : q + s - w ≤ maxSum Lb k := by omega
      by_cases hgap_or_end : q + s - w ≤ minSum Lb k ∨ maxSum Lb k ≤ q + s - 3 ∨ maxGapOk (w - 2) Lb
      · have hhit : ∃ B₁ B₂ : Multiset ℕ, (Lb : Multiset ℕ) = B₁ + B₂ ∧
            B₁.card = k ∧ q + s - w ≤ B₁.sum ∧ B₁.sum ≤ q + s - 3 := by
          by_cases h1 : q + s - w ≤ minSum Lb k
          · exact discrete_ivt_sorted hLb_sort (maxGapOk_of_pos_le hLb_lo hLb_hi) hk_le
              (by omega) hmb_le_hi hMb_ge_lo (Or.inl h1)
          · by_cases h2 : maxSum Lb k ≤ q + s - 3
            · exact discrete_ivt_sorted hLb_sort (maxGapOk_of_pos_le hLb_lo hLb_hi) hk_le
                (by omega) hmb_le_hi hMb_ge_lo (Or.inr (Or.inl h2))
            · have hg : maxGapOk (w - 2) Lb := by
                rcases hgap_or_end with h | h | h
                · exact absurd h h1
                · exact absurd h h2
                · exact h
              exact discrete_ivt_sorted hLb_sort hg hk_le (by omega) hmb_le_hi hMb_ge_lo
                (Or.inr (Or.inr (by omega)))
        exact Or.inl (h4_realizable_bdry_hi ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
          hcpos hbsum hcsum hBC hk_le hj_le hk_q hhi hhit)
      · push Not at hgap_or_end
        have h1w : ∀ x ∈ Lb, x = 1 ∨ x = w := by
          rcases maxGapOk_w_sub2_or_1w hLb_sort hw3 hLb_lo hLb_hi with hg | h1w
          · exact absurd hg hgap_or_end.2.2
          · exact h1w
        by_cases hmod : (q + s - 2 - minSum Lb k) % (w - 1) = 0
        · exact Or.inr ⟨h1w, Or.inr ⟨hhi, hgap_or_end.1, hmod⟩⟩
        · have hhit := sorted_1w_split_in_range hLb_sort hw3 h1w hk_le
            (by omega : q + s - 3 = (q + s - w) + (w - 3)) hmb_le_hi hMb_ge_lo
            (by rwa [show q + s - 3 + 1 = q + s - 2 by omega])
          exact Or.inl (h4_realizable_bdry_hi ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos
            hcpos hbsum hcsum hBC hk_le hj_le hk_q hhi hhit)

/-- Family E2 tail of `h4_resolve_valid` when `k_max = k_min + 1`. -/
private lemma h4_resolve_valid_E2 {d p q s w v k_min k_max : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x)
    (hLc_sort : Lc.Pairwise (· ≤ ·)) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (h1w : ∀ x ∈ Lb, x = 1 ∨ x = w)
    (hkmax_eq : k_max = k_min + 1) (hkmax_leB : k_max ≤ Lb.length) (hkmax_q : k_max ≤ q - 2)
    (hjmin_leC : q - 2 - k_min ≤ Lc.length)
    (hmin_mc : minSum Lc (q - 2 - k_min) + 1 = q + s)
    (hmin_mb_lt : minSum Lb k_min < q + s - w)
    (hmin_mod : (q + s - 2 - minSum Lb k_min) % (w - 1) = 0)
    (hmax_Mc : maxSum Lc (q - 2 - k_max) + v = q + 1)
    (hmax_mb_le : minSum Lb k_max + 3 ≤ maxSum Lc (q - 2 - k_max) + v)
    (hmax_mod : (q - 1 - minSum Lb k_max) % (w - 1) = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let jm := q - 2 - k_max
  change maxSum Lc jm + v = q + 1 at hmax_Mc
  change minSum Lb k_max + 3 ≤ maxSum Lc jm + v at hmax_mb_le
  have hjm_lt : jm < Lc.length := by omega
  have hjm_succ : q - 2 - k_min = jm + 1 := by omega
  rw [hjm_succ] at hmin_mc
  have hgc_c : minSum Lc (jm + 1) ≤ maxSum Lc jm + Lc[0]'(by omega) :=
    head_golden_crossing hLc_sort hjm_lt
  have hLc0 : Lc[0]'(by omega) ≤ v := hLc_hi _ (List.getElem_mem (by omega))
  have hs2_eq : s = 2 := by omega
  have hLc0_eq : Lc[0]'(by omega) = v := by omega
  have hLc_all_v : ∀ y ∈ Lc, y = v := fun y hy => by
    rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
    have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
    have h2 := hLc_hi _ (List.getElem_mem ht)
    omega
  have hmod_min := minSum_mod_of_1w hw3 h1w (by omega : k_min ≤ Lb.length)
  have hmod_max := minSum_mod_of_1w hw3 h1w hkmax_leB
  have hdiv1 : (w - 1) ∣ (q - k_min) := by
    have h1 : q + s - 2 - minSum Lb k_min = q - minSum Lb k_min := by omega
    rw [h1] at hmin_mod
    have hle : minSum Lb k_min ≤ q := by omega
    have hmod_eq := mod_eq_of_sub_mod_zero hle hmin_mod
    have hkm_eq : k_min % (w - 1) = q % (w - 1) := hmod_min.symm.trans hmod_eq
    exact dvd_sub_of_mod_eq (by omega) hkm_eq
  have hdiv2 : (w - 1) ∣ (q - 2 - k_min) := by
    have hle : minSum Lb k_max ≤ q - 1 := by omega
    have hmod_eq := mod_eq_of_sub_mod_zero hle hmax_mod
    have hkm_eq : k_max % (w - 1) = (q - 1) % (w - 1) := hmod_max.symm.trans hmod_eq
    have hdvd := dvd_sub_of_mod_eq (by omega : k_max ≤ q - 1) hkm_eq
    rwa [show q - 1 - k_max = q - 2 - k_min by omega] at hdvd
  have hdiv_two : (w - 1) ∣ 2 := by
    have hsub : (q - k_min) - (q - 2 - k_min) = 2 := by omega
    rw [← hsub]; exact Nat.dvd_sub hdiv1 hdiv2
  have hw3_eq : w = 3 := by
    have := Nat.le_of_dvd (by decide) hdiv_two; omega
  have hv4 : 4 ≤ v := by omega
  have hMc_eq_mul : maxSum Lc jm = jm * v := by
    rw [maxSum]
    have hge := list_length_mul_le_sum (L := Lc.drop (Lc.length - jm)) (a := v)
      (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
    have hle := list_sum_le_length_mul (L := Lc.drop (Lc.length - jm)) (a := v)
      (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
    rw [List.length_drop, Nat.sub_sub_self (by omega)] at hge hle; omega
  have hSC_eq_mul : Lc.sum = Lc.length * v := by
    have hge := list_length_mul_le_sum (L := Lc) (a := v) (fun y hy => by rw [hLc_all_v y hy])
    have hle := list_sum_le_length_mul (L := Lc) (a := v) (fun y hy => by rw [hLc_all_v y hy])
    omega
  let m := Lc.length + 1
  let m₂ := jm + 1
  have hq_eq : q = m₂ * v - 1 := by
    have h1 : m₂ * v = jm * v + v := by dsimp only [m₂]; ring
    clear * - h1 hMc_eq_mul hmax_Mc; omega
  have hd_eq : d = m * v := by
    have h1 : m * v = Lc.length * v + v := by dsimp only [m]; ring
    clear * - h1 hSC_eq_mul hSC hd; omega
  have hm2_lt : m₂ < m := by
    by_contra hge
    have : m * v ≤ m₂ * v := Nat.mul_le_mul_right v (by clear * - hge; omega)
    clear * - this hq_eq hd_eq hd hp4 hs2; omega
  let m₁ := m - m₂
  have hp_eq : p = m₁ * v - 1 := by
    have : m₁ * v + m₂ * v = m * v := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by clear * - hm2_lt; omega : m₂ ≤ m)]
    clear * - this hq_eq hd_eq hd hs2_eq hv4 hp4 hpq; omega
  have hm2_even : m₂ % 2 = 0 := by
    have h2 : 2 ∣ (q - 2 - k_min) := by simpa [hw3_eq] using hdiv2
    rw [show q - 2 - k_min = m₂ by dsimp only [m₂, jm]; clear * - hkmax_eq hkmax_q; omega] at h2
    exact Nat.mod_eq_zero_of_dvd h2
  have hLb_sum_parity : (Lb.sum - Lb.length) % 2 = 0 := by
    have hsub : ∀ (M : List ℕ), (∀ x ∈ M, x = 1 ∨ x = 3) → M.sum % 2 = M.length % 2 := by
      intro M hM
      induction M with
      | nil => simp
      | cons x t ih =>
        simp only [List.sum_cons, List.length_cons]
        have ht := ih (fun y hy => hM y (List.mem_cons_of_mem x hy))
        rcases hM x List.mem_cons_self with rfl | rfl <;> omega
    have h := hsub Lb (by simpa [hw3_eq] using h1w)
    have hge := list_sum_ge_len_of_pos hLb_lo
    clear * - h hge; omega
  have hLb_diff : Lb.sum - Lb.length = m := by
    dsimp only [m]; clear * - hBC hSB hw3_eq hs2_eq hp4 hpq; omega
  have hm_even : m % 2 = 0 := by clear * - hLb_diff hLb_sum_parity; omega
  have hm1_even : m₁ % 2 = 0 := by dsimp only [m₁]; clear * - hm_even hm2_even hm2_lt; omega
  let r₁ := m₁ / 2
  let r₂ := m₂ / 2
  have hr1_ge : 1 ≤ r₁ := by
    have : 2 ≤ m₁ := by
      by_contra hlt
      have hm1_0 : m₁ = 0 := by clear * - hlt hm1_even; omega
      rw [hm1_0] at hp_eq; clear * - hp_eq hp4; omega
    dsimp only [r₁]; clear * - this; omega
  have hr2_ge : 1 ≤ r₂ := by
    have : 2 ≤ m₂ := by
      by_contra hlt
      have hm2_0 : m₂ = 0 := by clear * - hlt hm2_even; omega
      rw [hm2_0] at hq_eq; clear * - hq_eq hp4 hpq; omega
    dsimp only [r₂]; clear * - this; omega
  have hm1_eq : m₁ = 2 * r₁ := by dsimp only [r₁]; clear * - hm1_even; omega
  have hm2_eq : m₂ = 2 * r₂ := by dsimp only [r₂]; clear * - hm2_even; omega
  have hm_2r : m = 2 * (r₁ + r₂) := by dsimp only [m₁] at hm1_eq; clear * - hm1_eq hm2_eq hm2_lt; omega
  have hd_e2 : 2 * (r₁ + r₂) * v = d := by rw [← hm_2r, hd_eq]
  rcases realizable_E2 hv4 hr1_ge hr2_ge with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast hd_e2
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha, hs2_eq]
    have h1 : 2 * r₁ * v - 1 = p := by rw [← hm1_eq, hp_eq]
    have h2 : 2 * r₂ * v - 1 = q := by rw [← hm2_eq, hq_eq]
    rw [h1, h2]
  · rw [hfy, hb_eq, hw3_eq]
    have hLb_all : ∀ x ∈ (Lb : Multiset ℕ), x = 1 ∨ x = 3 := fun x hx =>
      by simpa [hw3_eq] using h1w x (Multiset.mem_coe.mp hx)
    have hLb_eq : (Lb : Multiset ℕ) = Multiset.replicate ((Lb : Multiset ℕ).count 3) 3 +
        Multiset.replicate ((Lb : Multiset ℕ).count 1) 1 := by
      apply Multiset.ext.mpr; intro t
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases ht3 : t = 3
      · subst ht3; simp
      · by_cases ht1 : t = 1
        · subst ht1; simp
        · have h0 : (Lb : Multiset ℕ).count t = 0 := Multiset.count_eq_zero.mpr (fun h => by
            rcases hLb_all t h with rfl | rfl <;> contradiction)
          simp [h0, Ne.symm ht3, Ne.symm ht1]
    have hcard_Lb : (Lb : Multiset ℕ).count 3 + (Lb : Multiset ℕ).count 1 = Lb.length := by
      have := congrArg Multiset.card hLb_eq
      simp only [Multiset.coe_card, Multiset.card_add, Multiset.card_replicate] at this
      clear * - this; omega
    have hsum_Lb : 3 * (Lb : Multiset ℕ).count 3 + (Lb : Multiset ℕ).count 1 = Lb.sum := by
      have := congrArg Multiset.sum hLb_eq
      simp only [Multiset.sum_coe, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one] at this
      clear * - this; omega
    have hc3_eq : (Lb : Multiset ℕ).count 3 = r₁ + r₂ := by
      clear * - hcard_Lb hsum_Lb hLb_diff hm_2r; omega
    have hbound : 3 * (r₁ + r₂ + 1) + 2 ≤ 2 * (r₁ + r₂) * v := by
      nlinarith only [hv4, hr1_ge, hr2_ge]
    have hc1_eq : (Lb : Multiset ℕ).count 1 = 2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1) - 2 := by
      clear * - hsum_Lb hc3_eq hSB hd hd_e2 hw3_eq hbound; omega
    rw [hLb_eq, hc3_eq, hc1_eq]
    have h3 : (3 : ℕ) ::ₘ Multiset.replicate (r₁ + r₂) 3 = Multiset.replicate (r₁ + r₂ + 1) 3 :=
      (Multiset.replicate_succ 3 _).symm
    have h1 : (1 : ℕ) ::ₘ 1 ::ₘ Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1) - 2) 1 =
        Multiset.replicate (2 * (r₁ + r₂) * v - 3 * (r₁ + r₂ + 1)) 1 := by
      rw [← Multiset.replicate_succ, ← Multiset.replicate_succ]; congr 1
      clear * - hbound; omega
    rw [← h3, ← h1]; simp only [← Multiset.singleton_add]; ac_rfl
  · rw [hfz, hc_eq]
    have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length v := by
      have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := v)
        (fun y hy => hLc_all_v y (Multiset.mem_coe.mp hy))
      simpa using this
    rw [hLc_rep, ← Multiset.replicate_succ]; congr 1; exact hm_2r.symm

/-- Resolve the valid-interval branch of `h4_helly_dichotomy`: either direct 2-edge gluing
    succeeds at `k_min`, `k_max`, or `k_min + 1`, or the triple lies in Family E2. -/
private lemma h4_resolve_valid {d p q s w v k₀ : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hB_ge : s - 1 ≤ Lb.length) (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hk0_lo : max 0 (q - 2 - Lc.length) ≤ k₀) (hk0_hi : k₀ ≤ min Lb.length (q - 2))
    (hk0_valid :
      q ≤ maxSum Lb k₀ + w ∧ minSum Lb k₀ + 2 ≤ q + s ∧
      minSum Lc (q - 2 - k₀) + 1 ≤ q + s ∧ q ≤ maxSum Lc (q - 2 - k₀) + v - 1 ∧
      minSum Lc (q - 2 - k₀) + 1 ≤ maxSum Lb k₀ + w ∧
      minSum Lb k₀ + 3 ≤ maxSum Lc (q - 2 - k₀) + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let lo := max 0 (q - 2 - Lc.length)
  let hi := min Lb.length (q - 2)
  let Valid := fun k =>
    q ≤ maxSum Lb k + w ∧ minSum Lb k + 2 ≤ q + s ∧
    minSum Lc (q - 2 - k) + 1 ≤ q + s ∧ q ≤ maxSum Lc (q - 2 - k) + v - 1 ∧
    minSum Lc (q - 2 - k) + 1 ≤ maxSum Lb k + w ∧
    minSum Lb k + 3 ≤ maxSum Lc (q - 2 - k) + v
  rcases exists_first_in_range Valid hk0_lo hk0_valid with
    ⟨k_min, hkmin_lo, hkmin_le0, hkmin_v, hkmin_first⟩
  rcases exists_max_below (P := Valid) (by dsimp only [hi]; omega : k_min ≤ hi) hkmin_v with
    ⟨k_max, hkmax_ge, hkmax_hi, hkmax_v, hkmax_last⟩
  have hkmin_leB : k_min ≤ Lb.length := by clear * - hkmin_le0 hk0_hi; omega
  have hjmin_leC : q - 2 - k_min ≤ Lc.length := by clear * - hkmin_lo; omega
  have hkmin_q : k_min ≤ q - 2 := by clear * - hkmin_le0 hk0_hi; omega
  have hkmax_leB : k_max ≤ Lb.length := by dsimp only [hi] at hkmax_hi; clear * - hkmax_hi; omega
  have hjmax_leC : q - 2 - k_max ≤ Lc.length := by clear * - hkmin_lo hkmax_ge; omega
  have hkmax_q : k_max ≤ q - 2 := by dsimp only [hi] at hkmax_hi; clear * - hkmax_hi; omega
  rcases h4_try_valid_k ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos hbsum hcsum hBC
      hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
      hkmin_leB hjmin_leC hkmin_q hkmin_v.1 hkmin_v.2.1 hkmin_v.2.2.1 hkmin_v.2.2.2.1
      hkmin_v.2.2.2.2.1 hkmin_v.2.2.2.2.2 with hreal | ⟨h1w, hmin_obs⟩
  · exact hreal
  have hmin_hi : minSum Lc (q - 2 - k_min) + 1 = q + s ∧ minSum Lb k_min < q + s - w ∧
      (q + s - 2 - minSum Lb k_min) % (w - 1) = 0 := by
    rcases hmin_obs with ⟨hMc_eq, hMb_gt, hmod⟩ | hhi
    · exfalso
      exact h4_kmin_not_bdry_lo hp4 hpq hs2 hw3 hv3 hwv7 hBC hB_ge hC_ge hSB hSC hLb_sort hLc_sort
        hLb_lo hLb_hi hLc_lo hLc_hi h1w hkmin_lo (by clear * - hkmin_le0 hk0_hi; omega)
        hkmin_v.2.1 hkmin_v.2.2.2.2.2 hMc_eq hMb_gt hmod hkmin_first
    · exact hhi
  rcases h4_try_valid_k ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos hbsum hcsum hBC
      hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
      hkmax_leB hjmax_leC hkmax_q hkmax_v.1 hkmax_v.2.1 hkmax_v.2.2.1 hkmax_v.2.2.2.1
      hkmax_v.2.2.2.2.1 hkmax_v.2.2.2.2.2 with hreal | ⟨_, hmax_obs⟩
  · exact hreal
  have hmax_lo : maxSum Lc (q - 2 - k_max) + v = q + 1 ∧ q - 2 < maxSum Lb k_max ∧
      (q - 1 - minSum Lb k_max) % (w - 1) = 0 := by
    rcases hmax_obs with hlo | ⟨hmc_eq, hmb_lt, hmod⟩
    · exact hlo
    · exfalso
      exact h4_kmax_not_bdry_hi hp4 hpq hs2 hw3 hv3 hwv7 hBC hSB hSC hLb_sort hLc_sort
        hLb_lo hLb_hi hLc_lo hLc_hi h1w (by clear * - hkmin_lo hkmax_ge; omega) hkmax_hi
        hkmax_v.1 hkmax_v.2.2.2.2.1 hmc_eq hmb_lt hmod hkmax_last
  have hk_lt : k_min < k_max := by
    by_contra hge
    have heq : k_min = k_max := by clear * - hge hkmax_ge; omega
    subst heq
    have hle := minSum_le_maxSum hLc_sort hjmin_leC
    clear * - hle hmin_hi hmax_lo hs2 hv3; omega
  by_cases hgap2 : k_min + 2 ≤ k_max
  · let km := k_min + 1
    have hjm_lt : q - 2 - km < Lc.length := by dsimp only [km]; clear * - hjmin_leC hk_lt hkmax_q; omega
    have hmc_step : minSum Lc (q - 2 - km) + 2 ≤ minSum Lc (q - 2 - k_min) := by
      have h := minSum_succ_ge_add_two hjm_lt hLc_lo
      rwa [show q - 2 - km + 1 = q - 2 - k_min by dsimp only [km]; clear * - hk_lt hkmax_q; omega] at h
    have hMc_step : maxSum Lc (q - 2 - k_max) + 2 ≤ maxSum Lc (q - 2 - km) := by
      have h1 := maxSum_succ_ge_add_two
        (by clear * - hgap2 hjmin_leC hkmax_q; omega : q - 2 - k_max < Lc.length) hLc_lo
      have h2 := maxSum_mono Lc
        (by dsimp only [km]; clear * - hgap2 hkmax_q; omega : q - 2 - k_max + 1 ≤ q - 2 - km)
      clear * - h1 h2; omega
    have hL1_m : q ≤ maxSum Lb km + w := by
      have h := maxSum_mono Lb (by dsimp only [km]; omega : k_min ≤ km)
      clear * - h hkmin_v; omega
    have hU1_m : minSum Lb km + 2 ≤ q + s := by
      have h := minSum_mono Lb (by dsimp only [km]; clear * - hgap2; omega : km ≤ k_max)
      clear * - h hkmax_v; omega
    have hL3_m : minSum Lc (q - 2 - km) + 1 ≤ maxSum Lb km + w := by
      have h1 := minSum_mono Lc (by dsimp only [km]; omega : q - 2 - km ≤ q - 2 - k_min)
      have h2 := maxSum_mono Lb (by dsimp only [km]; omega : k_min ≤ km)
      clear * - h1 h2 hkmin_v; omega
    have hU3_m : minSum Lb km + 3 ≤ maxSum Lc (q - 2 - km) + v := by
      have h1 := minSum_mono Lb (by dsimp only [km]; clear * - hgap2; omega : km ≤ k_max)
      have h2 := maxSum_mono Lc (by dsimp only [km]; clear * - hgap2 hkmax_q; omega : q - 2 - k_max ≤ q - 2 - km)
      clear * - h1 h2 hkmax_v; omega
    have hL2_m : minSum Lc (q - 2 - km) + 2 ≤ q + s := by clear * - hmc_step hmin_hi; omega
    have hU2_m : q ≤ maxSum Lc (q - 2 - km) + v - 2 := by clear * - hMc_step hmax_lo; omega
    exact h4_realizable_safe_interior ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos
      hbsum hcsum hBC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
      (by dsimp only [km]; clear * - hk_lt hkmax_leB; omega)
      (by clear * - hjm_lt; omega)
      (by dsimp only [km]; clear * - hk_lt hkmax_q; omega)
      hL1_m hU1_m hL2_m hU2_m hL3_m hU3_m
  · exact h4_resolve_valid_E2 ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hBC hSB hSC hLb_lo
      hLc_sort hLc_hi h1w (by clear * - hk_lt hgap2; omega) hkmax_leB hkmax_q hjmin_leC
      hmin_hi.1 hmin_hi.2.1 hmin_hi.2.2 hmax_lo.1 hkmax_v.2.2.2.2.2 hmax_lo.2.2

/-! ## Section 5: `(3, 3)`-Jump Classification & Exact Closures (`3a`–`3e`) -/

/-- Helper: 2-edge gluing with `b_off₁ = 0, b_off₂ = 2` where `T₁` has `v₁ = 1, 2 ≤ w₁`
    (`multiTree_to_edge_w1`) and `T₂` has `b_off₂ = 2` (`universal_multiTree_edgeAt`). -/
private lemma h4_glue_b0_w1 {d p q s w v w₁ s₁ : ℕ}
    {a b c B₁ B₂ C₁ C₂ : Multiset ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (_hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (B₁ + B₂))
    (hc_eq : c = v ::ₘ (C₁ + C₂))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : B₁.card + B₂.card + C₁.card + C₂.card = p + q - 4)
    (hw1_lo : 2 ≤ w₁) (hw1_hi : w₁ + 1 ≤ w) (hv3 : 3 ≤ v) (hw2v2 : 3 ≤ (w - w₁) + (v - 1))
    (hcard1 : B₁.card + C₁.card = q - 1)
    (hs1 : s₁ ≤ s)
    (hsumB1 : w₁ + B₁.sum = q + s₁) (hsumC1 : 1 + C₁.sum = q + s₁)
    (hC1_ne : C₁ ≠ 0)
    (hg1 : (((w₁ - 1) ::ₘ B₁) + C₁).gcd = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let d₁ := q + s₁
  let d₂ := p + (s - s₁)
  let w₂ := w - w₁
  let v₂ := v - 1
  have hb_sum_eq : w + 2 + B₁.sum + B₂.sum = d := by
    have := congrArg Multiset.sum hb_eq
    simp only [Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hc_sum_eq : v + C₁.sum + C₂.sum = d := by
    have := congrArg Multiset.sum hc_eq
    simp only [Multiset.sum_cons, Multiset.sum_add] at this; omega
  have hB1_pos : ∀ x ∈ B₁, 0 < x := fun x hx =>
    hbpos x (by rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hx)))))
  have hB2_pos : ∀ x ∈ B₂, 0 < x := fun x hx =>
    hbpos x (by rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hx)))))
  have hC1_pos : ∀ y ∈ C₁, 0 < y := fun y hy =>
    hcpos y (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hy)))
  have hC2_pos : ∀ y ∈ C₂, 0 < y := fun y hy =>
    hcpos y (by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hy)))
  have hmt1 : HasMultiTree (d₁ - 1) ((w₁ - 1) ::ₘ B₁) C₁ := by
    apply universal_multiTree q
    · simp only [Multiset.card_cons]; omega
    · exact Multiset.cons_ne_zero
    · exact hC1_ne
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · exact hB1_pos x hx
    · exact hC1_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · rw [hg1, one_mul]; simp only [Multiset.card_cons]; omega
  have ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ B₁) (1 ::ₘ C₁) w₁ 1 :=
    multiTree_to_edge_w1 hw1_lo (by omega) (by omega) hmt1
  have ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ (1 ::ₘ 1 ::ₘ B₂)) (v₂ ::ₘ C₂) w₂ v₂ := by
    apply universal_multiTree_edgeAt d₂
    · simp only [Multiset.card_cons]; omega
    · omega
    · omega
    · omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx; · omega
      rcases Multiset.mem_cons.mp hx with rfl | hx; · omega
      exact hB2_pos x hx
    · exact hC2_pos
    · simp only [Multiset.sum_cons]; omega
    · omega
    · simp only [Multiset.card_cons]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 _)
  rcases glue_2edge_multiTree ht₁ ht₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast (by omega : d₁ + d₂ = d)
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha]
    have h1 : B₁.card + C₁.card + 1 = q := by omega
    have h2 : (1 ::ₘ 1 ::ₘ B₂).card + C₂.card + 1 = p := by simp only [Multiset.card_cons]; omega
    have h3 : d₁ - q = s₁ := by omega
    have h4 : d₂ - p = s - s₁ := by omega
    rw [h1, h2, h3, h4, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap,
      ← Multiset.replicate_add, Nat.add_sub_of_le hs1]
  · rw [hfy, hb_eq, show w₁ + w₂ = w by omega]
    simp only [Multiset.add_cons]
  · rw [hfz, hc_eq, show 1 + v₂ = v by omega]

/-- If `A, B : List ℕ` have equal length, `A.sum = B.sum`, and `A[t] ≤ B[t]` pointwise,
    then `A[t] = B[t]` for every index `t`. -/
private lemma list_getElem_eq_of_sum_eq_le {A B : List ℕ} (hlen : A.length = B.length)
    (hsum : A.sum = B.sum) (hle : ∀ t (ht : t < A.length), A[t]'ht ≤ B[t]'(hlen ▸ ht)) :
    ∀ t (ht : t < A.length), A[t]'ht = B[t]'(hlen ▸ ht) := by
  induction A generalizing B with
  | nil => intro t ht; simp at ht
  | cons a as ih =>
    cases B with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have hab : a ≤ b := hle 0 (by simp)
      have hle' : ∀ t (ht : t < as.length), as[t]'ht ≤ bs[t]'(hlen' ▸ ht) :=
        fun t ht => hle (t + 1) (by simp; omega)
      have hsum_le : as.sum ≤ bs.sum := list_sum_le_of_getElem_le hlen' hle'
      simp only [List.sum_cons] at hsum
      have ha_eq : a = b := by omega
      have hsum' : as.sum = bs.sum := by omega
      intro t ht
      cases t with
      | zero => exact ha_eq
      | succ t' => exact ih hlen' hsum' hle' t' (by simpa using ht)

/-- If a sorted list `L` has `1 ≤ r < L.length - 1` and `minSum L (r + 1) = maxSum L r + L[0]`,
    then all elements of `L.tail` are equal (`∀ i, 1 ≤ i → i < L.length → L[i] = L[L.length - 1]`). -/
private lemma sorted_head_gc_tight {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {r : ℕ} (hr1 : 1 ≤ r) (hr_lt : r + 1 < L.length)
    (heq : minSum L (r + 1) = maxSum L r + L[0]'(by omega)) :
    ∀ i (hi : i < L.length), 1 ≤ i → L[i]'hi = L[L.length - 1]'(by omega) := by
  have h1 : minSum L (r + 1) = L[0]'(by omega) + (L.tail.take r).sum := by
    cases L with
    | nil => simp at hr_lt
    | cons a t => simp [minSum, List.take_succ_cons]
  have h2 : maxSum L r = (L.tail.drop (L.tail.length - r)).sum := by
    cases L with
    | nil => simp at hr_lt
    | cons a t =>
      simp only [List.length_cons] at hr_lt
      have hsub : (a :: t).length - r = (t.length - r) + 1 := by
        simp only [List.length_cons]; omega
      rw [maxSum, hsub, List.drop_succ_cons]; rfl
  let A := L.tail.take r
  let B := L.tail.drop (L.tail.length - r)
  have htail_len : L.tail.length = L.length - 1 := List.length_tail
  have hA_len : A.length = r := by simp only [A, List.length_take]; omega
  have hB_len : B.length = r := by simp only [B, List.length_drop]; omega
  have hAB_len : A.length = B.length := by omega
  have hAB_sum : A.sum = B.sum := by dsimp only [A, B]; omega
  let step := L.length - 1 - r
  have hstep1 : 1 ≤ step := by omega
  have hA_get : ∀ t (ht : t < r), A[t]'(by omega) = L[t + 1]'(by omega) := by
    intro t ht
    simp only [A, List.getElem_take]
    cases L with | nil => simp at hr_lt | cons _ _ => rfl
  have hB_get : ∀ t (ht : t < r), B[t]'(by omega) = L[t + 1 + step]'(by omega) := by
    intro t ht
    simp only [B, List.getElem_drop]
    cases L with
    | nil => simp at hr_lt
    | cons hd tl =>
      have hidx : tl.length - r + t + 1 = t + 1 + step := by
        simp only [step, List.length_cons]; omega
      simp only [List.tail_cons]
      have hrew : (hd :: tl)[t + 1 + step]'(by omega) = (hd :: tl)[(tl.length - r + t) + 1]'(by omega) := by
        congr 1; exact hidx.symm
      rw [hrew, List.getElem_cons_succ]
  have hpt : ∀ t (ht : t < A.length), A[t]'ht ≤ B[t]'(hAB_len ▸ ht) := by
    intro t ht
    have ht' : t < r := by omega
    rw [hA_get t ht', hB_get t ht']
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
  have hpeq := list_getElem_eq_of_sum_eq_le hAB_len hAB_sum hpt
  have hall1 : ∀ m (hm : m < L.length - 1), L[m + 1]'(by omega) = L[1]'(by omega) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      by_cases hm_lt : m < step
      · have h0 := hpeq 0 (by omega)
        rw [hA_get 0 (by omega), hB_get 0 (by omega)] at h0
        have hlo := list_getElem_mono_of_pairwise hsort (by omega : 1 ≤ m + 1) (by omega : m + 1 < L.length)
        have hhi := list_getElem_mono_of_pairwise hsort (by omega : m + 1 ≤ 0 + 1 + step) (by omega : 0 + 1 + step < L.length)
        simp only [zero_add] at h0 hhi
        omega
      · let t := m - step
        have ht_lt : t < r := by omega
        have ht_eq := hpeq t (by omega)
        rw [hA_get t ht_lt, hB_get t ht_lt] at ht_eq
        have ht_eq' : L[t + 1]'(by omega) = L[m + 1]'(by omega) := by
          convert ht_eq using 2; omega
        rw [← ht_eq']
        exact ih t (by omega) (by omega)
  have hlast : L[L.length - 1]'(by omega) = L[1]'(by omega) := by
    have := hall1 (L.length - 2) (by omega)
    simpa [show L.length - 2 + 1 = L.length - 1 by omega] using this
  intro i hi hi1
  have h1 : L[i]'hi = L[1]'(by omega) := by
    convert hall1 (i - 1) (by omega) using 2; omega
  omega

/-- Subcase `3a`: `(3, 3)` jump with `w = 4, v = 3, b₁ = 2, 2 ∉ b` (`Lb ⊆ {3, 4}`, `Lc ⊆ {2, 3}`).
    Closed directly at index `(k + 1, j)` with `b_off₁ = 0, b_off₂ = 2, (w₁, v₁) = (2, 1)`. -/
private lemma h4_jump33_3a {d p q s k : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hb_eq : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + 6 = p + q + s) (hSC : Lc.sum + 3 = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_34 : ∀ x ∈ Lb, 3 ≤ x ∧ x ≤ 4) (hLc_23 : ∀ y ∈ Lc, 2 ≤ y ∧ y ≤ 3)
    (hkB : k < Lb.length) (hj1 : 1 ≤ q - 2 - k) (hjC : q - 2 - k ≤ Lc.length)
    (hLc0_eq : Lc[0]'(by omega) = 2)
    (hU1 : minSum Lb (k + 1) + 2 ≤ q + s)
    (hU2 : q ≤ maxSum Lc (q - 2 - (k + 1)) + 2)
    (hL3_fail : maxSum Lb k + 4 < minSum Lc (q - 2 - k) + 1)
    (hU3_fail : maxSum Lc (q - 2 - (k + 1)) + 3 < minSum Lb (k + 1) + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let j := q - 2 - k
  change 1 ≤ j at hj1
  change j ≤ Lc.length at hjC
  change maxSum Lb k + 4 < minSum Lc j + 1 at hL3_fail
  have hj_pred : q - 2 - (k + 1) = j - 1 := by omega
  rw [hj_pred] at hU2 hU3_fail
  have hgc_b := head_golden_crossing hLb_sort hkB
  have hgc_c : minSum Lc j ≤ maxSum Lc (j - 1) + Lc[0]'(by omega) := by
    have h := head_golden_crossing hLc_sort (by omega : j - 1 < Lc.length)
    rwa [show j - 1 + 1 = j by omega] at h
  have hLb0_le : Lb[0]'(by omega) ≤ 4 := (hLb_34 _ (List.getElem_mem (by omega))).2
  let sb := minSum Lb (k + 1)
  let sc := sb + 1
  have hmc_le_sc : minSum Lc j ≤ sc := by omega
  have hsc_le_Mc : sc ≤ maxSum Lc j := by
    by_cases hstep : sb ≤ maxSum Lb k + 3
    · have := minSum_le_maxSum hLc_sort hjC; omega
    · have hsb_eq : sb = maxSum Lb k + 4 := by omega
      by_cases hmc_gt : maxSum Lb k + 5 ≤ minSum Lc j
      · have := minSum_le_maxSum hLc_sort hjC; omega
      · have hmc_eq : minSum Lc j = maxSum Lb k + 4 := by omega
        have hLb0_4 : Lb[0]'(by omega) = 4 := by omega
        have hLb_all4 : ∀ x ∈ Lb, x = 4 := fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
          have hlo := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht
          have hhi := (hLb_34 _ (List.getElem_mem ht)).2; omega
        have hSB_eq : Lb.sum = 4 * Lb.length := by
          have h1 := list_length_mul_le_sum (L := Lb) (a := 4) (fun x hx => by rw [hLb_all4 x hx])
          have h2 := list_sum_le_length_mul (L := Lb) (a := 4) (fun x hx => by rw [hLb_all4 x hx])
          omega
        have hMb_eq : maxSum Lb k = 4 * k := by
          rw [maxSum]
          have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k)) (a := 4)
            (fun x hx => by rw [hLb_all4 x (List.mem_of_mem_drop hx)])
          have h2 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k)) (a := 4)
            (fun x hx => by rw [hLb_all4 x (List.mem_of_mem_drop hx)])
          rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
        have hj_lt_C : j < Lc.length := by
          by_contra hge
          have hj_eq : j = Lc.length := by omega
          have hmcC : minSum Lc Lc.length = Lc.sum := by rw [minSum, List.take_length]
          rw [hj_eq, hmcC] at hmc_eq
          omega
        have hLc_last3 : Lc[Lc.length - 1]'(by omega) = 3 := by
          by_contra hne3
          have hall2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
            rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
            have h1 := (hLc_23 _ (List.getElem_mem ht)).1
            have h2 := list_getElem_mono_of_pairwise hLc_sort (by omega : t ≤ Lc.length - 1) (by omega)
            have h3 := (hLc_23 _ (List.getElem_mem (by omega : Lc.length - 1 < Lc.length))).2
            omega
          have hSC_eq : Lc.sum = 2 * Lc.length := by
            have h1 := list_length_mul_le_sum (L := Lc) (a := 2) (fun y hy => by rw [hall2 y hy])
            have h2 := list_sum_le_length_mul (L := Lc) (a := 2) (fun y hy => by rw [hall2 y hy])
            omega
          omega
        have hstrict : minSum Lc j + 1 ≤ maxSum Lc j := by
          have hA_len : (Lc.take j).length = j := by rw [List.length_take, Nat.min_eq_left hjC]
          have hB_len : (Lc.drop (Lc.length - j)).length = j := by rw [List.length_drop]; omega
          have hle_pt : ∀ t (ht : t < (Lc.take j).length),
              (Lc.take j)[t]'ht ≤ (Lc.drop (Lc.length - j))[t]'(by omega) := by
            intro t ht
            rw [List.getElem_take, List.getElem_drop]
            exact list_getElem_mono_of_pairwise hLc_sort (by omega) (by omega)
          have hle_sum : (Lc.take j).sum ≤ (Lc.drop (Lc.length - j)).sum :=
            list_sum_le_of_getElem_le (by omega) hle_pt
          by_contra hlt
          have heq_sum : (Lc.take j).sum = (Lc.drop (Lc.length - j)).sum := by
            rw [minSum, maxSum] at *; omega
          have hpeq := list_getElem_eq_of_sum_eq_le (by omega : (Lc.take j).length = (Lc.drop (Lc.length - j)).length)
            heq_sum hle_pt
          let st := Lc.length - j
          have hall2 : ∀ m (hm : m < Lc.length), Lc[m]'hm = 2 := by
            intro m
            induction m using Nat.strong_induction_on with
            | h m ih =>
              intro hm
              by_cases hms : m < st
              · have h0 := hpeq 0 (by omega)
                rw [List.getElem_take, List.getElem_drop] at h0
                have hlo := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le m) hm
                have hhi := list_getElem_mono_of_pairwise hLc_sort (by omega : m ≤ Lc.length - j + 0) (by omega)
                simp only [add_zero] at h0 hhi
                omega
              · let t := m - st
                have ht : t < (Lc.take j).length := by omega
                have hte := hpeq t ht
                rw [List.getElem_take, List.getElem_drop] at hte
                have hte' : Lc[t]'(by omega) = Lc[m]'hm := by convert hte using 2; omega
                rw [← hte']
                exact ih t (by omega) (by omega)
          have := hall2 (Lc.length - 1) (by omega)
          omega
        omega
  have hgap_c : maxGapOk 1 Lc := fun i hi => by
    have h1 := (hLc_23 Lc[i] (List.getElem_mem (by omega))).1
    have h2 := (hLc_23 Lc[i + 1] (List.getElem_mem hi)).2; omega
  rcases discrete_ivt_sorted hLc_sort hgap_c hjC le_rfl hmc_le_sc hsc_le_Mc (Or.inr (Or.inr (by omega))) with
    ⟨C₁, C₂, hC_split, hC_card, hC_lo, hC_hi⟩
  let S_b := Finset.univ.filter (fun i : Fin Lb.length => i.val < k + 1)
  rcases multiset_split_of_finset S_b with ⟨B₁, B₂, hB_split, hB_card, hB_sum⟩
  rw [finset_card_take (by omega : k + 1 ≤ Lb.length)] at hB_card
  rw [sum_finset_take (by omega : k + 1 ≤ Lb.length)] at hB_sum
  have hb_eq' : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ (B₁ + B₂) := by rw [hb_eq, hB_split]
  have hc_eq' : c = 3 ::ₘ (C₁ + C₂) := by rw [hc_eq, hC_split]
  have hBC' : B₁.card + B₂.card + C₁.card + C₂.card = p + q - 4 := by
    have h1 := congrArg Multiset.card hB_split
    have h2 := congrArg Multiset.card hC_split
    simp only [Multiset.coe_card, Multiset.card_add] at h1 h2; omega
  have hC1_ne : C₁ ≠ 0 := fun h => by rw [h] at hC_card; simp at hC_card; omega
  have hg1 : (((2 - 1) ::ₘ B₁) + C₁).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 B₁)))
  exact h4_glue_b0_w1 ha hp4 hpq hs2 hd hb_eq' hc_eq' hbpos hcpos hbsum hcsum hBC'
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (s₁ := sb + 2 - q) (by omega) (by omega) (by omega) hC1_ne hg1

/-- Helper: build `B₁ + B₂ = replicate n x` of cardinality `k` when `k ≤ n`. -/
private lemma replicate_split_card (n k x : ℕ) (hk : k ≤ n) :
    Multiset.replicate n x = Multiset.replicate k x + Multiset.replicate (n - k) x := by
  rw [← Multiset.replicate_add, Nat.add_sub_of_le hk]

/-- Subcase `3b`: `b = (4, 2^B, 1, 1), c = (3^m)`, `q = 5t`. -/
private lemma h4_jump33_3b {d p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hb_eq : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 3 ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + 6 = p + q + s) (hSC : Lc.sum + 3 = p + q + s)
    (hLb_all2 : ∀ x ∈ Lb, x = 2) (hLc_all3 : ∀ y ∈ Lc, y = 3)
    (hq5 : q % 5 = 0) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := 2)
      (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx))
    simpa using this
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 3 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 3)
      (fun y hy => hLc_all3 y (Multiset.mem_coe.mp hy))
    simpa using this
  have hSB_eq : Lb.sum = 2 * Lb.length := by
    have := congrArg Multiset.sum hLb_rep; simp [smul_eq_mul] at this; omega
  have hSC_eq : Lc.sum = 3 * Lc.length := by
    have := congrArg Multiset.sum hLc_rep; simp [smul_eq_mul] at this; omega
  have hB_eq : Lb.length = 3 * s - 3 := by omega
  have hC_eq : Lc.length = 2 * s - 1 := by omega
  have hpq_eq : p + q = 5 * s := by omega
  let t := q / 5
  have hq_eq : q = 5 * t := by omega
  have ht1 : 1 ≤ t := by omega
  have ht_le : t + 1 ≤ s := by omega
  let k' := 3 * t - 1
  let j' := 2 * t
  have hk'_le : k' ≤ Lb.length := by omega
  have hj'_le : j' ≤ Lc.length := by omega
  have hb_eq' : b = 4 ::ₘ 1 ::ₘ 1 ::ₘ (Multiset.replicate k' 2 + Multiset.replicate (Lb.length - k') 2) := by
    rw [hb_eq, hLb_rep, replicate_split_card Lb.length k' 2 hk'_le]
  have hc_eq' : c = 3 ::ₘ (Multiset.replicate j' 3 + Multiset.replicate (Lc.length - j') 3) := by
    rw [hc_eq, hLc_rep, replicate_split_card Lc.length j' 3 hj'_le]
  have hC1_ne : Multiset.replicate j' 3 ≠ 0 := fun h => by
    have := congrArg Multiset.card h; simp at this; omega
  have hg1 : (((3 - 1) ::ₘ Multiset.replicate k' 2) + Multiset.replicate j' 3).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_two_odd
      (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 2 _)))
      (Multiset.mem_add.mpr (Or.inr (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
      ⟨1, by omega⟩
  exact h4_glue_b0_w1 ha hp4 hpq hs2 hd hb_eq' hc_eq' hbpos hcpos hbsum hcsum
    (by simp only [Multiset.card_replicate]; omega)
    (w₁ := 3) (by omega) (by omega) (by omega) (by omega)
    (by simp only [Multiset.card_replicate]; omega)
    (s₁ := t + 1) (by omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
    hC1_ne hg1

/-- Subcase `3c`: `b = (3, 2^B, 1, 1), c = (4, 3^C)`, `q = 5t + 3`. -/
private lemma h4_jump33_3c {d p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hb_eq : b = 3 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 4 ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + 5 = p + q + s) (hSC : Lc.sum + 4 = p + q + s)
    (hLb_all2 : ∀ x ∈ Lb, x = 2) (hLc_all3 : ∀ y ∈ Lc, y = 3)
    (hq5 : q % 5 = 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := 2)
      (fun x hx => hLb_all2 x (Multiset.mem_coe.mp hx))
    simpa using this
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 3 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 3)
      (fun y hy => hLc_all3 y (Multiset.mem_coe.mp hy))
    simpa using this
  have hSB_eq : Lb.sum = 2 * Lb.length := by
    have := congrArg Multiset.sum hLb_rep; simp [smul_eq_mul] at this; omega
  have hSC_eq : Lc.sum = 3 * Lc.length := by
    have := congrArg Multiset.sum hLc_rep; simp [smul_eq_mul] at this; omega
  have hB_eq : Lb.length = 3 * s - 2 := by omega
  have hC_eq : Lc.length = 2 * s - 1 := by omega
  have hpq_eq : p + q = 5 * s + 1 := by omega
  let t := (q - 3) / 5
  have hq_eq : q = 5 * t + 3 := by omega
  have ht_le : t + 1 ≤ s := by omega
  let k' := 3 * t + 1
  let j' := 2 * t + 1
  have hk'_le : k' ≤ Lb.length := by omega
  have hj'_le : j' ≤ Lc.length := by omega
  have hb_eq' : b = 3 ::ₘ 1 ::ₘ 1 ::ₘ (Multiset.replicate k' 2 + Multiset.replicate (Lb.length - k') 2) := by
    rw [hb_eq, hLb_rep, replicate_split_card Lb.length k' 2 hk'_le]
  have hc_eq' : c = 4 ::ₘ (Multiset.replicate j' 3 + Multiset.replicate (Lc.length - j') 3) := by
    rw [hc_eq, hLc_rep, replicate_split_card Lc.length j' 3 hj'_le]
  have hC1_ne : Multiset.replicate j' 3 ≠ 0 := fun h => by
    have := congrArg Multiset.card h; simp at this
  have hg1 : (((2 - 1) ::ₘ Multiset.replicate k' 2) + Multiset.replicate j' 3).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 _)))
  exact h4_glue_b0_w1 ha hp4 hpq hs2 hd hb_eq' hc_eq' hbpos hcpos hbsum hcsum
    (by simp only [Multiset.card_replicate]; omega)
    (w₁ := 2) (by omega) (by omega) (by omega) (by omega)
    (by simp only [Multiset.card_replicate]; omega)
    (s₁ := t + 1) (by omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
    (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
    hC1_ne hg1

/-- Subcase `3d`: `b = (3^{B+1}, 1, 1), c = (4, 2^C)`, `q = 5t + 1`. -/
private lemma h4_jump33_3d {d p q s : ℕ} {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hb_eq : b = 3 ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = 4 ::ₘ (Lc : Multiset ℕ))
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hSB : Lb.sum + 5 = p + q + s) (hSC : Lc.sum + 4 = p + q + s)
    (hLb_all3 : ∀ x ∈ Lb, x = 3) (hLc_all2 : ∀ y ∈ Lc, y = 2)
    (hq5 : q % 5 = 1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate Lb.length 3 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := 3)
      (fun x hx => hLb_all3 x (Multiset.mem_coe.mp hx))
    simpa using this
  have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate Lc.length 2 := by
    have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 2)
      (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
    simpa using this
  have hSB_eq : Lb.sum = 3 * Lb.length := by
    have := congrArg Multiset.sum hLb_rep; simp [smul_eq_mul] at this; omega
  have hSC_eq : Lc.sum = 2 * Lc.length := by
    have := congrArg Multiset.sum hLc_rep; simp [smul_eq_mul] at this; omega
  have hB_eq : Lb.length = 2 * s - 1 := by omega
  have hC_eq : Lc.length = 3 * s - 1 := by omega
  have hpq_eq : p + q = 5 * s + 2 := by omega
  let t := (q - 1) / 5
  have hq_eq : q = 5 * t + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  have ht_le : t + 1 ≤ s := by omega
  let k' := 2 * t
  let j' := 3 * t
  let d₁ := q + (t + 1)
  let d₂ := p + (s - (t + 1))
  let B₁ := Multiset.replicate k' 3
  let B₂ := Multiset.replicate (Lb.length - k') 3
  let C₁ := Multiset.replicate j' 2
  let C₂ := Multiset.replicate (Lc.length - j') 2
  have hB1_eq : B₁ = 3 ::ₘ Multiset.replicate (k' - 1) 3 := by
    simp only [B₁]; rw [← Multiset.replicate_succ]; congr 1; omega
  have hC1_eq : C₁ = Multiset.replicate 1 2 + Multiset.replicate (j' - 1) 2 := by
    simp only [C₁]; rw [← Multiset.replicate_add]; congr 1; omega
  have ht₁ : HasMultiTreeEdgeAt d₁ (2 ::ₘ B₁) (2 ::ₘ C₁) 2 2 := by
    rw [hB1_eq, hC1_eq]
    exact multiTree_edge_22_of_odd_twos (m := 1)
      (fun h => by have := congrArg Multiset.card h; simp at this; omega)
      (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
      (fun y hy => by rw [(Multiset.mem_replicate.mp hy).2]; omega)
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
      (by simp only [Multiset.sum_replicate, smul_eq_mul]; omega)
      (by simp only [Multiset.card_replicate]; omega)
  have ht₂ : HasMultiTreeEdgeAt d₂ (1 ::ₘ (1 ::ₘ 1 ::ₘ B₂)) (2 ::ₘ C₂) 1 2 := by
    apply universal_multiTree_edgeAt d₂
    · simp only [B₂, C₂, Multiset.card_cons, Multiset.card_replicate]; omega
    · omega
    · omega
    · omega
    · intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx; · omega
      rcases Multiset.mem_cons.mp hx with rfl | hx; · omega
      rw [(Multiset.mem_replicate.mp hx).2]; omega
    · intro y hy; rw [(Multiset.mem_replicate.mp hy).2]; omega
    · simp only [B₂, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul]; omega
    · simp only [C₂, Multiset.sum_replicate, smul_eq_mul]; omega
    · simp only [B₂, C₂, Multiset.card_cons, Multiset.card_replicate]; omega
    · exact Or.inl (Multiset.mem_cons_self 1 _)
  rcases glue_2edge_multiTree ht₁ ht₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  apply realizable_cast (by omega : d₁ + d₂ = d)
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, ha]
    have h1 : B₁.card + C₁.card + 1 = q := by simp only [B₁, C₁, Multiset.card_replicate]; omega
    have h2 : (1 ::ₘ 1 ::ₘ B₂).card + C₂.card + 1 = p := by
      simp only [B₂, C₂, Multiset.card_cons, Multiset.card_replicate]; omega
    have h3 : d₁ - q = t + 1 := by omega
    have h4 : d₂ - p = s - (t + 1) := by omega
    rw [h1, h2, h3, h4, Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap,
      ← Multiset.replicate_add, Nat.add_sub_of_le ht_le]
  · rw [hfy, hb_eq, hLb_rep, show (2 : ℕ) + 1 = 3 from rfl]
    have hsp := replicate_split_card Lb.length k' 3 (by omega : k' ≤ Lb.length)
    simp only [B₁, B₂, Multiset.add_cons, ← hsp]
  · rw [hfz, hc_eq, hLc_rep, show (2 : ℕ) + 2 = 4 from rfl]
    have hsp := replicate_split_card Lc.length j' 2 (by omega : j' ≤ Lc.length)
    simp only [C₁, C₂, ← hsp]

/-- Case `Lb[0] = 1` of `(3, 3)` jump: impossible. -/
private lemma h4_jump33_lb0_eq1 {p q s w v k j : ℕ} {Lb Lc : List ℕ}
    (hp4 : 4 ≤ p) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (_hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_hi : ∀ x ∈ Lb, x ≤ w) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hkB : k < Lb.length) (hj_def : j = q - 2 - k) (hj1 : 1 ≤ j) (hjC : j ≤ Lc.length)
    (hU1 : minSum Lb (k + 1) + 2 ≤ q + s)
    (hL3_fail : maxSum Lb k + w < minSum Lc j + 1)
    (hU3_fail : maxSum Lc (j - 1) + v < minSum Lb (k + 1) + 3)
    (hLb0_1 : Lb[0]'(by omega) = 1) : False := by
  have hgc_b := head_golden_crossing hLb_sort hkB
  have hgc_c : minSum Lc j ≤ maxSum Lc (j - 1) + Lc[0]'(by omega) := by
    have h := head_golden_crossing hLc_sort (by omega : j - 1 < Lc.length)
    rwa [show j - 1 + 1 = j by omega] at h
  have hLc0_hi : Lc[0]'(by omega) ≤ v := hLc_hi _ (List.getElem_mem (by omega))
  have hw3_eq : w = 3 := by omega
  have hLc0_v : Lc[0]'(by omega) = v := by omega
  have hv4 : 4 ≤ v := by omega
  have hLc_all_v : ∀ y ∈ Lc, y = v := fun y hy => by
    rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
    have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
    have h2 := hLc_hi _ (List.getElem_mem ht); omega
  have hSC_mul : Lc.sum = Lc.length * v := by
    have h1 := list_length_mul_le_sum (L := Lc) (a := v) (fun y hy => by rw [hLc_all_v y hy])
    have h2 := list_sum_le_length_mul (L := Lc) (a := v) (fun y hy => by rw [hLc_all_v y hy])
    omega
  have hmc_mul : minSum Lc j = j * v := by
    rw [minSum]
    have h1 := list_length_mul_le_sum (L := Lc.take j) (a := v)
      (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_take hy)])
    have h2 := list_sum_le_length_mul (L := Lc.take j) (a := v)
      (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_take hy)])
    rw [List.length_take, Nat.min_eq_left hjC] at h1 h2; omega
  have hMc_mul : maxSum Lc (j - 1) = (j - 1) * v := by
    rw [maxSum]
    have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (j - 1))) (a := v)
      (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
    have h2 := list_sum_le_length_mul (L := Lc.drop (Lc.length - (j - 1))) (a := v)
      (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
    rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
  have hmb_tight : minSum Lb (k + 1) = maxSum Lb k + 1 := by
    have : (j - 1) * v + v = j * v := by
      have := Nat.sub_add_cancel hj1; calc (j - 1) * v + v = (j - 1 + 1) * v := by ring
        _ = j * v := by rw [this]
    omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hMb0 : maxSum Lb 0 = 0 := by rw [maxSum, Nat.sub_zero, List.drop_length]; simp
    rw [hk0'] at hL3_fail hU3_fail hmb_tight
    rw [hMb0] at hL3_fail hmb_tight
    have h3_eq : j * v = 3 := by omega
    nlinarith only [hj1, hv4, h3_eq]
  have hk_lt_last : k + 1 < Lb.length := by
    by_contra hge
    have hkeq : k + 1 = Lb.length := by omega
    have hmbB : minSum Lb Lb.length = Lb.sum := by rw [minSum, List.take_length]
    rw [hkeq, hmbB] at hU1; omega
  have htail_eq := sorted_head_gc_tight hLb_sort hk_pos hk_lt_last (by rwa [hLb0_1])
  let r := Lb[Lb.length - 1]'(by omega)
  have hr_ge1 : 1 ≤ r := by
    have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le _) (by omega : Lb.length - 1 < Lb.length)
    omega
  have hr_le3 : r ≤ 3 := by
    have := hLb_hi r (List.getElem_mem (by omega)); omega
  have hSB_eq : Lb.sum = 1 + (Lb.length - 1) * r := by
    cases hL : Lb with
    | nil => simp [hL] at hkB
    | cons a tl =>
      have ha1 : a = 1 := by simpa [hL] using hLb0_1
      have htl : ∀ x ∈ tl, x = r := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        have h := htail_eq (t + 1) (by simp [hL]; omega) (by omega)
        simp only [r, hL] at h ⊢; simpa using h
      have h1 := list_length_mul_le_sum (L := tl) (a := r) (fun x hx => by rw [htl x hx])
      have h2 := list_sum_le_length_mul (L := tl) (a := r) (fun x hx => by rw [htl x hx])
      simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel, ha1]; omega
  have hmc_ge4 : 4 * (Lc.length + 1) ≤ (Lc.length + 1) * v := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hv4
  have htot_c : (Lc.length + 1) * v = p + q + s := by
    have : (Lc.length + 1) * v = Lc.length * v + v := by ring
    omega
  rcases (by clear * - hr_ge1 hr_le3; omega : r = 1 ∨ r = 2 ∨ r = 3) with hr1 | hr2 | hr3
  · rw [hr1] at hSB_eq; clear * - hSB_eq hSB hw3_eq hBC htot_c hmc_ge4 hC_ge hkB hs2; omega
  · rw [hr2] at hSB_eq; clear * - hSB_eq hSB hw3_eq hBC htot_c hmc_ge4 hC_ge hkB hs2; omega
  · rw [hr3] at hSB_eq; clear * - hSB_eq hSB hw3_eq hBC htot_c hmc_ge4 hC_ge hkB hs2; omega

/-- Case `Lb[0] = 2` of `(3, 3)` jump: closes via `3b` or `3c`. -/
private lemma h4_jump33_lb0_eq2 {d p q s w v k j : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_hi : ∀ x ∈ Lb, x ≤ w) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hkB : k < Lb.length) (hj_def : j = q - 2 - k) (hj1 : 1 ≤ j) (hjC : j ≤ Lc.length)
    (hU1 : minSum Lb (k + 1) + 2 ≤ q + s)
    (hU2 : q ≤ maxSum Lc (j - 1) + v - 1)
    (hL3_fail : maxSum Lb k + w < minSum Lc j + 1)
    (hU3_fail : maxSum Lc (j - 1) + v < minSum Lb (k + 1) + 3)
    (hLb0_2 : Lb[0]'(by omega) = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgc_b := head_golden_crossing hLb_sort hkB
  have hgc_c : minSum Lc j ≤ maxSum Lc (j - 1) + Lc[0]'(by omega) := by
    have h := head_golden_crossing hLc_sort (by omega : j - 1 < Lc.length)
    rwa [show j - 1 + 1 = j by omega] at h
  have hLc0_hi : Lc[0]'(by omega) ≤ v := hLc_hi _ (List.getElem_mem (by omega))
  have hw_le4 : w ≤ 4 := by omega
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk0' : k = 0 := by omega
    have hmb1 : minSum Lb 1 = 2 := by
      cases hL : Lb with
      | nil => simp [hL] at hkB
      | cons a tl => simp [minSum, show a = 2 by simpa [hL] using hLb0_2]
    rw [hk0'] at hU3_fail
    rw [hmb1] at hU3_fail; omega
  rcases (by omega : w = 4 ∨ w = 3) with hw4_eq | hw3_eq
  · subst hw4_eq
    have hLc0_v : Lc[0]'(by omega) = v := by omega
    have hLc_all_v : ∀ y ∈ Lc, y = v := fun y hy => by
      rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
      have h2 := hLc_hi _ (List.getElem_mem ht); omega
    have hSC_mul : Lc.sum = Lc.length * v := by
      have h1 := list_length_mul_le_sum (L := Lc) (a := v) (fun y hy => by rw [hLc_all_v y hy])
      have h2 := list_sum_le_length_mul (L := Lc) (a := v) (fun y hy => by rw [hLc_all_v y hy])
      omega
    have hmc_mul : minSum Lc j = j * v := by
      rw [minSum]
      have h1 := list_length_mul_le_sum (L := Lc.take j) (a := v)
        (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_take hy)])
      have h2 := list_sum_le_length_mul (L := Lc.take j) (a := v)
        (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_take hy)])
      rw [List.length_take, Nat.min_eq_left hjC] at h1 h2; omega
    have hMc_mul : maxSum Lc (j - 1) = (j - 1) * v := by
      rw [maxSum]
      have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (j - 1))) (a := v)
        (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
      have h2 := list_sum_le_length_mul (L := Lc.drop (Lc.length - (j - 1))) (a := v)
        (fun y hy => by rw [hLc_all_v y (List.mem_of_mem_drop hy)])
      rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
    have hmb_tight : minSum Lb (k + 1) = maxSum Lb k + 2 := by
      have : (j - 1) * v + v = j * v := by
        have := Nat.sub_add_cancel hj1; calc (j - 1) * v + v = (j - 1 + 1) * v := by ring
          _ = j * v := by rw [this]
      omega
    have hk_lt_last : k + 1 < Lb.length := by
      by_contra hge
      have hkeq : k + 1 = Lb.length := by omega
      have hmbB : minSum Lb Lb.length = Lb.sum := by rw [minSum, List.take_length]
      rw [hkeq, hmbB] at hU1 hmb_tight
      have hp4_eq : p = 4 := by omega
      have hj_eq : j = Lc.length - 1 := by omega
      have hmc_j : minSum Lc j = Lc.sum - v := by
        rw [hmc_mul, hSC_mul, hj_eq, Nat.sub_mul, one_mul]
      omega
    have htail_eq := sorted_head_gc_tight hLb_sort hk_pos hk_lt_last (by rwa [hLb0_2])
    let r := Lb[Lb.length - 1]'(by omega)
    have hr_ge2 : 2 ≤ r := by
      have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le _) (by omega : Lb.length - 1 < Lb.length)
      omega
    have hr_le4 : r ≤ 4 := hLb_hi r (List.getElem_mem (by omega))
    have hSB_eq : Lb.sum = 2 + (Lb.length - 1) * r := by
      cases hL : Lb with
      | nil => simp [hL] at hkB
      | cons a tl =>
        have ha2 : a = 2 := by simpa [hL] using hLb0_2
        have htl : ∀ x ∈ tl, x = r := fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
          have h := htail_eq (t + 1) (by simp [hL]; omega) (by omega)
          simp only [r, hL] at h ⊢; simpa using h
        have h1 := list_length_mul_le_sum (L := tl) (a := r) (fun x hx => by rw [htl x hx])
        have h2 := list_sum_le_length_mul (L := tl) (a := r) (fun x hx => by rw [htl x hx])
        simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel, ha2]; omega
    have htot_c : (Lc.length + 1) * v = p + q + s := by
      have : (Lc.length + 1) * v = Lc.length * v + v := by ring
      omega
    have h3c_le : 3 * (Lc.length + 1) ≤ (Lc.length + 1) * v := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ hv3
    have hr2_eq : r = 2 := by
      rcases (by clear * - hr_ge2 hr_le4; omega : r = 2 ∨ r = 3 ∨ r = 4) with hr2 | hr3 | hr4
      · exact hr2
      · rw [hr3] at hSB_eq; clear * - hSB_eq hSB hBC htot_c h3c_le hC_ge hkB; omega
      · rw [hr4] at hSB_eq; clear * - hSB_eq hSB hBC htot_c h3c_le hC_ge hkB; omega
    have hv3_eq : v = 3 := by
      by_contra hne3
      have hv4 : 4 ≤ v := by omega
      have h4c : 4 * (Lc.length + 1) ≤ (Lc.length + 1) * v := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hv4
      rw [hr2_eq] at hSB_eq; clear * - hSB_eq hSB hBC htot_c h4c hC_ge hkB; omega
    subst hv3_eq
    have hLb_all2 : ∀ x ∈ Lb, x = 2 := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht
      have h2 := list_getElem_mono_of_pairwise hLb_sort (by omega : t ≤ Lb.length - 1) (by omega)
      omega
    have hMb_2k : maxSum Lb k = 2 * k := by
      rw [maxSum]
      have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k)) (a := 2)
        (fun x hx => by rw [hLb_all2 x (List.mem_of_mem_drop hx)])
      have h2 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k)) (a := 2)
        (fun x hx => by rw [hLb_all2 x (List.mem_of_mem_drop hx)])
      rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
    have h3q : 3 * q = 5 * k + 10 := by
      rw [hMb_2k] at hL3_fail hmb_tight
      rw [hmc_mul] at hL3_fail
      rw [hMc_mul] at hU3_fail
      have : (j - 1) * 3 + 3 = j * 3 := by clear * - hj1; omega
      clear * - hL3_fail hU3_fail hmb_tight this hj_def hj1; omega
    exact h4_jump33_3b ha hp4 hpq hs2 hd hb_eq hc_eq hbpos hcpos hbsum hcsum hBC hSB hSC
      hLb_all2 hLc_all_v (by omega)
  · subst hw3_eq
    have hv4 : 4 ≤ v := by omega
    have hLc0_ge : v - 1 ≤ Lc[0]'(by omega) := by omega
    have hSB_ge2 : 2 * Lb.length ≤ Lb.sum := by
      have h := list_length_mul_le_sum (L := Lb) (a := 2) (fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht; omega)
      linarith only [h]
    have hSC_ge : Lc.length * (v - 1) ≤ Lc.sum :=
      list_length_mul_le_sum (fun y hy => by
        rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
        have := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht; omega)
    have hv4_eq : v = 4 := by
      by_contra hne4
      have hv5 : 4 ≤ v - 1 := by omega
      have h4c : 4 * Lc.length ≤ Lc.length * (v - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hv5
      clear * - hSB hSB_ge2 hSC hSC_ge h4c hBC hC_ge hv5; omega
    subst hv4_eq
    have hLc0_3 : Lc[0]'(by omega) = 3 := by
      by_contra hne3
      have hLc0_4 : Lc[0]'(by omega) = 4 := by omega
      have hLc_all4 : ∀ y ∈ Lc, y = 4 := fun y hy => by
        rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
        have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
        have h2 := hLc_hi _ (List.getElem_mem ht); omega
      have hSC4 : Lc.sum = 4 * Lc.length := by
        have h1 := list_length_mul_le_sum (L := Lc) (a := 4) (fun y hy => by rw [hLc_all4 y hy])
        have h2 := list_sum_le_length_mul (L := Lc) (a := 4) (fun y hy => by rw [hLc_all4 y hy])
        omega
      clear * - hSB hSB_ge2 hSC hSC4 hBC hC_ge; omega
    have hj2 : 2 ≤ j := by
      by_contra hle1
      have hj1_eq : j = 1 := by omega
      have hMc0 : maxSum Lc 0 = 0 := by rw [maxSum, Nat.sub_zero, List.drop_length]; simp
      rw [hj1_eq] at hU2; simp [hMc0] at hU2; omega
    have hk_lt_last : k + 1 < Lb.length := by
      by_contra hge
      have hkeq : k + 1 = Lb.length := by omega
      have hmbB : minSum Lb Lb.length = Lb.sum := by rw [minSum, List.take_length]
      rw [hkeq, hmbB] at hU1; omega
    have hj_lt_C : j < Lc.length := by
      by_contra hge
      have hjeq : j = Lc.length := by omega
      have hMcC : maxSum Lc (Lc.length - 1) + Lc[0]'(by omega) = Lc.sum := by
        have h := minSum_add_maxSum_compl Lc (by omega : 1 ≤ Lc.length)
        have h1 : minSum Lc 1 = Lc[0]'(by omega) := by
          simp only [minSum, List.take_succ_eq_append_getElem (by omega : 0 < Lc.length),
            List.take_zero, List.nil_append, List.sum_singleton]
        rw [h1] at h; omega
      rw [hjeq] at hU3_fail
      clear * - hMcC hLc0_3 hSC hU3_fail hU1 hp4; omega
    have hmb_tight : minSum Lb (k + 1) = maxSum Lb k + 2 := by omega
    have hmc_tight : minSum Lc j = maxSum Lc (j - 1) + 3 := by omega
    have hLb_tail := sorted_head_gc_tight hLb_sort hk_pos hk_lt_last (by rwa [hLb0_2])
    have hLc_tail := sorted_head_gc_tight hLc_sort (by omega : 1 ≤ j - 1) (by omega)
      (by simpa [show j - 1 + 1 = j by omega, hLc0_3] using hmc_tight)
    let rb := Lb[Lb.length - 1]'(by omega)
    let rc := Lc[Lc.length - 1]'(by omega)
    have hrb_eq2 : rb = 2 := by
      have hle3 : rb ≤ 3 := hLb_hi rb (List.getElem_mem (by omega))
      have hge2 : 2 ≤ rb := by
        have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le _) (by omega : Lb.length - 1 < Lb.length)
        omega
      by_contra hne2
      have hrb3 : rb = 3 := by omega
      have hSB_eq : Lb.sum = 2 + 3 * (Lb.length - 1) := by
        cases hL : Lb with
        | nil => simp [hL] at hkB
        | cons a tl =>
          have ha2 : a = 2 := by simpa [hL] using hLb0_2
          have htl : ∀ x ∈ tl, x = 3 := fun x hx => by
            rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
            have h := hLb_tail (t + 1) (by simp [hL]; omega) (by omega)
            have hrb_eq : (a :: tl)[tl.length]'(by simp) = 3 := by
              simpa [rb, hL] using hrb3
            simpa [hL, hrb_eq] using h
          have h1 := list_length_mul_le_sum (L := tl) (a := 3) (fun x hx => by rw [htl x hx])
          have h2 := list_sum_le_length_mul (L := tl) (a := 3) (fun x hx => by rw [htl x hx])
          simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel, ha2]; omega
      clear * - hSB_eq hSB hSC hSC_ge hBC hC_ge hkB; omega
    have hrc_eq3 : rc = 3 := by
      have hle4 : rc ≤ 4 := hLc_hi rc (List.getElem_mem (by omega))
      have hge3 : 3 ≤ rc := by
        have := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le _) (by omega : Lc.length - 1 < Lc.length)
        omega
      by_contra hne3
      have hrc4 : rc = 4 := by omega
      have hSC_eq : Lc.sum = 3 + 4 * (Lc.length - 1) := by
        cases hL : Lc with
        | nil => simp [hL] at hjC; omega
        | cons a tl =>
          have ha3 : a = 3 := by simpa [hL] using hLc0_3
          have htl : ∀ y ∈ tl, y = 4 := fun y hy => by
            rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
            have h := hLc_tail (t + 1) (by simp [hL]; omega) (by omega)
            have hrc_eq : (a :: tl)[tl.length]'(by simp) = 4 := by
              simpa [rc, hL] using hrc4
            simpa [hL, hrc_eq] using h
          have h1 := list_length_mul_le_sum (L := tl) (a := 4) (fun y hy => by rw [htl y hy])
          have h2 := list_sum_le_length_mul (L := tl) (a := 4) (fun y hy => by rw [htl y hy])
          simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel, ha3]; omega
      have hSB2 : Lb.sum = 2 * Lb.length := by
        have hall2 : ∀ x ∈ Lb, x = 2 := fun x hx => by
          rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
          have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht
          have h2 := list_getElem_mono_of_pairwise hLb_sort (by omega : t ≤ Lb.length - 1) (by omega)
          omega
        have h1 := list_length_mul_le_sum (L := Lb) (a := 2) (fun x hx => by rw [hall2 x hx])
        have h2 := list_sum_le_length_mul (L := Lb) (a := 2) (fun x hx => by rw [hall2 x hx])
        omega
      clear * - hSC_eq hSB2 hSB hSC hBC hC_ge hj1 hjC; omega
    have hLb_all2 : ∀ x ∈ Lb, x = 2 := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht
      have h2 := list_getElem_mono_of_pairwise hLb_sort (by omega : t ≤ Lb.length - 1) (by omega)
      omega
    have hLc_all3 : ∀ y ∈ Lc, y = 3 := fun y hy => by
      rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
      have h2 := list_getElem_mono_of_pairwise hLc_sort (by omega : t ≤ Lc.length - 1) (by omega)
      omega
    have hMb_2k : maxSum Lb k = 2 * k := by
      rw [maxSum]
      have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k)) (a := 2)
        (fun x hx => by rw [hLb_all2 x (List.mem_of_mem_drop hx)])
      have h2 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k)) (a := 2)
        (fun x hx => by rw [hLb_all2 x (List.mem_of_mem_drop hx)])
      rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
    have hmc_3j : minSum Lc j = 3 * j := by
      rw [minSum]
      have h1 := list_length_mul_le_sum (L := Lc.take j) (a := 3)
        (fun y hy => by rw [hLc_all3 y (List.mem_of_mem_take hy)])
      have h2 := list_sum_le_length_mul (L := Lc.take j) (a := 3)
        (fun y hy => by rw [hLc_all3 y (List.mem_of_mem_take hy)])
      rw [List.length_take, Nat.min_eq_left hjC] at h1 h2; omega
    have h3q : 3 * q = 5 * k + 9 := by omega
    exact h4_jump33_3c ha hp4 hpq hs2 hd hb_eq hc_eq hbpos hcpos hbsum hcsum hBC hSB hSC
      hLb_all2 hLc_all3 (by omega)

/-- Case `Lb[0] ≥ 3` of `(3, 3)` jump: closes via `3a`, `3d`, or Family E1 (`3e`). -/
private lemma h4_jump33_lb0_ge3 {d p q s w v k j : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hB_ge : s - 1 ≤ Lb.length) (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hkB : k < Lb.length) (hj_def : j = q - 2 - k) (hj1 : 1 ≤ j) (hjC : j ≤ Lc.length)
    (hU1 : minSum Lb (k + 1) + 2 ≤ q + s)
    (hU2 : q ≤ maxSum Lc (j - 1) + v - 1)
    (hL3_fail : maxSum Lb k + w < minSum Lc j + 1)
    (hU3_fail : maxSum Lc (j - 1) + v < minSum Lb (k + 1) + 3)
    (hLb0_3 : 3 ≤ Lb[0]'(by omega)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hgc_b := head_golden_crossing hLb_sort hkB
  have hgc_c : minSum Lc j ≤ maxSum Lc (j - 1) + Lc[0]'(by omega) := by
    have h := head_golden_crossing hLc_sort (by omega : j - 1 < Lc.length)
    rwa [show j - 1 + 1 = j by omega] at h
  have hLb0_hi : Lb[0]'(by omega) ≤ w := hLb_hi _ (List.getElem_mem (by omega))
  have hLc0_lo : 2 ≤ Lc[0]'(by omega) := hLc_lo _ (List.getElem_mem (by omega))
  have hLc0_hi : Lc[0]'(by omega) ≤ v := hLc_hi _ (List.getElem_mem (by omega))
  have hLb_ge3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by
    rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
    have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht; omega
  have hSB_ge3 : 3 * Lb.length ≤ Lb.sum := by
    have := list_length_mul_le_sum hLb_ge3; linarith only [this]
  have hLc0_2 : Lc[0]'(by omega) = 2 := by
    by_contra hne2
    have hLc_ge3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by
      rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
      have := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht; omega
    have hSC_ge3 : 3 * Lc.length ≤ Lc.sum := by
      have := list_length_mul_le_sum hLc_ge3; linarith only [this]
    omega
  have hv_le4 : v ≤ 4 := by omega
  rcases (by omega : v = 3 ∨ v = 4) with hv3_eq | hv4_eq
  · subst hv3_eq
    have hw4 : 4 ≤ w := by omega
    by_cases hw4_eq : w = 4
    · subst hw4_eq
      have hj_pred : q - 2 - (k + 1) = j - 1 := by omega
      exact h4_jump33_3a ha hp4 hpq hs2 hd hb_eq hc_eq hbpos hcpos hbsum hcsum hBC hSB hSC
        hLb_sort hLc_sort (fun x hx => ⟨hLb_ge3 x hx, hLb_hi x hx⟩)
        (fun y hy => ⟨hLc_lo y hy, hLc_hi y hy⟩) hkB (by omega) (by omega) hLc0_2 hU1
        (by simpa [hj_pred] using hU2) (by rwa [← hj_def]) (by simpa [hj_pred] using hU3_fail)
    · exfalso
      have hw5 : 5 ≤ w := by omega
      have hLb_ge4 : ∀ x ∈ Lb, 4 ≤ x := fun x hx => by
        rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
        have := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht; omega
      have hSB_ge4 : 4 * Lb.length ≤ Lb.sum := by
        have := list_length_mul_le_sum hLb_ge4; linarith only [this]
      have hSC_ge2 : 2 * Lc.length ≤ Lc.sum := by
        have := list_length_mul_le_sum hLc_lo; linarith only [this]
      have hw5_eq : w = 5 := by omega
      have hB_eq : Lb.length = s - 1 := by omega
      have hSB_eq : Lb.sum = 4 * Lb.length := by omega
      have hSC_eq : Lc.sum = 2 * Lc.length := by omega
      have hLb_all4 : ∀ x ∈ Lb, x = 4 := fun x hx => by
        by_contra hne4
        have hge5 : 5 ≤ x := by have := hLb_ge4 x hx; omega
        have hmem : x ∈ (Lb : Multiset ℕ) := Multiset.mem_coe.mpr hx
        have her := Multiset.cons_erase hmem
        have hrest : ∀ y ∈ (Lb : Multiset ℕ).erase x, 4 ≤ y := fun y hy =>
          hLb_ge4 y (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hy))
        have hsum_er := multiset_sum_ge_mul_card hrest
        have hcard_er : ((Lb : Multiset ℕ).erase x).card + 1 = Lb.length := by
          have := congrArg Multiset.card her
          simp only [Multiset.card_cons, Multiset.coe_card] at this; omega
        have hsum_eq : x + ((Lb : Multiset ℕ).erase x).sum = Lb.sum := by
          have := congrArg Multiset.sum her
          simp only [Multiset.sum_cons, Multiset.sum_coe] at this; omega
        omega
      have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
        by_contra hne2
        have hge3 : 3 ≤ y := by have := hLc_lo y hy; omega
        have hmem : y ∈ (Lc : Multiset ℕ) := Multiset.mem_coe.mpr hy
        have her := Multiset.cons_erase hmem
        have hrest : ∀ z ∈ (Lc : Multiset ℕ).erase y, 2 ≤ z := fun z hz =>
          hLc_lo z (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hz))
        have hsum_er := multiset_sum_ge_mul_card hrest
        have hcard_er : ((Lc : Multiset ℕ).erase y).card + 1 = Lc.length := by
          have := congrArg Multiset.card her
          simp only [Multiset.card_cons, Multiset.coe_card] at this; omega
        have hsum_eq : y + ((Lc : Multiset ℕ).erase y).sum = Lc.sum := by
          have := congrArg Multiset.sum her
          simp only [Multiset.sum_cons, Multiset.sum_coe] at this; omega
        omega
      have hMb_4k : maxSum Lb k = 4 * k := by
        rw [maxSum]
        have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k)) (a := 4)
          (fun x hx => by rw [hLb_all4 x (List.mem_of_mem_drop hx)])
        have h2 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k)) (a := 4)
          (fun x hx => by rw [hLb_all4 x (List.mem_of_mem_drop hx)])
        rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
      have hmb_4k1 : minSum Lb (k + 1) = 4 * (k + 1) := by
        rw [minSum]
        have h1 := list_length_mul_le_sum (L := Lb.take (k + 1)) (a := 4)
          (fun x hx => by rw [hLb_all4 x (List.mem_of_mem_take hx)])
        have h2 := list_sum_le_length_mul (L := Lb.take (k + 1)) (a := 4)
          (fun x hx => by rw [hLb_all4 x (List.mem_of_mem_take hx)])
        rw [List.length_take, Nat.min_eq_left (by omega)] at h1 h2; omega
      have hmc_2j : minSum Lc j = 2 * j := by
        rw [minSum]
        have h1 := list_length_mul_le_sum (L := Lc.take j) (a := 2)
          (fun y hy => by rw [hLc_all2 y (List.mem_of_mem_take hy)])
        have h2 := list_sum_le_length_mul (L := Lc.take j) (a := 2)
          (fun y hy => by rw [hLc_all2 y (List.mem_of_mem_take hy)])
        rw [List.length_take, Nat.min_eq_left hjC] at h1 h2; omega
      have hMc_2j1 : maxSum Lc (j - 1) = 2 * (j - 1) := by
        rw [maxSum]
        have h1 := list_length_mul_le_sum (L := Lc.drop (Lc.length - (j - 1))) (a := 2)
          (fun y hy => by rw [hLc_all2 y (List.mem_of_mem_drop hy)])
        have h2 := list_sum_le_length_mul (L := Lc.drop (Lc.length - (j - 1))) (a := 2)
          (fun y hy => by rw [hLc_all2 y (List.mem_of_mem_drop hy)])
        rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; omega
      clear * - hL3_fail hU3_fail hw5_eq hMb_4k hmb_4k1 hmc_2j hMc_2j1 hj1; omega
  · subst hv4_eq
    have hLb0_w : Lb[0]'(by omega) = w := by omega
    have hLb_all_w : ∀ x ∈ Lb, x = w := fun x hx => by
      rcases List.mem_iff_getElem.mp hx with ⟨t, ht, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLb_sort (Nat.zero_le t) ht
      have h2 := hLb_hi _ (List.getElem_mem ht); omega
    have hSB_mul : Lb.sum = w * Lb.length := by
      have h1 := list_length_mul_le_sum (L := Lb) (a := w) (fun x hx => by rw [hLb_all_w x hx])
      have h2 := list_sum_le_length_mul (L := Lb) (a := w) (fun x hx => by rw [hLb_all_w x hx])
      linarith only [h1, h2]
    have hSC_ge2 : 2 * Lc.length ≤ Lc.sum := by
      have := list_length_mul_le_sum hLc_lo; linarith only [this]
    have hw_le4 : w ≤ 4 := by
      by_contra hgt
      have hw5 : 5 ≤ w := by omega
      have h5b : 5 * Lb.length ≤ w * Lb.length := Nat.mul_le_mul_right _ hw5
      omega
    have hj2 : 2 ≤ j := by
      by_contra hle1
      have hj1_eq : j = 1 := by omega
      have hMc0 : maxSum Lc 0 = 0 := by rw [maxSum, Nat.sub_zero, List.drop_length]; simp
      rw [hj1_eq] at hU2; simp [hMc0] at hU2; omega
    have hj_lt_C : j < Lc.length := by
      by_contra hge
      have hjeq : j = Lc.length := by omega
      have hMcC : maxSum Lc (Lc.length - 1) + Lc[0]'(by omega) = Lc.sum := by
        have h := minSum_add_maxSum_compl Lc (by omega : 1 ≤ Lc.length)
        have h1 : minSum Lc 1 = Lc[0]'(by omega) := by
          simp only [minSum, List.take_succ_eq_append_getElem (by omega : 0 < Lc.length),
            List.take_zero, List.nil_append, List.sum_singleton]
        rw [h1] at h; omega
      rw [hjeq] at hU3_fail; omega
    have hMb_wk : maxSum Lb k = w * k := by
      rw [maxSum]
      have h1 := list_length_mul_le_sum (L := Lb.drop (Lb.length - k)) (a := w)
        (fun x hx => by rw [hLb_all_w x (List.mem_of_mem_drop hx)])
      have h2 := list_sum_le_length_mul (L := Lb.drop (Lb.length - k)) (a := w)
        (fun x hx => by rw [hLb_all_w x (List.mem_of_mem_drop hx)])
      rw [List.length_drop, Nat.sub_sub_self (by omega)] at h1 h2; linarith only [h1, h2]
    have hmb_wk1 : minSum Lb (k + 1) = w * (k + 1) := by
      rw [minSum]
      have h1 := list_length_mul_le_sum (L := Lb.take (k + 1)) (a := w)
        (fun x hx => by rw [hLb_all_w x (List.mem_of_mem_take hx)])
      have h2 := list_sum_le_length_mul (L := Lb.take (k + 1)) (a := w)
        (fun x hx => by rw [hLb_all_w x (List.mem_of_mem_take hx)])
      rw [List.length_take, Nat.min_eq_left (by clear * - hkB; omega)] at h1 h2; linarith only [h1, h2]
    have hmc_tight : minSum Lc j = maxSum Lc (j - 1) + 2 := by
      have : w * (k + 1) = w * k + w := by ring
      clear * - hL3_fail hU3_fail hgc_c hLc0_2 hMb_wk hmb_wk1 this; omega
    have hLc_tail := sorted_head_gc_tight hLc_sort (by clear * - hj2; omega : 1 ≤ j - 1)
      (by clear * - hj2 hj_lt_C; omega)
      (by simpa [show j - 1 + 1 = j by clear * - hj2; omega, hLc0_2] using hmc_tight)
    let rc := Lc[Lc.length - 1]'(by clear * - hj1 hjC; omega)
    have hrc_eq2 : rc = 2 := by
      have hle4 : rc ≤ 4 := hLc_hi rc (List.getElem_mem (by clear * - hj1 hjC; omega))
      have hge2 : 2 ≤ rc := hLc_lo rc (List.getElem_mem (by clear * - hj1 hjC; omega))
      by_contra hne2
      have hSC_eq : Lc.sum = 2 + rc * (Lc.length - 1) := by
        cases hL : Lc with
        | nil => simp [hL] at hjC; omega
        | cons a tl =>
          have ha2 : a = 2 := by simpa [hL] using hLc0_2
          have htl : ∀ y ∈ tl, y = rc := fun y hy => by
            rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
            have h := hLc_tail (t + 1) (by simp [hL]; omega) (by omega)
            simp only [rc, hL] at h ⊢; simpa using h
          have h1 := list_length_mul_le_sum (L := tl) (a := rc) (fun y hy => by rw [htl y hy])
          have h2 := list_sum_le_length_mul (L := tl) (a := rc) (fun y hy => by rw [htl y hy])
          simp only [List.sum_cons, List.length_cons, Nat.add_sub_cancel, ha2]; linarith only [h1, h2]
      have hrc3 : 3 ≤ rc := by clear * - hge2 hne2; omega
      have h3c : 3 * (Lc.length - 1) ≤ rc * (Lc.length - 1) := Nat.mul_le_mul_right _ hrc3
      have h3b : 3 * Lb.length ≤ w * Lb.length := Nat.mul_le_mul_right _ hw3
      clear * - hSC_eq h3c h3b hSB_mul hSB hSC hBC hC_ge hw3 hp4 hs2 hw_le4 hj1 hjC; omega
    have hLc_all2 : ∀ y ∈ Lc, y = 2 := fun y hy => by
      rcases List.mem_iff_getElem.mp hy with ⟨t, ht, rfl⟩
      have h1 := list_getElem_mono_of_pairwise hLc_sort (Nat.zero_le t) ht
      have h2 := list_getElem_mono_of_pairwise hLc_sort (by omega : t ≤ Lc.length - 1) (by omega)
      omega
    have hmc_2j : minSum Lc j = 2 * j := by
      rw [minSum]
      have h1 := list_length_mul_le_sum (L := Lc.take j) (a := 2)
        (fun y hy => by rw [hLc_all2 y (List.mem_of_mem_take hy)])
      have h2 := list_sum_le_length_mul (L := Lc.take j) (a := 2)
        (fun y hy => by rw [hLc_all2 y (List.mem_of_mem_take hy)])
      rw [List.length_take, Nat.min_eq_left hjC] at h1 h2; omega
    rcases (by clear * - hw3 hw_le4; omega : w = 3 ∨ w = 4) with hw3_eq | hw4_eq
    · subst hw3_eq
      have h2q : 2 * q = 5 * k + 7 := by
        clear * - hL3_fail hU3_fail hMb_wk hmb_wk1 hmc_2j hmc_tight hj_def hj1; omega
      exact h4_jump33_3d ha hp4 hpq hs2 hd hb_eq hc_eq hBC hSB hSC hLb_all_w hLc_all2 (by omega)
    · subst hw4_eq
      have hSC_2C : Lc.sum = 2 * Lc.length := by
        have h1 := list_length_mul_le_sum (L := Lc) (a := 2) (fun y hy => by rw [hLc_all2 y hy])
        have h2 := list_sum_le_length_mul (L := Lc) (a := 2) (fun y hy => by rw [hLc_all2 y hy])
        omega
      have hB_eq : Lb.length = s - 1 := by clear * - hSB_mul hSC_2C hSB hSC hBC; omega
      have hC_eq : Lc.length = 2 * s - 1 := by clear * - hSB_mul hSC_2C hSB hSC hBC hB_eq; omega
      have hq_eq : q = 3 * k + 4 := by
        clear * - hL3_fail hU3_fail hMb_wk hmb_wk1 hmc_2j hmc_tight hj_def hj1; omega
      have hp_eq : p = 3 * (s - 2 - k) + 4 := by
        clear * - hB_eq hC_eq hBC hq_eq hkB hp4 hpq; omega
      let t₁ := s - 2 - k
      let t₂ := k
      have ht12 : t₁ + t₂ + 2 = s := by dsimp only [t₁, t₂]; clear * - hB_eq hkB hs2; omega
      have hd_e1 : 4 * (t₁ + t₂ + 2) + 2 = d := by
        clear * - ht12 hp_eq hq_eq hd; omega
      rcases realizable_E1 t₁ t₂ with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      apply realizable_cast hd_e1
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx, ha, ht12, ← hp_eq, ← hq_eq]
      · rw [hfy, hb_eq]
        have hLb_rep : (Lb : Multiset ℕ) = Multiset.replicate (s - 1) 4 := by
          have := multiset_eq_replicate_of_all_eq (m := (Lb : Multiset ℕ)) (k := 4)
            (fun x hx => hLb_all_w x (Multiset.mem_coe.mp hx))
          simpa [hB_eq] using this
        rw [hLb_rep, ht12, Multiset.cons_swap 4 1, Multiset.cons_swap 4 1,
          ← Multiset.replicate_succ, show s - 1 + 1 = s by omega]
      · rw [hfz, hc_eq]
        have hLc_rep : (Lc : Multiset ℕ) = Multiset.replicate (2 * s - 1) 2 := by
          have := multiset_eq_replicate_of_all_eq (m := (Lc : Multiset ℕ)) (k := 2)
            (fun y hy => hLc_all2 y (Multiset.mem_coe.mp hy))
          simpa [hC_eq] using this
        rw [hLc_rep, ht12]

/-- Resolve the `(3, 3)`-jump branch of `h4_helly_dichotomy` completely via `3a`–`3e`. -/
private lemma h4_resolve_jump33 {d p q s w v k : ℕ}
    {a b c : Multiset ℕ} {Lb Lc : List ℕ}
    (ha : a = p ::ₘ q ::ₘ Multiset.replicate s 1)
    (hp4 : 4 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ))
    (hc_eq : c = v ::ₘ (Lc : Multiset ℕ))
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ y ∈ c, 0 < y)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hBC : Lb.length + Lc.length = p + q - 4)
    (hB_ge : s - 1 ≤ Lb.length) (hC_ge : s + 1 ≤ Lc.length)
    (hSB : Lb.sum + w + 2 = p + q + s) (hSC : Lc.sum + v = p + q + s)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_lo : ∀ x ∈ Lb, 1 ≤ x) (hLb_hi : ∀ x ∈ Lb, x ≤ w)
    (hLc_lo : ∀ y ∈ Lc, 2 ≤ y) (hLc_hi : ∀ y ∈ Lc, y ≤ v)
    (hkB : k < Lb.length) (hj1 : 1 ≤ q - 2 - k) (hjC : q - 2 - k ≤ Lc.length)
    (hU1 : minSum Lb (k + 1) + 2 ≤ q + s)
    (hU2 : q ≤ maxSum Lc (q - 2 - (k + 1)) + v - 1)
    (hL3_fail : maxSum Lb k + w < minSum Lc (q - 2 - k) + 1)
    (hU3_fail : maxSum Lc (q - 2 - (k + 1)) + v < minSum Lb (k + 1) + 3) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let j := q - 2 - k
  have hj_def : j = q - 2 - k := rfl
  change 1 ≤ j at hj1
  change j ≤ Lc.length at hjC
  change maxSum Lb k + w < minSum Lc j + 1 at hL3_fail
  have hj_pred : q - 2 - (k + 1) = j - 1 := by omega
  rw [hj_pred] at hU2 hU3_fail
  have hLb0_lo : 1 ≤ Lb[0]'(by omega) := hLb_lo _ (List.getElem_mem (by omega))
  by_cases hLb0_1 : Lb[0]'(by omega) = 1
  · exact absurd (h4_jump33_lb0_eq1 hp4 hs2 hw3 hv3 hwv7 hBC hC_ge hSB hSC hLb_sort hLc_sort
      hLb_hi hLc_hi hkB hj_def hj1 hjC hU1 hL3_fail hU3_fail hLb0_1) id
  · by_cases hLb0_2 : Lb[0]'(by omega) = 2
    · exact h4_jump33_lb0_eq2 ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos hbsum hcsum
        hBC hC_ge hSB hSC hLb_sort hLc_sort hLb_hi hLc_hi hkB hj_def hj1 hjC hU1 hU2 hL3_fail hU3_fail
        hLb0_2
    · exact h4_jump33_lb0_ge3 ha hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hbpos hcpos hbsum hcsum
        hBC hB_ge hC_ge hSB hSC hLb_sort hLc_sort hLb_hi hLc_lo hLc_hi hkB hj_def hj1 hjC
        hU1 hU2 hL3_fail hU3_fail (by omega)

/-- Oriented master theorem for `H4` (`1 ∈ b, 1 ∉ c, 2 ≤ b.count 1`). -/
private lemma h4_oriented {d : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (ha4 : 4 ≤ a.card) (hab : a.card ≤ b.card) (hac : a.card ≤ c.card)
    (heuler : a.card + b.card + c.card = d + 2)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) (h2na : 2 ∉ a) (h3na : 3 ∉ a)
    (hb3 : ∃ x ∈ b, 3 ≤ x) (hc3 : ∃ y ∈ c, 3 ≤ y)
    (hge4 : (∃ x ∈ b, 4 ≤ x) ∨ (∃ y ∈ c, 4 ≤ y))
    (h1b_cnt : 2 ≤ b.count 1) (h1nc : 1 ∉ c) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases shape_a_ge4 ha ha4 hr2 h2na h3na with ⟨p, q, s, hp4, hpq, hs2, ha_eq, hd, ha_card⟩
  have hb_ne : b ≠ 0 := by rcases hb3 with ⟨x, hx, _⟩; exact multiset_ne_zero_of_mem hx
  have hc_ne : c ≠ 0 := by rcases hc3 with ⟨y, hy, _⟩; exact multiset_ne_zero_of_mem hy
  rcases multiset_max_exists hb_ne with ⟨w, hw_mem, hw_max⟩
  rcases multiset_max_exists hc_ne with ⟨v, hv_mem, hv_max⟩
  have hw3 : 3 ≤ w := by rcases hb3 with ⟨x, hx, hx3⟩; exact le_trans hx3 (hw_max x hx)
  have hv3 : 3 ≤ v := by rcases hc3 with ⟨y, hy, hy3⟩; exact le_trans hy3 (hv_max y hy)
  have hwv7 : 7 ≤ w + v := by
    rcases hge4 with ⟨x, hx, hx4⟩ | ⟨y, hy, hy4⟩
    · have := hw_max x hx; omega
    · have := hv_max y hy; omega
  have hb_er1 : b = w ::ₘ b.erase w := (Multiset.cons_erase hw_mem).symm
  have h1_er_cnt : 2 ≤ (b.erase w).count 1 := by
    rw [Multiset.count_erase_of_ne (by omega : (1 : ℕ) ≠ w)]; exact h1b_cnt
  rcases multiset_sub_replicate_one h1_er_cnt with ⟨b_rem, hb_rem_eq⟩
  have hb_split : b = w ::ₘ 1 ::ₘ 1 ::ₘ b_rem := by
    rw [hb_er1, hb_rem_eq, show Multiset.replicate 2 1 = 1 ::ₘ {1} from rfl]
    simp only [Multiset.cons_add, Multiset.singleton_add]
  let c_rem := c.erase v
  have hc_split : c = v ::ₘ c_rem := (Multiset.cons_erase hv_mem).symm
  let Lb := b_rem.sort (· ≤ ·)
  let Lc := c_rem.sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = b_rem := Multiset.sort_eq b_rem (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = c_rem := Multiset.sort_eq c_rem (· ≤ ·)
  have hb_eq : b = w ::ₘ 1 ::ₘ 1 ::ₘ (Lb : Multiset ℕ) := by rw [hLb_coe]; exact hb_split
  have hc_eq : c = v ::ₘ (Lc : Multiset ℕ) := by rw [hLc_coe]; exact hc_split
  have hLb_sort : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort b_rem (· ≤ ·)
  have hLc_sort : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort c_rem (· ≤ ·)
  have hLb_lo : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by
    have hm : x ∈ b := by
      rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
        (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
    exact hb.1 x hm
  have hLb_hi : ∀ x ∈ Lb, x ≤ w := fun x hx => by
    have hm : x ∈ b := by
      rw [hb_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
        (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hx)))
    exact hw_max x hm
  have hLc_lo : ∀ y ∈ Lc, 2 ≤ y := fun y hy => by
    have hm : y ∈ c := by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)
    have hpos := hc.1 y hm
    have hne1 : y ≠ 1 := fun h => h1nc (h ▸ hm)
    omega
  have hLc_hi : ∀ y ∈ Lc, y ≤ v := fun y hy => by
    have hm : y ∈ c := by rw [hc_eq]; exact Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hy)
    exact hv_max y hm
  have hb_card : b.card = Lb.length + 3 := by
    have := congrArg Multiset.card hb_eq; simp at this; omega
  have hc_card : c.card = Lc.length + 1 := by
    have := congrArg Multiset.card hc_eq; simp at this; omega
  have hBC : Lb.length + Lc.length = p + q - 4 := by omega
  have hB_ge : s - 1 ≤ Lb.length := by omega
  have hC_ge : s + 1 ≤ Lc.length := by omega
  have hSB : Lb.sum + w + 2 = p + q + s := by
    have := congrArg Multiset.sum hb_eq; simp [hb.2] at this; omega
  have hSC : Lc.sum + v = p + q + s := by
    have := congrArg Multiset.sum hc_eq; simp [hc.2] at this; omega
  rcases h4_helly_dichotomy hp4 hpq hs2 hw3 hv3 hwv7 hBC hB_ge hC_ge hSB hSC
      hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi with
    ⟨k₀, hk0_lo, hk0_hi, hk0_v⟩ | ⟨k, hk_lo, hk_hi, hU1, hU2, hL3_f, hU3_f⟩
  · exact h4_resolve_valid ha_eq hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hb.1 hc.1 hb.2.1 hc.2.1
      hBC hB_ge hC_ge hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi hk0_lo hk0_hi hk0_v
  · exact h4_resolve_jump33 ha_eq hp4 hpq hs2 hd hw3 hv3 hwv7 hb_eq hc_eq hb.1 hc.1 hb.2.1 hc.2.1
      hBC hB_ge hC_ge hSB hSC hLb_sort hLc_sort hLb_lo hLb_hi hLc_lo hLc_hi
      (by omega) (by omega) (by omega) hU1 hU2 hL3_f hU3_f

private lemma h4_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro d _ a b c ha hb hc ha4 hab hbc heuler _ hr2 h2na h3na ⟨hb3, hc3, hge4⟩ hcase _ _ _ _
  rcases hcase with ⟨_, h1nc, h2b1, _⟩ | ⟨h1nb, _, h2c1, _⟩
  · exact h4_oriented ha hb hc ha4 hab (le_trans hab hbc) heuler hr2 h2na h3na hb3 hc3 hge4 h2b1 h1nc
  · apply realizable_swap_bc
    exact h4_oriented ha hc hb ha4 (le_trans hab hbc) hab (by omega) hr2 h2na h3na hc3 hb3
      (hge4.symm) h2c1 h1nb

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4.h4_main
