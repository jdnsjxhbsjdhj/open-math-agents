import OMAReductions.R_oeis_a374140_R1_H2_R1
import Mathlib

-- Reduction oeis-a374140.R1.H2.R1.H2.R1 of step oeis-a374140.R1.H2.R1.H2
-- Credit: @Genbox

/-
Expand the permanent around the all-ones matrix. For the linear and
quadratic contributions, it suffices to compare row sums and the sums
of squares of entries. Indeed, the loss from forbidding collisions in
a common row or column is bounded by the gain in the square of the
total mass, because each row has at most half the mass.

Each Toeplitz row is made of two prefixes and a fixed diagonal.
Every prefix sum of any increasing weight is minimized by the identity.
-/

namespace OMA.R_oeis_a374140_R1_H2_R1_H2_R1

open OMA.S_oeis_a374140 Finset


private lemma prefix_compare {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (r : ℕ) (hr : r ≤ n-1) (g : ℕ → ℕ) (hg : Monotone g) :
    ∑ d ∈ Finset.Icc 1 r, g d ≤ ∑ d ∈ Finset.Icc 1 r, g (t d) := by
  let S := Finset.Icc 1 r
  let T := S.image t
  have sub : (S : Set ℕ) ⊆ Set.Icc 1 (n-1) := by
    intro d hd
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hd
    exact ⟨hl, hu.trans hr⟩
  have inj := ht.injOn.mono sub
  have hc : (S \ T).card = (T \ S).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (Finset.card_image_of_injOn inj).symm
  rw [← Finset.sum_image inj]
  apply Finset.sum_sdiff_le_sum_sdiff.mp
  calc
    ∑ d ∈ S \ T, g d ≤ ∑ _d ∈ S \ T, g r :=
      Finset.sum_le_sum fun d hd => hg (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).2
    _ = ∑ _d ∈ T \ S, g r := by rw [Finset.sum_const, Finset.sum_const, hc]
    _ ≤ ∑ d ∈ T \ S, g d := by
      refine Finset.sum_le_sum fun d hd => hg ?_
      obtain ⟨htd, hsd⟩ := Finset.mem_sdiff.mp hd
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp htd
      exact le_of_not_ge fun h => hsd (Finset.mem_Icc.mpr ⟨(ht.mapsTo (sub ha)).1, h⟩)


private lemma row_split {n : ℕ} (i : Fin n) (w : ℕ → ℕ) (h0 : w 0 = 0) :
    ∑ j : Fin n, w (Nat.dist i.val j.val) =
      (∑ d ∈ Finset.Icc 1 i.val, w d) + ∑ d ∈ Finset.Icc 1 (n-1-i.val), w d := by
  have zero (r : ℕ) : ∑ d ∈ Finset.Icc 1 r, w d = ∑ d ∈ Finset.Icc 0 r, w d := by
    refine Finset.sum_subset (fun d hd => ?_) (fun d hd hn => ?_)
    · exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hd).2⟩
    · simp only [Finset.mem_Icc] at hd hn
      rwa [show d = 0 by omega]
  rw [zero (n-1-i.val), ← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin n => j.val < i.val)]
  congr 1
  · refine Finset.sum_bij (fun j _ => i.val - j.val) ?_ ?_ ?_ ?_
    · intro j hj
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Icc.mpr (by omega)
    · intro j hj k hk he
      simp only [Finset.mem_filter] at hj hk
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_Icc] at hd
      refine ⟨⟨i.val - d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      rw [Nat.dist_eq_sub_of_le_right (Nat.le_of_lt (Finset.mem_filter.mp hj).2)]
  · refine Finset.sum_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr (by omega)
    · intro j hj k hk he
      simp only [Finset.mem_filter] at hj hk
      exact Fin.ext (by omega)
    · intro d hd
      rw [Finset.mem_Icc] at hd
      refine ⟨⟨i.val + d, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> dsimp <;> omega
    · intro j hj
      rw [Nat.dist_eq_sub_of_le (Nat.le_of_not_gt (Finset.mem_filter.mp hj).2)]


private lemma pair_identity {n : ℕ} (W : Fin n → Fin n → ℕ) (hs : ∀ i j, W i j = W j i) :
    (∑ i, ∑ j, W i j)^2 + (∑ i, ∑ j, (W i j)^2) =
      2 * (∑ i, (∑ j, W i j)^2) +
      (∑ i, ∑ j, ∑ k, ∑ l, if i ≠ k ∧ j ≠ l then W i j * W k l else 0) := by
  have pair (i j : Fin n) :
      (∑ k, ∑ l, W i j * W k l) + W i j * W i j =
        (∑ l, W i j * W i l) + (∑ k, W i j * W k j) +
        (∑ k, ∑ l, if i ≠ k ∧ j ≠ l then W i j * W k l else 0) := by
    have parts (k l : Fin n) :
        W i j * W k l + (if j = l then (if i = k then W i j * W k l else 0) else 0) =
          (if i = k then W i j * W k l else 0) + (if j = l then W i j * W k l else 0) +
          (if i ≠ k ∧ j ≠ l then W i j * W k l else 0) := by
      by_cases a : i = k <;> by_cases b : j = l <;> simp [a, b]
    have row : (∑ k, ∑ l, if i = k then W i j * W k l else 0) =
        ∑ l, W i j * W i l := by
      rw [Finset.sum_comm]
      simp
    have h := congrArg (fun F : Fin n → Fin n → ℕ => ∑ k, ∑ l, F k l)
      (funext fun k => funext (parts k))
    simpa only [Finset.sum_add_distrib, row, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] using h
  have cols : (∑ i, ∑ j, ∑ k, W i j * W k j) = ∑ i, ∑ j, ∑ k, W i j * W i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [hs i j, hs k j]
  have h := congrArg (fun F : Fin n → Fin n → ℕ => ∑ i, ∑ j, F i j)
    (funext fun i => funext (pair i))
  rw [two_mul]
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  simpa only [Finset.sum_add_distrib, cols] using h

open Finset in
private lemma expand_low {n : ℕ} (w : Fin n → ℕ) :
    2 * (∏ i, (1 + w i)) = 2 + 2 * (∑ i, w i) +
      (∑ i, ∑ k, if i ≠ k then w i * w k else 0) +
      2 * (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun s => 2 < s.card),
        ∏ i ∈ s, w i) := by
  let U : Finset (Fin n) := univ
  let P := fun s : Finset (Fin n) => ∏ i ∈ s, w i
  have row (i : Fin n) : (∑ k, if i ≠ k then w i * w k else 0) =
      ∑ s ∈ U.powersetCard 2, if i ∈ s then P s else 0 := by
    rw [← sum_filter, ← sum_filter]
    refine sum_bij (fun k _ => {i, k}) ?_ ?_ ?_ ?_
    · intro k hk
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, by simp⟩
      exact card_pair_eq_two_iff.mpr (mem_filter.mp hk).2
    · intro k hk l _ he
      have hm : k ∈ ({i, l} : Finset (Fin n)) := he ▸ (by simp : k ∈ ({i, k} : Finset (Fin n)))
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_filter.mp hk).2.symm)
    · intro s hs
      obtain ⟨hs, hi⟩ := mem_filter.mp hs
      have hc : (s.erase i).card = 1 := by
        rw [card_erase_of_mem hi, (mem_powersetCard.mp hs).2]
      obtain ⟨k, hk⟩ := card_eq_one.mp hc
      have hki := (mem_erase.mp (show k ∈ s.erase i by simp [hk])).1
      refine ⟨k, mem_filter.mpr ⟨mem_univ _, hki.symm⟩, ?_⟩
      rw [← hk, insert_erase hi]
    · intro k hk
      have hi := (mem_filter.mp hk).2
      simp [P, prod_insert, hi]
  have pairs : (∑ i, ∑ k, if i ≠ k then w i * w k else 0) =
      2 * ∑ s ∈ U.powersetCard 2, P s := by
    simp_rw [row]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, Nat.nsmul_eq_mul,
      (mem_powersetCard.mp hs).2]
  have splitP (s : Finset (Fin n)) : P s =
      (if s.card = 0 then P s else 0) + (if s.card = 1 then P s else 0) +
      (if s.card = 2 then P s else 0) + (if 2 < s.card then P s else 0) := by
    split_ifs <;> omega
  have decomp := sum_congr (s₁ := U.powerset) rfl (fun s _ => splitP s)
  simp only [sum_add_distrib, ← sum_filter, ← powersetCard_eq_filter] at decomp
  rw [prod_one_add, pairs]
  change 2 * (∑ s ∈ U.powerset, P s) = _
  rw [decomp]
  simp [P, U, powersetCard_one, mul_add]


private lemma avg_one {n : ℕ} (W : Fin n → Fin n → ℕ) :
    n * (∑ σ : Equiv.Perm (Fin n), ∑ i, W i (σ i)) =
      Fintype.card (Equiv.Perm (Fin n)) * (∑ i, ∑ j, W i j) := by
  classical
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _j : Fin n, ∑ σ : Equiv.Perm (Fin n), W i (σ i) := by simp
    _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), W i (σ j) := by
      refine Finset.sum_congr rfl fun j _ =>
        Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun σ => ?_
      change W i (σ i) = W i (σ (Equiv.swap i j j))
      rw [Equiv.swap_apply_right]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j, W i (σ j) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ j, W i j :=
      Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ (W i)
    _ = _ := by simp

private lemma avg_two {n : ℕ} (W : Fin n → Fin n → ℕ) {i k : Fin n} (ne : i ≠ k) :
    n * (n-1) * (∑ σ : Equiv.Perm (Fin n), W i (σ i) * W k (σ k)) =
    Fintype.card (Equiv.Perm (Fin n)) * (∑ j, ∑ l, if j ≠ l then W i j * W k l else 0) := by
  let C (j l : Fin n) :=
    ∑ σ : Equiv.Perm (Fin n), if σ i = j ∧ σ k = l then (1 : ℕ) else 0
  have uniform (j l : Fin n) : C j l = if j ≠ l then C i k else 0 := by
    by_cases h : j ≠ l
    · rw [if_pos h]
      let s := Equiv.swap i j
      have hs : s i = j := Equiv.swap_apply_left _ _
      have hsk : j ≠ s k := hs ▸ s.injective.ne ne
      let τ := s.trans (Equiv.swap (s k) l)
      have hi : τ i = j := by
        change Equiv.swap (s k) l (s i) = j
        rw [hs, Equiv.swap_apply_of_ne_of_ne hsk h]
      have hk : τ k = l := Equiv.swap_apply_left _ _
      unfold C
      rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
      change (∑ σ : Equiv.Perm (Fin n),
        if τ (σ i) = j ∧ τ (σ k) = l then (1 : ℕ) else 0) = _
      simp_rw [← hi, ← hk, τ.injective.eq_iff]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun σ _ => if_neg ?_
      rintro ⟨hi, hk⟩
      exact ne (σ.injective (hi.trans ((not_ne_iff.mp h).trans hk.symm)))
  have total (u : Fin n → Fin n → ℕ) :
      (∑ σ : Equiv.Perm (Fin n), u (σ i) (σ k)) =
        C i k * (∑ j, ∑ l, if j ≠ l then u j l else 0) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j, ∑ l,
            if σ i = j ∧ σ k = l then u j l else 0 := by
        simp [ite_and, Finset.sum_ite_irrel]
      _ = ∑ j, ∑ l, C j l * u j l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [C, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = _ := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        rw [uniform]
        split <;> simp
  have count := total (fun _ _ => 1)
  have size : (∑ j : Fin n, ∑ l : Fin n, if j ≠ l then (1 : ℕ) else 0) = n * (n-1) := by
    simp only [← Finset.sum_filter, Finset.filter_ne]
    simp [Finset.card_erase_of_mem]
  rw [size] at count
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at count
  rw [total (fun j l => W i j * W k l), count]
  ac_rfl


private lemma double_row {n : ℕ} (W : Fin n → Fin n → ℕ)
    (hs : ∀ i j, W i j = W j i) (hd : ∀ i, W i i = 0) (i : Fin n) :
    2 * (∑ j, W i j) ≤ ∑ j, ∑ k, W j k := by
  have bound : ∑ j ∈ univ.erase i, W i j ≤ ∑ j ∈ univ.erase i, ∑ k, W j k := by
    refine sum_le_sum fun j _ => ?_
    rw [hs i j]
    exact single_le_sum (f := W j) (by intros; omega) (mem_univ i)
  have row := sum_erase_add (f := W i) univ (mem_univ i)
  rw [hd, add_zero] at row
  rw [row] at bound
  rw [← sum_erase_add (f := fun j => ∑ k, W j k) univ (mem_univ i)]
  omega

private lemma collision {n : ℕ} (a b : Fin n → ℕ)
    (ab : ∀ i, a i ≤ b i) (ha : ∀ i, 2*a i ≤ ∑ j, a j)
    (hb : ∀ i, 2*b i ≤ ∑ j, b j) :
    (∑ j, a j)^2 + 2*(∑ i, b i ^ 2) ≤ (∑ j, b j)^2 + 2*(∑ i, a i ^ 2) := by
  let C := (∑ j, a j) + (∑ j, b j)
  have each (i) : C * a i + 2 * b i ^ 2 ≤ C * b i + 2 * a i ^ 2 := by
    have mul : 2*(a i + b i) * (b i - a i) ≤ C * (b i - a i) :=
      Nat.mul_le_mul_right _ (by have := ha i; have := hb i; unfold C; omega)
    have h := Nat.sub_add_cancel (ab i)
    nlinarith only [mul, congrArg (fun z => 2 * (a i + b i) * z) h, congrArg (C * ·) h]
  have s := sum_le_sum (s := univ) (fun i _ => each i)
  simp only [sum_add_distrib, ← mul_sum] at s
  unfold C at s
  linarith

private lemma row_weight {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)))
    (g : ℕ → ℕ) (hg : Monotone g) (zero : g 1 = 0) (i : Fin n) :
    ∑ j, g (toep n id i j) ≤ ∑ j, g (toep n t i j) := by
  have splitRow (v : ℕ → ℕ) :
      ∑ j, g (toep n v i j) =
        (∑ d ∈ Icc 1 i.val, g (v d)) + ∑ d ∈ Icc 1 (n-1-i.val), g (v d) := by
    let w := fun d => if d = 0 then 0 else g (v d)
    have strip (r : ℕ) : ∑ d ∈ Icc 1 r, w d = ∑ d ∈ Icc 1 r, g (v d) := by
      exact sum_congr rfl fun d hd => if_neg (by have := (mem_Icc.mp hd).1; omega)
    rw [← strip, ← strip, ← row_split i w (by simp [w])]
    apply sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j; simp [w, toep, zero]
    · have d : Nat.dist i.val j.val ≠ 0 := by
        intro he
        unfold Nat.dist at he
        exact h (Fin.ext (by omega))
      simp [w, toep, h, d]
  rw [splitRow, splitRow]
  exact Nat.add_le_add (prefix_compare t ht i.val (by omega) g hg)
    (prefix_compare t ht _ (by omega) g hg)

theorem low_rooks {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    let W := fun (v : ℕ → ℕ) (i j : Fin n) => toep n v i j - 1
    let pairs := fun (v : ℕ → ℕ) =>
      ∑ i, ∑ j, ∑ k, ∑ l, if i ≠ k ∧ j ≠ l then W v i j * W v k l else 0
    (∑ i, ∑ j, W id i j) ≤ (∑ i, ∑ j, W t i j) ∧ pairs id ≤ pairs t := by
  intro W pairs
  have sym (v : ℕ → ℕ) (i j : Fin n) : W v i j = W v j i := by
    simp [W, toep, Nat.dist_comm i.val j.val, eq_comm]
  have diag (v : ℕ → ℕ) (i : Fin n) : W v i i = 0 := by simp [W,toep]
  have ab := row_weight t ht (fun x => x-1) (by intro a b h; exact Nat.sub_le_sub_right h 1) rfl
  have sq : (∑ i, ∑ j, (W id i j)^2) ≤ (∑ i, ∑ j, (W t i j)^2) := by
    apply sum_le_sum
    intro i _
    exact row_weight t ht (fun x => (x-1)^2) (by intro a b h; exact Nat.pow_le_pow_left (Nat.sub_le_sub_right h 1) 2) rfl i
  refine ⟨sum_le_sum (fun i _ => ab i), ?_⟩
  have c := collision (fun i => ∑ j, W id i j) (fun i => ∑ j, W t i j) ab
    (double_row _ (sym id) (diag id)) (double_row _ (sym t) (diag t))
  have p := pair_identity _ (sym id)
  have q := pair_identity _ (sym t)
  unfold pairs
  omega
private lemma total_two {n : ℕ} (W : Fin n → Fin n → ℕ) :
    n * (n-1) * (∑ σ : Equiv.Perm (Fin n), ∑ i, ∑ k,
      if i ≠ k then W i (σ i) * W k (σ k) else 0) =
    Fintype.card (Equiv.Perm (Fin n)) *
      (∑ i, ∑ j, ∑ k, ∑ l, if i ≠ k ∧ j ≠ l then W i j * W k l else 0) := by
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin n)))
    (f := fun j k => ∑ l, if i ≠ k ∧ j ≠ l then W i j * W k l else 0), mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases ne : i ≠ k
  · simpa [ne] using avg_two W ne
  · simp [ne]

private lemma offdiag_pos {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) (i j : Fin n) :
    0 < toep n t i j := by
  by_cases h : i = j
  · subst j; simp [toep]
  · have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    have mem : Nat.dist i.val j.val ∈ Set.Icc 1 (n-1) := by
      rw [Set.mem_Icc]
      unfold Nat.dist
      constructor <;> omega
    simp only [toep, Matrix.of_apply, if_neg h]
    exact (ht.mapsTo mem).1

private lemma expansion {n : ℕ} (t : ℕ → ℕ)
    (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    let W := fun (i j : Fin n) => toep n t i j - 1
    let tail := fun (P : ℕ → Bool) =>
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => P s.card), ∏ i ∈ s, W i (σ i)
    2 * (toep n t).permanent =
      (∑ _σ : Equiv.Perm (Fin n), (2 : ℕ)) +
      2 * (∑ σ : Equiv.Perm (Fin n), ∑ i, W i (σ i)) +
      (∑ σ : Equiv.Perm (Fin n), ∑ i, ∑ k, if i ≠ k then W i (σ i) * W k (σ k) else 0) +
      2 * (tail (fun k => decide (k = 3)) + tail (fun k => decide (3 < k))) := by
  intro W tail
  unfold Matrix.permanent tail
  rw [← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have eq (i : Fin n) : toep n t (σ i) i = 1 + W i (σ i) := by
    have sym : toep n t (σ i) i = toep n t i (σ i) := by
      simp [toep, Nat.dist_comm (σ i).val i.val, eq_comm]
    unfold W
    have := offdiag_pos t ht i (σ i)
    omega
  simp_rw [eq]
  rw [expand_low (fun i => W i (σ i))]
  have cut : ((univ : Finset (Fin n)).powerset.filter (fun s => 2 < s.card)) =
      ((univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3)) ∪
      ((univ : Finset (Fin n)).powerset.filter (fun s => 3 < s.card)) := by
    ext s
    simp only [mem_union,mem_filter,mem_powerset,subset_univ,true_and]
    omega
  have dj : Disjoint ((univ : Finset (Fin n)).powerset.filter (fun s => s.card = 3))
      ((univ : Finset (Fin n)).powerset.filter (fun s => 3 < s.card)) := by
    apply disjoint_left.mpr
    intro s h g
    have := (mem_filter.mp h).2
    have := (mem_filter.mp g).2
    omega
  simp only [decide_eq_true_eq]
  rw [cut, sum_union dj]

/-- Exactly three selected off-baseline factors. -/
def H1 : Prop := ∀ n : ℕ, 305 < n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    let mass := fun v : ℕ → ℕ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => s.card = 3), ∏ i ∈ s, (toep n v i (σ i) - 1)
    mass id ≤ mass t

/-- Total of the terms with at least four selected factors. -/
def H2 : Prop := ∀ n : ℕ, 305 < n → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1)) →
    let mass := fun v : ℕ → ℕ =>
      ∑ σ : Equiv.Perm (Fin n), ∑ s ∈ (univ : Finset (Fin n)).powerset.filter
        (fun s => 3 < s.card), ∏ i ∈ s, (toep n v i (σ i) - 1)
    mass id ≤ mass t

theorem main : H1 → H2 → OMA.R_oeis_a374140_R1_H2_R1.H2 := by
  intro three more n hn t ht
  let W := fun (v : ℕ → ℕ) (i j : Fin n) => toep n v i j - 1
  obtain ⟨single,pair⟩ := low_rooks t ht
  have one : (∑ σ : Equiv.Perm (Fin n), ∑ i, W id i (σ i)) ≤
      ∑ σ : Equiv.Perm (Fin n), ∑ i, W t i (σ i) := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    rw [avg_one, avg_one]
    exact Nat.mul_le_mul_left _ single
  have two : (∑ σ : Equiv.Perm (Fin n), ∑ i, ∑ k,
        if i ≠ k then W id i (σ i) * W id k (σ k) else 0) ≤
      ∑ σ : Equiv.Perm (Fin n), ∑ i, ∑ k,
        if i ≠ k then W t i (σ i) * W t k (σ k) else 0 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < n) (by omega : 0 < n-1))
    rw [total_two, total_two]
    exact Nat.mul_le_mul_left _ pair
  unfold a
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [expansion id (Set.bijOn_id _), expansion t ht]
  simp only [decide_eq_true_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl _)
    (Nat.mul_le_mul_left _ one)) two)
    (Nat.mul_le_mul_left _ (Nat.add_le_add (three n hn t ht) (more n hn t ht)))

end OMA.R_oeis_a374140_R1_H2_R1_H2_R1
