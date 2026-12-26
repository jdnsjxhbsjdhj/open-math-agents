import OMAStatements.S_oeis_a374067
import Mathlib

-- Reduction oeis-a374067.R2 of A374067
-- Credit: @Genbox

/-
Put J for the all-ones matrix. Expand the permanent of J + W by
the number of W factors. Moving the prime ranks has a cost already
in degrees one and two. Write D for the sum of squared rank displacements.
The linear mass increases by at least D, and the ordered nonattacking
pair mass increases by at least 3D. Thus the higher terms can absorb a
deficit, explicitly quantified in H2.

Uses the weighted pair argument from my A374140 submission (PR 370559).
The desk's degree-three comparison motivates isolating H1.
-/

namespace OMA.R_oeis_a374067_R2

open OMA.S_oeis_a374067 Finset


private lemma rank_prefix {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : Fin n → ℕ)
    (hg : Monotone g) (r : ℕ) :
    (∑ i : Fin n, if i.val < r then g i else 0) ≤
      ∑ i : Fin n, if i.val < r then g (σ i) else 0 := by
  by_cases hr : r < n
  · let t : Fin n := ⟨r, hr⟩
    let loss := fun i => g t - g i
    have cmp (i : Fin n) : (if i.val < r then g i else 0) + loss i ≤
        (if i.val < r then g (σ i) else 0) + loss (σ i) := by
      unfold loss
      by_cases hi : i.val < r
      · rw [if_pos hi, if_pos hi]
        have := hg (show i ≤ t from Nat.le_of_lt hi)
        omega
      · rw [if_neg hi, if_neg hi]
        have := hg (show t ≤ i from Nat.le_of_not_gt hi)
        omega
    have s := Finset.sum_le_sum (s := Finset.univ) (fun i _ => cmp i)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ loss] at s
    exact Nat.le_of_add_le_add_right s
  · have all (i : Fin n) : i.val < r := by omega
    simp only [if_pos (all _), Equiv.sum_comp σ g, le_refl]

open Finset in
private lemma prefix_total {n : ℕ} (w : Fin n → ℕ) :
    (∑ i : Fin (n+1), ((∑ d : Fin n, if d.val < i.val then w d else 0) +
      ∑ d : Fin n, if d.val < n-i.val then w d else 0)) =
      2 * (∑ d : Fin n, (n-d.val) * w d) := by
  simp_rw [← sum_add_distrib]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  have hi : univ.filter (fun i : Fin (n+1) => d.val < i.val) = Ioi d.castSucc := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Ioi]
    rfl
  have lo : univ.filter (fun i : Fin (n+1) => d.val < n - i.val) =
      Iio (⟨n - d.val, by omega⟩ : Fin (n+1)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
    omega
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, hi, lo, sum_const, sum_const,
    Fin.card_Ioi, Fin.card_Iio, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, two_mul]
  rfl


private lemma rank_square {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    2 * (∑ i : Fin n, (n-i.val) * i.val) +
      (∑ i : Fin n, (Nat.dist i.val (σ i).val)^2) =
    2 * (∑ i : Fin n, (n-i.val) * (σ i).val) := by
  have point (i j : ℕ) (hi : i ≤ n) :
      2 * ((n-i) * i) + (Nat.dist i j)^2 + (2 * n * j + i^2) =
      2 * ((n-i) * j) + (2 * n * i + j^2) := by
    rcases le_total i j with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      zify [hi, h]
      ring
    · rw [Nat.dist_eq_sub_of_le_right h]
      zify [hi, h]
      ring
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun (i : Fin n) _ => point i.val (σ i).val i.isLt.le)
  simp only [Finset.sum_add_distrib] at hs
  rw [Equiv.sum_comp σ (fun i => 2 * n * i.val), Equiv.sum_comp σ (fun i => i.val ^ 2)] at hs
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Nat.add_right_cancel hs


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


private lemma rank_row {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : ℕ → ℕ) (hg : g 1 = 0)
    (i : Fin (n+1)) :
    (∑ j, g (toeplitz n σ i j)) =
      (∑ d : Fin n, if d.val < i.val then g (Nat.nth Nat.Prime (σ d).val) else 0) +
      ∑ d : Fin n, if d.val < n-i.val then g (Nat.nth Nat.Prime (σ d).val) else 0 := by
  have off (d : Fin n) (j : Fin (n+1)) (h : i ≠ j)
      (hd : Int.natAbs ((i : ℤ) - (j : ℤ)) = d.val + 1) :
      g (Nat.nth Nat.Prime (σ d).val) = g (toeplitz n σ i j) := by
    simp [toeplitz, h, hd, d.isLt]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin (n+1) => j.val < i.val),
    ← Finset.sum_filter, ← Finset.sum_filter]
  symm
  congr 1
  · refine Finset.sum_bij (fun d _ => (⟨i.val - d.val - 1, by omega⟩ : Fin (n+1))) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      omega
    · intro d hd e he eq
      simp only [Finset.mem_filter] at hd he
      have de := congrArg Fin.val eq
      dsimp at de
      exact Fin.ext (by omega)
    · intro j hj
      have := (Finset.mem_filter.mp hj).2
      refine ⟨⟨i.val - j.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Fin.ext ?_⟩ <;> dsimp <;> omega
    · intro d hd
      have := (Finset.mem_filter.mp hd).2
      apply off <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  · trans ∑ j ∈ Finset.univ.filter (fun j : Fin (n+1) => i.val < j.val), g (toeplitz n σ i j)
    · refine Finset.sum_bij (fun d hd => (⟨i.val + d.val + 1, by
        have := (Finset.mem_filter.mp hd).2
        omega⟩ : Fin (n+1))) ?_ ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
      · intro d hd e he eq
        have de := congrArg Fin.val eq
        dsimp at de
        exact Fin.ext (by omega)
      · intro j hj
        have := (Finset.mem_filter.mp hj).2
        refine ⟨⟨j.val - i.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          Fin.ext ?_⟩ <;> dsimp <;> omega
      · intro d hd
        apply off <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    · refine Finset.sum_subset (fun j hj => ?_) (fun j hj hn => ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr
          (Finset.mem_filter.mp hj).2.le⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hn
        rw [show j = i from Fin.ext (by omega)]
        simp [toeplitz, hg]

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

private lemma rank_spread {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : ℕ → ℕ)
    (diag : g 1 = 0) (b : ℕ)
    (rise : ∀ i j : ℕ, i ≤ j →
      g (Nat.nth Nat.Prime i) + b*j ≤ g (Nat.nth Nat.Prime j) + b*i) :
    (∑ i, ∑ j, g (toeplitz n (Equiv.refl _) i j)) +
      b * (∑ d : Fin n, (Nat.dist d.val (σ d).val)^2) ≤
    ∑ i, ∑ j, g (toeplitz n σ i j) := by
  let p := fun d : Fin n => g (Nat.nth Nat.Prime d.val)
  let v := fun d : Fin n => p d - b*d.val
  have large (d : Fin n) : b*d.val ≤ p d := by
    have := rise 0 d.val (Nat.zero_le _)
    unfold p
    rw [mul_zero] at this
    omega
  have mono : Monotone v := by
    intro i j h
    have x := rise _ _ (show i.val ≤ j.val from h)
    have l := large i
    have r := large j
    unfold v p at *
    omega
  have better : 2 * (∑ d : Fin n, (n-d.val) * v d) ≤
      2 * (∑ d : Fin n, (n-d.val) * v (σ d)) := by
    rw [← prefix_total v, ← prefix_total (fun d => v (σ d))]
    exact sum_le_sum (fun i _ => Nat.add_le_add (rank_prefix σ v mono i.val)
      (rank_prefix σ v mono (n-i.val)))
  have total (τ : Equiv.Perm (Fin n)) :
      (∑ i, ∑ j, g (toeplitz n τ i j)) =
        2 * (∑ d : Fin n, (n-d.val) * v (τ d)) +
        b * (2 * (∑ d : Fin n, (n-d.val) * (τ d).val)) := by
    simp_rw [rank_row τ g diag]
    rw [prefix_total (fun d => p (τ d))]
    simp only [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    have eq : p (τ d) = v (τ d) + b * (τ d).val := (Nat.sub_add_cancel (large _)).symm
    rw [eq]
    ring
  rw [total, total, add_assoc, ← Nat.left_distrib]
  simp only [Equiv.refl_apply]
  rw [rank_square σ]
  exact Nat.add_le_add_right better _

private lemma prime_gap (i j : ℕ) (h : i ≤ j) :
    Nat.nth Nat.Prime i + j ≤ Nat.nth Nat.Prime j + i := by
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).add_le_nat (j-i) i
  rw [Nat.sub_add_cancel h] at this
  change j-i + Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime j at this
  omega

private lemma prime_sym {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin (n+1)) :
    toeplitz n σ i j = toeplitz n σ j i := by
  by_cases h : i = j
  · subst i; rfl
  · have eq : Int.natAbs ((i : ℤ) - j) = Int.natAbs ((j : ℤ) - i) := by omega
    simp only [toeplitz, if_neg h, if_neg (Ne.symm h), eq]

private lemma prime_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin (n+1)) :
    0 < toeplitz n σ i j := by
  by_cases h : i = j
  · subst j; simp [toeplitz]
  · have lt : Int.natAbs ((i : ℤ) - j) - 1 < n := by
      have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
      omega
    simp only [toeplitz, if_neg h, dif_pos lt]
    exact (Nat.prime_nth_prime _).pos

theorem displacement {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let W := fun (τ : Equiv.Perm (Fin n)) (i j : Fin (n+1)) => toeplitz n τ i j - 1
    let D := ∑ d : Fin n, (Nat.dist d.val (σ d).val)^2
    let P := fun τ => ∑ i, ∑ j, ∑ k, ∑ l, if i ≠ k ∧ j ≠ l then
      W τ i j * W τ k l else 0
    (∑ i, ∑ j, W (Equiv.refl _) i j) + D ≤ (∑ i, ∑ j, W σ i j) ∧
      P (Equiv.refl _) + 3*D ≤ P σ := by
  intro W D P
  have rise₁ (i j : ℕ) (h : i ≤ j) :
      Nat.nth Nat.Prime i - 1 + 1*j ≤ Nat.nth Nat.Prime j - 1 + 1*i := by
    have := prime_gap i j h
    have := Nat.add_two_le_nth_prime i
    omega
  have rise₂ (i j : ℕ) (h : i ≤ j) :
      (Nat.nth Nat.Prime i - 1)^2 + 3*j ≤ (Nat.nth Nat.Prime j - 1)^2 + 3*i := by
    rcases h.eq_or_lt with rfl | lt
    · exact le_rfl
    have gap := rise₁ i j h
    have lo := Nat.add_two_le_nth_prime i
    have add : 3 ≤ (Nat.nth Nat.Prime i - 1) + (Nat.nth Nat.Prime j - 1) := by omega
    have sub : j-i ≤ (Nat.nth Nat.Prime j - 1) - (Nat.nth Nat.Prime i - 1) := by omega
    have mult := Nat.mul_le_mul add sub
    zify [h, show Nat.nth Nat.Prime i - 1 ≤ Nat.nth Nat.Prime j - 1 by omega,
      show 1 ≤ Nat.nth Nat.Prime i by omega, show 1 ≤ Nat.nth Nat.Prime j by omega] at mult ⊢
    linarith
  have linear := rank_spread σ (fun x => x-1) rfl 1 rise₁
  rw [one_mul] at linear
  refine ⟨linear, ?_⟩
  have sq : (∑ i, ∑ j, (W (Equiv.refl _) i j)^2) + 3*D ≤ (∑ i, ∑ j, (W σ i j)^2) :=
    rank_spread σ (fun x => (x-1)^2) rfl 3 rise₂
  have ab (i : Fin (n+1)) : (∑ j, W (Equiv.refl _) i j) ≤ ∑ j, W σ i j := by
    let g := fun d : Fin n => Nat.nth Nat.Prime d.val - 1
    have mono : Monotone g := by
      intro d e h
      exact Nat.sub_le_sub_right ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h) _
    unfold W
    rw [rank_row _ (fun x => x-1) rfl, rank_row _ (fun x => x-1) rfl]
    exact Nat.add_le_add (rank_prefix σ g mono i.val) (rank_prefix σ g mono (n-i.val))
  have sym (τ : Equiv.Perm (Fin n)) (i j : Fin (n+1)) : W τ i j = W τ j i := by
    unfold W
    rw [prime_sym]
  have diag (τ : Equiv.Perm (Fin n)) (i : Fin (n+1)) : W τ i i = 0 := by
    simp [W, toeplitz]
  have c := collision _ _ ab (double_row _ (sym _) (diag _)) (double_row _ (sym _) (diag _))
  have p := pair_identity _ (sym (Equiv.refl _))
  have q := pair_identity _ (sym σ)
  unfold P
  omega

private lemma expansion {n : ℕ} (t : Equiv.Perm (Fin n)) :
    let W := fun (i j : Fin (n+1)) => toeplitz n t i j - 1
    let tail := fun (P : ℕ → Bool) =>
      ∑ σ : Equiv.Perm (Fin (n+1)), ∑ s ∈ (univ : Finset (Fin (n+1))).powerset.filter
        (fun s => P s.card), ∏ i ∈ s, W i (σ i)
    2 * (toeplitz n t).permanent =
      (∑ _σ : Equiv.Perm (Fin (n+1)), (2 : ℕ)) +
      2 * (∑ σ : Equiv.Perm (Fin (n+1)), ∑ i, W i (σ i)) +
      (∑ σ : Equiv.Perm (Fin (n+1)), ∑ i, ∑ k, if i ≠ k then W i (σ i) * W k (σ k) else 0) +
      2 * (tail (fun k => decide (k = 3)) + tail (fun k => decide (3 < k))) := by
  intro W tail
  unfold Matrix.permanent tail
  rw [← sum_add_distrib, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  have eq (i : Fin (n+1)) : toeplitz n t (σ i) i = 1 + W i (σ i) := by
    have sym : toeplitz n t (σ i) i = toeplitz n t i (σ i) := prime_sym t _ _
    unfold W
    have := prime_pos t i (σ i)
    omega
  simp_rw [eq]
  rw [expand_low (fun i => W i (σ i))]
  have cut : ((univ : Finset (Fin (n+1))).powerset.filter (fun s => 2 < s.card)) =
      ((univ : Finset (Fin (n+1))).powerset.filter (fun s => s.card = 3)) ∪
      ((univ : Finset (Fin (n+1))).powerset.filter (fun s => 3 < s.card)) := by
    ext s
    simp only [mem_union,mem_filter,mem_powerset,subset_univ,true_and]
    omega
  have dj : Disjoint ((univ : Finset (Fin (n+1))).powerset.filter (fun s => s.card = 3))
      ((univ : Finset (Fin (n+1))).powerset.filter (fun s => 3 < s.card)) := by
    apply disjoint_left.mpr
    intro s h g
    have := (mem_filter.mp h).2
    have := (mem_filter.mp g).2
    omega
  simp only [decide_eq_true_eq]
  rw [cut, sum_union dj]

theorem low_gain {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    let W := fun (τ : Equiv.Perm (Fin n)) (i j : Fin (n+1)) => toeplitz n τ i j - 1
    let D := ∑ d : Fin n, (Nat.dist d.val (σ d).val)^2
    let L := fun τ => ∑ ρ : Equiv.Perm (Fin (n+1)), ∑ i, W τ i (ρ i)
    let P := fun τ => ∑ ρ : Equiv.Perm (Fin (n+1)), ∑ i, ∑ k,
      if i ≠ k then W τ i (ρ i) * W τ k (ρ k) else 0
    (n+1)*n * (2 * L (Equiv.refl _) + P (Equiv.refl _)) +
      Fintype.card (Equiv.Perm (Fin (n+1))) * (2*n+3) * D ≤
      (n+1)*n * (2 * L σ + P σ) := by
  intro W D L P
  let F := Fintype.card (Equiv.Perm (Fin (n+1)))
  obtain ⟨single,pair⟩ := displacement σ
  have one : (n+1) * L (Equiv.refl _) + F*D ≤ (n+1) * L σ := by
    unfold L F
    rw [avg_one,avg_one,← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ single
  have two : (n+1)*n * P (Equiv.refl _) + F*(3*D) ≤ (n+1)*n * P σ := by
    unfold P F
    rw [show (n+1)*n = (n+1)*((n+1)-1) by simp, total_two, total_two, ← Nat.left_distrib]
    exact Nat.mul_le_mul_left _ pair
  have x := Nat.mul_le_mul_left (2*n) one
  unfold F at x two
  linarith only [x,two]

/-- The cubic comparison, isolated from the higher orders. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
    let cubic := fun τ : Equiv.Perm (Fin n) =>
      ∑ ρ : Equiv.Perm (Fin (n+1)), ∑ s ∈ (univ : Finset (Fin (n+1))).powerset.filter
        (fun s => s.card = 3), ∏ i ∈ s, (toeplitz n τ i (ρ i) - 1)
    cubic (Equiv.refl _) ≤ cubic σ

/-- Only bound the total deficit in degrees at least four. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ∀ σ : Equiv.Perm (Fin n),
    let D := ∑ d : Fin n, (Nat.dist d.val (σ d).val)^2
    let tail := fun τ : Equiv.Perm (Fin n) =>
      ∑ ρ : Equiv.Perm (Fin (n+1)), ∑ s ∈ (univ : Finset (Fin (n+1))).powerset.filter
        (fun s => 3 < s.card), ∏ i ∈ s, (toeplitz n τ i (ρ i) - 1)
    (n+1)*n*(2 * tail (Equiv.refl _)) ≤ (n+1)*n*(2 * tail σ) +
      Fintype.card (Equiv.Perm (Fin (n+1))) * (2*n+3) * D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374067.main := by
  intro three more n σ
  by_cases hn : n = 0
  · subst n
    have h : σ = Equiv.refl _ := Subsingleton.elim _ _
    rw [h]
  have pos : 0 < n := by omega
  have a := three n pos σ
  have b := more n pos σ
  have c := low_gain σ
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (n+1)*n by positivity)
  rw [expansion, expansion]
  simp only [decide_eq_true_eq]
  have d := Nat.mul_le_mul_left ((n+1)*n*2) a
  simp only at b c d
  linarith only [b,c,d]

end OMA.R_oeis_a374067_R2
