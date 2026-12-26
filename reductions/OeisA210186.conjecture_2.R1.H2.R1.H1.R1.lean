import OMAReductions.R_OeisA210186_conjecture_2_R1_H2_R1
import Mathlib.Data.ZMod.Basic

-- Reduction OeisA210186.conjecture_2.R1.H2.R1.H1.R1 of step OeisA210186.conjecture_2.R1.H2.R1.H1
-- Credit: @Falcury

/-
# Image sizes of primorials modulo primes

Instead of estimating divisors of long products one interval at a time,
count the distinct residues of the first n primorials and their squares.
Squaring merges opposite nonzero residues. A fiber of size m contributes
m-1 to the image deficit but m choose 2 to the collision count. We need
only one correction, supported on square fibers of size at least three.
All three estimates concern one-index sequences with no gap cutoff.
-/

namespace OMA.R_OeisA210186_conjecture_2_R1_H2_R1_H1_R1

open Finset Real

/-- Average image deficit of the squared primorial sequence is at most 1.95. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    20 * (∑ q ∈ C, (n - ((Icc 1 n).image fun i =>
      (Nat.kthPrimorial i : ZMod q)^2).card)) ≤ 39 * C.card

/-- The unsquared sequence loses at least 0.9 residues on average. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    18 * C.card ≤ 20 * (∑ q ∈ C, (n - ((Icc 1 n).image fun i =>
      (Nat.kthPrimorial i : ZMod q)).card))

/-- Control the excess pairs in the multiply occupied square fibers. -/
def H3 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
    20 * (∑ q ∈ C,
      let f := fun i => (Nat.kthPrimorial i : ZMod q)^2
      ∑ y ∈ (Icc 1 n).image f,
        (((Icc 1 n).filter fun i => f i = y).card - 1).choose 2) ≤ C.card

/-- A collision count is the image deficit plus a nonnegative remainder. -/
lemma count_fibers {α : Type*} [DecidableEq α] (s : Finset ℕ) (f : ℕ → α) :
    ((s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ f ij.1 = f ij.2).card =
      s.card - (s.image f).card +
        ∑ y ∈ s.image f, ((s.filter fun i => f i = y).card - 1).choose 2 := by
  let T := (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ f ij.1 = f ij.2
  have maps : (T : Set (ℕ × ℕ)).MapsTo (fun ij => f ij.1) (s.image f) := by
    intro ij hij
    exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hij).1).1
  have fiber (y : α) : (T.filter fun ij => f ij.1 = y).card =
      (s.filter fun i => f i = y).card.choose 2 := by
    let u := s.filter fun i => f i = y
    have e : (T.filter fun ij => f ij.1 = y) =
        (u ×ˢ u).filter fun ij => ij.1 < ij.2 := by
      ext ij
      simp only [u,T,mem_filter,mem_product]
      grind
    rw [e, card_product_filter_lt]
  have count := card_eq_sum_card_fiberwise maps
  simp only [fiber] at count
  have pos (y : α) (hy : y ∈ s.image f) :
      0 < (s.filter fun i => f i = y).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  have binom (m : ℕ) (hm : 0 < m) :
      m.choose 2 + 1 = m + (m-1).choose 2 := by
    cases m with
    | zero => omega
    | succ k =>
      rw [Nat.choose_succ_succ k 1,Nat.choose_one_right,Nat.succ_sub_one]
      change k + k.choose 2 + 1 = k.succ + k.choose 2
      omega
  have eq : T.card + (s.image f).card = s.card +
        ∑ y ∈ s.image f, ((s.filter fun i => f i = y).card - 1).choose 2 := by
    rw [count, card_eq_sum_ones (s.image f), card_eq_sum_card_image f s,
      ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y hy => binom _ (pos y hy)
  have le : (s.image f).card ≤ s.card := card_image_le
  change T.card = _
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0335e3a8de5475430e4d174b480326c73e9e1ef6/reductions/OeisA210186.conjecture_2.R1.H2.R1.lean#L50-L87
-- Credit: @Ethant35
private lemma small_log {x : ℝ} (hx : 3000 ≤ x) : log x ≤ x / 256 := by
  have h := log_le_sub_one_of_pos (x := x / 2^11) (by linarith)
  rw [log_div (by linarith) (by norm_num), log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

/-- All of the first n primes are strictly below the lower endpoint. -/
private lemma nth_small {n : ℕ} (hn : 3000 < n) (i : ℕ) (hi : i < n) :
    Nat.nth Nat.Prime i < n^2 / 4 := by
  have hn' : 3000 ≤ (n : ℝ) := by exact_mod_cast hn.le
  let x := (n : ℝ)^2 / 8
  have hx : 1 < x := by unfold x; nlinarith
  have hℓ := small_log hn'
  have hl : log (x+2) ≤ (n : ℝ)/128 := by
    calc
      log (x+2) ≤ log ((n : ℝ)^2) := log_le_log (by linarith) (by unfold x; nlinarith)
      _ ≤ _ := by rw [log_pow]; norm_num; linarith
  have hl' : log x ≤ (n : ℝ)/128 :=
    (log_le_log (by linarith) (show x ≤ x+2 by linarith)).trans hl
  have count : (n : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    apply le_trans _ (Chebyshev.pi_ge' hx)
    rw [le_div_iff₀ (log_pos hx)]
    have hlow : (x-1) * (1/2) ≤ (x-1) * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by linarith)
    have hup := mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg n)
    unfold x at *
    nlinarith
  have hcount : n ≤ Nat.primeCounting ⌊x⌋₊ := by exact_mod_cast count
  have hprime : Nat.nth Nat.Prime i < ⌊x⌋₊ + 1 :=
    Nat.nth_lt_of_lt_count (hi.trans_le hcount)
  have hfloor : 8 * ⌊x⌋₊ ≤ n^2 := by
    have he : 8 * (⌊x⌋₊ : ℝ) ≤ (n : ℝ)^2 := by
      have h := Nat.floor_le (show 0 ≤ x by linarith)
      unfold x at h
      linarith
    exact_mod_cast he
  have : 3000^2 ≤ n^2 := Nat.pow_le_pow_left hn.le 2
  omega

/-- Every counted interval joins two distinct residues with the same square.
Thus we can charge all same-residue pairs separately. -/
lemma charge {n q : ℕ} (hn : 3000 < n)
    (hq : q ∈ Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)) (h : ℕ) :
    let s := Icc 1 n
    let D := (s ×ˢ s).filter fun ij => ij.1 + h < ij.2
    let F := fun ij : ℕ × ℕ => 1 + ∏ k ∈ Ico ij.1 ij.2, Nat.nth Nat.Prime k
    let f := fun i => (Nat.kthPrimorial i : ZMod q)
    let g := fun i => f i ^ 2
    (D.filter fun ij => q ∣ F ij).card + (n - (s.image f).card) ≤
      n - (s.image g).card + ∑ y ∈ s.image g,
        ((s.filter fun i => g i = y).card - 1).choose 2 := by
  intro s D F f g
  obtain ⟨hq1,hq2⟩ := mem_sdiff.mp hq
  have hp := (Nat.mem_primesLE.mp hq1).2
  have hlarge : n^2/4 < q := lt_of_not_ge fun he =>
    hq2 (Nat.mem_primesLE.mpr ⟨he,hp⟩)
  let A := D.filter fun ij => q ∣ F ij
  let B := (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ f ij.1 = f ij.2
  let E := (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ g ij.1 = g ij.2
  have hit {ij : ℕ × ℕ} (ha : ij ∈ A) : ij ∈ E ∧ ij ∉ B := by
    obtain ⟨hd,hdiv⟩ := mem_filter.mp ha
    obtain ⟨hm,hgap⟩ := mem_filter.mp hd
    have hij : ij.1 < ij.2 := (Nat.le_add_right _ _).trans_lt hgap
    have hj := (mem_Icc.mp (mem_product.mp hm).2).2
    have hz : f ij.1 + f ij.2 = 0 := by
      unfold f
      rw [← Nat.cast_add,ZMod.natCast_eq_zero_iff]
      have he : Nat.kthPrimorial ij.1 + Nat.kthPrimorial ij.2 =
          Nat.kthPrimorial ij.1 * F ij := by
        unfold F
        rw [mul_add,mul_one]
        exact congrArg (Nat.kthPrimorial ij.1 + ·)
          (prod_range_mul_prod_Ico (Nat.nth Nat.Prime) hij.le).symm
      rw [he]
      exact dvd_mul_of_dvd_right hdiv _
    have hs : g ij.1 = g ij.2 := by
      unfold g
      rw [eq_neg_of_add_eq_zero_left hz, neg_sq]
    refine ⟨mem_filter.mpr ⟨hm,hij,hs⟩,fun hb => ?_⟩
    have he := (mem_filter.mp hb).2.2
    rw [← he, ← two_mul] at hz
    have htwo : q ∣ 2 * Nat.kthPrimorial ij.1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_ofNat]
      exact hz
    have hsmall : 3000^2 ≤ n^2 := Nat.pow_le_pow_left hn.le 2
    rcases hp.dvd_mul.mp htwo with hd2 | hdP
    · have := Nat.le_of_dvd (by decide : 0 < 2) hd2
      omega
    obtain ⟨k,hk,hkd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (Nat.nth Nat.Prime)).mp hdP
    have hle := Nat.le_of_dvd (Nat.prime_nth_prime k).pos hkd
    have hlt := nth_small hn k ((mem_range.mp hk).trans_le (hij.le.trans hj))
    omega
  have dis : Disjoint A B := disjoint_left.mpr fun _ ha => (hit ha).2
  have le : A.card + B.card ≤ E.card := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro ij hij
    rcases mem_union.mp hij with ha|hb
    · exact (hit ha).1
    obtain ⟨hm,hl,he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hm,hl,congrArg (fun z : ZMod q => z^2) he⟩
  have size : s.card = n := by simp [s]
  unfold B E at le
  rw [count_fibers s f, count_fibers s g, size] at le
  exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) le

theorem main : H1 → H2 → H3 → OMA.R_OeisA210186_conjecture_2_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n hn
  let C := Nat.primesLE (n^2) \ Nat.primesLE (n^2/4)
  let h := Nat.sqrt (C.card / (8*n))
  let D := (Icc 1 n ×ˢ Icc 1 n).filter (fun ij => ij.1 + h < ij.2)
  let F := fun ij : ℕ × ℕ => 1 + ∏ k ∈ Ico ij.1 ij.2, Nat.nth Nat.Prime k
  change 10 * (∑ ij ∈ D, (C.filter fun q => q ∣ F ij).card) ≤ 11 * C.card
  rw [OMA.R_OeisA210186_conjecture_2_R1_H2_R1.sum_card_filter_swap D C
    (fun ij q => q ∣ F ij)]
  have bound := sum_le_sum (s := C) fun q hq => charge hn hq h
  simp only [sum_add_distrib] at bound
  have a := h₁ n hn
  have b := h₂ n hn
  have c := h₃ n hn
  simp only [D, F, h, C] at a b c bound ⊢
  omega

end OMA.R_OeisA210186_conjecture_2_R1_H2_R1_H1_R1
