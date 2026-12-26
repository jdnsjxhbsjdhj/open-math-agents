import OMAReductions.R_mo_506044_R4_H1_R1_H1_R1
import Mathlib

/-!
# The sharp single-edge threshold for k = 3

Brendan McKay, MathOverflow 506044
https://mathoverflow.net/questions/506044/inequality-involving-powers-of-sums-over-2-subsets

The threshold 13 was suggested in PR #226137. We thank @Falcury for
the previous triple bound starting at 15 in PR #300916. Below is a
direct calculation in ordered indices. The strengthened argument
keeps the squares for the rows outside a given edge and uses a
four-point sum of the elementary symmetric quadratic on its faces.
Its cross term cancels the three-point square's cross term.
The remaining pair marginal is controlled by another square and
Cauchy on the possible third vertices. This works for all v ≥ 13.
-/
open Finset

noncomputable section
namespace MOthree
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def s2 (F : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if i ≠ j then F i j else 0

lemma s2_congr {F G : Fin n → Fin n → ℝ}
    (h : ∀ i j, i ≠ j → F i j = G i j) : s2 F = s2 G := by
  unfold s2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split
  · exact h _ _ (by assumption)
  · rfl

lemma s2_nonneg {F : Fin n → Fin n → ℝ}
    (h : ∀ i j, i ≠ j → 0 ≤ F i j) : 0 ≤ s2 F := by
  unfold s2
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split
  · exact h _ _ (by assumption)
  · exact le_rfl

lemma s2_add (F G : Fin n → Fin n → ℝ) :
    s2 (fun i j => F i j + G i j) = s2 F + s2 G := by
  unfold s2
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma s2_sub (F G : Fin n → Fin n → ℝ) :
    s2 (fun i j => F i j - G i j) = s2 F - s2 G := by
  unfold s2
  simp only [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma s2_mul (c : ℝ) (F : Fin n → Fin n → ℝ) :
    s2 (fun i j => c * F i j) = c * s2 F := by
  unfold s2
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

lemma s2_swap0 (F : Fin n → Fin n → ℝ) :
    s2 (fun i j => F j i) = s2 F := by
  unfold s2
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [ne_comm]

def s3 (F : Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0

lemma s3_congr {F G : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → F i j k = G i j k) : s3 F = s3 G := by
  unfold s3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split
  · exact h _ _ _ (by assumption)
  · rfl

lemma s3_nonneg {F : Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k → 0 ≤ F i j k) : 0 ≤ s3 F := by
  unfold s3
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  split
  · exact h _ _ _ (by assumption)
  · exact le_rfl

lemma s3_add (F G : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F i j k + G i j k) = s3 F + s3 G := by
  unfold s3
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

lemma s3_sub (F G : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F i j k - G i j k) = s3 F - s3 G := by
  unfold s3
  simp only [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

lemma s3_mul (c : ℝ) (F : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => c * F i j k) = c * s3 F := by
  unfold s3
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp

lemma s3_swap0 (F : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F j i k) = s3 F := by
  unfold s3
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_comm, and_comm]

lemma s3_swap1 (F : Fin n → Fin n → Fin n → ℝ) :
    s3 (fun i j k => F i k j) = s3 F := by
  unfold s3
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  simp only [ne_comm, and_left_comm]

def s4 (F : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, if i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l then F i j k l else 0

lemma s4_congr {F G : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l → F i j k l = G i j k l) : s4 F = s4 G := by
  unfold s4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split
  · exact h _ _ _ _ (by assumption)
  · rfl

lemma s4_nonneg {F : Fin n → Fin n → Fin n → Fin n → ℝ}
    (h : ∀ i j k l, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l → 0 ≤ F i j k l) : 0 ≤ s4 F := by
  unfold s4
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  apply Finset.sum_nonneg
  intro k _
  apply Finset.sum_nonneg
  intro l _
  split
  · exact h _ _ _ _ (by assumption)
  · exact le_rfl

lemma s4_add (F G : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i j k l + G i j k l) = s4 F + s4 G := by
  unfold s4
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

lemma s4_sub (F G : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i j k l - G i j k l) = s4 F - s4 G := by
  unfold s4
  simp only [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

lemma s4_mul (c : ℝ) (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => c * F i j k l) = c * s4 F := by
  unfold s4
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  split <;> simp

lemma s4_swap0 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F j i k l) = s4 F := by
  unfold s4
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  simp only [ne_comm, and_left_comm]

lemma s4_swap1 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i k j l) = s4 F := by
  unfold s4
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  simp only [ne_comm, and_left_comm, and_comm]

lemma s4_swap2 (F : Fin n → Fin n → Fin n → Fin n → ℝ) :
    s4 (fun i j k l => F i j l k) = s4 F := by
  unfold s4
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  simp only [ne_comm, and_left_comm]


lemma s2_reduce (F : Mat n) :
    s2 F = ∑ i, ((∑ j, F i j) - F i i) := by
  unfold s2
  apply Finset.sum_congr rfl
  intro i _
  have cut : F i i = ∑ j, if j=i then F i j else 0 := by simp
  rw [cut]
  rw [← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i=j
  · subst j
    simp
  · simp [h, Ne.symm h]

lemma s2_full (F : Mat n) :
    s2 F = (∑ i, ∑ j, F i j) - ∑ i, F i i := by
  rw [s2_reduce, sum_sub_distrib]

lemma s3_reduce (F : Fin n → Mat n) :
    s3 F = s2 (fun i j => (∑ k, F i j k) - F i j i - F i j j) := by
  unfold s3 s2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i = j
  · simp [hij]
  rw [if_pos hij]
  have cut (a) : F i j a = ∑ k, if k=a then F i j k else 0 := by simp
  dsimp only
  rw [cut i, cut j, ← sum_sub_distrib, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : i=k
  · subst k
    simp [hij]
  by_cases h' : j=k
  · subst k
    simp [hij, Ne.symm hij]
  · simp [h, h', hij, Ne.symm h, Ne.symm h']

lemma s4_reduce (F : Fin n → Fin n → Mat n) :
    s4 F = s3 (fun i j k => (∑ l, F i j k l) - F i j k i - F i j k j - F i j k k) := by
  unfold s4 s3
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hij : i = j
  · simp [hij]
  by_cases hik : i = k
  · simp [hik]
  by_cases hjk : j = k
  · simp [hjk]
  rw [if_pos (And.intro hij (And.intro hik hjk))]
  have cut (a) : F i j k a = ∑ l, if l=a then F i j k l else 0 := by simp
  dsimp only
  rw [cut i, cut j, cut k, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : i=l
  · subst l
    simp [hij, hik]
  by_cases h' : j=l
  · subst l
    simp [hij, Ne.symm hij, hjk]
  by_cases h'' : k=l
  · subst l
    simp [hik, hjk, Ne.symm hik, Ne.symm hjk]
  · simp [h, h', h'', hij, hik, hjk, Ne.symm h, Ne.symm h', Ne.symm h'']


def tri (A : Mat n) (p : ℕ) : ℝ :=
  s3 (fun i j k => (A i j + A i k + A j k)^p)
def row (A : Mat n) (i : Fin n) : ℝ := ∑ j, A i j
def h (A : Mat n) (i : Fin n) : ℝ := ∑ j, A i j ^2
def S (A : Mat n) : ℝ := ∑ i, h A i
def H (A : Mat n) : ℝ := ∑ i, h A i ^2
def W (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^4
def L (A : Mat n) : ℝ := ∑ i, row A i ^2
def K (A : Mat n) : ℝ := ∑ i, ∑ j, A i j ^3 * row A i
def Ang (A : Mat n) : ℝ := s3 (fun i j k => A i j ^2 * A i k ^2)
def E (A : Mat n) : ℝ := s3 (fun i j k => A i j ^2 * A i k * A j k)
def Q (A : Mat n) : ℝ := s4 (fun i j k l => A i j ^2 * A k l ^2)
def I (A : Mat n) : ℝ := s2 (fun i j => (A i j * (row A i - A i j))^2)
def O (A : Mat n) : ℝ := s3 (fun i j k => (A i j * row A k)^2)
def b (A : Mat n) (i j k : Fin n) : ℝ :=
  A i j * A i k + A i j * A j k + A i k * A j k
def B (A : Mat n) : ℝ := s3 (fun i j k => b A i j k ^2)
def D (A : Mat n) : ℝ := s3 (fun i j k => (3*(A i j*A i k) - b A i j k)^2)
def Y (A : Mat n) (i j : Fin n) : ℝ :=
  (∑ k, b A i j k) - b A i j i - b A i j j
def P (A : Mat n) : ℝ := s2 (fun i j => Y A i j ^2)
def F (A : Mat n) (i j k l : Fin n) : ℝ :=
  b A i j k + b A i j l + b A i k l + b A j k l
def T (A : Mat n) : ℝ := s3 (fun i j k => (A i j*A i k) * b A i j k)
def Z (A : Mat n) : ℝ := s4 (fun i j k l => b A i j k * (A i j * A k l))
def U (A : Mat n) : ℝ := s3 (fun i j k => b A i j k * (A i j * row A k))
structure Well (A : Mat n) : Prop where
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0

lemma b_swap {A : Mat n} (ha : Well A) (i j k : Fin n) :
    b A i j k = b A j i k := by
  unfold b
  rw [ha.symm i j]
  ring

lemma b_flip {A : Mat n} (ha : Well A) (i j k : Fin n) :
    b A i j k = b A i k j := by
  unfold b
  rw [ha.symm j k]
  ring


lemma s3_drop (F : Mat n) :
    s3 (fun i j _ => F i j) = ((n:ℝ)-2)*s2 F := by
  rw [s3_reduce, ← s2_mul]
  apply s2_congr
  intro i j _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring



lemma s4_drop (F : Fin n → Mat n) :
    s4 (fun i j k _ => F i j k) = ((n:ℝ)-3)*s3 F := by
  rw [s4_reduce, ← s3_mul]
  apply s3_congr
  intro i j k _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end MOthree
end

open Finset
noncomputable section
namespace MOthree
variable {n : ℕ}

lemma s2_simple {F : Mat n} (h : ∀ i, F i i = 0) :
    s2 F = ∑ i, ∑ j, F i j := by rw [s2_full]; simp [h]

lemma s2_sq {A : Mat n} (ha : Well A) :
    s2 (fun i j => A i j ^2) = S A := by
  exact s2_simple (F:=fun i j => A i j ^2) (by simp [ha.diag])

lemma s2_fourth {A : Mat n} (ha : Well A) :
    s2 (fun i j => A i j ^4) = W A := by
  exact s2_simple (F:=fun i j => A i j ^4) (by simp [ha.diag])

lemma s2_hsq {A : Mat n} (ha : Well A) :
    s2 (fun i j => A i j ^2 * h A i) = H A := by
  rw [s2_simple (by simp [ha.diag])]
  unfold H h
  apply sum_congr rfl
  intro i _
  rw [← Finset.sum_mul, pow_two]

lemma angle_value {A : Mat n} (ha : Well A) : Ang A = H A - W A := by
  unfold Ang
  rw [s3_reduce, ← s2_hsq ha, ← s2_fourth ha, ← s2_sub]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, h, ha.diag]
  ring

lemma s3_AH {A : Mat n} (ha : Well A) :
    s3 (fun i j k => A i j ^2 * h A k) = S A ^2 - 2*H A := by
  rw [s3_reduce]
  have hh : s2 (fun i j => A i j ^2 * h A j) = H A := by
    rw [← s2_swap0]
    simpa only [ha.symm] using s2_hsq ha
  have aux : s2 (fun i j => S A * A i j ^2 - A i j ^2 * h A i -
      A i j ^2 * h A j) = S A ^2 - 2*H A := by
    rw [s2_sub, s2_sub, s2_mul, s2_sq ha, s2_hsq ha, hh]
    ring
  rw [← aux]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, S]
  ring

lemma q_value {A : Mat n} (ha : Well A) : Q A = S A ^2 - 4*H A + 2*W A := by
  have h0 : s3 (fun i j k => A i j ^2 * A i k ^2) = H A - W A := angle_value ha
  have h1 : s3 (fun i j k => A i j ^2 * A k i ^2) = H A - W A := by
    simpa only [ha.symm] using h0
  have h2 : s3 (fun i j k => A i j ^2 * A k j ^2) = H A - W A := by
    rw [← s3_swap0]
    simpa only [ha.symm] using h0
  unfold Q
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => A i j ^2 * h A k - A i j ^2 * A k i ^2 -
        A i j ^2 * A k j ^2) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.mul_sum, h, ha.diag]
      ring
    _ = _ := by rw [s3_sub, s3_sub, s3_AH ha, h1, h2]; ring

lemma s3_j {A : Mat n} (ha : Well A) :
    s3 (fun i j k => A i j * A i k) = L A - S A := by
  have ht : s2 (fun i j => A i j * row A i) = L A := by
    rw [s2_simple (by simp [ha.diag])]
    simp only [← Finset.sum_mul, L, row, pow_two]
  rw [s3_reduce, ← ht, ← s2_sq ha, ← s2_sub]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, row, ha.diag]
  ring

lemma s3_k {A : Mat n} (ha : Well A) :
    s3 (fun i j k => A i j ^3 * A i k) = K A - W A := by
  have ht : s2 (fun i j => A i j ^3 * row A i) = K A := by
    rw [s2_simple (by simp [ha.diag])]; rfl
  rw [s3_reduce, ← ht, ← s2_fourth ha, ← s2_sub]
  apply s2_congr
  intro i j _
  simp only [← Finset.mul_sum, row, ha.diag]
  ring

lemma io_value {A : Mat n} (ha : Well A) :
    O A + 2*I A = S A * L A - 4*K A + 2*W A := by
  let Y := s2 (fun i j => A i j ^2 * row A i ^2)
  have ht : s2 (fun i j => A i j ^3 * row A i) = K A := by
    rw [s2_simple (by simp [ha.diag])]; rfl
  have hh : s2 (fun i j => A i j ^2 * row A j ^2) = Y := by
    rw [← s2_swap0]
    unfold Y
    simp only [ha.symm]
  have hI : I A = Y - 2*K A + W A := by
    unfold I Y
    rw [← ht, ← s2_fourth ha, ← s2_mul, ← s2_sub, ← s2_add]
    apply s2_congr; intros; ring
  have hO : O A = L A * S A - Y - Y := by
    unfold O
    rw [s3_reduce]
    calc
      _ = s2 (fun i j => L A * A i j ^2 - A i j ^2 * row A i ^2 - A i j ^2 * row A j ^2) := by
        apply s2_congr
        intro i j _
        simp only [mul_pow, ← Finset.mul_sum, L]
        ring
      _ = _ := by rw [s2_sub, s2_sub, hh, s2_mul, s2_sq ha]
  rw [hO, hI]
  ring

end MOthree
end

open Finset
noncomputable section
namespace MOthree
variable {n : ℕ}

lemma s3_sum_basic {A : Mat n} (_ha : Well A) (p : ℕ) :
    s3 (fun i j k => A i j ^p + A i k ^p + A j k ^p) =
      3*(((n:ℝ)-2)*s2 (fun i j => A i j ^p)) := by
  have h1 : s3 (fun i (_ : Fin n) k => A i k ^p) =
      ((n:ℝ)-2)*s2 (fun i j => A i j ^p) := by rw [← s3_swap1, s3_drop]
  have h2 : s3 (fun (_ : Fin n) j k => A j k ^p) =
      ((n:ℝ)-2)*s2 (fun i j => A i j ^p) := by rw [← s3_swap0, h1]
  rw [s3_add, s3_add, h1, h2, s3_drop]
  ring

lemma s3_sum_mix {A : Mat n} (ha : Well A) (p q : ℕ) :
    s3 (fun i j k => A i j ^p * A i k ^q + A i j ^p * A j k ^q + A i k ^p * A j k ^q) =
      3*s3 (fun i j k => A i j ^p * A i k ^q) := by
  have h1 : s3 (fun i j k => A i j ^p * A j k ^q) =
      s3 (fun i j k => A i j ^p * A i k ^q) := by
    rw [← s3_swap0]
    simp only [ha.symm]
  have h2 : s3 (fun i j k => A i k ^p * A j k ^q) =
      s3 (fun i j k => A i j ^p * A i k ^q) := by
    rw [← s3_swap1]
    simpa only [ha.symm] using h1
  rw [s3_add, s3_add, h1, h2]
  ring

lemma s3_sum_pair {A : Mat n} (ha : Well A) :
    s3 (fun i j k => A i j ^2 * A i k * A j k + A i k ^2 * A i j * A j k +
      A j k ^2 * A i j * A i k) = 3*E A := by
  have h1 : s3 (fun i j k => A i k ^2 * A i j * A j k) = E A := by
    rw [← s3_swap1]
    simp only [E,ha.symm]
  have h2 : s3 (fun i j k => A j k ^2 * A i j * A i k) = E A := by
    rw [← s3_swap0]
    simpa only [ha.symm] using h1
  rw [s3_add, s3_add, h1, h2]
  unfold E
  ring

lemma b_value {A : Mat n} (ha : Well A) : B A = 3*Ang A + 6*E A := by
  unfold B
  calc
    _ = s3 (fun i j k =>
        (A i j ^2 * A i k ^2 + A i j ^2 * A j k ^2 + A i k ^2 * A j k ^2) +
        2*(A i j ^2 * A i k * A j k + A i k ^2 * A i j * A j k + A j k ^2 * A i j * A i k)) := by
      apply s3_congr; intros; unfold b; ring
    _ = _ := by rw [s3_add, s3_sum_mix ha, s3_mul, s3_sum_pair ha]; unfold Ang; ring

lemma t_value {A : Mat n} (ha : Well A) : B A = 3*T A := by
  have h1 : s3 (fun i j k => A i j * A j k * b A i j k) = T A := by
    rw [← s3_swap0]
    unfold T
    apply s3_congr
    intro i j k _
    rw [ha.symm j i, b_swap ha j i k]
  have h2 : s3 (fun i j k => A i k * A j k * b A i j k) = T A := by
    rw [← s3_swap1]
    refine Eq.trans ?_ h1
    apply s3_congr
    intro i j k _
    rw [ha.symm k j, b_flip ha i k j]
  calc
    _ = s3 (fun i j k => A i j*A i k*b A i j k + A i j*A j k*b A i j k +
        A i k*A j k*b A i j k) := by
      unfold B; apply s3_congr; intros; unfold b; ring
    _ = _ := by rw [s3_add, s3_add, h1, h2]; unfold T; ring

lemma d_value {A : Mat n} (ha : Well A) : D A = 9*Ang A - B A := by
  calc
    _ = s3 (fun i j k => 9*(A i j ^2 * A i k ^2) - 6*(A i j*A i k*b A i j k)
        + b A i j k ^2) := by
      unfold D; apply s3_congr; intros; ring
    _ = _ := by
      rw [s3_add, s3_sub, s3_mul, s3_mul]
      change 9*Ang A - 6*T A + B A = _
      linarith only [t_value ha]

lemma tri2 {A : Mat n} (ha : Well A) :
    tri A 2 = 3*(((n:ℝ)-2)*S A) + 6*(L A-S A) := by
  have h1 := s3_sum_mix ha 1 1
  simp only [pow_one] at h1
  unfold tri
  calc
    _ = s3 (fun i j k => (A i j ^2 + A i k ^2 + A j k ^2) +
        2*(A i j * A i k + A i j * A j k + A i k * A j k)) := by
      apply s3_congr; intros; ring
    _ = _ := by
      rw [s3_add, s3_mul, s3_sum_basic ha, s2_sq ha, h1, s3_j ha]; ring

lemma tri4 {A : Mat n} (ha : Well A) :
    tri A 4 = 3*(((n:ℝ)-2)*W A) + 24*(K A-W A) + 18*Ang A + 36*E A := by
  have h1 := s3_sum_mix ha 3 1
  have h2 := s3_sum_mix ha 1 3
  simp only [pow_one] at h1 h2
  have h3 : s3 (fun i j k => A i j * A i k ^3) = K A - W A := by
    rw [← s3_swap1]
    simpa only [mul_comm] using s3_k ha
  unfold tri
  calc
    _ = s3 (fun i j k => (A i j ^4 + A i k ^4 + A j k ^4) +
        4*(A i j ^3 * A i k + A i j ^3 * A j k + A i k ^3 * A j k) +
        4*(A i j * A i k ^3 + A i j * A j k ^3 + A i k * A j k ^3) +
        6*(A i j ^2 * A i k ^2 + A i j ^2 * A j k ^2 + A i k ^2 * A j k ^2) +
        12*(A i j ^2 * A i k * A j k + A i k ^2 * A i j * A j k + A j k ^2 * A i j * A i k)) := by
      apply s3_congr; intros; ring
    _ = _ := by
      rw [s3_add, s3_add, s3_add, s3_add, s3_sum_basic ha, s2_fourth ha,
        s3_mul, h1, s3_k ha, s3_mul, h2, h3, s3_mul, s3_sum_mix ha,
        s3_mul, s3_sum_pair ha]
      unfold Ang
      ring

lemma big_id {A : Mat n} (ha : Well A) :
    tri A 2 ^2 - 6*((n:ℝ)-2)*tri A 4 =
      36*(L A-S A)^2 + 36*((n:ℝ)-2)*
        (((n:ℝ)-6)*Ang A - B A + (O A+2*I A) + ((n:ℝ)-6)/4*Q A) := by
  rw [tri2 ha, tri4 ha, b_value ha, angle_value ha, io_value ha, q_value ha]
  ring

end MOthree
end

open Finset
noncomputable section
namespace MOthree
variable {n : ℕ}

lemma pair_b {A : Mat n} :
    s4 (fun i j k l => b A i j k * b A i j l) = P A - B A := by
  have e : s3 (fun i j k => Y A i j * b A i j k) = P A := by
    rw [s3_reduce]
    unfold P
    apply s2_congr
    intro i j _
    simp only [← Finset.mul_sum, Y]
    ring
  rw [s4_reduce, ← e]
  unfold B
  rw [← s3_sub]
  apply s3_congr
  intro i j k _
  simp only [← Finset.mul_sum,Y]
  ring

lemma Fsq {A : Mat n} (ha : Well A) :
    s4 (fun i j k l => F A i j k l ^2) = 4*((n:ℝ)-6)*B A+12*P A := by
  have h0 : s4 (fun i j k (_ : Fin n) => b A i j k ^2) = ((n:ℝ)-3)*B A := by
    rw [s4_drop]; rfl
  have h1 : s4 (fun i j (_ : Fin n) l => b A i j l ^2) = ((n:ℝ)-3)*B A := by
    rw [← s4_swap2]; exact h0
  have h2 : s4 (fun i (_ : Fin n) k l => b A i k l ^2) = ((n:ℝ)-3)*B A := by
    rw [← s4_swap1]; exact h1
  have h3 : s4 (fun (_ : Fin n) j k l => b A j k l ^2) = ((n:ℝ)-3)*B A := by
    rw [← s4_swap0]; exact h2
  have h02 : s4 (fun i j k l => b A i j k * b A i k l) = P A - B A := by
    rw [← s4_swap1]
    refine Eq.trans ?_ pair_b
    apply s4_congr
    intro i j k l _
    rw [b_flip ha i k j]
  have h03 : s4 (fun i j k l => b A i j k * b A j k l) = P A - B A := by
    rw [← s4_swap0]
    refine Eq.trans ?_ h02
    apply s4_congr
    intro i j k l _
    rw [b_swap ha j i k]
  have h12 : s4 (fun i j k l => b A i j l * b A i k l) = P A - B A := by
    rw [← s4_swap2]
    refine Eq.trans ?_ h02
    apply s4_congr
    intro i j k l _
    rw [b_flip ha i l k]
  have h13 : s4 (fun i j k l => b A i j l * b A j k l) = P A - B A := by
    rw [← s4_swap2]
    refine Eq.trans ?_ h03
    apply s4_congr
    intro i j k l _
    rw [b_flip ha j l k]
  have h23 : s4 (fun i j k l => b A i k l * b A j k l) = P A - B A := by
    rw [← s4_swap1]
    refine Eq.trans ?_ h13
    apply s4_congr
    intro i j k l _
    rw [b_swap ha k j l]
  calc
    _ = s4 (fun i j k l =>
        b A i j k ^2 + b A i j l ^2 + b A i k l ^2 + b A j k l ^2 +
        2*(b A i j k * b A i j l + b A i j k * b A i k l + b A i j k * b A j k l +
           b A i j l * b A i k l + b A i j l * b A j k l + b A i k l * b A j k l)) := by
      apply s4_congr; intros; unfold F; ring
    _ = _ := by
      simp only [s4_add, s4_mul, h0, h1, h2, h3, pair_b, h02, h03, h12, h13, h23]
      ring

lemma FZ {A : Mat n} (ha : Well A) :
    s4 (fun i j k l => F A i j k l * (A i j * A k l)) = 4*Z A := by
  have h1 : s4 (fun i j k l => b A i j l * (A i j*A k l)) = Z A := by
    rw [← s4_swap2]
    unfold Z
    apply s4_congr
    intro i j k l _
    rw [ha.symm l k]
  have h2 : s4 (fun i j k l => b A i k l * (A i j*A k l)) = Z A := by
    rw [← s4_swap1, ← s4_swap0, ← s4_swap2, ← s4_swap1]
    unfold Z
    apply s4_congr
    intro i j k l _
    rw [b_swap ha k i j, b_flip ha i k j, mul_comm (A k l)]
  have h3 : s4 (fun i j k l => b A j k l * (A i j*A k l)) = Z A := by
    rw [← s4_swap0]
    refine Eq.trans ?_ h2
    apply s4_congr
    intro i j k l _
    rw [ha.symm j i]
  unfold F
  simp only [add_mul, s4_add, h1, h2, h3]
  unfold Z
  ring

lemma z_value {A : Mat n} (ha : Well A) : Z A = U A - 2*T A := by
  have h1 : s3 (fun i j k => (A i j * A j k)*b A i j k) = T A := by
    rw [← s3_swap0]
    unfold T
    apply s3_congr
    intro i j k _
    rw [b_swap ha j i k, ha.symm j i]
  unfold Z
  rw [s4_reduce]
  calc
    _ = s3 (fun i j k => b A i j k * (A i j*row A k) -
        A i j * A i k * b A i j k - A i j * A j k * b A i j k) := by
      apply s3_congr
      intro i j k _
      simp only [← Finset.mul_sum, row, ha.symm k i, ha.symm k j, ha.diag]
      ring
    _ = _ := by rw [s3_sub, s3_sub, h1]; unfold U T; ring

end MOthree
end

open Finset
noncomputable section
namespace MOthree
variable {n : ℕ}

def excess (A : Mat n) (i j k : Fin n) : ℝ :=
  3*(A i j * A i k) - b A i j k
def owed (A : Mat n) (i j : Fin n) : ℝ :=
  3*(A i j * (row A i - A i j)) - Y A i j

lemma excess_sum {A : Mat n} (ha : Well A) (i j : Fin n) :
    (∑ k, excess A i j k) - excess A i j i - excess A i j j = owed A i j := by
  unfold excess owed Y row
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha.diag]
  ring

lemma excess_cross {A : Mat n} (ha : Well A) :
    s3 (fun i j k => owed A i j * excess A i j k) =
      s2 (fun i j => owed A i j ^2) := by
  rw [s3_reduce]
  apply s2_congr
  intro i j _
  rw [← Finset.mul_sum, ← mul_sub, ← mul_sub, excess_sum ha, pow_two]

lemma excess_bound {A : Mat n} (ha : Well A) (hn : 13 ≤ (n:ℝ)) :
    s2 (fun i j => owed A i j ^2) ≤ ((n:ℝ)-2)*D A := by
  let t : ℝ := (n:ℝ)-2
  have h1 : 0 ≤ s3 (fun i j k => (t*excess A i j k - owed A i j)^2) :=
    s3_nonneg (fun _ _ _ _ => sq_nonneg _)
  have h2 : s3 (fun i j k => (t*excess A i j k - owed A i j)^2) =
      t^2*D A - t*s2 (fun i j => owed A i j ^2) := by
    calc
      _ = s3 (fun i j k => t^2 * excess A i j k ^2 - (2*t)*(owed A i j * excess A i j k) +
          owed A i j ^2) := by apply s3_congr; intros; ring
      _ = _ := by
        rw [s3_add,s3_sub,s3_mul,s3_mul,excess_cross ha,s3_drop]
        unfold excess D t
        ring
  rw [h2] at h1
  have ht : 0 < t := by unfold t; linarith
  apply le_of_mul_le_mul_left _ ht
  change t*_ ≤ t*(t*D A)
  linarith only [h1]

lemma pressure_bound {A : Mat n} (ha : Well A) (hn : 13 ≤ (n:ℝ)) :
    3*P A ≤ 108*I A + 4*((n:ℝ)-2)*D A := by
  have h1 : 0 ≤ s2 (fun i j => (12*(A i j*(row A i-A i j)) - Y A i j)^2) :=
    s2_nonneg (fun _ _ _ => sq_nonneg _)
  have h2 : s2 (fun i j => (12*(A i j*(row A i-A i j)) - Y A i j)^2) =
      108*I A + 4*s2 (fun i j => owed A i j ^2) - 3*P A := by
    unfold I P
    rw [← s2_mul, ← s2_mul, ← s2_mul, ← s2_add, ← s2_sub]
    apply s2_congr; intros; unfold owed; ring
  rw [h2] at h1
  linarith only [h1,excess_bound ha hn]

end MOthree
end

open Finset
noncomputable section
namespace MOthree
variable {n : ℕ}

lemma out_square (A : Mat n) : 0 ≤ 9*O A - 6*U A + B A := by
  have h1 : 0 ≤ s3 (fun i j k => (3*(A i j*row A k)-b A i j k)^2) :=
    s3_nonneg (fun _ _ _ _ => sq_nonneg _)
  refine h1.trans (le_of_eq ?_)
  unfold O U B
  rw [← s3_mul, ← s3_mul, ← s3_sub, ← s3_add]
  apply s3_congr; intros; ring

lemma four_square {A : Mat n} (ha : Well A) (r : ℝ) :
    0 ≤ 9*r^2*Q A + 24*r*Z A + (4*((n:ℝ)-6)*B A+12*P A) := by
  have h1 : 0 ≤ s4 (fun i j k l => (3*r*(A i j*A k l) + F A i j k l)^2) :=
    s4_nonneg (fun _ _ _ _ _ => sq_nonneg _)
  refine h1.trans (le_of_eq ?_)
  calc
    _ = s4 (fun i j k l => 9*r^2*(A i j ^2*A k l ^2) +
        (6*r)*(F A i j k l*(A i j*A k l)) + F A i j k l ^2) := by
      apply s4_congr; intros; ring
    _ = _ := by
      rw [s4_add,s4_add,s4_mul,s4_mul,FZ ha,Fsq ha]
      unfold Q
      ring

lemma outer_bound {A : Mat n} (ha : Well A) (hn : 13 ≤ (n:ℝ)) :
    0 ≤ 36*((n:ℝ)-6)*O A + 9*((n:ℝ)-6)^2*Q A - 8*((n:ℝ)-6)*B A + 12*P A := by
  have h := four_square ha ((n:ℝ)-6)
  rw [z_value ha] at h
  have hp : 0 ≤ 4*((n:ℝ)-6) := by linarith
  have hh := mul_nonneg hp (out_square A)
  rw [t_value ha] at hh h ⊢
  linarith only [hh,h]

lemma nonneg_cost {A : Mat n} (ha : Well A) (hn : 13 ≤ (n:ℝ)) :
    0 ≤ ((n:ℝ)-6)*Ang A - B A + (O A+2*I A) + ((n:ℝ)-6)/4*Q A := by
  have h1 : 0 ≤ Ang A := s3_nonneg fun _ _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h2 : 0 ≤ D A := s3_nonneg fun _ _ _ _ => sq_nonneg _
  have h3 : 0 ≤ I A := s2_nonneg fun _ _ _ => sq_nonneg _
  have hx : 0 ≤ (n:ℝ)-13 := by linarith
  have hy : 0 < (n:ℝ)-6 := by linarith
  have h4 := mul_nonneg (mul_nonneg hy.le hx) h1
  have h5 := mul_nonneg (show 0 ≤ 7*((n:ℝ)-6)-4*(n-2) by linarith) h2
  have h6 := mul_nonneg (show 0 ≤ 2*((n:ℝ)-6)-12 by linarith) h3
  have h7 := pressure_bound ha hn
  have h8 := outer_bound ha hn
  apply le_of_mul_le_mul_left _ hy
  rw [d_value ha] at h5 h7
  linarith only [h4,h5,h6,h7,h8]

/-- The sharp fourth-moment inequality for unweighted sums of three edge values.
The factor six accounts for all orderings of each three-element set. -/
theorem sharp {n : ℕ} (hn : 13 ≤ n) (A : Mat n)
    (hs : ∀ i j, A i j=A j i) (hd : ∀ i, A i i=0) :
    6*((n:ℝ)-2)*tri A 4 ≤ tri A 2 ^2 := by
  have ha : Well A := ⟨hs,hd⟩
  have hv : 13 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [← sub_nonneg, big_id ha]
  exact add_nonneg (by positivity) (mul_nonneg (by linarith) (nonneg_cost ha hv))

end MOthree
end

open Finset OMA.S_mo_506044

namespace MOthree
variable {n : ℕ}

lemma triple_eq (W : Finset (Fin n)) (hw : W.card = 3) (i j k : Fin n) :
    {i,j,k} = W ↔ i ∈ W ∧ j ∈ W.erase i ∧ k ∈ (W.erase i).erase j := by
  constructor
  · rintro rfl
    have hij : i ≠ j := by rintro rfl; simp at hw; grind
    have hik : i ≠ k := by rintro rfl; simp at hw; grind
    have hjk : j ≠ k := by rintro rfl; simp at hw; grind
    simp [hij.symm,hik.symm,hjk.symm]
  · rintro ⟨hi,hj,hk⟩
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hkj,hki,hk⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ W by simpa only [mem_erase] using hk)
    apply eq_of_subset_of_card_le
    · exact insert_subset hi (insert_subset hj (singleton_subset_iff.mpr hk))
    · simp [hw,hji.symm,hki.symm,hkj.symm]

lemma count_three (W : Finset (Fin n)) (hw : W.card = 3) (c : ℝ) :
    ∑ i, ∑ j, ∑ k, (if W = {i,j,k} then c else 0) = 6 * c := by
  calc
    _ = ∑ i, if i ∈ W then (∑ j, if j ∈ W.erase i then
            (∑ k, if k ∈ (W.erase i).erase j then c else 0) else 0) else 0 := by
        simp_rw [show ∀ i j k : Fin n, W = {i,j,k} ↔
            i ∈ W ∧ j ∈ W.erase i ∧ k ∈ (W.erase i).erase j from
          fun i j k => eq_comm.trans (triple_eq W hw i j k)]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ W
        · simp only [hi, true_and, if_true]
          refine sum_congr rfl fun j _ => ?_
          by_cases hj : j ∈ W.erase i <;> simp [hj]
        · simp [hi]
    _ = ∑ i ∈ W, ∑ j ∈ W.erase i, ∑ _k ∈ (W.erase i).erase j, c := by
        simp_rw [sum_ite_mem, univ_inter]
    _ = ∑ _i ∈ W, 2*c := by
        refine sum_congr rfl fun i hi => ?_
        have h2 : (W.erase i).card = 2 := by rw [card_erase_of_mem hi,hw]
        trans ∑ _j ∈ W.erase i, c
        · refine sum_congr rfl fun j hj => ?_
          simp [card_erase_of_mem hj,h2]
        · simp [h2]
    _ = _ := by simp [hw]; ring

lemma double_three (F : Finset (Fin n) → ℝ) :
    6 * ∑ W ∈ (univ : Finset (Fin n)).powersetCard 3, F W =
      ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F {i,j,k} else 0 := by
  let T := (univ : Finset (Fin n)).powersetCard 3
  rw [mul_sum]
  trans ∑ W ∈ T, ∑ i, ∑ j, ∑ k, (if W = {i,j,k} then F W else 0)
  · exact sum_congr rfl (fun W hw => (count_three W (mem_powersetCard.mp hw).2 _).symm)
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_ite_eq']
  have h : {i,j,k} ∈ T ↔ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    rw [mem_powersetCard, and_iff_right (subset_univ _)]
    constructor
    · intro hw
      obtain ⟨_,hj,hk⟩ := (triple_eq _ hw i j k).mp rfl
      simp only [mem_erase] at hj hk
      exact ⟨hj.1.symm,hk.2.1.symm,hk.1.symm⟩
    · rintro ⟨hij,hik,hjk⟩; simp [hij,hik,hjk]
  rw [if_congr h rfl rfl]

lemma pairs_in_three (i j k : Fin n) (w : Finset (Fin n) → ℝ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∑ e ∈ ({i,j,k} : Finset (Fin n)).powersetCard 2, w e =
      w {i,j} + w {i,k} + w {j,k} := by
  have h : i ∉ ({j,k}:Finset (Fin n)) := by simp [hij,hik]
  have pair : ({j,k}:Finset (Fin n)).powersetCard 2 = {{j,k}} := by
    simpa [hjk] using powersetCard_self ({j,k}:Finset (Fin n))
  have hx : ({j,k}:Finset (Fin n)).powersetCard 1 = {{j},{k}} := by
    simp [powersetCard_one]
  have h1 : ({j,k}:Finset (Fin n)) ≠ {i,j} := by
    intro e; exact h (e.symm ▸ mem_insert_self i _)
  have h2 : ({j,k}:Finset (Fin n)) ≠ {i,k} := by
    intro e; exact h (e.symm ▸ mem_insert_self i _)
  have h3 : ({i,j}:Finset (Fin n)) ≠ {i,k} := by
    intro e
    have hm : j ∈ ({i,k}:Finset (Fin n)) := by rw [←e]; simp
    simp [hij.symm,hjk] at hm
  rw [powersetCard_succ_insert h 1, pair,hx]
  simp
  rw [sum_insert (by simp [h1.symm, h3]), sum_insert (by simp [h2]), sum_singleton]; ring

theorem six_moment (w : Finset (Fin n) → ℝ) (p : ℕ) :
    6 * moment 3 p w = tri (fun i j => if i = j then 0 else w {i,j}) p := by
  unfold moment tri s3
  rw [double_three]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split
  · next hh =>
      simp only [pairs_in_three i j k _ hh.1 hh.2.1 hh.2.2,
        if_neg hh.1,if_neg hh.2.1,if_neg hh.2.2]
  · rfl

theorem cutoff (hn : 13 ≤ n) (w : Finset (Fin n) → ℝ) :
    ((n:ℝ)-2) * moment 3 4 w ≤ moment 3 2 w ^ 2 := by
  have h := sharp hn (fun i j => if i = j then 0 else w {i,j})
     (by intro i j; by_cases he : i = j <;> simp [he, Ne.symm, pair_comm i j]) (by simp)
  rw [← six_moment, ← six_moment] at h
  linarith only [h]

end MOthree

/- In the other direction, count profiles by their intersections with
a distinguished triple of vertices. The same profile works for every
4 ≤ n ≤ 12, so the cutoff cannot be moved down by even one point. -/
open Finset OMA.S_mo_506044

namespace MOthree
variable {n : ℕ}

lemma marked_count (A : Finset (Fin n)) (k i : ℕ) (hi : i ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter
      (fun W => (W ∩ A).card = i)).card =
        A.card.choose i * (n - A.card).choose (k-i) := by
  have ht (W : Finset (Fin n)) : W ∩ A ∪ (W ∩ Aᶜ) = W := by
    ext x; simp; tauto
  have hu (s t : Finset (Fin n)) (hs : s ⊆ A) (ht : t ⊆ Aᶜ) :
      (s ∪ t) ∩ A = s ∧ (s ∪ t) ∩ Aᶜ = t := by
    have h (x : Fin n) : x ∈ t → x ∉ A := by simpa using (@ht x)
    constructor <;> ext x <;> simp <;> grind
  have hd (s t : Finset (Fin n)) (hs : s ⊆ A) (ht : t ⊆ Aᶜ) :
      Disjoint s t := by
    rw [disjoint_left]
    intro x hx hxt
    exact (mem_compl.mp (ht hxt)) (hs hx)
  have cc : (Aᶜ).card = n-A.card := by rw [Finset.card_compl, Fintype.card_fin]
  rw [← cc, ← card_powersetCard, ← card_powersetCard, ← card_product]
  apply card_bij (fun W _ => (W ∩ A,W ∩ Aᶜ))
  · intro W hW
    obtain ⟨hW,he⟩ := mem_filter.mp hW
    have hcard := card_union_of_disjoint
      (hd (W ∩ A) (W ∩ Aᶜ) inter_subset_right inter_subset_right)
    rw [ht, he, (mem_powersetCard.mp hW).2] at hcard
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨inter_subset_right, by change (W ∩ Aᶜ).card = k-i; omega⟩⟩
  · intro W _ Z _ h
    simpa only [ht] using congrArg (fun p : Finset (Fin n) × Finset (Fin n) => p.1 ∪ p.2) h
  · rintro ⟨s,t⟩ hst
    obtain ⟨h1,h2⟩ := mem_product.mp hst
    obtain ⟨hs,es⟩ := mem_powersetCard.mp h1
    obtain ⟨ht,et⟩ := mem_powersetCard.mp h2
    obtain ⟨e,f⟩ := hu s t hs ht
    refine ⟨s ∪ t, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,?_⟩
    · rw [card_union_of_disjoint (hd s t hs ht),es,et]; omega
    · rw [e,es]
    · simp only [e,f]

lemma two_profile (A W : Finset (Fin n)) (v u : ℝ) :
    ∑ e ∈ W.powersetCard 2, twoClass A v u e =
      (W.card.choose 2 : ℝ) * v + ((W ∩ A).card.choose 2 : ℝ)*(1-v)
        + ((W.card-(W ∩ A).card).choose 2 : ℝ)*(u-v) := by
  have dis (e : Finset (Fin n)) : Disjoint e A ↔ e ⊆ Aᶜ := by
    simp [Finset.disjoint_left,Finset.subset_iff]
  have count (s : Finset (Fin n)) (z : ℝ) :
      (∑ e ∈ W.powersetCard 2, if e ⊆ s then z else 0) =
        ((W ∩ s).card.choose 2 : ℝ) * z := by
    have h : ((W.powersetCard 2).filter fun e => e ⊆ s) =
        (W ∩ s).powersetCard 2 := by
      ext; simp [Finset.subset_inter_iff]; tauto
    rw [← sum_filter,h,sum_const,card_powersetCard,nsmul_eq_mul]
  have wc : (W ∩ Aᶜ).card = W.card - (W ∩ A).card := by
    have hu : W ∩ A ∪ (W ∩ Aᶜ) = W := by ext; simp; tauto
    have hd : Disjoint (W ∩ A) (W ∩ Aᶜ) := by
      rw [disjoint_left]; simp; grind
    have hcard := card_union_of_disjoint hd
    rw [hu] at hcard; omega
  trans ∑ e ∈ W.powersetCard 2, (v + (if e ⊆ A then 1-v else 0) +
    (if e ⊆ Aᶜ then u-v else 0))
  · refine sum_congr rfl fun e he => ?_
    unfold twoClass
    simp only [dis]
    by_cases h : e ⊆ A
    · have ne : ¬e ⊆ Aᶜ := by
        intro h'
        obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp he).2]; decide)
        exact (mem_compl.mp (h' hx)) (h hx)
      rw [if_pos h,if_pos h,if_neg ne]; ring
    · by_cases z : e ⊆ Aᶜ <;> simp [h,z]
  · rw [sum_add_distrib,sum_add_distrib,count,count,wc,sum_const,nsmul_eq_mul,card_powersetCard]

theorem profile_moment (A : Finset (Fin n)) (hA : A.card = 3) (v u : ℝ) (p : ℕ) :
    moment 3 p (twoClass A v u) =
      ((n-3).choose 3 : ℝ) * (3*u)^p + 3*((n-3).choose 2 : ℝ) * (u+2*v)^p +
        3*((n-3:ℕ):ℝ) * (1+2*v)^p + 3^p := by
  let T := (univ : Finset (Fin n)).powersetCard 3
  let F (i : ℕ) : ℝ := 3*v + (i.choose 2 : ℝ)*(1-v) + ((3-i).choose 2 : ℝ)*(u-v)
  let f (W : Finset (Fin n)) := (W ∩ A).card
  have hf : ∀ W ∈ T, f W ∈ range 4 := by
    intro W hW
    have : (W ∩ A).card ≤ A.card := card_le_card inter_subset_right
    rw [mem_range]; unfold f; omega
  unfold moment
  rw [← sum_fiberwise_of_maps_to hf]
  trans ∑ i ∈ range 4, ((3:ℕ).choose i : ℝ)*((n-3).choose (3-i) : ℝ)*F i^p
  · refine sum_congr rfl fun i hi => ?_
    have h := marked_count A 3 i (by have := mem_range.mp hi; omega)
    rw [hA] at h
    trans ∑ _W ∈ T.filter (fun W => f W = i), F i^p
    · refine sum_congr rfl fun W hW => ?_
      obtain ⟨hw,he⟩ := mem_filter.mp hW
      unfold f at he
      rw [two_profile,he,(mem_powersetCard.mp hw).2]
      norm_num [F,Nat.choose]
    · rw [sum_const,nsmul_eq_mul,h,Nat.cast_mul]
  · have f0 : F 0 = 3*u := by norm_num [F,Nat.choose]; ring
    have f1 : F 1 = u+2*v := by norm_num [F,Nat.choose]; ring
    have f2 : F 2 = 1+2*v := by norm_num [F,Nat.choose]; ring
    have f3 : F 3 = 3 := by norm_num [F,Nat.choose]; ring
    simp [sum_range_succ,f0,f1,f2,f3]

end MOthree

open OMA.S_mo_506044 Finset

namespace MOthree

/-- Use the same three weights (28, -3, 1), up to scale, for the whole lower range. -/
theorem below_thirteen (n : ℕ) (hn : 4 ≤ n) (h : n ≤ 12) :
    ∃ w : Finset (Fin n) → ℝ, moment 3 2 w ^ 2 < ((n:ℝ)-2) * moment 3 4 w := by
  obtain ⟨A, -, hA⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := 3)
    (by simpa using (show 3 ≤ n by omega))
  refine ⟨twoClass A (-3/28) (1/28), ?_⟩
  rw [profile_moment A hA, profile_moment A hA]
  clear hA A
  interval_cases n <;> norm_num [Nat.choose]

theorem exact_triple_range (n : ℕ) (hn : 4 ≤ n) :
    (∀ w : Finset (Fin n) → ℝ, ((n:ℝ)-2) * moment 3 4 w ≤ moment 3 2 w ^ 2) ↔
      13 ≤ n := by
  refine ⟨fun hb => ?_,fun h => cutoff h⟩
  by_contra! h
  obtain ⟨w,hw⟩ := below_thirteen n hn (by omega)
  exact hw.not_ge (hb w)

end MOthree

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1_H1_R1.H2 :=
  fun n hn => (MOthree.exact_triple_range n (by omega)).mpr hn
