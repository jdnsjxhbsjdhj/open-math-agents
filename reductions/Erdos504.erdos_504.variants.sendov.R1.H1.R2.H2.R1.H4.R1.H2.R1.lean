import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1
import Mathlib

/-!
# Grade three from `n = 9` on: a finite case, and an induction step with a nearly full slot

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.  Put K = 2n-1, B = C(n-2, 2),
S = 2 C(n-1, 3) and c = S + B.  A counterexample has c + 1 points.

* H1 is the case n = 9 (134 points, K = 17).  It is finite.  At each slot at least 22 points change,
  and some slot has at most 23 changes.
* H2 is the case 10 ≤ n.  It is open and conjectural.  Compared with the parent it has two more
  hypotheses.  First, the bound c holds at each level m with 9 ≤ m < n.  Second, some slot t has
  K * (number of changes at t) ≤ 3 (c + 1).
* The second hypothesis is strong.  The points without a change at t occupy at most S classes (a sign
  and three of the n-1 cells), one point for each class.  At that slot fewer than (n-5)/2 classes are
  empty, while a class set of size S has order n^3/3.
* Proved here: the averaging, the restriction to c + 1 points, and the strong induction.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ (d : Fin 134 → Fin 134 → ℕ) (b : Fin 134 → ℕ → Bool),
    (∀ x y, x ≠ y → d x y < 2 * 17) →
    (∀ x y, x ≠ y → d y x + 17 = d x y ∨ d x y + 17 = d y x) →
    (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * 17 - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ 17 ∧ 2 ≤ v ∧ v ≤ 17 ∧ 2 ≤ w ∧ w ≤ 17) ∨
      (17 ≤ u ∧ u + 2 ≤ 2 * 17 ∧ 17 ≤ v ∧ v + 2 ≤ 2 * 17 ∧ 17 ≤ w ∧ w + 2 ≤ 2 * 17)) →
    (∀ x t, b x (t + 17) = !(b x t)) →
    (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) →
    (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) →
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 3) →
    (∀ t < 17, 21 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < 17, ∀ s : Bool, (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card ≤ 21) →
    (∀ t < 17, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ 7, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    (∃ t < 17, (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card ≤ 23) →
    False

def H2 : Prop :=
  let cfg (m N : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop :=
      (∀ x y, x ≠ y → d x y < 2 * (2 * m - 1)) ∧
      (∀ x y, x ≠ y → d y x + (2 * m - 1) = d x y ∨ d x y + (2 * m - 1) = d y x) ∧
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * m - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * m - 1) ∧ 2 ≤ v ∧ v ≤ (2 * m - 1) ∧ 2 ≤ w ∧ w ≤ (2 * m - 1)) ∨
      ((2 * m - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * m - 1) ∧ (2 * m - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * m - 1) ∧ (2 * m - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * m - 1))) ∧
      (∀ x t, b x (t + (2 * m - 1)) = !(b x t)) ∧
      (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
      (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
      (∀ x, ((Finset.range (2 * m - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3)
  ∀ {n K N : ℕ}, 10 ≤ n → K = 2 * n - 1 → N = 2 * (n - 1).choose 3 + (n - 2).choose 2 + 1 →
    (∀ m M, 9 ≤ m → m < n → 2 * (m - 1).choose 3 + (m - 2).choose 2 < M → ∀ d b, ¬ cfg m M d b) →
    ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool), cfg n N d b →
    (∀ t < K, (n - 2).choose 2 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < K, ∀ s : Bool, (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card
      ≤ (n - 2).choose 2) →
    (∀ t < K, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ n - 2, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    (∃ t < K, K * (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card ≤ 3 * N) →
    False

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2 (slot_free)
open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1 (same_way)
open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1 (opposite)

/-- Some slot has at most the average number of changes. -/
lemma light {K N r : ℕ} (hK : 0 < K) (b : Fin N → ℕ → Bool)
    (gr : ∀ x, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card = r) :
    ∃ t < K, K * (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card ≤ r * N := by
  by_contra hcon
  have hlt : ∀ t < K, r * N < K * (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card := by
    intro t ht
    by_contra h
    exact hcon ⟨t, ht, not_lt.mp h⟩
  have h1 : ∑ t ∈ Finset.range K, (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card
      = ∑ x : Fin N, ((Finset.range K).filter (fun t => b x t ≠ b x (t + 1))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun x _ => gr x)] at h1
  have h2 : ∑ _t ∈ Finset.range K, r * N <
      ∑ t ∈ Finset.range K, K * (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK.ne')
      (fun t ht => hlt t (Finset.mem_range.mp ht))
  rw [← Finset.mul_sum (Finset.range K) (fun t => (Finset.univ.filter
    (fun x => b x t ≠ b x (t + 1))).card) K, h1] at h2
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h2
  exact absurd h2 (by rw [Nat.mul_comm N r]; exact lt_irrefl _)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1.H2 := by
  intro h1 h2
  have key : ∀ n, 9 ≤ n → ∀ M, 2 * (n - 1).choose 3 + (n - 2).choose 2 < M →
      ∀ (d : Fin M → Fin M → ℕ) (b : Fin M → ℕ → Bool),
      (∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)) ∧
      (∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x) ∧
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))) ∧
      (∀ x t, b x (t + (2 * n - 1)) = !(b x t)) ∧
      (∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)) ∧
      (∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) ∧
      (∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = 3) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn M hM d' b' hc
    obtain ⟨bd', rev', tri', anti', isl', fit', gr'⟩ := hc
    obtain ⟨N, hN⟩ : ∃ N, N = 2 * (n - 1).choose 3 + (n - 2).choose 2 + 1 := ⟨_, rfl⟩
    have hle : N ≤ M := by omega
    let e : Fin N → Fin M := Fin.castLE hle
    have ne : ∀ i j, i ≠ j → e i ≠ e j := fun i j h h' => h (Fin.castLE_injective hle h')
    have bd := fun i j (h : i ≠ j) => bd' (e i) (e j) (ne i j h)
    have rev := fun i j (h : i ≠ j) => rev' (e i) (e j) (ne i j h)
    have tri := fun i j k (h : i ≠ j) (h' : j ≠ k) (h'' : i ≠ k) =>
      tri' (e i) (e j) (e k) (ne i j h) (ne j k h') (ne i k h'')
    have anti := fun i => anti' (e i)
    have isl := fun i => isl' (e i)
    have fit := fun i j (h : i ≠ j) => fit' (e i) (e j) (ne i j h)
    have gr := fun i => gr' (e i)
    have heavy : ∀ t < 2 * n - 1, (n - 2).choose 2 <
        (Finset.univ.filter (fun x => b' (e x) t ≠ b' (e x) (t + 1))).card := by
      intro t ht
      have := slot_free (by omega) rfl (fun i j => d' (e i) (e j)) (fun i => b' (e i))
        rev anti isl fit gr t ht
      omega
    have same := fun t (ht : t < 2 * n - 1) (s : Bool) => same_way (by omega) rfl
      (fun i j => d' (e i) (e j)) (fun i => b' (e i)) rev anti isl fit gr t ht s
    have opp := fun t (ht : t < 2 * n - 1) => opposite (by omega) rfl
      (fun i j => d' (e i) (e j)) (fun i => b' (e i)) rev anti isl fit gr t ht (heavy t ht)
    obtain ⟨t, ht, hl⟩ := light (by omega) (fun i => b' (e i)) gr
    rcases Nat.eq_or_lt_of_le hn with h9 | h10
    · subst h9
      obtain rfl : N = 134 := by rw [hN]; decide
      refine h1 (fun i j => d' (e i) (e j)) (fun i => b' (e i)) bd rev tri anti isl fit gr
        heavy same opp ⟨t, ht, ?_⟩
      have hl' : 17 * (Finset.univ.filter
        (fun x => b' (e x) t ≠ b' (e x) (t + 1))).card ≤ 3 * 134 := hl
      omega
    · exact h2 h10 rfl hN (fun m M hm hmn hM d b hc => ih m hmn hm M hM d b hc)
        (fun i j => d' (e i) (e j)) (fun i => b' (e i))
        ⟨bd, rev, tri, anti, isl, fit, gr⟩ heavy same opp ⟨t, ht, hl⟩
  intro n K N hn hK hN d b bd rev tri anti isl fit gr _ _ _
  subst hK
  exact key n hn N (by omega) d b ⟨bd, rev, tri, anti, isl, fit, gr⟩

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1
