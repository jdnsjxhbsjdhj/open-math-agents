import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1
import Mathlib

/-!
# Grade `n - 2`: the finite case `n = 9`, and an induction step with a light slot

Reduction of Erdos504.erdos_504.variants.sendov.R1.H1.R1.H2.R5.H3.R1.H2.R1.H3.  Put K = 2n-1.
A word of grade n - 2 is a sign and three positions of Z_K with odd gaps (three equal ticks meet
there).  At a slot there are 2(n-1) classes of points without a change, one point for each class.

* H1: n = 9, 24 points, K = 17.  Some slot has 8 or 9 changes, so at least 15 of the 16 classes are
  used, with one opposite pair (no empty class) or two (one empty class).  Finite; outside Lean a
  constraint solver refutes all 7 + 168 cases.
* H2: n odd, 11 ≤ n, with the bound 3m - 4 for all odd levels 9 ≤ m < n, and a slot with at most the
  average number of changes.  Open.
* Proved here: the averaging, the restriction to 3n - 3 points and the strong induction.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ (d : Fin 24 → Fin 24 → ℕ) (b : Fin 24 → ℕ → Bool),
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
    (∀ x, ((Finset.range 17).filter (fun t => b x t ≠ b x (t + 1))).card = 7) →
    (∀ t < 17, 7 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < 17, ∀ s : Bool, (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card ≤ 7) →
    (∀ t < 17, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ 7, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    (∃ t < 17, (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card ≤ 9) →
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
      (∀ x, ((Finset.range (2 * m - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = m - 2)
  ∀ {n K N : ℕ}, 11 ≤ n → Odd n → K = 2 * n - 1 → N = 3 * n - 3 →
    (∀ m M, 9 ≤ m → m < n → Odd m → 3 * m - 4 < M → ∀ d b, ¬ cfg m M d b) →
    ∀ (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool), cfg n N d b →
    (∀ t < K, n - 2 < (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card) →
    (∀ t < K, ∀ s : Bool, (Finset.univ.filter (fun x => b x t = s ∧ b x (t + 1) = !s)).card
      ≤ n - 2) →
    (∀ t < K, ∃ x y, b x t = true ∧ b x (t + 1) = false ∧ b y t = false ∧ b y (t + 1) = true ∧
      ∀ i ≤ n - 2, b y (t + 2 + 2 * i) = !(b x (t + 2 + 2 * i))) →
    (∃ t < K, K * (Finset.univ.filter (fun x => b x t ≠ b x (t + 1))).card ≤ (n - 2) * N) →
    False

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1 (slot_free same_way opposite light)

theorem main : H1 → H2 → OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1.H3 := by
  intro h1 h2
  have key : ∀ n, 9 ≤ n → Odd n → ∀ M, 3 * n - 4 < M →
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
      (∀ x, ((Finset.range (2 * n - 1)).filter (fun t => b x t ≠ b x (t + 1))).card = n - 2) → False := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hn on M hM d' b' hc
    obtain ⟨bd', rev', tri', anti', isl', fit', gr'⟩ := hc
    obtain ⟨N, hN⟩ : ∃ N, N = 3 * n - 3 := ⟨_, rfl⟩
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
    have c1 : (n - 1).choose (n - 2) = n - 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      simpa using Nat.choose_succ_self_right m
    have c2 : (n - 2).choose (n - 2 - 1) = n - 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      simpa using Nat.choose_succ_self_right m
    have heavy : ∀ t < 2 * n - 1, n - 2 <
        (Finset.univ.filter (fun x => b' (e x) t ≠ b' (e x) (t + 1))).card := by
      intro t ht
      have := slot_free (by omega) rfl (fun i j => d' (e i) (e j)) (fun i => b' (e i))
        rev anti isl fit gr t ht
      rw [c1] at this
      omega
    have same := fun t (ht : t < 2 * n - 1) (s : Bool) => same_way (by omega) rfl
      (fun i j => d' (e i) (e j)) (fun i => b' (e i)) rev anti isl fit gr t ht s
    have opp := fun t (ht : t < 2 * n - 1) => opposite (by omega) rfl
      (fun i j => d' (e i) (e j)) (fun i => b' (e i)) rev anti isl fit gr t ht
      (by rw [c2]; exact heavy t ht)
    rw [c2] at same
    obtain ⟨t, ht, hl⟩ := light (by omega) (fun i => b' (e i)) gr
    rcases Nat.eq_or_lt_of_le hn with h9 | h10
    · subst h9
      obtain rfl : N = 24 := by omega
      refine h1 (fun i j => d' (e i) (e j)) (fun i => b' (e i)) bd rev tri anti isl fit gr
        heavy same opp ⟨t, ht, ?_⟩
      have hl' : 17 * (Finset.univ.filter
        (fun x => b' (e x) t ≠ b' (e x) (t + 1))).card ≤ 7 * 24 := hl
      omega
    · have h11 : 11 ≤ n := by
        obtain ⟨k, rfl⟩ := on
        omega
      exact h2 h11 on rfl hN (fun m M hm hmn om hM d b hc => ih m hmn hm om M hM d b hc)
        (fun i j => d' (e i) (e j)) (fun i => b' (e i))
        ⟨bd, rev, tri, anti, isl, fit, gr⟩ heavy same opp ⟨t, ht, hl⟩
  intro n K N hn on hK hN d b bd rev tri anti isl fit gr _ _ _
  subst hK
  exact key n hn on N (by omega) d b ⟨bd, rev, tri, anti, isl, fit, gr⟩

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H3_R1
