import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib.Tactic

/-!
# Independent sieve intervals for the four forward slopes

Each interval advances all four trajectories through the strict-prime queries
in its numerical range. Adjacent intervals use the same boundary rank. The
registered forward map and targets are due to @Wrosoly, building on the
counterexample of Khai-Hoan Nguyen-Dang to Zhi-Wei Sun's conjecture.
-/

namespace OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1

/-- Certify the trajectory phase with prime arguments from 0 through 213908688. -/
def H1 : Prop :=
  Nat.primeCounting' 213908688 = 11805223 ∧
  (∀ k : ℕ, 16 ≤ k → k ≤ 19 →
    (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 11737173 | _ => 11408567) ≤
      ((fun a : ℕ => max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1)))^[(match k with | 16 => 183 | 17 => 169 | 18 => 45 | _ => 18)]) 1)

/-- Certify the trajectory phase with prime arguments from 213908689 through 355465908. -/
def H2 : Prop :=
  Nat.primeCounting' 213908688 = 11805223 →
  Nat.primeCounting' 355465908 = 19081210 ∧
  (∀ k : ℕ, 16 ≤ k → k ≤ 19 →
    (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 13035617 | _ => 19020823) ≤
      ((fun a : ℕ => max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1)))^[(match k with | 16 => 0 | 17 => 0 | 18 => 189 | _ => 11)]) (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 11737173 | _ => 11408567))

/-- Certify the trajectory phase with prime arguments from 355465909 through 478148832. -/
def H3 : Prop :=
  Nat.primeCounting' 355465908 = 19081210 →
  Nat.primeCounting' 478148832 = 25263641 ∧
  (∀ k : ℕ, 16 ≤ k → k ≤ 19 →
    (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 13035617 | _ => 25243931) ≤
      ((fun a : ℕ => max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1)))^[(match k with | 16 => 0 | 17 => 0 | 18 => 0 | _ => 14)]) (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 13035617 | _ => 19020823))

/-- Certify the trajectory phase with prime arguments from 478148833 through 590237533. -/
def H4 : Prop :=
  Nat.primeCounting' 478148832 = 25263641 →
  (∀ k : ℕ, 16 ≤ k → k ≤ 19 →
    (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 13035617 | _ => 30841311) ≤
      ((fun a : ℕ => max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1)))^[(match k with | 16 => 0 | 17 => 0 | 18 => 0 | _ => 188)]) (match k with | 16 => 1868322 | 17 => 5439831 | 18 => 13035617 | _ => 25243931))

theorem join_steps {f : ℕ → ℕ} (mono : Monotone f) {n m a b c : ℕ}
    (first : b ≤ f^[n] a) (second : c ≤ f^[m] b) : c ≤ f^[n+m] a := by
  rw [Nat.add_comm n m, Function.iterate_add_apply]
  exact second.trans ((mono.iterate m) first)

theorem extend_steps {f : ℕ → ℕ} (grow : ∀ a, a ≤ f a) {target first n : ℕ}
    (length : n ≤ 850) (path : target ≤ f^[n] first) : target ≤ f^[850] first := by
  have extend : ∀ a j, f^[n] a ≤ f^[n+j] a := by
    intro a j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Nat.add_succ, Function.iterate_succ_apply']
      exact ih.trans (grow _)
  have reach := extend first (850-n)
  rw [Nat.add_sub_of_le length] at reach
  exact path.trans reach

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1 := by
  intro h1 h2 h3 h4
  obtain ⟨anchor1, first⟩ := h1
  obtain ⟨anchor2, second⟩ := h2 anchor1
  obtain ⟨anchor3, third⟩ := h3 anchor2
  have fourth := h4 anchor3
  let f (k a : ℕ) := max a (min 1748116320732 (Nat.primeCounting' (k * (a + 1322164) - 20868473) + 1))
  have mono (k : ℕ) : Monotone (f k) := by
    intro a b hab
    apply max_le_max hab
    apply min_le_min_left
    exact Nat.succ_le_succ (Nat.monotone_primeCounting'
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left k (Nat.add_le_add_right hab 1322164)) 20868473))
  have grow (k a : ℕ) : a ≤ f k a := le_max_left _ _
  intro k lo hi
  interval_cases k
  · have p1 : 1868322 ≤ (f 16)^[183] 1 :=
      first 16 (by decide) (by decide)
    have p2 : 1868322 ≤ (f 16)^[183] 1 :=
      join_steps (n := 183) (m := 0) (mono 16) p1 (second 16 (by decide) (by decide))
    have p3 : 1868322 ≤ (f 16)^[183] 1 :=
      join_steps (n := 183) (m := 0) (mono 16) p2 (third 16 (by decide) (by decide))
    have p4 : 1868322 ≤ (f 16)^[183] 1 :=
      join_steps (n := 183) (m := 0) (mono 16) p3 (fourth 16 (by decide) (by decide))
    exact extend_steps (grow 16) (by decide : 183 ≤ 850) p4
  · have p1 : 5439831 ≤ (f 17)^[169] 1 :=
      first 17 (by decide) (by decide)
    have p2 : 5439831 ≤ (f 17)^[169] 1 :=
      join_steps (n := 169) (m := 0) (mono 17) p1 (second 17 (by decide) (by decide))
    have p3 : 5439831 ≤ (f 17)^[169] 1 :=
      join_steps (n := 169) (m := 0) (mono 17) p2 (third 17 (by decide) (by decide))
    have p4 : 5439831 ≤ (f 17)^[169] 1 :=
      join_steps (n := 169) (m := 0) (mono 17) p3 (fourth 17 (by decide) (by decide))
    exact extend_steps (grow 17) (by decide : 169 ≤ 850) p4
  · have p1 : 11737173 ≤ (f 18)^[45] 1 :=
      first 18 (by decide) (by decide)
    have p2 : 13035617 ≤ (f 18)^[234] 1 :=
      join_steps (n := 45) (m := 189) (mono 18) p1 (second 18 (by decide) (by decide))
    have p3 : 13035617 ≤ (f 18)^[234] 1 :=
      join_steps (n := 234) (m := 0) (mono 18) p2 (third 18 (by decide) (by decide))
    have p4 : 13035617 ≤ (f 18)^[234] 1 :=
      join_steps (n := 234) (m := 0) (mono 18) p3 (fourth 18 (by decide) (by decide))
    exact extend_steps (grow 18) (by decide : 234 ≤ 850) p4
  · have p1 : 11408567 ≤ (f 19)^[18] 1 :=
      first 19 (by decide) (by decide)
    have p2 : 19020823 ≤ (f 19)^[29] 1 :=
      join_steps (n := 18) (m := 11) (mono 19) p1 (second 19 (by decide) (by decide))
    have p3 : 25243931 ≤ (f 19)^[43] 1 :=
      join_steps (n := 29) (m := 14) (mono 19) p2 (third 19 (by decide) (by decide))
    have p4 : 30841311 ≤ (f 19)^[231] 1 :=
      join_steps (n := 43) (m := 188) (mono 19) p3 (fourth 19 (by decide) (by decide))
    exact extend_steps (grow 19) (by decide : 231 ≤ 850) p4

end OMA.R_OeisA247824_conjecture_2_R2_H2_R1_H1_R1
