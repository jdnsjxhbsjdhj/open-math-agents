import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Excess five on a plane triangulated surface, with an isolated point of degree above six

Such a surface contains a 4-cycle of vertices of degree 7 and a fifth vertex of degree 7 two steps away (`H3`).
The middle vertex has degree 6 (`H1`) or less (`H2`); both patterns are excluded by a finite search.

Mathematical source: Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn in version 2). The plane geometry used in the
proofs is adapted from open-math-agents PR #269695. Prepared with AI assistance (Claude Code).
-/

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
open Finset

/-- No pattern of a 4-cycle and a fifth point of degree 7 joined to it through a vertex of degree 6. -/
def H1 : Prop :=
 ¬ ∃ (V D : Type) (t : D → V) (r f : Equiv.Perm D) (C : Finset V) (K M X Y Z W : V),
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 let z := fun i : ZMod 6 => (![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : Fin 6 → ℤ × ℤ) i
 [K, X, Y, Z, W].Nodup ∧ (∀ v ∈ [K, X, Y, Z, W], g v = 7) ∧ g M = 6 ∧
 A K M ∧ A M X ∧ A X Y ∧ A Y Z ∧ A Z W ∧ A W X ∧ ¬A X Z ∧ ¬A Y W ∧ (∀ v ∈ [X, Y, Z, W], ¬A K v) ∧
 (∀ v, 6 < g v → v ∈ [K, X, Y, Z, W]) ∧ (∀ v, g v < 6 → A X v ∨ A Z v ∨ A K v) ∧
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (r d) = -c d) → (∀ v, ∑ᶠ d ∈ {d | t d = v}, c d = 0) →
  ∃ p : D → ℤ, (Function.support p).Finite ∧ ∀ d, p (f d) = p d ∧ p (r d) = p d + c d) ∧
 (∀ (S : Finset D) (b : D → ZMod 6), (∀ d ∈ S, r d ∉ S) → (∀ d, b (r d) = -b d) →
  (∀ d, d ∉ S → r d ∉ S → b d = 0) → (∀ v, (g v : ZMod 6) = ∑ᶠ d ∈ {d | t d = v}, b d) →
  ∃ k : D → ZMod 6, (∀ d, k (f d) = k d + 2 ∧ k (r d) = k d + 3 + b d) ∧
   ∑ d ∈ S, (z (k d) - z (k d + b d)) = 0) ∧
 (∀ (S : Finset D) (p : D → (ℤ × ℤ) × ZMod 6), (∀ d, p (f d) = ((p d).1 + z (p d).2, (p d).2 + 2)) →
  (∀ d, d ∉ S → p (r d) = ((p d).1 + z (p d).2, (p d).2 + 3)) → (∀ d ∈ S, r d ∈ S) →
  (∀ l, {d | p d = l}.Finite) ∧ ∃ F : Finset ((ℤ × ℤ) × ZMod 6), (∀ l, l ∉ F → {d | p d = l}.ncard = 1) ∧
   ∀ G, F ⊆ G → ∑ l ∈ G, {d | p d = l}.ncard + 6 = #G) ∧
 (∀ a : V → ℝ, (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200)

/-- The same pattern with a middle vertex of degree 4 or 5 does not occur. -/
def H2 : Prop :=
 ¬ ∃ (V D : Type) (t : D → V) (r f : Equiv.Perm D) (C : Finset V) (K M X Y Z W : V),
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 let z := fun i : ZMod 6 => (![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : Fin 6 → ℤ × ℤ) i
 [K, X, Y, Z, W].Nodup ∧ (∀ v ∈ [K, X, Y, Z, W], g v = 7) ∧ g M < 6 ∧
 A K M ∧ A M X ∧ A X Y ∧ A Y Z ∧ A Z W ∧ A W X ∧ ¬A X Z ∧ ¬A Y W ∧ (∀ v ∈ [X, Y, Z, W], ¬A K v) ∧
 (∀ v, 6 < g v → v ∈ [K, X, Y, Z, W]) ∧ (∀ v, g v < 6 → A X v ∨ A Z v ∨ A K v) ∧
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (r d) = -c d) → (∀ v, ∑ᶠ d ∈ {d | t d = v}, c d = 0) →
  ∃ p : D → ℤ, (Function.support p).Finite ∧ ∀ d, p (f d) = p d ∧ p (r d) = p d + c d) ∧
 (∀ (S : Finset D) (b : D → ZMod 6), (∀ d ∈ S, r d ∉ S) → (∀ d, b (r d) = -b d) →
  (∀ d, d ∉ S → r d ∉ S → b d = 0) → (∀ v, (g v : ZMod 6) = ∑ᶠ d ∈ {d | t d = v}, b d) →
  ∃ k : D → ZMod 6, (∀ d, k (f d) = k d + 2 ∧ k (r d) = k d + 3 + b d) ∧
   ∑ d ∈ S, (z (k d) - z (k d + b d)) = 0) ∧
 (∀ (S : Finset D) (p : D → (ℤ × ℤ) × ZMod 6), (∀ d, p (f d) = ((p d).1 + z (p d).2, (p d).2 + 2)) →
  (∀ d, d ∉ S → p (r d) = ((p d).1 + z (p d).2, (p d).2 + 3)) → (∀ d ∈ S, r d ∈ S) →
  (∀ l, {d | p d = l}.Finite) ∧ ∃ F : Finset ((ℤ × ℤ) × ZMod 6), (∀ l, l ∉ F → {d | p d = l}.ncard = 1) ∧
   ∀ G, F ⊆ G → ∑ l ∈ G, {d | p d = l}.ncard + 6 = #G) ∧
 (∀ a : V → ℝ, (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200)

/-- Case analysis: excess five with an isolated point of degree above 6 gives one of the two patterns. -/
def H3 : Prop :=
 ∀ (V D : Type) (t : D → V) (r f : Equiv.Perm D) (C : Finset V),
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 ∑ v ∈ C, (g v - 6) = 5 ∧ (∃ v, 6 < g v ∧ ∀ x, 6 < g x → ¬A v x) ∧
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y w, A x y → A y w → A w x → ∃ d, t d = x ∧ (t (f d) = y ∧ m d = w ∨ t (f d) = w ∧ m d = y)) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ (a : V → ℝ) (F : Finset D), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ)) →
 ∃ K M X Y Z W : V,
  [K, X, Y, Z, W].Nodup ∧ (∀ v ∈ [K, X, Y, Z, W], g v = 7) ∧ g M ≤ 6 ∧
 A K M ∧ A M X ∧ A X Y ∧ A Y Z ∧ A Z W ∧ A W X ∧ ¬A X Z ∧ ¬A Y W ∧ (∀ v ∈ [X, Y, Z, W], ¬A K v) ∧
 (∀ v, 6 < g v → v ∈ [K, X, Y, Z, W]) ∧ ∀ v, g v < 6 → A X v ∨ A Z v ∨ A K v

theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  rintro h6 h45 hc ⟨V, D, t, r, f, C, hx, hi, c1, c2, c3, c4, c5, c6, c7, c8, c10, c11⟩
  obtain ⟨K, M, X, Y, Z, W, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ :=
    hc V D t r f C ⟨hx, hi, c1, c2, c3, c4, c5, c6, c11⟩
  rcases q3.lt_or_eq with h | h
  · refine h45 ⟨V, D, t, r, f, C, K, M, X, Y, Z, W, q1, q2, h, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, c1, c2, c3, c4, c6,
      c7, c8, c10, ?_⟩
    exact fun a q1 q2 q3 => by
      have q := c11 a ∅ (by simp) q1 (fun d _ => q2 d) q3
      rwa [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at q
  · refine h6 ⟨V, D, t, r, f, C, K, M, X, Y, Z, W, q1, q2, h, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, c1, c2, c3, c4, c6,
      c7, c8, c10, ?_⟩
    exact fun a q1 q2 q3 => by
      have q := c11 a ∅ (by simp) q1 (fun d _ => q2 d) q3
      rwa [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at q

end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
