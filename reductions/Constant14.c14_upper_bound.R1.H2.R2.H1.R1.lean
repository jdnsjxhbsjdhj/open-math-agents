import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2
import Mathlib

/-!
Reduction Constant14.c14_upper_bound.R1.H2.R2.H1.R1

The parent step asks for one object that is at the same time a small Turing machine and a carrier
of the arithmetized provability theory of ZFC. This reduction separates the two tasks. The link is
one explicit first-order set-theoretic sentence N, which says that no set-sized structure (A, E)
is a model of ZFC. Definability over (A, E) is expressed without any coding of formulas: C is a
family of subsets of S = A^omega that contains the equality and membership relations between two
coordinates and is closed under the Sheffer stroke and under cylindrification. The replacement
schema is then one single statement about the members of C; it is stated for total functional
relations, exactly as in Axiom.replacementSchema. Separation follows from it (map every element that
fails the test to one fixed element that passes it, or use the empty set, which the infinity clause
provides), so it is not listed separately.
In N, e x y E says that the pair (x, y) is in E, and r x y X f S says that the assignment f with
coordinates 0 and 1 changed to x and y is in X. D says that E is a relation on A, that S = A^omega and
that C is a cylindric family as above. Z lists extensionality, pairing, union, power set, infinity,
foundation and choice. R is replacement.

- H1: the provability package (D1)-(D3), with primitive recursive self-instantiation codes, whose
  inconsistency statement implies N in ZFC (internal soundness theorem). No Turing machine occurs.
- H2: a binary Turing machine with at most 230 states that halts only if ZFC is inconsistent, and
  for which ZFC proves that N implies halting (Glazer 2026). No provability predicate, no
  derivability condition, no diagonalization and no tape invariant occurs.

Inside main we prove: a machine that halts only if ZFC is inconsistent has the head-relative tape
invariant that the parent step asks for (reachable configurations, or the trivial invariant when
ZFC is inconsistent), and the two ZFC implications compose.

-- Credit: @bigdegenenergy
-/

namespace OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory

open private blank_tape_nth write_move_nth provable_imp_trans
  from OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R2

/-- Reachable configurations give the tape invariant of the parent step. -/
private lemma invariant_of_halting {n : ℕ} [NeZero n]
    (M₀ : BusyBeaver.Machine (Fin 2) (Fin n)) (C : Prop) (h : M₀.IsHalting → C) :
    ∃ I : ℕ → (ℤ → Fin 2) → Prop,
      I 0 (fun _ => 0) ∧
      (∀ (q : Fin n) w, I q.val w →
        let t := Constant14.transitionCode M₀ q (w 0)
        I t.1 (fun j => Function.update w 0 (Fin.ofNat 2 t.2.1) (j + (t.2.2 : ℤ) - 1))) ∧
      (∀ w, I n w → C) := by
  by_cases hC : C
  · exact ⟨fun _ _ => True, trivial, fun _ _ _ => trivial, fun _ _ => hC⟩
  have hrun : ∀ m, M₀.multiStep (BusyBeaver.Machine.init []) m ≠ none := by
    intro m hm
    cases m with
    | zero => simp [BusyBeaver.Machine.multiStep_zero] at hm
    | succ m =>
      exact hC (h ((BusyBeaver.Machine.isHalting_iff_exists_haltsAt M₀).mpr ⟨m, hm⟩))
  refine ⟨fun t w => ∃ (m : ℕ) (q : Fin n) (T : Tape (Fin 2)),
    M₀.multiStep (BusyBeaver.Machine.init []) m = some ⟨some q, T⟩ ∧ t = q.val ∧ w = T.nth,
    ⟨0, default, _, rfl, (Nat.zero_mod n).symm, blank_tape_nth.symm⟩, ?_, ?_⟩
  · rintro q w ⟨m, q', T, hm, hq, rfl⟩
    obtain rfl : q = q' := Fin.ext hq
    have hT0 : T.nth 0 = T.1 := rfl
    have hs := BusyBeaver.Machine.multiStep_succ M₀ (BusyBeaver.Machine.init []) m
    rw [hm, Option.bind_some] at hs
    rcases hMq : M₀ q T.1 with _ | ⟨_ | q₁, sym, dir⟩
    · exact absurd (hs.trans (by simp [BusyBeaver.Machine.step, hMq])) (hrun (m + 1))
    · have h1 : M₀.multiStep (BusyBeaver.Machine.init []) (m + 1) =
          some ⟨none, (T.write sym).move dir⟩ :=
        hs.trans (by simp [BusyBeaver.Machine.step, hMq])
      refine absurd ?_ (hrun (m + 1 + 1))
      rw [BusyBeaver.Machine.multiStep_succ, h1, Option.bind_some]
      rfl
    · refine ⟨m + 1, q₁, (T.write sym).move dir,
        hs.trans (by simp [BusyBeaver.Machine.step, hMq]), ?_, ?_⟩
      · rw [hT0]; unfold Constant14.transitionCode; rw [hMq]; rfl
      · rw [write_move_nth T sym dir, hT0]; unfold Constant14.transitionCode; rw [hMq]
  · rintro w ⟨m, q, T, hm, hq, -⟩
    exact absurd hq (Nat.ne_of_gt q.isLt)

/-- Machine-free provability package for ZFC. Its inconsistency statement refutes in ZFC every
set-sized model (A, E) of ZFC, where C is a cylindric family of definable subsets of A^omega. -/
def H1 : Prop :=
  let v := value.dfn
  let W := isω
  let K := Constant14.numeral
  let e : Semisentence ℒₛₑₜ 3 := f“x y E. !kpair.dfn x y ∈ E”
  let r : Semisentence ℒₛₑₜ 5 := f“x y X f S. ∃ g ∈ X, g ∈ S ∧ !v g (!(K 0)) = x ∧
   !v g (!(K 1)) = y ∧ ∀ j ∈ !W, j ≠ !(K 0) → j ≠ !(K 1) → !v g j = !v f j”
  let D : Semisentence ℒₛₑₜ 4 := f“A E S C. E ⊆ !prod.dfn A A ∧ S = !function.dfn A (!W) ∧
   (∀ i ∈ !W, ∀ j ∈ !W, (∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !v f i = !v f j) ∧
   ∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !e (!v f i) (!v f j) E) ∧
   (∀ X ∈ C, ∀ Y ∈ C, ∃ Z ∈ C, ∀ f ∈ S, f ∈ Z ↔ ¬(f ∈ X ∧ f ∈ Y)) ∧
   ∀ X ∈ C, ∀ i ∈ !W, ∃ Y ∈ C, ∀ f ∈ S, f ∈ Y ↔ ∃ g ∈ X, g ∈ S ∧
   ∀ j ∈ !W, j ≠ i → !v g j = !v f j”
  let Z : Semisentence ℒₛₑₜ 2 := “A E. (∀ x ∈ A, ∀ y ∈ A, (∀ z, !e z x E ↔ !e z y E) → x = y) ∧
   (∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, ∀ t, !e t z E ↔ t = x ∨ t = y) ∧
   (∀ x ∈ A, ∃ y ∈ A, ∀ z, !e z y E ↔ ∃ t, !e t x E ∧ !e z t E) ∧
   (∀ x ∈ A, ∃ y ∈ A, ∀ z ∈ A, !e z y E ↔ ∀ t, !e t z E → !e t x E) ∧
   (∃ I ∈ A, (∃ x, !e x I E ∧ ∀ z, ¬!e z x E) ∧ ∀ x, !e x I E →
   ∀ y ∈ A, (∀ z, !e z y E ↔ z = x ∨ !e z x E) → !e y I E) ∧
   (∀ x t, !e t x E → ∃ y, !e y x E ∧ ∀ z, !e z x E → ¬!e z y E) ∧
   ∀ F ∈ A, (∀ x, !e x F E → ∃ y, !e y x E) →
   (∀ x y z, !e x F E → !e y F E → !e z x E → !e z y E → x = y) →
   ∃ c ∈ A, ∀ x, !e x F E → ∃! y, !e y c E ∧ !e y x E”
  let R : Semisentence ℒₛₑₜ 4 := “A E S C. ∀ X ∈ C, ∀ f ∈ S,
   (∀ x ∈ A, ∃! y, y ∈ A ∧ !r x y X f S) →
   ∀ a ∈ A, ∃ b ∈ A, ∀ y ∈ A, !e y b E ↔ ∃ x, !e x a E ∧ !r x y X f S”
  let N : SetTheorySentence := “∀ A E S C, !D A E S C → !R A E S C → ¬!Z A E”
  let T := Entailment.Provable 𝗭𝗙𝗖
  ∃ (code : SetTheorySentence → ℕ) (idx : SetTheorySemisentence 1 → ℕ)
    (f : ℕ → ℕ) (P : SetTheorySemisentence 1),
    Primrec f ∧
    (∀ Q, code (∃¹ (K (idx Q) ⋏ Q)) = f (idx Q)) ∧
    (let B := fun a => ∃¹ (K (code a) ⋏ P)
     (∀ a, T a → T (B a)) ∧
     (∀ a b, T (B (a 🡒 b) 🡒 (B a 🡒 B b))) ∧
     (∀ a, T (B a 🡒 B (B a))) ∧
     T (B ⊥ 🡒 N))

/-- A binary machine with at most 230 states that halts only if ZFC is inconsistent, and that ZFC
proves to halt if no set-sized structure is a model of ZFC. -/
def H2 : Prop :=
  let v := value.dfn
  let W := isω
  let K := Constant14.numeral
  let e : Semisentence ℒₛₑₜ 3 := f“x y E. !kpair.dfn x y ∈ E”
  let r : Semisentence ℒₛₑₜ 5 := f“x y X f S. ∃ g ∈ X, g ∈ S ∧ !v g (!(K 0)) = x ∧
   !v g (!(K 1)) = y ∧ ∀ j ∈ !W, j ≠ !(K 0) → j ≠ !(K 1) → !v g j = !v f j”
  let D : Semisentence ℒₛₑₜ 4 := f“A E S C. E ⊆ !prod.dfn A A ∧ S = !function.dfn A (!W) ∧
   (∀ i ∈ !W, ∀ j ∈ !W, (∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !v f i = !v f j) ∧
   ∃ X ∈ C, ∀ f ∈ S, f ∈ X ↔ !e (!v f i) (!v f j) E) ∧
   (∀ X ∈ C, ∀ Y ∈ C, ∃ Z ∈ C, ∀ f ∈ S, f ∈ Z ↔ ¬(f ∈ X ∧ f ∈ Y)) ∧
   ∀ X ∈ C, ∀ i ∈ !W, ∃ Y ∈ C, ∀ f ∈ S, f ∈ Y ↔ ∃ g ∈ X, g ∈ S ∧
   ∀ j ∈ !W, j ≠ i → !v g j = !v f j”
  let Z : Semisentence ℒₛₑₜ 2 := “A E. (∀ x ∈ A, ∀ y ∈ A, (∀ z, !e z x E ↔ !e z y E) → x = y) ∧
   (∀ x ∈ A, ∀ y ∈ A, ∃ z ∈ A, ∀ t, !e t z E ↔ t = x ∨ t = y) ∧
   (∀ x ∈ A, ∃ y ∈ A, ∀ z, !e z y E ↔ ∃ t, !e t x E ∧ !e z t E) ∧
   (∀ x ∈ A, ∃ y ∈ A, ∀ z ∈ A, !e z y E ↔ ∀ t, !e t z E → !e t x E) ∧
   (∃ I ∈ A, (∃ x, !e x I E ∧ ∀ z, ¬!e z x E) ∧ ∀ x, !e x I E →
   ∀ y ∈ A, (∀ z, !e z y E ↔ z = x ∨ !e z x E) → !e y I E) ∧
   (∀ x t, !e t x E → ∃ y, !e y x E ∧ ∀ z, !e z x E → ¬!e z y E) ∧
   ∀ F ∈ A, (∀ x, !e x F E → ∃ y, !e y x E) →
   (∀ x y z, !e x F E → !e y F E → !e z x E → !e z y E → x = y) →
   ∃ c ∈ A, ∀ x, !e x F E → ∃! y, !e y c E ∧ !e y x E”
  let R : Semisentence ℒₛₑₜ 4 := “A E S C. ∀ X ∈ C, ∀ f ∈ S,
   (∀ x ∈ A, ∃! y, y ∈ A ∧ !r x y X f S) →
   ∀ a ∈ A, ∃ b ∈ A, ∀ y ∈ A, !e y b E ↔ ∃ x, !e x a E ∧ !r x y X f S”
  let N : SetTheorySentence := “∀ A E S C, !D A E S C → !R A E S C → ¬!Z A E”
  ∃ n ≤ 230, ∃ _ : NeZero n, ∃ M₀ : BusyBeaver.Machine (Fin 2) (Fin n),
    (M₀.IsHalting → Entailment.Provable 𝗭𝗙𝗖 ⊥) ∧
    Entailment.Provable 𝗭𝗙𝗖 (N 🡒 Constant14.halts M₀)

theorem main : H1 → H2 → OMA.R_Constant14_c14_upper_bound_R1_H2_R2.H1 := by
  intro h1 h2
  obtain ⟨code, idx, f, P, hf, hd, hD1, hD2, hD3, hN⟩ := h1
  obtain ⟨n, hn, hz, M₀, hH, hM⟩ := h2
  exact ⟨n, hn, hz, M₀, invariant_of_halting M₀ _ hH, code, idx, f, P, hf, hd, hD1, hD2, hD3,
    provable_imp_trans hN hM⟩

end OMA.R_Constant14_c14_upper_bound_R1_H2_R2_H1_R1
