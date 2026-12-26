import OMAReductions.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H2_R1

open OeisA160324 Finset
open OeisA160324 Finset
open Finset
open Finset
open Finset
open OeisA160324

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → p.Prime → 2≤e → 3838<p^e → ∀ v<7*(p^e)^2,
    (∀ u<v, OeisA160324.a u<p^e) → p^e<OeisA160324.a v →
      ∃ n, v<n ∧ OeisA160324.a n=p^e

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → p.Prime → 2≤e → 3838<p^e → ∀ v<7*(p^e)^2,
    (∀ u<v, OeisA160324.a u<p^e) → p^e<OeisA160324.a v →
      ∃ n, v<n ∧ OeisA160324.a n=p^e

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_OeisA160324_conjecture3_R1_H2_R1_H1_R1_H2_R1
