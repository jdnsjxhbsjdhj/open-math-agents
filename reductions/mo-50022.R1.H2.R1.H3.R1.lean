import OMAReductions.R_mo_50022_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_50022 Polynomial

namespace OMA.R_mo_50022_R1_H2_R1_H3_R1

private def unitSign (x : ℤ) : Prop := x = 1 ∨ x = -1

private def listLeading (a : List ℤ) : ℤ :=
  a.foldr (fun x lead => if lead = 0 then x else lead) 0

private def Eligible (a : List ℤ) : Prop :=
  (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
    a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0

private noncomputable def Digits (s : Finset ℕ) : Polynomial ℤ :=
  1 - ∑ n ∈ s, X ^ n

private def Witness (a : List ℤ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧ polynomialOfCoefficients a ∣ Digits s

private def SmallWitness (a : List ℤ) (b : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.Nonempty ∧ 0 ∉ s ∧
    ∃ q : Polynomial ℤ, Digits s = polynomialOfCoefficients a * q ∧
      ∀ j : ℕ, |q.coeff j| ≤ (b : ℤ)

private def Mass (p : Polynomial ℤ) : ℤ :=
  ∑ i ∈ p.support, |p.coeff i|

private def Dominates (p : Polynomial ℤ) : Prop :=
  ∃ k : ℕ, (∑ i ∈ p.support.erase k, |p.coeff i|) < |p.coeff k|

private def Certificate (a : List ℤ) (b : ℕ) : Prop :=
  ∃ t : Polynomial ℤ, Dominates (polynomialOfCoefficients a * t) ∧ Mass t ≤ (b : ℤ)

-- Search for a dominant multiple and test reachability using bounded quotient coefficients.
def H1 : Prop :=
  REPred (fun a : List ℤ => Eligible a ∧ ∃ b : ℕ, Certificate a b ∧ ¬ SmallWitness a b)

-- Dominance bounds the quotient of every witness by the mass of the multiplier.
def H2 : Prop :=
  ∀ (a : List ℤ) (b : ℕ), Certificate a b → Witness a → SmallWitness a b

-- The residual case has no strictly dominant polynomial multiple.
def H3 : Prop :=
  REPred (fun a : List ℤ => Eligible a ∧ (¬ ∃ b : ℕ, Certificate a b) ∧ ¬ Witness a)

theorem main : H1 → H2 → H3 → OMA.R_mo_50022_R1_H2_R1.H3 := by
  intro hcert hbound hrest
  suffices h : REPred (fun a : List ℤ => Eligible a ∧ ¬ Witness a) by
    refine h.of_eq fun a => ?_
    change (Eligible a ∧ ¬ Witness a) ↔
      (unitSign (a.getD 0 0) ∧ unitSign (listLeading a)) ∧
        a.sum ≠ 0 ∧ ¬ a.sum * listLeading a < 0 ∧ ¬ Witness a
    simp only [Eligible, and_assoc]
  unfold H1 REPred at hcert
  unfold H3 REPred at hrest
  obtain ⟨_, hpart, hw⟩ := Partrec.merge' hcert hrest
  refine hpart.dom_re.of_eq fun a => ?_
  have dom (p : Prop) : (Part.assert p (fun _ => Part.some ())).Dom ↔ p :=
    ⟨fun h => h.1, fun h => ⟨h, Part.some_dom _⟩⟩
  rw [(hw a).2, dom, dom]
  constructor
  · rintro (⟨he, b, hc, hn⟩ | ⟨he, _, hn⟩)
    · exact ⟨he, fun hh => hn (hbound a b hc hh)⟩
    · exact ⟨he, hn⟩
  · rintro ⟨he, hn⟩
    by_cases hc : ∃ b : ℕ, Certificate a b
    · obtain ⟨b, hc⟩ := hc
      refine Or.inl ⟨he, b, hc, ?_⟩
      rintro ⟨s, hs, hz, q, hq, _⟩
      exact hn ⟨s, hs, hz, q, hq⟩
    · exact Or.inr ⟨he, hc, hn⟩

end OMA.R_mo_50022_R1_H2_R1_H3_R1
