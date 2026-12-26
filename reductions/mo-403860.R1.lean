import OMAStatements.S_mo_403860
import Mathlib

-- Credit: @bigdegenenergy
/-!
Normalization and TM2 conditional dispatch reduction for mo-403860

We decompose the polynomial-time +1 bipartite matching construction into three
independent components:
- H1 (classical, in P): polynomial-time normalization via bipartite matching and
  cycle detection, handling all non-square, zero-matching, empty, and unique-matching
  instances directly and reducing remaining instances to square matrices of size
  n >= 2 with true diagonal and at least 2 perfect matchings.
- H2 (combinatorial core): polynomial-time +1 construction restricted to square
  matrices of size n >= 2 with true main diagonal and at least 2 perfect matchings.
- H3 (TM2 infrastructure): closure of TM2ComputableInPolyTime under 1-bit tagged
  conditional composition.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1

def H1 : Prop :=
  ∃ norm : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id norm) ∧
    ∀ (l r : ℕ) (A : Fin l → Fin r → Bool),
      (∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        norm (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
      (∃ (n : ℕ) (A' : Fin n → Fin n → Bool),
        2 ≤ n ∧ (∀ i : Fin n, A' i i = true) ∧ 2 ≤ matchings A' ∧
        norm (encode A) = true :: encode A' ∧ matchings A' = matchings A)

def H2 : Prop :=
  ∃ step : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id step) ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → Bool),
      2 ≤ n → (∀ i : Fin n, A i i = true) → 2 ≤ matchings A →
      ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        step (encode A) = encode B ∧ matchings B = matchings A + 1

def H3 : Prop :=
  ∀ (norm step : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime id id norm) →
    Nonempty (Turing.TM2ComputableInPolyTime id id step) →
    Nonempty (Turing.TM2ComputableInPolyTime id id
      (fun s : List Bool =>
        match norm s with
        | false :: rest => rest
        | true :: rest => step rest
        | [] => []))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_403860.main := by
  rintro ⟨norm, hnorm_tm, hnorm_spec⟩ ⟨step, hstep_tm, hstep_spec⟩ hcomp
  refine ⟨fun s =>
    match norm s with
    | false :: rest => rest
    | true :: rest => step rest
    | [] => [], hcomp norm step hnorm_tm hstep_tm, ?_⟩
  intro l r A
  rcases hnorm_spec l r A with
    ⟨l', r', B, hnorm_eq, hm⟩ | ⟨n, A', hn, hdiag, hm2, hnorm_eq, hm⟩
  · refine ⟨l', r', B, ?_, hm⟩
    simp [hnorm_eq]
  · obtain ⟨l', r', B, hstep_eq, hmB⟩ := hstep_spec n A' hn hdiag hm2
    refine ⟨l', r', B, ?_, ?_⟩
    · simp [hnorm_eq, hstep_eq]
    · omega

end OMA.R_mo_403860_R1
