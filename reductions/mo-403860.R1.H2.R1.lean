import OMAReductions.R_mo_403860_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
SCC pruning, diagonal-minor unit elimination, and small-case (n <= 3) reduction
for mo-403860.R1.H2.

We decompose OMA.R_mo_403860_R1.H2 into three components:
- H1 (classical, in P): polynomial-time preprocessing via Warshall transitive
  closure that prunes forced vertices (size-1 SCCs) and inter-SCC useless edges,
  directly solves every instance having a diagonal minor with unique perfect
  matching (by duplicating that diagonal edge) as well as all remaining n <= 3
  instances (J_3 -> 7), and otherwise outputs a matching-covered square matrix
  of size m >= 4 with true diagonal, no forced vertices, and >= 2 matchings in
  every diagonal minor.
- H2 (combinatorial core): polynomial-time +1 construction restricted to
  matching-covered square matrices of size m >= 4 with true diagonal, no forced
  vertices, and >= 2 matchings in every diagonal minor.
- H3 (TM2 infrastructure): closure of TM2ComputableInPolyTime under 1-bit tagged
  conditional composition.
-/

open OMA.S_mo_403860

namespace OMA.R_mo_403860_R1_H2_R1

def H1 : Prop :=
  ∃ prep : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id prep) ∧
    ∀ (n : ℕ) (A : Fin n → Fin n → Bool),
      2 ≤ n → (∀ i : Fin n, A i i = true) → 2 ≤ matchings A →
      (∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        prep (encode A) = false :: encode B ∧ matchings B = matchings A + 1) ∨
      (∃ (m : ℕ) (A' : Fin m → Fin m → Bool),
        4 ≤ m ∧ (∀ i : Fin m, A' i i = true) ∧ 2 ≤ matchings A' ∧
        (∀ i j : Fin m, A' i j = true →
          ∃ e : Fin m ≃ Fin m, (∀ t, A' t (e t) = true) ∧ e i = j) ∧
        (∀ i : Fin m,
          ∃ e : Fin m ≃ Fin m, (∀ t, A' t (e t) = true) ∧ e i ≠ i) ∧
        (∀ k : Fin m, 2 ≤ matchings (fun (i j : Fin (m - 1)) =>
          A' (if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)
             (if _ : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩))) ∧
        prep (encode A) = true :: encode A' ∧ matchings A' = matchings A)

def H2 : Prop :=
  ∃ step : List Bool → List Bool,
    Nonempty (Turing.TM2ComputableInPolyTime id id step) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool),
      4 ≤ m → (∀ i : Fin m, A i i = true) → 2 ≤ matchings A →
      (∀ i j : Fin m, A i j = true →
        ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i = j) →
      (∀ i : Fin m,
        ∃ e : Fin m ≃ Fin m, (∀ t, A t (e t) = true) ∧ e i ≠ i) →
      (∀ k : Fin m, 2 ≤ matchings (fun (i j : Fin (m - 1)) =>
        A (if _ : i.1 < k.1 then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩)
          (if _ : j.1 < k.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩))) →
      ∃ (l' r' : ℕ) (B : Fin l' → Fin r' → Bool),
        step (encode A) = encode B ∧ matchings B = matchings A + 1

def H3 : Prop :=
  ∀ (prep step : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime id id prep) →
    Nonempty (Turing.TM2ComputableInPolyTime id id step) →
    Nonempty (Turing.TM2ComputableInPolyTime id id
      (fun s : List Bool =>
        match prep s with
        | false :: rest => rest
        | true :: rest => step rest
        | [] => []))

theorem main : H1 → H2 → H3 → OMA.R_mo_403860_R1.H2 := by
  rintro ⟨prep, hprep_tm, hprep_spec⟩ ⟨step, hstep_tm, hstep_spec⟩ hcomp
  refine ⟨fun s =>
    match prep s with
    | false :: rest => rest
    | true :: rest => step rest
    | [] => [], hcomp prep step hprep_tm hstep_tm, ?_⟩
  intro n A hn hdiag hm2
  rcases hprep_spec n A hn hdiag hm2 with
    ⟨l', r', B, hprep_eq, hm⟩ |
    ⟨m, A', hm4, hdiag', hm2', hcov, hmove, hmin, hprep_eq, hm⟩
  · refine ⟨l', r', B, ?_, hm⟩
    simp [hprep_eq]
  · obtain ⟨l', r', B, hstep_eq, hmB⟩ := hstep_spec m A' hm4 hdiag' hm2' hcov hmove hmin
    refine ⟨l', r', B, ?_, ?_⟩
    · simp [hprep_eq, hstep_eq]
    · omega

end OMA.R_mo_403860_R1_H2_R1
