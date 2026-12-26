import OMAReductions.R_mo_486532_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_486532

/-!
Reduction of mo-486532.R1.H3 to an ENNReal-free, interior-free, single-vector
penetration criterion.

We factor OMA.R_mo_486532_R1.H3 into three components:
- H1: exact sublevel characterization of interior K.points;
- H2: ENNReal-free lower-bound transfer from lattice penetration below determinant c
  to strict inequality against criticalDeterminant K;
- H3: existence of an unbounded star body with an admissible lattice, a positive
  determinant threshold c forcing interior penetration below c, and single-column
  penetration near every finite boundary point K.gauge p = 1.
-/

namespace OMA.R_mo_486532_R1_H3_R1

def H1 : Prop :=
  ∀ (n : ℕ) (K : StarBody n),
    interior K.points = {x | K.gauge x < 1}

def H2 : Prop :=
  ∀ (n : ℕ) (K : StarBody n) (c : ℝ),
    0 < c →
    (∀ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 → |B.det| < c →
      ∃ z : Fin n → ℤ, z ≠ 0 ∧ K.gauge (B.mulVec (fun i => (z i : ℝ))) < 1) →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, |A.det| < c →
      ENNReal.ofReal |A.det| < criticalDeterminant K

def H3 : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (K : StarBody n) (c : ℝ),
    0 < c ∧
    (∃ A : Matrix (Fin n) (Fin n) ℝ, A.det ≠ 0 ∧
      ∀ z : Fin n → ℤ, z ≠ 0 → 1 ≤ K.gauge (A.mulVec (fun i => (z i : ℝ)))) ∧
    (∀ B : Matrix (Fin n) (Fin n) ℝ, B.det ≠ 0 → |B.det| < c →
      ∃ z : Fin n → ℤ, z ≠ 0 ∧ K.gauge (B.mulVec (fun i => (z i : ℝ))) < 1) ∧
    (∃ u : Fin n → ℝ, u ≠ 0 ∧ K.gauge u = 0) ∧
    (∀ (p : Fin n → ℝ), K.gauge p = 1 → ∀ δ : ℝ, 0 < δ →
      ∃ A : Matrix (Fin n) (Fin n) ℝ,
        A.det ≠ 0 ∧ |A.det| < c ∧
        (∀ i, |A i ⟨0, hn⟩ - p i| < δ) ∧
        ∀ z : Fin n → ℤ, z ≠ 0 →
          z ≠ Pi.single ⟨0, hn⟩ (1 : ℤ) →
          z ≠ Pi.single ⟨0, hn⟩ (-1 : ℤ) →
          1 ≤ K.gauge (A.mulVec (fun i => (z i : ℝ))))

theorem main : H1 → H2 → H3 → OMA.R_mo_486532_R1.H3 := by
  intro h1 h2 h3
  rcases h3 with ⟨n, hn, K, c, hc, ⟨A0, hA0det, hA0adm⟩, hlb, hu, hbite⟩
  refine ⟨n, K, hn, ?_, hu, ?_⟩
  · refine ⟨A0, hA0det, ?_⟩
    intro z hz hmem
    rw [h1 n K] at hmem
    have hge : 1 ≤ K.gauge (A0.mulVec (fun i => (z i : ℝ))) := hA0adm z hz
    have hlt : K.gauge (A0.mulVec (fun i => (z i : ℝ))) < 1 := hmem
    linarith
  · intro p hp δ hδ
    obtain ⟨A, hAdet, hAlt, hAcol, hAout⟩ := hbite p hp δ hδ
    refine ⟨A, hAdet, h2 n K c hc hlb A hAlt, ?_⟩
    intro z hz hlt
    by_cases hz1 : z = Pi.single ⟨0, hn⟩ (1 : ℤ)
    · left
      intro i
      subst hz1
      have hmv :
          A.mulVec (fun j => ((Pi.single ⟨0, hn⟩ (1 : ℤ) : Fin n → ℤ) j : ℝ)) i = A i ⟨0, hn⟩ := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmv]
      exact hAcol i
    · by_cases hz2 : z = Pi.single ⟨0, hn⟩ (-1 : ℤ)
      · right
        intro i
        subst hz2
        have hmv :
            A.mulVec (fun j => ((Pi.single ⟨0, hn⟩ (-1 : ℤ) : Fin n → ℤ) j : ℝ)) i =
              -(A i ⟨0, hn⟩) := by
          simp [Matrix.mulVec, dotProduct, Pi.single_apply]
        rw [hmv]
        have hcol := hAcol i
        have heq : -(A i ⟨0, hn⟩) + p i = -(A i ⟨0, hn⟩ - p i) := by ring
        rw [heq, abs_neg]
        exact hcol
      · exfalso
        have hge := hAout z hz hz1 hz2
        linarith

end OMA.R_mo_486532_R1_H3_R1
